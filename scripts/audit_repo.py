#!/usr/bin/env python3
"""Deterministic static integrity and build-configuration auditor for constantterm/gln.

Verifies:
1. Challenge.lean and comparator.json integrity (valid JSON, permitted axioms,
   published SHA-256 parity, zero axiom/unsafe/partial/extern/native_decide
   escapes in Challenge.lean, and 1-to-1 flagship Results.* signature parity
   between Challenge.lean, Results/{Main,Definitions,Beyond}.lean, and
   comparator.json).
2. Library soundness and build hygiene across all non-Challenge `.lean` modules
   (zero sorry/admit/axiom/unsafe/partial/implemented_by/extern/native_decide/
   setEnv/addDecl/addDeclCore/addDeclWithoutChecking/Environment.add/simproc/
   add_decl_doc/#guard_msgs/#print/#check/#eval/#p2m_type_eq_warn/profiler/
   pp.explicit).
3. lakefile.toml and lake-manifest.json integrity (valid TOML/JSON, version,
   fixedToolchain=true in both lakefile.toml and lake-manifest.json, mathlib
   revision parity, no forbidden leanOptions, valid glob targets respecting
   Lake's umbrella-root idiom, zero duplicate exact globs across non-root libs,
   Challenge target present, 100% module coverage).
4. Static import graph integrity (zero broken local imports, 100% reachability
   from Results.All).
5. Source file hygiene (UTF-8, LF line endings, no BOM, non-empty, trailing newline).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from collections import deque
from pathlib import Path
from typing import Any

EXPECTED_CHALLENGE_SHA256 = (
    "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
)
EXPECTED_COMPARATOR_SHA256 = (
    "ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e"
)
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
RESULTS_THEOREM_FILES = (
    "Results/Main.lean",
    "Results/Definitions.lean",
    "Results/Beyond.lean",
)
FORBIDDEN_LAKE_OPTIONS = {
    "debug.skipKernelTC",
    "checkBinderAnnotations",
    "profiler",
    "pp.explicit",
}

_DECL_PREFIX = (
    r"(?:@\[[^\]]*\]\s+|set_option\s+\S+\s+\S+\s+in\s+"
    r"|(?:private|protected|public|local|scoped|noncomputable|meta)\s+)*"
)

# Forbidden patterns in non-Challenge library .lean files.
# Each entry: (label, regex_pattern)
FORBIDDEN_LIBRARY_PATTERNS: list[tuple[str, str]] = [
    ("sorry_or_admit", r"(?<![A-Za-z0-9_'.])(sorry|admit|sorryAx)(?![A-Za-z0-9_'])"),
    ("axiom_decl", rf"^\s*{_DECL_PREFIX}axiom\s+"),
    ("unsafe_decl", rf"^\s*{_DECL_PREFIX}unsafe\s+"),
    ("partial_decl", rf"^\s*{_DECL_PREFIX}partial\s+(?:def|fixpoint)\b"),
    ("implemented_by_or_extern", r"@\[[^\]]*\b(?:implemented_by|extern)\b"),
    (
        "native_decide_or_compiler_trust",
        r"\b(?:native_decide|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler|ofReduceBool|ofReduceNat|trustCompiler)\b",
    ),
    ("kernel_bypass_option", r"^\s*set_option\s+(?:debug\.skipKernelTC|checkBinderAnnotations)\b"),
    (
        "env_mutation_escape",
        r"\b(?:setEnv|addDecl|addDeclCore|addDeclWithoutChecking|addAndCompile|Environment\.add)\b",
    ),
    ("custom_simproc", r"^\s*(?:(?:local|scoped|builtin_)\s*)*d?simproc\b"),
    ("doc_comment_breaking_cmd", r"^\s*(?:add_decl_doc|add_tactic_doc|add_linter_doc|add_cmd_doc|#guard_msgs)\b"),
    ("stray_diagnostic_cmd", r"^\s*(?:#print|#check|#eval|#reduce|#exit|#p2m_type_eq_warn)\b"),
    ("leftover_profiler_or_pp", r"^\s*set_option\s+(?:profiler\s+true|pp\.explicit\s+true)\b"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_glob(spec: str) -> tuple[str, str]:
    if spec.endswith(".+"):
        return ("submodules", spec[:-2])
    if spec.endswith(".*"):
        return ("andSubmodules", spec[:-2])
    return ("one", spec)


def is_prefix_of(prefix: str, mod: str) -> bool:
    return mod == prefix or mod.startswith(prefix + ".")


def glob_matches(glob: tuple[str, str], mod: str) -> bool:
    kind, name = glob
    if kind == "one":
        return mod == name
    if kind == "submodules":
        return mod.startswith(name + ".")
    return is_prefix_of(name, mod)


def build_lake_module_resolver(lake_data: dict[str, Any]):
    """Exact simulation of Lake v4.34.1 Package.findModule? (findSomeRev?)."""
    libs = lake_data.get("lean_lib", [])
    exact_map: dict[str, int] = {}
    prefix_libs: list[tuple[int, str, str]] = []
    for idx, lib in enumerate(libs):
        globs = [parse_glob(g) for g in lib.get("globs", [])]
        roots = lib.get("roots", [])
        for kind, name in globs:
            if kind == "one":
                exact_map[name] = idx
            else:
                prefix_libs.append((idx, kind, name))
        for r in roots:
            if any(glob_matches(g, r) for g in globs):
                prefix_libs.append((idx, "andSubmodules", r))
    prefix_libs.sort(key=lambda x: x[0], reverse=True)
    sub_prefix: dict[str, int] = {}
    and_prefix: dict[str, int] = {}
    for idx, kind, name in prefix_libs:
        target = sub_prefix if kind == "submodules" else and_prefix
        if name not in target or idx > target[name]:
            target[name] = idx

    def find_mod(mod: str) -> dict[str, Any] | None:
        best = exact_map.get(mod, -1)
        if mod in and_prefix and and_prefix[mod] > best:
            best = and_prefix[mod]
        pos = mod.rfind(".")
        while pos != -1:
            pref = mod[:pos]
            if pref in sub_prefix and sub_prefix[pref] > best:
                best = sub_prefix[pref]
            if pref in and_prefix and and_prefix[pref] > best:
                best = and_prefix[pref]
            pos = mod.rfind(".", 0, pos)
        return libs[best] if best >= 0 else None

    return find_mod


def collect_lean_files(repo: Path) -> tuple[list[Path], bool]:
    """Return (library_lean_files, has_challenge)."""
    lib_files: list[Path] = []
    has_challenge = False
    for root, dirs, files in os.walk(repo):
        rel_root = Path(root).relative_to(repo)
        dirs[:] = [
            d
            for d in dirs
            if not d.startswith(".") and d not in ("build", "scripts", "tests", "__pycache__")
        ]
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            rel = rel_root / fn
            if str(rel) == "Challenge.lean":
                has_challenge = True
            else:
                lib_files.append(repo / rel)
    lib_files.sort()
    return lib_files, has_challenge


_THM_START_RX = re.compile(
    r"^(?:@\[[^\]]*\]\s+|(?:private|protected|public|local|scoped|noncomputable)\s+)*theorem\s+([A-Za-z0-9_']+)\b"
)


def extract_results_theorems(text: str) -> dict[str, str]:
    """Extract `theorem <name> <binders?> : <type> :=` signatures inside `namespace Results` blocks."""
    results: dict[str, str] = {}
    in_results = False
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        stripped = lines[i].strip()
        if stripped == "namespace Results":
            in_results = True
            i += 1
            continue
        if stripped == "end Results":
            in_results = False
            i += 1
            continue
        if in_results:
            m_start = _THM_START_RX.match(stripped)
            if m_start:
                buf = [lines[i]]
                while ":=" not in lines[i] and i + 1 < len(lines):
                    i += 1
                    buf.append(lines[i])
                block = " ".join(s.strip() for s in buf)
                name = m_start.group(1)
                head, sep, _ = block.partition(":=")
                if sep:
                    # Capture everything after the theorem name up to `:=` (binders + return type)
                    after_name = re.sub(
                        rf"^(?:@\[[^\]]*\]\s+|(?:private|protected|public|local|scoped|noncomputable)\s+)*theorem\s+{re.escape(name)}\b",
                        "",
                        head,
                    )
                    sig = re.sub(r"\s+", " ", after_name).strip()
                    results[f"Results.{name}"] = sig
        i += 1
    return results


def check_challenge_and_comparator(
    repo: Path, verify_hashes: bool, errors: list[str], stats: dict[str, Any]
) -> None:
    chal_path = repo / "Challenge.lean"
    comp_path = repo / "comparator.json"
    if not chal_path.is_file():
        errors.append("Missing Challenge.lean")
        return
    if not comp_path.is_file():
        errors.append("Missing comparator.json")
        return

    if verify_hashes:
        chal_sha = sha256_file(chal_path)
        comp_sha = sha256_file(comp_path)
        if chal_sha != EXPECTED_CHALLENGE_SHA256:
            errors.append(
                f"Challenge.lean SHA-256 mismatch: got {chal_sha}, expected {EXPECTED_CHALLENGE_SHA256}"
            )
        if comp_sha != EXPECTED_COMPARATOR_SHA256:
            errors.append(
                f"comparator.json SHA-256 mismatch: got {comp_sha}, expected {EXPECTED_COMPARATOR_SHA256}"
            )

    try:
        comp = json.loads(comp_path.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Invalid comparator.json: {exc}")
        return

    if comp.get("challenge_module") != "Challenge":
        errors.append(f"comparator.json challenge_module != 'Challenge': {comp.get('challenge_module')!r}")
    if comp.get("solution_module") != "Results.All":
        errors.append(f"comparator.json solution_module != 'Results.All': {comp.get('solution_module')!r}")

    axioms = set(comp.get("permitted_axioms", []))
    extra_axioms = axioms - STANDARD_AXIOMS
    if extra_axioms:
        errors.append(f"Unauthorized axioms in comparator.json: {sorted(extra_axioms)}")

    theorems = comp.get("theorem_names", [])
    if len(theorems) != len(set(theorems)):
        errors.append("Duplicate entries in comparator.json theorem_names")
    theorem_set = set(theorems)
    stats["comparator_theorem_count"] = len(theorems)

    chal_text = chal_path.read_text(encoding="utf-8")
    challenge_forbidden = [
        (label, pat)
        for label, pat in FORBIDDEN_LIBRARY_PATTERNS
        if label
        in {
            "axiom_decl",
            "unsafe_decl",
            "partial_decl",
            "implemented_by_or_extern",
            "native_decide_or_compiler_trust",
            "kernel_bypass_option",
        }
    ]
    for label, pat in challenge_forbidden:
        m = re.search(pat, chal_text, re.MULTILINE)
        if m:
            line_no = chal_text.count("\n", 0, m.start()) + 1
            errors.append(f"Forbidden pattern '{label}' in Challenge.lean:{line_no}")

    sorry_rx = re.compile(r"(?<![A-Za-z0-9_'.])sorry(?![A-Za-z0-9_'])")
    stats["challenge_sorry_lines"] = sum(
        1 for ln in chal_text.splitlines() if sorry_rx.search(ln)
    )

    chal_results = extract_results_theorems(chal_text)
    lib_results: dict[str, str] = {}
    for rel in RESULTS_THEOREM_FILES:
        p = repo / rel
        if p.is_file():
            lib_results.update(extract_results_theorems(p.read_text(encoding="utf-8")))

    stats["flagship_theorem_count"] = len(chal_results)
    if set(chal_results.keys()) != set(lib_results.keys()):
        only_chal = sorted(set(chal_results) - set(lib_results))
        only_lib = sorted(set(lib_results) - set(chal_results))
        errors.append(
            f"Flagship Results.* theorem set mismatch: only in Challenge={only_chal}, only in Results={only_lib}"
        )
    else:
        for name, sig in sorted(chal_results.items()):
            if lib_results[name] != sig:
                errors.append(f"Signature mismatch for {name} between Challenge.lean and Results/")
            if name not in theorem_set:
                errors.append(f"Flagship theorem {name} missing from comparator.json")


def check_lake_and_manifest(
    repo: Path, lib_files: list[Path], has_challenge: bool, errors: list[str], stats: dict[str, Any]
) -> None:
    lake_path = repo / "lakefile.toml"
    manifest_path = repo / "lake-manifest.json"
    toolchain_path = repo / "lean-toolchain"

    if not toolchain_path.is_file() or not toolchain_path.read_text(encoding="utf-8").strip():
        errors.append("Missing or empty lean-toolchain")

    manifest: dict[str, Any] | None = None
    if not manifest_path.is_file():
        errors.append("Missing lake-manifest.json")
    else:
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            if manifest.get("fixedToolchain") is not True:
                errors.append(
                    f"lake-manifest.json fixedToolchain must be true (got {manifest.get('fixedToolchain')!r})"
                )
        except Exception as exc:
            errors.append(f"Invalid lake-manifest.json: {exc}")

    if not lake_path.is_file():
        errors.append("Missing lakefile.toml")
        return

    try:
        lake_data = tomllib.loads(lake_path.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Invalid lakefile.toml: {exc}")
        return

    if not lake_data.get("version"):
        errors.append("lakefile.toml missing package version")
    if lake_data.get("fixedToolchain") is not True:
        errors.append(
            f"lakefile.toml fixedToolchain must be true (got {lake_data.get('fixedToolchain')!r})"
        )

    # Check package-level leanOptions
    for opt in lake_data.get("leanOptions", []):
        if isinstance(opt, dict) and opt.get("name") in FORBIDDEN_LAKE_OPTIONS:
            errors.append(f"Forbidden package leanOption in lakefile.toml: {opt}")

    if manifest is not None:
        manifest_revs = {
            pkg.get("name"): pkg.get("rev")
            for pkg in manifest.get("packages", [])
            if isinstance(pkg, dict) and pkg.get("name")
        }
        for req in lake_data.get("require", []):
            req_name = req.get("name")
            req_rev = req.get("rev")
            if req_name and req_rev:
                man_rev = manifest_revs.get(req_name)
                if man_rev != req_rev:
                    errors.append(
                        f"Dependency revision drift for '{req_name}': lakefile.toml={req_rev!r} vs lake-manifest.json={man_rev!r}"
                    )

    libs = lake_data.get("lean_lib", [])
    stats["lean_lib_count"] = len(libs)
    seen_exact_leaf: dict[str, str] = {}
    broken_globs: list[str] = []
    dup_globs: list[str] = []

    for lib in libs:
        lib_name = lib.get("name", "<unnamed>")
        for opt in lib.get("leanOptions", []):
            if isinstance(opt, dict) and opt.get("name") in FORBIDDEN_LAKE_OPTIONS:
                errors.append(f"Forbidden leanOption in lakefile.toml lib '{lib_name}': {opt}")

        roots = set(lib.get("roots", []))
        for g in lib.get("globs", []):
            kind, name = parse_glob(g)
            rel = Path(*name.split("."))
            has_file = (repo / f"{rel}.lean").is_file()
            d = repo / rel
            has_dir_lean = d.is_dir() and next(d.rglob("*.lean"), None) is not None
            if kind == "one":
                if name in roots:
                    # Umbrella root-prefix idiom: Lake allows globs=[root] with roots=[root]
                    # so isBuildableModule matches submodules without making direct builds
                    # silently compile child-library modules under parent flags.
                    if not has_file and not has_dir_lean:
                        broken_globs.append(f"{lib_name}:{g}")
                else:
                    if not has_file:
                        broken_globs.append(f"{lib_name}:{g}")
                    if name in seen_exact_leaf:
                        dup_globs.append(f"{name} ({seen_exact_leaf[name]} vs {lib_name})")
                    seen_exact_leaf[name] = lib_name
            elif kind == "submodules":
                if not has_dir_lean:
                    broken_globs.append(f"{lib_name}:{g}")
            else:
                if not has_file or not has_dir_lean:
                    broken_globs.append(f"{lib_name}:{g}")

    if broken_globs:
        errors.append(f"Broken lakefile.toml globs ({len(broken_globs)}): {broken_globs[:10]}")
    if dup_globs:
        errors.append(f"Duplicate exact lakefile.toml globs ({len(dup_globs)}): {dup_globs[:10]}")

    resolver = build_lake_module_resolver(lake_data)
    unmapped: list[str] = []
    for p in lib_files:
        mod = ".".join(p.relative_to(repo).with_suffix("").parts)
        if resolver(mod) is None:
            unmapped.append(mod)
    if unmapped:
        errors.append(f"Library modules not covered by any lean_lib ({len(unmapped)}): {unmapped[:10]}")

    if has_challenge:
        chal_lib = resolver("Challenge")
        if chal_lib is None:
            errors.append("Challenge.lean is not covered by any [[lean_lib]] target in lakefile.toml")


def check_forbidden_patterns(
    repo: Path, lib_files: list[Path], errors: list[str], use_rg: bool
) -> None:
    if use_rg and shutil.which("rg") is not None:
        for label, pattern in FORBIDDEN_LIBRARY_PATTERNS:
            cmd = [
                "rg",
                "-n",
                "-P",
                "--glob",
                "*.lean",
                "--glob",
                "!/Challenge.lean",
                "--glob",
                "!.lake/**",
                "--glob",
                "!build/**",
                "--glob",
                "!scripts/**",
                "--glob",
                "!tests/**",
                pattern,
                ".",
            ]
            proc = subprocess.run(cmd, cwd=repo, capture_output=True, text=True, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                hits = proc.stdout.strip().splitlines()
                errors.append(f"Forbidden pattern '{label}' ({len(hits)} hits): {hits[:5]}")
            elif proc.returncode not in (0, 1):
                errors.append(f"rg failed on pattern '{label}': {proc.stderr.strip()}")
        return

    compiled = [(label, re.compile(pat, re.MULTILINE)) for label, pat in FORBIDDEN_LIBRARY_PATTERNS]
    for p in lib_files:
        text = p.read_text(encoding="utf-8")
        rel = p.relative_to(repo)
        for label, rx in compiled:
            m = rx.search(text)
            if m:
                line_no = text.count("\n", 0, m.start()) + 1
                errors.append(f"Forbidden pattern '{label}' at {rel}:{line_no}")


def extract_header_imports(text: str) -> list[str]:
    """Parse Lean 4 import headers while tolerating leading comments, `module`, and `prelude`."""
    import_rx = re.compile(
        r"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_'.]+)"
    )
    deps: list[str] = []
    block_depth = 0
    for line in text.splitlines():
        s = line.strip()
        if block_depth > 0:
            block_depth += s.count("/-") - s.count("-/")
            if block_depth < 0:
                block_depth = 0
            continue
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        if s.startswith("/-"):
            block_depth = s.count("/-") - s.count("-/")
            if block_depth < 0:
                block_depth = 0
            continue
        m = import_rx.match(s)
        if m:
            deps.append(m.group(1))
            continue
        break
    return deps


def check_imports_and_hygiene(
    repo: Path, lib_files: list[Path], errors: list[str], stats: dict[str, Any]
) -> None:
    mod_to_path: dict[str, Path] = {}
    top_dirs: set[str] = set()
    for p in lib_files:
        rel = p.relative_to(repo)
        mod = ".".join(rel.with_suffix("").parts)
        mod_to_path[mod] = p
        if len(rel.parts) > 1:
            top_dirs.add(rel.parts[0])

    graph: dict[str, list[str]] = {}
    broken_imports: list[str] = []
    crlf_files: list[str] = []
    bom_files: list[str] = []
    empty_files: list[str] = []
    no_newline_files: list[str] = []
    decode_errors: list[str] = []

    for mod, p in mod_to_path.items():
        raw = p.read_bytes()
        rel_str = str(p.relative_to(repo))
        if len(raw) == 0:
            empty_files.append(rel_str)
            graph[mod] = []
            continue
        if raw.startswith(b"\xef\xbb\xbf"):
            bom_files.append(rel_str)
        if b"\r" in raw:
            crlf_files.append(rel_str)
        if not raw.endswith(b"\n"):
            no_newline_files.append(rel_str)
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            decode_errors.append(rel_str)
            graph[mod] = []
            continue

        deps: list[str] = []
        for target in extract_header_imports(text):
            head = target.split(".", 1)[0]
            if head in top_dirs:
                if target not in mod_to_path:
                    broken_imports.append(f"{rel_str} -> {target}")
                else:
                    deps.append(target)
        graph[mod] = deps

    if decode_errors:
        errors.append(f"Non-UTF-8 Lean files ({len(decode_errors)}): {decode_errors[:10]}")
    if empty_files:
        errors.append(f"Empty Lean files ({len(empty_files)}): {empty_files[:10]}")
    if bom_files:
        errors.append(f"UTF-8 BOM in Lean files ({len(bom_files)}): {bom_files[:10]}")
    if crlf_files:
        errors.append(f"CR/CRLF line endings in Lean files ({len(crlf_files)}): {crlf_files[:10]}")
    if no_newline_files:
        errors.append(f"Missing trailing newline in Lean files ({len(no_newline_files)}): {no_newline_files[:10]}")
    if broken_imports:
        errors.append(f"Broken local imports ({len(broken_imports)}): {broken_imports[:10]}")

    stats["library_module_count"] = len(mod_to_path)

    if "Results.All" in mod_to_path:
        visited: set[str] = {"Results.All"}
        q: deque[str] = deque(["Results.All"])
        while q:
            cur = q.popleft()
            for nxt in graph.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        stats["reachable_from_results_all"] = len(visited)
        orphans = sorted(set(mod_to_path) - visited)
        if orphans:
            errors.append(f"Orphan modules unreachable from Results.All ({len(orphans)}): {orphans[:10]}")
    else:
        errors.append("Missing Results/All.lean entrypoint")


def audit_repository(repo: Path, verify_hashes: bool = True, use_rg: bool = True) -> dict[str, Any]:
    errors: list[str] = []
    stats: dict[str, Any] = {}
    lib_files, has_challenge = collect_lean_files(repo)

    check_challenge_and_comparator(repo, verify_hashes=verify_hashes, errors=errors, stats=stats)
    check_lake_and_manifest(repo, lib_files=lib_files, has_challenge=has_challenge, errors=errors, stats=stats)
    check_forbidden_patterns(repo, lib_files=lib_files, errors=errors, use_rg=use_rg)
    check_imports_and_hygiene(repo, lib_files=lib_files, errors=errors, stats=stats)

    return {"ok": len(errors) == 0, "errors": errors, "stats": stats}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static integrity auditor for gln")
    parser.add_argument("--repo", type=Path, default=Path("."), help="Path to repository root")
    parser.add_argument(
        "--skip-hashes",
        action="store_true",
        help="Skip published Challenge.lean/comparator.json SHA-256 verification",
    )
    parser.add_argument(
        "--no-rg",
        action="store_true",
        help="Force pure-Python scanning instead of ripgrep",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON report")
    args = parser.parse_args(argv)

    result = audit_repository(
        args.repo.resolve(),
        verify_hashes=not args.skip_hashes,
        use_rg=not args.no_rg,
    )
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(f"Repository: {args.repo.resolve()}")
        for k, v in sorted(result["stats"].items()):
            print(f"  {k}: {v}")
        if result["ok"]:
            print("AUDIT PASSED: 0 errors")
        else:
            print(f"AUDIT FAILED: {len(result['errors'])} error(s)")
            for err in result["errors"]:
                print(f"  - {err}")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
