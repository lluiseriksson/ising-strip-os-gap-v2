"""AST zero-float audit for exact verification modules (ARR-2026-3NE8S0F70089P8PF v2).

Verifies that all exact verification and test source files contain:
- zero floating-point literals,
- zero calls to float() or complex(),
- zero imports of floating-point numerical libraries (math, cmath, numpy, scipy, mpmath),
- zero calls to .evalf() or sympy.N().
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex", "N"}
FORBIDDEN_ATTRS = {"evalf"}


def audit_file(path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                violations.append(f"{path.name}:{node.lineno}: forbidden import-from '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_ATTRS:
                violations.append(f"{path.name}:{node.lineno}: forbidden method '.{node.func.attr}()'")
    return violations


def run_audit(root: Path | None = None) -> dict:
    base = root if root is not None else Path(__file__).resolve().parent.parent
    targets = [
        base / "src" / "exact_verify.py",
        base / "tests" / "test_ising_strip.py",
    ]
    all_violations: list[str] = []
    audited: list[str] = []
    for t in targets:
        audited.append(str(t.relative_to(base)))
        all_violations.extend(audit_file(t))
    return {
        "audited_files": audited,
        "violation_count": len(all_violations),
        "violations": all_violations,
        "passed": len(all_violations) == 0,
    }


def main() -> int:
    res = run_audit()
    if not res["passed"]:
        for v in res["violations"]:
            print(f"AST ZERO-FLOAT VIOLATION: {v}", file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED: {len(res['audited_files'])} files, 0 violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
