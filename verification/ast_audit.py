#!/usr/bin/env python3
"""AST zero-float compliance audit and negative tamper tests for verification/."""
import ast
import json
from pathlib import Path
import sys

VERIF = Path(__file__).resolve().parent
FORBIDDEN_MODS = {"math", "cmath", "numpy", "scipy", "sympy", "decimal", "mpmath"}
ALLOWED_RANK4_MATH = {"comb", "factorial", "gcd", "isqrt", "prod"}


def audit_source(src, rel_path, allow_fraction_inv_pow=False, allow_int_math=False):
    tree = ast.parse(src, filename=rel_path)
    issues = []
    inv_pow_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            issues.append(f"{rel_path}: ast.Div forbidden")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            issues.append(f"{rel_path}:{node.lineno}: float/complex literal forbidden")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODS:
                    issues.append(f"{rel_path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            mod = node.module.split(".")[0]
            if mod == "math" and allow_int_math:
                for alias in node.names:
                    if alias.name not in ALLOWED_RANK4_MATH:
                        issues.append(f"{rel_path}:{node.lineno}: forbidden math symbol {alias.name}")
            elif mod in FORBIDDEN_MODS:
                issues.append(f"{rel_path}:{node.lineno}: forbidden import {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub) and isinstance(node.right.operand, ast.Constant):
                if allow_fraction_inv_pow and node.right.operand.value in (1, 2):
                    inv_pow_count += 1
                else:
                    issues.append(f"{rel_path}:{node.lineno}: negative exponent forbidden")
    return issues, inv_pow_count


def main():
    files = sorted(VERIF.rglob("*.py"))
    all_issues = []
    total_inv_pow = 0
    for path in files:
        rel = str(path.relative_to(VERIF))
        # The audited rank-4 suite imports exact integer helpers from math and
        # uses Fraction**-1 / Fraction**-2 inside rank4/outer/.
        allow_inv = rel.startswith("rank4/outer/")
        allow_int_math = rel.startswith("rank4/")
        issues, inv_cnt = audit_source(
            path.read_text(encoding="utf-8"),
            rel,
            allow_fraction_inv_pow=allow_inv,
            allow_int_math=allow_int_math,
        )
        all_issues.extend(issues)
        total_inv_pow += inv_cnt

    # Negative tamper checks.
    tampers = [
        ("float_literal", "x = 1.5\n"),
        ("complex_literal", "x = 1j\n"),
        ("true_division", "x = 1 / 2\n"),
        ("math_import", "import math\n"),
        ("neg_pow", "x = 2 ** -3\n"),
    ]
    tamper_rejected = 0
    for name, snippet in tampers:
        iss, _ = audit_source(snippet, f"<tamper:{name}>", allow_fraction_inv_pow=False)
        if iss:
            tamper_rejected += 1
        else:
            all_issues.append(f"tamper check failed to reject {name}")

    if all_issues:
        for item in all_issues:
            print("AST ISSUE:", item, file=sys.stderr)
        sys.exit(1)

    print(json.dumps({
        "verdict": "PASS",
        "files_audited": len(files),
        "rank4_outer_fraction_inv_pow": total_inv_pow,
        "tampers_rejected": tamper_rejected,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
