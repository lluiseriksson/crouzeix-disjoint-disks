"""
Verify digit-for-digit parity between verify/certified_constants.json,
lean/DisjointDisksCrouzeix.lean, and paper/main.tex, plus branding and
typography guardrails.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_JSON = REPO_ROOT / "verify" / "certified_constants.json"
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
LEAN_FILE = REPO_ROOT / "lean" / "DisjointDisksCrouzeix.lean"


def main() -> int:
    tex = MAIN_TEX.read_text(encoding="utf-8")
    cert = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    lean_src = LEAN_FILE.read_text(encoding="utf-8")

    # 1. Every certified numeric constant appears verbatim in paper/main.tex
    missing_constants: list[tuple[str, str]] = []
    for section in ("theorem1", "theorem2", "theorem3", "theorem4"):
        for key, val in cert[section].items():
            if val not in tex:
                missing_constants.append((f"{section}.{key}", val))
    if missing_constants:
        print("MISSING_CONSTANTS:", missing_constants)
        return 1

    # 2. Every public Lean theorem appears in paper/main.tex (escaping underscores)
    lean_theorems = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", lean_src, flags=re.MULTILINE)
    assert len(lean_theorems) == 14, f"Expected 14 public Lean theorems, found {len(lean_theorems)}"
    missing_lean: list[str] = []
    for name in lean_theorems:
        escaped = name.replace("_", r"\_")
        if escaped not in tex and name not in tex:
            missing_lean.append(name)
    if missing_lean:
        print("MISSING_LEAN_DECLARATIONS:", missing_lean)
        return 1

    # 3. Branding and typography checks
    assert "Lluis Eriksson" in tex, "Canonical author 'Lluis Eriksson' missing"
    for bad in ("Lluís", r"\'i", r"\'\i", "--", "\u2013", "\u2014", "axiom-free", "no axioms"):
        if bad in tex.lower() if bad.isalpha() else bad in tex:
            print(f"FORBIDDEN_TOKEN_FOUND: {bad!r}")
            return 1

    print(
        f"TEX_PARITY_PASS: {sum(len(cert[s]) for s in ('theorem1','theorem2','theorem3','theorem4'))} "
        f"certified constants matched verbatim, {len(lean_theorems)} Lean declarations mapped, 0 forbidden tokens."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
