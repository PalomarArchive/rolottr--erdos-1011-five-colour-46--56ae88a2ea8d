#!/usr/bin/env python3
"""Check that Challenge.lean copies the definitions word for word and states what Solution.lean
and the backing theorems prove.

  python3 -I -B tools/check_statements.py        (from anywhere; the paths are relative to this file)

Text comparisons only (comments blanked, whitespace collapsed); the Lean kernel and the Comparator
are what establish that the elaborated statements coincide.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HEADLINE = {  # public name -> backing theorem
    "surplus": "surplus_thm",
    "smallSides": "smallSides_thm",
    "descend": "descend_thm",
    "lower": "lower_thm",
    "Five.exact46": "Five.exact46_thm",
}
DEFS = ["Ind", "nb", "cut", "hit", "Exp", "Cost", "NoTwo"]
# `omit ... in`, optionally followed by blank lines (where a doc comment was blanked), then `theorem`
OMIT = r"(?:(omit [^\n]*\n)(?:[ \t]*\n)*)?"


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text, keep_lines=True):
    """Blank line comments, doc comments and module doc comments (keeping every newline, so that
    line structure survives and a doc line cannot read as a declaration)."""
    def blank(m):
        return "\n" * m.group(0).count("\n") if keep_lines else ""
    text = re.sub(r"(?m)^[ \t]*--.*$", "", text)                 # line comments
    text = re.sub(r"/--.*?-/", blank, text, flags=re.S)          # doc comments
    return re.sub(r"/-!.*?-/", blank, text, flags=re.S)          # module doc comments


def decl(text, name):
    """A definition, from its keyword to the next top-level line, normalized."""
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure)\s+" + re.escape(name) + r"(?![\w.])", text)
    assert m, f"definition {name} not found"
    lines = text[m.start():].split("\n")
    out = [lines[0]]
    for i, l in enumerate(lines[1:], 1):
        if l.startswith((" ", "\t")):
            out.append(l)
        elif not l.strip() and i + 1 < len(lines) and lines[i + 1].startswith((" ", "\t")):
            out.append(l)
        else:
            break
    return norm("\n".join(out))


def main():
    structure = strip_docs((ROOT / "Five/Structure.lean").read_text(encoding="utf-8"))
    pin = strip_docs((ROOT / "Five/Pin.lean").read_text(encoding="utf-8"))
    challenge_text = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution_text = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    challenge = strip_docs(challenge_text)
    solution = strip_docs(solution_text)

    # 1. the upstream definition: Five/Pin.lean == Challenge.lean
    assert decl(pin, "thresholds") == decl(challenge, "thresholds"), \
        "Challenge.lean: definition thresholds differs from Five/Pin.lean"
    print("PASS: Erdos1011.thresholds is identical in Five/Pin.lean and Challenge.lean")

    # 2. the project definitions the statements reach: Five/Structure.lean == Challenge.lean
    for name in DEFS:
        assert decl(structure, name) == decl(challenge, name), \
            f"Challenge.lean: definition {name} differs from Five/Structure.lean"
    print(f"PASS: the {len(DEFS)} project definitions are identical in Challenge.lean and Five/Structure.lean")

    # 3. the five statements: Challenge.lean == Solution.lean == backing theorem (omit line included)
    c = {m.group(2): (m.group(1) or "", norm(m.group(3))) for m in
         re.finditer(r"(?m)^" + OMIT + r"theorem ([\w.]+) (.*?):= by\n  sorry$", challenge, re.S)}
    s = {m.group(2): (m.group(1) or "", norm(m.group(3))) for m in
         re.finditer(r"(?m)^" + OMIT + r"theorem ([\w.]+) (.*?) :=\n  ", solution, re.S)}
    assert sorted(c) == sorted(HEADLINE), f"Challenge.lean states {sorted(c)}"
    assert sorted(s) == sorted(HEADLINE), f"Solution.lean proves {sorted(s)}"
    for public, backing in HEADLINE.items():
        m = re.search(r"(?m)^" + OMIT + r"theorem " + re.escape(backing) + r"(?![\w.]) (.*?) :=",
                      structure, re.S)
        assert m, f"Five/Structure.lean: missing {backing}"
        b = (m.group(1) or "", norm(m.group(2)))
        assert c[public][0] == s[public][0] == b[0], (public, c[public][0], s[public][0], b[0])
        assert c[public][1] == s[public][1] == b[1], (public, c[public], s[public], b)
    print(f"PASS: the {len(HEADLINE)} statements are identical in Challenge.lean, "
          "Solution.lean and Five/Structure.lean")

    # 4. nothing else is stated with a sorry, and Solution.lean has no sorry/admit/native_decide
    assert len(re.findall(r"\bsorry\b", challenge)) == len(HEADLINE), "Challenge.lean: unexpected number of sorry"
    for bad in ("sorry", "admit", "native_decide"):
        assert not re.search(r"\b" + bad + r"\b", solution), bad
    print("PASS: Challenge.lean has exactly the five statement holes; "
          "Solution.lean has no sorry, admit or native_decide")
    return 0


if __name__ == "__main__":
    sys.exit(main())
