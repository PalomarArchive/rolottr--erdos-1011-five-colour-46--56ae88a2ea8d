#!/usr/bin/env python3
"""Check that Five46/Challenge.lean copies the definitions word for word and states what
Five46/Solution.lean and the backing theorems prove.

  python3 -I -B tools/check_statements.py        (from anywhere; the paths are relative to this file)

Text comparisons only (comments blanked, whitespace collapsed); the Lean kernel and the Comparator
are what establish that the elaborated statements coincide.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHALLENGE, SOLUTION = "Five46/Challenge.lean", "Five46/Solution.lean"
HEADLINE = {  # name as written in Challenge/Solution -> (name in comparator.json, backing theorem)
    "surplus": ("Five.surplus", "surplus_thm"),
    "smallSides": ("Five.smallSides", "smallSides_thm"),
    "sides47": ("Five.sides47", "sides47_thm"),
    "descend": ("Five.descend", "descend_thm"),
    "lower": ("Five.Example.lower", "lower_thm"),
    "Five.exact46": ("Five.exact46", "exact46_bridge_thm"),
    "Five.exact46_of_at47": ("Five.exact46_of_at47", "Five.exact46_thm"),   # declared with its full name
}
DEFS = ["Ind", "nb", "cut", "hit", "Exp", "Cost", "NoTwo"]
# The files that declare the backing theorems.
SOURCES = ["Five/Structure.lean", "Five/Sides47.lean", "Five/Bridge.lean"]
# The registered order-47 proof, pinned as a Lake dependency: the module that declares
# `Erdos1011.thresholds`, the public module that declares `Erdos1011.Five.exact_ge47`, and the
# revision both must come from.
DEPENDENCY = "erdos1011_five_colour"
DEPENDENCY_REV = "0eb5c08ac5909a32636510b4889da15cab99e0dc"
DEPENDENCY_LEAN = ".lake/packages/%s/results/erdos-1011-five-colour/lean/Proof" % DEPENDENCY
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
    """A definition, from its keyword to the next top-level line, normalized; None if absent."""
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure)\s+" + re.escape(name) + r"(?![\w.])", text)
    if m is None:
        return None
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
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pinned = [p for p in manifest["packages"] if p["name"] == DEPENDENCY]
    assert len(pinned) == 1 and pinned[0]["rev"] == DEPENDENCY_REV and not pinned[0]["inherited"], \
        f"lake-manifest.json does not pin {DEPENDENCY} at {DEPENDENCY_REV}"
    print(f"PASS: lake-manifest.json pins {DEPENDENCY} at {DEPENDENCY_REV}")

    structure = strip_docs((ROOT / "Five/Structure.lean").read_text(encoding="utf-8"))
    sources = {p: strip_docs((ROOT / p).read_text(encoding="utf-8")) for p in SOURCES}
    pin_text = (ROOT / "Five/Pin.lean").read_text(encoding="utf-8")
    pin = strip_docs(pin_text)
    thresholds = strip_docs((ROOT / DEPENDENCY_LEAN / "Thresholds.lean").read_text(encoding="utf-8"))
    from47 = strip_docs((ROOT / DEPENDENCY_LEAN / "From47.lean").read_text(encoding="utf-8"))
    challenge_text = (ROOT / CHALLENGE).read_text(encoding="utf-8")
    solution_text = (ROOT / SOLUTION).read_text(encoding="utf-8")
    challenge = strip_docs(challenge_text)
    solution = strip_docs(solution_text)

    # 1. the upstream definition: the imported module's definition == Challenge.lean's, and
    #    Five/Pin.lean imports that module instead of declaring a second copy
    assert decl(thresholds, "thresholds") is not None, "Thresholds.lean: definition thresholds not found"
    assert decl(thresholds, "thresholds") == decl(challenge, "thresholds"), \
        "Challenge.lean: definition thresholds differs from the imported Thresholds.lean"
    assert re.search(r"(?m)^public import Thresholds$", pin), "Five/Pin.lean does not import Thresholds"
    assert decl(pin, "thresholds") is None, "Five/Pin.lean declares a second copy of thresholds"
    print("PASS: Erdos1011.thresholds is identical in the imported Thresholds.lean and Challenge.lean; "
          "Five/Pin.lean imports it and declares no copy")

    # 1b. the bridge imports the public module of the registered proof and applies its theorem at
    #     n = 47; the instance is an input only and is not among the compared theorems
    assert re.search(r"(?m)^public import From47$", sources["Five/Bridge.lean"]), \
        "Five/Bridge.lean does not import From47"
    assert re.search(r"theorem\s+exact_ge47\s*\{\s*n\s*:\s*ℕ\s*\}\s*\(hn\s*:\s*47\s*≤\s*n\)\s*:\s*"
                     r"IsLeast\s*\(thresholds\s+5\s+n\)\s*\(\(n\s*-\s*6\)\s*\^\s*2\s*/\s*4\s*\+\s*6\)", from47), \
        "From47.lean: exact_ge47 is not IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) for 47 ≤ n"
    assert re.search(r"Erdos1011\.Five\.exact_ge47\s*\(n\s*:=\s*47\)", sources["Five/Bridge.lean"]), \
        "Five/Bridge.lean does not instantiate exact_ge47 at n = 47"
    assert re.search(r"theorem\s+at47_thm\s*:\s*426\s*∈\s*Erdos1011\.thresholds\s+5\s+47", sources["Five/Bridge.lean"]), \
        "Five/Bridge.lean does not state at47_thm as a membership"
    for name, text in ((SOLUTION, solution), (CHALLENGE, challenge)):
        assert not re.search(r"(?m)^\s*theorem\s+Five\.at47\b", text), f"{name}: Five.at47 is compared"
    assert "Five.at47" not in [full for full, _ in HEADLINE.values()], "Five.at47 must not be a compared theorem"
    print("PASS: From47.lean states exact_ge47 for 47 ≤ n; Five/Bridge.lean applies it at n = 47 as "
          "the membership Five.at47_thm, which is not compared")

    # 2. the project definitions the statements reach: Five/Structure.lean == Challenge.lean
    for name in DEFS:
        assert decl(structure, name) == decl(challenge, name), \
            f"Challenge.lean: definition {name} differs from Five/Structure.lean"
    print(f"PASS: the {len(DEFS)} project definitions are identical in Challenge.lean and Five/Structure.lean")

    # 3. the statements: Challenge.lean == Solution.lean == backing theorem (omit line included)
    c = {m.group(2): (m.group(1) or "", norm(m.group(3))) for m in
         re.finditer(r"(?m)^" + OMIT + r"theorem ([\w.]+) (.*?):= by\n  sorry$", challenge, re.S)}
    s = {m.group(2): (m.group(1) or "", norm(m.group(3))) for m in
         re.finditer(r"(?m)^" + OMIT + r"theorem ([\w.]+) (.*?) :=\n  ", solution, re.S)}
    assert sorted(c) == sorted(HEADLINE), f"Challenge.lean states {sorted(c)}"
    assert sorted(s) == sorted(HEADLINE), f"Solution.lean proves {sorted(s)}"
    for public, (_, backing) in HEADLINE.items():
        found = [(path, m) for path, text in sources.items()
                 for m in [re.search(r"(?m)^" + OMIT + r"theorem " + re.escape(backing) + r"(?![\w.]) (.*?) :=",
                                     text, re.S)] if m]
        assert len(found) == 1, f"backing theorem {backing} found {len(found)} times in {SOURCES}"
        path, m = found[0]
        b = (m.group(1) or "", norm(m.group(2)))
        assert c[public][0] == s[public][0] == b[0], (public, c[public][0], s[public][0], b[0])
        assert c[public][1] == s[public][1] == b[1], (public, c[public], s[public], b)
    print(f"PASS: the {len(HEADLINE)} statements are identical in Challenge.lean, "
          "Solution.lean and the backing theorems of " + ", ".join(SOURCES))

    # 3b. the Comparator compares exactly those theorems, under this repository's own module prefix
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    full_names = sorted(full for full, _ in HEADLINE.values())
    assert sorted(comparator["theorem_names"]) == full_names, \
        f"comparator.json compares {sorted(comparator['theorem_names'])}"
    for key in ("challenge_module", "solution_module"):
        module = comparator[key]
        assert module.split(".", 1)[0] == "Five46" and (ROOT / (module.replace(".", "/") + ".lean")).is_file(), \
            f"comparator.json {key} is {module!r}"
        for package in manifest["packages"]:
            top = ROOT / ".lake/packages" / package["name"] / module.split(".", 1)[0]
            assert not top.exists() and not top.with_suffix(".lean").exists(), \
                f"the top-level name of {module} is also a top-level entry of the package {package['name']}"
    assert sorted(comparator["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"], \
        "comparator.json permits other axioms than the standard three"
    print(f"PASS: comparator.json compares exactly the {len(HEADLINE)} theorems under {comparator['challenge_module']} "
          f"and {comparator['solution_module']}, whose top-level name no dependency defines")

    # 4. nothing else is stated with a sorry, and no proof file has sorry, admit or native_decide
    assert len(re.findall(r"\bsorry\b", challenge)) == len(HEADLINE), "Challenge.lean: unexpected number of sorry"
    proof_files = {SOLUTION: solution, "Five/Pin.lean": pin}
    proof_files.update(sources)
    for path, text in proof_files.items():
        for bad in ("sorry", "admit", "native_decide"):
            assert not re.search(r"\b" + bad + r"\b", text), (path, bad)
    print(f"PASS: Challenge.lean has exactly the {len(HEADLINE)} statement holes; "
          f"{SOLUTION}, Five/Pin.lean and {', '.join(SOURCES)} have no sorry, admit or native_decide")
    return 0


if __name__ == "__main__":
    sys.exit(main())
