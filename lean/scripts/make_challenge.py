#!/usr/bin/env python3
"""Generate Challenge.lean, comparator.json and scripts/axioms.lean from the library and Solution.lean.

Challenge.lean = the definition files DEF_FILES of the library, copied verbatim (the text between
`namespace BingProblem` and the final `end BingProblem`, without its blank lines and with
docstrings rewrapped), followed by the statements of Solution.lean
with the same docstrings, each proof replaced by `sorry`. It imports Mathlib only.
Usage: python3 scripts/make_challenge.py [--check]   (--check: fail if the files are not up to date)
"""
import json, pathlib, re, sys, textwrap

root = pathlib.Path(__file__).resolve().parent.parent
DEF_FILES = ["Defs", "Hypotheses", "Setup", "ConseqDefs"]

def body(name):
    s = (root / "BingProblem" / f"{name}.lean").read_text(encoding="utf-8")
    opens = re.findall(r"^open .*$", s[:s.index("namespace BingProblem\n")], re.M)
    i = s.index("namespace BingProblem\n") + len("namespace BingProblem\n")
    j = s.rindex("end BingProblem")
    return "\n".join([f"/-! ### Copied verbatim from `BingProblem/{name}.lean` -/", "",
        f"section {name}File", *opens, "", s[i:j].strip("\n"), "", f"end {name}File", ""])

imports = []
for f in DEF_FILES + ["../Solution"]:
    for l in re.findall(r"^public import Mathlib\S*$", (root / "BingProblem" / f"{f}.lean").read_text(), re.M):
        if l not in imports: imports.append(l)

sol = (root / "Solution.lean").read_text(encoding="utf-8")
i = sol.index("namespace BingProblem.Paper\n") + len("namespace BingProblem.Paper\n")
sopens = re.findall(r"^open .*$", sol[:i], re.M)
core = sol[i:sol.rindex("end BingProblem.Paper")]

def strip_proof(block):
    """Cut a theorem at its top-level `:=` (bracket depth zero, outside `let`)."""
    k = block.index("\ntheorem ") if not block.startswith("theorem ") else 0
    depth, p = 0, k
    while p < len(block):
        c = block[p]
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and block.startswith(":=", p):
            line = block[block.rfind("\n", 0, p) + 1:p]
            if not re.match(r"\s*let(I)?\s", line): return block[:p].rstrip() + " := by sorry\n"
        p += 1
    raise SystemExit("no proof found in\n" + block)

out, names = [], []
for part in re.split(r"(?=^/-)", core, flags=re.M):
    m = re.search(r"^theorem (\w+)", part, re.M)
    if m: names.append(m.group(1)); out.append(strip_proof(part))
    else: out.append(part)

HEADER = """/-!
# Challenge: isotopically homogeneous knots are tame

Statement file for the paper *Isotopically homogeneous knots are tame: a solution of Bing's problem*
(Lucas Alves de Almeida). It contains the definitions of the library, copied verbatim (blank lines removed, docstrings rewrapped), and every compared statement with `sorry` in place of the proof; `Solution.lean` proves the same statements.

**Most theorems are proved from explicit hypotheses.** The outside theorems of 3-manifold topology that
Mathlib lacks are named `Prop`s (`SmallRegions`, …) or the bundles `LoopInputs`, `MainInputs`; every
theorem that uses one takes it as an argument, and its docstring says so. `LoopInputs` contains the
Poincaré conjecture. The answer to Bing's question (`cor_1_3`) and Theorem A (`theorem_A`) are proved from
`MainInputs` (and (T6)); they are NOT unconditional. Theorems marked "Unconditional" have no hypothesis.
Not formalized: Theorem D; the last sentence of Corollary 9.7; tameness (as opposed to local flatness) in
3-manifolds other than `ℝ³`; the remarks except 7.3 and 7.6. Lemmas 4.4 and 4.6 appear as fields of
`Closing`, and Lemmas 6.3–6.6 are inside the proof of `prop_6_2`; they are not separate statements.
-/
"""
challenge = ("module\n\n" + "\n".join(imports) + "\n\n" + HEADER + "\n@[expose] public section\n\n"
  "noncomputable section\n\nnamespace BingProblem\n\n" + "\n".join(body(f) for f in DEF_FILES)
  + "\n/-! ## The statements -/\n\nnamespace Paper\n" + "\n".join(sopens) + "\n"
  + "".join(out).rstrip() + "\n\nend Paper\n\nend BingProblem\n")
def reflow(m):
    """Rewrap a docstring at 160 columns (the text is unchanged); keeps the file below 1,000 lines."""
    ind, text = m.group(1), " ".join(m.group(2).split())
    return "\n".join(textwrap.wrap(f"/-- {text}\u2060-/", 160, initial_indent=ind, subsequent_indent=ind,
        break_long_words=False, break_on_hyphens=False)).replace("\u2060", " ")
challenge = re.sub(r"^( *)/--\s(.*?)\s*-/", reflow, challenge, flags=re.M | re.S)
head, rest = challenge.split("@[expose] public section", 1)
rest = "\n".join(l for l in rest.split("\n") if l.strip()) + "\n"
challenge = head + "@[expose] public section\n" + rest
comparator = json.dumps({"challenge_module": "Challenge", "solution_module": "Solution",
  "theorem_names": [f"BingProblem.Paper.{n}" for n in names], "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}, indent=2) + "\n"
axioms = ("module\n\nimport Solution\n\n/-! Axiom audit: every compared theorem.\n"
  "Expected output for each: `[propext, Classical.choice, Quot.sound]` or a subset. -/\n\n"
  + "".join(f"#print axioms BingProblem.Paper.{n}\n" for n in names))
files = {"Challenge.lean": challenge, "comparator.json": comparator, "scripts/axioms.lean": axioms}
bad = 0
for f, t in files.items():
    p = root / f
    if "--check" in sys.argv:
        if not p.exists() or p.read_text(encoding="utf-8") != t: print("not up to date:", f); bad = 1
    else: p.write_text(t, encoding="utf-8")
print(f"{len(names)} statements; Challenge.lean: {challenge.count(chr(10))} lines, {len(challenge.encode())} bytes")
sys.exit(bad)
