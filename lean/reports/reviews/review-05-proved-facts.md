# Review 05: eleven quoted theorems moved from hypotheses to proofs

Reviewer: checker agent C, an instance of the same model family; it wrote none of the reviewed files.
Object: `/home/claude/review5/Bings-problem`, compared with `Challenge_previous.lean` and `paper_previous.tex`.
`diff -rq` shows no difference between this copy and `/home/claude/work/Bings-problem` (apart from `.lake`, `logs`), so the compiled project belongs to the reviewed sources.

**Result.** No error in mathematics, no change of a definition or of a remaining hypothesis, no overclaim in a Lean statement. One false sentence in the ledger (finding 1), four stale Lean names in `PAPER_CHANGES.md` (finding 2), and minor points.

## What was run

- `diff` of the two `Challenge.lean` files and of the two `.tex` files; every differing line was read.
- `make_challenge.py --check` (files up to date, 45 statements) and `check_sources.py` (0 errors) on the copy.
- `scripts/axioms.lean` against the compiled project: 45 theorems, each with `propext`, `Classical.choice`, `Quot.sound` only; `check_axioms.py` passes.
- `#check` of the main theorem of each new file; `#print` of `LoopInputs` (13 fields) and `MainInputs` (13 + 2).
- A script that computes the dependencies of the compared theorems. All 13 fields of `LoopInputs` are used by `theorem_3_6`, and all 15 of `MainInputs` by `theorem_A`. `invariance_of_domain`, `vk_torus`, `vk_extend`, `region_group_fg`, `close_maps_homotopic`, `coveringOfSubgroup`, `nonSeparation`, `no_extension` are used in the proof of `theorem_A`. The same script lists declarations that no compared theorem uses.
- An example that applies `fact_T7` to a knot in R^3 (compiles).
- A script that removes the imports of 11 of the 12 new files one at a time (not `VKUnion`).
- A script that looks for each "New text" of `PAPER_CHANGES.md` in the present `.tex`; a search of the text of the PDF (it is the new version; no undefined reference).

## Findings

### Error

1. **`lean/reports/ledger.md`, introduction: "eleven of these statements have been proved since then".** False for some of the eleven.
   - `MayerVietorisH1` was not proved. It was replaced by `vk_extend`.
   - `CloseMapsHomotopic` was proved only when one map has values in a compact set.
   - `VanKampenTorus` said "bijective, at every base point". `vk_torus` says "onto, at one base point, for `W' ⊆ int W`".
   - `FlatPointsPierced` is proved from `KnotComplementH1` and `ArcComplementH1`, not unconditionally.

   Proposed: "eleven of these are no longer hypotheses: seven have been proved as stated or in a more general form; `MayerVietorisH1`, `CloseMapsHomotopic` and `VanKampenTorus` were replaced by different or weaker statements that suffice and are proved; `FlatPointsPierced` is proved from rows 1 and 2."

### Minor

2. **`PAPER_CHANGES.md`: names that no longer exist.** Entry 8 (line 131): "`lemma_3_3_injective` (from `InvarianceOfDomain3`)", now unconditional. Entry 11 (line 184): `NonSeparation`, now `nonSeparation`. Entry 31 (line 654): `RegionGroupFG`, now `region_group_fg`. Entry 35 (line 742): `InvarianceOfDomain3`, now `invariance_of_domain`.
3. **`PAPER_CHANGES.md`, entry 13.** Its "New text" is not in the present paper, nor in the previous version (the other two misses, entries 41 and 42, concern the preamble). Entry 49 concerns the same proof and probably superseded it. Add "(changed again in entry 49)" or correct the text.
4. **(T7) is named without its restriction.** Table 1 states (T7) for closed subsets of dimension <= n-2 of n-manifolds. `fact_T7` is the case n = 3, for subsets that embed in a circle. Section 12 and the docstring say this. These places do not: Appendix A, first row; `README.md` ("fact (T7) of Table 1"); `lean/README.md` (introduction and table); `formalization.yaml` (description). Proposed: "(T7) of Table 1, for subsets that embed in a circle, n = 3".
5. **Paper, end of §2.2.** The clause "together with Table 1" was dropped. Now "the others are explicit hypotheses" can be read as covering only the textbook facts, and the status of the rest of Table 1 is not said. Proposed: "some of these facts and (T7) are proved; the others, and the rest of Table 1, are explicit hypotheses."
6. **Paper, Theorem C, Step 2: "Let phi be *the* map ... such that phi∘f has degree 1".** The map is not unique, and the neighborhood must miss the image of g. Proposed: "Choose a neighborhood of f(s_0) in the image of f that misses the image of g, and a map phi from the union of the two images to R/Z that is 0 outside this neighborhood and for which phi∘f has degree 1." Use another letter for the extension.
7. **Paper, Corollary 9.5, proof.** "Homotopy equivalent to the circle" is weaker than what is used: the *inclusion* of the circle is a homotopy equivalence. The condition K ∩ D = {p} ⊂ int D (definition in §1.3) is not mentioned. Proposed: "Then K ∩ D = {p}. The inclusion of the circle that corresponds to ∂D into the complement of the line is a homotopy equivalence." The sentences just before the corollary already assert the claim and say that Corollary 9.1 "gives" the result; add "(see the proof below)".
8. **Paper, Section 12, hypotheses of Theorem C.** The list does not say that the version in R^3 (`theorem_C_R3`) also uses (T6). Appendix A is right. Proposed: "... on homogeneous curves (and (T6) for tameness in R^3)".
9. **Paper, Section 12, "the theorem of Effros on transitive actions on compact spaces".** `effros` needs a compact *metrizable* space and a Polish group. Add both.
10. **Paper, Section 12, second paragraph.** Of the theorems listed there only (T7) is a compared statement; the others are library theorems. They are covered by the axiom audit because the compared theorems use them, but Comparator does not compare their statements. One sentence should say this. The same holds for `lean/README.md`.
11. **`lean/README.md`: "What holds without any hypothesis is the first part of the argument ... up to and including the construction".** Lemma 2.2 and Theorem 3.6 come before that point and use hypotheses. Proposed: "... are 14 of the 45 compared statements, among them the construction ...". Likewise the list after the colon in the `formalization.yaml` description omits Lemmas 3.1–3.5; write "among them".
12. **`ledger.md`, introduction: "none is proved here (status `hypothesis`) unless the row says otherwise".** No row says otherwise and there is no status column. Delete the remark.
13. **`ledger.md`, column "Paper".** Rows 1 and 2 are now also used for Corollary 9.5 (`flat_pierced`).
14. **`AUDIT_PROMPT.md`, (b): "the piercing of disks" is listed as proved.** It is proved from rows 1 and 2. Add "(from `KnotComplementH1` and `ArcComplementH1`)". The same information is missing in the header of `FlatPierced.lean`.
15. **`FlatPierced.lean`, line 77: "(§9.4)".** §9.4 is on one-dimensional orbits. Correct: §9.2, Corollary 9.5.
16. **`OneDim.lean`, docstring of `general_position`.** "no two of them (and none of them) are on a line through the origin" is impossible: each point is on such a line. The theorem says: no q_i has real part 0, and no two lie on the same line through the origin.
17. **`VKUnion.lean`, `conj_pathIn`.** Unused, and its docstring ("the value of a homomorphism ...") does not describe it. Delete it.
18. **`Covering.lean`, docstring of `mk_subpath_cast`** ("A path cast to other names of its ends"). The theorem says that γ on [0,t] followed by γ on [t,t'] is homotopic to γ on [0,t'].
19. **`Separation.lean`, docstring of `scc_embeds`.** "A subset of a simple closed curve" should be "A simple closed curve". The title of the file and the (T7) row of the ledger say "a closed subset of a circle"; the theorem is about closed subsets of M that embed in a circle.

### Style

20. `InvDomain.lean` imports `BingProblem.Hypotheses` and `Effros.lean` imports `BingProblem.ConseqDefs`; neither needs it. `Effros.lean` compiles without it, and `InvDomain.lean` compiles with `public import Mathlib.Analysis.InnerProductSpace.PiL2` in its place. These files claim "no outside theorem", so they should not import the hypotheses. Some Mathlib imports are also redundant, for instance `Mathlib.Topology.Homotopy.Contractible` in `FlatPierced.lean`.
21. Unused lemmas in other files (no compared theorem depends on them, and each name occurs once): `hasDegree_const` (Homology), `hasDegree_comp`, `loopPath_comp` (Winding), `coprod_inl_surj` (Free), `ctr_mem_O` (Tori), `OA_eq` (Glue), `IsRegion.isPathConnected` (Regions), `adm_Icc` (Classical/ArcMinimal).
22. Paper, Section 12, first paragraph under "What is proved without hypotheses": the first sentence has no verb, and Lemma 2.1 comes near the end. Proposed: "The following are proved without hypotheses: Lemmas 2.1, 3.1 to 3.3 and 3.5, ...".
23. Paper, Section 12: "in the form that a closed subset ... does not separate it, and an arc does not separate ..." should be "in two forms: a closed subset ... does not separate it, and an arc does not separate ...".
24. `Hypotheses.lean`, header: "Each published theorem that the paper uses and that is not proved here is a named `Prop`" is too wide; the theorems used for Theorem D are not there. Write "that the formalized part of the paper uses".
25. `lean/README.md`, file table: the first cell "... quoted theorems proved here" is not a file name; write "`BingProblem/*.lean`, quoted theorems proved here".

## Verdict per task

1. **Challenge.lean: passed.** The statements lost hypotheses and `fact_T7` was added; nothing else changed. No definition, no conclusion and no remaining hypothesis changed; the bundles only lost fields; two imports changed. The docstrings are true, and the 14 marked "Unconditional" have no outside theorem as an argument. `fact_T7` is stated correctly, for a manifold in any universe. It covers the paper's uses of (T7) for connectedness in dimension three. The uses "dense" (Lemma 2.1) and "every open set contains points outside K-hat" (§6) are not in the statement; the library proves the first as `ball_not_subset`. The case of an arc in a ball of R^m is `ball_diff_arc`, used by `lemma_10_1`.
2. **New theorems: passed**, except findings 1, 4, 9, 14. Restrictions of the Lean statements: `coveringOfSubgroup`, `close_maps_homotopic` and `region_group_fg` are for `Type` (universe 0), as the hypotheses were; `region_group_fg` is for path connected regions; `extend_circle` and `embedded_loops_rigid` hold for compact Hausdorff spaces, more than is claimed.
3. **Paper: the changed proofs are correct.** Lemma 2.2: the two homomorphisms agree on the intersection, the case n = 0 is covered, and the Lean proof is the same argument. Lemma 8.1: surjectivity is enough, since the group is then cyclic and maps onto Z. Corollary 9.5 and Step 2 of Theorem C are correct (wording: findings 6, 7). Counts: 14 without hypothesis, 45 compared, 20 hypotheses, 13 for Theorem 3.6, 15 for Theorem A; all agree with Lean. Section 12 has no subsection on changes and does not mention a change log. The column of hypotheses in Appendix A agrees with Lean. Hurewicz–Wallman, Thm. VI.4 (dimension <= n if and only if maps of closed subsets to the n-sphere extend) is the right theorem as I remember it; the book was not opened.
4. **Documentation: corrections needed** (findings 1–4, 11–14). The numbers in `README.md`, `lean/README.md`, `formalization.yaml`, `ledger.md` and `.zenodo.json` are right; the table "Which compared theorems take which hypotheses" adds up to 45.
5. **Code: passed**, with findings 15–21. There is no `axiom`, `sorry`, `native_decide`, `opaque`, `implemented_by` or `unsafe` in the library or `Solution.lean`. The new files declare no global instance or notation. No comment in a Lean file mentions a removed hypothesis.
6. **Vacuity: passed.** No docstring says that a bundle contains something that it no longer contains.

## Not checked

- No printed source was opened: not Hurewicz–Wallman, Cannon–Conner, van Mill, Kulpa or Hatcher. That the proofs "follow" van Mill and Kulpa is not confirmed.
- The proofs in the new Lean files were read quickly, not line by line; their correctness rests on the kernel.
- I did not run `lake build`, Comparator, Nanoda or `verify_all.sh`, and did not compile LaTeX or look at the pages of the PDF.
- The truth of the 20 remaining hypotheses was not reviewed again (their text is unchanged; see review 02).
- The unchanged parts of the paper were read only where the changed parts depend on them. The "Old text" entries of `PAPER_CHANGES.md` were not compared with the audited version, which I did not have.
- As instructed, `lean/logs`, `verification_report.md` and `RESPONSES.md` were left out.
