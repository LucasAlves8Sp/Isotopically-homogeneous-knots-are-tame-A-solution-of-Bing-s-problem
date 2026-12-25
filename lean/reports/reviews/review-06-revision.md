# Review 06: the revision (Lemma 2.3, toroidal knots, earlier examples)

Independent checker (Claude Opus 5.6), did not write the paper or the code. Line numbers: `T` = `paper/Isotopically_Homogeneous_Knots_Are_Tame.tex`.

## What was checked and how

* By thought, line by line: Lemma 2.3 (Steps 1-5), its use in Prop. 5.3 Step 2, the proof of Cor. 9.4, the truth of `WaldhausenProduct`, the argument in Remark 10.2.
* By reading: `Concentric.lean`, the new parts of `ConseqDefs.lean`, `Challenge.lean`, `Solution.lean`; paper section 1.2, 2.2-2.4, 5.2, 9.2, 10, 11, 12, Appendix A; README files, ledger, `formalization.yaml`, `AUDIT_PROMPT.md`, `.zenodo.json`, second part of `PAPER_CHANGES.md`.
* By computation: `diff` of `Challenge.lean` with the previous version and of the paper with both earlier versions; a script comparing every Old/New block R1-R21 of `PAPER_CHANGES.md` with the two texts (all blocks occur literally, no changed line is missing); the 46 names in `comparator.json`, `Challenge.lean` and Appendix A (same set); undefined/unused citations and references (none).
* In Lean: `#print axioms` for `cor_9_4_wild` and `cor_9_4` gives only `propext`, `Classical.choice`, `Quot.sound`. `Concentric.lean` was elaborated again unchanged: no error, two warnings (finding 10).

## Findings

No fatal finding: no false theorem, no false or vacuous hypothesis.

1. **error (text), T l.130 (after Theorem D), and Remark 10.2, 2nd paragraph.** "For circles in dimension four there are also dynamical examples, due to Cannon and Daverman and to Kwasik and Schultz" presents Kwasik-Schultz as a source of (everywhere) wild circles. Remark 10.2 says only that their circle action has a nonmanifold orbit space, and this does not make any orbit wild. The orbits are probably not wild. The nondegenerate elements of Bing's dogbone decomposition are tame arcs (Bing 1957; from memory). For a point b of B with preimage a tame arc A, `pi_1(U - b) = pi_1(preimage of U - A)` (cell-like map), so small loops near b contract near b off b, and the circle over b has 1-LC complement. This is the opposite of what Theorem D uses (arcs with non-simply-connected complement).
   *Correction, l.130:* "... there is also a dynamical example, due to Cannon and Daverman \cite{CannonDaverman}, and the existence of a wild isotopically homogeneous circle in R^4 already follows from it; see Remark 10.2." *Remark 10.2:* keep Kwasik-Schultz as a related free circle action and add "They do not claim that its orbits are wild" only if the source confirms this; otherwise "This does not say that the orbits are wild."
2. **error (documentation), `lean/README.md` l.114:** "No printed source was opened for this work" is false since the revision. Add "except Waldhausen 1968, p. 65 (read by text extraction from a scan)".
3. **error (documentation), `lean/reports/ledger.md` l.10 and column title l.20:** "**no source was opened during the formalization or its reviews**", "Form (no source opened)" contradict row 19, "the source was opened". Same exception as in 2.
4. **minor, T l.1184 (Section 12) and `lean/README.md` ("a short standard step that the paper writes out").** The list of steps "that this paper writes out" now contains "the step from a torus that projects homeomorphically to T^2 to a level torus". The paper does not write this out: its proof of Cor. 9.4 uses Cor. 3.2 (parallelism) and never mentions Prop. 3.1 or a projection. *Correction:* say so ("this last step is not needed in the text, which uses Cor. 3.2"), or add to the proof of Cor. 9.4: a torus {(x,f(x))} is moved to T^2 x {1/2} by a vertical isotopy.
5. **minor, `ledger.md` l.75-78 ("Steps of the paper that are inside a hypothesis").** Row 19 is missing (PL structure; graph to level). Row 5 is described as "capping off spheres, §2.2", which is the old text; it is now all of Lemma 2.3 (cutting along disks, doubling, cut and paste), which is not a "short" step.
6. **minor, `ledger.md` row 17, column "Paper":** "Thm. B, Cor. 9.3"; `TubularNeighborhood` is now also used for Cor. 9.4. Also l.16: "The Lean text of the remaining 20 has not changed" is no longer true of the present list (row 19); write "had not changed at review 05".
7. **minor, Lemma 2.3, Step 3 (T l.293).** "Let F x [0,1] be a collar of F in Y that meets both P and P' in C x [0,1]." Such a collar need not exist: P and P' may leave F at different angles, or meet each other near C, and then no collar contains both as the same product. Repair: "After an isotopy of T in \overline Y that is fixed on F, there is a collar ...". The class of T, T∩F and Step 2 are not affected.
8. **minor, Table 1 (T l.238), row (T5), "Used in":** only Section 5. (T5) is now also used in Lemma 2.3 ("We work in the PL category (T5)"). Row (T6) also misses Theorem C (Step 3 uses Cor. 1.3; Section 12 says so); this is older than the revision.
9. **minor, `PAPER_CHANGES.md`, R1:** "Source: author." The sentence "(For cells see also [Daverman-Venema, Example 2.7.1].)" is not in the author's text; it was added afterwards. Write "author, edited".
10. **style, `Concentric.lean`:** the import `Mathlib.Analysis.InnerProductSpace.EuclideanDist` is not needed (the file elaborates without it; the other three private imports that I removed one at a time are needed). Two warnings: l.637 unused name `z`, l.645 deprecated `mul_le_one₀`.
11. **style, `Concentric.lean`, docstrings.** `injective_of_separates`, `degree_zero`: "separates the two ends", but the statement is for two arbitrary heights `t₀`, `t₁`, one in `D` and one not. `degree_zero` says "is zero", but the statement is degree 0 on the loops at height `t₀`. `product_split` is stated for compact `R₀`, `R₁` (`R₀` nonempty and regular), not only solid tori; true but worth a word.
12. **style, T l.1190:** "In the proof of Cor. 9.4 the Lean proof shows in another way"; write "The Lean proof of Cor. 9.4 shows in another way". "So it has degree 0" is ambiguous; write "So the original map has degree 0 on the loops of the boundary torus on the first side".
13. **style, Remark 10.2:** "The map to the orbit space is proper" needs its reason: the orbits are the fibers of a circle bundle, so the map is a bundle projection with compact fiber. (For a flow all of whose orbits are merely periodic it could fail.)
14. **style, Section 12:** "not opened ..., except [Waldhausen, §3]". What was read is a text extraction of p. 65. Say "p. 65".

## Verdict per task

**1. Lemma 2.3: correct**, with the wording of finding 7. Details:
* Step 1: the difference of f and f' is a sum of spheres in a cell. A boundary of an essential curve on genus g gives g-1 or g1+g2=g with both >= 1, so the sum of squares drops strictly; sphere components have no compressing disk. Disconnected Y is handled.
* Step 2: the minimum exists by (T2). Surgery on an innermost disk of F removes the circle, keeps the class and keeps ST-surfaces. An innermost disk in T is a compressing disk of Y or its copy. Spherical boundary components are therefore disjoint from T.
* Step 3: the homotopy exists (down the collar, across E, up the collar). The orientations of P and P' are those of T, so no sign problem arises from the reflection.
* Step 4: the disk is innermost for both surfaces, so its copies miss the other surface; exactly one circle disappears, so the process ends. Surgery along an inessential circle of an annulus gives an annulus and a sphere; along a core it would give two proper disks, impossible because the circles of C* are parallel to those of C. The same argument works with C when the roles are exchanged.
* Step 5: the oriented resolution adds the classes. Only annuli are reglued, so new components have Euler characteristic 0 and are tori.
* Degenerate cases: z = 0 (empty surface), T∩F empty, Q∩Q* empty, only spherical boundary: all fine.
* (T2) for closed manifolds is enough: it is used for D and for closed components of Y only. Prop. 5.3 Step 2 is a correct application; Y need not be connected.

**2. Corollary 9.4: correct.** [Sigma] generates H_2(Q); a compression gives one sphere, which bounds a ball in Q. Cor. 3.2 from both ends gives two product regions, which must be the closures of the two components. V_s in int T_j in int V_1 gives s < 1, so all inclusions needed in both applications hold.

**3. `WaldhausenProduct`: true, not vacuous, faithful with the added steps declared in its docstring and ledger row 19.** An injective torus is incompressible; a bicollared surface is PL for some PL structure, and that structure on T^2 x I is standard up to homeomorphism. Prop. 3.1 gives a graph over all of T^2 (a closed surface that embeds in T^2 is all of it), and then a level. Witness: e(x) = (x,1/2), collar (x, 1/2 + t/(2(1+|t|))). A torus around a solid torus or in a ball is excluded by injectivity. It hides no step of the paper's own argument: separation, incompressibility and the splitting are proved in Lean. Exceptions to honesty of the documentation: findings 2-5, 14.

**4. `Challenge.lean`: only the docstring of `TorusNormZero`, the replaced hypothesis, `cor_9_4_wild` and `cor_9_4` changed.** The conclusion of `cor_9_4` is unchanged. `cor_9_4_wild` says what the paper proves ("K has a wild point").

**5. `Concentric.lean`: sound.** No forbidden token, no odd instance or notation, every private lemma is used. Findings 10, 11.

**6. Paper text: correct except findings 1, 4, 7, 8, 12-14.** The argument from the Cannon-Daverman flow to a circle in R^4 is correct if the flow is as described there: lambda is constant on orbits, so the maps form a flow; it is the identity off a compact set; wildness is local. Counts 14 / 46 / 20 / 13 / 15 are right. Introduction, Remark 10.2 and Table 2 agree on priority, except for Kwasik-Schultz.

**7. Documentation:** findings 2-6 and 9. No stale sentence found in `README.md`, `AUDIT_PROMPT.md`, `.zenodo.json`, `formalization.yaml`.

## Not checked

No printed or online source was opened: Rushing, Cannon-Daverman, Kwasik-Schultz, Teixeira, Ferry-Pedersen, Daverman-Venema, Chen-Matveyev, Gabai, Edwards, Shilepsky, Waldhausen (I used the wording given to me). That the dogbone elements are tame arcs is from memory. No `lake build`, Comparator or Nanoda run; the PDF was only searched for undefined references. Parts of the paper that did not change were not refereed again. `verification_report.md`, `RESPONSES.md` and logs were ignored as instructed.
