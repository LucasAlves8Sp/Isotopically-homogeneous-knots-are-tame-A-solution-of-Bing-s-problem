# Final review: the paper (PDF) against the Lean code (Agent C, checker, fresh instance)

State reviewed: PDF of 11:27 and `.tex` of 11:26 (36 pages), Lean sources of 11:21-11:26, `Challenge.lean` first in its version of 11:27, then in that of 11:30, December 24, 2026.
The checker wrote neither the paper nor the code. Only this file was added to the project.

## Summary

* **Fatal: none open.** One fatal defect (N1: `Challenge.lean` did not compile) was found in the version of 11:27. It was repaired by someone else at 11:30, while I worked. I checked the repair.
* **Serious: 2 open.** N2: Table 1 of the PDF is unreadable, and rows (T8)-(T10) are cut off at the bottom of page 35. N3: two sentences on Comparator and Nanoda had no record when I finished.
* **Minor: 13** (N4-N16).
* 44 statements: **44 match, 0 `MISMATCH`**. For 17 of them the Lean form differs from the words of the paper; the difference is said in Section 12, Appendix A or the docstring (docstring only: see N6).
* All findings of reviews 02, 03 and 04 that asked for a correction were corrected, except the two that wait for the verification run, the ledger row 31, and small remains (N4, N5, N7, N8).
* The new proof of Lemma 10.1 is correct, and the Lean proof is the same proof. `NonSeparationBall` (#31) is true as stated.

## What was checked by machine

1. `Challenge.lean` (11:27) gives three errors in Lean (N1). The version of 11:30 equals, byte for byte, the file that I got from my own repair of the generator, and it compiles.
2. **`Challenge` and `Solution` have the same statements.** For both modules I printed the types of the 44 theorems and the types and values of all definitions of the project that they reach (210 constants). After
   removal of the module names in hygienic binder names there is no difference. This is not a Comparator run and does not replay proofs.
3. For each of the 44 theorems, from `Solution.olean` (11:27, later than all sources at that time): the axioms are exactly `propext`, `Classical.choice`, `Quot.sound`; the hypotheses in the type agree with `ledger.md`, `lean/README.md`,
   `formalization.yaml` and Appendix A in **every** row. Ten theorems take none. 18 + 4 + 9 = 31 hypotheses.
4. `check_sources.py`: 0 errors.
5. `PAPER_CHANGES.md`: applied in order to the audited `.tex`, the entries give the current `.tex` up to white space, the sentence of entry 60, `longtable`, Section 12 and Appendix A. Old texts 1-59 all occur in the audited file.
   So the file is complete. Title, running head, abstract, author data, Section 11.3 and "Use of artificial intelligence" are identical.
6. Environments compared one by one: the changed statements are Lemma 4.4, Definition 5.1, Proposition 5.3, Lemmas 6.5 and 6.6, as the file says, and Remarks 7.3 and 7.4 (entries 33, 34, 44, 58). No theorem or corollary changed. Order and labels are the same.
7. The Lean names quoted in the documents were searched in the sources (N7, N10).
8. The repair of N2 was compiled in a copy: 36 pages, Table 1 complete on page 6, Tables 2 and 3 on pages 29 and 30, no "Float too large", no undefined references.
9. A small Lean test: `NonSeparationBall` implies that an arc has empty interior, so it is not trivially true.

**By reading only:** the comparison of each statement with the PDF, the mathematics, and the truth of hypothesis #31.

## The 44 statements

"m" = `match`. "m*" = `match (form disclosed in Section 12 / Appendix A / docstring)`. Hypotheses are as in Appendix A and are not repeated.

| # | Lean | PDF (short) | Lean (short) | Verdict |
|---|---|---|---|---|
| 1 | `theorem_A` | "locally flat at p if and only if p is locally movable" | `LocallyFlatAt K p ↔ LocallyMovable K p` for `IsOneManifold K`, `IsInteriorPoint K p` | m |
| 2 | `cor_1_3` | "Every isotopically homogeneous simple closed curve in R^3 is tame" | `IsSimpleClosedCurve K → IsotopicallyHomogeneous K → Tame K` | m |
| 3 | `cor_1_3_manifold` | "The same holds ... in any 3-manifold" | `∀ p ∈ K, LocallyFlatAt K p` | m* (flat, not tame) |
| 4 | `theorem_B` | "H_t restricted to K is g_t ... iff every g_t fixes Wild(K) pointwise" | `(∃ F, ∀ t x, F.at t x = g t x) ↔ ∀ t w, w ∈ Wild K → g t w = w` | m |
| 5 | `theorem_B_endpoint` | "iff g in Homeo_+(K) and g(w)=w" | the same with `PreservesCircleOrientation` | m |
| 6 | `theorem_C` | "then C is a tame simple closed curve" | `IsSimpleClosedCurve C ∧ ∀ p ∈ C, LocallyFlatAt C p` | m* (flat, not tame) |
| 7 | `theorem_C_R3` | the same in R^3 | `IsSimpleClosedCurve C ∧ Tame C` | m |
| 8 | `theorem_C_intrinsic` | text after Step 2: "homogeneous under homeomorphisms in the path component of the identity" | paths `h` with `h 0 = id`, `h 1 x = y`; then `S1 ≃ₜ C` | m |
| 9 | `lemma_2_1` | chart `ψ`, curve `K'`, equal near `p'`, `p'` movable | the same with a neighbourhood `N` | m |
| 10 | `lemma_2_2` | "B∖K is path connected, and there is a loop c ... lk = 1" | the same, for every linking class `lam` | m |
| 11 | `lemma_3_1` | motion of some `p_0`, track `κ(w_t)`, interval `[α,β]`, `α<0<β` | `IsTrackedMotion` for `κ` or `v ↦ κ(-v)` | m (reversal is in the paper's proof) |
| 12 | `lemma_3_2` | `|x-q_t|<r'` implies `|H_sH_t^{-1}(x)-q_s|<r` | the same with `x = H t y` | m |
| 13 | `lemma_3_3` | "D is open ... continuous in both variables together" | the same for open embeddings | m* |
| 14 | `lemma_3_3_injective` | the same for injective maps | the same, from invariance of domain | m |
| 15 | `lemma_3_5` | (a), (b); `r'` depends "only on r and the motion" | `∃ r'`, then `∀ v₀ v₁`, clean step with both properties | m |
| 16 | `theorem_3_6` | "every loop in B(a,ρ)∖K with linking number 0 ... null-homotopic in B(a,r)∖K" | `NullHomologous` in `Kᶜ` → `Nullhomotopic` | m |
| 17 | `theorem_3_6_oneALG` | "In particular R^3∖K is 1-ALG at a" | `OneALG K (κ v₀)` | m |
| 18 | `sec_4_1_orientation` | "Each G_τ preserves the orientation" | `OrientationPreservingAt (G τ) y` | m |
| 19 | `sec_4_1_translate` | eq. (3) `h(κ(v)) = κ(v+L)` | the same for the new `κ'` | m |
| 20 | `lemma_4_1` | `e`, `O`, `θ` with (O1)-(O3) | `IsTube` | m |
| 21 | `lemma_4_3` | oriented manifold, `P` local homeomorphism, `θ^`, `K^` a simple closed curve | the same; `q` is the inverse of `θ^` on `K^` | m |
| 22 | `section_4_closing` | Lemmas 4.3, 4.4, 4.6 | existence of `Closing` | m* |
| 23 | `eq_4_alpha` | eq. (12): `<ν,(f_c)_*[T^2]> = ±1` | `H2map (Π ∘ f) x = x` | m* |
| 24 | `lemma_5_2` | "contains arbitrarily small neighborhoods that are deep in N" | `∃ N' ⊆ U, IsNbhd N' ∧ Deep N' N` | m |
| 25 | `prop_5_3` | torus `S`, region `W`, `(ℓ,θ)` isomorphism on `H_1(S)` | `IsTorusNbhd`, on `π₁(𝕋²)` | m* |
| 26 | `lemma_6_1` | "ζ is central in Λ" | `ζ` commutes with each `P∘ω` | m* |
| 27 | `prop_6_2` | "Consequently, for each x ... Λ_x ... central element ζ_x" | the same; lift not exported | m* |
| 28 | `prop_7_1` | "(ℓ,θ): π_1(A) → Z^2 is an isomorphism" | bijective, `ForChoices` | m* |
| 29 | `remark_7_3` | "A is irreducible" | `IrreducibleRegion`, `ForChoices` | m* |
| 30 | `cor_7_5` | "A is homeomorphic to T^2 x [0,1]" | the same, `ForChoices` | m* |
| 31 | `remark_7_6` | "so it is infinite cyclic" | range `≃* Multiplicative ℤ` | m |
| 32 | `lemma_8_1` | "Every W as in (iii) ... is a solid torus" | the same for all `W ⊆ int N₁`, `N₁ ⊆ N_*` deep in `N₀` | m |
| 33 | `cor_9_1` | "H_t(w)=w ... H_t restricted to K = id" | the same | m* ("wild") |
| 34 | `cor_9_3` | "the single wild points and the components of K∖Wild(K)" | the same with `connectedComponentIn` | m* ("wild") |
| 35 | `cor_9_3_homogeneous` | second sentence | the same | m* ("wild") |
| 36 | `cor_9_4` | toroidal knots, both conclusions | the same | m |
| 37 | `cor_9_5` | "pierces no disk" | the same | m |
| 38 | `cor_9_6` | the step in the proof of Cor. 9.6 | one path | m* |
| 39 | `cor_9_6_group` | "no continuous map s: Γ → H with s(γ) on K = γ" | the same; `Γ` any subset | m* (topology of `𝓗`, N6) |
| 40 | `cor_9_7` | "cardinality of the continuum ... not locally path connected at any point" | the same, slightly stronger | m* (last sentence absent; N6) |
| 41 | `cor_9_8` | moved by an element of the path component of 1 | the same | m |
| 42 | `cor_9_8_orbit` | "every orbit ... that is a 1-manifold is locally flat" | the same | m |
| 43 | `cor_9_9` | "the local leaf of p is locally flat at p" | the same | m |
| 44 | `lemma_10_1` | "a loop in V∖α that is not null-homotopic in R^m∖α" | closed path `p` with values in `V`, `¬ p.Homotopic refl` | m |

## New items that had not been reviewed

**Lemma 10.1, paper.** Correct. `δ` exists since `α` is compact. All four edges of a small square lie in the ball of radius `3δ` around `f(s_i,t_j)`, so `6δ` is enough. The left, top and right sides lie in the ball
of radius `2δ` around `λ(0)`, because `f = λ(0)` there; their composition is a closed path at `λ(0)`. The needed paths exist because `B∖α` is path connected.

**Lemma 10.1, Lean (`ArcLemma.lean`).** The same proof: `exists_scale` (the number `δ`), `exists_row` and `exists_classIn` (points and paths, same radii `δ`, `2δ`), `row_step` and `compSeq_ladder` (squares in balls of radius `6δ`),
`hrows` (row by row, first row = `λ`), end in a ball of radius `6δ` around `λ(0)`. The only difference is bookkeeping: squares are composed row by row in the fundamental groupoid.

**`NonSeparationBall` (#31): true on paper.** `B∖α` is the complement in the connected `m`-manifold `B` of the relatively closed set `B∩α`, whose dimension is at most `1 ≤ m-2`; so it is connected. It is open in `ℝᵐ`, hence path connected.
It is nonempty, because `α` has empty interior. The cases `B∩α = ∅`, `B` containing `α`, and an end point or a wild point in `B` are covered. `m ≥ 3` is needed (it fails for `m = 2`) and is assumed. It contains no step of the
paper. It is a special case of the cited theorem.

**`cor_9_6_group`.** Correct. `Γ` need not be a subgroup, which is more general. The topology of `Homeo(K)` is that of `C(K,K)`, the usual one for compact `K`. See N6 for `𝓗`.

**Changed passages of the paper, read line by line, no error found:** Lemma 2.1 (first paragraph), Lemma 3.1, Lemma 3.3, Section 4.1 (orientation, Monotonicity, Reparametrization), Lemma 4.4, Lemma 4.6, Lemma 5.2, Prop. 5.3 Steps 1-5, all of Section 6,
Prop. 7.1 Steps 1-4, Remarks 7.3 and 7.4, Cor. 7.5, Section 8, the proof of Theorem B in its new order, Cor. 9.3, Cor. 9.7, Theorem C, Lemma 10.1. I compared the Lean text again for `IsMotion.trim`, `hmono`, `reparam_exists`, `local_push`,
`orbit_eq`, `const_of_path`, `KHomeo.components`: same arguments as in the paper.

## Status of the earlier findings

| Finding | Status |
|---|---|
| Review 02, Q1-Q4 | done |
| Q5 | done, except row 31 (N4) |
| Q6, Q7 | optional, not done; no harm |
| Q8 | open until the verification run is recorded (N3) |
| Review 03, F1-F16 | done, all correct |
| Review 04, 1-3 | done |
| 4(a) | open (N3); 4(b), 4(c) done |
| 5-17 | done. Finding 8 caused the layout defect N2 |

## New findings

### Fatal (found, and repaired by others during the review)

**N1. `Challenge.lean` of 11:27 did not compile.** Lean: `618:5: unknown namespace 'ball'`; `948:48: unexpected token '/--'; expected term`. Two errors in `scripts/make_challenge.py`:
(a) the search for `open` lines also took a docstring line that began with "open ball. Source: ..."; (b) the statement of `cor_9_6_group` was cut at `letI : ... :=`, so the conclusion was missing.
`make_challenge.py --check` and `check_sources.py` do **not** detect such an error; only `lake build Challenge` does. At 11:30 (b) was repaired in the script and (a) by rewrapping the docstring. The result is correct.
Remaining (minor): (a) can come back. **Fix**, line 17 of `make_challenge.py`:

```python
    opens = re.findall(r"^open .*$", s[:s.index("namespace BingProblem\n")], re.M)
```

### Serious

**N2. Table 1 is unreadable (PDF, page 35; `.tex`, line 230).** Change 56 made the last cell of (T6) long. The last column has type `l`, so the column "Statement" is only a few words wide, the table is 380pt higher than the page (LaTeX:
"Float too large for page"), **rows (T8), (T9), (T10) are missing in the PDF**, and Tables 1-3 all come after the references. **Fix** (compiled: Table 1 on page 6, complete):

```latex
\begin{tabularx}{\textwidth}{@{}l>{\raggedright\arraybackslash}X>{\raggedright\arraybackslash}p{4.1cm}>{\raggedright\arraybackslash}p{3cm}@{}}
```

Add to entry 56 of `PAPER_CHANGES.md`: "The last column of the table now has a fixed width."

**N3. Section 12, "Checks" (`.tex`, line 1158), and `formalization.yaml` ("Comparator-checked").** "the tool Comparator confirms that the library proves exactly these statements, and the independent type checker Nanoda accepts the proofs" had no record
when I finished; with the `Challenge.lean` of 11:27 it was false. A run was in progress; its build, the build of `Challenge` and the axiom check had passed. **Fix**: keep the sentences only if that run ends without error for the *final* files. Otherwise write:
"Comparator and Nanoda were not run on the final version."

### Minor

**N4. `ledger.md`, row 31**: replace `@31` by `true on paper (final review)`.

**N5. `ledger.md`, other places.** Row 11: "Prop. 7.1, Step 3" should be "Step 4". Row 17: "Prop. 7.1, Step 4" should be "Step 3". In "Steps of the paper that are inside a hypothesis" one step of Section 12 is missing, and one is incomplete:
write "11 (`[S] = ±∂γ`, Prop. 5.3, Step 5; the exact sequence of the pair, Prop. 7.1, Step 4), 14 (attaching a ball and removing it again, Remark 7.3)".

**N6. Section 12, "Form of the statements": the topology of `𝓗` is not mentioned.** The paper uses the compact-open topology; Lean uses the one generated by `h` and `h⁻¹`. They agree by Arens, but this is used and not proved. **Fix**, add:
"In \cref{cor:lift,cor:components} the topology of $\mathcal H$ is the compact-open topology for $h$ and $h^{-1}$ together; for $\R^3$ this is the same as the compact-open topology \cite{Arens46}, which is not proved in Lean." Add the same to `fidelity` in `formalization.yaml`.

**N7. `PAPER_CHANGES.md`.** Entry 39: "Table 2, third row" should be "Table 3, third row". Entry 60: "§1.6" should be "§1.5". Entry 46: `exists_trackedMotion` does not exist; the name is `tracked_motion_exists`.
First paragraph: "Every change below was made so that ..." is not true for entries 41, 42, 51, 58; write "Almost every change below ...; a few only correct notation or wording."

**N8. `AUDIT_PROMPT.md`.** (c) says "Lemma 10.1 and Theorem D, which are **not** formalized". Lemma 10.1 is formalized. **Fix**: "Lemma 10.1 (formalized from (T7)) and Theorem D, which is **not** formalized". (a): `IsTame` should be `Tame`, and `Region` should be `IsRegion`.

**N9. `formalization.yaml`, `status.scope`**: "Not formalized: ... Remark 7.4 (avoiding the Poincare conjecture) and the other remarks" is false, since Remarks 7.3 and 7.6 are formalized. **Fix**: "... and the other remarks except 7.3 and 7.6".
Also, `sources[0].license: "unknown"`: `LICENSE.md` says CC BY 4.0. **Fix**: `"CC-BY-4.0"`.

**N10. Lists of what is not formalized, in `README.md` and in the headers of `Challenge.lean` and `Solution.lean`.** `README.md` omits the other remarks (9.2, 10.3, the remark on flows). The headers omit them and also "tameness in manifolds other than R^3". **Fix** for the headers:
"Not formalized: Theorem D; the last sentence of Corollary 9.7; tameness (as opposed to local flatness) in 3-manifolds other than `ℝ³`; the remarks except 7.3 and 7.6." In `README.md` replace "Remark 7.4" by "the remarks except 7.3 and 7.6".

**N11. `README.md`**: "Corollaries 7.5 and 9.1–9.9": there is no Corollary 9.2; Remark 9.2 is not formalized. **Fix**: "Corollaries 7.5, 9.1 and 9.3–9.9".

**N12. Proof of Corollary 9.9 (`.tex`, line 962)**: "we may assume that the track of $p$ is not constant on any interval $[0,\eps]$" is the wording of the old Lemma 2.1. **Fix**: "we may assume that $H_t(p)\neq p$ for all $t>0$."

**N13. Caption of Table 1**: "Results used in the proof of Theorem A". (T6) is not used there, as the table itself says. **Fix**: "Results used in the proof of \cref{thm:main} and of its consequences." In Section 2.2: "in the proof of \cref{thm:main} and, for (T6), of its consequences".

**N14. Remark 7.3**: "by Brown's Schoenflies theorem" has no reference, and "Brown" is not in the bibliography. **Fix**: add M. Brown, *A proof of the generalized Schoenflies theorem*, Bull. Amer. Math. Soc. **66** (1960), 74-76 (data from memory; check them), and cite it.

**N15. `lemma_3_1`, `lemma_4_1`, `sec_4_1_translate` and others have the hypothesis `IsCompact K`** instead of "simple closed curve". This is weaker, so the Lean statements are more general. No action is needed.

**N16. `formalization.yaml`, `project.description`**: "10 of the 44 compared statements have no hypothesis: the construction of the closed-up manifold, of the periodic family ..., and of the folding map". The ten also contain Lemma 6.1. **Fix**: add "and Lemma 6.1".

## Section 12, Appendix A and the other documents: result

* Section 12: every sentence is true except as said in N3, and incomplete as said in N6. The lists of hypotheses (18, +4, +9) are complete and correctly assigned; the list of absorbed steps is complete.
* Appendix A: every row is right.
* `README.md`, `lean/README.md`, `.zenodo.json`, `AI_DISCLOSURE.md`: numbers 44, 31, 10 are right. Nothing presents Theorem A or Corollary 1.3 as unconditional in the documents about Lean. Except for N10 and N11 no false sentence was found.
* Layout: all 36 pages were looked at in small size, the changed ones partly in larger size. Except for N2 no defect was seen: no `??`, no text in the margin, the table of Appendix A breaks correctly. No English mistake was found in the changed text.

## Not checked

* No printed source was opened. The truth of hypotheses 1-30 was not judged again (review 02).
* The Lean proofs were not read, except `ArcLemma.lean`, `Solution.lean` and the seven lemmas named above. For the rest I rely on the compiled files, the axiom check and reviews 03 and 04.
* I did not rebuild the project and did not run Comparator, Nanoda or `verify_all.sh`. `reports/verification_report.md` and `logs/` did not exist yet; as told, I do not count that as a finding.
* Theorem D, the questions of Section 11, the comments on the literature and the claims of priority were read, not verified.
* `verify_all.sh` and `ci.yml` were not reviewed.
