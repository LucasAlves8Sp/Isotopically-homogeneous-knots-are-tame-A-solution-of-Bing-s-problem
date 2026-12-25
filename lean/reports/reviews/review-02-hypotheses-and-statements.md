# Review 02: hypotheses and compared statements (Agent C, checker)

Scope: the 30 named hypotheses in `BingProblem/Hypotheses.lean` and `BingProblem/ConseqDefs.lean`, the definitions they use, the 42 statements of
`Solution.lean`, `reports/ledger.md`, against `audited/Isotopically_Homogeneous_Knots_Are_Tame_revised.tex` (read in full).

**No external source was opened** (Hatcher, Hempel, Gabai, Stallings, Boyd-Wright, Edwards, Hu, Anderson, Effros, van Mill, Cannon-Conner, ...).
"Faithful" below means: agrees with the theorem as the paper quotes it and as I know it from memory. "True" means: I tried to refute the Lean text and
could instead justify it on paper. It does not mean machine-checked.

## Summary

| # | Item | Verdict | Severity |
|---|---|---|---|
| - | 30 hypotheses | no false or vacuous one found; all judged true | - |
| - | 42 statements | 28 `match`, 14 `match after paper change`, 0 `MISMATCH` | - |
| - | Problems P1, P2, P3 of review 01 | fixed in Lean (P3 still needs its paper change) | - |
| - | Problem P4 of review 01 | partly fixed; rest is Q1, Q3 | minor |
| - | Ledger table "Which compared theorems take which hypotheses" | correct for all 42 (extracted by machine) | - |
| Q1 | `theorem_A`, `cor_1_3`, `LoopInputs` docstrings do not name the Poincare conjecture | wording | minor |
| Q2 | The omissions (Theorem D, Lemma 10.1, ...) are listed only in the new `README.md` and `formalization.yaml`, not in the statement files | mostly resolved during this review | minor |
| Q3 | Ledger column "Opened?" says "standard" for adapted statements; the docstring of `StallingsFibration` describes a source whose wording the ledger calls unknown | wording | minor |
| Q4 | `section_4_closing` does not say that `X` is the space of Def. 4.2, nor give the formulas for `T` and `Phi` | undisclosed weakening | minor |
| Q5 | Ledger column "Checker" still holds placeholders `@1`..`@30` | to fill in | minor |
| Q6 | Redundant clauses in `lemma_3_1` and `lemma_4_3` | optional | cosmetic |
| Q8 | `README.md` and `formalization.yaml` cite checks whose records do not exist yet | claim without evidence | minor now, **must be true at publication** |
| Q7 | `EmbeddedLoopsRigid` has a short classical proof and need not rest on Cannon-Conner | suggestion | none |

## What was checked by machine

Throw-away files in `/tmp/c02/`; no project file was changed.

1. `Ax.lean` (imports `Solution`): for each theorem in `BingProblem.Paper` it lists the hypothesis `Prop`s in the type and the axioms. Result: 42 theorems;
   each one depends on exactly `propext, Classical.choice, Quot.sound`; the hypotheses agree with the ledger table in every row. This reads the compiled
   `Solution.olean` (newer than all sources); I did not rebuild it.
2. The 42 statements of `Challenge.lean` and `Solution.lean` agree as text, up to white space (regular-expression comparison, not elaboration).
3. `menger.py`: the predicate of `MengerCurve`, cut at 4 or 5 stages, against the usual union of closed triadic subcubes, in exact rational arithmetic, at
   49260 points including all points with coordinates `k/54`, up to order. No disagreement.
4. `T1.lean` compiles: `0 in MengerCurve`; the centre of the cube is not in it; `DimLEOne PUnit`; the empty set is not simply connected; the loop `(0,0)` is always
   null-homologous (so the exclusion in `HalfLivesHalfDies` (i) is needed); `HasDegree` determines the degree (so `TorusH2` (ii) cannot give two
   determinants for one map).

No test derived `False` from a hypothesis. That is only the absence of a found contradiction.

## Problems

### Q1. The Poincare conjecture is not named where a reader looks first

Paper, Rem. 7.4: "Theorems 3.6 and A and Corollary 1.3 do not depend on the Poincare conjecture." In Lean they do, through `LoopInputs.poincareBall`. The header
of `Challenge.lean`, the ledger and the docstring of `theorem_3_6` say so. The docstrings of `theorem_A`, `cor_1_3` and `LoopInputs` do not.
**Fix**: append to `LoopInputs`: "Contains the Poincare conjecture (`PoincareBall`)." Append to `theorem_A` and `cor_1_3`: "`MainInputs` contains the Poincare
conjecture." In the paper, say in Rem. 7.4 that the remark is not formalized and that the formal theorem uses (T10).

### Q2. What is not formalized

When I read the assigned files, none of them mentioned that Theorem D and Lemma 10.1 are absent. While I worked, `README.md` and `formalization.yaml` were added (not by me). Both now have a correct list:
Theorem D, Lemma 10.1, the last sentence of Cor. 9.7, tameness in `M`, Rem. 7.4. The yaml file also says that `prop_6_2` is only the last sentence of Prop. 6.2. **Remaining fix**: put the same list in
the headers of `Challenge.lean` (through `make_challenge.py`) and `Solution.lean`, since these are the files that are compared and may be read alone; in the README row of Prop. 6.2 write "last sentence"; and add that Lemmas
4.4 and 4.6 appear only as fields of `Closing` and that Lemmas 6.3-6.6 are not separate statements.

### Q3. Honesty of the source labels

* The ledger defines "standard" as "the standard textbook form". That is wrong for rows that are consequences or adaptations of the cited theorem: 5 `SmallRegions`, 7 `TorusH2`, 8 `TorusNormZero`, 9
  `IntersectionPairing`, 10 `HalfLivesHalfDies`, 11 `LocalOrientationClass`, 13 `SphereSplitting`, 14 `PoincareBall`, 18 `EulerCharTori`, 21 `VanKampenTorus`, 22 `TorusCompression`, 25 `AnnulusBundles`, 27
  `FlatPointsPierced`, 30 `EmbeddedLoopsRigid`. **Fix**: write "consequence, source not opened" in these rows and define the phrase.
* Rows 8, 19, 28, 29, 30 rest on research papers, not textbooks, and no agent opened them. **Fix**: "not opened".
* `StallingsFibration` says "(there: aspherical boundary components; tori are aspherical)", but the ledger says that the exact wording of Hempel 11.6 is unknown. **Fix**:
  add "The wording was taken from the paper; the source was not opened." Do the same for `CloseMapsHomotopic`, `TubularNeighborhood` and `EmbeddedLoopsRigid`.
  (`NonConcentricWild` already does this.)

### Q4. `section_4_closing` is an abstract summary

`Closing` contains every *conclusion* of Lemmas 4.4 and 4.6 (table below). It does not contain the *formulas* `T(y,t) = P(G_t y)` and `Phi(P x) = G_{tau(x)}^{-1}(x)`, and the
statement does not say that `c.X` is `ClosedUp O O_a h`. The docstring calls it a "summary" but does not say this. **Fix**: add "The structure records only the
properties; that `X` is the space of Def. 4.2 and the formulas for `T` and `Phi` are in the proof, not in the statement." No Lean change is needed.

### Q5. Placeholders

Replace `@1`..`@30` by the verdicts in the table below: "true on paper, source not opened (review 02)".

### Q6. Redundant clauses (optional)

* `lemma_3_1`: the alternative `k' = fun v => k (-v)` is unnecessary. If it holds with `w, alpha, beta`, then `k` itself works with `-w, -beta, -alpha`, and `-beta < 0 < -alpha`. So the conclusion can be
  stated for `k`, as in the paper.
* `lemma_4_3`: `ht` follows from `IsTube` and `IsCleanStep` (review 01, P4). It is equation (translate), so the statement is still right.

### Q7. An elementary proof of `EmbeddedLoopsRigid`

Suppose `f ~ g` are embedded loops in a compact metrizable `C` with `dim C <= 1`, and `x` lies in `range f` but not in `range g`. Choose an open arc `J` of `range f` around `x` that misses
`range g`. Let `u : range f U range g -> S^1` collapse the complement of `J` to a point; it is continuous, has degree `+-1` on `f` and is constant on `g`. Since `dim C <= 1`, `u` extends to
`C -> S^1` (Hurewicz-Wallman, Thm. VI.4). Then `u f ~ u g` contradicts the degrees. By symmetry the images agree. So the hypothesis is true for *all* compact metrizable `C`,
connected or not. In the paper this argument can replace the appeal to Cannon-Conner, Thm. 3.9.

### Q8. Claims ahead of their evidence

`README.md` says that the results of the last run are in `reports/verification_report.md` and `logs/`; neither exists now. `formalization.yaml` says "Comparator-checked". I found no record of a Comparator run.
**Fix**: run it and add the report, or remove the claim. The yaml sentence "The proofs follow the paper" and the file `PAPER_CHANGES.md` that it cites were not checked. I read both files only for the omissions, the
divergences and these claims; I did not check their tables line by line.

## Status of review 01

| Problem | Status |
|---|---|
| P1 `OrientationPreservingAt` | **fixed**: `InjOn f (closedBall x r)` is there, and the docstring says so. On the ball `f` is an embedding, so the degree on the sphere is the local degree at `x`, whatever the junk values are elsewhere. The counterexample of review 01 fails: near a point of the reversing piece an injective map has degree `-1`. `Orientable3` is now the usual notion. |
| P2 `cor_9_3` | **fixed**: `cor_9_3_homogeneous` is exactly the requested statement |
| P3 `cor_1_3_manifold` | **fixed in the docstring**; paper change still to be made |
| P4 | done: quotation marks of `cor_1_3`, (T9) labels, ledger exists, "since `dA` is nonempty" in `StallingsFibration`, "standard consequence" in `AnnulusBundles`, Poincare in `theorem_3_6`. Not done: Q1, Q3 |

## The hypotheses

### Details for those not reviewed before, or changed

**`ToralBoundary`.** `Fin (k+1)` makes the family nonempty. The images are disjoint embedded tori with union the frontier. The parametrizations need no orientation. For a region the
frontier is a closed surface, so each torus is a component of it. Correct.

**`StallingsFibration` (16).** Cases tried: (a) trivial kernel: `A` is irreducible with `pi_1 = Z` and toral boundary, a solid torus, and the fibre is a disk, which satisfies
`IsCompactSurface` and `SurfaceHasBoundary`. (b) The fibre is connected: `pi_1(A) -> pi_1(S^1)` is onto, so the exact sequence gives `pi_0(F) = *`. (c) `p` is homotopic to `phi`: maps to `S^1`
are classified by `H^1`. (d) `pi_1(F) = ker p_*`, as `pi_2(S^1) = 0`; the point `y` is existentially quantified. (e) `SurfaceHasBoundary F`: otherwise `A` would be a manifold without boundary,
against `frontier A` nonempty. (f) The conclusion does not say that the monodromy or the bundle is PL; this is harmless. `IrreducibleRegion` quantifies over bicollared (locally flat) spheres, and the
ball is required to be a region inside `A`: this is the usual notion. The reversed product of Mathlib's `FundamentalGroup` (`p * q = q.trans p`) does not matter for "onto", "f.g." or "isomorphic".

**`RegionGroupFG` (15).** Compact connected 3-manifold with boundary; holds without orientability. The base point is arbitrary.

**`EulerCharTori` (18).** `chi(A) = chi(dA)/2 = 0`, `b_0 = 1`, `b_3 = 0`, hence `b_1 = b_2 + 1`. `Module.finrank` over `Z` is the free rank, so torsion in `H_1` does no harm, and
the finiteness clauses exclude the junk value `0` of `finrank` for infinite rank. The `Z`-module on `Additive (Abelianization _)` is the canonical one; a `Z`-module structure on an additive group is unique.
Solid torus: `1 = 0 + 1`. `T^2 x I`: `2 = 1 + 1`. This hypothesis *is* the paper's equation (betti), Step 4 of Prop. 7.1, and not only the cited theorem.

**`EffrosTheorem` (28).** `X` is nonempty because `x : X` is given; compact metrizable gives second category. Neighbourhood of `1` to neighbourhood of `x` is the definition of micro-transitive.

**`DimLEOne`.** Finite open covers, finite open refinement, no three members with different indices meet: covering dimension at most one. Repeated members only make a refinement
worse, so indexing is harmless. The empty cover of the empty space is covered by `m = 0`. For a connected space with two points, "at most one" is "one".

**`MengerCurve`.** This is the standard universal curve. The triadic cube is divided into 27 and the 7 subcubes with at least two middle digits go, at every stage. At a triadic rational coordinate one
can choose the expansion with no digit `1` from the ambiguous place on, and this choice is simultaneously best for all coordinates. So a point lies outside the union of closed subcubes iff two coordinates
have `fract (3^n v_i)` in the *open* middle third at the same `n`. That is the Lean condition; `v_i = 1` has `fract = 0` and is kept. Confirmed by the numerical comparison above.

**`AndersonCurves` (29).** Homogeneous, locally connected, compact, metrizable, connected, with two points, dimension at most one. Both alternatives occur. Correct.

**`EmbeddedLoopsRigid` (30).** True, see Q7.

**`TorusNormZero` (8), `LocalOrientationClass` (11)** were tried again with disconnected `X`, `Y`, `W`. If `C` lies in a closed component of `X`, then `g = 0`, and a torus that bounds another part of `W` is
null-homologous off `C`, which is consistent.

### Does a hypothesis contain a step of the paper's own argument?

None contains a step that uses the motion, the closed-up manifold or the central element. The following contain short standard steps that the paper writes out in its proof:

| Hypothesis | Step absorbed |
|---|---|
| `TorusNormZero` | capping off spheres, section 2.2 (disclosed) |
| `IntersectionPairing` | "crosses exactly once" in Prop. 5.3, Step 3 (disclosed) |
| `LocalOrientationClass` | `[S] = d[W,S] = +- d(gamma)` in Prop. 5.3, Step 5 (disclosed) |
| `EulerCharTori` | equation (betti) (disclosed) |
| `StallingsFibration` | `dF` nonempty (disclosed) |
| `TorusCompression` | cutting along the disk and regluing the handle, Lemma 8.1 (disclosed) |
| `AnnulusBundles` | nearly the whole proof of Cor. 7.5 after Steps 3-4 (argument given in the docstring) |
| `TubularNeighborhood` | first half of Case 2 of Theorem B |
| `EmbeddedLoopsRigid` | "embedded loops are cyclically reduced", Theorem C, Step 2 (disclosed) |

The paper's table of black boxes should list these forms, or refer to the ledger.

### Verdicts

| # | Name | True? | Faithful? | Remarks |
|---|---|---|---|---|
| 1 | `NonSeparation` | true | yes, special case | `C` empty is fine; the complement is nonempty |
| 2 | `KnotComplementH1` | true | yes | wild `K` allowed; `[Y,S^1] = Hom(H_1,Z)` for manifolds |
| 3 | `ArcComplementH1` | true | yes | point at infinity does not change `H_1` |
| 4 | `MayerVietorisH1` | true | yes | order and sign are harmless in the abelianization |
| 5 | `SmallRegions` | true | consequence | empty frontier allowed |
| 6 | `CloseMapsHomotopic` | true | yes, wording unknown | true for every `Z` |
| 7 | `TorusH2` | true | consequence | determinant with the right sign |
| 8 | `TorusNormZero` | true, relative to Gabai's theorem | consequence | parallel copies and orientation go into `m`, `e i` |
| 9 | `IntersectionPairing` | true | consequence | |
| 10 | `HalfLivesHalfDies` | true | consequence | **was false in review 01, now repaired** |
| 11 | `LocalOrientationClass` | true | consequence | `g = 0` possible and consistent |
| 12 | `CoveringOfSubgroup` | true | yes | |
| 13 | `SphereSplitting` | true | consequence | orientability not needed |
| 14 | `PoincareBall` | true | consequence | Poincare conjecture plus Brown |
| 15 | `RegionGroupFG` | true | yes | |
| 16 | `StallingsFibration` | true | yes, plus `dF` nonempty | wording of Hempel 11.6 unknown |
| 17 | `SurfaceGroupsFree` | true | yes | disk has rank 0; nonorientable surfaces fine |
| 18 | `EulerCharTori` | true | consequence | equation (betti) |
| 19 | `BoydWright` | true, relative to the source | yes, weakest variant | the 1-ALG premise is the strongest variant |
| 20 | `InvarianceOfDomain3` | true | yes | |
| 21 | `VanKampenTorus` | true | consequence | the torus is a boundary component of both pieces |
| 22 | `TorusCompression` | true | consequence | |
| 23 | `LocallyFlatIsTame` | true | yes | |
| 24 | `TubularNeighborhood` | true | consequence | empty `J` fine; noncompact case not compared with Moise |
| 25 | `AnnulusBundles` | true | consequence | Moebius fibre has connected `dA`, so it is excluded |
| 26 | `NonConcentricWild` | true | yes, as the paper quotes it | proof in review 01 checked again |
| 27 | `FlatPointsPierced` | true | consequence | the sign is absorbed by the existential `lam` |
| 28 | `EffrosTheorem` | true | yes, special case | |
| 29 | `AndersonCurves` | true | yes | |
| 30 | `EmbeddedLoopsRigid` | true | consequence | elementary proof in Q7 |

## Lemmas 4.4 and 4.6 in `Closing`

| Paper | Field | Expressed? |
|---|---|---|
| 4.4: `T` well defined and continuous on `V x R/Z` | `T`, `T_zero` | yes; formula `T(y,t) = P(G_t y)` omitted, only `t = 0` |
| 4.4: `T^{-1}(K^) = (V n K) x R/Z` | `T_mem` | yes |
| 4.4: degree 1 of `theta^ (T(y, .))` for every `y` | `T_deg` | yes |
| 4.6: `Phi : X -> B(a,r)` continuous, `Phi^{-1}(K) = K^` | `Phi`, `Phi_mem`, `Phi_K` | yes; formula omitted |
| 4.6: `Phi P` homotopic to the inclusion `V \ K -> B(a,r) \ K` | `fold`, `fold_mem`, `fold_K`, `fold_zero`, `fold_one` | yes; stronger, the homotopy lives on all of `V` and preserves `K` and its complement |
| after 6.3: `T(., s)` embeds a smaller ball for all `s` | `T_emb` | yes (extra field) |

So `Closing` expresses the content (all conclusions) of both lemmas, not the constructions. See Q4.

## The 42 statements

"Relative" statements all name their hypotheses in the docstring, and no statement that takes a hypothesis `Prop` is called unconditional. The ten marked "Unconditional" take none.

| Statement | Verdict | Remarks, or paper change |
|---|---|---|
| `theorem_A` | match | relative to `MainInputs`; Q1 |
| `cor_1_3` | match | Q1 |
| `cor_1_3_manifold` | match after paper change | say "locally flat at every point, hence tame by (T6) in `M`" |
| `theorem_B` | match | `g` jointly continuous = path in `Homeo(K)`, as `K` is compact |
| `theorem_B_endpoint` | match | |
| `theorem_C` | match after paper change | same as `cor_1_3_manifold`: conclusion "simple closed curve, locally flat at every point"; `M : Type` only (universe 0), harmless |
| `theorem_C_R3` | match | conclusion "tame" |
| `theorem_C_intrinsic` | match | the unnumbered statement after Step 2; better to number it in the paper |
| `lemma_2_1` | match | |
| `lemma_2_2` | match | |
| `lemma_3_1` | match | Q6 |
| `lemma_3_2` | match | |
| `lemma_3_3` | match | the open-embedding form |
| `lemma_3_3_injective` | match | the paper's form |
| `lemma_3_5` | match | (a) and (b) together; `r'` before `v_0, v_1` |
| `theorem_3_6` | match | "linking number 0" = null-homologous in the complement of `K` |
| `theorem_3_6_oneALG` | match | |
| `sec_4_1_orientation` | match | |
| `sec_4_1_translate` | match | |
| `lemma_4_1` | match | |
| `lemma_4_3` | match | Q6 |
| `section_4_closing` | match after paper change | Q4; add a summary statement to Section 4 and move the `V'` remark there |
| `eq_4_alpha` | match after paper change | replace `nu = l u theta` by the map `(l,theta)` to the torus |
| `lemma_5_2` | match after paper change | "neighbourhood" = region with connected interior and nonempty frontier; deep = zero in `H_2(int N)`; `X` need not be connected |
| `prop_5_3` | match after paper change | the same two definitions |
| `lemma_6_1` | match after paper change | state it as "`zeta` commutes with every `P w`"; centrality in `Lambda` follows since these generate |
| `prop_6_2` | match after paper change | keep only the last sentence as the statement, or say that the lift is not formalized |
| `prop_7_1` | match after paper change | see `ForChoices` |
| `remark_7_3` | match after paper change | state as a lemma; proof by `SphereSplitting` |
| `cor_7_5` | match after paper change | see `ForChoices` |
| `remark_7_6` | match | |
| `lemma_8_1` | match after paper change | needs a fixed linking class `lam`; holds for every `Closing`; Section 5 definitions |
| `cor_9_1` | match | |
| `cor_9_3` | match | orbits of `{F_1}`; components as `connectedComponentIn` |
| `cor_9_3_homogeneous` | match | "induces all of `Homeo_+(K)`"; the converse inclusion is `theorem_B_endpoint` |
| `cor_9_4` | match | |
| `cor_9_5` | match | |
| `cor_9_6` | match after paper change | path form; it implies the form with `Gamma` by composing `s` with the path; disclosed |
| `cor_9_7` | match after paper change | mark the sentence on Bothe's knot as not formalized; `pathComponent h` not a neighbourhood of `h` is stronger than "not locally path connected at `h`" |
| `cor_9_8` | match | needs only a group with a topology |
| `cor_9_8_orbit` | match | `hn` redundant |
| `cor_9_9` | match | |

**`Closing.ForChoices`.** It says: there is `N_*` in `int N_0` such that `P W W'` holds for *every* `N_1` in `N_*` that is deep in `N_0`, every `W` in `int N_1` and every `W'` in `int W`, both as in Prop. 5.3. The paper's
choices (i)-(vi) also use `N_2`, `N_3`, `N_4`; they serve only to find `W` and `W'`. So the Lean form covers the paper's choices and is stronger. It is not vacuous: `lemma_5_2` gives `N_1` and `prop_5_3` gives `W`, `W'` for a linking class
`lam` (`prop_7_1`, `remark_7_3`, `cor_7_5` also allow other `lam`, where there may be no such `W`; harmless). Paper change: state 7.1, 7.3, 7.5 in this form.

## Not checked

* No external source was opened. No page or theorem number was verified, except that authors, journals and years in the docstrings agree with `references.bib`.
* The truth of the hypotheses was judged by hand, not in Lean.
* The proofs in the library were not reviewed. I rely on the compiled files and on the axiom list.
* The project was not rebuilt; Comparator and `nanoda` were not run.
* Theorem D, Lemma 10.1, the sentence on Bothe's knot and the priority claims were not assessed.
