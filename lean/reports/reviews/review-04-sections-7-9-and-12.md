# Review 04: Sections 7, 8, 9, Section 12 and Appendix A (Agent C, checker)

Scope: the current text of `paper/Isotopically_Homogeneous_Knots_Are_Tame.tex` (time stamp 11:18, December 24, 2026), Sections 7-9 and 12, Appendix A,
Corollary 1.3 and Theorems A-C, against `Free`, `Region`, `Loops`, `Flat`, `SolidTorus`, `Main`, `Sliding`, `Conseq`, `Continua`, `ConseqDefs`, `Defs`,
`Hypotheses`, `Setup` and `Solution.lean`. All these Lean files were read in full. "Paper" line numbers are lines of the `.tex` file.

**The project changed while I worked** (11:20-11:21): `BingProblem/ArcLemma.lean` (Lemma 10.1) and a 31st hypothesis `NonSeparationBall` in `ConseqDefs.lean`
appeared. They are not used by `Solution.lean` in the compiled state that I tested. I did not review them. They make some sentences of Section 12 out of date; see finding 4.

## Summary

No fatal finding: I found no false step in Sections 7-9, and no step of Theorem A in Lean that uses a different idea from the paper.
4 serious findings, all about what the paper *says* (two of them in Section 12), and 13 minor ones.

## What was checked by machine

1. `#print axioms` for the 42 names of `comparator.json`: 42 times `[propext, Classical.choice, Quot.sound]`.
2. The hypothesis `Prop`s in the type of each of the 42 theorems were extracted by a small meta program. They agree with `ledger.md`. The table below uses this list.
3. The statements of the 42 theorems in `Challenge.lean` and `Solution.lean` agree as text up to white space. `Challenge.lean` imports only Mathlib.
4. No `sorry`, `axiom`, `admit`, `native_decide` in `BingProblem/*.lean`, `Solution.lean` (one hit for the word "axiom" in a comment). `Challenge.lean` contains 42 `sorry`, by design.
5. The replacements of `PAPER_CHANGES.md`, applied to the audited `.tex`, give the current paper up to Section 12, Appendix A, `longtable`, and blank lines. So "lists all of them" is true.
6. All `\cite` keys and all `\ref` labels exist; no `??` in the PDF.
7. A test file proves Corollary 9.6 in the paper's form (group `Γ`, continuous `s : Γ → 𝓗`) from `Paper.cor_9_6`, and `¬ Tame K → (Wild K).Nonempty` from (T6). Both compile (findings 3).

Everything else below was verified **by reading only**.

## Table

"match" = same statement, same argument. "after change" = match with the text as changed in `PAPER_CHANGES.md`.

| Paper | Lean | Verdict | Comment |
|---|---|---|---|
| §7.1 (i)-(iv), (v)-(vi) | `Closing.choices`, `Closing.region_choices`, `ForChoices` | match | Lean treats all `N₁ ⊆ N_*` deep in `N₀` and all `W' ⊆ int W`; stronger |
| §7.1, `A` compact, `∂A = S ⊔ S'` | `Nested.region`, `Nested.bdry` | match | |
| §7.1, `A` connected | `region_diff_connected` | match | |
| Prop. 7.1, Step 1, normal form of `Π∘e` | `IsTorusNbhd.normal`, `exists_matrix`, `linT_inverse` | after change | proved, not assumed |
| Step 1, Tietze, `g` | `Nested.retraction` | after change | math correct |
| Step 1, `θ∘g_* = θ` | `Nested.retraction` | after change | |
| Step 1, `ℓ∘g_* = ℓ` | none | **MISMATCH** | true, not proved in Lean, never used; finding 5 |
| Step 2 | `Nested.central` | match | |
| Step 3, `π₁(A) = Q × ⟨ξ⟩`, `Q` f.g. | `exists_kernel_retraction`, `Nested.fibration` | match | f.g. of `π₁(A)` is `RegionGroupFG` |
| Step 3, `Q ≠ ℤ/2`, onto | `Nested.fibration` | match | |
| Step 3, `∂F ≠ ∅` | inside `StallingsFibration` | hidden in a hypothesis | finding 1 |
| Step 3, `Q` free | `SurfaceGroupsFree` | match | |
| Step 4, (betti) from `χ(A) = ½χ(∂A)`, `H₃(A) = 0` | `EulerCharTori` *is* (betti) | hidden, disclosed in §12 | §2.2 names only the formula for `χ` |
| Step 4, `H₂(A) → H₂(X°)` injective, rank ≤ 1 | `Nested.h2_rank` | match | the exact sequence of the pair is inside `LocalOrientationClass`; finding 1 |
| Step 4, rank of `Q` ≤ 1 | `free_rank_le_one` | match | |
| Step 4, `Q ≠ 1` | in `Nested.product` only | match | not needed for injectivity |
| End of the proof of 7.1 | `Nested.pi_iso`, `Nested.exists_winds`; `prop_7_1` | match | |
| Remark 7.3 | `coprodI_center`, `coprod_center`, `Nested.irreducible`; `remark_7_3` | after change | math correct; "ball attached" step in `PoincareBall`; findings 1, 7 |
| Remark 7.4 | none | not formalized, disclosed | math correct |
| Cor. 7.5, `π₁(F) ≅ ℤ` | `Nested.product`; `cor_7_5` | match | |
| Cor. 7.5, everything after that | `AnnulusBundles` | hidden in a hypothesis | finding 1 |
| §7.3 | `Closing.loops_contract`, `loops_contract`; `theorem_3_6` | match | including `v₀ = β` (`IsTrackedMotion.flip`) |
| Theorem 3.6, last sentence | `oneALG_of_tracked`; `theorem_3_6_oneALG` | match | |
| Remark 7.6 | `image_cyclic`; `remark_7_6` | match | |
| §8, flat implies movable | `movable_of_flat` | match | Lean uses the whole chart; no restriction needed |
| §8, reduction to `ℝ³` | `flat_iff_movable`, `reduce_to_R3`, `flat_transfer` | match | |
| §8, choice of `v₀ < 0 < v₁` | `flat_of_movable_R3` | match | |
| §8, `N₃ → W` homotopic into `K̂` | `Closing.small_homotopic` | match | |
| Lemma 8.1, `π₁(W') ≅ π₁(W)`, cyclic | `Closing.solid_torus` | match | Lean shows `θ` is injective on `π₁(W)`; same content |
| Lemma 8.1, disk, cutting, handle | `TorusCompression` | hidden, partly disclosed | finding 1 |
| Lemma 8.1, `π₁(W₁) = 1`, `W₁` a ball | `coprod_center`, `PoincareBall`; `lemma_8_1` | match | |
| End of the proof of Theorem A | `Closing.flat`, `solidTorus_embeds`, `oneALG_transfer`; `theorem_A` | after change | |
| Remarks 8.2, 8.3 | none | not formalized | correct |
| Corollary 1.3 | `flat_of_homogeneous`; `cor_1_3`, `cor_1_3_manifold` | match | in `M`: "locally flat", disclosed |
| Cor. 9.1 | `pinned`, `wild_everywhere`; `cor_9_1` | match | "wild" is read as "has a wild point"; finding 3 |
| Theorem B, only if | `realize_iff`, `realize_endpoint` | match | |
| Theorem B, path from `id` to `g` | `circle_isotopy`, `circle_path` | after change | math correct |
| Theorem B, Case 1 | same proof as Case 2 | match | Lean does not split |
| Theorem B, Case 2, tube | `TubularNeighborhood` | hidden, disclosed in one word | finding 1 |
| Theorem B, `λ` and (thintube) | `exists_slideTube` | match | |
| Theorem B, `H`, continuity, inverse | `SlideTube.slide`, `full_est`, `full_cont`, `isotopy`; `theorem_B`, `theorem_B_endpoint` | match | Lean writes the reparametrized tube explicitly; same maps |
| Remark 9.2 | none | not formalized, disclosed | |
| Cor. 9.3, first sentence | `local_push`, `orbit_eq`; `cor_9_3` | **MISMATCH** | the paper has no proof; finding 2 |
| Cor. 9.3, second sentence | `cor_9_3_homogeneous` | match | |
| Cor. 9.4 | `cor_9_4` | match | from `NonConcentricWild` |
| Cor. 9.5 | `cor_9_5` | match | |
| Cor. 9.6 | `const_of_path`; `cor_9_6` | **MISMATCH** (form) | Lean: only for one path; not disclosed; finding 3 |
| §9.3, "extends to a flow" | none | not formalized, not disclosed | correct; finding 3 |
| Cor. 9.7, at least continuum | `KHomeo.joined_eq`, `scc_card` | match | |
| Cor. 9.7, at most continuum | `KHomeo.components` | **MISMATCH** (argument) | finding 6 |
| Cor. 9.7, not locally path connected | `KHomeo.components`; `cor_9_7` | match | slightly stronger |
| Cor. 9.8 | `action_movable`, `exists_interior`, `orbit_flat`; `cor_9_8`, `cor_9_8_orbit` | match | |
| Cor. 9.9 | `lamination`; `cor_9_9` | match | |
| Theorem C, Step 1 | `HPath`, `locPath_of_transitive` | after change | Polish group proved |
| Theorem C, Step 2 | `menger_curves`, `circle_of_transitive`; `theorem_C_intrinsic` | after change | only `t = 1` is needed |
| Theorem C, Step 3 | `theorem_C`, `theorem_C_R3` | match | in `M`: "locally flat", disclosed |

### Section 12, sentence by sentence

| Sentence (short) | Verdict |
|---|---|
| "does not prove Theorem A or Corollary 1.3 from the axioms ... alone" | true |
| "says exactly what is proved, and from what" | **not true yet**; findings 1, 3 |
| "Appendix A gives the Lean name of every numbered result" | false (Remarks 4.5, 7.2, 7.4, 8.2, 8.3, 9.2, ... are not there); finding 3 |
| list of results without hypotheses | true, all types checked |
| "All other formalized results take one or more outside theorems" | true |
| "There are thirty of them" | true for the compiled library; the source has 31 since 11:21; finding 4 |
| hypotheses of Theorem 3.6 (18) and of Theorem A (4 more) | true and complete |
| "Corollaries 9.1 and 9.6 to 9.9 use nothing more" | true for the Lean statements; finding 3 |
| Corollaries 1.3, 7.5, 9.3, 9.4, 9.5, Theorems B, C | true |
| "depend on the Poincaré conjecture" | true |
| "written from the standard textbook formulations" | **overclaim**; finding 1 |
| "checked by a second instance", "sources were not opened" | agrees with reviews 01 and 02 |
| "What is not formalized" | incomplete; findings 3, 4 |
| "Differences ...", "lists all of them" | true; wording, finding 12 |
| "It compiles without sorry" | true for the library and `Solution.lean`, not for `Challenge.lean`; finding 4 |
| `#print axioms`, 42 | true (rerun by me) |
| Comparator, Nanoda | **no record in the repository**, not verified by me; finding 4 |

### Appendix A, rows that are not exact

| Row | Truth |
|---|---|
| Corollary 1.3: "M, (T6)" | `cor_1_3_manifold` takes only M |
| Theorem C: "M, E-A-CC" | `theorem_C_R3` also takes (T6); `theorem_C_intrinsic` does not take M |
| Lemma 4.6: "fields Phi, Phi_K" | the fields are called `Φ`, `Φ_K` |
| Corollary 9.3: "M, tubes, (T6)" | `cor_9_3` does not take (T6) |
| Corollary 9.6 | only the form for one path |
| Lemma 6.6: `agree_of_same_level` | exists, takes no outside theorem; it is neither a compared theorem nor a definition, so the first sentence of the appendix does not cover it |

All other rows are right.

## Findings

### Fatal

None.

### Serious

**1. Section 12 does not say that several hypotheses contain steps that the paper proves.** Text (line 1139): "The Lean statements of the outside theorems were written from the standard
textbook formulations". About half of them are not the textbook statement but a consequence of it, and the consequence contains a step that the paper writes out. By the rule of the project
this must at least be said. It also conflicts with the next sentences ("the exact wording of the theorem is not known to us"). Absorbed steps:
`TorusNormZero` (capping, §2.2); `IntersectionPairing` (counting crossings, Prop. 5.3 Step 3); `LocalOrientationClass` (`[S_i] = ±∂γ`, Prop. 5.3 Step 5; exact sequence of the pair, Prop. 7.1 Step 4);
`StallingsFibration` (`∂F ≠ ∅`, Step 3); `EulerCharTori` (equation (betti), Step 4); `PoincareBall` (from a homotopy ball to a closed manifold and back); `TorusCompression` (cutting along `D`, the splitting of `π₁(W)`, regluing);
`AnnulusBundles` (all of the proof of Cor. 7.5 after `π₁(F) ≅ ℤ`); `TubularNeighborhood` (Case 2 of Theorem B up to the tube); `EmbeddedLoopsRigid` ("embedded loops are cyclically reduced").
None of them uses the motion, `X`, or the central element. **Fix**: replace the first two sentences after "is only as good as the hypotheses." by

```latex
The hypotheses were written in the form in which the proof uses them. Some are the textbook statements. Others are consequences of the cited theorems, and then a short standard step that this paper writes out belongs to the hypothesis and is not checked by Lean. These steps are: the treatment of spherical boundary components in (T2), \cref{sec:tools}; the count of intersection points in Step~3 and the equality $[S_i]=\pm\partial\gamma$ in Step~5 of the proof of \cref{prop:torus}; in the proof of \cref{prop:region}, the claim $\partial F\ne\emptyset$ of Step~3, and \cref{eq:betti} and the use of the exact sequence of $(X,X^\circ)$ in Step~4; attaching a ball and removing it again when (T10) is applied; cutting $W$ along the disk and attaching the handle in the proof of \cref{lem:solidtorus}; the part of the proof of \cref{cor:product} after $\pi_1(F)\cong\Z$; the construction of the tube $\varphi$ in the proof of \cref{thm:image}; and the fact that embedded loops are cyclically reduced in Step~2 of the proof of \cref{thm:continua}. None of these steps uses the motion. All hypotheses were checked by a second instance of the model that had not written the code. The printed sources were not opened for this purpose.
```

**2. Corollary 9.3 has no proof in the paper** (lines 901-903). The Lean proof is not a formality: `local_push` builds explicit homeomorphisms of the circle, and `orbit_eq` uses connectedness.
**Fix**: add after the corollary

```latex
\begin{proof}
Products and inverses of $K$-preserving isotopies are $K$-preserving isotopies, so $\Ps$ is a group. By \cref{cor:pinned} the orbit of a wild point is that point. Let $x\in K\sm\Wild(K)$, and let $J$ be the component of $K\sm\Wild(K)$ that contains $x$. If $H$ is a $K$-preserving isotopy, then the path $t\mapsto H_t(x)$ lies in $K\sm\Wild(K)$, since $H_t$ is injective and fixes $\Wild(K)$ pointwise. So $H_1(x)\in J$. Conversely, let $v\in K\sm\Wild(K)$. We identify $K$ with $\R/\Z$ and write $\|\cdot\|$ for the distance to $0$ in $\R/\Z$. Since $\Wild(K)$ is closed, there is $\eps>0$ such that $\|y-v\|\ge\eps$ for all $y\in\Wild(K)$. The function $\psi(y)=\max(0,\eps-\|y-v\|)$ has Lipschitz constant $1$. So for $|c|<1$ the maps $y\mapsto y+tc\,\psi(y)$, $0\le t\le1$, are a path in $\Homeo(K)$ that starts at $\id_K$ and fixes $\Wild(K)$ pointwise. By \cref{thm:image} it is realized by a $K$-preserving isotopy, and $H_1(v)=v+c\eps$. So the orbit of $v$ contains a neighborhood of $v$ in $K$. Hence the orbits in $K\sm\Wild(K)$ are open, and since $J$ is connected, it lies in one orbit.

Now let $K$ be ambiently homogeneous. If $K$ has a wild point, all its points are wild, and $\Ps$ acts trivially by \cref{cor:pinned}. Otherwise $K$ is tame by (T6), and \cref{thm:image} with $\Wild(K)=\emptyset$ gives all of $\Homeo_+(K)$.
\end{proof}
```

**3. "What is not formalized" is incomplete, and "every numbered result" is false** (lines 1125, 1141-1142).
(a) `cor_9_6` is not Corollary 9.6: it says that one nonconstant path in `Homeo(K)` has no continuous lift. There is no `Γ` and no map `s : Γ → 𝓗`. The step from one to the other is easy, but it is not in the library.
(b) In Lean, "wild" in Cor. 9.1, 9.3, 9.4, 9.7 means "has a wild point"; in the paper it means "not tame". The two agree by (T6), which Section 12 says these corollaries do not use.
(c) The claim after Cor. 9.6 on flows is not formalized.
**Fix (Lean, preferred for (a))**: add a compared theorem with `Γ`. This compiles as it stands (I tested it, with `topHK K := TopologicalSpace.induced (fun g => (⟨g, g.continuous⟩ : C(K, K))) inferInstance`):

```lean
theorem cor_9_6_group (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : ∀ p ∈ K, p ∈ Wild K) (Γ : Set (K ≃ₜ K)) (γ : I → Γ)
    (hγc : Continuous fun z : I × K => (γ z.1).1 z.2) (hγ : ∃ t x, (γ t).1 x ≠ (γ 0).1 x) :
    letI := topHK K
    ¬ ∃ s : Γ → KHomeo K, Continuous s ∧ ∀ (g : Γ) (x : K), (s g).1 x = g.1 x := by
  letI := topHK K
  rintro ⟨s, hs, hsg⟩
  have hc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) (fun t => (γ t).2)
    exact ContinuousMap.continuous_of_continuous_uncurry _ hγc
  have h1 := hs.comp hc
  exact Paper.cor_9_6 H hK hw (fun t => (γ t).1) hγ
    ⟨fun t => (s (γ t)).1, KHomeo.cont_apply.comp ((h1.comp continuous_fst).prodMk continuous_snd),
     KHomeo.cont_symm_apply.comp ((h1.comp continuous_fst).prodMk continuous_snd),
     fun t => (s (γ t)).2, fun t x => hsg _ _⟩
```

**Fix (paper)**: line 1125, "\Cref{sec:leanmap} gives the Lean name of every numbered result that is formalized." After the list in "What is not formalized" add

```latex
\Cref{cor:lift} is formalized for a single path: no nonconstant path in $\Homeo(K)$ lifts to a path in $\mathcal H$; the step from this to a group $\Gamma$ is immediate and is not formalized. The remark on flows after \cref{cor:lift} is not formalized. In the Lean statements of \cref{cor:pinned,cor:orbits,cor:toroidal,cor:components}, ``$K$ is wild'' means that $K$ has a wild point; this agrees with the definition in the introduction by (T6).
```

(Drop the first sentence if the Lean theorem is added.)

**4. "Checks" makes claims without a record, and some numbers are about to be wrong** (lines 1131, 1141, 1147-1148).
(a) "the tool Comparator confirms ... Nanoda accepts the proofs". There is no log and no `reports/verification_report.md` in this repository, although `lean/README.md` points to that file. (A log that I found belongs to another project.) I cannot confirm the sentence.
**Fix**: run the checks on the final commit and add the log, or delete the sentence.
(b) "It compiles without `sorry`": `Challenge.lean` contains 42 `sorry`. **Fix**: "The library and the file \texttt{Solution.lean} contain no \texttt{sorry}; in \texttt{Challenge.lean} the proofs are replaced by \texttt{sorry} on purpose."
(c) `NonSeparationBall` and `ArcLemma.lean` were added during this review. If they enter the compared statements, then "thirty", "42", "\cref{lem:arc}" under "What is not formalized", and the row of Lemma 10.1 must all change. Recount at the end.

### Minor

**5. Step 1 of Prop. 7.1 claims more than Lean proves** (line 780): "hence $\ell\circ g_*=\ell$ and $\theta\circ g_*=\theta$". Only the second half is in `Nested.retraction`, and only that is used (Step 2). The Lean docstring
("does not change the winding numbers of `ℓ` and `θ`") has the same overclaim. **Fix**: "Moreover $\Pi_1\circ g=\Pi_1$, hence $\theta\circ g_*=\theta$."; docstring: "of `θ`".

**6. Cor. 9.7, upper bound** (line 936). Paper: "$|\mathcal H|$ is at most the continuum because $\mathcal H$ is separable and metrizable". Lean uses another argument. **Fix**: "and $|\mathcal H|$ is at most the continuum, because a homeomorphism of $\R^3$ is determined by its values on a countable dense set."

**7. Remark 7.3 and Lemma 8.1, last step** (lines 801, 837). "By the Poincaré conjecture (T10), applied to $A_1$ with a ball attached to $\Sigma$, $A_1$ is a ball" needs one more fact. **Fix** in Remark 7.3:
"By the Poincar\'e conjecture (T10), $A_1$ with a ball attached to $\Sigma$ is a $3$-sphere, and the complement of an open bicollared ball in $\Sph^3$ is a ball by the Schoenflies theorem of Brown. So $A_1$ is a ball." In Lemma 8.1: "By (T10), as in \cref{rem:irreducible}, $W_1$ is a $3$-ball".

**8. Table 1, (T4)** (line 237): "Used in" lists only Prop. 5.3, but Remark 7.3 uses (T4). (T6) is also used in Cor. 9.3. **Fix**: `\cref{prop:torus,rem:irreducible}`; `\cref{cor:bing,thm:image,cor:orbits}`.

**9. Notation in Step 1 of Prop. 7.1.** `e` is the number of Lemma 4.1 (and is used in §4.5), `β` is the end of the interval `[α,β]`, `B` denotes balls. Also `Bx+β(x)` adds an element of `ℝ²` to one of `𝕋²`. **Fix**: write `j,j'` for `e,e'` and `b,b'` for `β,β'`,
and add after the display: "Here and below, elements of $\R^2$ are read modulo $\Z^2$ when they are added to elements of $\TT^2$."

**10. On (T3)** (line 251) does not contain the boundary claim that Lean has. **Fix**: after "with $\pi_1(F)\cong Q$" add "If $\partial A\ne\emptyset$, then $\partial F\ne\emptyset$, since otherwise $A$ would be a closed manifold."

**11. Theorem C, Step 2, definition of the Menger curve.** "repeatedly removing the middle ``crosses''" is not a definition. **Fix** (this is the Lean definition): "that is, the set of all $x\in[0,1]^3$ such that for each $n\ge0$ at most one of the numbers $3^nx_1,3^nx_2,3^nx_3$ has its fractional part in $(\frac13,\frac23)$."

**12. "Differences between the paper and the audited draft"** (line 1144): a reader does not know an "audited draft". **Fix**: title "Changes made during the formalization"; first sentence "During the formalization the proofs in ... of an earlier version of this paper were changed so that ...".

**13. Introduction, line 212**: "a formalization in Lean~4, which proves the main results from explicitly stated outside theorems". Theorem D is a main result. **Fix**: "which proves \cref{thm:main,thm:image,thm:continua} and \cref{cor:bing} from explicitly stated outside theorems".

**14. Appendix A.** Correct the rows listed above:

```latex
\cref{cor:bing} & \texttt{cor\_\allowbreak 1\_\allowbreak 3}; \texttt{cor\_\allowbreak 1\_\allowbreak 3\_\allowbreak manifold} & M, (T6); M\\
\cref{thm:continua} & \texttt{theorem\_\allowbreak C}; \texttt{theorem\_\allowbreak C\_\allowbreak R3}; \texttt{theorem\_\allowbreak C\_\allowbreak intrinsic} & M, E--A--CC; M, (T6), E--A--CC; E--A--CC\\
\cref{cor:orbits} & \texttt{cor\_\allowbreak 9\_\allowbreak 3}; \texttt{cor\_\allowbreak 9\_\allowbreak 3\_\allowbreak homogeneous} & M, tubes; M, tubes, (T6)\\
\cref{cor:lift} & \texttt{cor\_\allowbreak 9\_\allowbreak 6} (for one path) & M\\
```

Use $\Phi$ for the field names. Explain the abbreviations before the table: "Further abbreviations: arcs, $H_1(\R^3\sm C)=0$; MV, Mayer--Vietoris; torus, the homology of the torus; tubes, tubular neighborhoods; E--A--CC, the theorems of Effros, Anderson and Cannon--Conner; a semicolon separates the entries of several Lean theorems. The lemma \texttt{agree\_of\_same\_level} belongs to the library (namespace \texttt{BingProblem}) and is not among the compared theorems."

**15. English.** `\Cref{thm:loops,thm:main} and \cref{cor:bing}` prints "Theorem 3.6 and Theorem A and Corollary 1.3" (Remark 7.4 and twice in Section 12). **Fix**: `\Cref{thm:loops}, \cref{thm:main} and \cref{cor:bing}`. In Section 12, "coverings of a subgroup" should be "the covering space that belongs to a subgroup of $\pi_1$".

**16. Proof of Theorem B, order of the text** (line 884). "Conversely, let $(g_t)$ be a path ..." is followed at once by the construction for the last statement, with other data. **Fix**: put the construction of the path from $\id_K$ to $g$ first, as its own paragraph ("*The path from the identity.* Let $g\in\Homeo_+(K)$ fix $\Wild(K)$ pointwise. ..."), and begin the converse after it.

**17. Lean docstring of `retraction`, `README.md`.** See findings 5 and 4(a).

## Mathematics of the changed text: what I tried to break

* Step 1: closedness of the three pieces, agreement on `S` and `S'`, `Π₁∘g = Π₁` on each piece, `K̂ ⊂ int W'`: correct. Tietze applies, since `S ∪ S'` is compact and `X°` is metrizable.
* Steps 3 and 4 and the end: no circularity (Remark 7.3 uses only Step 2 and Prop. 5.3). `Q` trivial and `Q ≅ ℤ/2` are excluded correctly.
* Remark 7.3: the nonseparating case is excluded by `π₁(A) → ℤ²` onto; (T4) applies to `A₁`, which is orientable and compact. Correct up to finding 7.
* Remark 7.4: the prime summand with nontrivial group cannot be `S² × S¹`, because its group maps onto `ℤ²`; the other summands are closed by (T4); `H_i(A₁;ℚ) ≅ H_i(A;ℚ)` for `i ≤ 2` because punctured homotopy spheres are acyclic. Correct.
* Cor. 7.5: a Möbius fibre, or a monodromy that exchanges the boundary circles, gives connected `∂A`. Correct.
* §8: the factorization through `π₁(K̂)` is only up to conjugation, which is enough for "cyclic". Correct.
* Theorem B, lift: degree one and injectivity give an increasing lift; `x` and `g̃(x)` lie in `[x₀, x₀+1)` and differ by an integer. Correct. The inverse family satisfies the same estimate. Correct.
* Theorem C, Step 1: `𝒩` is open in the compact-open topology because `[0,1] × {x}` is compact. Step 2: `h_t` is bijective, so `h_t(S₁∩S₂∩S₃) = {y}`. Correct.

## Not checked

* No outside source was opened. The truth of the 30 hypotheses was judged in review 02, not again here.
* The project was not rebuilt; I used the compiled files (time stamps are later than those of all sources except the files changed at 11:21).
* Comparator, Nanoda, `verify_all.sh`: not run.
* Sections 2-6 and the Lean files for them; I used their statements only. Section 5 was looked at only to see what `LocalOrientationClass` and `IntersectionPairing` absorb.
* Sections 10 and 11 (except the sentences quoted), `ArcLemma.lean`, `NonSeparationBall`, `formalization.yaml`.
* Priority claims and the comments on the literature in Section 9.
* The four LaTeX blocks above were compiled in a copy of the paper outside the project, without errors. The short inline replacements were not compiled.
