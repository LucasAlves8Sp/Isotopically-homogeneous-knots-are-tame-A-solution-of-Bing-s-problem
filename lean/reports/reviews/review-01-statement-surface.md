# Review 01: statement surface (Agent C, checker)

Scope: `BingProblem/Defs.lean`, `Hypotheses.lean`, `Setup.lean`, `ConseqDefs.lean`, `scripts/statements_core.lean`,
against `audited/Isotopically_Homogeneous_Knots_Are_Tame_revised.tex` (read in full). Theorems C, D and Lemma 10.1 are
not on the surface and were not reviewed.

Method: reading and pencil-and-paper checking only. Nothing was compiled. **No external source (Hatcher, Hempel, Gabai,
Boyd-Wright, Edwards, Hu, Lewis, ...) was opened**; remarks on what a source states are from memory. Conventions of the
pinned Mathlib were read in `FundamentalGroup.lean`, `SingularHomology/Basic.lean`, `PartialEquiv.lean`,
`Covering/Basic.lean`.

## Summary

| # | Item | Verdict | Severity |
|---|---|---|---|
| P1 | `OrientationPreservingAt`, `Orientable3` | **MISMATCH**; makes `HalfLivesHalfDies` **false**, hence `LoopInputs` and `MainInputs` refutable | critical |
| P2 | `cor_9_3` | **MISMATCH**: second sentence of Cor. 9.3 is missing, and the docstring does not say so | minor |
| P3 | `cor_1_3_manifold` | match after paper change (concludes locally flat, not tame); disclose | minor |
| P4 | docstring points (quotation of Bing's question, Poincare input, bundled steps, ledger file) | wording | minor |

After the P1 fix, I found no counterexample to any hypothesis in `Hypotheses.lean` or `ConseqDefs.lean`, no false statement in
`statements_core.lean`, and no field of `Closing` that Section 4 fails to prove.

## Problems

### P1. `Orientable3` holds for some non-orientable manifolds, so `HalfLivesHalfDies` is false (critical)

PDF: "X is an oriented 3-manifold"; "(T4) Half lives, half dies" for compact *orientable* 3-manifolds.

Lean: `OrientationPreservingAt f x := ∃ r > 0, ContinuousOn f (closedBall x r) ∧ ∃ F, ...` (the sphere of radius `r` is mapped,
after subtracting `f x`, by a map homotopic to the inclusion in `ℝ³ ∖ 0`), and
`Orientable3 M := ∃ 𝒜, (cover) ∧ ∀ e e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, OrientationPreservingAt (e' ∘ e.symm) (e x)`.

The definition only asks for *some* radius `r`, and does not ask that `f` be injective on the ball. Then the degree on the sphere is the
sum of the local degrees over *all* preimages of `f x` in the ball, not the local degree at `x`. In `Orientable3` the map
`e' ∘ e.symm` is a composition of total functions. By the definition of `PartialEquiv`, `toFun` off `source` and `invFun` off
`target` are arbitrary. So the values off the overlap can be chosen to correct the degree.

**Counterexample.** Let `N = ℝ × (-1,1) × ℝ / ⟨(x,z,y) ~ (x+1,-z,y), (x,z,y) ~ (x,z,y+1)⟩` (open Moebius band times circle; not
orientable), and `X = N ⊔ ℝ³_a ⊔ ℝ³_b`.

1. Let `J : [0,2] × [-1,1] × S¹ → ℝ³` be an embedding. Let `e₁ = J` on `U₁ = {0.1 < x < 0.9}` and `e₂ = J` on `U₂ = {0.6 < x < 1.4}`
   (`|z| < 1`). Both images are open and bounded, and `U₁ ∪ U₂ = N`. The overlap has two components: on `0.6 < x < 0.9` the
   transition is the identity, and on `0.1 < x < 0.4` it is `(x,z,y) ↦ (x+1,-z,y)`, which reverses orientation. In `e₁`-coordinates
   the closures of the two pieces are disjoint compact sets, and the transition extends continuously to them.
2. By Tietze there is a continuous `f : ℝ³ → ℝ³` that equals the transition on both closures and the identity outside a large ball. In
   the same way choose `g` for the inverse transition.
3. Junk values: `e₂ := f ∘ e₁` on `U₁ ∖ U₂` and `e₂ := id` on `ℝ³_a`; `e₁⁻¹(y) := f(y) ∈ ℝ³_a` for `y ∉ e₁(U₁)`. Symmetrically
   `e₁ := g ∘ e₂` on `U₂ ∖ U₁`, `e₁ := id` on `ℝ³_b`, and `e₂⁻¹(y) := g(y) ∈ ℝ³_b` for `y ∉ e₂(U₂)`. These choices do not conflict, and
   none of them is restricted by `OpenPartialHomeomorph`.
4. Now `e₂ ∘ e₁.symm = f` and `e₁ ∘ e₂.symm = g` on all of `ℝ³`. For every `x`, on a sphere of very large radius
   `f(x+z) - f(x) = z + (x - f x)`, which is joined to `z` by a straight-line homotopy that misses `0`. So `OrientationPreservingAt f x`
   holds at every `x`, also on the reversing piece. With the identity charts of `ℝ³_a`, `ℝ³_b` (empty overlaps with the others), `Orientable3 X` holds.
5. Let `W = {|z| ≤ 1/2} ⊂ N`, the twisted `I`-bundle over the torus `{z = 0}`. It is a path connected region in `X` and its frontier is one
   bicollared torus, which double covers `{z = 0}`. The map `π₁(∂W) = ℤ² → π₁(W) = ℤ²` is `(m,n) ↦ (2m,n)`, which is injective, and `π₁(W)` is
   abelian. So no `(m,n) ≠ (0,0)` is null-homologous in `W`, against part (i) of `HalfLivesHalfDies`.

Therefore `HalfLivesHalfDies` is false as written, `LoopInputs` and `MainInputs` have no proof, and every theorem that takes one of them is
**vacuous**. (Other hypotheses with `Orientable3 X` as premise are also unreliable until this is fixed.)

**Exact fix** (one conjunct in `Defs.lean`):

```lean
def OrientationPreservingAt (f : E3 → E3) (x : E3) : Prop :=
  ∃ r > 0, ContinuousOn f (Metric.closedBall x r) ∧ InjOn f (Metric.closedBall x r) ∧
    ∃ F : ℝ × E3 → E3, ...   -- unchanged
```

With `InjOn`, `f x` has `x` as its only preimage in the ball, so the degree on the sphere is the local degree at `x` for this and for every
smaller radius. Then `Orientable3` is the standard notion. (Equivalent alternative: `∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ...`.) Update the docstring: "`f` is
injective and continuous on a small closed ball".
Effect on the statements to be proved: `sec_4_1_orientation` still holds, since `G τ` is an embedding on `Ua` and `F (s,z) = G (sτ) (y+z) - G (sτ) y`
works. `lemma_4_3` needs charts whose transitions are locally `id`, `h`, `h⁻¹`; for `h⁻¹` at `h x` use
`(τ,w) ↦ (G τ)⁻¹ (G τ x + w) - x`. Self-transitions `e ∘ e.symm` are the identity near each point. The property passes to open subsets, which Prop. 7.1, Step 4, needs for `interior N₀`.

### P2. `cor_9_3` omits half of the corollary

PDF: "The orbits of P on K are the single wild points and the components of K∖Wild(K). *If K is ambiently homogeneous, then either K is tame and P
induces all of Homeo₊(K), or K is wild and P acts trivially on K.*"
Lean: only the first sentence. The docstring does not mention the omission (`cor_9_7` does disclose its own).
**Fix**: add
```lean
theorem cor_9_3_homogeneous (H : MainInputs) (HT : TubularNeighborhood) (H6 : LocallyFlatIsTame) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (ha : AmbientlyHomogeneous K) :
    (Tame K ∧ ∀ g : K ≃ₜ K, PreservesCircleOrientation g → ∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ∨
      ((Wild K).Nonempty ∧ ∀ (F : KIsotopy K) (t), ∀ x ∈ K, F.at t x = x)
```
It follows from `theorem_B_endpoint`, `cor_9_1` and (T6). At the least, write "second sentence not included" in the docstring.

### P3. `cor_1_3_manifold` is weaker than the text

PDF: "The same [tame] holds for simple closed curves in any 3-manifold", where tame in `M` means "a homeomorphism of M takes it to a polygonal curve
of some triangulation of M". Lean: `∀ p ∈ K, LocallyFlatAt K p`. The Lean statement is true and is the content of the proof; the step to "tame in M" is
(T6) in `M`. Verdict: match after paper change. **Fix**: in the paper write "In any 3-manifold without boundary such a curve is locally flat at every
point, hence tame by (T6)", and in the docstring add "the paper's word *tame* in `M` additionally needs (T6) in `M`, which is not formalized".

### P4. Wording

* `cor_1_3` docstring: Bing's question is in quotation marks. The paper gives no verbatim text of Problem 52 and I have not seen Lewis's list. Unless it
  is copied from p. 373, remove the quotation marks ("Bing asked whether ...").
* `LoopInputs` contains `PoincareBall`, so `theorem_3_6`, `prop_7_1`, `remark_7_6` and `theorem_A` are proved *relative to the Poincare conjecture*. The
  paper's remark "avoiding the Poincare conjecture" (after Rem. 7.3) says Theorems 3.6 and A do not depend on it. That remark is not formalized. Say so
  in the docstrings of `LoopInputs` and `theorem_A`, and in the paper.
* The header of `Hypotheses.lean` refers to `reports/ledger.md`, which did not exist at review time. It also says that the labels are (T1)-(T10); (T9)
  does not occur. Label `SphereSplitting` and `TorusCompression` as replacements for (T9).
* Hypotheses that bundle a short argument of the paper with the cited theorem (all true; the ledger should call them "consequences of"):
  `TorusNormZero` (capping-off argument of §2.2; disclosed), `IntersectionPairing` ("crosses exactly once" of Prop. 5.3, Step 3; disclosed),
  `LocalOrientationClass` (`∂[W,∂W] = [∂W]` and naturality of Step 5; disclosed), `TorusCompression` (the cutting step of Lemma 8.1; disclosed),
  `StallingsFibration` (also asserts `∂F ≠ ∅`, which the paper deduces from `∂A ≠ ∅`; add "since `∂A ≠ ∅`"),
  `AnnulusBundles` (this is essentially the **whole proof of Cor. 7.5** after Steps 3-4; the docstring gives the argument but calls it a source; say
  "standard consequence of" and state it as an input in the paper), `TubularNeighborhood` (the first half of Case 2 of Theorem B; same remark).
* `lemma_4_3` has the hypothesis `ht` (translation on `|v - v₀| < e`). It is implied by `IsTube` and `IsCleanStep`: `κ v ∈ O_a` by O1, O1';
  `h (κ v) ∈ O_b ∩ K` by O2 and invariance; its parameter is `θ (h (κ v)) = v + L` by O3 and O1'. Harmless; it can be deleted.

## Definitions (`Defs.lean`)

| Definition | Comparison | Verdict |
|---|---|---|
| `IsSimpleClosedCurve`, `IsArc` | "image of a circle under a topological embedding" | match |
| `IsOneManifold`, `IsInteriorPoint` | 1-manifold with boundary in the subspace topology; charts `ℝ` or `[0,∞)`; empty `K` harmless | match |
| `Manifold3` | Hausdorff, second countable, charts to `ℝ³` | match |
| `line`, `LocallyFlatAt`, `Wild` | `(W, W∩K) ≅ (ℝ³,ℝ)`, any line is equivalent to the first axis | match |
| `IsMotion`, `LocallyMovable` | (M1)-(M3); `H` total but restricted correctly to `[0,1] × U` | match |
| `KIsotopy`, `IsotopicallyHomogeneous`, `AmbientlyHomogeneous` | Def. 1.1; `p = q` harmless | match |
| `IsPolygon`, `Tame` | finite union of segments that is a simple closed curve | match |
| `loopPath`, `piClass`, `PathNullHomologous`, `NullHomologous` | `[γ] ∈ [π₁,π₁]`; independent of the base point; the reversed product `p * q = q.trans p` does not change the commutator subgroup | match after paper change |
| `Winds`, `HasDegree` | lift changes by `r`; `r` unique | match |
| `H2`, `H2map` | singular homology with coefficients `ℤ`, universe 0 | match |
| `IsLinkingClass` | hom `π₁ → ℤ`, kernel = commutator subgroup, onto; `ℝ³∖K` path connected, so this is `H₁ ≅ ℤ` | match after paper change |
| `OneALG` | paper's variant "null-homologous in `U∖J`"; this is the strongest variant, so `BoydWright` with it as premise is the weakest form | match |
| `OrientationPreservingAt`, `Orientable3` | see P1 | **MISMATCH** |
| `IsClosedSurface` | compact, may be empty or disconnected | match |
| `Bicollared` | product neighbourhood `S × ℝ`, open embedding | match |
| `IsRegion` | compact; frontier = level 0 of a collar with `N` = `t ≤ 0`. Admits `∅`, clopen compact sets, disconnected sets; all uses tolerate this. Forces `N = cl int N` | match after paper change |
| `Ball3`, `SolidTorus`, `S2`, `Torus` | standard | match |

## Hypotheses (after the P1 fix)

"True" means that I tried to refute the statement as written and instead could justify it.

| Hypothesis | Attack tried and outcome | Verdict |
|---|---|---|
| `NonSeparation` (T7) | `C = ∅`; `C = M` impossible by dimension; wild `C` is fine; nonempty by `ConnectedSpace` | true |
| `KnotComplementH1` | wild `K` fine; `Hom(H₁,ℤ) = [Y,S¹]` for a manifold `Y` | true |
| `ArcComplementH1` | the point at infinity does not change `H₁` | true |
| `MayerVietorisH1` | arbitrary space `Y`; sign and order of `w · v⁻¹` checked in the abelianization | true |
| `SmallRegions` (T5) | `C = X` closed gives empty frontier, allowed; `X` disconnected fine; topological interior = manifold interior | true |
| `CloseMapsHomotopic` | `Y = ∅` gives `Z = ∅`; noncompact `Z` fine (convex-hull homotopy) | true |
| `TorusH2` | degrees `(a,b)` on the first loop, `(c,d)` on the second: `ad - bc` is the determinant, correct sign; (iii) `S²` lifts to `ℝ²` | true |
| `TorusNormZero` (T2) | `Y` disconnected or closed; zero class gives `m=n=0`; tori parametrized with the right orientation, so coefficient `+1`, linear in `x`; coefficients on spheres free | true (Gabai's statement not opened) |
| `IntersectionPairing` | `N` disconnected, `∂N = ∅` ((ii) vacuous); paths that touch `∂N` can be pushed off; `e` is an embedding because of `c` | true |
| `HalfLivesHalfDies` (T4) | **false as written because of P1**; with the fix (i) (rational class, clear denominators and torsion) and (ii) hold; an embedded torus in `∂W` is a component | **false now**, true after P1 |
| `LocalOrientationClass` (T8) | `C = X`; `W` disconnected with closed components, also `C` in a closed component (then `g = 0` and `[∂W₀] = 0`, consistent); `g` does not depend on `W` up to sign | true |
| `CoveringOfSubgroup` | reversed product: a subgroup is the same set; cover in universe 0 | true |
| `SphereSplitting` (repl. T9) | `F₁` or `F₂` empty; non-separating case gives an HNN extension over the trivial group; no orientability needed; `F₁ ⊆ A₁` follows | true |
| `PoincareBall` (T10) | topological sphere = frontier, collared by `IsRegion` | true |
| `StallingsFibration` (T3) | trivial kernel: irreducible with `π₁ = ℤ` and nonspherical boundary is a solid torus, fibre a disk; `p ≃ φ` since `S¹ = K(ℤ,1)`; `∂F ≠ ∅` since `∂A ≠ ∅` | true |
| `SurfaceGroupsFree` | disk: rank 0; non-orientable surfaces fine; opposite group of a free group is free | true |
| `EulerCharTori` | `k+1 ≥ 1` boundary tori, `b₀=1`, `b₃=0` | true |
| `BoydWright` (T1) | weakest variant of the premise | true (paper not opened) |
| `VanKampenTorus` | could the torus lie in `int A`? No: then `int W'` would meet `A` outside the torus. So it is a boundary component of both, and the pieces thicken | true |
| `TorusCompression` | `∂D` essential, hence nonseparating; `W₁` connected; 1-handle untwisted | true |
| `InvarianceOfDomain3` | dimension 3 suffices for `lemma_3_3_injective`: it gives open embeddings, then `lemma_3_3` applies (paper uses dimension 4) | true |
| `LocallyFlatIsTame` (T6) | - | true |
| `TubularNeighborhood` | `K∖Wild K = ∅`: empty map, fine; `K` tame: trivial bundle since `ℝ³` is orientable; countably many arcs, locally finite in `Ω` | true |
| `AnnulusBundles` | Moebius fibre has connected `∂A`, excluded; monodromy that swaps the boundary circles excluded; Dehn twists are freely isotopic to `id` | true |
| `FlatPointsPierced` | sign handled by `∃ lam`; the meridian generates because small balls contain loops of linking number 1 (Lemma 2.2) | true |
| `NonConcentricWild` | see below | true |

**`NonConcentricWild`, independent check** (the docstring says that the sources could not be opened). Suppose `K = ⋂ T i` has no wild point. Then `K` is tame
and has concentric solid tori `V ⊃ V' ⊃ ...` as a neighbourhood basis. For large `k` pick `V ⊇ T k ⊇ V' ⊇ T l ⊇ V''`, each in the interior of
the previous one. The core `K` generates `H₁(V)`, so `[∂T k]` generates `H₂(V ∖ int V')` and `∂T k → V ∖ int V' ≅ 𝕋²×I ≃ 𝕋²` has degree `±1`; so it
is a `π₁`-isomorphism, `∂T k` is incompressible in `𝕋²×I` and hence boundary parallel. The same argument in `T k ∖ int V'' ≅ 𝕋²×I` makes `∂T l` parallel to `∂T k`.
So `T k`, `T l` are concentric, a contradiction. The hypothesis is true as written, and this argument can be put in the paper.

## Setup

| Item | Comparison | Verdict |
|---|---|---|
| `IsCoord` | `κ` homeomorphism of `(-1,1)` onto an open arc of `K` | match |
| `IsTrackedMotion` | Lemma 3.1 | match |
| `IsCleanStep` | Def. 3.4; `[v₀,v₁] ⊆ [α,β]` is moved to the hypotheses of the lemmas | match |
| `IsTube` | (O1)-(O3), `θ` extended to `ℝ³` as in (O3); `O_a ∩ O_b = ∅` follows from `e < L/4` | match |
| `glueSetoid`, `ClosedUp`, `closedUpProj` | Def. 4.2 | match |
| `ell`, `theta`, `Pi` | §4.5; `ν = Pi^*`(generator) | match after paper change |
| `IsNbhd` | "compact connected PL N ≠ X": here a region, connected interior, nonempty frontier | match after paper change |
| `Deep` | `H₂(N') → H₂(int N)`; equivalent to the paper's because `int N → N` is a homotopy equivalence | match after paper change |
| `IsTorusNbhd` | conclusion of Prop. 5.3 | match after paper change |

### Task 4: `Closing` against Section 4

| Field | Source in the paper |
|---|---|
| `X`, `man`, `ori`, `P`, `P_lh`, `P_mem`, `Khat_eq`, `thetaHat`, `q`, `q_range`, `theta_q` | Lemma 4.3; `θ̂` divided by `L` |
| `arc`, `arc_sub` | (O1); the arc is unchanged by the reparametrization |
| `ρ₀`, `V_sub`, `P_lift` | §4.3 (`V ⊂ O_a` a ball, lift `θ/L`) |
| `T`, `T_zero`, `T_mem`, `T_deg` | Lemma 4.4 |
| `T_emb` | text after Lemma 6.3 (`V'`, all `Tor(·,τ)` embeddings); it belongs to Section 6 in the paper but uses only (O2). Move it to §4 in the text |
| `Φ`, `Φ_mem`, `Φ_K`, `fold*` | Lemma 4.6; `F_s(y) ∈ K ↔ y ∈ K`, all values in `B(a,r)` |

No field is stronger than what is proved (`ori` with the P1 fix included). `section_4_closing` is true: `r'` depends only on `r` and the motion, and
`diam κ[v₀,v₁] < r'/2` is the paper's (short). I also checked the converse danger, that Sections 5-8 use a fact that the structure omits.
The proofs of 5.2, 5.3, 6.2, 7.1, 7.3, 7.5 and 8.1, of Theorem 3.6, and the end of Theorem A go through for an *arbitrary* `Closing K a r`: `K̂` is a
simple closed curve by `q`, `theta_q`; `K̂ = P(arc)` and `P_lh` transport 1-ALG and flatness.

## Statements (`statements_core.lean`)

| Lean name | PDF | Comparison | Verdict |
|---|---|---|---|
| `theorem_A` | Thm A | same hypotheses, iff | match (relative to `MainInputs`) |
| `cor_1_3` | Cor 1.3, `ℝ³` | isotopically homogeneous implies tame | match |
| `cor_1_3_manifold` | Cor 1.3, `M` | P3 | match after paper change |
| `theorem_B`, `theorem_B_endpoint` | Thm B | both sentences | match |
| `lemma_2_1` | Lem 2.1 | `K'` agrees with `ψ(K)` near `p'`; `K` need not be a 1-manifold elsewhere | match |
| `lemma_2_2` | Lem 2.2 | for every generator `lam` | match |
| `lemma_3_1` | Lem 3.1 | reversal of `κ` explicit; `K` compact suffices | match |
| `lemma_3_2` | Lem 3.2 | same | match |
| `lemma_3_3`, `lemma_3_3_injective` | Lem 3.3 | domain relatively open, inverse continuous | match |
| `lemma_3_5` | Lem 3.5 | (a)+(b), `r'` before `v₀,v₁` | match |
| `theorem_3_6`, `theorem_3_6_oneALG` | Thm 3.6 | "linking number 0" = null-homologous in `ℝ³∖K` | match after paper change |
| `sec_4_1_orientation` | §4.1 | needs P1 to say "preserves orientation" | match once P1 is fixed |
| `sec_4_1_translate` | eq. (translate) | same | match |
| `lemma_4_1` | Lem 4.1 | same | match |
| `lemma_4_3` | Lem 4.3 | `ht` redundant (P4); needs P1 | match once P1 is fixed |
| `section_4_closing` | Lem 4.3, 4.4, 4.6 | see above | match after paper change |
| `eq_4_alpha` | eq. (alpha) | matrix `(1,0;*,1)`, determinant `+1`, so `Π∘f = id` on `H₂` is right with this order of the factors | match after paper change |
| `lemma_5_2` | Lem 5.2 | `H₂(S¹)=0` does follow from `TorusH2` (retract of the torus, determinant 0); `∂N' ≠ ∅` follows from `int N` connected and `∂N ≠ ∅` | match after paper change |
| `prop_5_3` | Prop 5.3 | `S ⊂ int N₂`, `W ⊂ int N₁` | match after paper change |
| `lemma_6_1` | Lem 6.1 | commutation with generators; centrality in `Λ` is immediate | match after paper change |
| `prop_6_2` | Prop 6.2, last sentence | the lifting statement itself is not stated; disclosed as "consequence form" | match after paper change |
| `prop_7_1` | Prop 7.1 | `N₂` not mentioned and `lam` arbitrary: both make it stronger; true, since only `IsTorusNbhd.iso` is used | match after paper change |
| `remark_7_3`, `cor_7_5` | Rem 7.3, Cor 7.5 | same setting | match after paper change |
| `remark_7_6` | Rem 7.6 | image infinite cyclic for every `y` | match |
| `lemma_8_1` | Lem 8.1 | for every `Closing`; `W ⊂ int N₁`, `N₁` deep in `N₀` | match after paper change |
| `cor_9_1` | Cor 9.1 | all clauses | match |
| `cor_9_3` | Cor 9.3 | P2 | **MISMATCH** (second sentence missing) |
| `cor_9_4` | Cor 9.4 | both sentences | match |
| `cor_9_5` | Cor 9.5 | same | match |
| `cor_9_6` | Cor 9.6 | path form, implies the paper's form for every `Γ`; disclosed. Optional: also state it for `s : Γ → KHomeo K` continuous | match after paper change |
| `cor_9_7` | Cor 9.7 | "`pathComponent h ∉ 𝓝 h`" is stronger than "not locally path connected at `h`"; the omission of Bothe's knot is disclosed | match (partial, disclosed) |
| `cor_9_8`, `cor_9_8_orbit` | Cor 9.8 | `hn` is redundant for a 1-manifold; harmless | match |
| `cor_9_9` | Cor 9.9 | same | match |

Hidden hypotheses: none beyond P2-P4; the docstrings name the structures or `Prop`s that are used.

## The intended deviations

| Deviation | Sound? |
|---|---|
| `H₁` = abelianized `π₁` | yes (Hurewicz; path component of the base point) |
| `H¹` classes = maps to `ℝ/ℤ` | yes |
| `ν = ℓ ∪ θ` replaced by `Π` | yes; `⟨ν, z⟩` is the image of `Π_* z` in `H₂(𝕋²) ≅ ℤ` up to one global sign. Step 5: `Σ d_i = 1`, `d_i = ± d` |
| `Deep` with `H₂(int N)` | yes, equivalent; it also gives zero in `H₂(N)`, as `IntersectionPairing` needs |
| regions instead of PL submanifolds | yes; the sources supply PL objects, which are regions |
| orientation by sphere homotopy | **only with the P1 fix** |
| `X` not connected | yes; `int N` is connected for all neighbourhoods that are used, and `LocalOrientationClass` allows it |
| irreducibility by sphere splitting | yes. If `π₁(A) ≅ G * ℤ`, the nontrivial centre forces `G = 1`, but `ℤ² ≤ π₁(A)`. If `π₁(A) ≅ π₁(A₁) * π₁(A₂)`, one factor is trivial; that `A_i` is simply connected, so no boundary torus lies in it (`HalfLivesHalfDies` (ii)), its frontier is the sphere, and `PoincareBall` applies. It needs "a free product of nontrivial groups has trivial centre", to be proved in Lean |
