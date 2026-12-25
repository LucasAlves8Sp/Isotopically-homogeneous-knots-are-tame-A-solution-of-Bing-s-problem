module

public import BingProblem
public import Mathlib.Analysis.Real.Cardinality

/-!
# Solution

The statements of `Challenge.lean`, with the same names, proved from the library `BingProblem`.
Not formalized: Theorem D; Lemma 2.3 (its case of one torus is the hypothesis `TorusNormZero`); the
last sentence of Corollary 9.7; tameness (as opposed to local flatness) in 3-manifolds other than
`ℝ³`; the remarks except 7.3 and 7.6. Lemmas 4.4 and 4.6 appear as fields of
`Closing`, and Lemmas 6.3–6.6 are inside the proof of `prop_6_2`; they are not separate statements. -/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem.Paper

/-! ### Section 1 -/

/-- **Theorem A.** `M` a 3-manifold without boundary, `K ⊆ M` a 1-manifold in the subspace topology,
`p ∈ K` not an endpoint: `K` is locally flat at `p` iff `p` is locally movable. Proved from the
outside theorems in `MainInputs`, which contain the Poincaré conjecture; it is NOT unconditional. -/
theorem theorem_A (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M] {K : Set M}
    (hK : IsOneManifold K) {p : M} (hp : IsInteriorPoint K p) :
    LocallyFlatAt K p ↔ LocallyMovable K p :=
  flat_iff_movable H hp

/-- **Corollary 1.3 (Bing's problem)**, in `ℝ³`. Bing's question (Problem 52 in Lewis, *Continuum
theory problems*, Topology Proc. 8 (1983), p. 373): is a simple closed curve `K` in `E³` tame if,
for all `p, q ∈ K`, an isotopy of `E³` that preserves `K` at every time carries `p` to `q`? The
answer is yes, relative to `MainInputs` (which contains the Poincaré conjecture) and (T6)
`LocallyFlatIsTame`; NOT unconditional. -/
theorem cor_1_3 (H : MainInputs) (H6 : LocallyFlatIsTame) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) : Tame K :=
  H6 K hK (flat_of_homogeneous H hK hom)

/-- **Corollary 1.3** in any 3-manifold without boundary, in the form "locally flat at every point"
(tameness in `M` then follows from (T6) in `M`, which is not formalized). Proved from
`MainInputs`. -/
theorem cor_1_3_manifold (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M]
    {K : Set M} (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) :
    ∀ p ∈ K, LocallyFlatAt K p :=
  flat_of_homogeneous H hK hom

/-- **Theorem B.** A path `g` in `Homeo(K)` with `g 0 = id` is realized by a `K`-preserving isotopy
of `ℝ³` iff every `g t` fixes every wild point. Proved from `MainInputs` and
`TubularNeighborhood`. -/
theorem theorem_B (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : I → K ≃ₜ K) (hg : Continuous fun z : I × K => g z.1 z.2)
    (h0 : ∀ x, g 0 x = x) :
    (∃ F : KIsotopy K, ∀ t (x : K), F.at t x = g t x) ↔ ∀ t (w : K), (w : E3) ∈ Wild K → g t w = w :=
  realize_iff H HT hK g hg h0

/-- **Theorem B**, last statement: `g : K → K` is the restriction of `F₁` for a `K`-preserving
isotopy iff `g ∈ Homeo₊(K)` and `g` fixes `Wild(K)` pointwise. Same hypotheses. -/
theorem theorem_B_endpoint (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : K ≃ₜ K) : (∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ↔
      PreservesCircleOrientation g ∧ ∀ w : K, (w : E3) ∈ Wild K → g w = w :=
  realize_endpoint H HT hK g

/-- **Theorem C.** A nondegenerate continuum `C` of dimension one in a 3-manifold `M` without
boundary that is isotopically homogeneous in `M` is a simple closed curve and is locally flat at
every point (so it is tame, by (T6) in `M`). Proved from `MainInputs` and `AndersonCurves`; NOT
unconditional. -/
theorem theorem_C (H : MainInputs) (HA : AndersonCurves) {M : Type} [TopologicalSpace M]
    [Manifold3 M] {C : Set M}
    (hc : IsCompact C) (hconn : IsConnected C) (hn : C.Nontrivial) (hd : DimLEOne C)
    (hom : IsotopicallyHomogeneous C) : IsSimpleClosedCurve C ∧ ∀ p ∈ C, LocallyFlatAt C p :=
  have h := continuum_scc HA hc hconn hn hd hom
  ⟨h, flat_of_homogeneous H h hom⟩

/-- **Theorem C** in `ℝ³`, with "tame" as conclusion; from the same hypotheses and (T6). -/
theorem theorem_C_R3 (H : MainInputs) (HA : AndersonCurves) (H6 : LocallyFlatIsTame) {C : Set E3} (hc : IsCompact C)
    (hconn : IsConnected C) (hn : C.Nontrivial) (hd : DimLEOne C)
    (hom : IsotopicallyHomogeneous C) : IsSimpleClosedCurve C ∧ Tame C :=
  have h := continuum_scc HA hc hconn hn hd hom
  ⟨h, H6 C h (flat_of_homogeneous H h hom)⟩

/-- **Theorem C, Steps 1 and 2** (intrinsic part). A nondegenerate continuum of dimension one on
which the group of all paths in `Homeo(C)` that start at the identity acts transitively (`h · x = h₁
x`) is a simple closed curve. Proved from `AndersonCurves` alone. -/
theorem theorem_C_intrinsic (HA : AndersonCurves)
    (C : Type) [TopologicalSpace C] [CompactSpace C] [TopologicalSpace.MetrizableSpace C]
    [ConnectedSpace C] [Nontrivial C] (hd : DimLEOne C)
    (ht : ∀ x y : C, ∃ h : I → C ≃ₜ C, Continuous (fun z : I × C => h z.1 z.2) ∧
      (∀ z, h 0 z = z) ∧ h 1 x = y) : Nonempty (S1 ≃ₜ C) := by
  haveI : MulAction.IsPretransitive (HPath C) C := ⟨fun x y => by
    obtain ⟨h, hc, h0, hxy⟩ := ht x y
    exact ⟨HPath.ofHomeos h hc h0, hxy⟩⟩
  exact circle_of_transitive HA C hd

/-! ### Section 2 -/

/-- **(T7)** of Table 1, in the form used. A closed subset of a connected 3-manifold `M` that embeds in a
circle does not separate `M`. Unconditional. -/
theorem fact_T7 {M : Type*} [TopologicalSpace M] [Manifold3 M] [ConnectedSpace M] {C : Set M}
    (hC : IsClosed C) (hf : ∃ f : C → S1, IsEmbedding f) : IsPathConnected (Cᶜ) :=
  nonSeparation M C hC hf

/-- **Lemma 2.1 (reduction to `ℝ³`).** Unconditional. -/
theorem lemma_2_1 {M : Type*} [TopologicalSpace M] [Manifold3 M] {K : Set M}
    {p : M} (hp : IsInteriorPoint K p) (hm : LocallyMovable K p) :
    ∃ (ψ : OpenPartialHomeomorph M E3) (K' : Set E3) (N : Set M), p ∈ N ∧ IsOpen N ∧ N ⊆ ψ.source ∧
      IsSimpleClosedCurve K' ∧ (∀ x ∈ N, ψ x ∈ K' ↔ x ∈ K) ∧ ψ p ∈ K' ∧ LocallyMovable K' (ψ p) :=
  reduce_to_R3 hp hm

/-- **Lemma 2.2 (small meridians).** Proved from `ArcComplementH1` alone. -/
theorem lemma_2_2 (HA : ArcComplementH1) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball a r \ K) ∧ ∀ lam : C(↥(Kᶜ), S1), IsLinkingClass K lam →
      ∃ c : C(S1, ↥(ball a r \ K)), HasDegree lam ((incl fun _ h => h.2).comp c) 1 :=
  small_meridian HA hK ha hr

/-! ### Section 3 -/

/-- **Lemma 3.1.** Unconditional. (`κ` is replaced by `v ↦ κ (-v)` if necessary.) -/
theorem lemma_3_1 {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ)
    (hm : LocallyMovable K (κ 0)) : ∃ κ' : ℝ → E3, (κ' = κ ∨ κ' = fun v => κ (-v)) ∧
      ∃ p₀ U H w α β, IsTrackedMotion K κ' p₀ U H w α β :=
  tracked_motion_exists hκ hm

/-- **Lemma 3.2 (transport).** Unconditional. -/
theorem lemma_3_2 {K : Set E3} {κ p₀ U H w α β} (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ}
    (hr : 0 < r) : ∃ r' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ball (κ (w t)) r' ⊆ H t '' U ∧
      ∀ y ∈ U, H t y ∈ ball (κ (w t)) r' → H s y ∈ ball (κ (w s)) r :=
  h.transport hr

/-- **Lemma 3.3 (inverse families are jointly continuous)** for families of open embeddings.
Unconditional; this is the form used in the proof of Theorem A. -/
theorem lemma_3_3 {U : Set E3} (hU : IsOpen U) {F : ℝ → E3 → E3}
    (hF : ContinuousOn (fun z : ℝ × E3 => F z.1 z.2) (Icc 0 1 ×ˢ U))
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (U.domRestrict (F τ))) :
    ∃ (𝒪 : Set (ℝ × E3)) (Finv : ℝ × E3 → E3), IsOpen 𝒪 ∧
      {z : ℝ × E3 | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} = 𝒪 ∩ Icc 0 1 ×ˢ univ ∧
      ContinuousOn Finv {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Finv (τ, F τ y) = y :=
  inverse_family hU hF he

/-- **Lemma 3.3** for families of injective maps. Unconditional (invariance of domain is proved in
the library). -/
theorem lemma_3_3_injective {U : Set E3} (hU : IsOpen U)
    {F : ℝ → E3 → E3} (hF : ContinuousOn (fun z : ℝ × E3 => F z.1 z.2) (Icc 0 1 ×ˢ U))
    (hi : ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) U) :
    ∃ (𝒪 : Set (ℝ × E3)) (Finv : ℝ × E3 → E3), IsOpen 𝒪 ∧
      {z : ℝ × E3 | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} = 𝒪 ∩ Icc 0 1 ×ˢ univ ∧
      ContinuousOn Finv {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Finv (τ, F τ y) = y :=
  inverse_family hU hF fun τ hτ =>
    have hc : ContinuousOn (F τ) U := hF.comp (by fun_prop : ContinuousOn (fun y => (τ, y)) U)
      fun _ hy => ⟨hτ, hy⟩
    emb_of_open hU hc (hi τ hτ) fun A hA hAo => invariance_of_domain hAo (hc.mono hA) ((hi τ hτ).mono hA)

/-- **Lemma 3.5 (a) and (b)**: clean steps exist between any two points of the track interval, with
a scale `r'` that depends only on `r` and the motion. Unconditional. -/
theorem lemma_3_5 {K : Set E3} {κ p₀ U H w α β} (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ}
    (hr : 0 < r) : ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ →
      ∃ Ua G u, IsCleanStep K κ v₀ v₁ Ua G u ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        ball (κ (u τ)) r' ⊆ G τ '' Ua ∧ ∀ y ∈ Ua, G τ y ∈ ball (κ (u τ)) r' → y ∈ ball (κ v₀) r :=
  h.clean_step hr

/-- **Theorem 3.6 (small loops contract).** (`LoopInputs` contains the Poincaré conjecture (T10),
used for the irreducibility of `A`; the variant of Remark 7.4 that avoids it is not formalized.)
Every loop in `B(a, ρ) ∖ K` with linking number `0` with `K` (null-homologous in `ℝ³ ∖ K`) is
null-homotopic in `B(a, r) ∖ K`. Proved from `LoopInputs`. -/
theorem theorem_3_6 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K, ∀ ω : C(S1, ↥(ball (κ v₀) ρ \ K)),
        NullHomologous ((incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))).comp ω) →
        ((incl hs).comp ω).Nullhomotopic :=
  loops_contract H hK h hv hr

/-- **Theorem 3.6**, last sentence: `ℝ³ ∖ K` is 1-ALG at `a`. Proved from `LoopInputs`. -/
theorem theorem_3_6_oneALG (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    {κ p₀ U F w α β} (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) :
    OneALG K (κ v₀) :=
  oneALG_of_tracked H hK h hv

/-! ### Section 4 -/

/-- **§4.1, orientation**: the maps of a clean step preserve orientation. Unconditional. -/
theorem sec_4_1_orientation {K : Set E3} {κ v₀ v₁ Ua G u} (h : IsCleanStep K κ v₀ v₁ Ua G u) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ua, OrientationPreservingAt (G τ) y :=
  h.orientation

/-- **§4.1, equation (translate)**: after a change of the coordinate `κ` that fixes `v₀`, `v₁` and
the arc `κ [v₀, v₁]`, the gluing map `h = G 1` is `κ v ↦ κ (v + L)` near `v₀`. Unconditional. -/
theorem sec_4_1_translate {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ)
    {v₀ v₁ Ua G u} (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) :
    ∃ (κ' : ℝ → E3) (u' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ IsCoord K κ' ∧ κ' v₀ = κ v₀ ∧ κ' v₁ = κ v₁ ∧
      κ' '' Icc v₀ v₁ = κ '' Icc v₀ v₁ ∧ IsCleanStep K κ' v₀ v₁ Ua G u' ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, κ' (u' τ) = κ (u τ)) ∧
      ∀ v, |v - v₀| < δ → κ v = κ' v ∧ κ v ∈ Ua ∧ G 1 (κ' v) = κ' (v + (v₁ - v₀)) :=
  h.translate hκ h0 h1

/-- **Lemma 4.1 (tube).** Unconditional. -/
theorem lemma_4_1 {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ v, |v - v₀| < δ → κ v ∈ Ua ∧ G 1 (κ v) = κ (v + (v₁ - v₀))) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hs : κ '' Icc v₀ v₁ ⊆ Ω) :
    ∃ e O θ, O ⊆ Ω ∧ IsTube K κ v₀ v₁ Ua (G 1) e O θ := by
  obtain ⟨e, O, θ, h1, -, h2⟩ := tube_exists hK hκ h h0 h1 hδ ht hΩ hs
  exact ⟨e, O, θ, h1, h2⟩

/-- **Lemma 4.3.** `X` is an orientable 3-manifold, `P` a local homeomorphism with `P⁻¹(K̂) = O ∩
K`, `θ` induces `θ̂ : X → ℝ/Lℤ`, and `θ̂` maps the simple closed curve `K̂` homeomorphically onto
`ℝ/Lℤ` (`q` is the inverse). Unconditional. -/
theorem lemma_4_3 {K : Set E3} {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) {e O θ}
    (t : IsTube K κ v₀ v₁ Ua (G 1) e O θ)
    (ht : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), G 1 (κ v) = κ (v + (v₁ - v₀))) :
    let P := closedUpProj O {x ∈ O | |θ x - v₀| < e} (G 1)
    Manifold3 (ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)) ∧
    Orientable3 (ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)) ∧
    IsLocalHomeomorph P ∧
    (∀ x : O, P x ∈ P '' {y | (y : E3) ∈ K} ↔ (x : E3) ∈ K) ∧
    P '' {y | (y : E3) ∈ K} = P '' {y | (y : E3) ∈ κ '' Icc v₀ v₁} ∧
    ∃ th : C(ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1), AddCircle (v₁ - v₀)),
      (∀ x : O, th (P x) = (θ x : AddCircle (v₁ - v₀))) ∧
      ∃ q : C(AddCircle (v₁ - v₀), ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)),
        range q = P '' {y | (y : E3) ∈ K} ∧ ∀ s, th (q s) = s := by
  haveI := t.isManifold h
  exact ⟨t.isManifold h, t.isOrientable h, t.proj_locHomeo h, fun x => t.proj_mem_iff h x,
    t.Khat_arc h ht, t.exists_theta h hκ h0 h1 ht⟩

/-- **Section 4, summary** (Lemmas 4.1, 4.3, 4.4, 4.6): every short clean step of the motion can be
closed up. For each `r` there is `r'` such that if `v₀ < v₁` in `[α, β]` and `diam κ [v₀, v₁] <
r'/2`, all the data of `Closing` exist, for the arc `κ [v₀, v₁]`. The structure records the conclusions
of the lemmas; that `X` is the space of Definition 4.2, and the formulas for `T` and `Φ`, are in the
proof, not in the statement. Unconditional. -/
theorem section_4_closing {K : Set E3} (hK : IsCompact K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ → diam (κ '' Icc v₀ v₁) < r' / 2 →
      ∃ c : Closing K (κ v₀) r, c.arc = κ '' Icc v₀ v₁ :=
  h.closing_exists hK hr

/-- **Equation (alpha) of §4.5.** If `c` is a loop in `V ∖ K` with linking number `1`, the swept
torus `f(s, τ) = T(c s, τ)` satisfies `⟨ν, f_*[𝕋²]⟩ = ± 1`: here `Π ∘ f : 𝕋² → 𝕋²` is the identity
on `H₂`. Proved from `TorusH2`. -/
theorem eq_4_alpha (HT : TorusH2) {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)
    {lam : C(↥(Kᶜ), S1)} (ω : C(S1, ball a c.ρ₀)) (hω : ∀ s, (ω s : E3) ∉ K)
    (h1 : HasDegree lam ⟨fun s => ⟨ω s, hω s⟩, by fun_prop⟩ 1) :
    ∃ f : C(Torus, ↥(c.Khatᶜ)), (∀ s τ, (f (s, τ) : c.X) = c.T (ω s, τ)) ∧
      ∀ x, H2map ((c.Pi lam).comp f) x = x :=
  eq_alpha HT c ω hω h1

/-! ### Section 5 -/

/-- **Lemma 5.2.** Every neighbourhood of `K̂` contains arbitrarily small deep ones. Proved from
(T5) and `TorusH2` (for `H₂(S¹) = 0`). -/
theorem lemma_5_2 (H5 : SmallRegions) (HT : TorusH2) {K : Set E3} {a : E3} {r : ℝ}
    (c : Closing K a r) {N : Set c.X} (hN : c.IsNbhd N) {U : Set c.X}
    (hU : IsOpen U) (hKU : c.Khat ⊆ U) : ∃ N' ⊆ U, c.IsNbhd N' ∧ c.Deep N' N :=
  c.exists_deep H5 HT hN hU hKU

/-- **Proposition 5.3.** Proved from `LoopInputs`. -/
theorem prop_5_3 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam) {N₁ N₂ : Set c.X}
    (h₁ : c.IsNbhd N₁) (h₂ : c.IsNbhd N₂) (hd : c.Deep N₂ N₁) :
    ∃ e W, c.IsTorusNbhd lam e W ∧ W ⊆ interior N₁ ∧ ∀ x, (e x : c.X) ∈ interior N₂ :=
  c.exists_torus H hK ha hl h₁ h₂ hd

/-! ### Section 6 -/

/-- **Lemma 6.1.** The path `ζ` of `y₀` commutes in `π₁(X ∖ K̂)` (indeed in any subspace that
contains the image of `T`) with every loop `P ∘ ω`, `ω` a loop in `V ∖ K` at `y₀`. Unconditional:
for a map `f` of `B × S¹`, the loops `f(ω, 0)` and `f(y₀, ·)` commute. -/
theorem lemma_6_1 {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] (f : C(B × S1, Y)) (y : B)
    (ω : Path y y) : Commute (piClass (ω.map (f := fun x => f (x, 0)) (by fun_prop)))
      (piClass (loopPath ⟨fun s => f (y, s), by fun_prop⟩)) :=
  commute_of_torus f y ω

/-- **Proposition 6.2**, consequence form: for `x ∈ N_* ∖ K̂` there is a subgroup `Λₓ` of `π₁(M₀,
x)`, `M₀ = int N₀ ∖ K̂`, that contains the image of `π₁(N_* ∖ K̂, x)` and has a central element `ζₓ`
with `θ(ζₓ) = 1`. Proved from (T5) alone. -/
theorem prop_6_2 (H5 : SmallRegions) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) : ∃ (Ns : Set c.X) (hs : Ns ⊆ interior N₀), c.IsNbhd Ns ∧
      ∀ x : ↥(Ns \ c.Khat), ∃ (Λ : Subgroup (FundamentalGroup ↥(interior N₀ \ c.Khat)
          (incl (diff_subset_diff_left hs) x)))
        (ζ : Path (incl (diff_subset_diff_left hs) x) (incl (diff_subset_diff_left hs) x)),
        (FundamentalGroup.map (incl (diff_subset_diff_left hs)) x).range ≤ Λ ∧ piClass ζ ∈ Λ ∧
        (∀ g ∈ Λ, Commute g (piClass ζ)) ∧ Winds (c.thetaHat.comp (inclTop _)) ζ 1 :=
  c.exists_central H5 hK ha h₀

/-! ### Section 7 -/

/-- **Proposition 7.1.** For the choices of §7.1 let `A = W ∖ int W'`. Then `A` is a path connected
region and `(ℓ, θ) : π₁(A) → ℤ²` (`= π₁(𝕋²)`) is an isomorphism. Proved from `LoopInputs`. -/
theorem prop_7_1 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X} (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => IsRegion (W \ interior W') ∧ IsPathConnected (W \ interior W') ∧
      ∃ hA : W \ interior W' ⊆ c.Khatᶜ, ∀ x,
        Function.Bijective (FundamentalGroup.map ((c.Pi lam).comp (incl hA)) x) := by
  obtain ⟨Ns, hNs, hs, h⟩ := c.region_choices H hK ha (lam := lam) h₀
  refine ⟨Ns, hNs, hs, fun N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW => ?_⟩
  obtain ⟨n, hc, h0⟩ := h N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW
  exact ⟨n.region, n.conn, n.off, fun x => n.pi_iso H hc h0 x⟩

/-- **Remark 7.3.** For the choices of §7.1, `A` is irreducible. Proved from `LoopInputs`. -/
theorem remark_7_3 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X} (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => IrreducibleRegion (W \ interior W') := by
  obtain ⟨Ns, hNs, hs, h⟩ := c.region_choices H hK ha (lam := lam) h₀
  refine ⟨Ns, hNs, hs, fun N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW => ?_⟩
  obtain ⟨n, hc, -⟩ := h N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW
  exact n.irreducible H hc

/-- **Corollary 7.5.** For the choices of §7.1, `A ≅ 𝕋² × [0,1]`. Proved from `LoopInputs` and
`AnnulusBundles`. -/
theorem cor_7_5 (H : LoopInputs) (HB : AnnulusBundles) {K : Set E3} (hK : IsSimpleClosedCurve K)
    {a : E3} (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => Nonempty (↥(W \ interior W') ≃ₜ Torus × I) := by
  obtain ⟨Ns, hNs, hs, h⟩ := c.region_choices H hK ha (lam := lam) h₀
  refine ⟨Ns, hNs, hs, fun N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW => ?_⟩
  obtain ⟨n, hc, h0⟩ := h N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW
  exact n.product H HB hc h0

/-- **Remark 7.6 (the strongest form of Theorem 3.6).** The image of `π₁(B(a, ρ) ∖ K, y) → π₁(B(a,
r) ∖ K, y)` is infinite cyclic. Proved from `LoopInputs`. -/
theorem remark_7_6 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K, ∀ y : ↥(ball (κ v₀) ρ \ K),
      Nonempty ((FundamentalGroup.map (incl hs) y).range ≃* Multiplicative ℤ) :=
  image_cyclic H hK h hv hr

/-! ### Section 8 -/

/-- **Lemma 8.1.** Every `W` as in (iii) of §7.1 is a solid torus. Proved from `MainInputs`. -/
theorem lemma_8_1 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam) {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) :
    ∃ Ns : Set c.X, c.IsNbhd Ns ∧ Ns ⊆ interior N₀ ∧ ∀ N₁ ⊆ Ns, c.IsNbhd N₁ → c.Deep N₁ N₀ →
      ∀ e W, c.IsTorusNbhd lam e W → W ⊆ interior N₁ → Nonempty (W ≃ₜ SolidTorus) := by
  obtain ⟨Ns, hNs, hs, h⟩ := c.region_choices H.toLoopInputs hK ha (lam := lam) h₀
  refine ⟨Ns, hNs, hs, fun N₁ h1 h2 h3 e W hW hWN => c.solid_torus H hW fun U hU hKU => ?_⟩
  obtain ⟨e', W', hW', hWU, hWW⟩ := c.small_torus H.toLoopInputs hK ha hl
    (hU.inter isOpen_interior) fun x hx => ⟨hKU hx, hW.sub hx⟩
  exact ⟨e', W', (h N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW).choose, hWU,
    (h N₁ h1 h2 h3 e W hW hWN e' W' hW' hWW).choose_spec⟩

/-! ### Section 9 -/

/-- **Corollary 9.1.** Wild points are pinned; if every point of `K` is wild, in particular if `K`
has a wild point and is ambiently homogeneous, every `K`-preserving isotopy is the identity on `K`.
Proved from `MainInputs`. -/
theorem cor_9_1 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) (F : KIsotopy K) :
    (∀ w ∈ Wild K, ∀ t, F.at t w = w) ∧
    ((K ⊆ Wild K ∨ ((Wild K).Nonempty ∧ AmbientlyHomogeneous K)) → ∀ t, ∀ x ∈ K, F.at t x = x) :=
  ⟨fun _ hw t => pinned H hK F hw t, fun h t x hx => pinned H hK F
    (h.elim (fun h => h hx) fun h => wild_everywhere h.1 h.2 hx) t⟩

/-- **Corollary 9.3.** The orbits on `K` of the group of all `F₁` are the single wild points and the
components of `K ∖ Wild(K)`. Proved from `MainInputs` and `TubularNeighborhood`. -/
theorem cor_9_3 (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) {x : E3} (hx : x ∈ K) :
    (x ∈ Wild K → {y | ∃ F : KIsotopy K, F.at 1 x = y} = {x}) ∧
    (x ∉ Wild K → {y | ∃ F : KIsotopy K, F.at 1 x = y} = connectedComponentIn (K \ Wild K) x) := by
  refine ⟨fun h => Subset.antisymm ?_ ?_, orbit_eq H HT hK hx⟩
  · rintro _ ⟨F, rfl⟩; exact pinned H hK F h 1
  · rintro _ rfl; exact ⟨KIsotopy.refl K, rfl⟩

/-- **Corollary 9.3**, second part: an ambiently homogeneous `K` is either tame, and all of
`Homeo₊(K)` is realized by isotopies, or has a wild point, and every `K`-preserving isotopy is the
identity on `K`. Proved from `MainInputs`, `TubularNeighborhood` and (T6). -/
theorem cor_9_3_homogeneous (H : MainInputs) (HT : TubularNeighborhood) (H6 : LocallyFlatIsTame)
    {K : Set E3} (hK : IsSimpleClosedCurve K) (ha : AmbientlyHomogeneous K) :
    (Tame K ∧ ∀ g : K ≃ₜ K, PreservesCircleOrientation g →
        ∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ∨
      ((Wild K).Nonempty ∧ ∀ (F : KIsotopy K) (t), ∀ x ∈ K, F.at t x = x) := by
  by_cases hw : (Wild K).Nonempty
  · exact Or.inr ⟨hw, fun F t x hx => pinned H hK F (wild_everywhere hw ha hx) t⟩
  · have h1 : ∀ p ∈ K, LocallyFlatAt K p := fun p hp => by
      by_contra h; exact hw ⟨p, hp, h⟩
    exact Or.inl ⟨H6 K hK h1, fun g hg => (realize_endpoint H HT hK g).2
      ⟨hg, fun w hw' => (hw ⟨_, hw'⟩).elim⟩⟩

/-- **Corollary 9.4, first part of the proof: toroidal knots with non-concentric tori are wild.** If
`T 0 ⊃ T 1 ⊃ ⋯` are tame solid tori, each in the interior of the previous one, no two of them
concentric (`T i ∖ int T j ≇ 𝕋² × [0,1]` for `i < j`), and `⋂ T i` is a simple closed curve, then it
has a wild point. Proved from `TubularNeighborhood` and `WaldhausenProduct`. -/
theorem cor_9_4_wild (HT : TubularNeighborhood) (HW : WaldhausenProduct) (T : ℕ → Set E3)
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hc : ∀ i j, i < j → ¬ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I))
    (hK : IsSimpleClosedCurve (⋂ i, T i)) : (Wild (⋂ i, T i)).Nonempty :=
  toroidal_wild HT HW T hT hn hc hK

/-- **Corollary 9.4 (toroidal knots).** Proved from `MainInputs`, `TubularNeighborhood` and
`WaldhausenProduct`. -/
theorem cor_9_4 (H : MainInputs) (HT : TubularNeighborhood) (HW : WaldhausenProduct)
    (T : ℕ → Set E3)
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hc : ∀ i j, i < j → ¬ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I))
    (hK : IsSimpleClosedCurve (⋂ i, T i)) :
    ¬ IsotopicallyHomogeneous (⋂ i, T i) ∧ (AmbientlyHomogeneous (⋂ i, T i) →
      ∀ (F : KIsotopy (⋂ i, T i)) (t), ∀ x ∈ ⋂ i, T i, F.at t x = x) := by
  have hw := cor_9_4_wild HT HW T hT hn hc hK
  refine ⟨fun hom => ?_, fun ha F t x hx => pinned H hK F (wild_everywhere hw ha hx) t⟩
  obtain ⟨w, hwK, hwn⟩ := hw
  exact hwn (flat_of_homogeneous H hK hom w hwK)

/-- **Corollary 9.5.** If `K` pierces no disk, every `K`-preserving isotopy is the identity on `K`.
Proved from `MainInputs`. -/
theorem cor_9_5 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hp : ∀ p ∈ K, ¬ PiercesDiskAt K p) (F : KIsotopy K) : ∀ t, ∀ x ∈ K, F.at t x = x := fun t x hx =>
  pinned H hK F ⟨hx, fun h => hp x hx
    (flat_pierced H.knotComplementH1 H.arcComplementH1 hK hx h)⟩ t

/-- **Corollary 9.6**, for one path. `K` wild at every point, `γ` a nonconstant path in `Homeo(K)`:
no jointly continuous family `s t` of homeomorphisms of `ℝ³` preserving `K` (with jointly
continuous inverses) restricts to `γ t`. Proved from `MainInputs`. -/
theorem cor_9_6 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : ∀ p ∈ K, p ∈ Wild K) (γ : I → K ≃ₜ K) (hγ : ∃ t x, γ t x ≠ γ 0 x) :
    ¬ ∃ s : I → E3 ≃ₜ E3, Continuous (fun z : I × E3 => s z.1 z.2) ∧
      Continuous (fun z : I × E3 => (s z.1).symm z.2) ∧ (∀ t, s t '' K = K) ∧
      ∀ t (x : K), s t x = γ t x := by
  rintro ⟨s, h1, -, h3, h4⟩
  obtain ⟨t, x, hx⟩ := hγ
  apply hx
  apply Subtype.ext
  rw [← h4, ← h4]
  exact const_of_path H hK hw s h1 h3 t x x.2

/-- **Corollary 9.6.** `K` wild at every point, `Γ ⊆ Homeo(K)` (with the compact-open topology)
containing a nonconstant path `γ`: there is no continuous `s : Γ → 𝓗 = {h ∈ Homeo(ℝ³) : h(K) = K}`
with `s(g)|_K = g` for all `g ∈ Γ`. Proved from `MainInputs`. -/
theorem cor_9_6_group (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : ∀ p ∈ K, p ∈ Wild K) (Γ : Set (K ≃ₜ K)) (γ : I → Γ)
    (hγc : Continuous fun z : I × K => (γ z.1).1 z.2) (hγ : ∃ t x, (γ t).1 x ≠ (γ 0).1 x) :
    letI : TopologicalSpace (K ≃ₜ K) :=
      .induced (fun g => (⟨g, g.continuous⟩ : C(K, K))) inferInstance
    ¬ ∃ s : Γ → KHomeo K, Continuous s ∧ ∀ (g : Γ) (x : K), (s g).1 x = g.1 x := by
  letI : TopologicalSpace (K ≃ₜ K) :=
    .induced (fun g => (⟨g, g.continuous⟩ : C(K, K))) inferInstance
  rintro ⟨s, hs, hsg⟩
  have hc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) (fun t => (γ t).2)
    exact ContinuousMap.continuous_of_continuous_uncurry _ hγc
  have h1 := hs.comp hc
  exact cor_9_6 H hK hw (fun t => (γ t).1) hγ
    ⟨fun t => (s (γ t)).1, KHomeo.cont_apply.comp ((h1.comp continuous_fst).prodMk continuous_snd),
     KHomeo.cont_symm_apply.comp ((h1.comp continuous_fst).prodMk continuous_snd),
     fun t => (s (γ t)).2, fun t x => hsg _ _⟩

/-- **Corollary 9.7.** For `K` ambiently homogeneous with a wild point, the set of path components
of `𝓗` has the cardinality of the continuum, and no point `h` of `𝓗` has a neighbourhood contained
in its path component; so `𝓗` is not locally path connected at any point. Proved from `MainInputs`.
(The sentence about Bothe's knot is not included.) -/
theorem cor_9_7 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : (Wild K).Nonempty) (ha : AmbientlyHomogeneous K) :
    Cardinal.mk (ZerothHomotopy (KHomeo K)) = Cardinal.continuum ∧
      ∀ h : KHomeo K, pathComponent h ∉ 𝓝 h :=
  KHomeo.components H hK hw ha

/-- **Corollary 9.8.** A topological group `𝒢` acts continuously on `M`, `K` is an invariant
1-manifold; a non-endpoint moved by an element of the path component of `1` is a locally flat point.
Proved from `MainInputs`. -/
theorem cor_9_8 (H : MainInputs) {𝒢 M : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [TopologicalSpace M] [Manifold3 M] [MulAction 𝒢 M] [ContinuousSMul 𝒢 M] {K : Set M}
    (hK : IsOneManifold K) (hinv : ∀ g : 𝒢, ∀ x ∈ K, g • x ∈ K) {p : M} (hp : IsInteriorPoint K p)
    {g : 𝒢} (hg : Joined 1 g) (hm : g • p ≠ p) : LocallyFlatAt K p :=
  (flat_iff_movable H hp).2 (action_movable hinv hg hm)

/-- **Corollary 9.8**, last sentence: an orbit of a path connected group that is a nondegenerate
1-manifold is locally flat at every point. Proved from `MainInputs`. -/
theorem cor_9_8_orbit (H : MainInputs) {𝒢 M : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [PathConnectedSpace 𝒢] [TopologicalSpace M] [Manifold3 M] [MulAction 𝒢 M]
    [ContinuousSMul 𝒢 M] (x : M) (hK : IsOneManifold (MulAction.orbit 𝒢 x))
    (hn : (MulAction.orbit 𝒢 x).Nontrivial) : ∀ p ∈ MulAction.orbit 𝒢 x,
      LocallyFlatAt (MulAction.orbit 𝒢 x) p :=
  orbit_flat H x hK hn

/-- **Corollary 9.9 (laminations).** `C ∩ D` is parametrized by `χ : Z × (-1,1) → D ∩ C`, `Z`
totally disconnected; if a motion for `C` moves `p = χ(z₀, 0)`, the local leaf of `p` is locally
flat at `p`. Proved from `MainInputs`. -/
theorem cor_9_9 (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M] {C D : Set M}
    (hD : IsOpen D) {Z : Type*} [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
    (χ : (Z × ↥(Ioo (-1 : ℝ) 1)) ≃ₜ ↥(D ∩ C)) (z₀ : Z)
    (hm : LocallyMovable C (χ (z₀, ⟨0, by norm_num⟩) : M)) :
    LocallyFlatAt (range fun s : ↥(Ioo (-1 : ℝ) 1) => (χ (z₀, s) : M)) (χ (z₀, ⟨0, by norm_num⟩)) :=
  lamination H hD χ z₀ hm

/-! ### Section 10 -/

/-- **Lemma 10.1.** `m ≥ 3`, `α ⊂ ℝᵐ` an arc whose complement is not simply connected: every open
`V ⊇ α` contains a loop in `V ∖ α` that is not null-homotopic in `ℝᵐ ∖ α`. Unconditional. -/
theorem lemma_10_1 {m : ℕ} (hm : 3 ≤ m)
    {α : Set (EuclideanSpace ℝ (Fin m))} (hα : IsArc α) (h1 : ¬ SimplyConnectedSpace ↥(αᶜ))
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V) (hαV : α ⊆ V) :
    ∃ (a : ↥(αᶜ)) (p : Path a a), (∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ V) ∧
      ¬ p.Homotopic (Path.refl a) :=
  exists_essential_near hm hα h1 hV hαV

end BingProblem.Paper
