module

public import BingProblem.Tori
public import BingProblem.Chain
public import BingProblem.Covering

/-!
# Section 6: the central element

`central_cover`: the covering that belongs to a subgroup `Λ` with a central element.
`Closing.exists_central`: Proposition 6.2.
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

theorem mapOfEq_piClass {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) {y : Y}
    {z : Z} (h : f y = z) (γ : Path y y) :
    FundamentalGroup.mapOfEq f h (piClass γ) = piClass ((γ.map f.continuous).cast h.symm h.symm) :=
  FundamentalGroup.mapOfEq_apply f h _

/-- Data attached to a point `e` of the covering space: the subgroup `Λₑ = p_* π₁(E, e)` has a central
element represented by a loop of winding number one. -/
def HasCentralLoop {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] (p : C(E, Y))
    (φ : C(Y, S1)) (e : E) (y : Y) (h : p e = y) : Prop :=
  ∃ ζ : Path y y, piClass ζ ∈ (FundamentalGroup.mapOfEq p h).range ∧
    (∀ g ∈ (FundamentalGroup.mapOfEq p h).range, Commute g (piClass ζ)) ∧ Winds φ ζ 1

theorem HasCentralLoop.move {E Y : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    [TopologicalSpace Y] {p : C(E, Y)} {φ : C(Y, S1)} {m : E} {y : Y} {h : p m = y}
    (H : HasCentralLoop p φ m y h) (e : E) (y' : Y) (h' : p e = y') :
    HasCentralLoop p φ e y' h' := by
  subst h; subst h'
  obtain ⟨ζ, ⟨g, hg⟩, hcomm, hw⟩ := H
  obtain ⟨ζ', rfl⟩ := piClass_surj g
  rw [mapOfEq_piClass, piClass_eq] at hg
  have hg' : (ζ'.map p.continuous).Homotopic ζ := hg
  let β : Path m e := PathConnectedSpace.somePath m e
  let ξ : Path e e := (β.symm.trans ζ').trans β
  refine ⟨ξ.map p.continuous, ⟨piClass ξ, by rw [mapOfEq_piClass]; rfl⟩, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨δ, rfl⟩ := piClass_surj g
    -- conjugate back to `m`
    have h1 := hcomm _ ⟨piClass ((β.trans δ).trans β.symm), rfl⟩
    rw [mapOfEq_piClass] at h1 ⊢
    have h2 : Path.Homotopic.Quotient.mk (ζ'.map p.continuous) = .mk ζ :=
      Path.Homotopic.Quotient.eq.2 hg'
    -- translate to path classes
    have h3 : (Path.Homotopic.Quotient.mk (ζ'.map p.continuous)).trans
        (((Path.Homotopic.Quotient.mk (β.map p.continuous)).trans (.mk (δ.map p.continuous))).trans
          (Path.Homotopic.Quotient.mk (β.map p.continuous)).symm) =
        (((Path.Homotopic.Quotient.mk (β.map p.continuous)).trans (.mk (δ.map p.continuous))).trans
          (Path.Homotopic.Quotient.mk (β.map p.continuous)).symm).trans
          (.mk (ζ'.map p.continuous)) := by
      rw [h2]
      have e1 : Path.Homotopic.Quotient.mk (((β.trans δ).trans β.symm).map p.continuous) =
          ((Path.Homotopic.Quotient.mk (β.map p.continuous)).trans (.mk (δ.map p.continuous))).trans
          (Path.Homotopic.Quotient.mk (β.map p.continuous)).symm := by
        rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← e1]; exact h1
    have e2 : Path.Homotopic.Quotient.mk (ξ.map p.continuous) =
        ((Path.Homotopic.Quotient.mk (β.map p.continuous)).symm.trans
          (.mk (ζ'.map p.continuous))).trans (.mk (β.map p.continuous)) := by
      simp only [ξ]
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    change (Path.Homotopic.Quotient.mk (ξ.map p.continuous)).trans (.mk (δ.map p.continuous)) =
      (Path.Homotopic.Quotient.mk (δ.map p.continuous)).trans (.mk (ξ.map p.continuous))
    rw [e2]
    generalize Path.Homotopic.Quotient.mk (β.map p.continuous) = b at *
    generalize Path.Homotopic.Quotient.mk (δ.map p.continuous) = d at *
    generalize Path.Homotopic.Quotient.mk (ζ'.map p.continuous) = z at *
    have h4 := congrArg (fun q => (b.symm.trans q).trans b) h3
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h4
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h4
    simpa only [← Path.Homotopic.Quotient.trans_assoc] using h4
  · have h1 : Winds φ (ζ'.map p.continuous) 1 := hw.homotopic hg'.symm
    obtain ⟨r, hr⟩ := winds_exists φ (β.map p.continuous)
    have h2 : Winds φ (((β.map p.continuous).symm.trans (ζ'.map p.continuous)).trans
        (β.map p.continuous)) (-r + 1 + r) := (hr.symm.trans h1).trans hr
    have h3 : ξ.map p.continuous = ((β.map p.continuous).symm.trans (ζ'.map p.continuous)).trans
        (β.map p.continuous) := by
      simp only [ξ]; rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    rw [h3]; convert h2 using 1; ring

/-- The covering of a subgroup `Λ`: a map whose fundamental group lies in `Λ` lifts to it, and a
central loop of `Λ` gives central loops everywhere. -/
theorem central_cover {Y A : Type} [TopologicalSpace Y] [Manifold3 Y]
    [PathConnectedSpace Y] [TopologicalSpace A] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, Y)) (a₀ : A) (φ : C(Y, S1)) (Λ : Subgroup (FundamentalGroup Y (f a₀)))
    (hf : (FundamentalGroup.map f a₀).range ≤ Λ) (ζ : Path (f a₀) (f a₀)) (hζ : piClass ζ ∈ Λ)
    (hcomm : ∀ g ∈ Λ, Commute g (piClass ζ)) (hw : Winds φ ζ 1) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, Y)) (F : C(A, E)), IsCoveringMap p ∧
      (∀ x, p (F x) = f x) ∧ ∀ (e : E) (y : Y) (h : p e = y), HasCentralLoop p φ e y h := by
  obtain ⟨E, _, p, m, hm, hE, hp, hΛ⟩ := coveringOfSubgroup Y (f a₀) Λ
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := a₀)
    (e₀ := m) hm (by rw [← hΛ] at hf; exact hf)
  have h0 : HasCentralLoop p φ m (f a₀) hm := ⟨ζ, hΛ ▸ hζ, hΛ ▸ hcomm, hw⟩
  exact ⟨E, inferInstance, p, F, hp, fun x => congrFun hF x, fun e y h => h0.move e y h⟩

/-- The fundamental group of `B × S¹` is generated by loops in `B` and the circle. -/
theorem range_prod_circle_le {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    (f : C(B × S1, Y)) (y : B) (Λ : Subgroup (FundamentalGroup Y (f (y, 0))))
    (h1 : ∀ ω : Path y y, piClass (ω.map (f := fun x => f (x, 0)) (by fun_prop)) ∈ Λ)
    (h2 : piClass (loopPath ⟨fun s => f (y, s), by fun_prop⟩) ∈ Λ) :
    (FundamentalGroup.map f (y, 0)).range ≤ Λ := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨γ, rfl⟩ := piClass_surj g
  let γ₁ : Path y y := γ.map continuous_fst
  let γ₂ : Path (0 : S1) 0 := γ.map continuous_snd
  let i : C(S1, B × S1) := ⟨fun s => (y, s), by fun_prop⟩
  let j : C(B, B × S1) := ⟨fun x => (x, 0), by fun_prop⟩
  have e1 : piClass γ = piClass ((γ₁.map j.continuous).trans (γ₂.map i.continuous)) := by
    rw [piClass_eq]
    have h3 : (γ₁.map j.continuous).trans (γ₂.map i.continuous) =
        (γ₁.trans (Path.refl y)).prod ((Path.refl (0 : S1)).trans γ₂) := by
      rw [← Path.trans_prod_eq_prod_trans]; rfl
    have h4 : γ = γ₁.prod γ₂ := by ext t <;> rfl
    rw [h3]; conv_lhs => rw [h4]
    refine Path.Homotopic.symm ?_
    have a1 : (γ₁.trans (Path.refl y)).Homotopic γ₁ := ⟨(Path.Homotopy.transRefl γ₁)⟩
    have a2 : ((Path.refl (0 : S1)).trans γ₂).Homotopic γ₂ := ⟨(Path.Homotopy.reflTrans γ₂)⟩
    obtain ⟨H1⟩ := a1; obtain ⟨H2⟩ := a2
    exact ⟨Path.Homotopic.prodHomotopy H1 H2⟩
  rw [e1, piClass_trans, map_mul]
  refine mul_mem ?_ (h1 γ₁)
  -- the circle factor is a power of the generator
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Winds (ContinuousMap.id S1) γ₂ n := by
    obtain ⟨r, hr⟩ := winds_exists (ContinuousMap.id S1) γ₂
    obtain ⟨n, rfl⟩ := hr.int; exact ⟨n, hr⟩
  let gen : Path (0 : S1) 0 := loopPath (ContinuousMap.id S1)
  have hgen : windZ (ContinuousMap.id S1) (0 : S1) (piClass gen) = Multiplicative.ofAdd 1 :=
    windZ_eq_iff.2 ⟨⟨fun t => (t : ℝ), by fun_prop⟩, fun t => rfl, by simp⟩
  have h5 : piClass γ₂ = piClass gen ^ n := by
    have h6 : windZ (ContinuousMap.id S1) (0 : S1) (piClass γ₂ * (piClass gen ^ n)⁻¹) =
        Multiplicative.ofAdd 0 := by
      rw [map_mul, map_inv, map_zpow, hgen, windZ_eq_iff.2 hn, ← ofAdd_zsmul]; simp
    obtain ⟨δ, hδ⟩ := piClass_surj (piClass γ₂ * (piClass gen ^ n)⁻¹)
    rw [← hδ, windZ_eq_iff] at h6
    have h7 : piClass δ = 1 := by
      rw [← piClass_refl, piClass_eq]; exact circle_trivial (by exact_mod_cast h6)
    rw [h7] at hδ
    exact mul_inv_eq_one.1 hδ.symm
  have h8 : FundamentalGroup.map f (y, 0) (piClass (γ₂.map i.continuous)) =
      FundamentalGroup.map (f.comp i) 0 (piClass γ₂) := rfl
  rw [h8, h5, map_zpow]
  exact zpow_mem h2 n

namespace Closing
variable {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)

/-- The track of `a`, unrolled: `θ̂ (T (a, t)) = u t mod 1` with `u (t + 1) = u t + 1`. -/
theorem exists_track : ∃ u : ℝ → ℝ, Continuous u ∧ (∀ t, u (t + 1) = u t + 1) ∧
    ∀ t : ℝ, c.thetaHat (c.T (c.ctr, (t : S1))) = (u t : S1) := by
  let φ : C(S1, S1) := ⟨fun s => c.thetaHat (c.T (c.ctr, s)), by fun_prop⟩
  have h1 : HasDegree φ (ContinuousMap.id S1) 1 := c.T_deg c.ctr
  have hid : ∀ γ : Path (0 : S1) 0, ∀ n : ℤ, Winds (ContinuousMap.id S1) γ n → Winds φ γ n := by
    intro γ n hn
    let L : Path (0 : S1) 0 := loopPath (ContinuousMap.id S1)
    have hgen : windZ (ContinuousMap.id S1) (0 : S1) (piClass L) =
        Multiplicative.ofAdd 1 :=
      windZ_eq_iff.2 ⟨⟨fun t => (t : ℝ), by fun_prop⟩, fun t => rfl, by simp⟩
    have h2 := range_prod_circle_le (B := Unit)
      (⟨fun x => x.2, by fun_prop⟩ : C(Unit × S1, S1)) ()
      (Subgroup.zpowers (piClass L))
      (fun ω => by
        have : ω.map (f := fun x : Unit => (0 : S1)) (by fun_prop) = Path.refl 0 := by
          ext t; rfl
        have h3 : piClass (ω.map (f := fun x : Unit => (0 : S1)) (by fun_prop)) = 1 := by
          rw [this]; rfl
        exact h3 ▸ one_mem _)
      (Subgroup.mem_zpowers _)
    have h3 := h2 ⟨piClass ((Path.refl ()).prod γ), rfl⟩
    have h4 : piClass γ ∈ Subgroup.zpowers (piClass L) := h3
    obtain ⟨k, hk'⟩ := h4
    have hk : piClass L ^ k = piClass γ := hk'
    have h5 : k = n := by
      have := windZ_eq_iff.2 hn
      rw [← hk, map_zpow, hgen, ← ofAdd_zsmul] at this
      simpa using Multiplicative.ofAdd.injective this
    subst h5
    have h6 : windZ φ (0 : S1) (piClass L) = Multiplicative.ofAdd 1 :=
      windZ_eq_iff.2 h1
    refine windZ_eq_iff.1 ?_
    rw [← hk, map_zpow, h6, ← ofAdd_zsmul]; simp
  obtain ⟨g, hg⟩ := exists_real_lift (φ - ContinuousMap.id S1) (0 : S1) (fun γ => by
    obtain ⟨r, hr⟩ := winds_exists (ContinuousMap.id S1) γ
    obtain ⟨n, rfl⟩ := hr.int
    have := (hid γ n hr).sub hr
    simpa using this)
  have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
  refine ⟨fun t => t + g (t : S1), by fun_prop, fun t => ?_, fun t => ?_⟩
  · simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]; ring
  · rw [AddCircle.coe_add, hg]; simp [φ]

/-- **Proposition 6.2** (consequence form). -/
theorem exists_central (H5 : SmallRegions) (hK : IsSimpleClosedCurve K) (ha : a ∈ K)
    {N₀ : Set c.X} (h₀ : c.IsNbhd N₀) :
    ∃ (Ns : Set c.X) (hs : Ns ⊆ interior N₀), c.IsNbhd Ns ∧
      ∀ x : ↥(Ns \ c.Khat), ∃ (Λ : Subgroup (FundamentalGroup ↥(interior N₀ \ c.Khat)
          (incl (diff_subset_diff_left hs) x)))
        (ζ : Path (incl (diff_subset_diff_left hs) x) (incl (diff_subset_diff_left hs) x)),
        (FundamentalGroup.map (incl (diff_subset_diff_left hs)) x).range ≤ Λ ∧ piClass ζ ∈ Λ ∧
        (∀ g ∈ Λ, Commute g (piClass ζ)) ∧ Winds (c.thetaHat.comp (inclTop _)) ζ 1 := by
  have hKcl := (scc_compact hK).isClosed
  have hKhcl : IsClosed c.Khat := c.Khat_compact.isClosed
  -- the space `M₀`
  set M₀ : Set c.X := interior N₀ \ c.Khat
  have hM₀o : IsOpen M₀ := isOpen_interior.sdiff hKhcl
  have hM₀p : IsPathConnected M₀ := isPathConnected_diff isOpen_interior h₀.conn hKhcl c.Khat_embeds
  haveI := Manifold3.of_isOpen hM₀o
  haveI : PathConnectedSpace M₀ := isPathConnected_iff_pathConnectedSpace.1 hM₀p
  -- the ball
  obtain ⟨ρ₁, hρ₁, hs₁, hT₁⟩ := c.T_small ha isOpen_interior h₀.sub
  obtain ⟨ρ₂, hρ₂, hs₂, hT₂⟩ := c.T_emb
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hsV : ball a ρ ⊆ ball a c.ρ₀ := (ball_subset_ball (min_le_left _ _)).trans hs₁
  -- `Tr y s = T (y, s)` on the small ball
  let Tr : C(ball a ρ × S1, c.X) := ⟨fun q => c.T (⟨q.1, hsV q.1.2⟩, q.2), by fun_prop⟩
  have hTr0 : ∀ q, Tr q ∈ interior N₀ := fun q =>
    hT₁ ⟨q.1, ball_subset_ball (min_le_left _ _) q.1.2⟩ q.2
  have hTrK : ∀ y s, Tr (y, s) ∈ c.Khat ↔ (y : E3) ∈ K := fun y s => c.T_mem _ _
  have hTre : ∀ s, IsOpenEmbedding fun y : ball a ρ => Tr (y, s) := by
    intro s
    have hsub : ball a ρ ⊆ ball a ρ₂ := ball_subset_ball (min_le_right _ _)
    have h1 : IsOpenEmbedding (Set.inclusion hsub) := by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [Set.range_inclusion]; exact isOpen_ball.preimage continuous_subtype_val
    exact (hT₂ s).comp h1
  let o : ball a ρ := ⟨a, mem_ball_self hρ⟩
  have hoK : ∀ s, Tr (o, s) ∈ c.Khat := fun s => (hTrK o s).2 ha
  -- the punctured ball
  have hBp : IsPathConnected (ball a ρ \ K) :=
    isPathConnected_diff isOpen_ball ((convex_ball a ρ).isConnected ⟨a, mem_ball_self hρ⟩) hKcl (scc_embeds hK)
  haveI : PathConnectedSpace ↥(ball a ρ \ K) := isPathConnected_iff_pathConnectedSpace.1 hBp
  haveI : LocallyPathConnectedSpace ↥(ball a ρ \ K) :=
    (isOpen_ball.sdiff hKcl).locallyPathConnectedSpace
  haveI : LocallyPathConnectedSpace S1 :=
    (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace
  let j : ↥(ball a ρ \ K) → ball a ρ := fun y => ⟨y, y.2.1⟩
  have hj : Continuous j := by fun_prop
  let f : C(↥(ball a ρ \ K) × S1, M₀) :=
    ⟨fun q => ⟨Tr (j q.1, q.2), hTr0 _, fun h => q.1.2.2 ((hTrK _ _).1 h)⟩, by fun_prop⟩
  obtain ⟨y₀⟩ : Nonempty ↥(ball a ρ \ K) := inferInstance
  let φ : C(M₀, S1) := c.thetaHat.comp (inclTop _)
  -- the group `Λ`
  let ζ : Path (f (y₀, 0)) (f (y₀, 0)) := loopPath ⟨fun s => f (y₀, s), by fun_prop⟩
  let i₀ : C(↥(ball a ρ \ K), M₀) := ⟨fun x => f (x, 0), by fun_prop⟩
  let Λ : Subgroup (FundamentalGroup M₀ (f (y₀, 0))) :=
    (FundamentalGroup.map i₀ y₀).range ⊔ Subgroup.zpowers (piClass ζ)
  have hζΛ : piClass ζ ∈ Λ := (le_sup_right : _ ≤ Λ) (Subgroup.mem_zpowers _)
  have hΛc : ∀ g ∈ Λ, Commute g (piClass ζ) := by
    have h1 : Λ ≤ Subgroup.centralizer {piClass ζ} := by
      refine sup_le ?_ ?_
      · rintro _ ⟨g, rfl⟩
        obtain ⟨ω, rfl⟩ := piClass_surj g
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact (commute_of_torus f y₀ ω).eq
      · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
    intro g hg
    exact Subgroup.mem_centralizer_singleton_iff.1 (h1 hg)
  have hfΛ : (FundamentalGroup.map f (y₀, 0)).range ≤ Λ :=
    range_prod_circle_le f y₀ Λ (fun ω => (le_sup_left : _ ≤ Λ) ⟨piClass ω, rfl⟩) hζΛ
  have hζw : Winds φ ζ 1 := by
    have := c.T_deg ⟨y₀, hsV y₀.2.1⟩
    unfold HasDegree at this
    exact_mod_cast this
  obtain ⟨E, _, p, F, hp, hpF, hcent⟩ :=
    central_cover f (y₀, 0) φ Λ hfΛ ζ hζΛ hΛc hζw
  -- local form of the lifts: near `(a, s)`, the lift `F (·, s₁)` is the section with index `s`
  have hlocal : ∀ s : S1, ∀ᶠ q : ball a ρ × S1 in 𝓝 (o, s), ∃ y₁ : ball a ρ, Tr (y₁, s) = Tr q ∧
      ∀ (h : (q.1 : E3) ∉ K) (h₁ : (y₁ : E3) ∉ K),
        F (⟨q.1, q.1.2, h⟩, q.2) = F (⟨y₁, y₁.2, h₁⟩, s) := by
    intro s
    obtain ⟨t, rfl⟩ := coe_surj s
    have hro : IsOpen (range fun y : ball a ρ => Tr (y, (t : S1))) := (hTre t).isOpen_range
    have h1 : ∀ᶠ q : ball a ρ × ℝ in 𝓝 (o, t), Tr (q.1, (q.2 : S1)) ∈
        range fun y : ball a ρ => Tr (y, (t : S1)) := by
      have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
      have : ContinuousAt (fun q : ball a ρ × ℝ => Tr (q.1, (q.2 : S1))) (o, t) := by fun_prop
      exact this (hro.mem_nhds ⟨o, rfl⟩)
    rw [nhds_prod_eq] at h1
    obtain ⟨U, hU, J, hJ, hUJ⟩ := Filter.mem_prod_iff.1 h1
    obtain ⟨η, hη, hηJ⟩ := Metric.mem_nhds_iff.1 hJ
    rw [Real.ball_eq_Ioo] at hηJ
    -- the inverse of `T (·, t)`
    haveI : Nonempty (ball a ρ) := ⟨o⟩
    set e := (hTre t).toOpenPartialHomeomorph
    have he : ∀ y, e.symm (Tr (y, (t : S1))) = y := fun y =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (hTre t)
    have key : ∀ y ∈ U, ∀ t₁ ∈ Ioo (t - η) (t + η), ∃ y₁ : ball a ρ,
        Tr (y₁, (t : S1)) = Tr (y, (t₁ : S1)) ∧ ∀ (h : (y : E3) ∉ K) (h₁ : (y₁ : E3) ∉ K),
        F (⟨y, y.2, h⟩, (t₁ : S1)) = F (⟨y₁, y₁.2, h₁⟩, (t : S1)) := by
      intro y hy t₁ ht₁
      have hr : ∀ τ ∈ Ioo (t - η) (t + η), Tr (y, (τ : S1)) ∈
          range fun y : ball a ρ => Tr (y, (t : S1)) := fun τ hτ => hUJ (mk_mem_prod hy (hηJ hτ))
      have hb : ∀ τ ∈ Ioo (t - η) (t + η),
          Tr (e.symm (Tr (y, (τ : S1))), (t : S1)) = Tr (y, (τ : S1)) := by
        intro τ hτ
        obtain ⟨y₁, hy₁⟩ := hr τ hτ
        rw [← hy₁]; simp only [he]
      refine ⟨e.symm (Tr (y, (t₁ : S1))), hb t₁ ht₁, fun h h₁ => ?_⟩
      have hnK : ∀ τ ∈ Ioo (t - η) (t + η), ((e.symm (Tr (y, (τ : S1)))) : E3) ∉ K := by
        intro τ hτ hh
        exact h ((hTrK _ _).1 (hb τ hτ ▸ (hTrK _ (t : S1)).2 hh))
      have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
      haveI : PreconnectedSpace ↥(Ioo (t - η) (t + η)) :=
        Subtype.preconnectedSpace isPreconnected_Ioo
      have hcs : Continuous fun τ : ↥(Ioo (t - η) (t + η)) =>
          e.symm (Tr (y, ((τ : ℝ) : S1))) := by
        have h2 : ContinuousOn e.symm (range fun y : ball a ρ => Tr (y, (t : S1))) := by
          have := e.continuousOn_symm
          rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
        exact h2.comp_continuous (by fun_prop) fun τ => hr τ τ.2
      have h3 := hp.eq_of_comp_eq
        (g₁ := fun τ : ↥(Ioo (t - η) (t + η)) => F (⟨y, y.2, h⟩, ((τ : ℝ) : S1)))
        (g₂ := fun τ : ↥(Ioo (t - η) (t + η)) =>
          F (⟨e.symm (Tr (y, ((τ : ℝ) : S1))), (e.symm (Tr (y, ((τ : ℝ) : S1)))).2, hnK τ τ.2⟩,
            (t : S1))) (by fun_prop) (by fun_prop) (by
          ext τ
          simp only [Function.comp, hpF]
          exact (hb τ τ.2).symm) ⟨t, by linarith, by linarith⟩ (by
          simp only [he])
      exact congrFun h3 ⟨t₁, ht₁⟩
    -- back to the circle
    have hopen : IsOpen ((fun r : ℝ => (r : S1)) '' Ioo (t - η) (t + η)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hU (hopen.mem_nhds ⟨t, ⟨by linarith, by linarith⟩, rfl⟩)]
    rintro ⟨y, _⟩ ⟨hy, t₁, ht₁, rfl⟩
    exact key y hy t₁ ht₁
  -- agreement of two sections near a point of `K̂`
  let Agree : S1 → S1 → c.X → Prop := fun s s' x => ∃ D : Set c.X, IsOpen D ∧ x ∈ D ∧
    ∀ y y' : ↥(ball a ρ \ K), Tr (j y, s) ∈ D → Tr (j y, s) = Tr (j y', s') →
      F (y, s) = F (y', s')
  -- a point of `K̂` is a limit of points off `K̂`; cells minus `K̂` are connected
  have hcell : ∀ {O : Set c.X}, IsOpen O → ∀ {x : c.X}, x ∈ O → ∃ D, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧
      IsPathConnected (D \ c.Khat) := by
    intro O hO x hx
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_cell hO hx
    exact ⟨D, h1, h2, h3, isPathConnected_diff h1 h4 hKhcl c.Khat_embeds⟩
  have hsymm : ∀ s s' x, Agree s s' x → Agree s' s x := by
    rintro s s' x ⟨D, h1, h2, h3⟩
    exact ⟨D, h1, h2, fun y y' hy hyy => (h3 y' y (hyy ▸ hy) hyy.symm).symm⟩
  have htrans : ∀ s s' s'' x, x ∈ (range fun y : ball a ρ => Tr (y, s')) → x ∈ c.Khat →
      Agree s s' x → Agree s' s'' x → Agree s s'' x := by
    rintro s s' s'' x hx _ ⟨D, h1, h2, h3⟩ ⟨D', h1', h2', h3'⟩
    refine ⟨(D ∩ D') ∩ range fun y : ball a ρ => Tr (y, s'),
      (h1.inter h1').inter (hTre s').isOpen_range, ⟨⟨h2, h2'⟩, hx⟩, fun y y' hy hyy => ?_⟩
    obtain ⟨⟨hyD, hyD'⟩, z, hz⟩ := hy
    simp only at hz
    have hzK : (z : E3) ∉ K := fun h =>
      y.2.2 ((hTrK _ _).1 (hz ▸ (hTrK z s').2 h))
    have e1 := h3 y ⟨z, z.2, hzK⟩ hyD hz.symm
    have e2 := h3' ⟨z, z.2, hzK⟩ y' (by change Tr (z, s') ∈ D'; rw [hz]; exact hyD')
      (by change Tr (z, s') = _; rw [hz]; exact hyy)
    exact e1.trans e2
  have hmoveX : ∀ s s' (D : Set c.X), IsOpen D → IsPathConnected (D \ c.Khat) →
      (D ⊆ (range fun y : ball a ρ => Tr (y, s)) ∩ range fun y : ball a ρ => Tr (y, s')) →
      ∀ x ∈ D, Agree s s' x → ∀ x' ∈ D, Agree s s' x' := by
    rintro s s' D hD hDp hDs x hx ⟨D₁, h1, h2, h3⟩ x' hx'
    -- one point `z ∈ D ∩ D₁ ∖ K̂`
    obtain ⟨D₂, h4, h5, h6, h7⟩ := hcell (hD.inter h1) ⟨hx, h2⟩
    obtain ⟨z, hz, hzK⟩ := h7.nonempty
    haveI : Nonempty (ball a ρ) := ⟨o⟩
    set e := (hTre s).toOpenPartialHomeomorph
    set e' := (hTre s').toOpenPartialHomeomorph
    have he : ∀ y, e.symm (Tr (y, s)) = y := fun y =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (hTre s)
    have he' : ∀ y, e'.symm (Tr (y, s')) = y := fun y =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (hTre s')
    have hb : ∀ w ∈ D, Tr (e.symm w, s) = w := fun w hw => by
      obtain ⟨y, hy⟩ := (hDs hw).1; simp only at hy; rw [← hy, he]
    have hb' : ∀ w ∈ D, Tr (e'.symm w, s') = w := fun w hw => by
      obtain ⟨y, hy⟩ := (hDs hw).2; simp only at hy; rw [← hy, he']
    have hn : ∀ w ∈ D \ c.Khat, (e.symm w : E3) ∉ K := fun w hw h =>
      hw.2 (hb w hw.1 ▸ (hTrK _ s).2 h)
    have hn' : ∀ w ∈ D \ c.Khat, (e'.symm w : E3) ∉ K := fun w hw h =>
      hw.2 (hb' w hw.1 ▸ (hTrK _ s').2 h)
    have hce : ContinuousOn e.symm D := by
      have := e.continuousOn_symm
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
      exact this.mono fun w hw => (hDs hw).1
    have hce' : ContinuousOn e'.symm D := by
      have := e'.continuousOn_symm
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
      exact this.mono fun w hw => (hDs hw).2
    haveI : PreconnectedSpace ↥(D \ c.Khat) :=
      Subtype.preconnectedSpace hDp.isConnected.isPreconnected
    have hcs : Continuous fun w : ↥(D \ c.Khat) => e.symm w :=
      hce.comp_continuous continuous_subtype_val fun w => w.2.1
    have hcs' : Continuous fun w : ↥(D \ c.Khat) => e'.symm w :=
      hce'.comp_continuous continuous_subtype_val fun w => w.2.1
    have hzD : z ∈ D \ c.Khat := ⟨(h6 hz).1, hzK⟩
    have h8 := hp.eq_of_comp_eq
      (g₁ := fun w : ↥(D \ c.Khat) => F (⟨e.symm w, (e.symm (w : c.X)).2, hn w w.2⟩, s))
      (g₂ := fun w : ↥(D \ c.Khat) => F (⟨e'.symm w, (e'.symm (w : c.X)).2, hn' w w.2⟩, s'))
      (by fun_prop) (by fun_prop) (by
        ext w
        simp only [Function.comp, hpF]
        exact (hb w w.2.1).trans (hb' w w.2.1).symm) ⟨z, hzD⟩
      (h3 _ _ (by change Tr (e.symm z, s) ∈ D₁; rw [hb z hzD.1]; exact (h6 hz).2)
        ((hb z hzD.1).trans (hb' z hzD.1).symm))
    refine ⟨D, hD, hx', fun y y' hy hyy => ?_⟩
    have hyK : Tr (j y, s) ∉ c.Khat := fun h => y.2.2 ((hTrK _ _).1 h)
    have h9 := congrFun h8 ⟨Tr (j y, s), hy, hyK⟩
    simp only at h9
    have e1 : (⟨e.symm (Tr (j y, s)), (e.symm (Tr (j y, s))).2, hn _ ⟨hy, hyK⟩⟩ :
        ↥(ball a ρ \ K)) = y := Subtype.ext (by simp only [he]; rfl)
    have e2 : (⟨e'.symm (Tr (j y, s)), (e'.symm (Tr (j y, s))).2, hn' _ ⟨hy, hyK⟩⟩ :
        ↥(ball a ρ \ K)) = y' := Subtype.ext (by simp only [hyy, he']; rfl)
    rw [e1, e2] at h9; exact h9
  -- the track
  obtain ⟨u, huc, hu1, huT⟩ := c.exists_track
  have hqc : Continuous fun v : ℝ => c.q (v : S1) :=
    c.q.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hTq : ∀ t : ℝ, Tr (o, (t : S1)) = c.q (u t : S1) := by
    intro t
    have : Tr (o, (t : S1)) = c.T (c.ctr, (t : S1)) := rfl
    rw [this, ← huT, c.q_theta ((c.T_mem _ _).2 ha)]
  -- intervals of levels
  have hint : ∀ t : ℝ, ∃ δ > 0, ∀ v ∈ Ioo (u t - δ) (u t + δ),
      c.q (v : S1) ∈ range fun y : ball a ρ => Tr (y, (t : S1)) := by
    intro t
    have h1 : ∀ᶠ v in 𝓝 (u t), c.q ((v : ℝ) : S1) ∈ range fun y : ball a ρ => Tr (y, (t : S1)) :=
      hqc.continuousAt ((hTre t).isOpen_range.mem_nhds ⟨o, hTq t⟩)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 h1
    rw [Real.ball_eq_Ioo] at hδs; exact ⟨δ, hδ, hδs⟩
  choose δ hδ hδs using hint
  have hsame : ∀ t t' : ℝ, u t = u t' → Agree (t : S1) (t' : S1) (Tr (o, (t : S1))) := by
    intro t t' h
    rw [hTq t]
    refine agree_of_same_level (u := u) (A := fun t => Ioo (u t - δ t) (u t + δ t))
      (R := fun t t' d => Agree (t : S1) (t' : S1) (c.q (d : S1))) huc (fun t => isOpen_Ioo)
      (fun t => ordConnected_Ioo) (fun t => ⟨by linarith [hδ t], by linarith [hδ t]⟩) ?_ ?_ ?_ ?_ ?_
      h
    · intro t d _
      refine ⟨univ, isOpen_univ, mem_univ _, fun y y' _ hyy => ?_⟩
      have : j y = j y' := (hTre t).injective hyy
      rw [show y = y' from Subtype.ext (congrArg (fun w : ball a ρ => (w : E3)) this)]
    · exact fun t t' d => hsymm _ _ _
    · intro t t' t'' d hd
      exact htrans _ _ _ _ (hδs t' d hd) (c.q_range ▸ ⟨_, rfl⟩)
    · -- moving along a common interval of levels
      intro t t' d hd d' hd' hR
      set J := Ioo (u t - δ t) (u t + δ t) ∩ Ioo (u t' - δ t') (u t' + δ t')
      have hJp : IsPreconnected J := (ordConnected_Ioo.inter ordConnected_Ioo).isPreconnected
      have hlc : ∀ v ∈ J, ∀ᶠ v' : ℝ in 𝓝 v, (Agree (t : S1) (t' : S1) (c.q (v' : S1)) ↔
          Agree (t : S1) (t' : S1) (c.q (v : S1))) := by
        intro v hv
        obtain ⟨D, h1, h2, h3, h4⟩ := hcell ((hTre t).isOpen_range.inter (hTre t').isOpen_range)
          ⟨hδs t v hv.1, hδs t' v hv.2⟩
        filter_upwards [(hqc.continuousAt (x := v)).eventually_mem (h1.mem_nhds h2)] with v' hv'
        exact ⟨fun h => hmoveX _ _ D h1 h4 h3 _ hv' h _ h2,
          fun h => hmoveX _ _ D h1 h4 h3 _ h2 h _ hv'⟩
      by_contra hn
      have hP : IsOpen {v : ℝ | ∀ᶠ v' : ℝ in 𝓝 v, Agree (t : S1) (t' : S1) (c.q (v' : S1))} :=
        isOpen_setOf_eventually_nhds
      have hQ : IsOpen {v : ℝ | ∀ᶠ v' : ℝ in 𝓝 v, ¬ Agree (t : S1) (t' : S1) (c.q (v' : S1))} :=
        isOpen_setOf_eventually_nhds
      obtain ⟨x, -, hx1, hx2⟩ := hJp _ _ hP hQ (fun v hv => by
        by_cases h : Agree (t : S1) (t' : S1) (c.q (v : S1))
        · exact Or.inl ((hlc v hv).mono fun v' h' => h'.2 h)
        · exact Or.inr ((hlc v hv).mono fun v' h' h'' => h (h'.1 h'')))
        ⟨d, hd, (hlc d hd).mono fun v' h' => h'.2 hR⟩
        ⟨d', hd', (hlc d' hd').mono fun v' h' h'' => hn (h'.1 h'')⟩
      exact hx2.self_of_nhds hx1.self_of_nhds
    · -- neighbouring times
      intro t
      have h1 := hlocal (t : S1)
      rw [nhds_prod_eq] at h1
      obtain ⟨U, hU, J, hJ, hUJ⟩ := Filter.mem_prod_iff.1 h1
      have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
      filter_upwards [hc.continuousAt hJ] with t' ht'
      obtain ⟨U', hU'U, hU'o, hoU'⟩ := _root_.mem_nhds_iff.1 hU
      rw [← hTq t']
      refine hsymm _ _ _ ⟨(fun y : ball a ρ => Tr (y, (t' : S1))) '' U', (hTre t').isOpenMap _ hU'o,
        ⟨o, hoU', rfl⟩, fun y y' hy hyy => ?_⟩
      obtain ⟨z, hz, hzy⟩ := hy
      have hzy' : z = j y := (hTre t').injective hzy
      subst hzy'
      obtain ⟨y₁, h2, h3⟩ := hUJ (mk_mem_prod (hU'U hz) ht')
      have h4 : y₁ = j y' := (hTre (t : S1)).injective (h2.trans hyy)
      subst h4
      exact h3 y.2.2 y'.2.2
  have hsame' : ∀ s s' : S1, Tr (o, s) = Tr (o, s') → Agree s s' (Tr (o, s)) := by
    intro s s' h
    obtain ⟨t, rfl⟩ := coe_surj s
    obtain ⟨t', rfl⟩ := coe_surj s'
    have h1 : ((u t - u t' : ℝ) : S1) = 0 := by
      rw [AddCircle.coe_sub, ← huT, ← huT]
      have : c.T (c.ctr, (t : S1)) = c.T (c.ctr, (t' : S1)) := h
      rw [this, sub_self]
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h1
    have hun : ∀ n : ℕ, ∀ t, u (t + n) = u t + n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => intro t; push_cast; rw [← add_assoc, hu1, ih]; ring
    have huz : ∀ n : ℤ, ∀ t, u (t + n) = u t + n := by
      intro n t
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact_mod_cast hun m t
      · have := hun m (t + ((-(m : ℤ) : ℤ) : ℝ))
        push_cast at this ⊢
        rw [neg_add_cancel_right] at this; linarith
    have h2 : ((t' + n : ℝ) : S1) = (t' : S1) := by
      rw [AddCircle.coe_add, (coe_eq_zero (r := (n : ℝ))).2 ⟨n, rfl⟩, add_zero]
    have h3 := hsame t (t' + n) (by rw [huz]; linarith)
    rwa [h2] at h3
  -- uniform version
  have hunif : ∀ᶠ q : ball a ρ × ball a ρ in 𝓝 (o, o), ∀ ss ∈ (univ : Set (S1 × S1)),
      ∀ (h : (q.1 : E3) ∉ K) (h' : (q.2 : E3) ∉ K), Tr (q.1, ss.1) = Tr (q.2, ss.2) →
        F (⟨q.1, q.1.2, h⟩, ss.1) = F (⟨q.2, q.2.2, h'⟩, ss.2) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    rintro ⟨s, s'⟩ -
    have hp1 : Tendsto (fun z : (ball a ρ × ball a ρ) × (S1 × S1) => (z.1.1, z.2.1))
        (𝓝 ((o, o), (s, s'))) (𝓝 (o, s)) :=
      (by fun_prop : Continuous fun z : (ball a ρ × ball a ρ) × (S1 × S1) =>
        (z.1.1, z.2.1)).tendsto _
    have hp2 : Tendsto (fun z : (ball a ρ × ball a ρ) × (S1 × S1) => (z.1.2, z.2.2))
        (𝓝 ((o, o), (s, s'))) (𝓝 (o, s')) :=
      (by fun_prop : Continuous fun z : (ball a ρ × ball a ρ) × (S1 × S1) =>
        (z.1.2, z.2.2)).tendsto _
    by_cases hss : Tr (o, s) = Tr (o, s')
    · obtain ⟨D, h1, h2, h3⟩ := hsame' s s' hss
      have hD : ∀ᶠ q : ball a ρ × S1 in 𝓝 (o, s), Tr q ∈ D :=
        Tr.continuous.continuousAt (h1.mem_nhds h2)
      filter_upwards [hp1.eventually (hlocal s), hp2.eventually (hlocal s'), hp1.eventually hD]
        with z hz1 hz2 hz3 h h' heq
      obtain ⟨y₁, e1, e2⟩ := hz1
      obtain ⟨y₂, e3, e4⟩ := hz2
      have hy₁ : (y₁ : E3) ∉ K := fun hh => h ((hTrK _ _).1 (e1 ▸ (hTrK _ _).2 hh))
      have hy₂ : (y₂ : E3) ∉ K := fun hh => h' ((hTrK _ _).1 (e3 ▸ (hTrK _ _).2 hh))
      have e5 := e2 h hy₁
      have e6 := e4 h' hy₂
      rw [e5, e6]
      exact h3 ⟨y₁, y₁.2, hy₁⟩ ⟨y₂, y₂.2, hy₂⟩ (by change Tr (y₁, s) ∈ D; rw [e1]; exact hz3)
        (e1.trans (heq.trans e3.symm))
    · obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := t2_separation hss
      filter_upwards [hp1.eventually (Tr.continuous.continuousAt (hU.mem_nhds hsU)),
        hp2.eventually (Tr.continuous.continuousAt (hV.mem_nhds hsV))] with z h1 h2 h h' heq
      exact (Set.disjoint_left.1 hUV h1 (heq ▸ h2)).elim
  rw [nhds_prod_eq] at hunif
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.1 hunif
  obtain ⟨U, hUs, hUo, hoU⟩ := _root_.mem_nhds_iff.1 (inter_mem hU₁ hU₂)
  -- the open set on which the section is defined
  set O : Set c.X := ⋃ s : S1, (fun y : ball a ρ => Tr (y, s)) '' U
  have hOo : IsOpen O := isOpen_iUnion fun s => (hTre s).isOpenMap _ hUo
  have hKO : c.Khat ⊆ O := by
    intro x hx
    rw [← c.q_range] at hx
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := coe_surj s
    -- `u` is onto modulo `1`
    obtain ⟨n, hn⟩ : ∃ n : ℤ, v + n ∈ Icc (u 0) (u (0 + 1)) := by
      refine ⟨⌈u 0 - v⌉, ?_, ?_⟩
      · linarith [Int.le_ceil (u 0 - v)]
      · rw [hu1]; linarith [Int.ceil_lt_add_one (u 0 - v)]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 0 + 1)
      huc.continuousOn hn
    refine mem_iUnion.2 ⟨(t : S1), o, hoU, ?_⟩
    simp only
    rw [hTq, ht, AddCircle.coe_add, (coe_eq_zero (r := (n : ℝ))).2 ⟨n, rfl⟩, add_zero]
  obtain ⟨Ns, hNsU, hNs⟩ := c.exists_nbhd H5 (fun ρ hρ => (isPathConnected_diff isOpen_ball
    ((convex_ball a ρ).isConnected ⟨a, mem_ball_self hρ⟩) hKcl (scc_embeds hK)).nonempty) ha
    (hOo.inter isOpen_interior) fun x hx => ⟨hKO hx, h₀.sub hx⟩
  have hs : Ns ⊆ interior N₀ := fun x hx => (hNsU hx).2
  refine ⟨Ns, hs, hNs, ?_⟩
  -- the section
  have hrep : ∀ x : ↥(Ns \ c.Khat), ∃ (s : S1) (y : ↥(ball a ρ \ K)), j y ∈ U ∧ Tr (j y, s) = x := by
    intro x
    obtain ⟨s, y, hy, hyx⟩ := mem_iUnion.1 (hNsU x.2.1).1
    exact ⟨s, ⟨y, y.2, fun h => x.2.2 (hyx ▸ (hTrK y s).2 h)⟩, hy, hyx⟩
  choose sσ yσ hyU hyx using hrep
  have hcons : ∀ (s s' : S1) (y y' : ↥(ball a ρ \ K)), j y ∈ U → j y' ∈ U →
      Tr (j y, s) = Tr (j y', s') → F (y, s) = F (y', s') := fun s s' y y' h h' heq =>
    hU₁₂ (mk_mem_prod (hUs h).1 (hUs h').2) (s, s') (mem_univ _) y.2.2 y'.2.2 heq
  have hσc : Continuous fun x : ↥(Ns \ c.Khat) => F (yσ x, sσ x) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    haveI : Nonempty (ball a ρ) := ⟨o⟩
    set e := (hTre (sσ x₀)).toOpenPartialHomeomorph
    have he : ∀ y, e.symm (Tr (y, sσ x₀)) = y := fun y =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (hTre (sσ x₀))
    set Z : Set ↥(Ns \ c.Khat) := {x | (x : c.X) ∈ (fun y : ball a ρ => Tr (y, sσ x₀)) '' U}
    have hZ : IsOpen Z := ((hTre (sσ x₀)).isOpenMap _ hUo).preimage continuous_subtype_val
    have hZx : x₀ ∈ Z := ⟨j (yσ x₀), hyU x₀, hyx x₀⟩
    refine ContinuousOn.continuousAt ?_ (hZ.mem_nhds hZx)
    rw [continuousOn_iff_continuous_domRestrict]
    have hb : ∀ x ∈ Z, Tr (e.symm (x : c.X), sσ x₀) = x ∧ e.symm (x : c.X) ∈ U := by
      rintro x ⟨y, hy, hyx⟩
      simp only at hyx; rw [← hyx, he]; exact ⟨rfl, hy⟩
    have hn : ∀ x ∈ Z, (e.symm (x : c.X) : E3) ∉ K := fun x hx h =>
      x.2.2 ((hb x hx).1 ▸ (hTrK _ _).2 h)
    have hce : Continuous fun x : Z => e.symm ((x : ↥(Ns \ c.Khat)) : c.X) := by
      have := e.continuousOn_symm
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
      refine this.comp_continuous (by fun_prop) fun x => ?_
      obtain ⟨y, -, hy⟩ := x.2; exact ⟨y, hy⟩
    have h1 : Continuous fun x : Z => F (⟨e.symm ((x : ↥(Ns \ c.Khat)) : c.X),
        (e.symm ((x : ↥(Ns \ c.Khat)) : c.X)).2, hn x x.2⟩, sσ x₀) := by fun_prop
    refine h1.congr fun x => ?_
    refine hcons _ _ _ _ ?_ (hyU x) ?_
    · exact (hb x x.2).2
    · exact ((hb x x.2).1).trans (hyx x).symm
  let sg : C(↥(Ns \ c.Khat), E) := ⟨_, hσc⟩
  have hpsg : ∀ x, p (sg x) = incl (diff_subset_diff_left hs) x := fun x => by
    change p (F (yσ x, sσ x)) = _
    rw [hpF]; exact Subtype.ext (hyx x)
  intro x
  obtain ⟨ζx, h1, h2, h3⟩ := hcent (sg x) _ (hpsg x)
  refine ⟨_, ζx, ?_, h1, h2, h3⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨γ, rfl⟩ := piClass_surj g
  refine ⟨piClass (γ.map sg.continuous), ?_⟩
  rw [mapOfEq_piClass, map_piClass]
  congr 1
  ext t
  exact congrArg Subtype.val (hpsg (γ t))

end Closing

end BingProblem
