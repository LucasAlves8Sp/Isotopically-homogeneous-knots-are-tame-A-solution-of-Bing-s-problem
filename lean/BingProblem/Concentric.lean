module

public import BingProblem.ConseqDefs
public import BingProblem.Regions
public import BingProblem.TorusMaps
import BingProblem.FlatPierced
import BingProblem.InvDomain
import Mathlib.Topology.TietzeExtension

/-!
# Tori between concentric solid tori

If `R₁ ∖ int R₀ ≅ 𝕋² × [0,1]` and `T` is a solid torus with `R₀ ⊆ int T`, `T ⊆ int R₁`, then `∂T` cuts
this product into two products (`product_split`). The outside theorem is `WaldhausenProduct`; its
hypothesis, that `∂T` is injective on `π₁`, is proved here (`injective_of_separates`): a class of
`H¹(𝕋² × [0,1])` that vanishes on `∂T` can be changed to zero on one side of `∂T`, so it vanishes on
the loops of one end, and hence everywhere. It follows that a toroidal knot without wild points has
two concentric tori (`toroidal_wild`; Corollary 9.4). -/

public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Invariance of the boundary -/

/-- Let `i : X → M` and `k : X → N` be two embeddings in 3-manifolds. If `i x` is an interior point
of the image of `i`, then `k x` is an interior point of the image of `k`. -/
theorem mem_interior_range {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] {i : X → M} {k : X → N} (hi : IsEmbedding i) (hk : IsEmbedding k) {x : X}
    (hM : ∃ e : OpenPartialHomeomorph M E3, i x ∈ e.source)
    (hN : ∃ e : OpenPartialHomeomorph N E3, k x ∈ e.source) (hx : i x ∈ interior (range i)) :
    k x ∈ interior (range k) := by
  obtain ⟨eM, hxM⟩ := hM
  obtain ⟨eN, hxN⟩ := hN
  have : Nonempty X := ⟨x⟩
  let ρ : M → X := Function.invFun i
  have hρ : ∀ y, ρ (i y) = y := Function.leftInverse_invFun hi.injective
  have hρc : ContinuousOn ρ (range i) := by
    rw [hi.isInducing.continuousOn_iff]
    refine continuousOn_id.congr ?_
    rintro _ ⟨y, rfl⟩
    simp only [Function.comp_apply, hρ, id]
  let G : M → N := fun y => k (ρ y)
  have hG : ContinuousOn G (interior (range i)) :=
    (hk.continuous.comp_continuousOn hρc).mono interior_subset
  have hO : IsOpen (interior (range i) ∩ G ⁻¹' eN.source) :=
    hG.isOpen_inter_preimage isOpen_interior eN.open_source
  set O := interior (range i) ∩ G ⁻¹' eN.source
  have hU : IsOpen (eM.target ∩ eM.symm ⁻¹' O) := eM.isOpen_inter_preimage_symm hO
  set U := eM.target ∩ eM.symm ⁻¹' O
  let f : E3 → E3 := fun v => eN (G (eM.symm v))
  have hf : ContinuousOn f U := by
    refine eN.continuousOn.comp (hG.comp (eM.symm.continuousOn.mono inter_subset_left)
      fun v hv => hv.2.1) fun v hv => hv.2.2
  have hinj : InjOn f U := by
    intro v hv w hw h
    have h1 : G (eM.symm v) = G (eM.symm w) := eN.injOn hv.2.2 hw.2.2 h
    obtain ⟨a, ha⟩ := interior_subset hv.2.1
    obtain ⟨b, hb⟩ := interior_subset hw.2.1
    have h2 : a = b := by
      have := hk.injective h1
      rwa [← ha, ← hb, hρ, hρ] at this
    exact eM.symm.injOn hv.1 hw.1 (by rw [← ha, ← hb, h2])
  have h := invariance_of_domain hU hf hinj
  refine mem_interior.2 ⟨eN.source ∩ eN ⁻¹' (f '' U), ?_, eN.isOpen_inter_preimage h, hxN, ?_⟩
  · rintro y ⟨hy, v, hv, hvy⟩
    exact ⟨ρ (eM.symm v), eN.injOn hv.2.2 hy hvy⟩
  · have h1 : eM.symm (eM (i x)) = i x := eM.left_inv hxM
    refine ⟨eM (i x), ⟨eM.map_source hxM, ?_⟩, ?_⟩
    · change eM.symm (eM (i x)) ∈ O
      rw [h1]
      refine ⟨hx, ?_⟩
      change k (ρ (i x)) ∈ eN.source
      rwa [hρ]
    · change eN (k (ρ (eM.symm (eM (i x))))) = _
      rw [h1, hρ]

private theorem chart_torus_line (z : Torus × ℝ) :
    ∃ e : OpenPartialHomeomorph (Torus × ℝ) E3, z ∈ e.source := by
  obtain ⟨e, he⟩ := S1_chart z.1.1
  obtain ⟨f, hf⟩ := S1_chart z.1.2
  have hr : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let E : ((ℝ × ℝ) × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq hr
  exact ⟨((e.prod f).prod (OpenPartialHomeomorph.refl ℝ)).trans
    E.toHomeomorph.toOpenPartialHomeomorph, by simp [he, hf]⟩

private theorem chart_plane_circle (z : EuclideanSpace ℝ (Fin 2) × S1) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × S1) E3, z ∈ e.source := by
  obtain ⟨e, he⟩ := S1_chart z.2
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  let E : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq hr
  exact ⟨((OpenPartialHomeomorph.refl _).prod e).trans
    E.toHomeomorph.toOpenPartialHomeomorph, by simp [he]⟩

private theorem chart_E3 (z : E3) : ∃ e : OpenPartialHomeomorph E3 E3, z ∈ e.source :=
  ⟨OpenPartialHomeomorph.refl E3, mem_univ z⟩

/-- The interior points of a subset of `ℝ³` homeomorphic to `𝕋² × [0,1]`. -/
private theorem interior_product {Q : Set E3} (ψ : Q ≃ₜ Torus × I) (x : Q) :
    (x : E3) ∈ interior Q ↔ (ψ x).2 ∈ Ioo (0 : I) 1 := by
  let k : Q → Torus × ℝ := fun y => ((ψ y).1, ((ψ y).2 : ℝ))
  have hk : IsEmbedding k := (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp ψ.isEmbedding
  have hr : range k = Prod.snd ⁻¹' Icc (0 : ℝ) 1 := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact (ψ y).2.2
    · intro hz
      exact ⟨ψ.symm (z.1, ⟨z.2, hz⟩), by simp [k]⟩
  have hi : k x ∈ interior (range k) ↔ (ψ x).2 ∈ Ioo (0 : I) 1 := by
    rw [hr, ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Icc]
    rfl
  rw [← hi]
  have hs : IsEmbedding (Subtype.val : Q → E3) := IsEmbedding.subtypeVal
  constructor
  · intro h
    exact mem_interior_range hs hk (chart_E3 _) (chart_torus_line _) (by rwa [Subtype.range_coe])
  · intro h
    have := mem_interior_range hk hs (chart_torus_line _) (chart_E3 _) h
    rwa [Subtype.range_coe] at this

/-! ### Injectivity on `π₁` -/

section Inj
variable {Q : Type*} [TopologicalSpace Q]

/-- The loop `ω` at height `t`. -/
private def lev (Φ : Q ≃ₜ Torus × I) (t : I) (ω : C(S1, Torus)) : C(S1, Q) :=
  ⟨fun s => Φ.symm (ω s, t), by fun_prop⟩

private theorem lev_homotopic (Φ : Q ≃ₜ Torus × I) (t t' : I) (ω : C(S1, Torus)) :
    (lev Φ t ω).Homotopic (lev Φ t' ω) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let γ : Path t t' := PathConnectedSpace.somePath t t'
  exact ⟨⟨⟨fun z => Φ.symm (ω z.2, γ z.1), by fun_prop⟩, fun s => by simp [lev],
    fun s => by simp [lev]⟩⟩

/-- If a class on `Q ≅ 𝕋² × [0,1]` vanishes on a torus that contains the frontier of `D`, where `D`
contains the level `t₀` and misses the level `t₁`, then it has degree `0` on the loops of level
`t₀`. -/
private theorem degree_zero [NormalSpace Q] (Φ : Q ≃ₜ Torus × I) {D : Set Q} {e : C(Torus, Q)}
    (he : IsClosedEmbedding e) (hfr : frontier D ⊆ range e) {t₀ t₁ : I}
    (h0 : ∀ s, Φ.symm (s, t₀) ∈ D) (h1 : ∀ s, Φ.symm (s, t₁) ∉ D) (u : C(Q, S1))
    (hu : ∀ (s : Torus) (γ : Path s s), Winds (u.comp e) γ 0) (ω : C(S1, Torus)) :
    HasDegree u (lev Φ t₀ ω) 0 := by
  classical
  obtain ⟨g, hg⟩ := exists_real_lift (u.comp e) 0 (hu 0)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension he g
  have hG' : ∀ s, G (e s) = g s := fun s => congrArg (fun f : C(Torus, ℝ) => f s) hG
  let v : C(Q, S1) := ⟨fun x => if x ∈ D then u x else ((G x : ℝ) : S1), by
    refine Continuous.if (fun x hx => ?_) u.continuous
      ((AddCircle.continuous_mk' 1).comp G.continuous)
    obtain ⟨s, rfl⟩ := hfr hx
    rw [hG']; exact (hg s).symm⟩
  obtain ⟨n, hn⟩ := hasDegree_exists v (lev Φ t₀ ω)
  have h2 : HasDegree v (lev Φ t₁ ω) 0 := by
    refine ⟨⟨fun t => G (lev Φ t₁ ω ((t : ℝ) : S1)), by fun_prop⟩, fun t => ?_, ?_⟩
    · exact (ite_eq_right (h1 _)).symm
    · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, AddCircle.coe_period,
        AddCircle.coe_zero, sub_self, Int.cast_zero]
  have h3 : n = 0 := (hn.congr_loop (lev_homotopic Φ t₀ t₁ ω)).unique h2
  subst h3
  obtain ⟨a, ha, ha'⟩ := hn
  exact ⟨a, fun t => (ha t).trans (ite_eq_left (h0 _)), ha'⟩

/-- **A torus in `Q ≅ 𝕋² × [0,1]` that separates two levels is injective on `π₁`.** The torus contains
the frontier of a set `D` that contains the level `t₀` and misses the level `t₁`. -/
theorem injective_of_separates [NormalSpace Q] (Φ : Q ≃ₜ Torus × I) {D : Set Q} {e : C(Torus, Q)}
    (he : IsClosedEmbedding e) (hfr : frontier D ⊆ range e) {t₀ t₁ : I}
    (h0 : ∀ s, Φ.symm (s, t₀) ∈ D) (h1 : ∀ s, Φ.symm (s, t₁) ∉ D) (s : Torus) :
    Function.Injective (FundamentalGroup.map e s) := by
  let pr : C(Q, Torus) := ⟨fun x => (Φ x).1, by fun_prop⟩
  let F : C(Torus, Torus) := pr.comp e
  obtain ⟨a, b, c, d, hF, -⟩ := exists_matrix F
  have hdet : a * d - b * c ≠ 0 := by
    intro hdet
    -- no nonzero class vanishes on `e`
    have key : ∀ m n : ℤ, a * m + b * n = 0 → c * m + d * n = 0 → m = 0 ∧ n = 0 := by
      intro m n h2 h3
      let u : C(Q, S1) := ⟨fun x => m • (pr x).1 + n • (pr x).2, by fun_prop⟩
      have hu : ∀ (s : Torus) (γ : Path s s), Winds (u.comp e) γ 0 := by
        intro s γ
        obtain ⟨p, hp⟩ := winds_int pr1 γ
        obtain ⟨q, hq⟩ := winds_int pr2 γ
        obtain ⟨e1, e2⟩ := hF s γ p q hp hq
        have := winds_normal (u.comp e) (pr1.comp F) (pr2.comp F) m n 0
          (fun y => by simp [u, F, pr1, pr2]) e1 e2
        convert this using 1
        have h2' : (a : ℝ) * m + b * n = 0 := by exact_mod_cast h2
        have h3' : (c : ℝ) * m + d * n = 0 := by exact_mod_cast h3
        push_cast; linear_combination -(p : ℝ) * h2' - (q : ℝ) * h3'
      have key2 : ∀ p q : ℤ, m * p + n * q = 0 := by
        intro p q
        have e0 := degree_zero Φ he hfr h0 h1 u hu (torusLoop p q)
        have e1 := winds_normal (u.comp (lev Φ t₀ (torusLoop p q)))
          (pr1.comp (torusLoop p q)) (pr2.comp (torusLoop p q)) m n 0
          (fun y => by simp [u, pr, lev, pr1, pr2]) (y := 0)
          (γ := loopPath (ContinuousMap.id S1)) (hasDegree_torusLoop1 p q)
          (hasDegree_torusLoop2 p q)
        have := Winds.unique e1 e0
        exact_mod_cast this
      exact ⟨by simpa using key2 1 0, by simpa using key2 0 1⟩
    obtain ⟨h2, h3⟩ := key b (-a) (by ring) (by linarith)
    obtain ⟨h4, h5⟩ := key d (-c) (by linarith) (by ring)
    have ha : a = 0 := by linarith
    have hc : c = 0 := by linarith
    subst h2; subst h4; subst ha; subst hc
    exact one_ne_zero (key 1 0 (by simp) (by simp)).1
  have h2 := hF.injective hdet s
  intro g g' hgg
  obtain ⟨γ, rfl⟩ := piClass_surj g
  obtain ⟨γ', rfl⟩ := piClass_surj g'
  refine h2 ?_
  rw [map_piClass, map_piClass, piClass_eq] at hgg ⊢
  exact hgg.map pr

end Inj

/-! ### The boundary of a solid torus -/

private theorem diskBoundary_injective : Function.Injective diskBoundary := by
  intro s s' h
  have h1 := diskBoundary_apply s
  have h2 := diskBoundary_apply s'
  rw [h] at h1
  refine AddCircle.injective_toCircle one_ne_zero (Circle.ext (Complex.ext ?_ ?_))
  · exact h1.1.symm.trans h2.1
  · exact h1.2.symm.trans h2.2

private theorem norm_diskBoundary (s : S1) : ‖(diskBoundary s : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨h1, h2⟩ := diskBoundary_apply s
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h1, h2, Real.sqrt_eq_one]
  have := Circle.normSq_coe (AddCircle.toCircle s)
  rw [Complex.normSq_apply] at this
  simp only [Real.norm_eq_abs, sq_abs]; linarith

private theorem exists_diskBoundary {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ = 1) :
    ∃ s, (diskBoundary s : EuclideanSpace ℝ (Fin 2)) = z := by
  let w : Circle := ⟨⟨z 0, z 1⟩, by
    change (⟨z 0, z 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at hz
    simp only [Real.norm_eq_abs, sq_abs] at hz; linarith⟩
  let E := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have h1 : AddCircle.toCircle (E.symm w) = w := by
    rw [← AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero]; exact E.apply_symm_apply w
  obtain ⟨h2, h3⟩ := diskBoundary_apply (E.symm w)
  rw [h1] at h2 h3
  refine ⟨E.symm w, ?_⟩
  ext i; fin_cases i
  · exact h2
  · exact h3

/-- The boundary of a tame solid torus is a bicollared torus. -/
private theorem solidTorus_boundary {T : Set E3} (hT : IsSolidTorus T) :
    ∃ e : Torus → E3, IsEmbedding e ∧ range e = frontier T ∧ Bicollared e := by
  obtain ⟨hTr, ⟨ψ⟩⟩ := hT
  let e : Torus → E3 := fun x => ψ.symm (diskBoundary x.1, x.2)
  have hec : Continuous e := by fun_prop
  have hei : Function.Injective e := by
    intro x y h
    have h1 := ψ.symm.injective (Subtype.ext h)
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (diskBoundary_injective h1.1) h1.2
  have hee : IsEmbedding e := (hec.isClosedEmbedding hei).isEmbedding
  let k : T → EuclideanSpace ℝ (Fin 2) × S1 := fun y => ((ψ y).1, (ψ y).2)
  have hk : IsEmbedding k := (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp ψ.isEmbedding
  have hr : range k = closedBall 0 1 ×ˢ univ := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨(ψ y).1.2, mem_univ _⟩
    · intro hz; exact ⟨ψ.symm (⟨z.1, hz.1⟩, z.2), by simp [k]⟩
  have hs : IsEmbedding (Subtype.val : T → E3) := IsEmbedding.subtypeVal
  have hint : ∀ y : T, (y : E3) ∈ interior T ↔ ‖((ψ y).1 : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
    intro y
    have h1 : k y ∈ interior (range k) ↔ ‖((ψ y).1 : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
      rw [hr, interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero]
      simp [k]
    rw [← h1]
    constructor
    · intro h
      exact mem_interior_range hs hk (chart_E3 _) (chart_plane_circle _) (by rwa [Subtype.range_coe])
    · intro h
      have := mem_interior_range hk hs (chart_plane_circle _) (chart_E3 _) h
      rwa [Subtype.range_coe] at this
  have hrange : range e = frontier T := by
    rw [hTr.isClosed.frontier_eq]
    ext x; constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(ψ.symm _).2, fun h => ?_⟩
      have := (hint (ψ.symm (diskBoundary y.1, y.2))).1 h
      rw [ψ.apply_symm_apply, norm_diskBoundary] at this
      exact lt_irrefl _ this
    · rintro ⟨hx, hx'⟩
      have h1 : ‖((ψ ⟨x, hx⟩).1 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 (ψ ⟨x, hx⟩).1.2)
          (not_lt.1 fun h => hx' ((hint ⟨x, hx⟩).2 h))
      obtain ⟨s, hs⟩ := exists_diskBoundary h1
      refine ⟨(s, (ψ ⟨x, hx⟩).2), ?_⟩
      change (ψ.symm (diskBoundary s, (ψ ⟨x, hx⟩).2) : E3) = x
      have h2 : (diskBoundary s, (ψ ⟨x, hx⟩).2) = ψ ⟨x, hx⟩ := Prod.ext (Subtype.ext hs) rfl
      rw [h2, ψ.symm_apply_apply]
  refine ⟨e, hee, hrange, ?_⟩
  obtain ⟨-, S, _, c, ⟨_, _, _, _⟩, hc, hN, hf⟩ := hTr
  have hc0 : IsEmbedding fun s : S => c (s, 0) :=
    ((hc.continuous.comp (by fun_prop : Continuous fun s : S => (s, (0 : ℝ)))).isClosedEmbedding
      fun s s' h => congrArg Prod.fst (hc.injective h)).isEmbedding
  let τ : Torus ≃ₜ S := (hee.toHomeomorph.trans (Homeomorph.setCongr (hrange.trans hf))).trans
    hc0.toHomeomorph.symm
  have hτ : ∀ x, c (τ x, 0) = e x := by
    intro x
    exact congrArg Subtype.val (hc0.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr (hrange.trans hf) (hee.toHomeomorph x)))
  exact ⟨fun q => c (τ q.1, q.2), hc.comp (τ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, hτ⟩

/-! ### Splitting a product along a torus -/

/-- A nonempty compact subset of `ℝ³` has a frontier point. -/
private theorem frontier_nonempty {R : Set E3} (hR : IsCompact R) (hn : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 : IsClopen R := isClopen_iff_frontier_eq_empty.2 h
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact hn.ne_empty h2
  · rw [h2] at hR
    exact NoncompactSpace.noncompact_univ hR

/-- In `R₁ ∖ int R₀ ≅ 𝕋² × [0,1]` one end is `∂R₀` and the other is `∂R₁`; so a set between `R₀` and
`int R₁` contains exactly one of the ends. -/
private theorem ends {R₀ R₁ T : Set E3} (hR₀ : IsCompact R₀) (hR₁ : IsCompact R₁)
    (hn : R₀.Nonempty) (hreg : R₀ ⊆ closure (interior R₀)) (h0 : R₀ ⊆ T) (h1 : T ⊆ interior R₁)
    (ψ : ↥(R₁ \ interior R₀) ≃ₜ Torus × I) :
    ∃ t₀ t₁ : I, (∀ s, (ψ.symm (s, t₀) : E3) ∈ T) ∧ ∀ s, (ψ.symm (s, t₁) : E3) ∉ T := by
  have hb : ∀ x : ↥(R₁ \ interior R₀), (ψ x).2 ∉ Ioo (0 : I) 1 ↔
      (x : E3) ∈ R₀ ∨ (x : E3) ∉ interior R₁ := by
    intro x
    rw [← interior_product ψ x]
    constructor
    · intro h
      by_contra! h2
      have hs : interior R₁ \ R₀ ⊆ R₁ \ interior R₀ := fun y hy =>
        ⟨interior_subset hy.1, fun h3 => hy.2 (interior_subset h3)⟩
      exact h (interior_maximal hs (isOpen_interior.sdiff hR₀.isClosed) ⟨h2.2, h2.1⟩)
    · rintro (h | h) h2
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hreg h) _ isOpen_interior h2
        exact (interior_subset hy).2 hy'
      · exact h (interior_mono sdiff_subset h2)
  have hend : ∀ t : I, t ∉ Ioo (0 : I) 1 → (∀ s, (ψ.symm (s, t) : E3) ∈ R₀) ∨
      ∀ s, (ψ.symm (s, t) : E3) ∉ interior R₁ := by
    intro t ht
    have h2 : ∀ s, (ψ.symm (s, t) : E3) ∈ R₀ ∨ (ψ.symm (s, t) : E3) ∉ interior R₁ := fun s =>
      (hb _).1 (by rwa [ψ.apply_symm_apply])
    have hc : Continuous fun s : Torus => (ψ.symm (s, t) : E3) := by fun_prop
    have hcl : IsClopen {s : Torus | (ψ.symm (s, t) : E3) ∈ R₀} := by
      refine ⟨hR₀.isClosed.preimage hc, ?_⟩
      have : {s : Torus | (ψ.symm (s, t) : E3) ∈ R₀} =
          (fun s : Torus => (ψ.symm (s, t) : E3)) ⁻¹' interior R₁ := by
        ext s
        exact ⟨fun h => h1 (h0 h), fun h => (h2 s).resolve_right fun h3 => h3 h⟩
      rw [this]; exact isOpen_interior.preimage hc
    rcases isClopen_iff.1 hcl with h3 | h3
    · exact Or.inr fun s => (h2 s).resolve_left fun h => (h3 ▸ h : s ∈ (∅ : Set Torus))
    · exact Or.inl fun s => (h3 ▸ mem_univ s : s ∈ {s : Torus | (ψ.symm (s, t) : E3) ∈ R₀})
  -- a point of each of the two frontiers
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty hR₀ hn
  obtain ⟨x₁, hx₁⟩ := frontier_nonempty hR₁
    (hn.mono (h0.trans (h1.trans interior_subset)))
  have m₀ : x₀ ∈ R₀ := hR₀.isClosed.frontier_subset hx₀
  have m₁ : x₁ ∉ interior R₁ := hx₁.2
  have q₀ : x₀ ∈ R₁ \ interior R₀ := ⟨interior_subset (h1 (h0 m₀)), hx₀.2⟩
  have q₁ : x₁ ∈ R₁ \ interior R₀ := ⟨hR₁.isClosed.frontier_subset hx₁, fun h =>
    m₁ (h1 (h0 (interior_subset h)))⟩
  have n₀ : ∃ t s, t ∉ Ioo (0 : I) 1 ∧ (ψ.symm (s, t) : E3) = x₀ :=
    ⟨(ψ ⟨x₀, q₀⟩).2, (ψ ⟨x₀, q₀⟩).1, (hb _).2 (Or.inl m₀), by simp⟩
  have n₁ : ∃ t s, t ∉ Ioo (0 : I) 1 ∧ (ψ.symm (s, t) : E3) = x₁ :=
    ⟨(ψ ⟨x₁, q₁⟩).2, (ψ ⟨x₁, q₁⟩).1, (hb _).2 (Or.inr m₁), by simp⟩
  obtain ⟨t₀, s₀, ht₀, e₀⟩ := n₀
  obtain ⟨t₁, s₁, ht₁, e₁⟩ := n₁
  refine ⟨t₀, t₁, ?_, ?_⟩
  · rcases hend t₀ ht₀ with h | h
    · exact fun s => h0 (h s)
    · exact (h s₀ (e₀ ▸ h1 (h0 m₀))).elim
  · rcases hend t₁ ht₁ with h | h
    · exact (m₁ (h1 (h0 (e₁ ▸ h s₁)))).elim
    · exact fun s hs => h s (h1 hs)

/-- **A solid torus between concentric solid tori.** If `R₁ ∖ int R₀ ≅ 𝕋² × [0,1]` and `T` is a tame
solid torus with `R₀ ⊆ int T` and `T ⊆ int R₁`, then `T ∖ int R₀` and `R₁ ∖ int T` are products as
well. Only compactness of `R₀` and `R₁` is used, and that `R₀` is the closure of its interior and not
empty. -/
theorem product_split (HW : WaldhausenProduct) {R₀ R₁ T : Set E3} (hR₀ : IsCompact R₀)
    (hR₁ : IsCompact R₁) (hn : R₀.Nonempty) (hreg : R₀ ⊆ closure (interior R₀))
    (hT : IsSolidTorus T) (h0 : R₀ ⊆ interior T) (h1 : T ⊆ interior R₁)
    (hQ : Nonempty (↥(R₁ \ interior R₀) ≃ₜ Torus × I)) :
    Nonempty (↥(T \ interior R₀) ≃ₜ Torus × I) ∧ Nonempty (↥(R₁ \ interior T) ≃ₜ Torus × I) := by
  obtain ⟨ψ⟩ := hQ
  have hTcl : IsClosed T := hT.1.isClosed
  obtain ⟨t₀, t₁, ht₀, ht₁⟩ := ends hR₀ hR₁ hn hreg (h0.trans interior_subset) h1 ψ
  have : CompactSpace ↥(R₁ \ interior R₀) :=
    isCompact_iff_compactSpace.1 (hR₁.diff isOpen_interior)
  -- the torus `∂T` in the product
  obtain ⟨e, hee, her, c, hc, hce⟩ := solidTorus_boundary hT
  have hUo : IsOpen (interior R₁ \ R₀) := isOpen_interior.sdiff hR₀.isClosed
  have hUQ : interior R₁ \ R₀ ⊆ R₁ \ interior R₀ := fun y hy =>
    ⟨interior_subset hy.1, fun h => hy.2 (interior_subset h)⟩
  have hfr : ∀ s, e s ∈ frontier T := fun s => her ▸ mem_range_self s
  have hfU : frontier T ⊆ interior R₁ \ R₀ := fun y hy =>
    ⟨h1 (hTcl.frontier_subset hy), fun h => hy.2 (h0 h)⟩
  obtain ⟨ε, hε, hc', hcU⟩ := thin_collar hc hUo fun s => by rw [hce]; exact hfU (hfr s)
  let eQ : C(Torus, ↥(R₁ \ interior R₀)) :=
    ⟨fun s => ⟨e s, hUQ (hfU (hfr s))⟩, hee.continuous.subtype_mk _⟩
  have heQ : IsClosedEmbedding eQ := eQ.continuous.isClosedEmbedding fun s s' h =>
    hee.injective (congrArg Subtype.val h)
  let cQ : Torus × ℝ → ↥(R₁ \ interior R₀) := fun q => ⟨c (q.1, squash ε q.2), hUQ (hcU q)⟩
  have hcQ : IsOpenEmbedding cQ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hc'.continuous.subtype_mk _)
      (fun q q' h => hc'.injective (congrArg Subtype.val h)) fun A hA => ?_
    have : cQ '' A = Subtype.val ⁻¹' ((fun q : Torus × ℝ => c (q.1, squash ε q.2)) '' A) := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, h⟩; exact ⟨q, hq, Subtype.ext h⟩
    rw [this]; exact (hc'.isOpenMap A hA).preimage continuous_subtype_val
  let eP : C(Torus, Torus × I) := ⟨fun s => ψ (eQ s), by fun_prop⟩
  have hbi : Bicollared eP := by
    refine ⟨fun q => ψ (cQ q), ψ.isOpenEmbedding.comp hcQ, fun s => ?_⟩
    change ψ (cQ (s, 0)) = ψ (eQ s)
    refine congrArg ψ (Subtype.ext ?_)
    change c (s, squash ε 0) = e s
    rw [squash_zero, hce]
  have hin : ∀ s, (eP s).2 ∈ Ioo (0 : I) 1 := fun s =>
    (interior_product ψ (eQ s)).1 (interior_maximal hUQ hUo (hfU (hfr s)))
  let D : Set ↥(R₁ \ interior R₀) := Subtype.val ⁻¹' T
  have hD : frontier D ⊆ range eQ := by
    intro x hx
    have h2 : (x : E3) ∈ frontier T := continuous_subtype_val.frontier_preimage_subset T hx
    rw [← her] at h2
    obtain ⟨s, hs⟩ := h2
    exact ⟨s, Subtype.ext hs⟩
  have hinj : ∀ s, Function.Injective (FundamentalGroup.map eP s) := by
    intro s g g' hg
    refine injective_of_separates ψ heQ hD ht₀ ht₁ s ?_
    obtain ⟨γ, rfl⟩ := piClass_surj g
    obtain ⟨γ', rfl⟩ := piClass_surj g'
    rw [map_piClass, map_piClass, piClass_eq] at hg ⊢
    have h2 := hg.map (⟨ψ.symm, ψ.symm.continuous⟩ : C(Torus × I, ↥(R₁ \ interior R₀)))
    have e0 : eQ s = ψ.symm (eP s) := (ψ.symm_apply_apply _).symm
    have h3 := h2.pathCast e0 e0
    convert h3 using 1
    · exact Path.ext (funext fun t => (ψ.symm_apply_apply (eQ (γ t))).symm)
    · exact Path.ext (funext fun t => (ψ.symm_apply_apply (eQ (γ' t))).symm)
  obtain ⟨h, hh⟩ := HW eP hbi hin hinj
  -- after the homeomorphism, `T` is one half of the product
  have hlev : ∀ x : ↥(R₁ \ interior R₀), (x : E3) ∈ frontier T ↔ ((h (ψ x)).2 : ℝ) = 1 / 2 := by
    intro x
    have h2 : h (ψ x) ∈ h '' range eP ↔ (x : E3) ∈ frontier T := by
      rw [h.injective.mem_set_image, ← her]
      constructor
      · rintro ⟨s, hs⟩; exact ⟨s, congrArg Subtype.val (ψ.injective hs)⟩
      · rintro ⟨s, hs⟩; exact ⟨s, congrArg ψ (Subtype.ext hs)⟩
    rw [← h2, hh]; rfl
  have hhalf : ∃ Φ : ↥(R₁ \ interior R₀) ≃ₜ Torus × I,
      (∀ x : ↥(R₁ \ interior R₀), (x : E3) ∈ frontier T ↔ ((Φ x).2 : ℝ) = 1 / 2) ∧
      ∀ x : ↥(R₁ \ interior R₀), (x : E3) ∈ T ↔ ((Φ x).2 : ℝ) ≤ 1 / 2 := by
    -- each open half is on one side of `T`
    have side : ∀ Z : Set (Torus × I), IsPreconnected Z → (∀ z ∈ Z, (z.2 : ℝ) ≠ 1 / 2) →
        (∀ z ∈ Z, ((ψ.symm (h.symm z) : ↥(R₁ \ interior R₀)) : E3) ∈ T) ∨
          ∀ z ∈ Z, ((ψ.symm (h.symm z) : ↥(R₁ \ interior R₀)) : E3) ∉ T := by
      intro Z hZ hne
      have hcont : Continuous fun z => ((ψ.symm (h.symm z) : ↥(R₁ \ interior R₀)) : E3) := by
        fun_prop
      have h3 := hZ.subset_or_subset (isOpen_interior.preimage hcont)
        (hTcl.isOpen_compl.preimage hcont)
        (Set.disjoint_left.2 fun z hz hz' => hz' (interior_subset hz)) (by
          intro z hz
          by_cases h4 : ((ψ.symm (h.symm z) : ↥(R₁ \ interior R₀)) : E3) ∈ T
          · left
            by_contra h5
            refine hne z hz ?_
            have := (hlev (ψ.symm (h.symm z))).1 (hTcl.frontier_eq ▸ ⟨h4, h5⟩)
            rwa [ψ.apply_symm_apply, h.apply_symm_apply] at this
          · exact Or.inr h4)
      exact h3.imp (fun h4 z hz => interior_subset (h4 hz)) fun h4 z hz => h4 hz
    have hconv : ∀ J : Set I, J.OrdConnected → IsPreconnected ((univ : Set Torus) ×ˢ J) :=
      fun J hJ => isPreconnected_univ.prod hJ.isPreconnected
    have hlo := side (univ ×ˢ {t : I | (t : ℝ) < 1 / 2})
      (hconv _ ⟨fun a _ b hb t ht => lt_of_le_of_lt (show (t : ℝ) ≤ b from ht.2) hb⟩)
      fun z hz => ne_of_lt hz.2
    have hhi := side (univ ×ˢ {t : I | 1 / 2 < (t : ℝ)})
      (hconv _ ⟨fun a ha b _ t ht => lt_of_lt_of_le ha (show (a : ℝ) ≤ t from ht.1)⟩)
      fun z hz => ne_of_gt hz.2
    have back : ∀ x, ψ.symm (h.symm (h (ψ x))) = x := fun x => by
      rw [h.symm_apply_apply, ψ.symm_apply_apply]
    -- a point of `T` and a point outside `T`, both off the level `1 / 2`
    have hx₀ : ∃ x : ↥(R₁ \ interior R₀), (x : E3) ∈ interior T := by
      obtain ⟨y, hy⟩ := frontier_nonempty hR₀ hn
      have hy' := h0 (hR₀.isClosed.frontier_subset hy)
      exact ⟨⟨y, interior_subset (h1 (interior_subset hy')), hy.2⟩, hy'⟩
    have hx₁ : ∃ x : ↥(R₁ \ interior R₀), (x : E3) ∉ T := ⟨_, ht₁ 0⟩
    obtain ⟨x₀, hx₀⟩ := hx₀
    obtain ⟨x₁, hx₁⟩ := hx₁
    have f₀ : ((h (ψ x₀)).2 : ℝ) ≠ 1 / 2 := fun h2 => ((hlev x₀).2 h2).2 hx₀
    have f₁ : ((h (ψ x₁)).2 : ℝ) ≠ 1 / 2 := fun h2 =>
      hx₁ (hTcl.frontier_subset ((hlev x₁).2 h2))
    have hon : ∀ x : ↥(R₁ \ interior R₀), ((h (ψ x)).2 : ℝ) = 1 / 2 → (x : E3) ∈ T := fun x h2 =>
      hTcl.frontier_subset ((hlev x).2 h2)
    -- membership in `T` on the two open halves
    have lo : (∀ x, ((h (ψ x)).2 : ℝ) < 1 / 2 → (x : E3) ∈ T) ∨
        ∀ x, ((h (ψ x)).2 : ℝ) < 1 / 2 → (x : E3) ∉ T :=
      hlo.imp (fun h2 x hx => by simpa only [back] using h2 (h (ψ x)) ⟨mem_univ _, hx⟩)
        fun h2 x hx => by simpa only [back] using h2 (h (ψ x)) ⟨mem_univ _, hx⟩
    have hi : (∀ x, 1 / 2 < ((h (ψ x)).2 : ℝ) → (x : E3) ∈ T) ∨
        ∀ x, 1 / 2 < ((h (ψ x)).2 : ℝ) → (x : E3) ∉ T :=
      hhi.imp (fun h2 x hx => by simpa only [back] using h2 (h (ψ x)) ⟨mem_univ _, hx⟩)
        fun h2 x hx => by simpa only [back] using h2 (h (ψ x)) ⟨mem_univ _, hx⟩
    have hT₀ : (x₀ : E3) ∈ T := interior_subset hx₀
    rcases lo with lo | lo <;> rcases hi with hi | hi
    · exact (f₁.lt_or_gt.elim (fun h2 => hx₁ (lo _ h2)) fun h2 => hx₁ (hi _ h2)).elim
    · refine ⟨ψ.trans h, hlev, fun x => ⟨fun h2 => not_lt.1 fun h3 => hi x h3 h2, fun h2 => ?_⟩⟩
      exact (lt_or_eq_of_le h2).elim (lo x) (hon x)
    · let fl : (Torus × I) ≃ₜ (Torus × I) :=
        (Homeomorph.refl Torus).prodCongr unitInterval.symmHomeomorph
      have hfl : ∀ x, ((((ψ.trans h).trans fl) x).2 : ℝ) = 1 - (h (ψ x)).2 := fun x => rfl
      refine ⟨(ψ.trans h).trans fl, fun x => ?_, fun x => ?_⟩
      · rw [hfl, hlev x]; constructor <;> intro h2 <;> linarith
      · rw [hfl]
        constructor
        · intro h2
          have := not_lt.1 fun h3 => lo x h3 h2
          linarith
        · intro h2
          have h3 : 1 / 2 ≤ ((h (ψ x)).2 : ℝ) := by linarith
          exact (lt_or_eq_of_le h3).elim (hi x) fun h4 => hon x h4.symm
    · exact (f₀.lt_or_gt.elim (fun h2 => lo _ h2 hT₀) fun h2 => hi _ h2 hT₀).elim
  obtain ⟨Φ, hΦf, hΦT⟩ := hhalf
  have hΦi : ∀ x : ↥(R₁ \ interior R₀), (x : E3) ∉ interior T ↔ 1 / 2 ≤ ((Φ x).2 : ℝ) := by
    intro x
    constructor
    · intro h2
      by_cases h3 : (x : E3) ∈ T
      · exact ((hΦf x).1 (hTcl.frontier_eq ▸ ⟨h3, h2⟩)).ge
      · exact (not_le.1 fun h4 => h3 ((hΦT x).2 h4)).le
    · intro h2 h3
      have h4 := (hΦf x).2 (le_antisymm ((hΦT x).1 (interior_subset h3)) h2)
      exact h4.2 h3
  constructor
  · have hb : ∀ t : I, (t : ℝ) / 2 ∈ I := fun t =>
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let f : Torus × I → ↥(T \ interior R₀) := fun z =>
      ⟨Φ.symm (z.1, ⟨z.2 / 2, hb z.2⟩), (hΦT _).2 (by
        rw [Φ.apply_symm_apply]; change (z.2 : ℝ) / 2 ≤ 1 / 2; linarith [z.2.2.2]),
        (Φ.symm _).2.2⟩
    have hf : Continuous f := by
      refine Continuous.subtype_mk ?_ _; fun_prop
    have hfb : Function.Bijective f := by
      constructor
      · intro z w hzw
        have h0 : (f z : E3) = f w := congrArg Subtype.val hzw
        have h2 := Φ.symm.injective (Subtype.ext h0)
        rw [Prod.mk.injEq] at h2
        refine Prod.ext h2.1 (Subtype.ext ?_)
        have h3 : (z.2 : ℝ) / 2 = w.2 / 2 := congrArg Subtype.val h2.2
        linarith
      · rintro ⟨x, hx⟩
        have hxQ : x ∈ R₁ \ interior R₀ := ⟨interior_subset (h1 hx.1), hx.2⟩
        have h2 := (hΦT ⟨x, hxQ⟩).1 hx.1
        refine ⟨((Φ ⟨x, hxQ⟩).1, ⟨2 * (Φ ⟨x, hxQ⟩).2, by linarith [(Φ ⟨x, hxQ⟩).2.2.1],
          by linarith⟩), Subtype.ext ?_⟩
        change (Φ.symm _ : E3) = x
        have h3 : ((Φ ⟨x, hxQ⟩).1, (⟨2 * ((Φ ⟨x, hxQ⟩).2 : ℝ) / 2, by
            rw [mul_div_cancel_left₀ _ two_ne_zero]; exact (Φ ⟨x, hxQ⟩).2.2⟩ : I)) = Φ ⟨x, hxQ⟩ :=
          Prod.ext rfl (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero))
        rw [h3, Φ.symm_apply_apply]
    exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).symm⟩
  · have hb : ∀ t : I, (1 + (t : ℝ)) / 2 ∈ I := fun t =>
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let f : Torus × I → ↥(R₁ \ interior T) := fun z =>
      ⟨Φ.symm (z.1, ⟨(1 + z.2) / 2, hb z.2⟩), (Φ.symm _).2.1, (hΦi _).2 (by
        rw [Φ.apply_symm_apply]; change 1 / 2 ≤ (1 + (z.2 : ℝ)) / 2; linarith [z.2.2.1])⟩
    have hf : Continuous f := by
      refine Continuous.subtype_mk ?_ _; fun_prop
    have hfb : Function.Bijective f := by
      constructor
      · intro z w hzw
        have h0 : (f z : E3) = f w := congrArg Subtype.val hzw
        have h2 := Φ.symm.injective (Subtype.ext h0)
        rw [Prod.mk.injEq] at h2
        refine Prod.ext h2.1 (Subtype.ext ?_)
        have h3 : (1 + (z.2 : ℝ)) / 2 = (1 + w.2) / 2 := congrArg Subtype.val h2.2
        linarith
      · rintro ⟨x, hx⟩
        have hxQ : x ∈ R₁ \ interior R₀ := ⟨hx.1, fun h2 => hx.2 (h0 (interior_subset h2))⟩
        have h2 := (hΦi ⟨x, hxQ⟩).1 hx.2
        have h4 : (1 + (2 * ((Φ ⟨x, hxQ⟩).2 : ℝ) - 1)) / 2 = (Φ ⟨x, hxQ⟩).2 := by ring
        refine ⟨((Φ ⟨x, hxQ⟩).1, ⟨2 * (Φ ⟨x, hxQ⟩).2 - 1, by linarith,
          by linarith [(Φ ⟨x, hxQ⟩).2.2.2]⟩), Subtype.ext ?_⟩
        change (Φ.symm _ : E3) = x
        have h3 : ((Φ ⟨x, hxQ⟩).1, (⟨(1 + (2 * ((Φ ⟨x, hxQ⟩).2 : ℝ) - 1)) / 2, by
            rw [h4]; exact (Φ ⟨x, hxQ⟩).2.2⟩ : I)) = Φ ⟨x, hxQ⟩ :=
          Prod.ext rfl (Subtype.ext h4)
        rw [h3, Φ.symm_apply_apply]
    exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).symm⟩

/-! ### Toroidal knots -/

/-- The closed tube of radius `s`. -/
private def tubeC (τ : S1 × Disk2 → E3) (s : ℝ) : Set E3 :=
  τ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ ≤ s}

/-- The open tube of radius `s`. -/
private def tubeO (τ : S1 × Disk2 → E3) (s : ℝ) : Set E3 :=
  τ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < s}

private theorem norm_cont : Continuous fun z : S1 × Disk2 => ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ := by
  fun_prop

private theorem tubeC_compact {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ) (s : ℝ) : IsCompact (tubeC τ s) :=
  (isClosed_le norm_cont continuous_const).isCompact.image hτ.continuous

private theorem tubeO_open {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {s : ℝ} (hs : s ≤ 1) : IsOpen (tubeO τ s) := by
  obtain ⟨O, hO, hO'⟩ := hτ.isOpen_iff.1 (isOpen_lt norm_cont continuous_const :
    IsOpen {z : S1 × Disk2 | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < s})
  have : tubeO τ s = O ∩ τ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hO'.ge hz, z, lt_of_lt_of_le hz hs, rfl⟩
    · rintro ⟨hx, z, -, rfl⟩
      exact ⟨z, hO'.le hx, rfl⟩
  rw [this]; exact hO.inter hτo

private theorem tubeO_sub {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {s : ℝ} (hs : s ≤ 1) : tubeO τ s ⊆ interior (tubeC τ s) :=
  interior_maximal (image_mono fun _ (hz : _ < _) => le_of_lt hz) (tubeO_open hτ hτo hs)

private theorem tubeC_regular {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    tubeC τ s ⊆ closure (interior (tubeC τ s)) := by
  have hsc : ∀ (z : Disk2) (r : I), (r : ℝ) • (z : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z r => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans (mem_closedBall_zero_iff.1 z.2)
  have hV'V := tubeO_sub hτ hτo hs1.le
  rintro _ ⟨⟨t, z⟩, hz, rfl⟩
  have hc : Continuous fun r : I => τ (t, ⟨(r : ℝ) • (z : EuclideanSpace ℝ (Fin 2)), hsc z r⟩) := by
    refine hτ.continuous.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
  have h1 : (1 : I) ∈ closure (Iio (1 : I)) := by
    rw [closure_Iio' ⟨0, zero_lt_one⟩]; exact le_rfl
  have h2 := map_mem_closure hc h1 (t := interior (tubeC τ s)) fun r hr => by
    refine hV'V ⟨_, ?_, rfl⟩
    change ‖(r : ℝ) • (z : EuclideanSpace ℝ (Fin 2))‖ < s
    rw [norm_smul, Real.norm_of_nonneg r.2.1]
    have hr' : (r : ℝ) < 1 := hr
    have hz' : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ s := hz
    nlinarith [norm_nonneg (z : EuclideanSpace ℝ (Fin 2)), r.2.1]
  convert h2 using 3
  exact Subtype.ext (by simp)

private theorem tube_interior {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    interior (tubeC τ s) = tubeO τ s := by
  refine Subset.antisymm ?_ (tubeO_sub hτ hτo hs1.le)
  intro x hx
  obtain ⟨⟨t, z⟩, hz, rfl⟩ := interior_subset hx
  have hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ s := hz
  refine ⟨(t, z), show ‖(z : EuclideanSpace ℝ (Fin 2))‖ < s from lt_of_le_of_ne hz fun h => ?_, rfl⟩
  -- move `z` outwards
  let f : ℝ → Disk2 := fun r => ⟨(min r s⁻¹ ⊔ 0) • (z : EuclideanSpace ℝ (Fin 2)), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_max_right _ _), h,
      ← le_div_iff₀ hs0, one_div]
    exact max_le (min_le_right _ _) (by positivity)⟩
  have hfc : Continuous fun r : ℝ => τ (t, f r) :=
    hτ.continuous.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
  have hs2 : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs1
  have hf1 : f 1 = z := Subtype.ext (by
    change (min 1 s⁻¹ ⊔ 0) • (z : EuclideanSpace ℝ (Fin 2)) = z
    rw [min_eq_left hs2.le, max_eq_left zero_le_one, one_smul])
  have h1 : (fun r : ℝ => τ (t, f r)) ⁻¹' interior (tubeC τ s) ∈ 𝓝 (1 : ℝ) :=
    hfc.continuousAt (isOpen_interior.mem_nhds (by rw [hf1]; exact hx))
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r, τ (t, f r) ∈ interior (tubeC τ s) ∧ 1 < r ∧ r < s⁻¹ := by
    have h2 : ∀ᶠ r in 𝓝[>] (1 : ℝ), τ (t, f r) ∈ interior (tubeC τ s) := mem_nhdsWithin_of_mem_nhds h1
    have h3 : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioo 1 s⁻¹ := Ioo_mem_nhdsGT hs2
    obtain ⟨r, h4, h5⟩ := (h2.and h3).exists
    exact ⟨r, h4, h5.1, h5.2⟩
  obtain ⟨w, hw, hwe⟩ := interior_subset hr
  have h5 := hτ.injective hwe
  subst h5
  have h6 : ‖(min r s⁻¹ ⊔ 0) • (z : EuclideanSpace ℝ (Fin 2))‖ ≤ s := hw
  rw [min_eq_left hr2.le, max_eq_left (by linarith), norm_smul, h,
    Real.norm_of_nonneg (by linarith)] at h6
  nlinarith

/-- The points of the disk at distance at least `s` from the center, in polar coordinates. -/
private theorem exists_polar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ g : S1 × I → Disk2, Continuous g ∧ Function.Injective g ∧
      range g = {z : Disk2 | s ≤ ‖(z : EuclideanSpace ℝ (Fin 2))‖} := by
  have hs3 : 0 < 1 - s := by linarith
  have hr : ∀ r : I, s ≤ s + (1 - s) * r ∧ s + (1 - s) * r ≤ 1 := fun r =>
    ⟨by have := mul_nonneg hs3.le r.2.1; linarith,
      by have := mul_le_of_le_one_right hs3.le r.2.2; linarith⟩
  have hnorm : ∀ (x : S1) (r : I),
      ‖(s + (1 - s) * r) • (diskBoundary x : EuclideanSpace ℝ (Fin 2))‖ = s + (1 - s) * r := by
    intro x r
    rw [norm_smul, norm_diskBoundary, mul_one, Real.norm_of_nonneg (hs0.le.trans (hr r).1)]
  let g : S1 × I → Disk2 := fun q => ⟨(s + (1 - s) * q.2) • (diskBoundary q.1 :
    EuclideanSpace ℝ (Fin 2)), mem_closedBall_zero_iff.2 ((hnorm _ _).trans_le (hr _).2)⟩
  have hb : Continuous fun q : S1 × I => (diskBoundary q.1 : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp (diskBoundary.continuous.comp continuous_fst)
  have hs : Continuous fun q : S1 × I => s + (1 - s) * (q.2 : ℝ) := by fun_prop
  refine ⟨g, Continuous.subtype_mk (hs.smul hb) _, ?_, ?_⟩
  · intro q q' h
    have h2 : (s + (1 - s) * q.2) • (diskBoundary q.1 : EuclideanSpace ℝ (Fin 2)) =
      (s + (1 - s) * q'.2) • (diskBoundary q'.1 : EuclideanSpace ℝ (Fin 2)) := congrArg Subtype.val h
    have h3 := congrArg norm h2
    rw [hnorm, hnorm] at h3
    have h4 : (q.2 : ℝ) = q'.2 := mul_left_cancel₀ hs3.ne' (by linarith)
    rw [h4] at h2
    exact Prod.ext (diskBoundary_injective (Subtype.ext
      (smul_right_injective _ (hs0.trans_le (hr q'.2).1).ne' h2))) (Subtype.ext h4)
  · ext z; constructor
    · rintro ⟨q, rfl⟩
      exact (hr q.2).1.trans_eq (hnorm _ _).symm
    · intro hz
      have hz' : s ≤ ‖(z : EuclideanSpace ℝ (Fin 2))‖ := hz
      have hz1 := mem_closedBall_zero_iff.1 z.2
      have hz0 := hs0.trans_le hz'
      obtain ⟨x, hx⟩ := exists_diskBoundary
        (z := ‖(z : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (z : EuclideanSpace ℝ (Fin 2))) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne'])
      refine ⟨(x, ⟨(‖(z : EuclideanSpace ℝ (Fin 2))‖ - s) / (1 - s),
        div_nonneg (by linarith) hs3.le, (div_le_one hs3).2 (by linarith)⟩), Subtype.ext ?_⟩
      change (s + (1 - s) * ((‖(z : EuclideanSpace ℝ (Fin 2))‖ - s) / (1 - s))) •
        (diskBoundary x : EuclideanSpace ℝ (Fin 2)) = z
      rw [hx, mul_div_cancel₀ _ hs3.ne', add_sub_cancel, smul_smul, mul_inv_cancel₀ hz0.ne',
        one_smul]

/-- The region between two tubes is a product. -/
private theorem tube_product {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Nonempty (↥(tubeC τ 1 \ interior (tubeC τ s)) ≃ₜ Torus × I) := by
  obtain ⟨g, hgc, hgi, hgr⟩ := exists_polar hs0 hs1
  let F : Torus × I → E3 := fun q => τ (q.1.1, g (q.1.2, q.2))
  have hFc : Continuous F := hτ.continuous.comp (by fun_prop)
  have hFi : Function.Injective F := by
    intro q q' h
    have h1 := hτ.injective h
    rw [Prod.mk.injEq] at h1
    have h2 := hgi h1.2
    rw [Prod.mk.injEq] at h2
    exact Prod.ext (Prod.ext h1.1 h2.1) h2.2
  have hFr : range F = tubeC τ 1 \ interior (tubeC τ s) := by
    rw [tube_interior hτ hτo hs0 hs1]
    ext x; constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨(q.1.1, g (q.1.2, q.2)), mem_closedBall_zero_iff.1 (g (q.1.2, q.2)).2, rfl⟩, ?_⟩
      rintro ⟨w, hw, hwe⟩
      have h1 := hτ.injective hwe
      subst h1
      have h2 : g (q.1.2, q.2) ∈ range g := mem_range_self _
      rw [hgr] at h2
      have h3 : s ≤ ‖(g (q.1.2, q.2) : EuclideanSpace ℝ (Fin 2))‖ := h2
      have h4 : ‖(g (q.1.2, q.2) : EuclideanSpace ℝ (Fin 2))‖ < s := hw
      exact not_lt.2 h3 h4
    · rintro ⟨⟨⟨t, z⟩, hz, rfl⟩, hx⟩
      have h1 : z ∈ range g := by
        rw [hgr]
        change s ≤ ‖(z : EuclideanSpace ℝ (Fin 2))‖
        by_contra! h
        exact hx ⟨(t, z), h, rfl⟩
      obtain ⟨⟨u, r⟩, rfl⟩ := h1
      exact ⟨((t, u), r), rfl⟩
  exact ⟨((hFc.isClosedEmbedding hFi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hFr)).symm⟩

/-- **A toroidal knot with a tube has two concentric tori.** Let `τ : S¹ × D² → ℝ³` be an embedding
that maps `S¹ × int D²` onto an open set, and let the solid tori `T i`, each in the interior of the
previous one, intersect in the core of the tube. Then `T i ∖ int T j` is a product for some `i < j`. -/
private theorem concentric_of_tube (HW : WaldhausenProduct) {τ : S1 × Disk2 → E3} (hτ : IsEmbedding τ)
    (hτo : IsOpen (tubeO τ 1)) {T : ℕ → Set E3}
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hK : ⋂ i, T i = range fun s => τ (s, ⟨0, by simp⟩)) :
    ∃ i j, i < j ∧ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I) := by
  have hanti : Antitone T := antitone_nat_of_succ_le fun i => (hn i).trans interior_subset
  have hKV : ∀ s, 0 < s → ⋂ i, T i ⊆ tubeO τ s := by
    intro s hs
    rw [hK]; rintro _ ⟨t, rfl⟩
    exact ⟨_, by simpa using hs, rfl⟩
  -- one of the tori lies in the open tube
  obtain ⟨i, hi⟩ : ∃ i, T i ⊆ tubeO τ 1 :=
    exists_subset_nhds_of_isCompact (V := T) (directed_of_isDirected_le fun _ _ h => hanti h)
      (fun i => (hT i).1.1) ((tubeO_open hτ hτo le_rfl).mem_nhdsSet.2 (hKV 1 one_pos))
  -- the next one contains a thin tube
  have hKj : ⋂ k, T k ⊆ interior (T (i + 1)) := (iInter_subset T (i + 2)).trans (hn (i + 1))
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s, 0 < s ∧ s < 1 ∧ tubeC τ s ⊆ interior (T (i + 1)) := by
    have h1 : ∀ᶠ z in 𝓝 (⟨0, by simp⟩ : Disk2), ∀ t ∈ (univ : Set S1),
        τ (t, z) ∈ interior (T (i + 1)) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have : ContinuousAt (fun q : Disk2 × S1 => τ (q.2, q.1)) (⟨0, by simp⟩, t) :=
        (hτ.continuous.comp (by fun_prop : Continuous fun q : Disk2 × S1 => (q.2, q.1))).continuousAt
      exact this (isOpen_interior.mem_nhds (hKj (hK ▸ ⟨t, rfl⟩)))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    refine h2 ?_ t (mem_univ _)
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    exact (le_trans hz (min_le_left _ _)).trans_lt (by linarith)
  have hVn : (tubeC τ s).Nonempty := ⟨τ (0, ⟨0, by simp⟩), _, by simpa using hs0.le, rfl⟩
  have hreg := tubeC_regular hτ hτo hs0 hs1
  have hprod := tube_product hτ hτo hs0 hs1
  -- the statement on concentric tori, twice
  have hi' : tubeC τ s ⊆ interior (T i) := hs.trans (interior_mono (hanti (Nat.le_succ i)))
  have h1 := (product_split HW (tubeC_compact hτ s) (tubeC_compact hτ 1) hVn hreg (hT i) hi'
    (hi.trans (tubeO_sub hτ hτo le_rfl)) hprod).1
  have h2 := (product_split HW (tubeC_compact hτ s) (hT i).1.1 hVn hreg (hT (i + 1)) hs (hn i) h1).2
  exact ⟨i, i + 1, Nat.lt_succ_self i, h2⟩

/-- **A toroidal knot no two of whose solid tori are concentric has a wild point** (first part of the
proof of Corollary 9.4). -/
theorem toroidal_wild (HT : TubularNeighborhood) (HW : WaldhausenProduct) (T : ℕ → Set E3)
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hc : ∀ i j, i < j → ¬ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I))
    (hK : IsSimpleClosedCurve (⋂ i, T i)) : (Wild (⋂ i, T i)).Nonempty := by
  by_contra hw
  rw [not_nonempty_iff_eq_empty] at hw
  obtain ⟨φ, hφ, hφ0, hφo⟩ := HT _ hK
  obtain ⟨f, hf, hfr⟩ := hK
  have hmem : ∀ s, f s ∈ (⋂ i, T i) \ Wild (⋂ i, T i) := fun s => by
    rw [hw, sdiff_empty, ← hfr]; exact mem_range_self s
  let τ : S1 × Disk2 → E3 := fun z => φ (⟨f z.1, hmem z.1⟩, z.2)
  have hτc : Continuous τ := continuous_subtype_val.comp (hφ.continuous.comp
    (((hf.continuous.subtype_mk hmem).comp continuous_fst).prodMk continuous_snd))
  have hτi : Function.Injective τ := by
    intro z w h
    have h1 := hφ.injective (Subtype.ext h)
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (hf.injective (congrArg Subtype.val h1.1)) h1.2
  have hτo : IsOpen (τ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < 1}) := by
    have hop : IsOpen ((Wild (⋂ i, T i))ᶜ) := by rw [hw, compl_empty]; exact isOpen_univ
    have h1 := hop.isOpenMap_subtype_val _ hφo
    refine (congrArg IsOpen (Set.ext fun x => ⟨?_, ?_⟩)).mpr h1
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ (⟨f z.1, hmem z.1⟩, z.2), ⟨(⟨f z.1, hmem z.1⟩, z.2), hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨v, z⟩, hz, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ : (v : E3) ∈ range f := by rw [hfr]; exact v.2.1
      refine ⟨(s, z), hz, ?_⟩
      change (φ (⟨f s, hmem s⟩, z) : E3) = φ (v, z)
      rw [show (⟨f s, hmem s⟩ : ↥((⋂ i, T i) \ Wild (⋂ i, T i))) = v from Subtype.ext hs]
  have hcore : ⋂ i, T i = range fun s => τ (s, ⟨0, by simp⟩) := by
    rw [← hfr]; exact congrArg range (funext fun s => (hφ0 ⟨f s, hmem s⟩).symm)
  obtain ⟨i, j, hij, h⟩ := concentric_of_tube HW (hτc.isClosedEmbedding hτi).isEmbedding hτo hT hn
    hcore
  exact hc i j hij h

end BingProblem
