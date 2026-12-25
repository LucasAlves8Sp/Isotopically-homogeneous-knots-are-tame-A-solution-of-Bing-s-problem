module

public import BingProblem.Winding
public import BingProblem.Regions
public import BingProblem.CleanStep
public import BingProblem.VKTorus
public import BingProblem.Separation

/-!
# Lemma 2.2: small meridians
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

theorem scc_compact {M : Type*} [TopologicalSpace M] {K : Set M} (hK : IsSimpleClosedCurve K) :
    IsCompact K := by
  obtain ⟨g, hg, rfl⟩ := hK; exact isCompact_range hg.continuous

/-- Removing a small open arc from a knot leaves an arc. -/
theorem exists_complementary_arc {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (hr : 0 < r) : ∃ C : Set E3, IsArc C ∧ C ⊆ K ∧ K \ C ⊆ ball a r ∧ a ∉ C := by
  obtain ⟨f, hf, rfl⟩ := hK
  obtain ⟨s₀, rfl⟩ := ha
  -- parametrize by `t ↦ f (s₀ + t)`
  let g : ℝ → E3 := fun t => f (s₀ + (t : S1))
  have hgc : Continuous g := hf.continuous.comp
    (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ)))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ ball (f s₀) r := by
    refine hgc.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
    simpa [g] using hr
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 h1
  set η := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  have hη2 : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let k : I → E3 := fun t => g (η + t * (1 - 2 * η))
  have hkI : ∀ t : I, η + t * (1 - 2 * η) ∈ Icc η (1 - η) := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hkinj : Function.Injective k := by
    intro x y hxy
    have h2 : (((η + x * (1 - 2 * η) : ℝ)) : S1) = ((η + y * (1 - 2 * η) : ℝ) : S1) :=
      add_left_cancel (hf.injective hxy)
    have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨by linarith [(hkI x).1], by linarith [(hkI x).2]⟩
      ⟨by linarith [(hkI y).1], by linarith [(hkI y).2]⟩).1 h2
    have h4 : ((x : ℝ) - y) * (1 - 2 * η) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Subtype.ext (sub_eq_zero.1 h5)
    · linarith
  have hkc : Continuous k := hgc.comp (by fun_prop)
  refine ⟨range k, ⟨k, (hkc.isClosedEmbedding hkinj).isEmbedding, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    obtain ⟨v, hv⟩ : ∃ v ∈ Ico (0 : ℝ) 1, s₀ + (v : S1) = s := by
      have : s - s₀ ∈ ((↑) '' Ico (0 : ℝ) (0 + 1) : Set S1) := by
        rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
      obtain ⟨v, hv, hve⟩ := this
      exact ⟨v, by simpa using hv, by rw [hve]; abel⟩
    obtain ⟨hvI, rfl⟩ := hv
    by_cases h2 : v < η
    · refine hδs (show v ∈ ball (0 : ℝ) δ from ?_)
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hvI.1]; linarith
    · by_cases h3 : 1 - η < v
      · have h4 : g (v - 1) = f (s₀ + (v : S1)) := by
          simp only [g]; rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        rw [← h4]
        refine hδs (show v - 1 ∈ ball (0 : ℝ) δ from ?_)
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos (by linarith [hvI.2])]; linarith
      · refine (hs ⟨⟨(v - η) / (1 - 2 * η), div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩).elim
        · rw [div_le_one (by linarith)]; linarith
        · simp only [k, g]
          rw [div_mul_cancel₀ _ (by linarith : (1 - 2 * η) ≠ 0)]; congr 3; ring
  · rintro ⟨t, ht⟩
    have h2 : ((η + t * (1 - 2 * η) : ℝ) : S1) = ((0 : ℝ) : S1) := by
      have : s₀ + ((η + t * (1 - 2 * η) : ℝ) : S1) = s₀ := hf.injective ht
      simpa using this
    have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨by linarith [(hkI t).1], by linarith [(hkI t).2]⟩ ⟨le_rfl, by norm_num⟩).1 h2
    linarith [(hkI t).1]

/-- The free loop defined by a closed path. -/
theorem exists_loop_of_path {Y : Type*} [TopologicalSpace Y] {y : Y} (γ : Path y y) :
    ∃ ω : C(S1, Y), ω 0 = y ∧ ∀ t : I, ω ((t : ℝ) : S1) = γ t := by
  have h01 : γ.extend 0 = γ.extend 1 := by simp
  let ω : C(S1, Y) := ⟨AddCircle.liftIco 1 0 γ.extend,
    AddCircle.liftIco_zero_continuous h01 γ.continuous_extend.continuousOn⟩
  have h0 : ω 0 = y := by
    change AddCircle.liftIco 1 0 γ.extend ((0 : ℝ) : S1) = y
    rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩]; simp
  refine ⟨ω, h0, fun t => ?_⟩
  rcases t.2.2.lt_or_eq with h1 | h1
  · change AddCircle.liftIco 1 0 γ.extend ((t : ℝ) : S1) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, h1⟩]; simp
  · have : t = 1 := Subtype.ext h1
    subst this
    rw [Set.Icc.coe_one, AddCircle.coe_period, h0]; simp

theorem winds_of_loop {Y : Type*} [TopologicalSpace Y] {y : Y} {γ : Path y y} {ω : C(S1, Y)}
    (h : ∀ t : I, ω ((t : ℝ) : S1) = γ t) {φ : C(Y, S1)} {n : ℤ} :
    HasDegree φ ω n ↔ Winds φ γ n := by
  constructor
  · rintro ⟨g, hg, h1⟩; exact ⟨g, fun t => by rw [hg t]; exact congrArg φ (h t), h1⟩
  · rintro ⟨g, hg, h1⟩; exact ⟨g, fun t => by rw [hg t]; exact (congrArg φ (h t)).symm, h1⟩

/-- **Lemma 2.2 (small meridians).** -/
theorem small_meridian (HA : ArcComplementH1) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball a r \ K) ∧ ∀ lam : C(↥(Kᶜ), S1), IsLinkingClass K lam →
      ∃ c : C(S1, ↥(ball a r \ K)), HasDegree lam ((incl fun _ h => h.2).comp c) 1 := by
  have hKcl := (scc_compact hK).isClosed
  have hball : IsConnected (ball a r) := (convex_ball a r).isConnected ⟨a, mem_ball_self hr⟩
  have hpc := isPathConnected_diff isOpen_ball hball hKcl (scc_embeds hK)
  refine ⟨hpc, fun lam hlam => ?_⟩
  obtain ⟨C, hC, hCK, hCb, haC⟩ := exists_complementary_arc hK ha hr
  have hCcl : IsClosed C := by
    obtain ⟨g, hg, rfl⟩ := hC; exact (isCompact_range hg.continuous).isClosed
  have hUpc := isPathConnected_diff isOpen_ball hball hCcl (arc_embeds hC)
  have hVpc : IsPathConnected (Kᶜ) := by
    have := isPathConnected_diff isOpen_univ isConnected_univ hKcl (scc_embeds hK)
    rwa [← compl_eq_univ_diff] at this
  have hUV : (ball a r \ C) ∩ Kᶜ = ball a r \ K := by
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hCK h)⟩, h2⟩
  have hUuV : (ball a r \ C) ∪ Kᶜ = Cᶜ := by
    ext x; constructor
    · rintro (h1 | h1)
      · exact h1.2
      · exact fun h => h1 (hCK h)
    · intro h1
      by_cases h2 : x ∈ K
      · exact Or.inl ⟨hCb ⟨h2, h1⟩, h1⟩
      · exact Or.inr h2
  obtain ⟨x, hx⟩ := hpc.nonempty
  have hx' : x ∈ (ball a r \ C) ∩ Kᶜ := by rw [hUV]; exact hx
  -- a closed path at `x` of winding number `1`
  obtain ⟨ω, hω⟩ := hlam.one
  haveI : PathConnectedSpace ↥(Kᶜ) := isPathConnected_iff_pathConnectedSpace.1 hVpc
  let β : Path (⟨x, hx.2⟩ : ↥(Kᶜ)) (ω 0) := PathConnectedSpace.somePath _ _
  let v : Path (⟨x, hx.2⟩ : ↥(Kᶜ)) ⟨x, hx.2⟩ := (β.trans (loopPath ω)).trans β.symm
  have hv : Winds lam v 1 := by
    obtain ⟨s, hs⟩ := winds_exists lam β
    have h1 : Winds lam (loopPath ω) ((1 : ℤ) : ℝ) := hω
    have := (hs.trans h1).trans hs.symm
    convert this using 1; push_cast; ring
  -- `H₁(ℝ³ ∖ C) = 0`, for closed paths
  have hAC : ∀ (y : ↥(Cᶜ)) (δ : Path y y), PathNullHomologous δ := fun y δ => by
    obtain ⟨ω', h0, h1⟩ := exists_loop_of_path δ
    have h2 := HA C hC ω'
    have key : ∀ (y : ↥(Cᶜ)) (_ : ω' 0 = y) (δ : Path y y),
        (∀ t : I, ω' ((t : ℝ) : S1) = δ t) → PathNullHomologous δ := by
      rintro y rfl δ hδ
      have : δ = loopPath ω' := Path.ext (funext fun t => (hδ t).symm)
      rw [this]; exact h2
    exact key y h0 δ h1
  -- the winding numbers of the loops in `B ∖ K` form a subgroup `S`; the homomorphism `lk mod S` on
  -- `π₁(ℝ³ ∖ K)` and the trivial one on `π₁(B ∖ C)` extend to `π₁(ℝ³ ∖ C)`
  obtain ⟨w, hwind⟩ : ∃ w : Path (⟨x, hx'⟩ : ↥((ball a r \ C) ∩ Kᶜ)) ⟨x, hx'⟩,
      Winds (lam.comp (incl (inter_subset_right : (ball a r \ C) ∩ Kᶜ ⊆ Kᶜ))) w 1 := by
    let lamI := lam.comp (incl (inter_subset_right : (ball a r \ C) ∩ Kᶜ ⊆ Kᶜ))
    let S := (windZ lamI ⟨x, hx'⟩).range
    let U' : Set ↥(Cᶜ) := Subtype.val ⁻¹' (ball a r \ C)
    let V' : Set ↥(Cᶜ) := Subtype.val ⁻¹' (Kᶜ)
    have hBC : ball a r \ C ⊆ Cᶜ := fun z hz => hz.2
    have hKC : Kᶜ ⊆ Cᶜ := compl_subset_compl.2 hCK
    let jV : C(V', ↥(Kᶜ)) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
    let x₀ : ↥(Cᶜ) := ⟨x, hBC hx'.1⟩
    let ψ : FundamentalGroup V' ⟨x₀, hx'.2⟩ →* Multiplicative ℤ ⧸ S :=
      (QuotientGroup.mk' S).comp (windZ (lam.comp jV) _)
    obtain ⟨Φ, -, hΦ⟩ := vk_extend (X := ↥(Cᶜ)) (U := U') (V := V') (x₀ := x₀)
      ((isOpen_ball.sdiff hCcl).preimage continuous_subtype_val)
      (hKcl.isOpen_compl.preimage continuous_subtype_val)
      (eq_univ_of_forall fun z => by
        have : (z : E3) ∈ (ball a r \ C) ∪ Kᶜ := by rw [hUuV]; exact z.2
        exact this)
      (isPathConnected_preimage hUpc hBC) (isPathConnected_preimage hVpc hKC)
      (by rw [← preimage_inter, hUV]; exact isPathConnected_preimage hpc fun z hz => hKC hz.2)
      ⟨hx'.1, hx'.2⟩ (1 : _ →* Multiplicative ℤ ⧸ S) ψ (fun p h1 h2 => by
        rw [MonoidHom.one_apply, eq_comm]
        refine (QuotientGroup.eq_one_iff _).2 ?_
        let p' : Path (⟨x, hx'⟩ : ↥((ball a r \ C) ∩ Kᶜ)) ⟨x, hx'⟩ :=
          { toFun := fun t => ⟨p t, h1 t, h2 t⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simp [x₀])
            target' := Subtype.ext (by simp [x₀]) }
        exact ⟨piClass p', rfl⟩)
    let v' : Path x₀ x₀ :=
      { toFun := fun t => ⟨v t, hKC (v t).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simp [x₀]) }
    have h1 : Φ (piClass v') = 1 := by
      have h2 : commutator (FundamentalGroup ↥(Cᶜ) x₀) ≤ Φ.ker := Abelianization.commutator_subset_ker Φ
      exact h2 (hAC x₀ v')
    rw [hΦ v' fun t => (v t).2] at h1
    have h2 : windZ (lam.comp jV) _ (piClass (pathIn v' fun t => (v t).2)) =
        Multiplicative.ofAdd 1 := windZ_eq_iff.2 (by
      obtain ⟨g, hg, hg1⟩ := hv
      exact ⟨g, fun t => (hg t).trans rfl, by rw [hg1]; norm_num⟩)
    have h3 : Multiplicative.ofAdd 1 ∈ S := by
      rw [← h2]; exact (QuotientGroup.eq_one_iff _).1 h1
    obtain ⟨g, hg⟩ := h3
    obtain ⟨w, rfl⟩ := piClass_surj g
    exact ⟨w, by exact_mod_cast windZ_eq_iff.1 hg⟩
  obtain ⟨c, -, hc⟩ := exists_loop_of_path w
  refine ⟨(⟨fun y => ⟨y, hUV ▸ y.2⟩, by fun_prop⟩ :
    C(↥((ball a r \ C) ∩ Kᶜ), ↥(ball a r \ K))).comp c, ?_⟩
  have := (winds_of_loop hc (φ := lam.comp (incl (inter_subset_right :
    (ball a r \ C) ∩ Kᶜ ⊆ Kᶜ))) (n := 1)).2 (by exact_mod_cast hwind)
  exact this

end BingProblem
