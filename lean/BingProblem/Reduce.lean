module

public import BingProblem.Meridian
public import BingProblem.Classical.ArcParam

/-!
# Lemma 2.1: reduction to a simple closed curve in `ℝ³`
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- A closed path that is injective on `[0, 1)` parametrizes a simple closed curve. -/
theorem scc_of_loop {M : Type*} [TopologicalSpace M] [T2Space M] {L : ℝ → M}
    (hc : ContinuousOn L (Icc 0 1)) (h01 : L 0 = L 1) (hi : InjOn L (Ico 0 1)) :
    IsSimpleClosedCurve (L '' Icc 0 1) := by
  have hf : Continuous (AddCircle.liftIco (1 : ℝ) 0 L) := AddCircle.liftIco_zero_continuous h01 hc
  have hrep : ∀ s : S1, ∃ t ∈ Ico (0 : ℝ) 1, (t : S1) = s := fun s => by
    have h : s ∈ ((↑) '' Ico (0 : ℝ) (0 + 1) : Set S1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ s
    simpa using h
  refine ⟨_, (hf.isClosedEmbedding ?_).isEmbedding, ?_⟩
  · intro s t hst
    obtain ⟨x, hx, rfl⟩ := hrep s
    obtain ⟨y, hy, rfl⟩ := hrep t
    rw [AddCircle.liftIco_zero_coe_apply hx, AddCircle.liftIco_zero_coe_apply hy] at hst
    rw [hi hx hy hst]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hrep s
      rw [AddCircle.liftIco_zero_coe_apply hx]; exact ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases hx.2.lt_or_eq with h | h
      · exact ⟨(x : S1), AddCircle.liftIco_zero_coe_apply ⟨hx.1, h⟩⟩
      · refine ⟨((0 : ℝ) : S1), ?_⟩
        rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩, h, h01]

/-- From a point off `C` walk straight to a point `z` of `C` in a ball and stop at the first point of
`C`. -/
theorem first_hit {C : Set E3} (hC : IsCompact C) {z x : E3} (hz : z ∈ C) (hx : x ∉ C) {ρ : ℝ}
    (hxρ : x ∈ ball z ρ) : ∃ y ∈ C ∩ ball z ρ, JoinedIn (Cᶜ ∪ {y}) x y := by
  have hρ : 0 < ρ := pos_of_mem_ball hxρ
  let sg : ℝ → E3 := AffineMap.lineMap x z
  have hsg : Continuous sg := AffineMap.lineMap_continuous
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ sg ⁻¹' C) := isCompact_Icc.inter_right (hC.isClosed.preimage hsg)
  obtain ⟨t, ⟨ht, htC⟩, hmin⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by
    simp only [mem_preimage, sg, AffineMap.lineMap_apply_one]; exact hz⟩
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, sg s ∈ ball z ρ := fun s hs =>
    (convex_ball z ρ).lineMap_mem hxρ (mem_ball_self hρ) hs
  refine ⟨sg t, ⟨htC, hb t ht⟩, JoinedIn.ofLine (f := fun s => sg (s * t))
    (hsg.comp (by fun_prop)).continuousOn (by simp [sg]) (by simp) ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hst : s * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  by_cases h : sg (s * t) ∈ C
  · right
    have h1 := hmin ⟨hst, h⟩
    have h2 : s * t = t := le_antisymm (by nlinarith [hs.2, ht.1]) h1
    simp only [mem_singleton_iff]; rw [h2]
  · exact Or.inl h

/-- A coordinate around an interior point of a 1-manifold. -/
theorem interior_coord {M : Type*} [TopologicalSpace M] {K : Set M} {p : M}
    (hp : IsInteriorPoint K p) : ∃ γ : ℝ → M, Continuous γ ∧ Function.Injective γ ∧ γ 0 = p ∧
      (∀ s, γ s ∈ K) ∧ ∀ B : Set ℝ, IsOpen B → ∃ O, IsOpen O ∧ γ '' B = O ∩ K := by
  obtain ⟨A, hA, ⟨⟨p', hpK⟩, hpA, rfl⟩, ⟨g⟩⟩ := hp
  set s₀ := g ⟨⟨p', hpK⟩, hpA⟩
  let k : ℝ → K := fun s => (g.symm (s + s₀) : A)
  have hk : IsOpenEmbedding k := hA.isOpenEmbedding_subtypeVal.comp
    (g.symm.isOpenEmbedding.comp (Homeomorph.addRight s₀).isOpenEmbedding)
  refine ⟨fun s => k s, continuous_subtype_val.comp hk.continuous,
    Subtype.val_injective.comp hk.injective, by simp [k, s₀], fun s => (k s).2, fun B hB => ?_⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hk.isOpenMap B hB)
  refine ⟨O, hO, ?_⟩
  have : (fun s => (k s : M)) '' B = Subtype.val '' (k '' B) := by rw [image_image]
  rw [this, ← hOe, Subtype.image_preimage_coe, inter_comm]

/-- **Lemma 2.1.** -/
theorem reduce_to_R3 {M : Type*} [TopologicalSpace M] [Manifold3 M] {K : Set M}
    {p : M} (hp : IsInteriorPoint K p) (hm : LocallyMovable K p) :
    ∃ (ψ : OpenPartialHomeomorph M E3) (K' : Set E3) (N : Set M), p ∈ N ∧ IsOpen N ∧ N ⊆ ψ.source ∧
      IsSimpleClosedCurve K' ∧ (∀ x ∈ N, ψ x ∈ K' ↔ x ∈ K) ∧ ψ p ∈ K' ∧ LocallyMovable K' (ψ p) := by
  obtain ⟨U₀, H₀, h₀⟩ := hm
  obtain ⟨U, H, h, hne⟩ := h₀.trim
  obtain ⟨γ, hγc, hγi, rfl, hγK, hγo⟩ := interior_coord hp
  obtain ⟨ψ, hψ⟩ := Manifold3.exists_chart (γ 0)
  -- the arc `C = ψ γ [-δ, δ]`
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hγc.continuousAt (ψ.open_source.mem_nhds hψ))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hδ₀s
  set c : ℝ → E3 := fun s => ψ (γ s)
  have hcc : ContinuousOn c (Icc (-δ₀) δ₀) := ψ.continuousOn.comp hγc.continuousOn hδ₀s
  have hci : InjOn c (Icc (-δ₀) δ₀) := fun s hs t ht hst => hγi (ψ.injOn (hδ₀s hs) (hδ₀s ht) hst)
  set C := c '' Icc (-δ₀) δ₀
  have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hcc
  have hCarc : IsArc C := by
    let f : I → E3 := fun t => c (-δ₀ + t * (2 * δ₀))
    have hm : ∀ t : I, -δ₀ + (t : ℝ) * (2 * δ₀) ∈ Icc (-δ₀) δ₀ := fun t =>
      ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    have hf : Continuous f := hcc.comp_continuous (by fun_prop) hm
    refine ⟨f, (hf.isClosedEmbedding fun s t hst => ?_).isEmbedding, ?_⟩
    · have := hci (hm s) (hm t) hst
      apply Subtype.ext
      have h2 : ((s : ℝ) - t) * (2 * δ₀) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, rfl⟩; exact ⟨_, hm t, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨⟨(s + δ₀) / (2 * δ₀), div_nonneg (by linarith [hs.1]) (by linarith), ?_⟩, ?_⟩
        · rw [div_le_one (by linarith)]; linarith [hs.2]
        · simp only [f]; congr 1; field_simp; ring
  have hCpc : IsPathConnected (Cᶜ) := by
    have := isPathConnected_diff (M := E3) isOpen_univ isConnected_univ hCc.isClosed (arc_embeds hCarc)
    rwa [← compl_eq_univ_diff] at this
  -- a point of `C` near an end, reached from outside
  have reach : ∀ s₁ ∈ Icc (-δ₀) δ₀, ∀ T ⊆ Icc (-δ₀) δ₀, IsCompact T → s₁ ∉ T →
      ∃ s ∈ Icc (-δ₀) δ₀ \ T, ∃ x ∈ Cᶜ, JoinedIn (Cᶜ ∪ {c s}) x (c s) := by
    intro s₁ hs₁ T hT hTc hsT
    have h1 : c s₁ ∉ c '' T := fun ⟨t, ht, hst⟩ => hsT (hci (hT ht) hs₁ hst ▸ ht)
    have h2 := (hTc.image_of_continuousOn (hcc.mono hT)).isClosed.isOpen_compl
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 h2 _ h1
    obtain ⟨x, hx, hxC⟩ := (isPathConnected_diff (M := E3) isOpen_ball ((convex_ball (c s₁) ρ).isConnected
      ⟨_, mem_ball_self hρ⟩) hCc.isClosed (arc_embeds hCarc)).nonempty
    obtain ⟨y, ⟨⟨s, hs, rfl⟩, hyb⟩, hj⟩ := first_hit hCc ⟨s₁, hs₁, rfl⟩ hxC hx
    exact ⟨s, ⟨hs, fun hsT => hρs hyb ⟨s, hsT, rfl⟩⟩, x, hxC, hj⟩
  obtain ⟨s₁, ⟨hs₁I, hs₁T⟩, x₁, hx₁, hj₁⟩ := reach (-δ₀) ⟨le_rfl, by linarith⟩ (Icc (-(δ₀ / 2)) δ₀)
    (Icc_subset_Icc_left (by linarith)) isCompact_Icc fun h => by linarith [h.1]
  obtain ⟨s₂, ⟨hs₂I, hs₂T⟩, x₂, hx₂, hj₂⟩ := reach δ₀ ⟨by linarith, le_rfl⟩ (Icc (-δ₀) (δ₀ / 2))
    (Icc_subset_Icc_right (by linarith)) isCompact_Icc fun h => by linarith [h.2]
  have hs₁ : s₁ < 0 := by
    by_contra hh; exact hs₁T ⟨by linarith [not_lt.1 hh], hs₁I.2⟩
  have hs₂ : 0 < s₂ := by
    by_contra hh; exact hs₂T ⟨hs₂I.1, by linarith [not_lt.1 hh]⟩
  have hsub12 : Icc s₁ s₂ ⊆ Icc (-δ₀) δ₀ := Icc_subset_Icc hs₁I.1 hs₂I.2
  -- the closing arc
  have hj : JoinedIn (Cᶜ ∪ {c s₁, c s₂}) (c s₁) (c s₂) := by
    refine (hj₁.symm.mono ?_).trans (((hCpc.joinedIn x₁ hx₁ x₂ hx₂).mono subset_union_left).trans
      (hj₂.mono ?_))
    · exact union_subset_union_right _ (by simp)
    · exact union_subset_union_right _ (by simp)
  obtain ⟨β, hβ⟩ := hj
  have hc12 : c s₁ ≠ c s₂ := fun h => by have := hci hs₁I hs₂I h; linarith
  obtain ⟨f, hf, hf0, hf1, hfr⟩ := Arc.exists_arc β hc12
  have hfC : ∀ t : I, t ≠ 0 → t ≠ 1 → f t ∉ C := by
    intro t h0 h1 hC
    obtain ⟨u, hu⟩ := hfr ⟨t, rfl⟩
    have := hβ u
    rw [hu] at this
    rcases this with h | h | h
    · exact h hC
    · exact h0 (hf.injective (h.trans hf0.symm))
    · exact h1 (hf.injective (h.trans hf1.symm))
  -- the simple closed curve
  let f' : ℝ → E3 := fun u => f (projIcc 0 1 zero_le_one u)
  have hf'c : Continuous f' := hf.continuous.comp continuous_projIcc
  let L : ℝ → E3 := fun u => if u ≤ 1 / 2 then c (s₁ + 2 * u * (s₂ - s₁)) else f' (2 - 2 * u)
  have hLm : ∀ u ∈ Icc (0 : ℝ) (1 / 2), s₁ + 2 * u * (s₂ - s₁) ∈ Icc s₁ s₂ := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hf'0 : f' 0 = c s₁ := by simp only [f']; rw [projIcc_left]; exact hf0
  have hf'1 : f' 1 = c s₂ := by simp only [f']; rw [projIcc_right]; exact hf1
  have hLhalf : ∀ u, 1 / 2 ≤ u → L u = f' (2 - 2 * u) := by
    intro u hu
    rcases hu.eq_or_lt with h | h
    · subst h
      simp only [L]; rw [if_pos le_rfl]
      rw [show (2 - 2 * (1 / 2) : ℝ) = 1 by norm_num, hf'1]; congr 1; ring
    · exact if_neg (not_le.2 h)
  have hLlow : ∀ u ≤ (1 / 2 : ℝ), L u = c (s₁ + 2 * u * (s₂ - s₁)) := fun u hu => if_pos hu
  have hLc : ContinuousOn L (Icc 0 1) := by
    have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := fun u => c (s₁ + 2 * u * (s₂ - s₁))) ?_
        fun u hu => hLlow u hu.2
      exact (hcc.mono hsub12).comp (by fun_prop) hLm
    · refine ContinuousOn.congr (f := fun u => f' (2 - 2 * u)) ?_ fun u hu => hLhalf u hu.1
      exact (hf'c.comp (by fun_prop)).continuousOn
  have hL0 : L 0 = c s₁ := by rw [hLlow 0 (by norm_num)]; congr 1; ring
  have hL1 : L 1 = c s₁ := by
    rw [hLhalf 1 (by norm_num), show (2 - 2 * 1 : ℝ) = 0 by norm_num, hf'0]
  have hLi : InjOn L (Ico 0 1) := by
    have mix : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 / 2 → 1 / 2 < v → v < 1 → L u ≠ L v := by
      intro u v hu hu' hv hv' he
      rw [hLlow u hu', hLhalf v hv.le] at he
      have hI : (2 - 2 * v) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h1 : f' (2 - 2 * v) = f ⟨2 - 2 * v, hI⟩ := by
        simp only [f']; rw [projIcc_of_mem zero_le_one hI]
      rw [h1] at he
      refine hfC ⟨2 - 2 * v, hI⟩ (fun h => ?_) (fun h => ?_) (he ▸ ⟨_, hsub12 (hLm u ⟨hu, hu'⟩), rfl⟩)
      · have := congrArg Subtype.val h; simp at this; linarith
      · have := congrArg Subtype.val h; simp at this; linarith
    intro u hu v hv he
    by_cases h1 : u ≤ 1 / 2 <;> by_cases h2 : v ≤ 1 / 2
    · rw [hLlow u h1, hLlow v h2] at he
      have h3 := hci (hsub12 (hLm u ⟨hu.1, h1⟩)) (hsub12 (hLm v ⟨hv.1, h2⟩)) he
      have h4 : (u - v) * (2 * (s₂ - s₁)) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith
    · exact (mix u v hu.1 h1 (not_le.1 h2) hv.2 he).elim
    · exact (mix v u hv.1 h2 (not_le.1 h1) hu.2 he.symm).elim
    · rw [hLhalf u (not_le.1 h1).le, hLhalf v (not_le.1 h2).le] at he
      have hI : ∀ w ∈ Ico (0 : ℝ) 1, ¬ w ≤ 1 / 2 → (2 - 2 * w) ∈ Icc (0 : ℝ) 1 := fun w hw hw' =>
        ⟨by linarith [hw.2], by linarith [not_le.1 hw']⟩
      simp only [f'] at he
      rw [projIcc_of_mem zero_le_one (hI u hu h1), projIcc_of_mem zero_le_one (hI v hv h2)] at he
      have := congrArg Subtype.val (hf.injective he)
      simp at this; linarith
  set K' := L '' Icc 0 1
  have hK' : K' = c '' Icc s₁ s₂ ∪ range f := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      by_cases h1 : u ≤ 1 / 2
      · rw [hLlow u h1]; exact Or.inl ⟨_, hLm u ⟨hu.1, h1⟩, rfl⟩
      · rw [hLhalf u (not_le.1 h1).le]; exact Or.inr ⟨_, rfl⟩
    · rintro x (⟨s, hs, rfl⟩ | ⟨t, rfl⟩)
      · have hpos : 0 < s₂ - s₁ := by linarith
        refine ⟨(s - s₁) / (s₂ - s₁) / 2, ⟨by
          have := div_nonneg (sub_nonneg.2 hs.1) hpos.le; linarith, by
          have := (div_le_one hpos).2 (by linarith [hs.2] : s - s₁ ≤ s₂ - s₁); linarith⟩, ?_⟩
        have h2 : (s - s₁) / (s₂ - s₁) / 2 ≤ 1 / 2 := by
          have := (div_le_one hpos).2 (by linarith [hs.2] : s - s₁ ≤ s₂ - s₁); linarith
        rw [hLlow _ h2]; congr 1; field_simp; ring
      · refine ⟨1 - t / 2, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, ?_⟩
        rw [hLhalf _ (by linarith [t.2.2]), show 2 - 2 * (1 - (t : ℝ) / 2) = t by ring]
        simp only [f', projIcc_val]
  have hscc : IsSimpleClosedCurve K' := scc_of_loop hLc (hL0.trans hL1.symm) hLi
  -- the neighbourhood `N`
  obtain ⟨O, hO, hOe⟩ := hγo (Ioo s₁ s₂) isOpen_Ioo
  have hfcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have h0mem : (0 : ℝ) ∈ Icc (-δ₀) δ₀ := ⟨by linarith, hδ₀.le⟩
  have h0f : ψ (γ 0) ∉ range f := by
    rintro ⟨t, ht⟩
    have hC0 : f t ∈ C := by rw [ht]; exact ⟨0, h0mem, rfl⟩
    by_cases h1 : t = 0
    · subst h1; rw [hf0] at ht; have := hci hs₁I h0mem ht; linarith
    · by_cases h2 : t = 1
      · subst h2; rw [hf1] at ht; have := hci hs₂I h0mem ht; linarith
      · exact hfC t h1 h2 hC0
  set N := O ∩ (ψ.source ∩ ψ ⁻¹' (range f)ᶜ)
  have hNo : IsOpen N := hO.inter (ψ.isOpen_inter_preimage hfcl.isOpen_compl)
  have hpO : γ 0 ∈ O := by
    have : γ 0 ∈ γ '' Ioo s₁ s₂ := ⟨0, ⟨hs₁, hs₂⟩, rfl⟩
    rw [hOe] at this; exact this.1
  have hpN : γ 0 ∈ N := ⟨hpO, hψ, h0f⟩
  have hNs : N ⊆ ψ.source := fun x hx => hx.2.1
  have hNK : ∀ x ∈ N, ψ x ∈ K' ↔ x ∈ K := by
    intro x hx
    rw [hK']
    constructor
    · rintro (⟨s, hs, hsx⟩ | h2)
      · rw [← ψ.injOn (hδ₀s (hsub12 hs)) (hNs hx) hsx]; exact hγK s
      · exact (hx.2.2 h2).elim
    · intro hxK
      have : x ∈ γ '' Ioo s₁ s₂ := by rw [hOe]; exact ⟨hx.1, hxK⟩
      obtain ⟨s, hs, rfl⟩ := this
      exact Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have hpK' : ψ (γ 0) ∈ K' := (hNK _ hpN).2 (hγK 0)
  refine ⟨ψ, K', N, hpN, hNo, hNs, hscc, hNK, hpK', ?_⟩
  -- the motion of `ψ p`
  have ev : ∀ᶠ z : ℝ × M in 𝓝 ((0 : ℝ), γ 0), clamp H z.1 z.2 ∈ N := by
    refine clamp_contAt h.isOpen h.cont 0 h.mem (hNo.mem_nhds ?_)
    simp only [clamp_eq H ⟨le_rfl, zero_le_one⟩]; rw [h.zero _ h.mem]; exact hpN
  rw [nhds_prod_eq] at ev
  obtain ⟨T, hT, V, hV, hTV⟩ := Filter.mem_prod_iff.1 ev
  obtain ⟨η, hη, hηT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨V₁, hV₁V, hV₁o, hpV₁⟩ := mem_nhds_iff.1 hV
  set ε := min 1 (η / 2)
  have hε : 0 < ε := lt_min one_pos (half_pos hη)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεt : ∀ t ∈ Icc (0 : ℝ) 1, ε * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, by nlinarith [ht.1, ht.2]⟩
  have hεT : ∀ t ∈ Icc (0 : ℝ) 1, ε * t ∈ T := fun t ht => hηT (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hεt t ht).1]
    calc ε * t ≤ ε := by nlinarith [ht.2]
      _ ≤ η / 2 := min_le_right _ _
      _ < η := half_lt_self hη)
  set V₂ := (V₁ ∩ U) ∩ N
  have hV₂o : IsOpen V₂ := (hV₁o.inter h.isOpen).inter hNo
  have hV₂s : V₂ ⊆ ψ.source := fun x hx => hNs hx.2
  have hHN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V₂, H (ε * t) x ∈ N := fun t ht x hx => by
    have := hTV (mk_mem_prod (hεT t ht) (hV₁V hx.1.1))
    simp only [mem_setOf_eq] at this
    rwa [clamp_eq H (hεt t ht)] at this
  set D := ψ '' V₂
  have hDo : IsOpen D := ψ.isOpen_image_of_subset_source hV₂o hV₂s
  have hback : ∀ y ∈ D, ψ.symm y ∈ V₂ ∧ ψ (ψ.symm y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ψ.left_inv (hV₂s hx)]; exact ⟨hx, rfl⟩
  have hsymc : ContinuousOn ψ.symm D := ψ.continuousOn_symm.mono (by
    rintro _ ⟨x, hx, rfl⟩; exact ψ.map_source (hV₂s hx))
  let H' : ℝ → E3 → E3 := fun t y => ψ (H (ε * t) (ψ.symm y))
  have hH'c : ContinuousOn (fun z : ℝ × E3 => H' z.1 z.2) (Icc 0 1 ×ˢ D) := by
    refine ψ.continuousOn.comp (h.cont.comp (f := fun z : ℝ × E3 => (ε * z.1, ψ.symm z.2)) ?_ ?_) ?_
    · exact ContinuousOn.prodMk (by fun_prop)
        (hsymc.comp continuousOn_snd fun z hz => hz.2)
    · exact fun z hz => ⟨hεt _ hz.1, (hback _ hz.2).1.1.2⟩
    · exact fun z hz => hNs (hHN _ hz.1 _ (hback _ hz.2).1)
  refine ⟨D, H', hDo, ⟨γ 0, ⟨⟨hpV₁, h.mem⟩, hpN⟩, rfl⟩, hH'c, ?_, ?_, ?_, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · intro y hy
    simp only [H', mul_zero]
    rw [h.zero _ (hback y hy).1.1.2, (hback y hy).2]
  · intro t ht
    have hem := h.emb _ (hεt t ht)
    refine emb_of_open hDo (hH'c.comp (f := fun y : E3 => (t, y)) (by fun_prop)
      fun y hy => ⟨ht, hy⟩) ?_ ?_
    · intro y hy y' hy' he
      have h1 := ψ.injOn (hNs (hHN t ht _ (hback y hy).1)) (hNs (hHN t ht _ (hback y' hy').1)) he
      have h2 := injOn_of_emb hem (hback y hy).1.1.2 (hback y' hy').1.1.2 h1
      rw [← (hback y hy).2, ← (hback y' hy').2, h2]
    · intro A hA hAo
      have e1 : H' t '' A = ψ '' (H (ε * t) '' (V₂ ∩ ψ ⁻¹' A)) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨_, ⟨_, ⟨(hback y (hA hy)).1, by
            simp only [mem_preimage]; rw [(hback y (hA hy)).2]; exact hy⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, ⟨hx, hxA⟩, rfl⟩, rfl⟩
          exact ⟨ψ x, hxA, by simp only [H']; rw [ψ.left_inv (hV₂s hx)]⟩
      rw [e1]
      refine ψ.isOpen_image_of_subset_source (isOpen_image_of_emb hem
        (fun x hx => hx.1.1.2) ?_) ?_
      · exact (ψ.continuousOn.mono hV₂s).isOpen_inter_preimage hV₂o hAo
      · rintro _ ⟨x, hx, rfl⟩; exact hNs (hHN t ht x hx.1)
  · intro t ht y hy
    have h1 := (hback y hy).1
    simp only [H']
    rw [hNK _ (hHN t ht _ h1), h.inv _ (hεt t ht) _ h1.1.2, ← hNK _ h1.2, (hback y hy).2]
  · simp only [H', mul_one]
    rw [ψ.left_inv hψ]
    intro he
    have h1 := hHN 1 ⟨zero_le_one, le_rfl⟩ (γ 0) ⟨⟨hpV₁, h.mem⟩, hpN⟩
    rw [mul_one] at h1
    exact hne ε ⟨hε, hε1⟩ (ψ.injOn (hNs h1) hψ he)

end BingProblem
