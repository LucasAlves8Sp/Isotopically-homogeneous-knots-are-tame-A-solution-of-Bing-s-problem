module

public import BingProblem.Translate
public import Mathlib.Topology.TietzeExtension

/-!
# Lemma 4.1: the tube around the arc `κ [v₀, v₁]`
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- Tietze's theorem for a function that is continuous on a closed set. -/
theorem tietze_on {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] {F : Set Y} (hF : IsClosed F)
    {f : Y → ℝ} (hf : ContinuousOn f F) : ∃ g : Y → ℝ, Continuous g ∧ EqOn g f F := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hF
    (⟨F.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(F, ℝ))
  exact ⟨g, g.continuous, fun x hx => congrArg (fun k : C(F, ℝ) => k ⟨x, hx⟩) hg⟩

/-- **Lemma 4.1.** -/
theorem tube_exists {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ v, |v - v₀| < δ → κ v ∈ Ua ∧ G 1 (κ v) = κ (v + (v₁ - v₀))) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hs : κ '' Icc v₀ v₁ ⊆ Ω) :
    ∃ e O θ, O ⊆ Ω ∧ e < δ ∧ IsTube K κ v₀ v₁ Ua (G 1) e O θ := by
  have hlt := h.lt
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hem := h.emb 1 o1
  have hinj := injOn_of_emb hem
  set H : E3 → E3 := G 1
  set L := v₁ - v₀ with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  have hL1 : L < 1 := by linarith
  have hv₀ : v₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hv₁ : v₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hI : Icc (v₀ - L / 4) (v₁ + L / 4) ⊆ Ioo (-1 : ℝ) 1 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hab : κ v₀ ≠ κ v₁ := fun he => hlt.ne (hκ.inj hv₀ hv₁ he)
  have hHa : H (κ v₀) = κ v₁ := by
    have := h.track 1 o1; rwa [h.u_one] at this
  set g := Function.invFunOn κ (Ioo (-1) 1)
  have hg : ∀ v ∈ Ioo (-1 : ℝ) 1, g (κ v) = v := fun v hv => hκ.inv_apply hv
  -- the ball `D`
  set δ₀ := min δ (L / 4)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
  have hδ₀a : δ₀ ≤ δ := min_le_left _ _
  have hδ₀b : δ₀ ≤ L / 4 := min_le_right _ _
  obtain ⟨A, B, hA, hB, haA, hbB, hAB⟩ := t2_separation hab
  obtain ⟨O₁, hO₁, haO₁, hO₁K⟩ := hκ.nhds (A := Ioo (v₀ - δ₀) (v₀ + δ₀))
    (fun v hv => hI ⟨by linarith [hv.1], by linarith [hv.2]⟩) isOpen_Ioo (v := v₀)
    ⟨by linarith, by linarith⟩
  have hHc : ContinuousAt H (κ v₀) := (contOn_of_emb hem).continuousAt (h.isOpen.mem_nhds h.mem)
  have ev : ∀ᶠ x in 𝓝 (κ v₀), x ∈ Ua ∧ x ∈ Ω ∧ x ∈ A ∧ x ∈ O₁ ∧ H x ∈ Ω ∧ H x ∈ B := by
    have n1 : H (κ v₀) ∈ Ω := by rw [hHa]; exact hs ⟨v₁, ⟨hlt.le, le_rfl⟩, rfl⟩
    have n2 : H (κ v₀) ∈ B := by rw [hHa]; exact hbB
    filter_upwards [h.isOpen.mem_nhds h.mem, hΩ.mem_nhds (hs ⟨v₀, ⟨le_rfl, hlt.le⟩, rfl⟩),
      hA.mem_nhds haA, hO₁.mem_nhds haO₁, hHc (hΩ.mem_nhds n1), hHc (hB.mem_nhds n2)]
      with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨d, hd, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ev
  set D := closedBall (κ v₀) d
  have hDU : D ⊆ Ua := fun x hx => (hD hx).1
  have hDK : ∀ x ∈ D, x ∈ K → x ∈ κ '' Ioo (v₀ - δ₀) (v₀ + δ₀) := fun x hx hxK =>
    hO₁K x (hD hx).2.2.2.1 hxK
  have hDD : Disjoint D (H '' D) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.1 hAB (hD hx).2.2.1 (hD hy).2.2.2.2.2
  have hDc : IsCompact D := isCompact_closedBall _ _
  have hHD : IsCompact (H '' D) := hDc.image_of_continuousOn ((contOn_of_emb hem).mono hDU)
  have hHK : ∀ x ∈ Ua, (H x ∈ K ↔ x ∈ K) := h.inv 1 o1
  -- the function `θ`
  obtain ⟨θD, hθDc, hθD⟩ := tietze_on (F := D ∩ K) (f := g) (hDc.isClosed.inter hK.isClosed)
    (hκ.inv_cont.mono fun x hx => by
      obtain ⟨v, hv, rfl⟩ := hDK x hx.1 hx.2
      exact ⟨v, hI ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩)
  set Iarc := κ '' Icc (v₀ - L / 4) (v₁ + L / 4)
  have hIarcK : Iarc ⊆ K := by rintro _ ⟨v, hv, rfl⟩; exact hκ.mem (hI hv)
  have hIarc : IsCompact Iarc := isCompact_Icc.image_of_continuousOn (hκ.cont.mono hI)
  set Hi := Function.invFunOn H Ua
  have hHi : ∀ x ∈ Ua, Hi (H x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  classical
  set θ₀ : E3 → ℝ := fun x => if x ∈ D then θD x else if x ∈ H '' D then θD (Hi x) + L else g x
  have t1 : EqOn θ₀ θD D := fun x hx => if_pos hx
  have t2 : EqOn θ₀ (fun x => θD (Hi x) + L) (H '' D) := fun x hx => by
    simp only [θ₀]; rw [if_neg fun hx' => Set.disjoint_left.1 hDD hx' hx, if_pos hx]
  have t3 : EqOn θ₀ g Iarc := by
    intro x hx
    simp only [θ₀]
    split_ifs with hx1 hx2
    · exact hθD ⟨hx1, hIarcK hx⟩
    · obtain ⟨y, hy, rfl⟩ := hx2
      have hyK : y ∈ K := (hHK y (hDU hy)).1 (hIarcK hx)
      rw [hHi y (hDU hy), hθD ⟨hy, hyK⟩]
      obtain ⟨v, hv, rfl⟩ := hDK y hy hyK
      have hv' : |v - v₀| < δ := by
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
      have e : H (κ v) = κ (v + L) := (ht v hv').2
      rw [e, hg _ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
        hg _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    · rfl
  have hθ₀c : ContinuousOn θ₀ ((D ∪ H '' D) ∪ Iarc) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hDc.isClosed
      hHD.isClosed) ?_ (hDc.isClosed.union hHD.isClosed) hIarc.isClosed
    · exact hθDc.continuousOn.congr t1
    · refine ContinuousOn.congr ?_ t2
      exact (hθDc.comp_continuousOn ((invFunOn_contOn hem).mono (image_mono hDU))).add
        continuousOn_const
    · refine ContinuousOn.congr (hκ.inv_cont.mono ?_) t3
      exact image_mono hI
  obtain ⟨θ, hθc, hθ⟩ := tietze_on ((hDc.isClosed.union hHD.isClosed).union hIarc.isClosed) hθ₀c
  have p1 : ∀ v ∈ Icc (v₀ - L / 4) (v₁ + L / 4), θ (κ v) = v := by
    intro v hv
    have hm : κ v ∈ Iarc := ⟨v, hv, rfl⟩
    rw [hθ (Or.inr hm), t3 hm, hg v (hI hv)]
  have p2 : ∀ x ∈ D, θ (H x) = θ x + L := by
    intro x hx
    have hm : H x ∈ H '' D := ⟨x, hx, rfl⟩
    rw [hθ (Or.inl (Or.inr hm)), hθ (Or.inl (Or.inl hx)), t1 hx, t2 hm]
    simp only; rw [hHi x (hDU hx)]
  -- the number `e` and the sets
  have hκc : ContinuousAt κ v₀ := hκ.cont.continuousAt (isOpen_Ioo.mem_nhds hv₀)
  obtain ⟨e₁, he₁, he₁s⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hκc (ball_mem_nhds _ (half_pos hd)))
  set e := min (e₁) (min (δ / 2) (L / 8))
  have he0 : 0 < e := lt_min he₁ (lt_min (half_pos hδ) (by linarith))
  have hee : e ≤ e₁ := min_le_left _ _
  have heδ : e < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have heL : e < L / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  set Wa := ball (κ v₀) (d / 2)
  have hWaD : Wa ⊆ D := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hclWa : closure Wa ⊆ D :=
    closure_minimal hWaD hDc.isClosed
  have hWa : ∀ v, |v - v₀| ≤ e → κ v ∈ Wa := fun v hv => he₁s (by
    rw [mem_closedBall, Real.dist_eq]; exact hv.trans hee)
  have hWb : ∀ v, |v - v₁| ≤ e → κ v ∈ H '' Wa := fun v hv => by
    have h2 : |v - L - v₀| ≤ e := by rw [show v - L - v₀ = v - v₁ by rw [hL]; ring]; exact hv
    refine ⟨κ (v - L), hWa _ h2, ?_⟩
    have := (ht (v - L) (h2.trans_lt heδ)).2
    rw [this]; congr 1; ring
  have hWaU : Wa ⊆ Ua := hWaD.trans hDU
  have hWbo : IsOpen (H '' Wa) := isOpen_image_of_emb hem hWaU isOpen_ball
  obtain ⟨O₂, hO₂, hO₂e⟩ := hκ.image_open (Ioo v₀ v₁)
    (Ioo_subset_Ioo hv₀.1.le hv₁.2.le) isOpen_Ioo
  have hKc : IsClosed (K \ κ '' Ioo v₀ v₁) := by
    have : K \ κ '' Ioo v₀ v₁ = K ∩ O₂ᶜ := by
      rw [hO₂e]; ext x; simp only [mem_diff, mem_inter_iff, mem_compl_iff]; tauto
    rw [this]; exact hK.isClosed.inter hO₂.isClosed_compl
  set Ξa := {x | θ x ≤ v₀ + e} \ Wa
  set Ξb := {x | v₁ - e ≤ θ x} \ (H '' Wa)
  have hΞa : IsClosed Ξa := (isClosed_le hθc continuous_const).sdiff isOpen_ball
  have hΞb : IsClosed Ξb := (isClosed_le continuous_const hθc).sdiff hWbo
  set Wm := ((Ω ∩ Ξaᶜ) ∩ Ξbᶜ) ∩ (K \ κ '' Ioo v₀ v₁)ᶜ
  have hWm : IsOpen Wm :=
    ((hΩ.inter hΞa.isOpen_compl).inter hΞb.isOpen_compl).inter hKc.isOpen_compl
  have oc : ∀ c w : ℝ, IsOpen {x | |θ x - c| < w} := fun c w =>
    isOpen_lt (by fun_prop) continuous_const
  set Oa := Wa ∩ {x | |θ x - v₀| < e}
  set Ob := (H '' Wa) ∩ {x | |θ x - v₁| < e}
  set Om := Wm ∩ {x | v₀ + e / 2 < θ x ∧ θ x < v₁ - e / 2}
  set O := (Oa ∪ Om) ∪ Ob
  have hOo : IsOpen O := ((isOpen_ball.inter (oc _ _)).union (hWm.inter
    ((isOpen_lt continuous_const hθc).inter (isOpen_lt hθc continuous_const)))).union
    (hWbo.inter (oc _ _))
  have hHOa : H '' Oa = Ob := by
    ext x; constructor
    · rintro ⟨y, ⟨hy, hy2⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      simp only [mem_setOf_eq] at hy2 ⊢
      rw [p2 y (hWaD hy), show θ y + L - v₁ = θ y - v₀ by rw [hL]; ring]; exact hy2
    · rintro ⟨⟨y, hy, rfl⟩, hy2⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      simp only [mem_setOf_eq] at hy2 ⊢
      rwa [p2 y (hWaD hy), show θ y + L - v₁ = θ y - v₀ by rw [hL]; ring] at hy2
  have hOa : {x ∈ O | |θ x - v₀| < e} = Oa := by
    ext x; constructor
    · rintro ⟨(hx | hx) | hx, hxe⟩
      · exact hx
      · refine ⟨?_, hxe⟩
        by_contra hn
        exact hx.1.1.1.2 ⟨by simp only [mem_setOf_eq]; linarith [(abs_lt.1 hxe).2], hn⟩
      · exfalso
        have h2 := (abs_lt.1 (show |θ x - v₁| < e from hx.2)).1; have h3 := (abs_lt.1 hxe).2; linarith
    · exact fun hx => ⟨Or.inl (Or.inl hx), hx.2⟩
  have hOb : {x ∈ O | |θ x - v₁| < e} = Ob := by
    ext x; constructor
    · rintro ⟨(hx | hx) | hx, hxe⟩
      · exfalso
        have h2 := (abs_lt.1 (show |θ x - v₀| < e from hx.2)).2; have h3 := (abs_lt.1 hxe).1; linarith
      · refine ⟨?_, hxe⟩
        by_contra hn
        exact hx.1.1.2 ⟨by simp only [mem_setOf_eq]; linarith [(abs_lt.1 hxe).1], hn⟩
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hx.2⟩
  have hclOa : closure Oa ⊆ D := (closure_mono inter_subset_left).trans hclWa
  -- the points of the arc
  have q1 : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), κ v ∈ Oa := fun v hv => by
    have ha : |v - v₀| < e := by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
    refine ⟨hWa v ha.le, ?_⟩
    simp only [mem_setOf_eq]; rw [p1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩]; exact ha
  have q2 : ∀ v ∈ Ioo (v₁ - e) (v₁ + e), κ v ∈ Ob := fun v hv => by
    have ha : |v - v₁| < e := by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
    refine ⟨hWb v ha.le, ?_⟩
    simp only [mem_setOf_eq]; rw [p1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩]; exact ha
  have q3 : ∀ v ∈ Ioo (v₀ + e / 2) (v₁ - e / 2), κ v ∈ Om := fun v hv => by
    have hvθ : θ (κ v) = v := p1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hvI : v ∈ Ioo v₀ v₁ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    refine ⟨⟨⟨⟨hs ⟨v, Ioo_subset_Icc_self hvI, rfl⟩, ?_⟩, ?_⟩, fun hx => hx.2 ⟨v, hvI, rfl⟩⟩, ?_⟩
    · rintro ⟨h2, h3⟩
      simp only [mem_setOf_eq, hvθ] at h2
      exact h3 (hWa v (by rw [abs_le]; constructor <;> linarith [hv.1]))
    · rintro ⟨h2, h3⟩
      simp only [mem_setOf_eq, hvθ] at h2
      exact h3 (hWb v (by rw [abs_le]; constructor <;> linarith [hv.2]))
    · simp only [mem_setOf_eq, hvθ]; exact hv
  have q0 : Oa ∩ K ⊆ κ '' Ioo (v₀ - e) (v₀ + e) := by
    rintro x ⟨⟨hx, hx2⟩, hxK⟩
    obtain ⟨v, hv, rfl⟩ := hDK x (hWaD hx) hxK
    simp only [mem_setOf_eq] at hx2
    rw [p1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩, abs_lt] at hx2
    exact ⟨v, ⟨by linarith [hx2.1], by linarith [hx2.2]⟩, rfl⟩
  refine ⟨e, O, θ, ?_, heδ, ⟨he0, heL, hOo, hθc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro x ((hx | hx) | hx)
    · exact (hD (hWaD hx.1)).2.1
    · exact hx.1.1.1.1
    · obtain ⟨⟨y, hy, rfl⟩, -⟩ := hx
      exact (hD (hWaD hy)).2.2.2.2.1
  · rintro x ((hx | hx) | hx)
    · have := abs_lt.1 (show |θ x - v₀| < e from hx.2); exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · have := abs_lt.1 (show |θ x - v₁| < e from hx.2); exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · ext x; constructor
    · rintro ⟨(hx | hx) | hx, hxK⟩
      · obtain ⟨v, hv, rfl⟩ := q0 ⟨hx, hxK⟩
        exact ⟨v, ⟨hv.1, by linarith [hv.2]⟩, rfl⟩
      · have : x ∈ κ '' Ioo v₀ v₁ := by
          by_contra hn; exact hx.1.2 ⟨hxK, hn⟩
        obtain ⟨v, hv, rfl⟩ := this
        exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
      · rw [← hHOa] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyK := (hHK y (hWaU hy.1)).1 hxK
        obtain ⟨v, hv, rfl⟩ := q0 ⟨hy, hyK⟩
        refine ⟨v + L, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        exact ((ht v (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])).2).symm
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, hκ.mem (hI ⟨by linarith [hv.1], by linarith [hv.2]⟩)⟩
      by_cases h2 : v < v₀ + e
      · exact Or.inl (Or.inl (q1 v ⟨hv.1, h2⟩))
      · by_cases h3 : v₁ - e < v
        · exact Or.inr (q2 v ⟨h3, hv.2⟩)
        · exact Or.inl (Or.inr (q3 v ⟨by linarith, by linarith⟩))
  · exact fun v hv => p1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · rw [hOa]; exact hclOa.trans hDU
  · rw [hOa]; exact hDc.of_isClosed_subset isClosed_closure hclOa
  · rw [hOa]; exact hDD.mono hclOa (image_mono hclOa)
  · rw [hOa, hOb]; exact hHOa
  · rw [hOa]; exact fun x hx => p2 x (hclOa hx)

end BingProblem
