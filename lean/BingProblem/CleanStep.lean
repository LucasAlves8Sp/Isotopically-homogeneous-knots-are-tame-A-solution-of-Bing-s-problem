module

public import BingProblem.Motion

/-!
# Section 3: coordinates on `K`, the tracked motion (Lemma 3.1), clean steps (Lemma 3.5)
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Coordinates -/

namespace IsCoord
variable {K : Set E3} {κ : ℝ → E3} (h : IsCoord K κ)
include h

theorem mem {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) : κ v ∈ K := by
  obtain ⟨O, -, hO⟩ := h.image_open _ Subset.rfl isOpen_Ioo
  have : κ v ∈ κ '' Ioo (-1) 1 := ⟨v, hv, rfl⟩
  rw [hO] at this; exact this.2

/-- The inverse of `κ`. -/
theorem inv_apply {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    Function.invFunOn κ (Ioo (-1) 1) (κ v) = v := h.inj.leftInvOn_invFunOn hv

theorem inv_cont : ContinuousOn (Function.invFunOn κ (Ioo (-1) 1)) (κ '' Ioo (-1) 1) := by
  rintro _ ⟨v, hv, rfl⟩ V hV
  rw [h.inv_apply hv] at hV
  obtain ⟨V', hV', hVo, hvV⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨O, hO, hOe⟩ := h.image_open (V' ∩ Ioo (-1) 1) inter_subset_right (hVo.inter isOpen_Ioo)
  have hvO : κ v ∈ O := by
    have : κ v ∈ κ '' (V' ∩ Ioo (-1) 1) := ⟨v, ⟨hvV, hv⟩, rfl⟩
    rw [hOe] at this; exact this.1
  refine mem_nhdsWithin.2 ⟨O, hO, hvO, ?_⟩
  rintro _ ⟨hx, v', hv', rfl⟩
  have : κ v' ∈ κ '' (V' ∩ Ioo (-1) 1) := by rw [hOe]; exact ⟨hx, h.mem hv'⟩
  obtain ⟨v'', ⟨h1, h2⟩, h3⟩ := this
  have := h.inj h2 hv' h3
  subst this
  simpa [h.inv_apply hv'] using hV' h1

theorem neg : IsCoord K fun v => κ (-v) where
  cont := h.cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  inj := fun a ha b hb hab => by
    have := h.inj (x₁ := -a) (x₂ := -b) ⟨by linarith [ha.2], by linarith [ha.1]⟩
      ⟨by linarith [hb.2], by linarith [hb.1]⟩ hab
    linarith
  image_open := by
    intro A hA hAo
    obtain ⟨O, hO, hOe⟩ := h.image_open (-A) (fun v hv => by
      have := hA hv; exact ⟨by linarith [this.2], by linarith [this.1]⟩) hAo.neg
    refine ⟨O, hO, hOe ▸ ?_⟩
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨-v, by simpa using hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨-v, hv, by simp⟩

/-- Points of `K` near `κ v` lie in `κ '' A`. -/
theorem nhds {A : Set ℝ} (hA : A ⊆ Ioo (-1) 1) (ho : IsOpen A) {v : ℝ} (hv : v ∈ A) :
    ∃ O : Set E3, IsOpen O ∧ κ v ∈ O ∧ ∀ x ∈ O, x ∈ K → x ∈ κ '' A := by
  obtain ⟨O, hO, hOe⟩ := h.image_open A hA ho
  have : κ v ∈ κ '' A := ⟨v, hv, rfl⟩
  rw [hOe] at this
  exact ⟨O, hO, this.1, fun x hx hxK => hOe ▸ ⟨hx, hxK⟩⟩

end IsCoord

/-- A knot has a coordinate around each of its points. -/
theorem coord_exists {K : Set E3} (hK : IsSimpleClosedCurve K) {p : E3} (hp : p ∈ K) :
    ∃ κ, IsCoord K κ ∧ κ 0 = p := by
  obtain ⟨f, hf, rfl⟩ := hK
  obtain ⟨s₀, rfl⟩ := hp
  refine ⟨fun v => f (s₀ + ((v / 2 : ℝ) : S1)), ⟨?_, ?_, ?_⟩, by simp⟩
  · exact (hf.continuous.comp (by fun_prop)).continuousOn
  · intro a ha b hb hab
    have h1 : ((a / 2 : ℝ) : S1) = ((b / 2 : ℝ) : S1) := add_left_cancel (hf.injective hab)
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
      (x := a / 2) (y := b / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩).1 h1
    linarith
  · intro A _ hAo
    have h1 : IsOpen ((fun v : ℝ => s₀ + ((v / 2 : ℝ) : S1)) '' A) := by
      have e : (fun v : ℝ => s₀ + ((v / 2 : ℝ) : S1)) '' A
          = (fun s => s₀ + s) '' ((fun x : ℝ => (x : S1)) '' ((fun v : ℝ => v / 2) '' A)) := by
        simp only [image_image]
      rw [e]
      refine (Homeomorph.addLeft s₀).isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ ?_)
      have : (fun v : ℝ => v / 2) = Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num) := by
        ext v; simp [div_eq_mul_inv]
      rw [this]; exact (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num)).isOpenMap _ hAo
    obtain ⟨O, hO, hOe⟩ := hf.isOpen_iff.1 h1
    refine ⟨O, hO, ?_⟩
    rw [show (fun v : ℝ => f (s₀ + ((v / 2 : ℝ) : S1))) '' A
      = f '' ((fun v : ℝ => s₀ + ((v / 2 : ℝ) : S1)) '' A) by rw [image_image], ← hOe,
      image_preimage_eq_inter_range]

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1.** -/
theorem tracked_motion_exists {K : Set E3} {κ : ℝ → E3} (hκ : IsCoord K κ)
    (hm : LocallyMovable K (κ 0)) :
    ∃ κ' : ℝ → E3, (κ' = κ ∨ κ' = fun v => κ (-v)) ∧
      ∃ p₀ U H w α β, IsTrackedMotion K κ' p₀ U H w α β := by
  obtain ⟨U₀, H₀, h₀⟩ := hm
  obtain ⟨U, H, h, hne⟩ := h₀.trim
  have h0K : κ 0 ∈ K := hκ.mem (by constructor <;> norm_num)
  -- the track of `κ 0` starts in the coordinate arc
  obtain ⟨O, hO, h0O, hOK⟩ := hκ.nhds (A := Ioo (-(1 / 4)) (1 / 4))
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) isOpen_Ioo (v := 0) (by constructor <;> norm_num)
  have hcl : ∀ t, ContinuousAt (fun z : ℝ × E3 => clamp H z.1 z.2) (t, κ 0) :=
    fun t => clamp_contAt h.isOpen h.cont t h.mem
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), clamp H t (κ 0) ∈ O := by
    have hc : ContinuousAt (fun t => clamp H t (κ 0)) 0 :=
      ContinuousAt.comp (x := (0 : ℝ)) (f := fun t : ℝ => (t, κ 0)) (hcl 0) (by fun_prop)
    refine hc (hO.mem_nhds ?_)
    change clamp H 0 (κ 0) ∈ O
    rw [clamp_eq H ⟨le_rfl, zero_le_one⟩, h.zero _ h.mem]; exact h0O
  obtain ⟨η, hη, hηO⟩ := Metric.eventually_nhds_iff.1 ev1
  set c : ℝ := min 1 (η / 2)
  have hc0 : 0 < c := lt_min one_pos (half_pos hη)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcI : ∀ t ∈ Icc 0 c, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hc1⟩
  have htr : ∀ t ∈ Icc 0 c, H t (κ 0) ∈ κ '' Ioo (-(1 / 4)) (1 / 4) := by
    intro t ht
    have h1 := hηO (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      calc t ≤ c := ht.2
        _ ≤ η / 2 := min_le_right _ _
        _ < η := half_lt_self hη)
    rw [clamp_eq H (hcI t ht)] at h1
    exact hOK _ h1 ((h.inv t (hcI t ht) _ h.mem).2 h0K)
  obtain ⟨w₁, hw₁, hw₁e⟩ := htr c ⟨hc0.le, le_rfl⟩
  have hw₁0 : w₁ ≠ 0 := by
    rintro rfl; exact hne c ⟨hc0, hc1⟩ hw₁e.symm
  -- reduce to `w₁ > 0`
  obtain ⟨κ', hκ'e, hκ', h0', w₁, hw₁, hw₁pos, hw₁e, htr⟩ :
      ∃ κ' : ℝ → E3, (κ' = κ ∨ κ' = fun v => κ (-v)) ∧ IsCoord K κ' ∧ κ' 0 = κ 0 ∧ ∃ w₁,
        w₁ ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∧ 0 < w₁ ∧ κ' w₁ = H c (κ 0) ∧
        ∀ t ∈ Icc 0 c, H t (κ 0) ∈ κ' '' Ioo (-(1 / 4)) (1 / 4) := by
    rcases lt_or_gt_of_ne hw₁0 with hneg | hpos
    · refine ⟨_, Or.inr rfl, hκ.neg, by simp, -w₁, ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩,
        by linarith, by simpa using hw₁e, fun t ht => ?_⟩
      obtain ⟨v, hv, hve⟩ := htr t ht
      exact ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by simpa using hve⟩
    · exact ⟨κ, Or.inl rfl, hκ, rfl, w₁, hw₁, hpos, hw₁e, htr⟩
  refine ⟨κ', hκ'e, ?_⟩
  rw [← h0'] at htr hw₁e h
  have hsubI : Ioo (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hκc : ContinuousAt κ' 0 := hκ'.cont.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  -- nearby points of `K` stay in the coordinate arc during `[0, c]`
  obtain ⟨O₁, hO₁, hO₁e⟩ := hκ'.image_open (Ioo (-1 / 2) (1 / 2))
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) isOpen_Ioo
  have ev2 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 c, clamp H t (κ' v) ∈ O₁ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have c1 : ContinuousAt (fun q : ℝ × ℝ => clamp H q.2 (κ' q.1)) ((0 : ℝ), t) := by
      refine ContinuousAt.comp (x := ((0 : ℝ), t)) (f := fun q : ℝ × ℝ => (q.2, κ' q.1))
        (clamp_contAt h.isOpen h.cont t h.mem) ?_
      exact continuousAt_snd.prodMk (ContinuousAt.comp (x := ((0 : ℝ), t)) hκc continuousAt_fst)
    refine c1 (hO₁.mem_nhds ?_)
    simp only [clamp_eq H (hcI t ht)]
    obtain ⟨v, hv, hve⟩ := htr t ht
    have : κ' v ∈ κ' '' Ioo (-1 / 2) (1 / 2) := ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    rw [hO₁e] at this; rw [← hve]; exact this.1
  obtain ⟨O₂, hO₂, hO₂m, hO₂K⟩ := hκ'.nhds (A := Ioo 0 1) (Ioo_subset_Ioo (by norm_num) le_rfl)
    isOpen_Ioo (v := w₁) ⟨hw₁pos, by linarith [hw₁.2]⟩
  have hcc : c ∈ Icc (0 : ℝ) c := ⟨hc0.le, le_rfl⟩
  have ev3 : ∀ᶠ v in 𝓝 (0 : ℝ), clamp H c (κ' v) ∈ O₂ := by
    have c1 : ContinuousAt (fun v : ℝ => clamp H c (κ' v)) 0 :=
      ContinuousAt.comp (x := (0 : ℝ)) (f := fun v : ℝ => (c, κ' v))
        (clamp_contAt h.isOpen h.cont c h.mem) (continuousAt_const.prodMk hκc)
    refine c1 (hO₂.mem_nhds ?_)
    change clamp H c (κ' 0) ∈ O₂
    rw [clamp_eq H (hcI c hcc), ← hw₁e]; exact hO₂m
  have ev4 : ∀ᶠ v in 𝓝 (0 : ℝ), κ' v ∈ U := hκc (h.isOpen.mem_nhds h.mem)
  obtain ⟨ζ, hζ, hall⟩ := Metric.eventually_nhds_iff.1 (ev2.and (ev3.and ev4))
  set w₀ : ℝ := -(min (ζ / 2) (1 / 4))
  have hw₀neg : w₀ < 0 := neg_lt_zero.2 (lt_min (half_pos hζ) (by norm_num))
  have hw₀I : w₀ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by simp only [w₀]; linarith [min_le_right (ζ / 2) (1 / 4 : ℝ)], by linarith⟩
  obtain ⟨hA, hB, hC⟩ := hall (y := w₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_neg hw₀neg]
    simp only [w₀, neg_neg]
    exact (min_le_left _ _).trans_lt (half_lt_self hζ))
  have hw₀K : κ' w₀ ∈ K := hκ'.mem hw₀I
  have hkf := h.kfam
  -- the rescaled motion and its track
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Icc 0 c := fun t ht =>
    ⟨mul_nonneg hc0.le ht.1, by nlinarith [ht.2]⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, H (c * t) (κ' w₀) ∈ κ' '' Ioo (-1 / 2) (1 / 2) := by
    intro t ht
    have h1 := hA _ (hcm t ht)
    rw [clamp_eq H (hcI _ (hcm t ht))] at h1
    rw [hO₁e]; exact ⟨h1, (h.inv _ (hcI _ (hcm t ht)) _ hC).2 hw₀K⟩
  set g := Function.invFunOn κ' (Ioo (-1) 1)
  have hhalf : Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hgw : ∀ t ∈ Icc (0 : ℝ) 1, g (H (c * t) (κ' w₀)) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      κ' (g (H (c * t) (κ' w₀))) = H (c * t) (κ' w₀) := by
    intro t ht
    obtain ⟨v, hv, hve⟩ := hin t ht
    rw [← hve]; simp only [g]; rw [hκ'.inv_apply (hhalf hv)]; exact ⟨hv, rfl⟩
  have hwc : ContinuousOn (fun t => g (H (c * t) (κ' w₀))) (Icc 0 1) := by
    refine hκ'.inv_cont.comp ((hkf.track_cont hC).comp (by fun_prop)
      fun t ht => hcI _ (hcm t ht)) fun t ht => image_mono hhalf (hin t ht)
  have hg0 : g (H (c * 0) (κ' w₀)) = w₀ := by
    rw [mul_zero, h.zero _ hC]; exact hκ'.inv_apply hw₀I
  have hg1 : 0 < g (H (c * 1) (κ' w₀)) := by
    rw [mul_one]
    rw [clamp_eq H (hcI c hcc)] at hB
    obtain ⟨v, hv, hve⟩ := hO₂K _ hB ((h.inv _ (hcI c hcc) _ hC).2 hw₀K)
    rw [← hve]; simp only [g]
    rw [hκ'.inv_apply ⟨by linarith [hv.1], hv.2⟩]; exact hv.1
  have himg := ContinuousOn.image_Icc (zero_le_one' ℝ) hwc
  set α := sInf ((fun t => g (H (c * t) (κ' w₀))) '' Icc 0 1)
  set β := sSup ((fun t => g (H (c * t) (κ' w₀))) '' Icc 0 1)
  have hm0 : w₀ ∈ Icc α β := himg ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, hg0⟩
  have hm1 : g (H (c * 1) (κ' w₀)) ∈ Icc α β := himg ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨κ' w₀, U, fun t => H (c * t), fun t => g (H (c * t) (κ' w₀)), α, β, hκ',
    ⟨h.isOpen, hC, ?_, fun x hx => by simp only [mul_zero]; exact h.zero x hx,
      fun t ht => h.emb _ (hcI _ (hcm t ht)), fun t ht => h.inv _ (hcI _ (hcm t ht)),
      1, ⟨zero_le_one, le_rfl⟩, ?_⟩,
    hwc, fun t ht => (hgw t ht).1, fun t ht => (hgw t ht).2.symm, himg,
    hm0.1.trans_lt hw₀neg, hg1.trans_le hm1.2⟩
  · exact h.cont.comp (f := fun z : ℝ × E3 => (c * z.1, z.2)) (by fun_prop)
      fun z hz => ⟨hcI _ (hcm _ hz.1), hz.2⟩
  · intro he
    have : g (H (c * 1) (κ' w₀)) = w₀ := by
      simp only [g]; rw [he]; exact hκ'.inv_apply hw₀I
    linarith

/-! ### Lemma 3.5 -/

/-- Choosing the times of a clean step (Figure 3 of the paper). -/
theorem clean_times {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) {v₀ v₁ : ℝ} (h0 : w s = v₀) (h1 : w s' = v₁)
    (hlt : v₀ < v₁) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, w t₀ = v₀ ∧ w t₁ = v₁ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, w (t₀ + τ * (t₁ - t₀)) ∈ Icc v₀ v₁ := by
  set g : ℝ → ℝ := fun τ => w (s + τ * (s' - s))
  have hg : ContinuousOn g (Icc 0 1) := hw.comp (by fun_prop) fun τ hτ => conv_mem hs hs' hτ
  have hg0 : g 0 = v₀ := by simp [g, h0]
  have hg1 : g 1 = v₁ := by simp [g, h1]
  -- first time at `v₁`
  have hC1 : IsCompact (Icc (0 : ℝ) 1 ∩ g ⁻¹' {v₁}) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨τ₁, ⟨hτ₁, hgτ₁⟩, hmin⟩ := hC1.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩
  have hsub1 : Icc 0 τ₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ₁.2
  -- last earlier time at `v₀`
  have hC0 : IsCompact (Icc 0 τ₁ ∩ g ⁻¹' {v₀}) :=
    isCompact_Icc.of_isClosed_subset ((hg.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨τ₀, ⟨hτ₀, hgτ₀⟩, hmax⟩ := hC0.exists_isGreatest ⟨0, ⟨le_rfl, hτ₁.1⟩, hg0⟩
  simp only [mem_preimage, mem_singleton_iff] at hgτ₀ hgτ₁
  have key : ∀ τ ∈ Icc τ₀ τ₁, g τ ∈ Icc v₀ v₁ := by
    intro τ hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ₀.1.trans hτ.1, hτ.2.trans hτ₁.2⟩
    constructor
    · by_contra hlt'
      push_neg at hlt'
      have hivt := intermediate_value_Icc hτ.2 (hg.mono (Icc_subset_Icc hτI.1 hτ₁.2))
      obtain ⟨τ', hτ', hgτ'⟩ := hivt ⟨hlt'.le, by rw [hgτ₁]; exact hlt.le⟩
      have h2 : τ' ≤ τ₀ := hmax ⟨⟨hτI.1.trans hτ'.1, hτ'.2⟩, hgτ'⟩
      have h3 : τ = τ₀ := le_antisymm (hτ'.1.trans h2) hτ.1
      rw [h3, hgτ₀] at hlt'; exact lt_irrefl _ hlt'
    · by_contra hlt'
      push_neg at hlt'
      have hivt := intermediate_value_Icc hτI.1 (hg.mono (Icc_subset_Icc le_rfl hτI.2))
      obtain ⟨τ', hτ', hgτ'⟩ := hivt ⟨by rw [hg0]; exact hlt.le, hlt'.le⟩
      have h2 : τ₁ ≤ τ' := hmin ⟨⟨hτ'.1, hτ'.2.trans hτI.2⟩, hgτ'⟩
      have h3 : τ = τ₁ := le_antisymm hτ.2 (h2.trans hτ'.2)
      rw [h3, hgτ₁] at hlt'; exact lt_irrefl _ hlt'
  refine ⟨s + τ₀ * (s' - s), conv_mem hs hs' (hsub1 hτ₀), s + τ₁ * (s' - s), conv_mem hs hs' hτ₁,
    hgτ₀, hgτ₁, fun τ hτ => ?_⟩
  have h4 := key (τ₀ + τ * (τ₁ - τ₀)) ⟨by nlinarith [hτ.1, hτ₀.2], by nlinarith [hτ.2, hτ₀.2]⟩
  have e : s + τ₀ * (s' - s) + τ * (s + τ₁ * (s' - s) - (s + τ₀ * (s' - s)))
      = s + (τ₀ + τ * (τ₁ - τ₀)) * (s' - s) := by ring
  rw [e]; exact h4

/-- **Lemma 3.2** for a tracked motion. -/
theorem IsTrackedMotion.transport {K : Set E3} {κ p₀ U H w α β}
    (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ball (κ (w t)) r' ⊆ H t '' U ∧
      ∀ y ∈ U, H t y ∈ ball (κ (w t)) r' → H s y ∈ ball (κ (w s)) r := by
  obtain ⟨r', hr', hh⟩ := fam_transport h.motion.isOpen h.motion.cont h.motion.emb h.motion.mem hr
  refine ⟨r', hr', fun s hs t ht => ?_⟩
  have := hh s hs t ht
  rwa [h.track s hs, h.track t ht] at this

/-- **Lemma 3.5.** -/
theorem IsTrackedMotion.clean_step {K : Set E3} {κ p₀ U H w α β}
    (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ →
      ∃ Ua G u, IsCleanStep K κ v₀ v₁ Ua G u ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        ball (κ (u τ)) r' ⊆ G τ '' Ua ∧
          ∀ y ∈ Ua, G τ y ∈ ball (κ (u τ)) r' → y ∈ ball (κ v₀) r := by
  obtain ⟨r', hr', hh⟩ := h.transport hr
  refine ⟨r', hr', fun v₀ hv₀ v₁ hv₁ hlt => ?_⟩
  rw [← h.image] at hv₀ hv₁
  obtain ⟨s, hs, hsv⟩ := hv₀
  obtain ⟨s', hs', hsv'⟩ := hv₁
  obtain ⟨t₀, ht₀, t₁, ht₁, e0, e1, hbt⟩ := clean_times h.cont hs hs' hsv hsv' hlt
  have hk := h.motion.kfam
  have hp : κ v₀ = H t₀ p₀ := by rw [h.track t₀ ht₀, e0]
  have hG := hk.restart_kfam ht₀ ht₁
  refine ⟨H t₀ '' U, restart U H t₀ t₁, fun τ => w (t₀ + τ * (t₁ - t₀)),
    ⟨hlt, hG.isOpen, hp ▸ ⟨p₀, h.motion.mem, rfl⟩, hG.cont, hk.restart_zero ht₀ t₁, hG.emb, hG.inv,
      h.cont.comp (by fun_prop) fun τ hτ => conv_mem ht₀ ht₁ hτ, hbt, fun τ hτ => ?_, ?_, ?_⟩,
    fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [hp, hk.restart_apply ht₀ t₁ τ h.motion.mem, h.track _ (conv_mem ht₀ ht₁ hτ)]
  · simp [e0]
  · simp [e1]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (hh t₀ ht₀ _ (conv_mem ht₀ ht₁ hτ)).1 hx
    exact ⟨H t₀ y, ⟨y, hy, rfl⟩, hk.restart_apply ht₀ t₁ τ hy⟩
  · rintro _ ⟨y, hy, rfl⟩ hx
    rw [hk.restart_apply ht₀ t₁ τ hy] at hx
    have := (hh t₀ ht₀ _ (conv_mem ht₀ ht₁ hτ)).2 y hy hx
    rwa [e0] at this

end BingProblem
