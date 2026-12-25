module

public import BingProblem.CleanStep

/-!
# Section 4.1: orientation, and the change of coordinate that makes the gluing map a translation
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- **§4.1, orientation.** The family itself is the homotopy that shows that `G τ` has local degree
one. -/
theorem IsCleanStep.orientation {K : Set E3} {κ v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ua, OrientationPreservingAt (G τ) y := by
  intro τ hτ y hy
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hy)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t * τ ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht.1 hτ.1, by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
  have hs : ∀ z ∈ sphere (0 : E3) r, y + z ∈ Ua := fun z hz => hsub (by
    simpa [mem_closedBall, dist_eq_norm] using (mem_sphere_zero_iff_norm.1 hz).le)
  refine ⟨r, hr, (contOn_of_emb (h.emb τ hτ)).mono hsub,
    (injOn_of_emb (h.emb τ hτ)).mono hsub,
    fun q => G (q.1 * τ) (y + q.2) - G (q.1 * τ) y, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.sub ?_ ?_
    · exact h.cont.comp (f := fun q : ℝ × E3 => (q.1 * τ, y + q.2)) (by fun_prop)
        fun q hq => ⟨hm _ hq.1, hs _ hq.2⟩
    · exact h.cont.comp (f := fun q : ℝ × E3 => (q.1 * τ, y)) (by fun_prop)
        fun q hq => ⟨hm _ hq.1, hy⟩
  · intro t ht z hz he
    have := injOn_of_emb (h.emb _ (hm t ht)) (hs z hz) hy (sub_eq_zero.1 he)
    have hz0 : z = 0 := by simpa using this
    rw [hz0] at hz; simp at hz; exact hr.ne hz
  · intro z hz; simp only [zero_mul]; rw [h.zero _ (hs z hz), h.zero _ hy]; simp
  · intro z hz; simp

/-! ### Gluing monotone functions -/

theorem glue_mono {f g : ℝ → ℝ} {a : ℝ} {P Q : Set ℝ} (hP : P ⊆ Iic a) (hQ : Q ⊆ Ici a)
    (haP : a ∈ P) (haQ : a ∈ Q) (hfg : f a = g a) (hf : StrictMonoOn f P) (hg : StrictMonoOn g Q) :
    StrictMonoOn (fun v => if v ≤ a then f v else g v) (P ∪ Q) := by
  have mP : ∀ x ∈ P ∪ Q, x ≤ a → x ∈ P := by
    rintro x (hx | hx) hxa
    · exact hx
    · have : x = a := le_antisymm hxa (hQ hx)
      exact this ▸ haP
  have mQ : ∀ x ∈ P ∪ Q, ¬ x ≤ a → x ∈ Q := by
    rintro x (hx | hx) hxa
    · exact absurd (hP hx) hxa
    · exact hx
  intro x hx y hy hxy
  by_cases h1 : y ≤ a
  · have h2 : x ≤ a := hxy.le.trans h1
    simp only [h1, h2, if_true]; exact hf (mP x hx h2) (mP y hy h1) hxy
  · by_cases h2 : x ≤ a
    · simp only [h1, h2, if_true, if_false]
      calc f x ≤ f a := hf.monotoneOn (mP x hx h2) haP h2
        _ = g a := hfg
        _ < g y := hg haQ (mQ y hy h1) (not_le.1 h1)
    · simp only [h1, h2, if_false]; exact hg (mQ x hx h2) (mQ y hy h1) hxy

theorem glue_cont {f g : ℝ → ℝ} {a : ℝ} {P Q : Set ℝ} (hP : P ⊆ Iic a) (hQ : Q ⊆ Ici a)
    (haP : a ∈ P) (haQ : a ∈ Q) (hfg : f a = g a) (hf : ContinuousOn f P)
    (hg : ContinuousOn g Q) :
    ContinuousOn (fun v => if v ≤ a then f v else g v) (P ∪ Q) := by
  have h1 : ContinuousOn (fun v => if v ≤ a then f v else g v) P :=
    hf.congr fun x hx => if_pos (hP hx)
  have h2 : ContinuousOn (fun v => if v ≤ a then f v else g v) Q := by
    refine hg.congr fun x hx => ?_
    by_cases hxa : x ≤ a
    · have : x = a := le_antisymm hxa (hQ hx)
      subst this; simp [hfg]
    · simp [hxa]
  intro x hx
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hxP : x ∈ P
    · exact h1 x hxP
    · have hxQ : x ∈ Q := hx.resolve_left hxP
      refine continuousWithinAt_of_notMem_closure fun hcl => hxP ?_
      have h3 : x = a := le_antisymm (closure_minimal hP isClosed_Iic hcl) (hQ hxQ)
      exact h3 ▸ haP
  · by_cases hxQ : x ∈ Q
    · exact h2 x hxQ
    · have hxP : x ∈ P := hx.resolve_right hxQ
      refine continuousWithinAt_of_notMem_closure fun hcl => hxQ ?_
      have h3 : x = a := le_antisymm (hP hxP) (closure_minimal hQ isClosed_Ici hcl)
      exact h3 ▸ haQ

/-- The affine function with `x ↦ y`, `x' ↦ y'`. -/
def aff (x y x' y' v : ℝ) : ℝ := y + (v - x) * ((y' - y) / (x' - x))

theorem aff_left (x y x' y' : ℝ) : aff x y x' y' x = y := by simp [aff]

theorem aff_right {x x' : ℝ} (h : x < x') (y y' : ℝ) : aff x y x' y' x' = y' := by
  have : x' - x ≠ 0 := (sub_pos.2 h).ne'
  unfold aff; field_simp; ring

theorem aff_mono {x y x' y' : ℝ} (h : x < x') (hy : y < y') : StrictMono (aff x y x' y') := by
  intro v w hvw
  have : 0 < (y' - y) / (x' - x) := div_pos (sub_pos.2 hy) (sub_pos.2 h)
  unfold aff; nlinarith

theorem aff_cont (x y x' y' : ℝ) : Continuous (aff x y x' y') := by unfold aff; fun_prop

/-- The change of parameter of §4.1: an increasing function of `(-1, 1)` onto its image that is the
identity up to `v₀ + δ` and `v ↦ η (v - L)` on `[v₁ - δ, v₁ + δ]`. -/
theorem reparam_exists {v₀ v₁ δ : ℝ} {η : ℝ → ℝ} (hδ : 0 < δ) (h0 : -1 < v₀ - δ)
    (h01 : v₀ + δ < v₁ - δ) (h1 : v₁ + δ < 1) (hη : StrictMonoOn η (Icc (v₀ - δ) (v₀ + δ)))
    (hηc : ContinuousOn η (Icc (v₀ - δ) (v₀ + δ))) (hη0 : v₀ + δ < η (v₀ - δ))
    (hη1 : η (v₀ + δ) < 1) :
    ∃ ϖ : ℝ → ℝ, StrictMonoOn ϖ (Ioo (-1) 1) ∧ ContinuousOn ϖ (Ioo (-1) 1) ∧
      MapsTo ϖ (Ioo (-1) 1) (Ioo (-1) 1) ∧ (∀ v ≤ v₀ + δ, ϖ v = v) ∧
      ∀ v ∈ Ioc (v₁ - δ) (v₁ + δ), ϖ v = η (v - (v₁ - v₀)) := by
  set L := v₁ - v₀
  have em : MapsTo (fun v => v - L) (Icc (v₁ - δ) (v₁ + δ)) (Icc (v₀ - δ) (v₀ + δ)) := fun v hv =>
    ⟨by simp only [L]; linarith [hv.1], by simp only [L]; linarith [hv.2]⟩
  have e1 : v₁ - δ - L = v₀ - δ := by simp only [L]; ring
  have e2 : v₁ + δ - L = v₀ + δ := by simp only [L]; ring
  have hηη : η (v₀ - δ) < η (v₀ + δ) :=
    hη ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- the last two pieces
  set T₃ : ℝ → ℝ := fun v => if v ≤ v₁ + δ then η (v - L) else aff (v₁ + δ) (η (v₀ + δ)) 1 1 v
  have m3 : StrictMonoOn T₃ (Icc (v₁ - δ) (v₁ + δ) ∪ Ici (v₁ + δ)) := by
    refine glue_mono Icc_subset_Iic_self Subset.rfl ⟨by linarith, le_rfl⟩ self_mem_Ici ?_ ?_ ?_
    · rw [aff_left, e2]
    · exact fun x hx y hy hxy => hη (em hx) (em hy) (by linarith)
    · exact (aff_mono h1 hη1).strictMonoOn _
  have c3 : ContinuousOn T₃ (Icc (v₁ - δ) (v₁ + δ) ∪ Ici (v₁ + δ)) := by
    refine glue_cont Icc_subset_Iic_self Subset.rfl ⟨by linarith, le_rfl⟩ self_mem_Ici ?_ ?_ ?_
    · rw [aff_left, e2]
    · exact hηc.comp (by fun_prop) em
    · exact (aff_cont _ _ _ _).continuousOn
  have s3 : Icc (v₁ - δ) (v₁ + δ) ∪ Ici (v₁ + δ) = Ici (v₁ - δ) :=
    Icc_union_Ici_eq_Ici (by linarith)
  rw [s3] at m3 c3
  have t3 : T₃ (v₁ - δ) = η (v₀ - δ) := by
    simp only [T₃]; rw [if_pos (by linarith), e1]
  set T₂ : ℝ → ℝ := fun v => if v ≤ v₁ - δ then aff (v₀ + δ) (v₀ + δ) (v₁ - δ) (η (v₀ - δ)) v
    else T₃ v
  have s2 : Icc (v₀ + δ) (v₁ - δ) ∪ Ici (v₁ - δ) = Ici (v₀ + δ) := Icc_union_Ici_eq_Ici h01.le
  have m2 : StrictMonoOn T₂ (Ici (v₀ + δ)) := by
    rw [← s2]
    exact glue_mono Icc_subset_Iic_self Subset.rfl ⟨h01.le, le_rfl⟩ self_mem_Ici
      (by rw [aff_right h01, t3]) ((aff_mono h01 hη0).strictMonoOn _) m3
  have c2 : ContinuousOn T₂ (Ici (v₀ + δ)) := by
    rw [← s2]
    exact glue_cont Icc_subset_Iic_self Subset.rfl ⟨h01.le, le_rfl⟩ self_mem_Ici
      (by rw [aff_right h01, t3]) (aff_cont _ _ _ _).continuousOn c3
  have t2 : T₂ (v₀ + δ) = v₀ + δ := by
    simp only [T₂]; rw [if_pos h01.le, aff_left]
  set T : ℝ → ℝ := fun v => if v ≤ v₀ + δ then v else T₂ v
  have s1 : Iic (v₀ + δ) ∪ Ici (v₀ + δ) = univ := Iic_union_Ici
  have m1 : StrictMonoOn T univ := by
    rw [← s1]
    exact glue_mono Subset.rfl Subset.rfl self_mem_Iic self_mem_Ici t2.symm
      (strictMono_id.strictMonoOn _) m2
  have c1 : ContinuousOn T univ := by
    rw [← s1]
    exact glue_cont Subset.rfl Subset.rfl self_mem_Iic self_mem_Ici t2.symm
      continuous_id.continuousOn c2
  have hT1 : T 1 = 1 := by
    simp only [T, T₂, T₃]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), aff_right h1]
  have hTm1 : T (-1) = -1 := by simp only [T]; rw [if_pos (by linarith)]
  refine ⟨T, m1.mono (subset_univ _), c1.mono (subset_univ _), fun v hv => ⟨?_, ?_⟩,
    fun v hv => if_pos hv, fun v hv => ?_⟩
  · rw [← hTm1]; exact m1 (mem_univ _) (mem_univ _) hv.1
  · rw [← hT1]; exact m1 (mem_univ _) (mem_univ _) hv.2
  · simp only [T, T₂, T₃]
    rw [if_neg (by linarith [hv.1]), if_neg (by linarith [hv.1]), if_pos hv.2]

/-- A coordinate composed with an increasing change of parameter is a coordinate. -/
theorem IsCoord.reparam {K : Set E3} {κ : ℝ → E3} (h : IsCoord K κ) {ϖ : ℝ → ℝ}
    (hm : StrictMonoOn ϖ (Ioo (-1) 1)) (hc : ContinuousOn ϖ (Ioo (-1) 1))
    (ht : MapsTo ϖ (Ioo (-1) 1) (Ioo (-1) 1)) : IsCoord K (κ ∘ ϖ) where
  cont := h.cont.comp hc ht
  inj := h.inj.comp hm.injOn ht
  image_open := by
    intro A hA hAo
    rw [image_comp]
    refine h.image_open _ (by rintro _ ⟨v, hv, rfl⟩; exact ht (hA hv)) ?_
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hAo.mem_nhds hv)
    rw [Real.closedBall_eq_Icc] at hεA
    have hl : v - ε ∈ A := hεA ⟨le_rfl, by linarith⟩
    have hr : v + ε ∈ A := hεA ⟨by linarith, le_rfl⟩
    refine mem_of_superset (Icc_mem_nhds (hm (hA hl) (hA hv) (by linarith))
      (hm (hA hv) (hA hr) (by linarith))) ?_
    exact (intermediate_value_Icc (by linarith) (hc.mono (hεA.trans hA))).trans (image_mono hεA)

/-- **§4.1, equation (translate).** -/
theorem IsCleanStep.translate {K : Set E3} {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) :
    ∃ (κ' : ℝ → E3) (u' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ IsCoord K κ' ∧ κ' v₀ = κ v₀ ∧ κ' v₁ = κ v₁ ∧
      κ' '' Icc v₀ v₁ = κ '' Icc v₀ v₁ ∧ IsCleanStep K κ' v₀ v₁ Ua G u' ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, κ' (u' τ) = κ (u τ)) ∧
      ∀ v, |v - v₀| < δ → κ v = κ' v ∧ κ v ∈ Ua ∧ G 1 (κ' v) = κ' (v + (v₁ - v₀)) := by
  have hlt := h.lt
  have hv₀ : v₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hv₁ : v₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hIcc : Icc v₀ v₁ ⊆ Ioo (-1 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hκc : ContinuousAt κ v₀ := hκ.cont.continuousAt (isOpen_Ioo.mem_nhds hv₀)
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the family stays in the coordinate arc near `v₀`
  obtain ⟨O, hO, hOe⟩ := hκ.image_open _ Subset.rfl isOpen_Ioo
  have ev1 : ∀ᶠ v in 𝓝 v₀, ∀ τ ∈ Icc (0 : ℝ) 1, clamp G τ (κ v) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    have c1 : ContinuousAt (fun q : ℝ × ℝ => clamp G q.2 (κ q.1)) (v₀, τ) := by
      refine ContinuousAt.comp (x := (v₀, τ)) (f := fun q : ℝ × ℝ => (q.2, κ q.1))
        (clamp_contAt h.isOpen h.cont τ h.mem) ?_
      exact continuousAt_snd.prodMk (ContinuousAt.comp (x := (v₀, τ)) hκc continuousAt_fst)
    refine c1 (hO.mem_nhds ?_)
    simp only [clamp_eq G hτ, h.track τ hτ]
    have : κ (u τ) ∈ κ '' Ioo (-1) 1 := ⟨_, hIcc (h.u_mem τ hτ), rfl⟩
    rw [hOe] at this; exact this.1
  have ev2 : ∀ᶠ v in 𝓝 v₀, κ v ∈ Ua := hκc (h.isOpen.mem_nhds h.mem)
  have ev3 : ∀ᶠ v in 𝓝 v₀, v ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds hv₀
  obtain ⟨δ₁, hδ₁, hall⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ev1.and (ev2.and ev3))
  rw [Real.closedBall_eq_Icc] at hall
  set g := Function.invFunOn κ (Ioo (-1) 1)
  have hfm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (v₀ - δ₁) (v₀ + δ₁),
      G τ (κ v) ∈ κ '' Ioo (-1) 1 := by
    intro τ hτ v hv
    obtain ⟨a1, a2, a3⟩ := hall hv
    have := a1 τ hτ
    rw [clamp_eq G hτ] at this
    rw [hOe]; exact ⟨this, (h.inv τ hτ _ a2).2 (hκ.mem a3)⟩
  have hgm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (v₀ - δ₁) (v₀ + δ₁),
      g (G τ (κ v)) ∈ Ioo (-1 : ℝ) 1 ∧ κ (g (G τ (κ v))) = G τ (κ v) := by
    intro τ hτ v hv
    obtain ⟨w, hw, he⟩ := hfm τ hτ v hv
    rw [← he]; simp only [g]; rw [hκ.inv_apply hw]; exact ⟨hw, rfl⟩
  set η : ℝ → ℝ := fun v => g (G 1 (κ v))
  -- monotonicity
  have hmono : StrictMonoOn η (Icc (v₀ - δ₁) (v₀ + δ₁)) := by
    intro x hx y hy hxy
    have hφ : ContinuousOn (fun τ => g (G τ (κ y)) - g (G τ (κ x))) (Icc 0 1) := by
      refine ContinuousOn.sub ?_ ?_
      · exact hκ.inv_cont.comp (h.cont.comp (f := fun τ : ℝ => (τ, κ y)) (by fun_prop)
          fun τ hτ => ⟨hτ, (hall hy).2.1⟩) fun τ hτ => hfm τ hτ y hy
      · exact hκ.inv_cont.comp (h.cont.comp (f := fun τ : ℝ => (τ, κ x)) (by fun_prop)
          fun τ hτ => ⟨hτ, (hall hx).2.1⟩) fun τ hτ => hfm τ hτ x hx
    have hne : ∀ τ ∈ Icc (0 : ℝ) 1, g (G τ (κ y)) - g (G τ (κ x)) ≠ 0 := by
      intro τ hτ he
      have e1 : κ (g (G τ (κ y))) = κ (g (G τ (κ x))) := by rw [sub_eq_zero.1 he]
      rw [(hgm τ hτ y hy).2, (hgm τ hτ x hx).2] at e1
      have e2 := injOn_of_emb (h.emb τ hτ) (hall hy).2.1 (hall hx).2.1 e1
      exact hxy.ne' (hκ.inj (hall hy).2.2 (hall hx).2.2 e2)
    have h00 : 0 < g (G 0 (κ y)) - g (G 0 (κ x)) := by
      rw [h.zero _ (hall hy).2.1, h.zero _ (hall hx).2.1]; simp only [g]
      rw [hκ.inv_apply (hall hy).2.2, hκ.inv_apply (hall hx).2.2]; linarith
    by_contra hle
    have hle' : g (G 1 (κ y)) - g (G 1 (κ x)) ≤ 0 := by
      simp only [η] at hle; linarith [not_lt.1 hle]
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hφ ⟨hle', h00.le⟩
    exact hne τ hτ hτe
  have hηc : ContinuousOn η (Icc (v₀ - δ₁) (v₀ + δ₁)) := by
    refine hκ.inv_cont.comp ?_ fun v hv => hfm 1 o1 v hv
    exact (contOn_of_emb (h.emb 1 o1)).comp (hκ.cont.mono fun v hv => (hall hv).2.2)
      fun v hv => (hall hv).2.1
  have hη₀ : η v₀ = v₁ := by
    simp only [η, g]; rw [h.track 1 o1, h.u_one, hκ.inv_apply hv₁]
  -- shrink `δ`
  have hηat : ContinuousAt η v₀ :=
    hηc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have ev4 : ∀ᶠ v in 𝓝 v₀, (v₀ + v₁) / 2 < η v :=
    hηat.eventually (lt_mem_nhds (by rw [hη₀]; linarith))
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ev4
  rw [Real.closedBall_eq_Icc] at hδ₂'
  set δ := min (min δ₁ δ₂) (min ((v₁ - v₀) / 4) (1 / 4))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by norm_num))
  have hδa : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ (v₁ - v₀) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (v₀ - δ) (v₀ + δ) ⊆ Icc (v₀ - δ₁) (v₀ + δ₁) :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨ϖ, wm, wc, wt, w1, w2⟩ := reparam_exists (η := η) (v₀ := v₀) (v₁ := v₁) hδ (by linarith)
    (by linarith) (by linarith) (hmono.mono hsub) (hηc.mono hsub)
    (by
      have : (v₀ + v₁) / 2 < η (v₀ - δ) := hδ₂' ⟨by linarith, by linarith⟩
      linarith)
    ((hgm 1 o1 _ (hsub ⟨by linarith, le_rfl⟩)).1.2)
  have hκ' := hκ.reparam wm wc wt
  have hw0 : ϖ v₀ = v₀ := w1 _ (by linarith)
  have hw1 : ϖ v₁ = v₁ := by
    rw [w2 v₁ ⟨by linarith, by linarith⟩, sub_sub_cancel, hη₀]
  have himg : ϖ '' Icc v₀ v₁ = Icc v₀ v₁ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      constructor
      · rw [← hw0]; exact wm.monotoneOn hv₀ (hIcc hv) hv.1
      · rw [← hw1]; exact wm.monotoneOn (hIcc hv) hv₁ hv.2
    · have := intermediate_value_Icc hlt.le (wc.mono hIcc)
      rwa [hw0, hw1] at this
  have harc : (κ ∘ ϖ) '' Icc v₀ v₁ = κ '' Icc v₀ v₁ := by rw [image_comp, himg]
  set g' := Function.invFunOn (κ ∘ ϖ) (Ioo (-1) 1)
  have hu' : ∀ τ ∈ Icc (0 : ℝ) 1, g' (κ (u τ)) ∈ Icc v₀ v₁ ∧ (κ ∘ ϖ) (g' (κ (u τ))) = κ (u τ) := by
    intro τ hτ
    have : κ (u τ) ∈ (κ ∘ ϖ) '' Icc v₀ v₁ := harc ▸ ⟨_, h.u_mem τ hτ, rfl⟩
    obtain ⟨v, hv, he⟩ := this
    rw [← he]; simp only [g']; rw [hκ'.inv_apply (hIcc hv)]; exact ⟨hv, rfl⟩
  refine ⟨κ ∘ ϖ, fun τ => g' (κ (u τ)), δ, hδ, hκ', by simp [hw0], by simp [hw1], harc,
    ⟨hlt, h.isOpen, by simpa [hw0] using h.mem, h.cont, h.zero, h.emb, h.inv, ?_,
      fun τ hτ => (hu' τ hτ).1, fun τ hτ => ?_, ?_, ?_⟩, fun τ hτ => (hu' τ hτ).2, ?_⟩
  · refine hκ'.inv_cont.comp (hκ.cont.comp h.u_cont fun τ hτ => hIcc (h.u_mem τ hτ)) fun τ hτ => ?_
    exact ⟨_, hIcc (hu' τ hτ).1, (hu' τ hτ).2⟩
  · rw [(hu' τ hτ).2, ← h.track τ hτ]; simp [hw0]
  · have : κ (u 0) = (κ ∘ ϖ) v₀ := by simp [h.u_zero, hw0]
    simp only [g']; rw [this, hκ'.inv_apply hv₀]
  · have : κ (u 1) = (κ ∘ ϖ) v₁ := by simp [h.u_one, hw1]
    simp only [g']; rw [this, hκ'.inv_apply hv₁]
  · intro v hv
    rw [abs_lt] at hv
    have hvI : v ∈ Icc (v₀ - δ₁) (v₀ + δ₁) := hsub ⟨by linarith, by linarith⟩
    have e1 : ϖ v = v := w1 v (by linarith)
    refine ⟨by simp [e1], (hall hvI).2.1, ?_⟩
    have e2 : ϖ (v + (v₁ - v₀)) = η v := by
      rw [w2 _ ⟨by linarith, by linarith⟩, add_sub_cancel_right]
    simp only [Function.comp, e1, e2]
    exact ((hgm 1 o1 v hvI).2).symm

end BingProblem
