module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import BingProblem.Brouwer
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Invariance of domain

Proved here (no outside theorem) from the no-retraction theorem, by the argument of W. Kulpa. -/

public section

open Set Topology Filter Metric MeasureTheory

noncomputable section

namespace BingProblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map on the closed unit ball that moves no point by more than `1` has a zero. -/
theorem exists_zero_of_close {ψ : E → E} (hψ : ContinuousOn ψ (closedBall 0 1))
    (h : ∀ z ∈ closedBall (0 : E) 1, ‖z - ψ z‖ ≤ 1) : ∃ z ∈ closedBall (0 : E) 1, ψ z = 0 := by
  by_contra! h0
  let w : E → E := fun z => (max ‖z‖ (1 / 2))⁻¹ • z
  have hpos : ∀ z : E, 0 < max ‖z‖ (1 / 2) := fun z => lt_max_of_lt_right (by norm_num)
  have hwc : Continuous w :=
    ((continuous_norm.max continuous_const).inv₀ fun z => (hpos z).ne').smul continuous_id
  have hwn : ∀ z, ‖w z‖ = ‖z‖ / max ‖z‖ (1 / 2) := fun z => by
    simp only [w]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le]; field_simp
  have hwB : ∀ z, w z ∈ closedBall (0 : E) 1 := fun z => by
    rw [mem_closedBall_zero_iff, hwn, div_le_one (hpos z)]; exact le_max_left _ _
  let c : E → ℝ := fun z => min 1 (2 - 2 * ‖z‖)
  have hcc : Continuous c := by fun_prop
  refine no_extension (r := fun z => c z • ψ (w z) + (1 - c z) • w z) ?_ (fun z hz h1 => ?_)
    fun z hz => ?_
  · have h1 : Continuous fun z => ψ (w z) := hψ.comp_continuous hwc hwB
    exact ((hcc.smul h1).add ((continuous_const.sub hcc).smul hwc)).continuousOn
  · rw [mem_closedBall_zero_iff] at hz
    rcases le_total 1 (2 - 2 * ‖z‖) with h2 | h2
    · have : c z = 1 := min_eq_left h2
      simp only [this, one_smul, sub_self, zero_smul, add_zero] at h1
      exact h0 _ (hwB z) h1
    · have h3 : c z = 2 - 2 * ‖z‖ := min_eq_right h2
      have h4 : ‖w z‖ = 1 := by
        rw [hwn, max_eq_left (by linarith), div_self (by linarith : 0 < ‖z‖).ne']
      have h5 : 0 ≤ c z := by rw [h3]; linarith
      have h5' : c z ≤ 1 := min_le_left _ _
      rcases h5.eq_or_lt with h6 | h6
      · rw [← h6] at h1
        have : w z = 0 := by simpa using h1
        rw [this] at h4; simp at h4
      · rcases h5'.eq_or_lt with h7 | h7
        · rw [h7] at h1
          exact h0 _ (hwB z) (by simpa using h1)
        have h8 : w z - ψ (w z) = (c z)⁻¹ • w z := by
          have h9 : c z • ψ (w z) = -((1 - c z) • w z) := eq_neg_of_add_eq_zero_left h1
          have h10 : ψ (w z) = (c z)⁻¹ • (c z • ψ (w z)) := by
            rw [smul_smul, inv_mul_cancel₀ h6.ne', one_smul]
          rw [h10, h9, smul_neg, smul_smul, sub_neg_eq_add, mul_sub, mul_one, inv_mul_cancel₀ h6.ne']
          module
        have h9 := h _ (hwB z)
        rw [h8, norm_smul, h4, mul_one, norm_inv, Real.norm_of_nonneg h6.le] at h9
        exact absurd ((inv_le_one₀ h6).1 h9) (not_le.2 h7)
  · have h1 : c z = 0 := by simp [c, hz]
    have h2 : w z = z := by simp only [w, hz]; norm_num
    simp only [h1, h2]; simp

/-- Invariance of domain at the centre of a ball. -/
theorem image_mem_nhds_zero {g : E → E} (hg : ContinuousOn g (closedBall 0 1))
    (hi : InjOn g (closedBall 0 1)) (h0 : g 0 = 0) : g '' closedBall 0 1 ∈ 𝓝 (0 : E) := by
  borelize E
  by_contra hn
  set B := closedBall (0 : E) 1
  set A := g '' B
  have hBc : IsCompact B := isCompact_closedBall _ _
  have h0B : (0 : E) ∈ B := by simp [B]
  have hA : IsCompact A := hBc.image_of_continuousOn hg
  -- the inverse map, extended
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  let g' : B → E := fun z => g z
  have hg'e : IsClosedEmbedding g' := (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding
    fun z z' h => Subtype.ext (hi z.2 z'.2 h)
  haveI : TietzeExtension E := RCLike.instTietzeExtensionTVS (𝕜 := ℝ)
  obtain ⟨G, hG⟩ := (⟨fun z : B => (z : E), continuous_subtype_val⟩ : C(B, E)).exists_extension' hg'e
  have hGg : ∀ z ∈ B, G (g z) = z := fun z hz => congrFun hG ⟨z, hz⟩
  have hG0 : G 0 = 0 := by have := hGg 0 h0B; rwa [h0] at this
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, ∀ y, ‖y‖ < 3 * δ → ‖G y‖ < 1 / 10 := by
    have h1 : ContinuousAt G 0 := G.continuous.continuousAt
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (1 / 10) (by norm_num)
    refine ⟨δ / 3, by positivity, fun y hy => ?_⟩
    have := h2 (x := y) (by rw [dist_zero_right]; linarith)
    rwa [hG0, dist_zero_right] at this
  -- a point off `A` near `0`
  obtain ⟨c, hcA, hcδ⟩ : ∃ c, c ∉ A ∧ ‖c‖ < δ := by
    by_contra! h
    refine hn (mem_of_superset (ball_mem_nhds 0 hδ) fun y hy => ?_)
    by_contra hyA
    exact absurd (h y hyA) (not_le.2 (mem_ball_zero_iff.1 hy))
  let S₁ : Set E := A ∩ {y | δ ≤ ‖y - c‖}
  have hS₁ : IsCompact S₁ := hA.inter_right (isClosed_le continuous_const (by fun_prop))
  have hGS : ∀ y ∈ S₁, G y ≠ 0 := by
    rintro _ ⟨⟨z, hz, rfl⟩, hy⟩ h
    rw [hGg z hz] at h; subst h
    rw [mem_setOf_eq, h0, zero_sub, norm_neg] at hy; linarith
  obtain ⟨m, hm, hmG⟩ : ∃ m > 0, ∀ y ∈ S₁, m ≤ ‖G y‖ := by
    rcases S₁.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hS₁.exists_isMinOn hne G.continuous.norm.continuousOn
      exact ⟨_, norm_pos_iff.2 (hGS y₀ hy₀), fun y hy => hmin hy⟩
  set η := min m (1 / 10) / 2
  have hη : 0 < η := by positivity
  have hηm : 2 * η ≤ m := by simp only [η]; linarith [min_le_left m (1 / 10)]
  have hη1 : 2 * η ≤ 1 / 10 := by simp only [η]; linarith [min_le_right m (1 / 10 : ℝ)]
  obtain ⟨P, hP, hPG, -⟩ := G.continuous.exists_contDiff_approx 1 (ε := fun _ => η) continuous_const
    fun _ => hη
  -- shift `P` so that it has no zero on the sphere
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ ball (0 : E) η, v ∉ P '' sphere c δ := by
    by_contra! h
    have h1 : (volume : Measure E) (P '' sphere c δ) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hP.differentiable (by simp)).differentiableOn (Measure.addHaar_sphere_of_ne_zero _ _ hδ.ne')
    exact (measure_ball_pos volume (0 : E) hη).ne' (measure_mono_null h h1)
  have hPc := hP.continuous
  have hP' : ∀ y, ‖(P y - v) - G y‖ < 2 * η := fun y => by
    have h1 := hPG y
    rw [dist_eq_norm] at h1
    have h2 := mem_ball_zero_iff.1 hv
    calc _ = ‖(P y - G y) - v‖ := by congr 1; abel
      _ ≤ ‖P y - G y‖ + ‖v‖ := norm_sub_le _ _
      _ < _ := by linarith
  let R : E → E := fun y => c + max (δ / ‖y - c‖) 1 • (y - c)
  have hyc : ∀ y ∈ A, 0 < ‖y - c‖ := fun y hy => norm_pos_iff.2 (sub_ne_zero.2 fun h => hcA (h ▸ hy))
  have hRc : ContinuousOn R A := by
    have h1 : ContinuousOn (fun y => δ / ‖y - c‖) A :=
      continuousOn_const.div (by fun_prop) fun y hy => (hyc y hy).ne'
    exact continuousOn_const.add ((h1.sup continuousOn_const).smul (by fun_prop))
  have hR1 : ∀ y ∈ A, δ ≤ ‖y - c‖ → R y = y := fun y hy h => by
    have : δ / ‖y - c‖ ≤ 1 := (div_le_one (hyc y hy)).2 h
    simp only [R, max_eq_right this]; module
  have hR2 : ∀ y ∈ A, ‖y - c‖ ≤ δ → ‖R y - c‖ = δ := fun y hy h => by
    have h1 : 1 ≤ δ / ‖y - c‖ := (one_le_div (hyc y hy)).2 h
    have h2 := (hyc y hy).ne'
    simp only [R, max_eq_left h1, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  obtain ⟨z, hz, hz0⟩ := exists_zero_of_close (ψ := fun z => P (R (g z)) - v)
    ((hPc.comp_continuousOn (hRc.comp hg fun z hz => ⟨z, hz, rfl⟩)).sub continuousOn_const)
    fun z hz => by
      have hy : g z ∈ A := ⟨z, hz, rfl⟩
      have e1 : z = G (g z) := (hGg z hz).symm
      rcases le_total δ ‖g z - c‖ with h | h
      · rw [hR1 _ hy h]
        have h2 := hP' (g z)
        rw [hGg z hz, norm_sub_rev] at h2
        linarith
      · have h1 := hR2 _ hy h
        have h2 : ‖R (g z)‖ < 3 * δ := by
          have := norm_add_le (R (g z) - c) c; rw [sub_add_cancel] at this; linarith
        have h3 : ‖g z‖ < 3 * δ := by
          have := norm_add_le (g z - c) c; rw [sub_add_cancel] at this; linarith
        have h4 := hGδ _ h2
        have h5 := hGδ _ h3
        rw [hGg z hz] at h5
        have h6 := hP' (R (g z))
        have h7 : z - (P (R (g z)) - v) = z - ((P (R (g z)) - v) - G (R (g z))) - G (R (g z)) := by abel
        rw [h7]
        refine (norm_sub_le _ _).trans ?_
        have := norm_sub_le z ((P (R (g z)) - v) - G (R (g z)))
        linarith
  have hy : g z ∈ A := ⟨z, hz, rfl⟩
  rcases le_total δ ‖g z - c‖ with h | h
  · have h1 := hP' (g z)
    simp only [hR1 _ hy h] at hz0
    rw [hz0, zero_sub, norm_neg] at h1
    linarith [hmG _ ⟨hy, h⟩]
  · refine hvP ⟨R (g z), ?_, sub_eq_zero.1 hz0⟩
    rw [mem_sphere, dist_eq_norm]; exact hR2 _ hy h

/-- **Invariance of domain.** -/
theorem invariance_of_domain {U : Set E} {f : E → E} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hm : ∀ z ∈ closedBall (0 : E) 1, x + r • z ∈ U := fun z hz => hrU (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_closedBall_zero_iff] at hz; nlinarith)
  have h1 := image_mem_nhds_zero (g := fun z => f (x + r • z) - f x)
    ((hf.comp (by fun_prop) hm).sub continuousOn_const)
    (fun z hz z' hz' h => by
      have h2 := hi (hm z hz) (hm z' hz') (sub_left_injective h)
      exact smul_right_injective E hr.ne' (add_left_cancel h2)) (by simp)
  have h2 : (fun y => y - f x) ⁻¹' ((fun z => f (x + r • z) - f x) '' closedBall 0 1) ∈ 𝓝 (f x) := by
    have h3 : ContinuousAt (fun y => y - f x) (f x) := by fun_prop
    exact h3 (by beta_reduce; rw [sub_self]; exact h1)
  refine mem_of_superset h2 ?_
  rintro y ⟨z, hz, h⟩
  exact ⟨_, hm z hz, sub_left_injective h⟩

end BingProblem
