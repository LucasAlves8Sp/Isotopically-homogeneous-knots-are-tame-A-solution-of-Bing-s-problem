module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The no-retraction theorem

Proved here (no outside theorem): a continuous map on the closed unit ball of a finite-dimensional
Euclidean space that is the identity on the unit sphere has a zero (`no_extension`). The proof is the
one by volumes: for a `C¹` retraction `q` the volume of the image of the ball under `x ↦ x + t (q x - x)`
is a polynomial in `t` that is constant for small `t` and zero for `t = 1`. -/

public section

open Set Topology Filter Metric MeasureTheory Polynomial

noncomputable section

namespace BingProblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polynomial identity at `1` in terms of values at small nodes, uniformly in the linear map. -/
theorem det_extrapolate {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (v w : ℕ → ℝ),
    (∀ i, v i ∈ Ioo 0 ε) ∧ ∑ i ∈ Finset.range (N + 1), w i = 1 ∧
    ∀ A : E →L[ℝ] E, LinearMap.det (LinearMap.id + (A : E →ₗ[ℝ] E)) =
      ∑ i ∈ Finset.range (N + 1), w i * LinearMap.det (LinearMap.id + v i • (A : E →ₗ[ℝ] E)) := by
  classical
  let b := (stdOrthonormalBasis ℝ E).toBasis
  set N := Fintype.card (Fin (Module.finrank ℝ E))
  let v : ℕ → ℝ := fun i => ε / (i + 2)
  have hv : ∀ i, v i ∈ Ioo 0 ε := fun i => ⟨by positivity, by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have hvi : InjOn v (Finset.range (N + 1)) := fun i _ j _ h => by
    have h1 : ε / ((i : ℝ) + 2) = ε / (j + 2) := h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : ((j : ℝ) + 2) = i + 2 := mul_left_cancel₀ hε.ne' h1
    exact_mod_cast (by linarith : (i : ℝ) = j)
  let w : ℕ → ℝ := fun i => (Lagrange.basis (Finset.range (N + 1)) v i).eval 1
  have key : ∀ p : ℝ[X], p.natDegree ≤ N →
      p.eval 1 = ∑ i ∈ Finset.range (N + 1), w i * p.eval (v i) := fun p hp => by
    have h1 : p.degree < (Finset.range (N + 1)).card := by
      rw [Finset.card_range]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
    conv_lhs => rw [Lagrange.eq_interpolate hvi h1, Lagrange.interpolate_apply]
    rw [eval_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, mul_comm]
  refine ⟨N, v, w, hv, ?_, fun A => ?_⟩
  · have := key 1 (by simp)
    simpa using this.symm
  · let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
    let p : ℝ[X] := Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C)
    have hp : ∀ t : ℝ, p.eval t = LinearMap.det (LinearMap.id + t • (A : E →ₗ[ℝ] E)) := fun t => by
      rw [← LinearMap.det_toMatrix b]
      have h1 : p.eval t = (Polynomial.evalRingHom t) p := rfl
      rw [h1, RingHom.map_det]
      congr 1
      ext i j
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        map_add, smul_eq_mul, map_mul, Polynomial.coe_evalRingHom, eval_X, eval_C, map_smul,
        LinearMap.toMatrix_id, eval_mul]
      ring
    have h2 := key p (natDegree_det_X_add_C_le M 1)
    rw [hp, one_smul] at h2
    simpa only [hp] using h2

/-- There is no `C¹` retraction onto the sphere of radius `R`. -/
private theorem no_smooth_retraction {q : E → E} (hq : ContDiff ℝ 1 q) {R : ℝ} (hR : 0 < R)
    (hn : ∀ x, ‖q x‖ = R) (hs : ∀ x, ‖x‖ = R → q x = x) : False := by
  borelize E
  let μ : Measure E := volume
  let u : E → E := fun x => q x - x
  have hu : ContDiff ℝ 1 u := hq.sub contDiff_id
  have hud : ∀ x, HasFDerivAt u (fderiv ℝ u x) x := fun x =>
    (hu.differentiable one_ne_zero x).hasFDerivAt
  have huc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn huc.continuousOn
  set L' := max L 1
  have hL' : ∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ u x‖ ≤ L' := fun x hx =>
    (hL x hx).trans (le_max_left _ _)
  have hL1 : 1 ≤ L' := le_max_right _ _
  have hlip : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖u x - u y‖ ≤ L' * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hud z).hasFDerivWithinAt) hL' hy hx
  let B : Set E := ball 0 R
  let D : ℝ → E → ℝ := fun t x => LinearMap.det (LinearMap.id + t • (fderiv ℝ u x : E →ₗ[ℝ] E))
  have hDc : ∀ t, Continuous (D t) := fun t => by
    have h1 : D t = fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x).det := rfl
    rw [h1]
    exact ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hDi : ∀ t, IntegrableOn (D t) B μ := fun t =>
    ((hDc t).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  -- small times
  have hsmall : ∀ t ∈ Ioo (0 : ℝ) (1 / (2 * L')), ∫ x in B, D t x ∂μ = (μ B).toReal := by
    intro t ht
    have ht0 := ht.1
    have htL : t * L' < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity)).1 ht.2; linarith
    have ht1 : t < 1 := by nlinarith
    let h : E → E := fun x => x + t • u x
    have hh : ∀ x, h x = (1 - t) • x + t • q x := fun x => by simp only [h, u]; module
    have hhd : ∀ x, HasFDerivAt h (ContinuousLinearMap.id ℝ E + t • fderiv ℝ u x) x := fun x =>
      (hasFDerivAt_id x).add ((hud x).const_smul t)
    have hdiff : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
        ‖h x - h y - (x - y)‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy => by
      have : h x - h y - (x - y) = t • (u x - u y) := by simp only [h]; module
      rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
      calc _ ≤ t * (L' * ‖x - y‖) := by gcongr; exact hlip x hx y hy
        _ = t * L' * ‖x - y‖ := by ring
        _ ≤ _ := by gcongr
    have hinj : InjOn h (closedBall 0 R) := fun x hx y hy hxy => by
      have h1 := hdiff x hx y hy
      rw [hxy, sub_self, zero_sub, norm_neg] at h1
      have h2 := norm_nonneg (x - y)
      exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    have hopen : IsOpen (h '' B) := by
      have hal : ApproximatesLinearOn h
          ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) B (1 / 2) := fun x hx y hy => by
        have := hdiff x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
        simpa using this
      refine hal.open_image (ContinuousLinearEquiv.toNonlinearRightInverse _) isOpen_ball ?_
      rcases subsingleton_or_nontrivial E with hE | hE
      · exact Or.inl hE
      · right
        have h1 : (ContinuousLinearEquiv.toNonlinearRightInverse
          (ContinuousLinearEquiv.refl ℝ E)).nnnorm = 1 := by
          change ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1
          exact ContinuousLinearMap.nnnorm_id
        rw [h1, inv_one]
        exact NNReal.half_lt_self one_ne_zero |>.trans_eq rfl
    have hmaps : ∀ x ∈ B, h x ∈ B := fun x hx => by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [hh]
      calc _ ≤ ‖(1 - t) • x‖ + ‖t • q x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * R := by
          rw [norm_smul, norm_smul, hn, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (by linarith)]
        _ < (1 - t) * R + t * R := by gcongr
        _ = R := by ring
    have hcont : Continuous h := by
      have := hu.continuous; fun_prop
    have himg : h '' B = B := by
      refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmaps x hx) ?_
      refine (convex_ball (0 : E) R).isPreconnected.subset_of_closure_inter_subset hopen
        ⟨h 0, hmaps 0 (mem_ball_self hR), 0, mem_ball_self hR, rfl⟩ ?_
      rintro y ⟨hy, hyB⟩
      have h1 : closure (h '' B) ⊆ h '' closedBall 0 R :=
        closure_minimal (image_mono ball_subset_closedBall)
          ((isCompact_closedBall 0 R).image hcont).isClosed
      obtain ⟨x, hx, rfl⟩ := h1 hy
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h2 | h2
      · exact ⟨x, mem_ball_zero_iff.2 h2, rfl⟩
      · exfalso
        have h3 : h x = x := by rw [hh, hs x h2]; module
        rw [h3, mem_ball_zero_iff, h2] at hyB
        exact lt_irrefl _ hyB
    have hvol := lintegral_abs_det_fderiv_eq_addHaar_image μ (measurableSet_ball (x := (0 : E))
      (ε := R)) (fun x _ => (hhd x).hasFDerivWithinAt) (hinj.mono ball_subset_closedBall)
    change ∫⁻ x in B, _ ∂μ = μ (h '' B) at hvol
    rw [himg] at hvol
    -- positivity of the determinant
    have hpos : ∀ x ∈ B, 0 < D t x := fun x hx => by
      have hne : ∀ s ∈ Icc (0 : ℝ) t, D s x ≠ 0 := fun s hs' h0 => by
        have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1.ne'
        have h2 : v + s • fderiv ℝ u x v = 0 := hv
        have h3 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
          have h4 : v = -(s • fderiv ℝ u x v) := eq_neg_of_add_eq_zero_left h2
          calc ‖v‖ = s * ‖fderiv ℝ u x v‖ := by
                conv_lhs => rw [h4]
                rw [norm_neg, norm_smul, Real.norm_of_nonneg hs'.1]
            _ ≤ s * (L' * ‖v‖) := by
                gcongr
                · exact hs'.1
                · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                    gcongr; exact hL' x (ball_subset_closedBall hx))
            _ ≤ t * (L' * ‖v‖) := by gcongr; exact hs'.2
            _ = t * L' * ‖v‖ := by ring
            _ ≤ _ := by gcongr
        have h5 := norm_pos_iff.2 hv0
        linarith
      have hc : ContinuousOn (fun s => D s x) (Icc 0 t) := by
        have h1 : (fun s => D s x) = fun s =>
          (ContinuousLinearMap.id ℝ E + s • fderiv ℝ u x).det := rfl
        rw [h1]
        exact (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
      by_contra hle
      have h0 : D 0 x = 1 := by simp [D]
      obtain ⟨s, hs', h2⟩ := intermediate_value_Icc' ht0.le hc
        ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩
      exact hne s hs' h2
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => (hpos x hx).le))
      (hDc t).aestronglyMeasurable, ← hvol]
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    change ENNReal.ofReal (D t x) = ENNReal.ofReal |D t x|
    rw [abs_of_pos (hpos x hx)]
  -- time one
  have hone : ∀ x, LinearMap.det (LinearMap.id + (fderiv ℝ u x : E →ₗ[ℝ] E)) = 0 := fun x => by
    by_contra hne
    have hsurj : Function.Surjective ⇑((LinearMap.id : E →ₗ[ℝ] E) + (fderiv ℝ u x : E →ₗ[ℝ] E)) :=
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne) |>
        (Module.End.isUnit_iff _).1).2
    obtain ⟨v, hv⟩ := hsurj (q x)
    have hqd : HasFDerivAt q (ContinuousLinearMap.id ℝ E + fderiv ℝ u x) x := by
      have := (hasFDerivAt_id x).add (hud x)
      convert this using 1
      ext y; simp [u]
    have h1 := hqd.norm_sq
    have h2 : (fun y => ‖q y‖ ^ 2) = fun _ => R ^ 2 := by ext y; rw [hn]
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_const _ _)
    have h4 := congrArg (fun T : E →L[ℝ] ℝ => T v) h3
    have h5 : (ContinuousLinearMap.id ℝ E + fderiv ℝ u x) v = q x := hv
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, h5,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, hn] at h4
    simp at h4
    exact hR.ne' h4
  obtain ⟨N, v, w, hv, hw, hdet⟩ := det_extrapolate (E := E) (show 0 < 1 / (2 * L') by positivity)
  have h1 : (0 : ℝ) = ∑ i ∈ Finset.range (N + 1), w i * (μ B).toReal := by
    calc (0 : ℝ) = ∫ x in B, (0 : ℝ) ∂μ := by simp
      _ = ∫ x in B, ∑ i ∈ Finset.range (N + 1), w i * D (v i) x ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change (0 : ℝ) = _
          rw [← hone x, hdet]
      _ = ∑ i ∈ Finset.range (N + 1), ∫ x in B, w i * D (v i) x ∂μ :=
          integral_finset_sum _ fun i _ => (hDi (v i)).const_mul _
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [integral_const_mul, hsmall (v i) (hv i)]
  rw [← Finset.sum_mul, hw, one_mul] at h1
  have h2 : 0 < μ B := measure_ball_pos μ 0 hR
  exact (ENNReal.toReal_pos h2.ne' measure_ball_lt_top.ne).ne h1

/-- **No-retraction theorem.** A continuous map on the closed unit ball that is the identity on the
unit sphere has a zero. -/
theorem no_extension {r : E → E} (hr : ContinuousOn r (closedBall 0 1))
    (h0 : ∀ x ∈ closedBall (0 : E) 1, r x ≠ 0) (h1 : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  classical
  let ρ : E → E := fun x => if ‖x‖ ≤ 1 then r x else x
  have hρc : Continuous ρ := by
    refine continuous_if (fun x hx => ?_) ?_ (by fun_prop)
    · have : ‖x‖ = 1 := by
        have := frontier_le_subset_eq continuous_norm continuous_const hx
        exact this
      exact h1 x this
    · have : closure {x : E | ‖x‖ ≤ 1} = closedBall 0 1 := by
        rw [(isClosed_le continuous_norm continuous_const).closure_eq]
        ext x; simp
      rw [this]; exact hr
  have hρ0 : ∀ x, ρ x ≠ 0 := fun x => by
    by_cases hx : ‖x‖ ≤ 1
    · simp only [ρ, if_pos hx]; exact h0 x (by simpa using hx)
    · simp only [ρ, if_neg hx]; rintro rfl; simp at hx
  have hρ1 : ∀ x, 1 < ‖x‖ → ρ x = x := fun x hx => if_neg (not_le.2 hx)
  obtain ⟨m, hm, hmρ⟩ : ∃ m > 0, ∀ x ∈ closedBall (0 : E) 2, m ≤ ‖ρ x‖ := by
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E) 2).exists_isMinOn
      ⟨0, by simp⟩ hρc.norm.continuousOn
    exact ⟨‖ρ x₀‖, norm_pos_iff.2 (hρ0 _), fun x hx => hx₀ hx⟩
  have hS : IsClosed {x : E | 3 / 2 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hU : IsOpen {x : E | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨g, hg, hgρ, hgS, -⟩ := hρc.exists_contDiff_approx_and_eqOn 1 (ε := fun _ => m)
    continuous_const (fun _ => hm) hS (U := {x : E | 1 < ‖x‖})
    (hU.mem_nhdsSet.2 fun x (hx : 3 / 2 ≤ ‖x‖) => show 1 < ‖x‖ by linarith)
    (contDiffOn_id.congr fun x hx => hρ1 x hx)
  have hg1 : ∀ x : E, 3 / 2 ≤ ‖x‖ → g x = x := fun x hx =>
    (hgS hx).trans (hρ1 x (by linarith))
  have hg0 : ∀ x, g x ≠ 0 := fun x h => by
    by_cases hx : ‖x‖ ≤ 2
    · have h2 := hgρ x
      rw [h, dist_zero_left] at h2
      exact absurd (hmρ x (by simpa using hx)) (not_le.2 h2)
    · rw [hg1 x (by linarith [not_le.1 hx])] at h
      subst h; simp at hx
  have hgn : ∀ x, ‖g x‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (hg0 x)
  have hg' : ContDiff ℝ 1 g := hg
  refine no_smooth_retraction (q := fun x => (2 / ‖g x‖) • g x) (R := 2) ?_ two_pos (fun x => ?_)
    fun x hx => ?_
  · exact (contDiff_const.div (hg'.norm ℝ hg0) hgn).smul hg'
  · rw [norm_smul, norm_div, norm_norm, Real.norm_ofNat, div_mul_cancel₀ _ (hgn x)]
  · simp only [hg1 x (by linarith), hx]; norm_num

end BingProblem
