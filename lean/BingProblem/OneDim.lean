module

public import BingProblem.ConseqDefs
public import BingProblem.Winding
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Maps of one-dimensional compacta to the circle

In a compact metrizable space of dimension at most one every continuous map from a closed subset to
the circle extends (`extend_circle`). It follows that two embedded loops with different images are not
freely homotopic (`embedded_loops_rigid`). Both are proved here, with no outside theorem. -/

public section

open Set Topology Filter
open scoped unitInterval ComplexConjugate

noncomputable section

namespace BingProblem

private def det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- Finitely many points of the plane can be moved a little so that no two of them are on the
same line through the origin and none of them has real part zero. -/
private theorem general_position {m : ℕ} (c : Fin m → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin m → ℂ, (∀ i, ‖q i - c i‖ < δ) ∧ (∀ i, (q i).re ≠ 0) ∧
      ∀ i j, i ≠ j → det (q i) (q j) ≠ 0 := by
  classical
  open Polynomial in
  let A : Fin m → ℝ[X] := fun i => X + C (c i).re
  open Polynomial in
  let B : Fin m → ℝ[X] := fun i => C ((i : ℕ) : ℝ) * X + C (c i).im
  let P : Polynomial ℝ := (∏ i, A i) * ∏ z ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun z => z.1 ≠ z.2), (A z.1 * B z.2 - B z.1 * A z.2)
  have hA : ∀ i, A i ≠ 0 := fun i => Polynomial.X_add_C_ne_zero _
  have hP : P ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hA i) (Finset.prod_ne_zero_iff.2 ?_)
    rintro ⟨i, j⟩ hij h0
    have hij' : i ≠ j := (Finset.mem_filter.1 hij).2
    have h1 := congrArg (fun p => Polynomial.coeff p 2) h0
    simp only [A, B] at h1
    have h2 : (Polynomial.X + Polynomial.C (c i).re) * (Polynomial.C ((j : ℕ) : ℝ) * Polynomial.X +
        Polynomial.C (c j).im) - (Polynomial.C ((i : ℕ) : ℝ) * Polynomial.X + Polynomial.C (c i).im) *
        (Polynomial.X + Polynomial.C (c j).re) =
        Polynomial.C (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * Polynomial.X ^ 2 +
        Polynomial.C ((c j).im + (c i).re * ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) * (c j).re - (c i).im) *
          Polynomial.X + Polynomial.C ((c i).re * (c j).im - (c i).im * (c j).re) := by
      simp only [map_sub, map_add, map_mul]; ring
    rw [h2] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    norm_num at h1
    rw [sub_eq_zero] at h1
    exact hij' (Fin.ext (by exact_mod_cast h1.symm))
  obtain ⟨ε, hε, hεP⟩ : ∃ ε ∈ Ioo (0 : ℝ) (δ / (m + 1)), ε ∉ (P.roots.toFinset : Set ℝ) := by
    have h1 : (Ioo (0 : ℝ) (δ / (m + 1))).Infinite := Ioo_infinite (by positivity)
    obtain ⟨ε, h2, h3⟩ := (h1.diff P.roots.toFinset.finite_toSet).nonempty
    exact ⟨ε, h2, h3⟩
  have hev : P.eval ε ≠ 0 := fun h => hεP (by simp [hP, h])
  have hpos := hε.1
  simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hev
  refine ⟨fun i => ⟨ε + (c i).re, (i : ℕ) * ε + (c i).im⟩, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h1 : (⟨ε + (c i).re, (i : ℕ) * ε + (c i).im⟩ : ℂ) - c i = ⟨ε, (i : ℕ) * ε⟩ := by
      apply Complex.ext <;> simp
    rw [h1]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only
    rw [abs_of_pos hpos, abs_of_nonneg (by positivity)]
    have h2 : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    have h3 : ε * (m + 1) < δ := (lt_div_iff₀ (by positivity)).1 hε.2
    nlinarith
  · simpa [A] using hev.1 i (Finset.mem_univ _)
  · have := hev.2 (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
    simpa [A, B, det] using this

/-- A continuous map of a one-dimensional compactum to the plane can be approximated by maps without
zeros. -/
private theorem approx_nonzero {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hd : DimLEOne X) (F : C(X, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ G : C(X, ℂ), (∀ x, G x ≠ 0) ∧ ∀ x, ‖G x - F x‖ < η := by
  classical
  let W : X → Set X := fun x => F ⁻¹' Metric.ball (F x) (η / 4)
  have hWo : ∀ x, IsOpen (W x) := fun x => Metric.isOpen_ball.preimage F.continuous
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨m, V, hVo, hVu, hVW, hV3⟩ := hd t.card (fun i => W (t.equivFin.symm i)) (fun i => hWo _) (by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩)
  choose a ha using hVW
  obtain ⟨q, hqc, hq0, hqd⟩ := general_position (fun j => F (t.equivFin.symm (a j)))
    (show 0 < η / 4 by positivity)
  obtain ⟨l, hl⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ V hVo
    (locallyFinite_of_finite V) hVu.ge
  have hlV : ∀ j x, l j x ≠ 0 → x ∈ V j := fun j x h => hl j (subset_tsupport _ h)
  have hsum : ∀ x, ∑ j, l j x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact l.sum_eq_one (mem_univ x)
  refine ⟨⟨fun x => ∑ j, (l j x : ℂ) * q j, by fun_prop⟩, fun x h0 => ?_, fun x => ?_⟩
  · simp only [ContinuousMap.coe_mk] at h0
    obtain ⟨i, hi⟩ : ∃ i, l i x ≠ 0 := by
      by_contra h; push Not at h
      have := hsum x; simp [h] at this
    by_cases hj : ∃ j ≠ i, l j x ≠ 0
    · obtain ⟨j, hji, hj⟩ := hj
      rw [Finset.sum_eq_add i j hji.symm (fun k _ hk => ?_) (by simp) (by simp)] at h0
      · have e1 := congrArg Complex.re h0
        have e2 := congrArg Complex.im h0
        simp at e1 e2
        have : l i x * det (q i) (q j) = 0 := by
          simp only [det]; linear_combination (q j).im * e1 - (q j).re * e2
        exact (mul_ne_zero hi (hqd i j hji.symm)) this
      · have hk0 : l k x = 0 := by
          by_contra hk0
          have h3 := hV3 i j k hji.symm (Ne.symm hk.2) (Ne.symm hk.1)
          exact (h3 ▸ (⟨⟨hlV i x hi, hlV j x hj⟩, hlV k x hk0⟩ : x ∈ V i ∩ V j ∩ V k) : x ∈ (∅ : Set X))
        simp [hk0]
    · push Not at hj
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hj k hk]) (by simp)] at h0
      have e1 := congrArg Complex.re h0
      simp at e1
      exact e1.elim hi (hq0 i)
  · simp only [ContinuousMap.coe_mk]
    have h1 : F x = ∑ j, (l j x : ℂ) * F x := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum x]; simp
    rw [h1, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin m)), ‖(l j x : ℂ) * q j - l j x * F x‖ ≤
        l j x * (η / 2) := by
      intro j _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (l.nonneg j x)]
      by_cases h : l j x = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left ?_ (l.nonneg j x)
      have h3 : dist (F x) (F (t.equivFin.symm (a j))) < η / 4 := ha j (hlV j x h)
      rw [dist_eq_norm, norm_sub_rev] at h3
      have h4 := norm_add_le (q j - F (t.equivFin.symm (a j))) (F (t.equivFin.symm (a j)) - F x)
      rw [sub_add_sub_cancel] at h4
      linarith [hqc j]
    refine (Finset.sum_le_sum h2).trans_lt ?_
    rw [← Finset.sum_mul, hsum x]; linarith

/-- **Extension of maps to the circle.** In a compact Hausdorff space of dimension at most one, a
map to the circle that is continuous on a closed set extends from it. -/
theorem extend_circle {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hd : DimLEOne X) {A : Set X} (hA : IsClosed A) (φ : X → S1) (hφ : ContinuousOn φ A) :
    ∃ Φ : C(X, S1), EqOn Φ φ A := by
  let u : X → ℂ := fun x => AddCircle.toCircle (φ x)
  have hu : ContinuousOn u A :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp_continuousOn hφ
  have hu1 : ∀ x, ‖u x‖ = 1 := fun x => Circle.norm_coe _
  obtain ⟨a, ha⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.restrict fun x => (u x).re, (Complex.continuous_re.comp_continuousOn hu).restrict⟩
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.restrict fun x => (u x).im, (Complex.continuous_im.comp_continuousOn hu).restrict⟩
  obtain ⟨G, hG0, hG⟩ := approx_nonzero hd ⟨fun x => (a x : ℂ) + b x * Complex.I, by fun_prop⟩
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hGA : ∀ x ∈ A, ‖G x - u x‖ < 1 / 2 := fun x hx => by
    have h1 : a x = (u x).re := congrArg (fun f : C(A, ℝ) => f ⟨x, hx⟩) ha
    have h2 : b x = (u x).im := congrArg (fun f : C(A, ℝ) => f ⟨x, hx⟩) hb
    have h3 := hG x
    simp only [ContinuousMap.coe_mk, h1, h2, Complex.re_add_im] at h3
    exact h3
  -- the direction of `G`
  let N : C(X, Circle) := ⟨fun x => ⟨G x / ‖G x‖, by
    change G x / ‖G x‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hG0 x))]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact G.continuous.div (by fun_prop) fun x => by exact_mod_cast norm_ne_zero_iff.2 (hG0 x)⟩
  -- the angle from `G` to `u`
  let z : X → ℂ := fun x => u x * conj (G x)
  have hz : ContinuousOn z A := hu.mul (Complex.continuous_conj.comp G.continuous).continuousOn
  have hzre : ∀ x ∈ A, 0 < (z x).re := fun x hx => by
    have h1 : z x = 1 + u x * conj (G x - u x) := by
      have : u x * conj (u x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; simp
      simp only [z, map_sub, mul_sub, this]; ring
    have h2 : ‖u x * conj (G x - u x)‖ < 1 / 2 := by
      rw [norm_mul, hu1, one_mul, RCLike.norm_conj]; exact hGA x hx
    have h3 := (Complex.abs_re_le_norm (u x * conj (G x - u x))).trans_lt h2
    rw [h1, Complex.add_re, Complex.one_re]
    linarith [(abs_lt.1 h3).1]
  obtain ⟨θ, hθ⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.restrict fun x => (z x).arg, ContinuousOn.restrict fun x hx =>
      (Complex.continuousAt_arg (Or.inl (hzre x hx))).comp_continuousWithinAt (hz x hx)⟩
  let E := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  refine ⟨⟨fun x => E.symm (N x * Circle.exp (θ x)), by fun_prop⟩, fun x hx => ?_⟩
  have h1 : θ x = (z x).arg := congrArg (fun f : C(A, ℝ) => f ⟨x, hx⟩) hθ
  change E.symm (N x * Circle.exp (θ x)) = φ x
  rw [Homeomorph.symm_apply_eq]
  apply Circle.ext
  rw [AddCircle.homeomorphCircle_apply, Circle.coe_mul, Circle.coe_exp, h1]
  change G x / ‖G x‖ * _ = u x
  have h2 := Complex.norm_mul_exp_arg_mul_I (z x)
  have h3 : ‖z x‖ = ‖G x‖ := by simp only [z]; rw [norm_mul, hu1, one_mul, RCLike.norm_conj]
  have h4 : (‖G x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hG0 x)
  have h5 : Complex.exp ((z x).arg * Complex.I) = z x / ‖G x‖ := by
    rw [eq_div_iff h4, mul_comm, ← h3]; exact h2
  rw [h5]
  have h6 : G x * conj (G x) = (‖G x‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [z]
  field_simp
  linear_combination u x * h6

/-- A map of the circle to itself of degree one that is constant outside a small neighbourhood of
`1 / 2`. -/
private theorem exists_wrap {O : Set S1} (hO : IsOpen O) (h : ((1 / 2 : ℝ) : S1) ∈ O) :
    ∃ w : C(S1, S1), (∀ s ∉ O, w s = 0) ∧ HasDegree w (ContinuousMap.id S1) 1 := by
  have h1 : IsOpen ((fun t : ℝ => (t : S1)) ⁻¹' O) := hO.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨δ', hδ', hb⟩ := Metric.isOpen_iff.1 h1 (1 / 2) h
  set δ := min (δ' / 2) (1 / 4)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ δ' / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
  let k : ℝ → ℝ := fun t => max 0 (min 1 ((t - 1 / 2 + δ) / (2 * δ)))
  have hk : Continuous k := by fun_prop
  have hk0 : ∀ t ≤ 1 / 2 - δ, k t = 0 := fun t ht => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hk1 : ∀ t, 1 / 2 + δ ≤ t → k t = 1 := fun t ht => by
    have : 1 ≤ (t - 1 / 2 + δ) / (2 * δ) := (one_le_div (by positivity)).2 (by linarith)
    simp only [k]; rw [min_eq_left this]; norm_num
  let w : C(S1, S1) := ⟨AddCircle.liftIco 1 0 fun t : ℝ => ((k t : ℝ) : S1),
    AddCircle.liftIco_zero_continuous (by
      rw [hk0 0 (by linarith), hk1 1 (by linarith)]
      exact (AddCircle.coe_period (1 : ℝ)).symm)
      ((AddCircle.continuous_mk' 1).comp hk).continuousOn⟩
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, w (t : S1) = (k t : S1) := by
    intro t ht
    rcases ht.2.lt_or_eq with h2 | rfl
    · exact AddCircle.liftIco_zero_coe_apply (f := fun t : ℝ => ((k t : ℝ) : S1)) ⟨ht.1, h2⟩
    · have h3 : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) :=
        AddCircle.coe_period (1 : ℝ)
      rw [h3]
      refine (AddCircle.liftIco_zero_coe_apply (f := fun t : ℝ => ((k t : ℝ) : S1)) (by simp)).trans ?_
      simp only [hk0 0 (by linarith), hk1 1 (by linarith), h3]
  refine ⟨w, fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, ((t : ℝ) : S1) = s := by
      have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
      rw [zero_add] at this
      exact this.ge (mem_univ s)
    rw [hw t ⟨ht.1, ht.2.le⟩]
    have h3 : ¬ dist t (1 / 2) < δ' := fun h => hs (hb h)
    rw [Real.dist_eq, abs_lt, not_and_or, not_lt, not_lt] at h3
    rcases h3 with h3 | h3
    · rw [hk0 t (by linarith)]; simp
    · rw [hk1 t (by linarith)]; exact AddCircle.coe_period (1 : ℝ)
  · refine ⟨⟨fun t => k t, by fun_prop⟩, fun t => ?_, ?_⟩
    · exact (hw t t.2).symm
    · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
      rw [hk0 0 (by linarith), hk1 1 (by linarith)]; simp

/-- Two freely homotopic embedded loops: each image is contained in the other. -/
private theorem range_subset {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    (hd : DimLEOne C) {f g : C(S1, C)} (hf : IsEmbedding f) (h : f.Homotopic g) :
    range f ⊆ range g := by
  classical
  rintro _ ⟨s₀, rfl⟩
  by_contra hp
  have hFc : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have hGc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  -- turn the circle so that the point has parameter `1 / 2`
  let R : S1 ≃ₜ S1 := Homeomorph.addRight (s₀ - ((1 / 2 : ℝ) : S1))
  obtain ⟨w, hw0, hw1⟩ := exists_wrap (O := (fun s => f (R s)) ⁻¹' (range g)ᶜ)
    (hGc.isOpen_compl.preimage (by fun_prop)) (by
      change f (((1 / 2 : ℝ) : S1) + (s₀ - ((1 / 2 : ℝ) : S1))) ∉ range g
      rwa [add_sub_cancel])
  let e := hf.toHomeomorph
  let φ : C → S1 := fun x => if hx : x ∈ range f then w (R.symm (e.symm ⟨x, hx⟩)) else 0
  have hφf : ∀ s, φ (f (R s)) = w s := fun s => by
    have h1 : e.symm ⟨f (R s), mem_range_self _⟩ = R s := by
      rw [Homeomorph.symm_apply_eq]; rfl
    simp only [φ, mem_range_self, dite_true, h1, Homeomorph.symm_apply_apply]
  have hφg : ∀ x ∈ range g, φ x = 0 := fun x hx => by
    by_cases h1 : x ∈ range f
    · obtain ⟨s, rfl⟩ := h1
      obtain ⟨s, rfl⟩ := R.surjective s
      rw [hφf]; exact hw0 s (fun h2 => h2 hx)
    · exact dif_neg h1
  have hφc : ContinuousOn φ (range f ∪ range g) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hφg) hFc hGc
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun x : range f => w (R.symm (e.symm x)) := by fun_prop
    refine h1.congr fun x => ?_
    change _ = φ x
    have h2 : φ x = w (R.symm (e.symm ⟨x, x.2⟩)) := dif_pos x.2
    exact h2.symm
  obtain ⟨Φ, hΦ⟩ := extend_circle hd (hFc.union hGc) φ hφc
  let R' : C(S1, S1) := ⟨R, R.continuous⟩
  have h1 : HasDegree Φ (f.comp R') 1 := by
    have h2 : w = Φ.comp (f.comp R') := by
      ext1 s
      exact ((hΦ (Or.inl (mem_range_self (R s)))).trans (hφf s)).symm
    have := hw1
    rw [h2] at this
    exact this
  have h2 : HasDegree Φ (g.comp R') 0 := by
    refine ⟨⟨fun _ => 0, continuous_const⟩, fun t => ?_, by simp⟩
    have := (hΦ (Or.inr (mem_range_self (R (((t : I) : ℝ) : S1))))).trans (hφg _ (mem_range_self _))
    exact ((AddCircle.coe_zero (p := (1 : ℝ))).trans this.symm)
  have h3 := (h1.congr_loop (h.comp (ContinuousMap.Homotopic.refl R'))).unique h2
  norm_num at h3

/-- **Embedded loops in one-dimensional compacta.** Two freely homotopic embedded loops have the same
image. (A special case of Cannon–Conner, Topology Appl. 153 (2006), Thm. 3.9.) -/
theorem embedded_loops_rigid {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    (hd : DimLEOne C) {f g : C(S1, C)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : f.Homotopic g) : range f = range g :=
  (range_subset hd hf h).antisymm (range_subset hd hg h.symm)

end BingProblem
