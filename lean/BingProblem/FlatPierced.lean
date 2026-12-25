module

public import BingProblem.ConseqDefs
public import BingProblem.Meridian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A knot pierces a disk at each locally flat point

In a flat chart the disk is a flat disk transverse to the line. Its boundary has linking number `± 1`
because a small loop of linking number `1` (`small_meridian`) is homotopic, in the complement of
the line, to a power of the boundary. The orientation of the linking class is then chosen.
This is proved from two hypotheses, `KnotComplementH1` and `ArcComplementH1`. -/

public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- Degrees of maps of the circle multiply. -/
theorem hasDegree_mul {α β : C(S1, S1)} {n k : ℤ} (hα : HasDegree α (ContinuousMap.id S1) n)
    (hβ : HasDegree (ContinuousMap.id S1) β k) : HasDegree α β (n * k) := by
  let q : C(ℝ, S1) := ⟨fun x => (x : S1), AddCircle.continuous_mk' 1⟩
  obtain ⟨A, hA⟩ := exists_real_lift (α.comp q) 0 fun γ => by
    have h1 : γ.Homotopic (Path.refl 0) := SimplyConnectedSpace.paths_homotopic _ _
    exact (winds_refl _ _).homotopic h1.symm
  have h1 : A 1 - A 0 = n := by
    refine Winds.unique (φ := α) (γ := loopPath (ContinuousMap.id S1)) ⟨⟨fun t : I => A t, by fun_prop⟩,
      fun t => hA t, by simp⟩ hα
  have h2 : ∀ x : ℝ, A (x + 1) = A x + n := by
    have := cov.eq_of_comp_eq (g₁ := fun x : ℝ => A (x + 1)) (g₂ := fun x => A x + n)
      (by fun_prop) (by fun_prop) (by
        ext x
        have e1 : ((x + 1 : ℝ) : S1) = x := by
          rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
        have e2 : ((n : ℝ) : S1) = 0 := coe_eq_zero.2 ⟨n, rfl⟩
        simp only [Function.comp_apply]
        rw [hA, AddCircle.coe_add, hA, e2, add_zero]
        exact congrArg α e1) 0 (by simp only [zero_add]; linarith)
    exact fun x => congrFun this x
  have h3 : Function.Periodic (fun x : ℝ => A x - n * x) 1 := fun x => by
    simp only [h2]; ring
  obtain ⟨b, hb, hbk⟩ := hβ
  refine ⟨⟨fun t => A (b t), by fun_prop⟩, fun t => ?_, ?_⟩
  · exact (hA _).trans (congrArg α (hb t))
  · have h4 := h3.int_mul k (b 0)
    have h5 : b 0 + k * 1 = b 1 := by linarith
    simp only [h5] at h4
    simp only [ContinuousMap.coe_mk]
    push_cast; rw [← hbk]; linarith

theorem HasDegree.neg {Y : Type*} [TopologicalSpace Y] {lam : C(Y, S1)} {ω : C(S1, Y)} {n : ℤ}
    (h : HasDegree lam ω n) : HasDegree (-lam) ω (-n) := by
  obtain ⟨g, hg, h1⟩ := h
  exact ⟨-g, fun t => by simp [AddCircle.coe_neg, hg], by push_cast; rw [← h1]; simp; ring⟩

theorem diskBoundary_apply (s : S1) :
    (diskBoundary s : EuclideanSpace ℝ (Fin 2)) 0 = (AddCircle.toCircle s : ℂ).re ∧
    (diskBoundary s : EuclideanSpace ℝ (Fin 2)) 1 = (AddCircle.toCircle s : ℂ).im := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, ((t : ℝ) : S1) = s := by
    have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
    rw [zero_add] at this
    exact this.ge (mem_univ s)
  have h1 : diskBoundary (t : S1) = ⟨!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩ := by
    exact AddCircle.liftIco_zero_coe_apply (f := fun t : ℝ => (⟨!₂[Real.cos (2 * Real.pi * t),
      Real.sin (2 * Real.pi * t)], by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩ : Disk2)) ht
  rw [h1, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  simp

/-- **A knot pierces a disk at each locally flat point** (§9.2, Corollary 9.5). -/
theorem flat_pierced (HK : KnotComplementH1) (HA : ArcComplementH1) {K : Set E3}
    (hK : IsSimpleClosedCurve K) {p : E3} (hp : p ∈ K) (hflat : LocallyFlatAt K p) :
    PiercesDiskAt K p := by
  obtain ⟨W, hWo, hpW, φ, hφ⟩ := hflat
  obtain ⟨lam, hlam⟩ := HK K hK
  set q : E3 := φ ⟨p, hpW⟩
  have hq : q ∈ line := (hφ ⟨p, hpW⟩).1 hp
  -- the plane through `q` orthogonal to the line
  let D : C(EuclideanSpace ℝ (Fin 2), E3) := ⟨fun z => !₂[q 0, z 0, z 1], by fun_prop⟩
  have hD0 : ∀ z, D z 0 = q 0 := fun z => rfl
  have hD1 : ∀ z, D z 1 = z 0 := fun z => rfl
  have hD2 : ∀ z, D z 2 = z 1 := fun z => rfl
  have hDi : Function.Injective D := fun z z' h => by
    ext i; fin_cases i
    · exact congrArg (fun v : E3 => v 1) h
    · exact congrArg (fun v : E3 => v 2) h
  let f : C(Disk2, E3) := ⟨fun z => (φ.symm (D z) : E3), by fun_prop⟩
  have hfK : ∀ z : Disk2, f z ∈ K ↔ (z : EuclideanSpace ℝ (Fin 2)) = 0 := fun z => by
    have h1 := hφ (φ.symm (D z))
    rw [φ.apply_symm_apply] at h1
    refine h1.trans ⟨fun h => ?_, fun h => ?_⟩
    · ext i; fin_cases i
      · exact h.1
      · exact h.2
    · rw [h]; exact ⟨rfl, rfl⟩
  have hDq : D 0 = q := by
    ext i; fin_cases i
    · rfl
    · exact hq.1.symm
    · exact hq.2.symm
  have hf0 : f ⟨0, by simp⟩ = p := by
    change (φ.symm (D 0) : E3) = p
    rw [hDq, φ.symm_apply_apply]
  have hfe : IsEmbedding f := by
    refine (f.continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding
    exact Subtype.ext (hDi (φ.symm.injective (Subtype.ext h)))
  -- the complement of the line
  let j : C(↥(lineᶜ), ↥(Kᶜ)) := ⟨fun v => ⟨φ.symm v, fun h => v.2 (by
    have := (hφ (φ.symm v)).1 h; rwa [φ.apply_symm_apply] at this)⟩, by fun_prop⟩
  let m : C(S1, ↥(lineᶜ)) := ⟨fun s => ⟨D (diskBoundary s), fun h => by
    have h1 : (AddCircle.toCircle s : ℂ) = 0 := Complex.ext
      ((diskBoundary_apply s).1.symm.trans h.1) ((diskBoundary_apply s).2.symm.trans h.2)
    exact (AddCircle.toCircle s).coe_ne_zero h1⟩,
    (D.continuous.comp (continuous_subtype_val.comp diskBoundary.continuous)).subtype_mk _⟩
  let z : ↥(lineᶜ) → ℂ := fun v => ⟨(v : E3) 1, (v : E3) 2⟩
  have hz0 : ∀ v, z v ≠ 0 := fun v h => v.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hzc : Continuous z := by
    have h1 : Continuous fun v : ↥(lineᶜ) => (((v : E3) 1 : ℝ) : ℂ) + ((v : E3) 2 : ℝ) * Complex.I := by
      fun_prop
    exact h1.congr fun v => (Complex.mk_eq_add_mul_I _ _).symm
  let u : C(↥(lineᶜ), Circle) := ⟨fun v => ⟨z v / ‖z v‖, by
    change z v / ‖z v‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hz0 v))]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact hzc.div (by fun_prop) fun x => by exact_mod_cast norm_ne_zero_iff.2 (hz0 x)⟩
  let E := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  let ang : C(↥(lineᶜ), S1) := ⟨fun v => E.symm (u v), by fun_prop⟩
  have hang : ∀ v, (AddCircle.toCircle (ang v) : ℂ) = z v / ‖z v‖ := fun v => by
    rw [← AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero]
    exact congrArg Subtype.val (E.apply_symm_apply (u v))
  -- every loop off the line is homotopic to a loop in the boundary of the disk
  have hdef : (ContinuousMap.id ↥(lineᶜ)).Homotopic (m.comp ang) := by
    have hm1 : ∀ v, (m (ang v) : E3) 1 = ‖z v‖⁻¹ * (v : E3) 1 := fun v => by
      refine (diskBoundary_apply _).1.trans ?_
      rw [hang, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hm2 : ∀ v, (m (ang v) : E3) 2 = ‖z v‖⁻¹ * (v : E3) 2 := fun v => by
      refine (diskBoundary_apply _).2.trans ?_
      rw [hang, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    refine ⟨⟨⟨fun x : I × ↥(lineᶜ) => ⟨(1 - (x.1 : ℝ)) • (x.2 : E3) + (x.1 : ℝ) • (m (ang x.2) : E3),
      fun h => ?_⟩, by fun_prop⟩, fun v => ?_, fun v => ?_⟩⟩
    · have hr := inv_pos.2 (norm_pos_iff.2 (hz0 x.2))
      have hc : 0 < (1 - (x.1 : ℝ)) + (x.1 : ℝ) * ‖z x.2‖⁻¹ := by
        rcases x.1.2.2.lt_or_eq with h1 | h1
        · have := mul_nonneg x.1.2.1 hr.le; linarith
        · rw [h1]; linarith
      have h1 := h.1
      have h2 := h.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm1, hm2] at h1 h2
      refine x.2.2 ⟨?_, ?_⟩
      · refine (mul_eq_zero.1 (?_ : ((1 - (x.1 : ℝ)) + (x.1 : ℝ) * ‖z x.2‖⁻¹) * (x.2 : E3) 1 = 0)).resolve_left hc.ne'
        linarith
      · refine (mul_eq_zero.1 (?_ : ((1 - (x.1 : ℝ)) + (x.1 : ℝ) * ‖z x.2‖⁻¹) * (x.2 : E3) 2 = 0)).resolve_left hc.ne'
        linarith
    · apply Subtype.ext; simp
    · apply Subtype.ext; simp
  -- the boundary of the disk has linking number `± 1`
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo p hpW
  obtain ⟨c, hc⟩ := (small_meridian HA hK hp hr).2 lam hlam
  let c' : C(S1, ↥(lineᶜ)) := ⟨fun s => ⟨φ ⟨c s, hrW (c s).2.1⟩, fun h => (c s).2.2 ((hφ _).2 h)⟩,
    by fun_prop⟩
  have hjc : (incl fun _ h => h.2 : C(↥(ball p r \ K), ↥(Kᶜ))).comp c = j.comp c' := by
    ext1 s; apply Subtype.ext
    change (c s : E3) = φ.symm (φ _)
    rw [φ.symm_apply_apply]
  rw [hjc] at hc
  have h1 : HasDegree lam (j.comp (m.comp (ang.comp c'))) 1 :=
    hc.congr_loop ((ContinuousMap.Homotopic.refl j).comp (hdef.comp (.refl c')))
  obtain ⟨n, hn⟩ := hasDegree_exists lam (j.comp m)
  obtain ⟨k, hk⟩ := hasDegree_exists (ContinuousMap.id S1) (ang.comp c')
  have h2 : HasDegree ((lam.comp j).comp m) (ang.comp c') (n * k) := hasDegree_mul hn hk
  have h3 : n * k = 1 := HasDegree.unique h2 h1
  have hpn : ∃ lam' : C(↥(Kᶜ), S1), IsLinkingClass K lam' ∧ HasDegree lam' (j.comp m) 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with rfl | rfl
    · exact ⟨lam, hlam, hn⟩
    · have h4 : HasDegree (-lam) (j.comp m) 1 := by simpa using hn.neg
      refine ⟨-lam, ⟨fun ω => (hlam.zero_iff ω).trans ⟨fun h => ?_, fun h => ?_⟩, ⟨_, h4⟩⟩, h4⟩
      · simpa using h.neg
      · simpa using h.neg
  obtain ⟨lam', hl, hd⟩ := hpn
  refine ⟨f, hfe, ⟨⟨0, by simp⟩, by simp, hf0⟩, ?_, fun s => (j (m s)).2, lam', hl, hd⟩
  ext x; constructor
  · rintro ⟨⟨w, rfl⟩, h⟩
    have : w = ⟨0, by simp⟩ := Subtype.ext ((hfK w).1 h)
    rw [this]; exact hf0
  · rintro rfl
    exact ⟨⟨_, hf0⟩, hp⟩

end BingProblem
