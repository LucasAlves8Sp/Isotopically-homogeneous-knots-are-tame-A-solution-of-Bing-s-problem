module

public import BingProblem.Winding
public import BingProblem.Regions
import BingProblem.Brouwer
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UrysohnsLemma

/-!
# (T7): closed subsets that embed in a circle do not separate

Proved here (no outside theorem): a closed subset `C` of a connected 3-manifold that embeds in a circle
does not separate it, and an arc does not separate a ball of `ℝᵐ`, `m ≥ 3`. If `C ⊂ ℝⁿ` separated `a`
from `b`, one could combine a map `Φ : ℝⁿ → ℝⁿ` with the only zeros `a`, `b`, constant near infinity, with
an extension without zeros of `Φ|_C` (which exists since `Φ|_C` is close to a map whose image generates a
cone of measure zero), and get a map with exactly one zero, of degree `± 1`, that is constant near
infinity. This contradicts the no-retraction theorem. -/

public section

open Set Topology Filter Metric Module
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace BingProblem

/-- An arc embeds in the circle: `t ↦ t/2`. -/
theorem unitInterval_embeds : ∃ f : I → S1, IsEmbedding f := by
  have hc : Continuous fun t : I => (((t : ℝ) / 2 : ℝ) : S1) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)
  refine ⟨_, (hc.isClosedEmbedding fun a b hab => Subtype.ext ?_).isEmbedding⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := (a : ℝ) / 2) (y := (b : ℝ) / 2) ⟨by linarith [a.2.1], by linarith [a.2.2]⟩
    ⟨by linarith [b.2.1], by linarith [b.2.2]⟩).1 hab
  linarith

/-- A simple closed curve embeds in the circle. -/
theorem scc_embeds {M : Type*} [TopologicalSpace M] {K : Set M} (hK : IsSimpleClosedCurve K) :
    ∃ f : K → S1, IsEmbedding f := by
  obtain ⟨g, hg, rfl⟩ := hK
  exact ⟨hg.toHomeomorph.symm, hg.toHomeomorph.symm.isEmbedding⟩

theorem arc_embeds {M : Type*} [TopologicalSpace M] {C : Set M} (hC : IsArc C) :
    ∃ f : C → S1, IsEmbedding f := by
  obtain ⟨g, hg, rfl⟩ := hC
  obtain ⟨f, hf⟩ := unitInterval_embeds
  exact ⟨f ∘ hg.toHomeomorph.symm, hf.comp hg.toHomeomorph.symm.isEmbedding⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map of a compact subset of a circle is close to one that misses a dense set of directions. -/
theorem exists_thin_approx (hE : 3 ≤ finrank ℝ E) {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {i : Z → S1} (hi : IsEmbedding i) (p : C(Z, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' : C(Z, E), (∀ z, dist (p' z) (p z) < ε) ∧ Dense {v : E | ∀ (z : Z) (s : ℝ), v ≠ s • p' z} := by
  let j : Z → ℂ := fun z => (AddCircle.toCircle (i z) : ℂ)
  have hjc : Continuous j :=
    (by fun_prop : Continuous fun z : Circle => (z : ℂ)).comp (AddCircle.continuous_toCircle.comp hi.continuous)
  have hj : IsClosedEmbedding j := hjc.isClosedEmbedding fun z z' h =>
    hi.injective (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h))
  haveI : TietzeExtension E := RCLike.instTietzeExtensionTVS (𝕜 := ℝ)
  obtain ⟨P, hP⟩ := p.exists_extension' hj
  obtain ⟨Q, hQ, hQP, -⟩ := P.continuous.exists_contDiff_approx 1 (ε := fun _ => ε) continuous_const
    fun _ => hε
  refine ⟨⟨fun z => Q (j z), hQ.continuous.comp hjc⟩, fun z => ?_, ?_⟩
  · have := hQP (j z); rwa [show P (j z) = p z from congrFun hP z] at this
  · let Ψ : ℝ × ℝ → E := fun u => u.1 • Q (Complex.exp (u.2 * Complex.I))
    have hΨ : Differentiable ℝ Ψ := by
      have h1 : Differentiable ℝ Q := hQ.differentiable (by simp)
      have h2 : Differentiable ℝ fun u : ℝ × ℝ => Complex.exp ((u.2 : ℂ) * Complex.I) := by
        have h3 : Differentiable ℝ fun u : ℝ × ℝ => ((u.2 : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.differentiable.comp differentiable_snd).mul_const _
        exact ((Complex.differentiable_exp (𝕜 := ℂ)).restrictScalars ℝ).comp h3
      exact differentiable_fst.smul (h1.comp h2)
    refine (hΨ.dense_compl_range_of_finrank_lt_finrank ?_).mono ?_
    · rw [finrank_prod, finrank_self]; omega
    · intro v hv z s hvs
      refine hv ⟨(s, Complex.arg (j z)), ?_⟩
      have h1 : Complex.exp ((Complex.arg (j z) : ℂ) * Complex.I) = j z := by
        have := Complex.norm_mul_exp_arg_mul_I (j z)
        rwa [show ‖j z‖ = 1 from Circle.norm_coe _, Complex.ofReal_one, one_mul] at this
      change s • Q (Complex.exp ((Complex.arg (j z) : ℂ) * Complex.I)) = v
      rw [h1]; exact hvs.symm

/-- **(T7) in `ℝⁿ`, `n ≥ 3`**: a closed set that embeds in a circle does not separate two points. -/
theorem joinedIn_compl (hE : 3 ≤ finrank ℝ E) {C : Set E} (hC : IsClosed C)
    (hf : ∃ f : C → S1, IsEmbedding f) {a b : E} (ha : a ∉ C) (hb : b ∉ C) : JoinedIn Cᶜ a b := by
  classical
  by_contra hab
  set U := pathComponentIn Cᶜ a
  have hUo : IsOpen U := hC.isOpen_compl.pathComponentIn a
  have haU : a ∈ U := mem_pathComponentIn_self ha
  have hUfr : ∀ y ∈ closure U, y ∉ C → y ∈ U := by
    intro y hy hyC
    have h1 := (hC.isOpen_compl.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyC)
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy _ h1
    exact JoinedIn.trans hz2 (JoinedIn.symm hz1)
  have hfrC : frontier U ⊆ C := fun y hy => by
    by_contra hyC
    rw [hUo.frontier_eq] at hy; exact hy.2 (hUfr y hy.1 hyC)
  have hbU : b ∉ U := hab
  -- coordinates
  have hne : a ≠ b := fun h => hab (h ▸ JoinedIn.refl ha)
  let h : E := (1 / 2 : ℝ) • (a - b)
  let o : E := (1 / 2 : ℝ) • (a + b)
  have h0 : h ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.2 hne)
  set ρ := ‖h‖
  have hρ : 0 < ρ := norm_pos_iff.2 h0
  have hhh : ⟪h, h⟫ = ρ ^ 2 := real_inner_self_eq_norm_sq h
  have hao : a = o + h := by simp only [h, o]; module
  have hbo : b = o - h := by simp only [h, o]; module
  let t : E → ℝ := fun y => ⟪h, y - o⟫ / ρ ^ 2
  let w : E → E := fun y => y - o - t y • h
  have hw : ∀ y, ⟪h, w y⟫ = 0 := fun y => by
    simp only [w, t, inner_sub_right, inner_smul_right, hhh]; field_simp; ring
  have hy : ∀ y, y = o + t y • h + w y := fun y => by simp only [w]; module
  let κ : E → ℝ := fun y => |t y| - 1 + 2 * max 0 (‖w y‖ / ρ - 1)
  let μ : E → ℝ := fun y => max 0 (min 1 (‖y - o‖ / ρ - 4))
  have hμ : ∀ y, μ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Φ : E → E := fun y => ((1 - μ y) * κ y + μ y) • h + (1 - μ y) • w y
  have htc : Continuous t := by fun_prop
  have hwc : Continuous w := by fun_prop
  have hμc : Continuous μ := by fun_prop
  have hκc : Continuous κ := by fun_prop
  have hΦc : Continuous Φ := by fun_prop
  have hfar : ∀ y, 4 * ρ ≤ ‖y - o‖ → 1 ≤ κ y := by
    intro y hy4
    have h1 : ‖y - o‖ ≤ |t y| * ρ + ‖w y‖ := by
      have : y - o = t y • h + w y := by simp only [w]; module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : 4 ≤ |t y| + ‖w y‖ / ρ := by
      rw [← sub_nonneg]
      have : (|t y| + ‖w y‖ / ρ - 4) * ρ = |t y| * ρ + ‖w y‖ - 4 * ρ := by field_simp
      nlinarith
    have h3 := le_max_left 0 (‖w y‖ / ρ - 1)
    have h4 := le_max_right 0 (‖w y‖ / ρ - 1)
    have h5 := abs_nonneg (t y)
    simp only [κ]; linarith
  have hμ0 : ∀ y, ‖y - o‖ ≤ 4 * ρ → μ y = 0 := fun y hy => by
    have : ‖y - o‖ / ρ ≤ 4 := by rwa [div_le_iff₀ hρ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hμ1 : ∀ y, 5 * ρ ≤ ‖y - o‖ → μ y = 1 := fun y hy => by
    have : 5 ≤ ‖y - o‖ / ρ := by rwa [le_div_iff₀ hρ]
    simp only [μ]; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
  have hΦh : ∀ y, 5 * ρ ≤ ‖y - o‖ → Φ y = h := fun y hy => by
    simp only [Φ, hμ1 y hy]; simp
  have hΦ0 : ∀ y, Φ y = 0 → y = a ∨ y = b := by
    intro y hy0
    have h1 : ⟪h, Φ y⟫ = ((1 - μ y) * κ y + μ y) * ρ ^ 2 := by
      simp only [Φ, inner_add_right, inner_smul_right, hw, hhh]; ring
    rw [hy0, inner_zero_right] at h1
    have h2 : (1 - μ y) * κ y + μ y = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h (by positivity)
    have h3 : ‖y - o‖ < 4 * ρ := by
      by_contra h4
      have h5 := hfar y (not_lt.1 h4)
      have h6 := hμ y
      nlinarith [h6.1, h6.2]
    have h4 := hμ0 y h3.le
    have h5 : w y = 0 := by
      have : Φ y = w y := by
        have hk : κ y = 0 := by rw [h4] at h2; linarith
        simp only [Φ, hk, h4]; simp
      rw [← this, hy0]
    have h6 : |t y| = 1 := by
      rw [h4] at h2
      simp only [κ, h5, norm_zero, zero_div] at h2
      rw [max_eq_left (by norm_num)] at h2; linarith
    have h7 := hy y
    rw [h5, add_zero] at h7
    rcases (abs_eq zero_le_one).1 h6 with h8 | h8
    · left; rw [h7, h8, hao, one_smul]
    · right; rw [h7, h8, hbo]; module
  -- near `b` the map is a reflection
  let L : E → E := fun v => v - (2 * (⟪h, v⟫ / ρ ^ 2)) • h
  have hLL : ∀ v, L (L v) = v := fun v => by
    have h1 : ⟪h, L v⟫ = -⟪h, v⟫ := by
      simp only [L, inner_sub_right, inner_smul_right, hhh]; field_simp; ring
    change L v - (2 * (⟪h, L v⟫ / ρ ^ 2)) • h = v
    rw [h1]; simp only [L]; module
  have hL0 : L 0 = 0 := by simp [L]
  have hLs : ∀ (s : ℝ) v, L (s • v) = s • L v := fun s v => by
    simp only [L, inner_smul_right, smul_sub, smul_smul]; congr 2; ring
  have hLc : Continuous L := by fun_prop
  have hΦb : ∀ y, ‖y - b‖ < ρ → Φ y = L (y - b) := by
    intro y hyb
    set s := ⟪h, y - b⟫ / ρ ^ 2
    have h1 : y - o = (y - b) - h := by rw [hbo]; abel
    have h2 : t y = s - 1 := by
      have : ⟪h, y - o⟫ = ⟪h, y - b⟫ - ρ ^ 2 := by rw [h1, inner_sub_right, hhh]
      simp only [t, s, this]; field_simp
    have h3 : |s| < 1 := by
      have h4 := abs_real_inner_le_norm h (y - b)
      simp only [s]; rw [abs_div, abs_of_pos (by positivity : 0 < ρ ^ 2), div_lt_one (by positivity)]
      calc _ ≤ ρ * ‖y - b‖ := h4
        _ < ρ * ρ := by gcongr
        _ = ρ ^ 2 := by ring
    have h4 : w y = (y - b) - s • h := by
      simp only [w, h2, h1]; module
    have h5 : ‖w y‖ ≤ ρ := by
      have h6 : ‖w y‖ ^ 2 ≤ ‖y - b‖ ^ 2 := by
        have h7 : y - b = s • h + w y := by rw [h4]; module
        have h8 : ⟪s • h, w y⟫ = 0 := by rw [inner_smul_left, hw]; simp
        rw [h7, norm_add_sq_real, h8]; nlinarith [sq_nonneg ‖s • h‖]
      nlinarith [norm_nonneg (w y), norm_nonneg (y - b)]
    have h6 : κ y = -s := by
      simp only [κ, h2]
      rw [abs_of_neg (by linarith [(abs_lt.1 h3).2]), max_eq_left (by
        rw [sub_nonpos, div_le_one hρ]; exact h5)]; ring
    have h7 : μ y = 0 := hμ0 y (by
      rw [h1]; refine (norm_sub_le _ _).trans ?_; change ‖y - b‖ + ρ ≤ _; linarith)
    simp only [Φ, h6, h7, h4, L]; module
  -- the map on `C`, up to a small change
  set C₇ := C ∩ closedBall o (7 * ρ)
  have hC₇ : IsCompact C₇ := (isCompact_closedBall _ _).inter_left hC
  haveI : CompactSpace C₇ := isCompact_iff_compactSpace.1 hC₇
  obtain ⟨f, hf⟩ := hf
  have hf₇ : IsEmbedding fun z : C₇ => f ⟨z, z.2.1⟩ :=
    hf.comp (IsEmbedding.inclusion inter_subset_left)
  obtain ⟨m, hm, hmΦ⟩ : ∃ m > 0, ∀ y ∈ C₇, m ≤ ‖Φ y‖ := by
    rcases C₇.eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hC₇.exists_isMinOn hne' hΦc.norm.continuousOn
      refine ⟨‖Φ y₀‖, norm_pos_iff.2 fun h => ?_, fun y hy => hmin hy⟩
      rcases hΦ0 y₀ h with rfl | rfl
      · exact ha hy₀.1
      · exact hb hy₀.1
  obtain ⟨p', hp', hdense⟩ := exists_thin_approx hE hf₇ ⟨fun z => Φ z, by fun_prop⟩
    (show 0 < min m (ρ / 4) by positivity)
  obtain ⟨v, hvd, hvh⟩ := hdense.exists_mem_open isOpen_ball ⟨h, mem_ball_self (show 0 < ρ / 4 by positivity)⟩
  haveI : TietzeExtension E := RCLike.instTietzeExtensionTVS (𝕜 := ℝ)
  obtain ⟨D, hD⟩ := (p' - ⟨fun z : C₇ => Φ z, by fun_prop⟩ : C(C₇, E)).exists_restrict_eq hC₇.isClosed
  have hDp : ∀ z : C₇, Φ z + D z = p' z := fun z => by
    have := congrArg (fun g : C(C₇, E) => g z) hD
    change D z = p' z - Φ z at this
    rw [this]; abel
  have hDn : ∀ y ∈ C₇, ‖D y‖ < min m (ρ / 4) := fun y hy => by
    have h1 := hp' ⟨y, hy⟩
    rw [dist_eq_norm, ← hDp ⟨y, hy⟩] at h1
    simpa using h1
  let ν : E → ℝ := fun y => max 0 (min 1 (6 - ‖y - o‖ / ρ))
  have hνc : Continuous ν := by fun_prop
  have hν : ∀ y, ν y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hν1 : ∀ y, ‖y - o‖ ≤ 5 * ρ → ν y = 1 := fun y hy => by
    have : ‖y - o‖ / ρ ≤ 5 := by rwa [div_le_iff₀ hρ]
    simp only [ν]; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
  have hν0 : ∀ y, 6 * ρ ≤ ‖y - o‖ → ν y = 0 := fun y hy => by
    have : 6 ≤ ‖y - o‖ / ρ := by rwa [le_div_iff₀ hρ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let p₁ : E → E := fun y => Φ y + ν y • D y
  have hp₁c : Continuous p₁ := by fun_prop
  let T : Set E := C ∪ {y | 6 * ρ ≤ ‖y - o‖}
  have hT : IsClosed T := hC.union (isClosed_le continuous_const (by fun_prop))
  have hTC : ∀ y ∈ T, ‖y - o‖ < 6 * ρ → y ∈ C₇ := fun y hy h6 => by
    rcases hy with hy | hy
    · exact ⟨hy, by rw [mem_closedBall, dist_eq_norm]; linarith⟩
    · exact absurd hy (not_le.2 h6)
  -- the homotopy, for the parameters `0 ≤ u ≤ 2`
  let H : E × ℝ → E := fun z => (Φ z.1 + (min z.2 1 * ν z.1) • D z.1) +
    (max (z.2 - 1) 0) • (v - p₁ z.1)
  have hHc : Continuous H := by fun_prop
  have hHT : ∀ y ∈ T, ∀ u ∈ Icc (0 : ℝ) 2, H (y, u) ≠ 0 := by
    intro y hyT u hu
    -- near infinity everything is close to `h`
    have hinf : 5 * ρ ≤ ‖y - o‖ → ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ y + (s * ν y) • D y - h‖ < ρ / 4 := by
      intro h5 s hs
      rw [hΦh y h5, add_sub_cancel_left]
      by_cases h6 : 6 * ρ ≤ ‖y - o‖
      · rw [hν0 y h6]; simp; positivity
      · have h7 := (hDn y (hTC y hyT (not_le.1 h6))).trans_le (min_le_right _ _)
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (hν y).1)]
        refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) h7
        exact mul_le_one₀ hs.2 (hν y).1 (hν y).2
    rcases le_total u 1 with h1 | h1
    · have hH : H (y, u) = Φ y + (u * ν y) • D y := by
        simp only [H, min_eq_left h1, max_eq_right (sub_nonpos.2 h1), zero_smul, add_zero]
      rw [hH]
      intro h0'
      by_cases h5 : 5 * ρ ≤ ‖y - o‖
      · have := hinf h5 u ⟨hu.1, h1⟩
        rw [h0', zero_sub, norm_neg] at this
        change ρ < ρ / 4 at this; linarith
      · have hy7 := hTC y hyT (by linarith [not_le.1 h5])
        have h6 := (hDn y hy7).trans_le (min_le_left _ _)
        have h7 := hmΦ y hy7
        have h8 : Φ y = -((u * ν y) • D y) := eq_neg_of_add_eq_zero_left h0'
        rw [h8, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hu.1 (hν y).1)] at h7
        have h9 := mul_le_of_le_one_left (norm_nonneg (D y)) (mul_le_one₀ h1 (hν y).1 (hν y).2)
        linarith
    · set s := u - 1
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by simp only [s]; linarith, by simp only [s]; linarith [hu.2]⟩
      have hH : H (y, u) = (1 - s) • p₁ y + s • v := by
        simp only [H, min_eq_right h1, one_mul]
        rw [max_eq_left (show (0 : ℝ) ≤ u - 1 from hs.1)]
        change p₁ y + s • (v - p₁ y) = _
        module
      rw [hH]
      intro h0'
      by_cases h5 : 5 * ρ ≤ ‖y - o‖
      · have h2 := hinf h5 1 ⟨zero_le_one, le_rfl⟩
        rw [one_mul] at h2
        rw [mem_ball, dist_eq_norm] at hvh
        have h3 : ‖((1 - s) • p₁ y + s • v) - h‖ ≤ ρ / 4 := by
          have : ((1 - s) • p₁ y + s • v) - h = (1 - s) • (p₁ y - h) + s • (v - h) := by module
          rw [this]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (by linarith [hs.2])]
          change (1 - s) * ‖Φ y + ν y • D y - h‖ + s * ‖v - h‖ ≤ _
          nlinarith [hs.1, hs.2]
        rw [h0', zero_sub, norm_neg] at h3
        change ρ ≤ ρ / 4 at h3; linarith
      · have hy7 := hTC y hyT (by linarith [not_le.1 h5])
        have h2 : p₁ y = p' ⟨y, hy7⟩ := by
          rw [← hDp ⟨y, hy7⟩]; simp only [p₁, hν1 y (not_le.1 h5).le, one_smul]
        rw [h2] at h0'
        rcases hs.1.eq_or_lt with h3 | h3
        · rw [← h3] at h0'
          have h4 : p' ⟨y, hy7⟩ = 0 := by simpa using h0'
          have h6 := (hDn y hy7).trans_le (min_le_left _ _)
          have h7 := hmΦ y hy7
          have h8 := hDp ⟨y, hy7⟩
          rw [h4] at h8
          have h9 : Φ y = -D y := eq_neg_of_add_eq_zero_left h8
          rw [h9, norm_neg] at h7; linarith
        · refine hvd ⟨y, hy7⟩ (-((1 - s) / s)) ?_
          have h4 : s • v = -((1 - s) • p' ⟨y, hy7⟩) := eq_neg_of_add_eq_zero_right h0'
          have h5 : v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ h3.ne', one_smul]
          rw [h5, h4, smul_neg, smul_smul, neg_smul]; congr 2; field_simp
  -- an extension without zeros
  let N : Set E := {y | ∀ u ∈ Icc (0 : ℝ) 2, H (y, u) ≠ 0}
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hO : IsOpen {z : E × ℝ | H z ≠ 0} := isOpen_ne_fun hHc continuous_const
    obtain ⟨n₁, n₂, hn₁, -, hyn, hn₂, hnn⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_Icc (a := (0 : ℝ)) (b := 2)) hO (s := {y}) (by
        rintro ⟨x, u⟩ ⟨hx, hu⟩; rw [mem_singleton_iff] at hx; subst hx; exact hy u hu)
    exact mem_of_superset (hn₁.mem_nhds (hyn rfl)) fun x hx u hu => hnn ⟨hx, hn₂ hu⟩
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hT hN.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun y hy => hHT y hy)
  let Q : E → E := fun y => H (y, 2 * χ y)
  have hQc : Continuous Q := by fun_prop
  have hQT : ∀ y ∈ T, Q y = Φ y := fun y hy => by
    have : χ y = 0 := hχ0 hy
    simp only [Q, H, this, mul_zero]
    rw [min_eq_left zero_le_one, max_eq_right (by norm_num)]; simp
  have hv0 : v ≠ 0 := fun h => by
    rw [h, mem_ball, dist_zero_left] at hvh; change ρ < ρ / 4 at hvh; linarith
  have hQ0 : ∀ y, Q y ≠ 0 := fun y => by
    by_cases hy : y ∈ N
    · exact hy _ ⟨by linarith [(hχI y).1], by linarith [(hχI y).2]⟩
    · have : χ y = 1 := hχ1 hy
      have h2 : Q y = v := by
        simp only [Q, H, this, mul_one]
        rw [min_eq_right (by norm_num), max_eq_left (by norm_num)]
        simp only [p₁]; module
      rw [h2]; exact hv0
  -- the map with the only zero `b`
  let Ω : E → E := fun y => if y ∈ U then Q y else Φ y
  have hΩc : Continuous Ω := by
    refine Continuous.if (fun y hy => hQT y (Or.inl (hfrC hy))) hQc hΦc
  have hΩ0 : ∀ y, y ≠ b → Ω y ≠ 0 := fun y hy h => by
    by_cases hyU : y ∈ U
    · simp only [Ω, if_pos hyU] at h; exact hQ0 y h
    · simp only [Ω, if_neg hyU] at h
      rcases hΦ0 y h with rfl | rfl
      · exact hyU haU
      · exact hy rfl
  have hΩh : ∀ y, 6 * ρ ≤ ‖y - o‖ → Ω y = h := fun y hy => by
    have h1 := hΦh y (by linarith)
    by_cases hyU : y ∈ U
    · simp only [Ω, if_pos hyU]; rw [hQT y (Or.inr hy), h1]
    · simp only [Ω, if_neg hyU, h1]
  obtain ⟨ε₀, hε₀, hε₀U⟩ : ∃ ε > 0, ∀ y ∈ ball b ε, y ∉ U := by
    have h1 := (hC.isOpen_compl.pathComponentIn b).mem_nhds (mem_pathComponentIn_self hb)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨ε, hε, fun y hy hyU => hbU (JoinedIn.trans hyU (JoinedIn.symm (h2 hy)))⟩
  set ε := min ε₀ ρ / 2
  have hε : 0 < ε := by positivity
  have hεlt : ε < min ε₀ ρ := by simp only [ε]; linarith [show 0 < min ε₀ ρ by positivity]
  let q : E → E := fun z => b + (ε / ‖z‖ ^ 2) • z
  let r : E → E := fun z => if z = 0 then ε⁻¹ • L h else ε⁻¹ • L (Ω (q z))
  have hqn : ∀ z, z ≠ 0 → ‖q z - b‖ = ε / ‖z‖ := fun z hz => by
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    simp only [q, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hinj : ∀ x, x ≠ 0 → ε⁻¹ • L x ≠ 0 := fun x hx h => by
    have h1 : L x = 0 := (smul_eq_zero.1 h).resolve_left (inv_ne_zero hε.ne')
    exact hx (by rw [← hLL x, h1, hL0])
  refine no_extension (r := r) ?_ (fun z _ => ?_) fun z hz => ?_
  · refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun z => ?_)
    by_cases hz : z = 0
    · subst hz
      have h1 : r =ᶠ[𝓝 0] fun _ => ε⁻¹ • L h := by
        filter_upwards [ball_mem_nhds (0 : E) (show 0 < ε / (7 * ρ) by positivity)] with z hz
        by_cases hz0 : z = 0
        · simp only [r, if_pos hz0]
        · simp only [r, if_neg hz0]
          rw [hΩh (q z)]
          have h2 := hqn z hz0
          have h3 : 7 * ρ ≤ ε / ‖z‖ := by
            rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hz
            rw [le_div_iff₀ (norm_pos_iff.2 hz0)]; linarith
          have h4 : q z - o = (q z - b) - h := by rw [hbo]; abel
          rw [h4]
          have h5 := norm_sub_norm_le (q z - b) h
          change ‖q z - b‖ - ρ ≤ _ at h5
          linarith
      exact (continuousAt_const).congr h1.symm
    · have h1 : r =ᶠ[𝓝 z] fun z => ε⁻¹ • L (Ω (q z)) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with y hy
        simp only [r, if_neg hy]
      have h2 : ContinuousAt q z := by
        have h3 : (‖z‖ ^ 2 : ℝ) ≠ 0 := by have := norm_pos_iff.2 hz; positivity
        have h4 : ContinuousAt (fun z : E => ε / ‖z‖ ^ 2) z :=
          continuousAt_const.div (by fun_prop) h3
        exact continuousAt_const.add (h4.smul continuousAt_id)
      refine ContinuousAt.congr ?_ h1.symm
      exact continuousAt_const.smul (hLc.continuousAt.comp (hΩc.continuousAt.comp h2))
  · by_cases hz0 : z = 0
    · simp only [r, if_pos hz0]; exact hinj h h0
    · simp only [r, if_neg hz0]
      refine hinj _ (hΩ0 _ fun h => ?_)
      have h1 := hqn z hz0
      rw [h, sub_self, norm_zero] at h1
      have : 0 < ε / ‖z‖ := by have := norm_pos_iff.2 hz0; positivity
      linarith
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 : q z - b = ε • z := by simp only [q, hz]; simp
    have h2 : ‖q z - b‖ = ε := by rw [hqn z hz0, hz, div_one]
    have h3 : q z ∉ U := hε₀U _ (by
      rw [mem_ball, dist_eq_norm, h2]; exact hεlt.trans_le (min_le_left _ _))
    simp only [r, if_neg hz0, Ω, if_neg h3]
    rw [hΦb _ (by rw [h2]; exact hεlt.trans_le (min_le_right _ _)), h1, hLs, hLs, hLL, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]

/-- A closed set that embeds in a circle has empty interior. -/
theorem ball_not_subset (hE : 3 ≤ finrank ℝ E) {C : Set E} (hC : IsClosed C)
    (hf : ∃ f : C → S1, IsEmbedding f) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) :
    (O \ C).Nonempty := by
  by_contra hempty
  have hOC : O ⊆ C := diff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hempty)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  -- a sphere in `C` would not separate
  have hS : sphere x (ε / 2) ⊆ C := fun y hy => hOC (hεO (by
    rw [mem_sphere] at hy; rw [mem_ball, hy]; linarith))
  obtain ⟨f, hf⟩ := hf
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨z, hz⟩ := exists_norm_eq E (show 0 ≤ ε by positivity)
  have hj : JoinedIn (sphere x (ε / 2))ᶜ x (x + z) := joinedIn_compl hE isClosed_sphere
    ⟨_, hf.comp (IsEmbedding.inclusion hS)⟩ (by simp; positivity)
    (by simp [hz]; intro h; linarith)
  obtain ⟨γ, hγ⟩ := hj
  have hc : Continuous fun t => dist (γ t) x := by fun_prop
  obtain ⟨t, ht⟩ : ε / 2 ∈ range fun t => dist (γ t) x := by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ⟨1, ?_⟩
    · simp; positivity
    · simp [hz]; linarith
  exact hγ t ht

/-- An embedding pulls the condition on `C` back. -/
theorem embeds_preimage {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {φ : X → M}
    (hφ : IsEmbedding φ) {C : Set M} (hf : ∃ f : C → S1, IsEmbedding f) :
    ∃ f : ↥(φ ⁻¹' C) → S1, IsEmbedding f := by
  obtain ⟨f, hf⟩ := hf
  exact ⟨_, hf.comp ((hφ.comp IsEmbedding.subtypeVal).codRestrict C fun x => x.2)⟩

/-- (T7) in an open subset homeomorphic to `ℝⁿ`. -/
theorem isPathConnected_range_diff (hE : 3 ≤ finrank ℝ E) {M : Type*} [TopologicalSpace M] {φ : E → M}
    (hφ : IsOpenEmbedding φ) {C : Set M} (hC : IsClosed (φ ⁻¹' C))
    (hf : ∃ f : ↥(φ ⁻¹' C) → S1, IsEmbedding f) : IsPathConnected (range φ \ C) := by
  obtain ⟨x, -, hx⟩ := ball_not_subset hE hC hf isOpen_univ ⟨0, mem_univ _⟩
  have h1 : IsPathConnected (φ ⁻¹' C)ᶜ := ⟨x, hx, fun {_} hy => joinedIn_compl hE hC hf hx hy⟩
  have h2 := h1.image hφ.continuous
  convert h2 using 1
  ext y; constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩

/-- **(T7) for an arc in a ball of `ℝᵐ`**, `m ≥ 3`. -/
theorem ball_diff_arc (m : ℕ) (hm : 3 ≤ m) (α : Set (EuclideanSpace ℝ (Fin m))) (hα : IsArc α)
    (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) (hr : 0 < r) : IsPathConnected (Metric.ball c r \ α) := by
  have hcl : IsClosed α := by
    obtain ⟨g, hg, rfl⟩ := hα; exact (isCompact_range hg.continuous).isClosed
  let e := OpenPartialHomeomorph.univBall c r
  have he : IsOpenEmbedding e := e.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source c r)
  have hr' : range e = Metric.ball c r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source c r, e.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target c hr]
  rw [← hr']
  exact isPathConnected_range_diff (by simpa using hm) he (hcl.preimage he.continuous)
    (embeds_preimage he.isEmbedding (arc_embeds hα))

/-- **(T7)**: a closed subset of a connected 3-manifold `M` that embeds in a circle does not separate
`M`. -/
theorem nonSeparation (M : Type*) [TopologicalSpace M] [Manifold3 M] [ConnectedSpace M] (C : Set M)
    (hC : IsClosed C) (hf : ∃ f : C → S1, IsEmbedding f) : IsPathConnected (Cᶜ) := by
  have hE : 3 ≤ finrank ℝ E3 := by simp
  have hchart : ∀ x : M, ∃ φ : E3 → M, IsOpenEmbedding φ ∧ x ∈ range φ := fun x => by
    obtain ⟨e, he⟩ := Manifold3.exists_chart x
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source he)
    let u := OpenPartialHomeomorph.univBall (e x) r
    have hu : ∀ z, u z ∈ e.target := fun z => hrt (by
      rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
      exact u.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _))
    let k := u.trans e.symm
    have hk : k.source = univ := by
      ext z; simp only [k, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_univ,
        iff_true]
      exact ⟨by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _, hu z⟩
    refine ⟨k, k.to_isOpenEmbedding hk, 0, ?_⟩
    change e.symm (u 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero]; exact e.left_inv he
  choose φ hφ hxφ using hchart
  have hp : ∀ x, IsPathConnected (range (φ x) \ C) := fun x =>
    isPathConnected_range_diff hE (hφ x) (hC.preimage (hφ x).continuous)
      (embeds_preimage (hφ x).isEmbedding hf)
  have hemp : ∀ O : Set M, IsOpen O → O.Nonempty → (O \ C).Nonempty := by
    rintro O hO ⟨x, hx⟩
    obtain ⟨z, hz⟩ := hxφ x
    obtain ⟨y, hy1, hy2⟩ := ball_not_subset hE (hC.preimage (hφ x).continuous)
      (embeds_preimage (hφ x).isEmbedding hf) (hO.preimage (hφ x).continuous)
      ⟨z, by rw [mem_preimage, hz]; exact hx⟩
    exact ⟨φ x y, hy1, hy2⟩
  obtain ⟨a, -, ha⟩ := hemp univ isOpen_univ univ_nonempty
  -- the points whose chart is joined to `a`
  have step : ∀ x x', x' ∈ range (φ x) → ((∃ y ∈ range (φ x) \ C, JoinedIn Cᶜ a y) ↔
      ∃ y ∈ range (φ x') \ C, JoinedIn Cᶜ a y) := by
    intro x x' hx'
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hemp (range (φ x) ∩ range (φ x'))
      ((hφ x).isOpen_range.inter (hφ x').isOpen_range) ⟨x', hx', hxφ x'⟩
    have aux : ∀ x, y ∈ range (φ x) → ((∃ y ∈ range (φ x) \ C, JoinedIn Cᶜ a y) ↔ JoinedIn Cᶜ a y) :=
      fun x hx => ⟨fun ⟨z, hz, h⟩ => h.trans (((hp x).joinedIn z hz y ⟨hx, hy3⟩).mono fun _ h => h.2),
        fun h => ⟨y, ⟨hx, hy3⟩, h⟩⟩
    rw [aux x hy1, aux x' hy2]
  set G : Set M := {x | ∃ y ∈ range (φ x) \ C, JoinedIn Cᶜ a y}
  have hG : IsClopen G := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · exact mem_of_superset ((hφ x).isOpen_range.mem_nhds (hxφ x)) fun x' hx' h =>
        hx ((step x x' hx').2 h)
    · exact mem_of_superset ((hφ x).isOpen_range.mem_nhds (hxφ x)) fun x' hx' =>
        (step x x' hx').1 hx
  have hGu : G = univ := hG.eq_univ ⟨a, a, ⟨hxφ a, ha⟩, JoinedIn.refl ha⟩
  refine ⟨a, ha, fun {y} hy => ?_⟩
  obtain ⟨z, hz, h⟩ : y ∈ G := hGu ▸ mem_univ y
  exact h.trans (((hp y).joinedIn z hz y ⟨hxφ y, hy⟩).mono fun _ h => h.2)

/-- (T7) for a connected open subset `D` of a 3-manifold and a closed set that embeds in the
circle: `D ∖ C` is path connected. -/
theorem isPathConnected_diff {M : Type*} [TopologicalSpace M] [Manifold3 M]
    {D C : Set M} (hD : IsOpen D) (hDc : IsConnected D) (hC : IsClosed C)
    (hf : ∃ f : C → S1, IsEmbedding f) : IsPathConnected (D \ C) := by
  obtain ⟨f, hf⟩ := hf
  haveI := Manifold3.of_isOpen hD
  haveI : ConnectedSpace D := isConnected_iff_connectedSpace.1 hDc
  have h1 := nonSeparation D (Subtype.val ⁻¹' C) (hC.preimage continuous_subtype_val)
    ⟨fun x => f ⟨x.1, x.2⟩, hf.comp (by
      have : IsEmbedding (fun x : D => (x : M)) := IsEmbedding.subtypeVal
      refine ⟨⟨?_⟩, fun a b hab => Subtype.ext (Subtype.ext (by simpa using hab))⟩
      have e1 : IsInducing (fun x : (Subtype.val ⁻¹' C : Set D) => ((x : D) : M)) :=
        IsInducing.subtypeVal.comp IsInducing.subtypeVal
      have e2 : IsInducing (fun x : C => (x : M)) := IsInducing.subtypeVal
      rw [e1.eq_induced, e2.eq_induced, induced_compose]; rfl)⟩
  have h2 := h1.image continuous_subtype_val
  convert h2 using 1
  ext x; constructor
  · rintro ⟨h3, h4⟩; exact ⟨⟨x, h3⟩, h4, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩

end BingProblem
