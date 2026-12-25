module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Effros' theorem

Proved here (no outside theorem), by the argument of J. van Mill, for actions on compact metrizable
spaces. -/

public section

open Set Topology Filter Metric

noncomputable section

namespace BingProblem

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [TopologicalSpace X] [T2Space X] [BaireSpace X] [Nonempty X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]

/-- The closure of `U x` is a neighbourhood of `x`. -/
theorem closure_smul_mem_nhds {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (x : X) :
    closure ((fun g : G => g • x) '' U) ∈ 𝓝 x := by
  obtain ⟨V, hVo, hV1, hVU⟩ := exists_open_nhds_one_split hU
  set W : Set G := V ∩ V⁻¹
  have hWo : IsOpen W := hVo.inter hVo.inv
  have hW1 : (1 : G) ∈ W := ⟨hV1, by simpa using hV1⟩
  set K := closure ((fun g : G => g • x) '' W)
  -- countably many translates of `K` cover `X`
  let d : ℕ → G := TopologicalSpace.denseSeq G
  have hcov : ⋃ n, (fun y : X => d n • y) '' K = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq G).exists_mem_open
      (hWo.inv.preimage (continuous_const_mul g⁻¹) : IsOpen ((fun h => g⁻¹ * h) ⁻¹' W⁻¹))
      ⟨g, by simpa using hW1⟩
    refine mem_iUnion.2 ⟨n, ((d n)⁻¹ * g) • x, subset_closure ⟨_, ?_, rfl⟩, ?_⟩
    · have : (g⁻¹ * d n)⁻¹ ∈ W := hn
      simpa using this
    · change d n • ((d n)⁻¹ * g) • x = g • x
      rw [smul_smul, mul_inv_cancel_left]
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (fun n => by
    exact (Homeomorph.smul (d n)).isClosedMap _ isClosed_closure) hcov
  have hKi : (interior K).Nonempty := by
    have h1 : interior ((fun y : X => d n • y) '' K) = (fun y : X => d n • y) '' interior K :=
      ((Homeomorph.smul (d n)).image_interior K).symm
    rw [h1] at hn; exact hn.of_image
  obtain ⟨y, hy, w, hw, rfl⟩ : (interior K ∩ (fun g : G => g • x) '' W).Nonempty := by
    obtain ⟨z, hz⟩ := hKi
    exact mem_closure_iff.1 (interior_subset hz) _ isOpen_interior hz
  have h2 : (fun y : X => w • y) ⁻¹' interior K ∈ 𝓝 x :=
    (isOpen_interior.preimage (continuous_const_smul w)).mem_nhds hy
  refine mem_of_superset h2 fun y hy => ?_
  have h3 : w • y ∈ K := interior_subset hy
  have h4 : y = w⁻¹ • (w • y) := (inv_smul_smul w y).symm
  rw [h4]
  have h5 := image_closure_subset_closure_image (continuous_const_smul (T := X) w⁻¹) ⟨_, h3, rfl⟩
  refine closure_mono ?_ h5
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨w⁻¹ * g, hVU _ hw.2 _ hg.1, (smul_smul _ _ _).symm⟩

end

/-- **Effros' theorem.** A transitive continuous action of a Polish group on a compact metrizable
space is micro-transitive. (Effros 1965; the proof follows J. van Mill, Amer. Math. Monthly 111
(2004).) -/
theorem effros (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X) {N : Set G}
    (hN : N ∈ 𝓝 (1 : G)) : (fun g : G => g • x) '' N ∈ 𝓝 x := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable G
  haveI : Nonempty X := ⟨x⟩
  -- balls around any `p`
  have hball : ∀ (p : G) (ε : ℝ), 0 < ε → ∀ z : X,
      closure ((fun g : G => g • z) '' ball p ε) ∈ 𝓝 (p • z) := by
    intro p ε hε z
    have h1 : (fun g : G => g * p) ⁻¹' ball p ε ∈ 𝓝 (1 : G) := by
      have : ContinuousAt (fun g : G => g * p) 1 := by fun_prop
      exact this (by change ball p ε ∈ 𝓝 ((1 : G) * p); rw [one_mul]; exact ball_mem_nhds p hε)
    refine mem_of_superset (closure_smul_mem_nhds h1 (p • z)) (closure_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g * p, hg, (smul_smul _ _ _).symm⟩
  let Inv : ℝ → G → G → X → Prop := fun ε p q y =>
    q • y ∈ interior (closure ((fun g : G => g • x) '' ball p ε))
  have half : ∀ (p : G) (z : X) (O : Set X) (ε : ℝ) (z' : X), IsOpen O → z' ∈ O →
      z' ∈ interior (closure ((fun g : G => g • z) '' ball p ε)) → ∃ p' ∈ ball p ε, p' • z ∈ O := by
    intro p z O ε z' hO hz' hi
    obtain ⟨_, hw, p', hp', rfl⟩ := mem_closure_iff.1 (interior_subset hi) O hO hz'
    exact ⟨p', hp', hw⟩
  have step : ∀ y ε p q, 0 < ε → Inv ε p q y → ∃ p' q', dist p p' < ε ∧ dist q q' < ε ∧
      Inv (ε / 2) p' q' y ∧ dist (q' • y) (p' • x) < ε := by
    intro y ε p q hε h
    obtain ⟨p', hp', h1, h2⟩ := half p x
      (interior (closure ((fun g : G => g • y) '' ball q ε)) ∩ ball (q • y) ε) ε (q • y)
      (isOpen_interior.inter isOpen_ball)
      ⟨mem_interior_iff_mem_nhds.2 (hball q ε hε y), mem_ball_self hε⟩ h
    obtain ⟨q', hq', h3, h4⟩ := half q y
      (interior (closure ((fun g : G => g • x) '' ball p' (ε / 2))) ∩ ball (p' • x) ε) ε (p' • x)
      (isOpen_interior.inter isOpen_ball)
      ⟨mem_interior_iff_mem_nhds.2 (hball p' _ (by positivity) x), mem_ball_self hε⟩ h1
    exact ⟨p', q', mem_ball'.1 hp', mem_ball'.1 hq', h3, h4⟩
  -- the size of the first step
  obtain ⟨r, hr, hrN⟩ : ∃ r > 0, ∀ p q : G, dist p 1 < r → dist q 1 < r → q⁻¹ * p ∈ N := by
    have h1 : ContinuousAt (fun z : G × G => z.2⁻¹ * z.1) (1, 1) := by fun_prop
    have h2 := h1 (show N ∈ 𝓝 ((1 : G)⁻¹ * 1) by simpa using hN)
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 h2
    exact ⟨r, hr, fun p q hp hq => h3 (show (p, q) ∈ ball ((1 : G), (1 : G)) r from by
      rw [mem_ball, Prod.dist_eq]; exact max_lt hp hq)⟩
  set ε := r / 3
  have hε : 0 < ε := by positivity
  have h1 := hball 1 ε hε x
  rw [one_smul] at h1
  refine mem_of_superset (interior_mem_nhds.2 h1) fun y hy => ?_
  -- the two sequences
  choose! P Q hP hQ hI hd using step y
  let s : ℕ → G × G := fun n => n.rec (1, 1) fun n z => (P (ε / 2 ^ n) z.1 z.2, Q (ε / 2 ^ n) z.1 z.2)
  have hinv : ∀ n, Inv (ε / 2 ^ n) (s n).1 (s n).2 y := by
    intro n
    induction n with
    | zero => simpa [s, Inv] using hy
    | succ n ih =>
      have := hI (ε / 2 ^ n) (s n).1 (s n).2 (by positivity) ih
      rwa [div_div, ← pow_succ] at this
  have hs1 : ∀ n, dist (s n).1 (s (n + 1)).1 ≤ 2 * ε / 2 / 2 ^ n := fun n => by
    have := (hP _ _ _ (by positivity) (hinv n)).le
    rwa [mul_div_cancel_left₀ _ (two_ne_zero)]
  have hs2 : ∀ n, dist (s n).2 (s (n + 1)).2 ≤ 2 * ε / 2 / 2 ^ n := fun n => by
    have := (hQ _ _ _ (by positivity) (hinv n)).le
    rwa [mul_div_cancel_left₀ _ (two_ne_zero)]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hs1)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hs2)
  have hp1 : dist p 1 < r := by
    have := dist_le_of_le_geometric_two_of_tendsto₀ hs1 hp
    rw [dist_comm]; refine this.trans_lt ?_; simp only [ε]; linarith
  have hq1 : dist q 1 < r := by
    have := dist_le_of_le_geometric_two_of_tendsto₀ hs2 hq
    rw [dist_comm]; refine this.trans_lt ?_; simp only [ε]; linarith
  have heq : q • y = p • x := by
    have h2 : Tendsto (fun n => dist ((s (n + 1)).2 • y) ((s (n + 1)).1 • x)) atTop
        (𝓝 (dist (q • y) (p • x))) :=
      ((((tendsto_add_atTop_iff_nat 1).2 hq).smul_const y).dist
        (((tendsto_add_atTop_iff_nat 1).2 hp).smul_const x))
    have h3 : Tendsto (fun n : ℕ => ε / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ε
      simpa [div_eq_mul_inv] using this
    have h4 := le_of_tendsto_of_tendsto' h2 h3 fun n =>
      (hd _ _ _ (by positivity) (hinv n)).le
    exact dist_le_zero.1 h4
  refine ⟨q⁻¹ * p, hrN p q hp1 hq1, ?_⟩
  change (q⁻¹ * p) • x = y
  rw [mul_smul, ← heq, inv_smul_smul]

end BingProblem
