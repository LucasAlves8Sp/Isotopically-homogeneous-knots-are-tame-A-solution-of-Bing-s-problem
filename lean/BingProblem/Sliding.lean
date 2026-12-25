module

public import BingProblem.Main
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Theorem B: sliding `K` along itself in a tube that shrinks towards the wild points
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- The plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The data of the tube: `J = K ∖ Wd`, `φ : J × D² → ℝ³ ∖ Wd`, and the thickness `lam`. -/
structure SlideTube (K Wd : Set E3) where
  φ : ↥(K \ Wd) × Disk2 → ↥(Wdᶜ)
  emb : IsClosedEmbedding φ
  core : ∀ v, (φ (v, ⟨0, by simp⟩) : E3) = v
  opn : IsOpen (φ '' {z | ‖(z.2 : E2)‖ < 1})
  lam : C(↥(K \ Wd), ℝ)
  lam_pos : ∀ v, 0 < lam v
  lam_le : ∀ v, lam v ≤ 1
  thin : ∀ v (z : Disk2), ‖(z : E2)‖ ≤ lam v → ∀ w ∈ Wd, 2 * dist (φ (v, z) : E3) v ≤ dist (v : E3) w

/-- The function `lam` of the paper exists (partition of unity). -/
theorem exists_slideTube {K Wd : Set E3} (hW : IsClosed Wd) (φ : ↥(K \ Wd) × Disk2 → ↥(Wdᶜ))
    (emb : IsClosedEmbedding φ) (core : ∀ v, (φ (v, ⟨0, by simp⟩) : E3) = v)
    (opn : IsOpen (φ '' {z | ‖(z.2 : E2)‖ < 1})) : Nonempty (SlideTube K Wd) := by
  let S : ↥(K \ Wd) → Set ℝ := fun v => {s | 0 < s ∧ s ≤ 1 ∧ ∀ z : Disk2, ‖(z : E2)‖ ≤ s →
    ∀ w ∈ Wd, 2 * dist (φ (v, z) : E3) v ≤ dist (v : E3) w}
  have hconv : ∀ v, Convex ℝ (S v) := by
    intro v
    refine Set.OrdConnected.convex ⟨fun s hs t ht u hu => ?_⟩
    exact ⟨hs.1.trans_le hu.1, hu.2.trans ht.2.1, fun z hz => ht.2.2 z (hz.trans hu.2)⟩
  have hloc : ∀ v₀, ∃ c : ℝ, ∀ᶠ v in 𝓝 v₀, c ∈ S v := by
    intro v₀
    obtain ⟨d, hd, hdW⟩ := Metric.isOpen_iff.1 hW.isOpen_compl _ v₀.2.2
    have hdW' : ∀ w ∈ Wd, d ≤ dist (v₀ : E3) w := fun w hw => by
      by_contra h
      exact hdW (by rw [mem_ball, dist_comm]; exact not_le.1 h) hw
    have hc : ContinuousAt (fun q : ↥(K \ Wd) × Disk2 => dist (φ q : E3) q.1)
        (v₀, ⟨0, by simp⟩) := by
      have := emb.continuous; fun_prop
    have h1 : ∀ᶠ q in 𝓝 ((v₀, ⟨0, by simp⟩) : ↥(K \ Wd) × Disk2), dist (φ q : E3) q.1 < d / 4 :=
      hc.eventually_lt continuousAt_const (by simp only [core, dist_self]; linarith)
    rw [nhds_prod_eq] at h1
    obtain ⟨V, hV, D, hD, hVD⟩ := Filter.mem_prod_iff.1 h1
    obtain ⟨c, hc0, hcD⟩ := Metric.mem_nhds_iff.1 hD
    refine ⟨min (c / 2) 1, ?_⟩
    have h2 : ∀ᶠ v : ↥(K \ Wd) in 𝓝 v₀, dist v v₀ < d / 2 := ball_mem_nhds _ (half_pos hd)
    filter_upwards [hV, h2] with v hv hv2
    refine ⟨lt_min (half_pos hc0) one_pos, min_le_right _ _, fun z hz w hw => ?_⟩
    have hzD : z ∈ D := hcD (by
      rw [mem_ball, Subtype.dist_eq, dist_zero_right]
      calc ‖(z : E2)‖ ≤ c / 2 := hz.trans (min_le_left _ _)
        _ < c := half_lt_self hc0)
    have h3 : dist (φ (v, z) : E3) v < d / 4 := hVD (mk_mem_prod hv hzD)
    have h4 := hdW' w hw
    have h5 : dist (v₀ : E3) w ≤ dist (v₀ : E3) v + dist (v : E3) w := dist_triangle _ _ _
    have h6 : dist (v₀ : E3) v < d / 2 := by rw [dist_comm]; exact hv2
    linarith
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  exact ⟨⟨φ, emb, core, opn, g, fun v => (hg v).1, fun v => (hg v).2.1, fun v => (hg v).2.2⟩⟩

/-- A path of homeomorphisms of `K` that starts at the identity and fixes `Wd` pointwise. -/
structure SlidePath (K Wd : Set E3) where
  k : I → K → K
  cont : Continuous fun z : I × K => k z.1 z.2
  zero : ∀ x, k 0 x = x
  fix : ∀ t (x : K), (x : E3) ∈ Wd → k t x = x
  off : ∀ t (x : K), (x : E3) ∉ Wd → (k t x : E3) ∉ Wd

namespace SlideTube
variable {K Wd : Set E3} (T : SlideTube K Wd) (P : SlidePath K Wd)

/-- The time `t (1 - |z|/λ(v))₊`. -/
def time (t : I) (q : ↥(K \ Wd) × Disk2) : I :=
  ⟨t * max 0 (1 - ‖(q.2 : E2)‖ / T.lam q.1), mul_nonneg t.2.1 (le_max_left _ _), by
    have h1 : 0 ≤ ‖(q.2 : E2)‖ / T.lam q.1 := div_nonneg (norm_nonneg _) (T.lam_pos _).le
    have h2 : max 0 (1 - ‖(q.2 : E2)‖ / T.lam q.1) ≤ 1 := max_le zero_le_one (by linarith)
    nlinarith [t.2.1, t.2.2, le_max_left 0 (1 - ‖(q.2 : E2)‖ / T.lam q.1)]⟩

theorem time_cont : Continuous fun z : I × (↥(K \ Wd) × Disk2) => T.time z.1 z.2 := by
  have h : ∀ z : I × (↥(K \ Wd) × Disk2), T.lam z.2.1 ≠ 0 := fun z => (T.lam_pos _).ne'
  unfold time
  refine Continuous.subtype_mk ?_ _
  refine Continuous.mul (by fun_prop) (continuous_const.max (continuous_const.sub ?_))
  exact Continuous.div (by fun_prop) (by fun_prop) h

theorem time_far {t : I} {q : ↥(K \ Wd) × Disk2} (h : T.lam q.1 ≤ ‖(q.2 : E2)‖) : T.time t q = 0 := by
  apply Subtype.ext
  have : 1 ≤ ‖(q.2 : E2)‖ / T.lam q.1 := (one_le_div (T.lam_pos _)).2 h
  simp only [time]
  rw [max_eq_left (by linarith)]; simp

/-- The point `k_s v`. -/
def base (t : I) (q : ↥(K \ Wd) × Disk2) : ↥(K \ Wd) :=
  ⟨P.k (T.time t q) ⟨q.1, q.1.2.1⟩, (P.k _ _).2, P.off _ _ q.1.2.2⟩

theorem base_cont : Continuous fun z : I × (↥(K \ Wd) × Disk2) => T.base P z.1 z.2 := by
  refine Continuous.subtype_mk (continuous_subtype_val.comp (P.cont.comp
    (T.time_cont.prodMk ?_))) _
  exact Continuous.subtype_mk (by fun_prop) _

theorem base_far {t : I} {q : ↥(K \ Wd) × Disk2} (h : T.lam q.1 ≤ ‖(q.2 : E2)‖) :
    T.base P t q = q.1 := by
  apply Subtype.ext
  simp only [base, T.time_far h, P.zero]

/-- The slide in the coordinates of the tube. -/
def slide (t : I) (q : ↥(K \ Wd) × Disk2) : ↥(K \ Wd) × Disk2 :=
  (T.base P t q, ⟨(T.lam (T.base P t q) / T.lam q.1) • (q.2 : E2), by
    have h1 := T.lam_pos q.1
    have h2 := T.lam_pos (T.base P t q)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h2 h1)]
    by_cases h : T.lam q.1 ≤ ‖(q.2 : E2)‖
    · rw [T.base_far P h, div_self h1.ne', one_mul]; exact mem_closedBall_zero_iff.1 q.2.2
    · have h3 : ‖(q.2 : E2)‖ / T.lam q.1 ≤ 1 := (div_le_one h1).2 (not_le.1 h).le
      calc T.lam (T.base P t q) / T.lam q.1 * ‖(q.2 : E2)‖
          = T.lam (T.base P t q) * (‖(q.2 : E2)‖ / T.lam q.1) := by ring
        _ ≤ 1 * 1 := mul_le_mul (T.lam_le _) h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1⟩)

theorem slide_cont : Continuous fun z : I × (↥(K \ Wd) × Disk2) => T.slide P z.1 z.2 := by
  have h : ∀ z : I × (↥(K \ Wd) × Disk2), T.lam z.2.1 ≠ 0 := fun z => (T.lam_pos _).ne'
  have hb := T.base_cont P
  refine hb.prodMk (Continuous.subtype_mk (Continuous.smul (Continuous.div ?_ (by fun_prop) h)
    (by fun_prop)) _)
  exact T.lam.continuous.comp hb

theorem slide_far {t : I} {q : ↥(K \ Wd) × Disk2} (h : T.lam q.1 ≤ ‖(q.2 : E2)‖) :
    T.slide P t q = q := by
  refine Prod.ext (T.base_far P h) (Subtype.ext ?_)
  simp only [slide]
  rw [T.base_far P h, div_self (T.lam_pos _).ne', one_smul]

theorem slide_core (t : I) (v : ↥(K \ Wd)) : (T.slide P t (v, ⟨0, by simp⟩)).2 = ⟨0, by simp⟩ ∧
    ((T.slide P t (v, ⟨0, by simp⟩)).1 : E3) = P.k t ⟨v, v.2.1⟩ := by
  constructor
  · apply Subtype.ext; simp [slide]
  · simp only [slide, base]
    have : T.time t (v, ⟨0, by simp⟩) = t := by apply Subtype.ext; simp [time]
    rw [this]

/-- Relative radius is preserved. -/
theorem slide_ratio (t : I) (q : ↥(K \ Wd) × Disk2) :
    ‖((T.slide P t q).2 : E2)‖ / T.lam (T.slide P t q).1 = ‖(q.2 : E2)‖ / T.lam q.1 := by
  have h1 := T.lam_pos q.1
  have h2 := T.lam_pos (T.base P t q)
  simp only [slide]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h2 h1)]
  field_simp

theorem slide_near {t : I} {q : ↥(K \ Wd) × Disk2} (h : ‖(q.2 : E2)‖ ≤ T.lam q.1) :
    ‖((T.slide P t q).2 : E2)‖ ≤ T.lam (T.slide P t q).1 := by
  have h1 := T.slide_ratio P t q
  rw [← div_le_one (T.lam_pos _), h1, div_le_one (T.lam_pos _)]; exact h

theorem slide_inverse {P' : SlidePath K Wd} (hP : ∀ t x, P'.k t (P.k t x) = x) (t : I)
    (q : ↥(K \ Wd) × Disk2) : T.slide P' t (T.slide P t q) = q := by
  have ht : T.time t (T.slide P t q) = T.time t q := by
    apply Subtype.ext; simp only [time]; rw [T.slide_ratio]
  have hb : T.base P' t (T.slide P t q) = q.1 := by
    apply Subtype.ext
    simp only [base]; rw [ht]
    exact congrArg Subtype.val (hP (T.time t q) ⟨q.1, q.1.2.1⟩)
  refine Prod.ext hb (Subtype.ext ?_)
  change (T.lam (T.base P' t (T.slide P t q)) / T.lam (T.slide P t q).1) •
    ((T.slide P t q).2 : E2) = q.2
  rw [hb]
  have h1 := (T.lam_pos q.1).ne'
  have h2 := (T.lam_pos (T.base P t q)).ne'
  simp only [slide, smul_smul]
  rw [show T.lam q.1 / T.lam (T.base P t q) * (T.lam (T.base P t q) / T.lam q.1) = 1 by
    field_simp, one_smul]

/-- The slide on `ℝ³ ∖ Wd`. -/
def omega (t : I) (x : ↥(Wdᶜ)) : ↥(Wdᶜ) := by
  classical
  exact if h : ∃ q, T.φ q = x then T.φ (T.slide P t h.choose) else x

theorem omega_tube (t : I) (q : ↥(K \ Wd) × Disk2) : T.omega P t (T.φ q) = T.φ (T.slide P t q) := by
  have h : ∃ q', T.φ q' = T.φ q := ⟨q, rfl⟩
  unfold omega; rw [dif_pos h, T.emb.injective h.choose_spec]

/-- The open tube `{|z| < λ(v)}`. -/
def core' : Set ↥(Wdᶜ) := T.φ '' {q | ‖(q.2 : E2)‖ < T.lam q.1}

theorem omega_off (t : I) {x : ↥(Wdᶜ)} (h : x ∉ T.core') : T.omega P t x = x := by
  by_cases hx : ∃ q, T.φ q = x
  · obtain ⟨q, rfl⟩ := hx
    rw [omega_tube, T.slide_far P (not_lt.1 fun h' => h ⟨q, h', rfl⟩)]
  · unfold omega; rw [dif_neg hx]

theorem core'_open : IsOpen T.core' := by
  have h1 : IsOpen {q : ↥(K \ Wd) × Disk2 | ‖(q.2 : E2)‖ < T.lam q.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨Q, hQ, hQe⟩ := T.emb.isEmbedding.isInducing.isOpen_iff.1 h1
  have : T.core' = Q ∩ T.φ '' {z | ‖(z.2 : E2)‖ < 1} := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, q, lt_of_lt_of_le hq (T.lam_le _), rfl⟩
      have : q ∈ T.φ ⁻¹' Q := hQe ▸ hq
      exact this
    · rintro ⟨h2, q, -, rfl⟩
      have : q ∈ T.φ ⁻¹' Q := h2
      rw [hQe] at this; exact ⟨q, this, rfl⟩
  rw [this]; exact hQ.inter T.opn

theorem omega_cont : Continuous fun z : I × ↥(Wdᶜ) => T.omega P z.1 z.2 := by
  rw [← continuousOn_univ]
  refine contOn_closed_cover (A := {z : I × ↥(Wdᶜ) | z.2 ∈ range T.φ})
    (B := {z : I × ↥(Wdᶜ) | z.2 ∉ T.core'}) (T.emb.isClosed_range.preimage continuous_snd)
    ((T.core'_open.preimage continuous_snd).isClosed_compl) (fun z _ => ?_) ?_ ?_
  · by_cases h : z.2 ∈ T.core'
    · obtain ⟨q, -, hq⟩ := h; exact Or.inl ⟨q, hq⟩
    · exact Or.inr h
  · rw [univ_inter, continuousOn_iff_continuous_domRestrict]
    let e := T.emb.isEmbedding.toHomeomorph
    have h1 : Continuous fun z : {z : I × ↥(Wdᶜ) | z.2 ∈ range T.φ} =>
        T.φ (T.slide P z.1.1 (e.symm ⟨z.1.2, z.2⟩)) :=
      T.emb.continuous.comp ((T.slide_cont P).comp ((continuous_fst.comp
        continuous_subtype_val).prodMk (e.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
    refine h1.congr fun z => ?_
    obtain ⟨⟨t, x⟩, q, hq⟩ := z
    simp only at hq; subst hq
    have : e.symm ⟨T.φ q, q, rfl⟩ = q := e.symm_apply_apply q
    simp only [this]; exact (T.omega_tube P t q).symm
  · exact continuousOn_snd.congr fun z hz => T.omega_off P z.1 hz.2

theorem omega_inverse {P' : SlidePath K Wd} (hP : ∀ t x, P'.k t (P.k t x) = x) (t : I)
    (x : ↥(Wdᶜ)) : T.omega P' t (T.omega P t x) = x := by
  by_cases hx : ∃ q, T.φ q = x
  · obtain ⟨q, rfl⟩ := hx
    rw [omega_tube, omega_tube, T.slide_inverse P hP]
  · have h1 : ∀ P, T.omega P t x = x := fun P => by unfold omega; rw [dif_neg hx]
    rw [h1, h1]

/-- The slide on `ℝ³`: the identity on `Wd`. -/
def full (t : I) (x : E3) : E3 := by
  classical
  exact if h : x ∈ Wd then x else T.omega P t ⟨x, h⟩

theorem full_wild (t : I) {x : E3} (h : x ∈ Wd) : T.full P t x = x := by
  unfold full; rw [dif_pos h]

theorem full_off (t : I) {x : E3} (h : x ∉ Wd) : T.full P t x = T.omega P t ⟨x, h⟩ := by
  unfold full; rw [dif_neg h]

theorem full_inverse {P' : SlidePath K Wd} (hP : ∀ t x, P'.k t (P.k t x) = x) (t : I) (x : E3) :
    T.full P' t (T.full P t x) = x := by
  by_cases h : x ∈ Wd
  · rw [T.full_wild P t h, T.full_wild P' t h]
  · rw [T.full_off P t h, T.full_off P' t (T.omega P t ⟨x, h⟩).2]
    exact congrArg Subtype.val (T.omega_inverse P hP t ⟨x, h⟩)

/-- The estimate at a point `x₀` of `Wd`. -/
theorem full_est {x₀ : E3} (hx₀ : x₀ ∈ Wd) {ε δ : ℝ}
    (h : ∀ (v : K) (s : I), dist (v : E3) x₀ < δ → dist (P.k s v : E3) x₀ < ε / 2) (t : I) {x : E3}
    (h1 : dist x x₀ < ε) (h2 : dist x x₀ < δ / 2) : dist (T.full P t x) x₀ < ε := by
  by_cases hxW : x ∈ Wd
  · rw [T.full_wild P t hxW]; exact h1
  rw [T.full_off P t hxW]
  by_cases hc : (⟨x, hxW⟩ : ↥(Wdᶜ)) ∈ T.core'
  · obtain ⟨⟨v, y⟩, hq, hqz⟩ := hc
    have hq' : ‖(y : E2)‖ ≤ T.lam v := le_of_lt hq
    rw [← hqz, T.omega_tube]
    have e1 : (T.φ (v, y) : E3) = x := congrArg Subtype.val hqz
    have a1 := T.thin v y hq' x₀ hx₀
    rw [e1] at a1
    have a3 : dist (v : E3) x₀ ≤ dist (v : E3) x + dist x x₀ := dist_triangle _ _ _
    rw [dist_comm (v : E3) x] at a3
    have a2 : dist (v : E3) x₀ < δ := by linarith
    have hn := T.slide_near P (t := t) (q := (v, y)) hq'
    obtain ⟨⟨v', y'⟩, hvy⟩ : ∃ w, w = T.slide P t (v, y) := ⟨_, rfl⟩
    rw [← hvy] at hn ⊢
    have b1 := T.thin v' y' hn x₀ hx₀
    have b0 : (v' : E3) = P.k (T.time t (v, y)) ⟨v, v.2.1⟩ := congrArg (fun w => (w.1 : E3)) hvy
    have b2 : dist (v' : E3) x₀ < ε / 2 := by rw [b0]; exact h ⟨v, v.2.1⟩ _ a2
    have b3 := dist_triangle (T.φ (v', y') : E3) v' x₀
    have b4 : 0 ≤ dist (v' : E3) x₀ := dist_nonneg
    linarith
  · rw [T.omega_off P _ hc]; exact h1

theorem full_cont (hW : IsClosed Wd) (hWK : Wd ⊆ K) :
    Continuous fun z : I × E3 => T.full P z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀ ∈ Wd
  · -- at a wild point
    rw [ContinuousAt, T.full_wild P t₀ hx₀, Metric.tendsto_nhds]
    intro ε hε
    let x₁ : K := ⟨x₀, hWK hx₀⟩
    have hk : ∀ s, P.k s x₁ = x₁ := fun s => P.fix s x₁ hx₀
    have h1 : ∀ᶠ v : K in 𝓝 x₁, ∀ s ∈ (univ : Set I), dist (P.k s v : E3) x₀ < ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : ContinuousAt (fun q : K × I => dist (P.k q.2 q.1 : E3) x₀) (x₁, s) := by
        have := P.cont.comp (continuous_snd.prodMk continuous_fst : Continuous fun q : K × I =>
          (q.2, q.1))
        exact ((continuous_subtype_val.comp this).dist continuous_const).continuousAt
      refine hc.eventually_lt continuousAt_const ?_
      have : dist (P.k s x₁ : E3) x₀ = 0 := by rw [hk s]; exact dist_self x₀
      rw [this]; exact half_pos hε
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 : ∀ᶠ z : I × E3 in 𝓝 (t₀, x₀), z.2 ∈ ball x₀ (min ε (δ / 2)) :=
      continuousAt_snd.eventually_mem (ball_mem_nhds _ (lt_min hε (half_pos hδ)))
    filter_upwards [h2] with z hz
    have hz' : dist z.2 x₀ < min ε (δ / 2) := hz
    exact T.full_est P hx₀ (δ := δ) (fun v s hv => hδs (y := v) hv s (mem_univ _)) z.1
      (hz'.trans_le (min_le_left _ _)) (hz'.trans_le (min_le_right _ _))
  · -- off `Wd`
    have h1 : IsOpen {z : I × E3 | z.2 ∉ Wd} := hW.isOpen_compl.preimage continuous_snd
    refine ContinuousOn.continuousAt ?_ (h1.mem_nhds hx₀)
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun z : {z : I × E3 | z.2 ∉ Wd} =>
        (T.omega P z.1.1 ⟨z.1.2, z.2⟩ : E3) :=
      continuous_subtype_val.comp ((T.omega_cont P).comp ((continuous_fst.comp
        continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    exact h2.congr fun z => (T.full_off P z.1.1 z.2).symm

theorem full_K (t : I) (x : K) : T.full P t x = P.k t x := by
  by_cases h : (x : E3) ∈ Wd
  · rw [T.full_wild P t h, P.fix t x h]
  · rw [T.full_off P t h]
    have e1 : (⟨x, h⟩ : ↥(Wdᶜ)) = T.φ (⟨x, x.2, h⟩, ⟨0, by simp⟩) :=
      Subtype.ext (T.core ⟨x, x.2, h⟩).symm
    rw [e1, T.omega_tube]
    obtain ⟨h1, h2⟩ := T.slide_core P t ⟨x, x.2, h⟩
    have e2 : T.slide P t (⟨x, x.2, h⟩, ⟨0, by simp⟩) =
        ((T.slide P t (⟨x, x.2, h⟩, ⟨0, by simp⟩)).1, ⟨0, by simp⟩) := Prod.ext rfl h1
    rw [e2, T.core]; exact h2

/-- The isotopy. -/
def isotopy (hW : IsClosed Wd) (hWK : Wd ⊆ K) (P' : SlidePath K Wd)
    (h1 : ∀ t x, P'.k t (P.k t x) = x) (h2 : ∀ t x, P.k t (P'.k t x) = x) : KIsotopy K where
  toHomeo :=
    { toFun := fun z => (T.full P z.2 z.1, z.2)
      invFun := fun z => (T.full P' z.2 z.1, z.2)
      left_inv := fun z => Prod.ext (T.full_inverse P h1 z.2 z.1) rfl
      right_inv := fun z => Prod.ext (T.full_inverse P' h2 z.2 z.1) rfl
      continuous_toFun := ((T.full_cont P hW hWK).comp
        (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
      continuous_invFun := ((T.full_cont P' hW hWK).comp
        (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd }
  level x t := rfl
  zero x := by
    change T.full P 0 x = x
    by_cases h : x ∈ Wd
    · exact T.full_wild P 0 h
    · rw [T.full_off P 0 h]
      by_cases hx : ∃ q, T.φ q = ⟨x, h⟩
      · obtain ⟨q, hq⟩ := hx
        rw [← hq, T.omega_tube]
        have ht : T.time 0 q = 0 := by apply Subtype.ext; simp [time]
        have hb : T.base P 0 q = q.1 := by
          apply Subtype.ext; simp only [base, ht, P.zero]
        have : T.slide P 0 q = q := by
          refine Prod.ext hb (Subtype.ext ?_)
          simp only [slide]; rw [hb, div_self (T.lam_pos _).ne', one_smul]
        rw [this, hq]
      · have : T.omega P 0 ⟨x, h⟩ = ⟨x, h⟩ := by unfold omega; rw [dif_neg hx]
        rw [this]
  pres t := by
    change (fun x => T.full P t x) '' K = K
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have := T.full_K P t ⟨x, hx⟩
      simp only at this ⊢; rw [this]; exact (P.k t _).2
    · refine ⟨P'.k t ⟨x, hx⟩, (P'.k t _).2, ?_⟩
      have := T.full_K P t (P'.k t ⟨x, hx⟩)
      simp only; rw [this, h2]

end SlideTube

/-- **Theorem B**, the construction: a path in `Homeo(K)` that fixes the wild points is realized. -/
theorem realize (HT : TubularNeighborhood) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (g : I → K ≃ₜ K) (hg : Continuous fun z : I × K => g z.1 z.2) (h0 : ∀ x, g 0 x = x)
    (hfix : ∀ t (w : K), (w : E3) ∈ Wild K → g t w = w) :
    ∃ F : KIsotopy K, ∀ t (x : K), F.at t x = g t x := by
  have hKc := scc_compact hK
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hWcl := wild_closed hKc
  obtain ⟨φ, h1, h2, h3⟩ := HT K hK
  obtain ⟨T⟩ := exists_slideTube hWcl φ h1 h2 h3
  -- the inverse path is continuous
  have hg' : Continuous fun z : I × K => (g z.1).symm z.2 := by
    let E : I × K ≃ I × K :=
      { toFun := fun z => (z.1, g z.1 z.2)
        invFun := fun z => (z.1, (g z.1).symm z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have hE : Continuous E := continuous_fst.prodMk hg
    exact continuous_snd.comp (hE.homeoOfEquivCompactToT2 (f := E)).symm.continuous
  have hfix' : ∀ t (w : K), (w : E3) ∈ Wild K → (g t).symm w = w := fun t w hw => by
    rw [Homeomorph.symm_apply_eq]; exact (hfix t w hw).symm
  let P : SlidePath K (Wild K) := ⟨fun t x => g t x, hg, h0, hfix, fun t x hx h => by
    have := (g t).injective (hfix t _ h); rw [this] at h; exact hx h⟩
  let P' : SlidePath K (Wild K) := ⟨fun t x => (g t).symm x, hg',
    fun x => by rw [Homeomorph.symm_apply_eq]; exact (h0 x).symm, hfix', fun t x hx h => by
    have := (g t).symm.injective (hfix' t _ h); rw [this] at h; exact hx h⟩
  exact ⟨T.isotopy P hWcl (fun x hx => hx.1) P' (fun t x => (g t).symm_apply_apply x)
    (fun t x => (g t).apply_symm_apply x), fun t x => T.full_K P t x⟩

/-- **Theorem B.** -/
theorem realize_iff (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : I → K ≃ₜ K) (hg : Continuous fun z : I × K => g z.1 z.2)
    (h0 : ∀ x, g 0 x = x) :
    (∃ F : KIsotopy K, ∀ t (x : K), F.at t x = g t x) ↔
      ∀ t (w : K), (w : E3) ∈ Wild K → g t w = w := by
  refine ⟨?_, realize HT hK g hg h0⟩
  rintro ⟨F, hF⟩ t w hw
  exact Subtype.ext ((hF t w).symm.trans (pinned H hK F hw t))

end BingProblem
