module

public import BingProblem.Sliding

/-!
# The remaining consequences of Section 9
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Paths in `Homeo(S¹)` from periodic families -/

section Periodic
variable {G : ℝ → ℝ}

theorem per_int (h1 : ∀ x, G (x + 1) = G x + 1) (n : ℤ) (x : ℝ) : G (x + n) = G x + n := by
  have h : Function.Periodic (fun x => G x - x) 1 := fun x => by simp only [h1]; ring
  have h2 := h.int_mul n x
  simp only [mul_one] at h2; linarith

theorem per_surj (hc : Continuous G) (h1 : ∀ x, G (x + 1) = G x + 1) : Function.Surjective G := by
  intro y
  have a : ∀ n : ℤ, G n = G 0 + n := fun n => by have := per_int h1 n 0; rwa [zero_add] at this
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊y - G 0⌋ := ⟨_, rfl⟩
  have b1 : (n : ℝ) ≤ y - G 0 := hn ▸ Int.floor_le _
  have b2 : y - G 0 < n + 1 := hn ▸ Int.lt_floor_add_one _
  have b3 : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have c1 : G n ≤ y := by rw [a]; linarith
  have c2 : y ≤ G ((n + 1 : ℤ) : ℝ) := by rw [a]; push_cast; linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc b3 hc.continuousOn ⟨c1, c2⟩
  exact ⟨x, hx⟩

/-- The induced map of the circle. -/
def perMap (G : ℝ → ℝ) (h1 : ∀ x, G (x + 1) = G x + 1) : S1 → S1 :=
  Quotient.lift (fun x => (G x : S1)) fun x y hxy => by
    have h2 : (x : S1) = y := Quotient.sound hxy
    have h3 : ((y - x : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, h2, sub_self]
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h3
    have h4 : y = x + n := by linarith
    simp only [h4, per_int h1, AddCircle.coe_add]
    rw [coe_eq_zero.2 ⟨n, rfl⟩, add_zero]

theorem perMap_coe (h1 : ∀ x, G (x + 1) = G x + 1) (x : ℝ) : perMap G h1 (x : S1) = (G x : S1) := rfl

theorem perMap_bij (hc : Continuous G) (hm : StrictMono G) (h1 : ∀ x, G (x + 1) = G x + 1) :
    Function.Bijective (perMap G h1) := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := coe_surj a
    obtain ⟨y, rfl⟩ := coe_surj b
    rw [perMap_coe, perMap_coe] at hab
    have h3 : ((G x - G y : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, hab, sub_self]
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h3
    have h4 : G x = G (y + n) := by rw [per_int h1]; linarith
    rw [hm.injective h4, AddCircle.coe_add, coe_eq_zero.2 ⟨n, rfl⟩, add_zero]
  · intro a
    obtain ⟨y, rfl⟩ := coe_surj a
    obtain ⟨x, rfl⟩ := per_surj hc h1 y
    exact ⟨x, rfl⟩

end Periodic

/-- A continuous family of increasing maps `Γ t : ℝ → ℝ` that commute with `x ↦ x + 1` induces a path
in `Homeo(S¹)`. -/
theorem circle_path (Γ : I × ℝ → ℝ) (hc : Continuous Γ) (hm : ∀ t, StrictMono fun x => Γ (t, x))
    (h1 : ∀ t x, Γ (t, x + 1) = Γ (t, x) + 1) :
    ∃ g : I → S1 ≃ₜ S1, Continuous (fun z : I × S1 => g z.1 z.2) ∧
      ∀ t (x : ℝ), g t (x : S1) = (Γ (t, x) : S1) := by
  let m : I → S1 → S1 := fun t => perMap (fun x => Γ (t, x)) (h1 t)
  have hq : IsOpenQuotientMap (fun z : I × ℝ => (z.1, (z.2 : S1))) :=
    IsOpenQuotientMap.id.prodMap ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' 1,
      QuotientAddGroup.isOpenMap_coe⟩
  have hmc : Continuous fun z : I × S1 => m z.1 z.2 := by
    rw [hq.isQuotientMap.continuous_iff]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp hc
  have hb : ∀ t, Function.Bijective (m t) := fun t =>
    perMap_bij (hc.comp (by fun_prop : Continuous fun x : ℝ => (t, x))) (hm t) (h1 t)
  have hmt : ∀ t, Continuous (m t) := fun t =>
    hmc.comp (by fun_prop : Continuous fun x : S1 => (t, x))
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hb t)) (hmt t),
    hmc, fun t x => rfl⟩

/-- Conjugation of a path in `Homeo(S¹)` by a parametrization of `K`. -/
theorem conj_path {K : Set E3} (f : S1 ≃ₜ K) (g : I → S1 ≃ₜ S1)
    (hg : Continuous fun z : I × S1 => g z.1 z.2) :
    Continuous fun z : I × K => ((f.symm.trans (g z.1)).trans f) z.2 :=
  f.continuous.comp (hg.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))

theorem scc_homeo {K : Set E3} (hK : IsSimpleClosedCurve K) : Nonempty (S1 ≃ₜ K) := by
  obtain ⟨f, hf, rfl⟩ := hK; exact ⟨hf.toHomeomorph⟩

/-! ### Theorem B, last statement -/

/-- A degree one homeomorphism of the circle that fixes a set `Z` is joined to the identity by a path of
homeomorphisms that fix `Z`. -/
theorem circle_isotopy (g : S1 ≃ₜ S1)
    (hg : (⟨g, g.continuous⟩ : C(S1, S1)).Homotopic (ContinuousMap.id S1)) (Z : Set S1)
    (hZ : ∀ z ∈ Z, g z = z) :
    ∃ k : I → S1 ≃ₜ S1, Continuous (fun z : I × S1 => k z.1 z.2) ∧ (∀ x, k 0 x = x) ∧
      (∀ x, k 1 x = g x) ∧ ∀ t, ∀ z ∈ Z, k t z = z := by
  -- a base point `e`, in `Z` if possible, and a value `e'` over `g e`
  obtain ⟨e, e', he, heZ⟩ : ∃ e e' : ℝ, (e' : S1) = g (e : S1) ∧ (Z.Nonempty → e' = e) := by
    by_cases h : Z.Nonempty
    · obtain ⟨z, hz⟩ := h
      obtain ⟨e, rfl⟩ := coe_surj z
      exact ⟨e, e, (hZ _ hz).symm, fun _ => rfl⟩
    · obtain ⟨e', he'⟩ := coe_surj (g ((0 : ℝ) : S1))
      exact ⟨0, e', he', fun h' => absurd h' h⟩
  let φ : C(ℝ, S1) := ⟨fun x => g (x : S1), g.continuous.comp (AddCircle.continuous_mk' 1)⟩
  obtain ⟨G, ⟨hGe, hG⟩, -⟩ := cov.existsUnique_continuousMap_lifts φ e e' he
  have hG' : ∀ x, ((G x : ℝ) : S1) = g (x : S1) := fun x => congrFun hG x
  have hone : ((1 : ℝ) : S1) = 0 := coe_eq_zero.2 ⟨1, by simp⟩
  -- the degree is one
  have hdeg : HasDegree (⟨g, g.continuous⟩ : C(S1, S1)) (ContinuousMap.id S1) 1 := by
    have h1 : HasDegree (ContinuousMap.id S1) (ContinuousMap.id S1) 1 :=
      ⟨⟨fun t => (t : ℝ), continuous_subtype_val⟩, fun t => rfl, by simp⟩
    exact h1.congr_homotopic hg.symm
  have hG01 : G 1 - G 0 = 1 := by
    have h2 : HasDegree (⟨g, g.continuous⟩ : C(S1, S1)) (ContinuousMap.id S1) 1 := hdeg
    have h3 : Winds (⟨g, g.continuous⟩ : C(S1, S1)) (loopPath (ContinuousMap.id S1))
        (G 1 - G 0) :=
      ⟨⟨fun t => G (t : ℝ), by fun_prop⟩, fun t => hG' _, by simp⟩
    have := Winds.unique h3 h2; simpa using this
  have hG1 : ∀ x, G (x + 1) = G x + 1 := by
    have h2 : (fun x => G (x + 1) - 1) = G := by
      refine cov.eq_of_comp_eq (by fun_prop) G.continuous ?_ 0 (by simp; linarith)
      ext x
      simp only [Function.comp, AddCircle.coe_sub, hG', AddCircle.coe_add, hone, add_zero, sub_zero]
    intro x
    have := congrFun h2 x; linarith
  have hinj : Function.Injective G := by
    intro x y hxy
    have h2 : (x : S1) = y := g.injective (by rw [← hG', ← hG', hxy])
    have h3 : ((x - y : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, h2, sub_self]
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h3
    have h4 : x = y + n := by linarith
    rw [h4, per_int hG1] at hxy
    have : (n : ℝ) = 0 := by linarith
    rw [h4, this, add_zero]
  have hmono : StrictMono G := by
    rcases G.continuous.strictMono_of_inj hinj with h | h
    · exact h
    · have := h (show (0 : ℝ) < 1 by norm_num); linarith
  obtain ⟨k, hk, hkΓ⟩ := circle_path (fun z => (1 - (z.1 : ℝ)) * z.2 + z.1 * G z.2) (by fun_prop)
    (fun t x y hxy => by
      have h2 := hmono hxy
      have h3 := t.2.1; have h4 := t.2.2
      simp only
      rcases eq_or_lt_of_le h3 with h5 | h5
      · rw [← h5]; simpa using hxy
      · nlinarith [mul_pos h5 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 hxy).le])
    (fun t x => by simp only [hG1]; ring)
  refine ⟨k, hk, fun x => ?_, fun x => ?_, fun t z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := coe_surj x; rw [hkΓ]; simp
  · obtain ⟨x, rfl⟩ := coe_surj x; rw [hkΓ, ← hG']; simp
  · obtain ⟨x, rfl⟩ := coe_surj z
    -- `G x = x`
    have hGe' : G e = e := by rw [hGe]; exact heZ ⟨_, hz⟩
    have h2 : ((G x - x : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, hG', hZ _ hz, sub_self]
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊x - e⌋ := ⟨_, rfl⟩
    have b1 : (m : ℝ) ≤ x - e := hm ▸ Int.floor_le _
    have b2 : x - e < m + 1 := hm ▸ Int.lt_floor_add_one _
    have b3 : (e : ℝ) + m ≤ x := by linarith
    have b4 : x < e + ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have c1 := hmono.monotone b3
    have c2 := hmono b4
    rw [per_int hG1, hGe'] at c1 c2
    have hn0 : n = 0 := by
      push_cast at c2
      have d1 : (-1 : ℝ) < n := by linarith
      have d2 : (n : ℝ) < 1 := by linarith
      have d1' : (-1 : ℤ) < n := by exact_mod_cast d1
      have d2' : n < (1 : ℤ) := by exact_mod_cast d2
      omega
    have hGx : G x = x := by rw [hn0] at hn; push_cast at hn; linarith
    rw [hkΓ]; simp only [hGx]; congr 1; ring

theorem realize_endpoint (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : K ≃ₜ K) :
    (∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ↔
      PreservesCircleOrientation g ∧ ∀ w : K, (w : E3) ∈ Wild K → g w = w := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, fun w hw => Subtype.ext ((hF w).symm.trans (pinned H hK F hw 1))⟩
    obtain ⟨f⟩ := scc_homeo hK
    refine ⟨f, ContinuousMap.Homotopic.symm ⟨⟨⟨fun z : I × S1 =>
      f.symm ⟨F.at z.1 (f z.2), (F.mem_iff z.1 _).2 (f z.2).2⟩, ?_⟩, fun s => ?_, fun s => ?_⟩⟩⟩
    · have h1 : Continuous fun z : I × S1 => (z.1, (f z.2 : E3)) := by fun_prop
      exact f.symm.continuous.comp ((F.at_cont.comp h1).subtype_mk _)
    · simp only [F.at_zero, Subtype.coe_eta, f.symm_apply_apply]; rfl
    · have : (⟨F.at 1 (f s), (F.mem_iff 1 _).2 (f s).2⟩ : K) = g (f s) := Subtype.ext (hF _)
      simp only [this]; rfl
  · rintro ⟨⟨f, hf⟩, hfix⟩
    obtain ⟨k, hk, hk0, hk1, hkZ⟩ := circle_isotopy ((f.trans g).trans f.symm) hf
      {s | (f s : E3) ∈ Wild K} fun s hs => by
        simp only [Homeomorph.trans_apply]; rw [hfix _ hs, f.symm_apply_apply]
    obtain ⟨F, hF⟩ := realize HT hK (fun t => (f.symm.trans (k t)).trans f) (conj_path f k hk)
      (fun x => by simp [hk0]) fun t w hw => by
        simp only [Homeomorph.trans_apply]
        rw [hkZ t _ (by simpa using hw), f.apply_symm_apply]
    exact ⟨F, fun x => by rw [hF]; simp [hk1]⟩

/-! ### Corollary 9.3: orbits -/

section Orbits
variable {K : Set E3}

/-- The constant isotopy. -/
def KIsotopy.refl (K : Set E3) : KIsotopy K where
  toHomeo := Homeomorph.refl _
  level _ _ := rfl
  zero _ := rfl
  pres _ := image_id K

/-- Composition. -/
def KIsotopy.comp (F G : KIsotopy K) : KIsotopy K where
  toHomeo := F.toHomeo.trans G.toHomeo
  level x t := by
    simp only [Homeomorph.trans_apply]
    have : F.toHomeo (x, t) = ((F.toHomeo (x, t)).1, t) := Prod.ext rfl (F.level x t)
    rw [this, G.level]
  zero x := by
    simp only [Homeomorph.trans_apply]
    have : F.toHomeo (x, 0) = (x, 0) := Prod.ext (F.zero x) (F.level x 0)
    rw [this, G.zero]
  pres t := by
    have : (fun x => ((F.toHomeo.trans G.toHomeo) (x, t)).1) = (fun x => G.at t x) ∘
        fun x => F.at t x := by
      ext1 x
      simp only [Homeomorph.trans_apply, Function.comp, KIsotopy.at]
      have : F.toHomeo (x, t) = ((F.toHomeo (x, t)).1, t) := Prod.ext rfl (F.level x t)
      rw [← this]
    rw [this, image_comp]
    have h1 : (fun x => F.at t x) '' K = K := F.pres t
    have h2 : (fun x => G.at t x) '' K = K := G.pres t
    rw [h1, h2]

theorem KIsotopy.comp_at (F G : KIsotopy K) (t : I) (x : E3) :
    (F.comp G).at t x = G.at t (F.at t x) := by
  simp only [KIsotopy.comp, KIsotopy.at, Homeomorph.trans_apply]
  have : F.toHomeo (x, t) = ((F.toHomeo (x, t)).1, t) := Prod.ext rfl (F.level x t)
  rw [← this]

/-- The inverse isotopy. -/
def KIsotopy.inv (F : KIsotopy K) : KIsotopy K where
  toHomeo := F.toHomeo.symm
  level x t := F.symm_level x t
  zero x := by
    have : F.toHomeo (x, 0) = (x, 0) := Prod.ext (F.zero x) (F.level x 0)
    rw [← this, F.toHomeo.symm_apply_apply]
  pres t := by
    exact image_symm_eq (F.homeo t) (F.pres t)

theorem KIsotopy.inv_at (F : KIsotopy K) (t : I) (x : E3) : F.inv.at t (F.at t x) = x :=
  (F.homeo t).symm_apply_apply x

/-- Local pushes: near a flat point `v` every point of `K` can be reached from `v`. -/
theorem local_push (HT : TubularNeighborhood) (hK : IsSimpleClosedCurve K) {v : E3} (hv : v ∈ K)
    (hvw : v ∉ Wild K) : ∀ᶠ y in 𝓝[K] v, ∃ F : KIsotopy K, F.at 1 v = y := by
  obtain ⟨f⟩ := scc_homeo hK
  obtain ⟨r, hr⟩ := coe_surj (f.symm ⟨v, hv⟩)
  have hfr : f (r : S1) = ⟨v, hv⟩ := by rw [hr, f.apply_symm_apply]
  have hKc := scc_compact hK
  -- `ε`-neighbourhood of `r` without wild points
  have h1 : {s : S1 | (f s : E3) ∉ Wild K} ∈ 𝓝 (r : S1) := by
    refine IsOpen.mem_nhds ?_ (by simp only [mem_setOf_eq, hfr]; exact hvw)
    exact (wild_closed hKc).isOpen_compl.preimage (continuous_subtype_val.comp f.continuous)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  let ψ : ℝ → ℝ := fun x => max 0 (ε - ‖((x - r : ℝ) : S1)‖)
  have hψc : Continuous ψ := by
    have : Continuous fun x : ℝ => ((x - r : ℝ) : S1) :=
      (AddCircle.continuous_mk' 1).comp (by fun_prop)
    exact continuous_const.max (continuous_const.sub this.norm)
  have hψ1 : ∀ x, ψ (x + 1) = ψ x := fun x => by
    simp only [ψ]
    have h2 : ((x + 1 - r : ℝ) : S1) = ((x - r : ℝ) : S1) := by
      rw [show x + 1 - r = (x - r) + 1 by ring, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [h2]
  have hψL : ∀ x y, |ψ x - ψ y| ≤ |x - y| := fun x y => by
    have a1 : |ψ x - ψ y| ≤ |(ε - ‖((x - r : ℝ) : S1)‖) - (ε - ‖((y - r : ℝ) : S1)‖)| := by
      simp only [ψ]; rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    have a2 : |‖((y - r : ℝ) : S1)‖ - ‖((x - r : ℝ) : S1)‖| ≤
        ‖((y - r : ℝ) : S1) - ((x - r : ℝ) : S1)‖ := abs_norm_sub_norm_le _ _
    have a3 : ‖((y - r : ℝ) : S1) - ((x - r : ℝ) : S1)‖ ≤ |y - x| := by
      rw [← AddCircle.coe_sub, show y - r - (x - r) = y - x by ring]
      rw [UnitAddCircle.norm_eq]; simpa using round_le (y - x) 0
    rw [show (ε - ‖((x - r : ℝ) : S1)‖) - (ε - ‖((y - r : ℝ) : S1)‖) =
      ‖((y - r : ℝ) : S1)‖ - ‖((x - r : ℝ) : S1)‖ by ring] at a1
    rw [abs_sub_comm x y]; linarith
  -- every point at distance `< ε` on the line is reached
  have key : ∀ d : ℝ, |d| < ε → ∃ F : KIsotopy K, F.at 1 v = f ((r + d : ℝ) : S1) := by
    intro d hd
    set c := d / ε
    have hc : |c| < 1 := by
      simp only [c]; rw [abs_div, abs_of_pos hε, div_lt_one hε]; exact hd
    obtain ⟨k, hk, hkΓ⟩ := circle_path (fun z => z.2 + z.1 * (c * ψ z.2)) (by fun_prop)
      (fun t x y hxy => by
        have h2 := hψL x y
        have h3 := t.2.1; have h4 := t.2.2
        simp only
        have h5 : |(t : ℝ) * (c * (ψ x - ψ y))| ≤ |c| * |x - y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h3]
          calc (t : ℝ) * (|c| * |ψ x - ψ y|) ≤ 1 * (|c| * |x - y|) :=
                mul_le_mul h4 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity)
                  zero_le_one
            _ = _ := one_mul _
        have h6 : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)]
        have h7 := (abs_le.1 h5).2
        rw [h6] at h7
        have h8 : |c| * (y - x) < y - x := by nlinarith [sub_pos.2 hxy]
        nlinarith)
      (fun t x => by simp only [hψ1]; ring)
    have hψ0 : ∀ s : S1, (f s : E3) ∈ Wild K → ∀ t, k t s = s := by
      intro s hs t
      obtain ⟨x, rfl⟩ := coe_surj s
      have h2 : ψ x = 0 := by
        simp only [ψ]
        refine max_eq_left (sub_nonpos.2 ?_)
        by_contra h
        have hb : (x : S1) ∈ ball (r : S1) ε := by
          rw [mem_ball, dist_eq_norm, ← AddCircle.coe_sub]; exact not_le.1 h
        exact hball hb hs
      rw [hkΓ]; simp [h2]
    obtain ⟨F, hF⟩ := realize HT hK (fun t => (f.symm.trans (k t)).trans f) (conj_path f k hk)
      (fun x => by
        simp only [Homeomorph.trans_apply]
        obtain ⟨y, hy⟩ := coe_surj (f.symm x)
        rw [← hy, hkΓ]; simp [hy]) fun t w hw => by
        simp only [Homeomorph.trans_apply]
        rw [hψ0 _ (by simpa using hw), f.apply_symm_apply]
    refine ⟨F, ?_⟩
    have h2 := hF 1 ⟨v, hv⟩
    simp only [Homeomorph.trans_apply] at h2
    rw [h2, ← hr, hkΓ]
    have h3 : ψ r = ε := by simp [ψ, hε.le]
    have h4 : c * ε = d := by simp only [c]; field_simp
    simp only [h3, Icc.coe_one, one_mul, h4]
  -- these points form a neighbourhood
  have h2 : (fun x : ℝ => (x : S1)) '' ball r ε ∈ 𝓝 (r : S1) :=
    (QuotientAddGroup.isOpenMap_coe.image_mem_nhds (ball_mem_nhds r hε) :)
  have h3 : f '' ((fun x : ℝ => (x : S1)) '' ball r ε) ∈ 𝓝 (⟨v, hv⟩ : K) := by
    rw [← hfr]; exact f.isOpenMap.image_mem_nhds h2
  rw [nhdsWithin_eq_map_subtype_coe hv, eventually_map]
  filter_upwards [h3] with y hy
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
  obtain ⟨F, hF⟩ := key (x - r) (by rwa [mem_ball, Real.dist_eq] at hx)
  exact ⟨F, by rw [hF]; congr 2; simp⟩

theorem orbit_eq (H : MainInputs) (HT : TubularNeighborhood) (hK : IsSimpleClosedCurve K) {x : E3}
    (hx : x ∈ K) (hxw : x ∉ Wild K) :
    {y | ∃ F : KIsotopy K, F.at 1 x = y} = connectedComponentIn (K \ Wild K) x := by
  apply Subset.antisymm
  · rintro _ ⟨F, rfl⟩
    have h1 : range (fun t => F.at t x) ⊆ K \ Wild K := by
      rintro _ ⟨t, rfl⟩
      refine ⟨(F.mem_iff t x).2 hx, fun hw => hxw ?_⟩
      have := (F.homeo t).injective (pinned H hK F hw t)
      rwa [this] at hw
    have h2 : IsPreconnected (range fun t => F.at t x) :=
      isPreconnected_range (F.at_cont.comp (by fun_prop : Continuous fun t : I => (t, x)))
    exact h2.subset_connectedComponentIn ⟨0, F.at_zero x⟩ h1 ⟨1, rfl⟩
  · intro y hy
    have hsub := connectedComponentIn_subset (K \ Wild K) x
    refine (isPreconnected_connectedComponentIn (F := K \ Wild K) (x := x)).induction₂
      (fun a b => ∃ F : KIsotopy K, F.at 1 a = b) (fun a ha => ?_) ?_ ?_
      (mem_connectedComponentIn ⟨hx, hxw⟩) hy
    · exact (local_push HT hK (hsub ha).1 (hsub ha).2).filter_mono
        (nhdsWithin_mono _ (hsub.trans diff_subset))
    · rintro a b c - - - ⟨F, rfl⟩ ⟨G, rfl⟩
      exact ⟨F.comp G, F.comp_at G 1 a⟩
    · rintro a b - - ⟨F, rfl⟩
      exact ⟨F.inv, F.inv_at 1 a⟩

end Orbits

/-! ### Corollary 9.8 -/

section Actions
variable {𝒢 M : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [TopologicalSpace M]
  [MulAction 𝒢 M] [ContinuousSMul 𝒢 M] {K : Set M}

theorem action_movable (hinv : ∀ g : 𝒢, ∀ x ∈ K, g • x ∈ K) {p : M} {g : 𝒢} (hg : Joined 1 g)
    (hm : g • p ≠ p) : LocallyMovable K p := by
  obtain ⟨γ⟩ := hg
  let h : I → M ≃ₜ M := fun t =>
    { toFun := fun x => γ t • x
      invFun := fun x => (γ t)⁻¹ • x
      left_inv := inv_smul_smul (γ t)
      right_inv := smul_inv_smul (γ t)
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  refine motion_of_homeos h ?_ (fun x => ?_) (fun t x => ⟨fun hx => ?_, hinv _ x⟩) ⟨1, ?_⟩
  · exact (γ.continuous.comp continuous_fst).smul continuous_snd
  · change γ 0 • x = x; rw [γ.source, one_smul]
  · have := hinv (γ t)⁻¹ _ hx
    change (γ t)⁻¹ • γ t • x ∈ K at this
    rwa [inv_smul_smul] at this
  · change γ 1 • p ≠ p; rwa [γ.target]

/-- A nonempty 1-manifold has a point that is not an endpoint. -/
theorem exists_interior (hK : IsOneManifold K) (hn : K.Nonempty) : ∃ q ∈ K, IsInteriorPoint K q := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨A, hA, hxA, he | he⟩ := hK ⟨x, hx⟩
  · exact ⟨x, hx, A, hA, ⟨_, hxA, rfl⟩, he⟩
  · -- the open half line
    obtain ⟨e⟩ := he
    let j : ℝ → Ici (0 : ℝ) := fun s => ⟨Real.exp s, (Real.exp_pos s).le⟩
    have hj : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (Real.continuous_exp.subtype_mk _) (fun a b hab =>
          Real.exp_injective (congrArg Subtype.val hab)) fun B hB => ?_
      have h1 : j '' B = Subtype.val ⁻¹' (Real.exp '' B) := by
        ext y; constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
        · rintro ⟨b, hb, hby⟩; exact ⟨b, hb, Subtype.ext hby⟩
      rw [h1]
      exact (Real.isOpenEmbedding_exp.isOpenMap B hB).preimage continuous_subtype_val
    let k : ℝ → K := fun s => ((e.symm (j s) : A) : K)
    have hk : IsOpenEmbedding k :=
      hA.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp hj)
    exact ⟨k 0, (k 0).2, range k, hk.isOpen_range, ⟨_, ⟨0, rfl⟩, rfl⟩,
      ⟨hk.isEmbedding.toHomeomorph.symm⟩⟩

/-- Being an interior point is invariant under homeomorphisms of `M` that preserve `K`. -/
theorem IsInteriorPoint.image {q : M} (h : IsInteriorPoint K q) (f : M ≃ₜ M)
    (hf : ∀ x, f x ∈ K ↔ x ∈ K) : IsInteriorPoint K (f q) := by
  obtain ⟨A, hA, ⟨x, hx, rfl⟩, ⟨e⟩⟩ := h
  let fK : K ≃ₜ K :=
    { toFun := fun x => ⟨f x, (hf x).2 x.2⟩
      invFun := fun x => ⟨f.symm x, (hf _).1 (by rw [f.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (f.apply_symm_apply _)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨fK '' A, fK.isOpenMap A hA, ⟨fK x, ⟨x, hx, rfl⟩, rfl⟩, ⟨(fK.image A).symm.trans e⟩⟩

theorem orbit_flat (H : MainInputs) [Manifold3 M] [PathConnectedSpace 𝒢] (x : M)
    (hK : IsOneManifold (MulAction.orbit 𝒢 x)) (hn : (MulAction.orbit 𝒢 x).Nontrivial) :
    ∀ p ∈ MulAction.orbit 𝒢 x, LocallyFlatAt (MulAction.orbit 𝒢 x) p := by
  intro p hp
  have hinv : ∀ g : 𝒢, ∀ y ∈ MulAction.orbit 𝒢 x, g • y ∈ MulAction.orbit 𝒢 x := by
    rintro g _ ⟨h, rfl⟩; exact ⟨g * h, mul_smul g h x⟩
  obtain ⟨q, hq, hqi⟩ := exists_interior hK hn.nonempty
  have htr : ∀ a ∈ MulAction.orbit 𝒢 x, ∀ b ∈ MulAction.orbit 𝒢 x, ∃ g : 𝒢, g • a = b := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by simp only [mul_smul, inv_smul_smul]⟩
  obtain ⟨g, rfl⟩ := htr q hq p hp
  let f : M ≃ₜ M :=
    { toFun := fun x => g • x
      invFun := fun x => g⁻¹ • x
      left_inv := inv_smul_smul g
      right_inv := smul_inv_smul g
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hpi : IsInteriorPoint (MulAction.orbit 𝒢 x) (g • q) := by
    refine hqi.image f fun y => ⟨fun hy => ?_, hinv g y⟩
    have := hinv g⁻¹ _ hy
    change g⁻¹ • g • y ∈ _ at this
    rwa [inv_smul_smul] at this
  obtain ⟨b, hb, hbp⟩ := hn.exists_ne (g • q)
  obtain ⟨h, hh⟩ := htr _ hp b hb
  exact (flat_iff_movable H hpi).2 (action_movable hinv (PathConnectedSpace.joined 1 h)
    (by rw [hh]; exact hbp))

end Actions

/-! ### Corollary 9.9: laminations -/

theorem lamination (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M] {C D : Set M}
    (hD : IsOpen D) {Z : Type*} [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
    (χ : (Z × ↥(Ioo (-1 : ℝ) 1)) ≃ₜ ↥(D ∩ C)) (z₀ : Z)
    (hm : LocallyMovable C (χ (z₀, ⟨0, by norm_num⟩) : M)) :
    LocallyFlatAt (range fun s : ↥(Ioo (-1 : ℝ) 1) => (χ (z₀, s) : M))
      (χ (z₀, ⟨0, by norm_num⟩)) := by
  haveI : T2Space M := Manifold3.t2
  set o : ↥(Ioo (-1 : ℝ) 1) := ⟨0, by norm_num⟩
  set p : M := (χ (z₀, o)).1
  set L : Set M := range fun s : ↥(Ioo (-1 : ℝ) 1) => (χ (z₀, s) : M)
  have hpD : p ∈ D := (χ (z₀, o)).2.1
  -- the leaf is a line
  let lf : ↥(Ioo (-1 : ℝ) 1) → M := fun s => χ (z₀, s)
  have hlf : IsEmbedding lf :=
    IsEmbedding.subtypeVal.comp (χ.isEmbedding.comp
      (IsEmbedding.of_leftInverse (f := Prod.snd) (g := fun s => (z₀, s)) (fun s => rfl)
        continuous_snd (by fun_prop)))
  have hL : IsInteriorPoint L p :=
    ⟨univ, isOpen_univ, ⟨⟨p, o, rfl⟩, mem_univ _, rfl⟩,
      ⟨(Homeomorph.Set.univ L).trans (hlf.toHomeomorph.symm.trans
        (orderIsoIooNegOneOne ℝ).toHomeomorph.symm)⟩⟩
  -- membership in the leaf is read off from the `Z`-coordinate
  have hmem : ∀ x (hx : x ∈ D ∩ C), x ∈ L ↔ (χ.symm ⟨x, hx⟩).1 = z₀ := by
    intro x hx
    constructor
    · rintro ⟨s, rfl⟩
      have : (⟨(χ (z₀, s) : M), hx⟩ : ↥(D ∩ C)) = χ (z₀, s) := rfl
      rw [this, χ.symm_apply_apply]
    · intro h
      refine ⟨(χ.symm ⟨x, hx⟩).2, ?_⟩
      have : (z₀, (χ.symm ⟨x, hx⟩).2) = χ.symm ⟨x, hx⟩ := Prod.ext h.symm rfl
      simp only [this, χ.apply_symm_apply]
  -- a motion that moves `p` at once, for a short time
  obtain ⟨U, F, hF⟩ := hm
  obtain ⟨U, F, hF, hmove⟩ := hF.trim
  have hc : ContinuousAt (fun z : ℝ × M => clamp F z.1 z.2) (0, p) :=
    clamp_contAt hF.isOpen hF.cont 0 hF.mem
  have h0 : clamp F 0 p = p := by rw [clamp_eq F ⟨le_rfl, zero_le_one⟩, hF.zero p hF.mem]
  have h1 : ∀ᶠ z : ℝ × M in 𝓝 (0, p), clamp F z.1 z.2 ∈ D ∧ z.2 ∈ U :=
    (hc.eventually_mem (by simp only [h0]; exact hD.mem_nhds hpD)).and
      (continuousAt_snd.eventually_mem (hF.isOpen.mem_nhds hF.mem))
  rw [nhds_prod_eq] at h1
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.mem_prod_iff.1 h1
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨V', hV'V, hV'o, hpV'⟩ := mem_nhds_iff.1 hV
  set t₁ := min (δ / 2) 1
  have ht₁ : 0 < t₁ := lt_min (half_pos hδ) one_pos
  have hsc : ∀ t ∈ Icc (0 : ℝ) 1, t * t₁ ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht.1 ht₁.le, mul_le_one₀ ht.2 ht₁.le (min_le_right _ _)⟩
  have hVU : V' ⊆ U := fun x hx => (hSV (mk_mem_prod (mem_of_mem_nhds hS) (hV'V hx))).2
  have hVD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V', F (t * t₁) x ∈ D := by
    intro t ht x hx
    have h2 : t * t₁ ∈ S := hδS (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hsc t ht).1]
      calc t * t₁ ≤ 1 * t₁ := mul_le_mul_of_nonneg_right ht.2 ht₁.le
        _ ≤ δ / 2 := by rw [one_mul]; exact min_le_left _ _
        _ < δ := half_lt_self hδ)
    have := (hSV (mk_mem_prod h2 (hV'V hx))).1
    rwa [clamp_eq F (hsc t ht)] at this
  refine (flat_iff_movable H hL).2 ⟨V', fun t x => F (t * t₁) x, hV'o, hpV', ?_, ?_, ?_, ?_,
    1, ⟨zero_le_one, le_rfl⟩, by rw [one_mul]; exact hmove _ ⟨ht₁, min_le_right _ _⟩⟩
  · exact hF.cont.comp (by fun_prop : ContinuousOn (fun z : ℝ × M => (z.1 * t₁, z.2)) _)
      fun z hz => ⟨hsc _ hz.1, hVU hz.2⟩
  · intro x hx; rw [zero_mul]; exact hF.zero x (hVU hx)
  · intro t ht; exact emb_mono (hF.emb _ (hsc t ht)) hVU hV'o
  · intro t ht x hx
    -- both sides imply `x ∈ C`
    by_cases hxC : x ∈ C
    · have hin : ∀ s ∈ Icc (0 : ℝ) 1, F (s * t₁) x ∈ D ∩ C := fun s hs =>
        ⟨hVD s hs x hx, (hF.inv _ (hsc s hs) x (hVU hx)).2 hxC⟩
      let ζ : Icc (0 : ℝ) 1 → Z := fun s => (χ.symm ⟨F ((s : ℝ) * t₁) x, hin s s.2⟩).1
      have hζ : Continuous ζ := by
        have h3 : ContinuousOn (fun s : ℝ => F (s * t₁) x) (Icc 0 1) :=
          (hF.kfam.track_cont (hVU hx)).comp (by fun_prop) fun s hs => hsc s hs
        exact continuous_fst.comp (χ.symm.continuous.comp
          ((continuousOn_iff_continuous_domRestrict.1 h3).subtype_mk _))
      have h4 : ζ ⟨t, ht⟩ = ζ ⟨0, le_rfl, zero_le_one⟩ :=
        (isPreconnected_range hζ).subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩
      rw [hmem _ (hin t ht)]
      have h5 : F (0 * t₁) x = x := by rw [zero_mul]; exact hF.zero x (hVU hx)
      have hx0 : x ∈ D ∩ C := by have := hin 0 ⟨le_rfl, zero_le_one⟩; rwa [h5] at this
      rw [hmem x hx0]
      have h6 : ζ ⟨0, le_rfl, zero_le_one⟩ = (χ.symm ⟨x, hx0⟩).1 := by
        simp only [ζ, h5]
      rw [← h6, ← h4]
    · have hLC : L ⊆ C := by rintro _ ⟨s, rfl⟩; exact (χ (z₀, s)).2.2
      exact ⟨fun h => absurd ((hF.inv _ (hsc t ht) x (hVU hx)).1 (hLC h)) hxC,
        fun h => absurd (hLC h) hxC⟩

end BingProblem
