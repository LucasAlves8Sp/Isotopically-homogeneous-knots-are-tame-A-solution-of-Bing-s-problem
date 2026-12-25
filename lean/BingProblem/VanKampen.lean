module

public import BingProblem.Winding
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Van Kampen's theorem, existence part

Proved here (no outside theorem). `LocalFunctor` assigns elements of a group to the paths that lie in a
member of an open cover, compatibly with homotopies and compositions inside the members of the cover.
`LocalFunctor.exists_extend`: it extends to all paths. The proof subdivides the square, in the form "a
locally given multiplicative cocycle on a convex set is a coboundary" (`cocycle_exact`). -/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- Induction along `[0,1]` in small steps. -/
theorem chain_unit {P : ℝ → Prop} (h0 : P 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < ε → P s → P t) : P 1 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ k : ℕ, k ≤ n + 1 → P ((k : ℝ) / (n + 1)) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hI : ∀ j : ℕ, j ≤ n + 1 → (j : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hj)⟩
      refine h _ (hI k (by omega)) _ (hI (k + 1) hk) ?_ (ih (by omega))
      rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact hn
  have := key (n + 1) le_rfl
  push_cast at this
  rwa [div_self hpos.ne'] at this

section Cocycle
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- A multiplicative cocycle that is given for close points of a bounded convex set is a coboundary. -/
theorem cocycle_exact {Q : Set V} (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) {p₀ : V}
    (hp₀ : p₀ ∈ Q) (θ : V → V → G) {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, dist p q < δ → dist q r < δ → dist p r < δ →
      θ q r * θ p q = θ p r) :
    ∃ (h : V → G) (ε : ℝ), 0 < ε ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q < ε → h q = θ p q * h p := by
  obtain ⟨D, hD⟩ := hQb.subset_closedBall p₀
  have hD0 : 0 ≤ D := by simpa using hD hp₀
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (4 * (D + 1)) by positivity)
  let x : V → ℕ → V := fun q k => p₀ + ((k : ℝ) / (n + 1)) • (q - p₀)
  have hxQ : ∀ q ∈ Q, ∀ k ≤ n + 1, x q k ∈ Q := fun q hq k hk => by
    refine hQ.add_smul_sub_mem hp₀ hq ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hx0 : ∀ q, x q 0 = p₀ := fun q => by simp [x]
  have hx1 : ∀ q, x q (n + 1) = q := fun q => by
    have : ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 := by push_cast; exact div_self (by positivity)
    simp only [x, this, one_smul]; abel
  have hstep : ∀ q ∈ Q, ∀ k, dist (x q k) (x q (k + 1)) < δ / 4 := fun q hq k => by
    have h1 : x q k - x q (k + 1) = (-(1 / ((n : ℝ) + 1))) • (q - p₀) := by
      simp only [x]; push_cast; rw [add_div]; module
    have h2 : ‖q - p₀‖ ≤ D := by rw [← dist_eq_norm]; exact hD hq
    rw [dist_eq_norm, h1, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 / ((n : ℝ) + 1) * (D + 1) := by gcongr; linarith
      _ < δ / (4 * (D + 1)) * (D + 1) := by gcongr
      _ = δ / 4 := by field_simp
  have hcross : ∀ q q', ∀ k ≤ n + 1, dist (x q k) (x q' k) ≤ dist q q' := fun q q' k hk => by
    have h1 : x q k - x q' k = ((k : ℝ) / (n + 1)) • (q - q') := by simp only [x]; module
    have h2 : (k : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg h2
  let H : V → ℕ → G := fun q k => k.rec 1 fun k g => θ (x q k) (x q (k + 1)) * g
  have hH0 : ∀ q, H q 0 = 1 := fun q => rfl
  have hHs : ∀ q k, H q (k + 1) = θ (x q k) (x q (k + 1)) * H q k := fun q k => rfl
  refine ⟨fun q => H q (n + 1), δ / 4, by positivity, fun p hp q hq hpq => ?_⟩
  have key : ∀ k ≤ n + 1, H q k = θ (x p k) (x q k) * H p k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := hθ p₀ hp₀ p₀ hp₀ p₀ hp₀ (by simpa) (by simpa) (by simpa)
      rw [hH0, hH0, hx0, hx0, mul_one]
      exact (mul_eq_left.1 h1).symm
    | succ k ih =>
      intro hk
      have hk' : k ≤ n + 1 := by omega
      have a1 := hstep p hp k
      have a2 := hstep q hq k
      have a3 := (hcross p q k hk').trans_lt hpq
      have a4 := (hcross p q (k + 1) hk).trans_lt hpq
      have a5 : dist (x p k) (x q (k + 1)) < δ := by
        linarith [dist_triangle (x p k) (x q k) (x q (k + 1))]
      rw [hHs, hHs, ih hk', ← mul_assoc, ← mul_assoc,
        hθ _ (hxQ p hp k hk') _ (hxQ q hq k hk') _ (hxQ q hq _ hk) (by linarith) (by linarith) a5,
        hθ _ (hxQ p hp k hk') _ (hxQ p hp _ hk) _ (hxQ q hq _ hk) (by linarith) (by linarith) a5]
  have := key (n + 1) le_rfl
  rwa [hx1, hx1] at this

end Cocycle

/-- The straight path. -/
def seg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p q : V) : Path p q where
  toFun t := p + (t : ℝ) • (q - p)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem seg_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} (hK : Convex ℝ K)
    {p q : V} (hp : p ∈ K) (hq : q ∈ K) (t : I) : seg p q t ∈ K :=
  hK.add_smul_sub_mem hp hq t.2

theorem seg_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : V) :
    seg p p = Path.refl p := by ext t; simp [seg]

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- Two paths are homotopic, with fixed end points, inside `U`. -/
def HomotopicIn (U : Set X) {x y : X} (p q : Path x y) : Prop :=
  ∃ H : p.Homotopy q, ∀ z, H z ∈ U

/-- An assignment of group elements to the paths inside the members of `𝒰`. -/
structure LocalFunctor (X G : Type*) [TopologicalSpace X] [Group G] (𝒰 : Set (Set X)) where
  F : ∀ {x y : X}, Path x y → G
  trans : ∀ U ∈ 𝒰, ∀ {x y z : X} (p : Path x y) (q : Path y z), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) →
    F (p.trans q) = F q * F p
  homotopic : ∀ U ∈ 𝒰, ∀ {x y : X} (p q : Path x y), HomotopicIn U p q → F p = F q

namespace LocalFunctor
variable {𝒰 : Set (Set X)} (L : LocalFunctor X G 𝒰)

theorem congr {x y x' y' : X} {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t) :
    L.F p = L.F q := by
  have h0 : x = x' := by simpa using h 0
  have h1 : y = y' := by simpa using h 1
  subst h0 h1
  rw [show p = q from Path.ext (funext h)]

theorem refl {U : Set X} (hU : U ∈ 𝒰) {x : X} (hx : x ∈ U) : L.F (Path.refl x) = 1 := by
  have h1 := L.trans U hU (Path.refl x) (Path.refl x) (fun _ => hx) fun _ => hx
  rw [Path.refl_trans_refl] at h1
  exact (mul_eq_left.1 h1.symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Triangles in a convex set that `f` maps into a member of the cover. -/
theorem triangle {U : Set X} (hU : U ∈ 𝒰) (f : C(V, X)) {K : Set V} (hK : Convex ℝ K)
    (hf : ∀ v ∈ K, f v ∈ U) {p q r : V} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) :
    L.F ((seg q r).map f.continuous) * L.F ((seg p q).map f.continuous) =
      L.F ((seg p r).map f.continuous) := by
  rw [← L.trans U hU _ _ (fun t => hf _ (seg_mem hK hp hq t)) fun t => hf _ (seg_mem hK hq hr t),
    ← Path.map_trans]
  set a := (seg p q).trans (seg q r)
  have ha : ∀ t, a t ∈ K := fun t => by
    have : a t ∈ range a := ⟨t, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact seg_mem hK hp hq s
    · rw [← hs]; exact seg_mem hK hq hr s
  let H : a.Homotopy (seg p r) :=
    { toFun := fun z => a z.2 + (z.1 : ℝ) • (seg p r z.2 - a z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun s t ht => by
        rcases ht with rfl | rfl <;> simp }
  refine L.homotopic U hU _ _ ⟨H.map f, fun z => hf _ ?_⟩
  exact hK.add_smul_sub_mem (ha z.2) (seg_mem hK hp hr z.2) z.1.2

/-- On a compact convex set there is a function `h` whose local changes are given by `F`. -/
theorem exists_primitive (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hc : ⋃₀ 𝒰 = univ) (f : C(V, X)) {Q : Set V}
    (hQ : Convex ℝ Q) (hQc : IsCompact Q) {p₀ : V} (hp₀ : p₀ ∈ Q) :
    ∃ (h : V → G) (ε : ℝ), 0 < ε ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q < ε →
      h q = L.F ((seg p q).map f.continuous) * h p := by
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric_sUnion (s := Q)
    (c := (fun U => f ⁻¹' U) '' 𝒰) hQc
    (by rintro _ ⟨U, hU, rfl⟩; exact (h𝒰 U hU).preimage f.continuous) (fun v _ => by
      obtain ⟨U, hU, hv⟩ : f v ∈ ⋃₀ 𝒰 := hc ▸ mem_univ _
      exact ⟨_, ⟨U, hU, rfl⟩, hv⟩)
  refine cocycle_exact hQ hQc.isBounded hp₀ _ hδ fun p hp q hq r hr h1 h2 h3 => ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hbU⟩ := hb p hp
  exact L.triangle hU f (convex_ball p δ) (fun v hv => hbU hv) (mem_ball_self hδ)
    (mem_ball'.2 h1) (mem_ball'.2 h3)

/-- `h` is a primitive along the path `p`. -/
def IsPrim {x y : X} (p : Path x y) (h : ℝ → G) : Prop :=
  ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < ε →
    h t = L.F ((seg s t).map (f := p.extend) p.continuous_extend) * h s

theorem IsPrim.unique {x y : X} {p : Path x y} {h h' : ℝ → G} (H : L.IsPrim p h)
    (H' : L.IsPrim p h') : h 1 * (h 0)⁻¹ = h' 1 * (h' 0)⁻¹ := by
  obtain ⟨ε, hε, H⟩ := H
  obtain ⟨ε', hε', H'⟩ := H'
  have := chain_unit (P := fun t => (h t)⁻¹ * h' t = (h 0)⁻¹ * h' 0) rfl (lt_min hε hε')
    fun s hs t ht hst hP => by
      rw [H s hs t ht (hst.trans_le (min_le_left _ _)),
        H' s hs t ht (hst.trans_le (min_le_right _ _)), ← hP]; group
  have h2 : h' 1 = h 1 * ((h 0)⁻¹ * h' 0) := by rw [← this]; group
  rw [h2]; group

variable (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hc : ⋃₀ 𝒰 = univ)
include h𝒰 hc

theorem exists_isPrim {x y : X} (p : Path x y) : ∃ h, L.IsPrim p h := by
  obtain ⟨h, ε, hε, hh⟩ := L.exists_primitive h𝒰 hc ⟨p.extend, p.continuous_extend⟩
    (convex_Icc (0 : ℝ) 1) isCompact_Icc (left_mem_Icc.2 zero_le_one)
  exact ⟨h, ε, hε, fun s hs t ht hst => hh s hs t ht (by rwa [dist_comm, Real.dist_eq])⟩

/-- The value of the extension on a path. -/
def ext {x y : X} (p : Path x y) : G :=
  (L.exists_isPrim h𝒰 hc p).choose 1 * ((L.exists_isPrim h𝒰 hc p).choose 0)⁻¹

theorem ext_eq {x y : X} {p : Path x y} {h : ℝ → G} (H : L.IsPrim p h) :
    L.ext h𝒰 hc p = h 1 * (h 0)⁻¹ :=
  IsPrim.unique L (L.exists_isPrim h𝒰 hc p).choose_spec H

theorem ext_local {U : Set X} (hU : U ∈ 𝒰) {x y : X} {p : Path x y} (hp : ∀ t, p t ∈ U) :
    L.ext h𝒰 hc p = L.F p := by
  let f : C(ℝ, X) := ⟨p.extend, p.continuous_extend⟩
  have hf : ∀ v ∈ Icc (0 : ℝ) 1, f v ∈ U := fun v hv => by
    change p.extend v ∈ U; rw [Path.extend_apply p hv]; exact hp _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [L.ext_eq h𝒰 hc (h := fun t => L.F ((seg 0 t).map f.continuous))
    ⟨1, one_pos, fun s hs t ht _ => (L.triangle hU f (convex_Icc 0 1) hf h0 hs ht).symm⟩]
  have e1 : L.F ((seg (0 : ℝ) 1).map f.continuous) = L.F p := L.congr fun t => by
    change p.extend (0 + (t : ℝ) • (1 - 0)) = p t
    simp
  have e0 : L.F ((seg (0 : ℝ) 0).map f.continuous) = 1 := by
    have h1 : L.F ((seg (0 : ℝ) 0).map f.continuous) = L.F (Path.refl (f 0)) := L.congr fun t => by
      rw [seg_self]; rfl
    rw [h1, L.refl hU (hf 0 h0)]
  rw [e1, e0, inv_one, mul_one]

theorem ext_trans {x y z : X} (p : Path x y) (q : Path y z) :
    L.ext h𝒰 hc (p.trans q) = L.ext h𝒰 hc q * L.ext h𝒰 hc p := by
  obtain ⟨h, ε, hε, H⟩ := L.exists_isPrim h𝒰 hc (p.trans q)
  have hp : L.IsPrim p fun t => h (t / 2) := by
    refine ⟨ε, hε, fun s hs t ht hst => ?_⟩
    beta_reduce
    rw [H (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t / 2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
        rw [← sub_div, abs_div, abs_two]; linarith [abs_nonneg (t - s)])]
    congr 1
    refine L.congr fun r => ?_
    change (p.trans q).extend (s / 2 + (r : ℝ) • (t / 2 - s / 2)) = p.extend (s + (r : ℝ) • (t - s))
    have hm : s + (r : ℝ) • (t - s) ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1).add_smul_sub_mem hs ht r.2
    have e : s / 2 + (r : ℝ) • (t / 2 - s / 2) = (s + (r : ℝ) • (t - s)) / 2 := by
      simp only [smul_eq_mul]; ring
    rw [e, Path.extend_apply _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, Path.trans_apply,
      dif_pos (by change _ / 2 ≤ _; linarith [hm.2]), Path.extend_apply _ hm]
    congr 1; apply Subtype.ext; change 2 * (_ / 2) = _; ring
  have hq : L.IsPrim q fun t => h ((1 + t) / 2) := by
    refine ⟨ε, hε, fun s hs t ht hst => ?_⟩
    beta_reduce
    rw [H ((1 + s) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ ((1 + t) / 2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
        rw [show (1 + t) / 2 - (1 + s) / 2 = (t - s) / 2 by ring, abs_div, abs_two]
        linarith [abs_nonneg (t - s)])]
    congr 1
    refine L.congr fun r => ?_
    change (p.trans q).extend ((1 + s) / 2 + (r : ℝ) • ((1 + t) / 2 - (1 + s) / 2)) =
      q.extend (s + (r : ℝ) • (t - s))
    have hm : s + (r : ℝ) • (t - s) ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1).add_smul_sub_mem hs ht r.2
    have e : (1 + s) / 2 + (r : ℝ) • ((1 + t) / 2 - (1 + s) / 2) =
        (1 + (s + (r : ℝ) • (t - s))) / 2 := by simp only [smul_eq_mul]; ring
    rw [e, Path.extend_apply _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, Path.trans_apply,
      Path.extend_apply _ hm]
    split_ifs with h2
    · have h3 : s + (r : ℝ) • (t - s) = 0 := by
        have h4 : (1 + (s + (r : ℝ) • (t - s))) / 2 ≤ 1 / 2 := h2
        linarith [hm.1]
      have e1 : (⟨2 * ((1 + (s + (r : ℝ) • (t - s))) / 2), by
          constructor <;> rw [h3] <;> norm_num⟩ : I) = 1 := by
        apply Subtype.ext; change 2 * (_ / 2) = (1 : ℝ); rw [h3]; ring
      have e2 : (⟨s + (r : ℝ) • (t - s), hm⟩ : I) = 0 := Subtype.ext h3
      rw [e2, q.source]
      exact (congrArg p e1).trans p.target
    · congr 1; apply Subtype.ext; change 2 * (_ / 2) - 1 = _; ring
  rw [L.ext_eq h𝒰 hc ⟨ε, hε, H⟩, L.ext_eq h𝒰 hc hp, L.ext_eq h𝒰 hc hq]
  norm_num

theorem ext_homotopic {x y : X} {p q : Path x y} (hpq : p.Homotopic q) :
    L.ext h𝒰 hc p = L.ext h𝒰 hc q := by
  obtain ⟨H⟩ := hpq
  let P : ℝ → I := projIcc 0 1 zero_le_one
  let f : C(ℝ × ℝ, X) := ⟨fun v => H (P v.1, P v.2), by
    have : Continuous P := continuous_projIcc
    fun_prop⟩
  have hQ : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨h, ε, hε, hh⟩ := L.exists_primitive h𝒰 hc f hQ (isCompact_Icc.prod isCompact_Icc)
    (p₀ := (0, 0)) ⟨h0, h0⟩
  have hd1 : ∀ a s t : ℝ, |t - s| < ε → dist (a, s) (a, t) < ε := fun a s t hst => by
    rw [Prod.dist_eq]; simpa [dist_comm s t, Real.dist_eq, hε] using hst
  have hd2 : ∀ a s t : ℝ, |t - s| < ε → dist (s, a) (t, a) < ε := fun a s t hst => by
    rw [Prod.dist_eq]; simpa [dist_comm s t, Real.dist_eq, hε] using hst
  have hP0 : P 0 = 0 := projIcc_left _
  have hP1 : P 1 = 1 := projIcc_right _
  -- top and bottom
  have hbot : L.IsPrim p fun t => h (0, t) := ⟨ε, hε, fun s hs t ht hst => by
    beta_reduce
    rw [hh (0, s) ⟨h0, hs⟩ (0, t) ⟨h0, ht⟩ (hd1 _ _ _ hst)]
    congr 1
    refine L.congr fun r => ?_
    change H (P (0 + (r : ℝ) • (0 - 0)), P (s + (r : ℝ) • (t - s))) = p.extend _
    rw [sub_zero, smul_zero, add_zero, hP0]; exact H.apply_zero _⟩
  have htop : L.IsPrim q fun t => h (1, t) := ⟨ε, hε, fun s hs t ht hst => by
    beta_reduce
    rw [hh (1, s) ⟨h1, hs⟩ (1, t) ⟨h1, ht⟩ (hd1 _ _ _ hst)]
    congr 1
    refine L.congr fun r => ?_
    change H (P (1 + (r : ℝ) • (1 - 1)), P (s + (r : ℝ) • (t - s))) = q.extend _
    rw [sub_self, smul_zero, add_zero, hP1]; exact H.apply_one _⟩
  -- the sides
  have hside : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x' : X, (∀ s, f (s, a) = x') → h (1, a) = h (0, a) := by
    intro a ha x' hx'
    refine chain_unit (P := fun s => h (s, a) = h (0, a)) rfl hε fun s hs t ht hst hP => ?_
    rw [hh (s, a) ⟨hs, ha⟩ (t, a) ⟨ht, ha⟩ (hd2 _ _ _ hst), hP]
    have : L.F ((seg (s, a) (t, a)).map f.continuous) = L.F (Path.refl x') := L.congr fun r => by
      change f ((s, a) + (r : ℝ) • ((t, a) - (s, a))) = x'
      have : (s, a) + (r : ℝ) • ((t, a) - (s, a)) = (s + (r : ℝ) • (t - s), a) := by
        ext <;> simp
      rw [this, hx']
    obtain ⟨U, hU, hxU⟩ : x' ∈ ⋃₀ 𝒰 := hc ▸ mem_univ _
    rw [this, L.refl hU hxU, one_mul]
  have s0 := hside 0 h0 x fun s => by change H (P s, P 0) = x; rw [hP0]; simp
  have s1 := hside 1 h1 y fun s => by change H (P s, P 1) = y; rw [hP1]; simp
  rw [L.ext_eq h𝒰 hc hbot, L.ext_eq h𝒰 hc htop, s0, s1]

end LocalFunctor

/-- **Van Kampen, existence part.** A local functor extends to all paths. -/
theorem LocalFunctor.exists_extend {𝒰 : Set (Set X)} (L : LocalFunctor X G 𝒰)
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hc : ⋃₀ 𝒰 = univ) :
    ∃ Φ : LocalFunctor X G {univ}, ∀ U ∈ 𝒰, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) →
      Φ.F p = L.F p :=
  ⟨{ F := L.ext h𝒰 hc
     trans := fun _ _ _ _ _ p q _ _ => L.ext_trans h𝒰 hc p q
     homotopic := fun _ _ _ _ _ _ h => L.ext_homotopic h𝒰 hc ⟨h.choose⟩ },
    fun _ hU _ _ _ hp => L.ext_local h𝒰 hc hU hp⟩

/-- **Van Kampen, generation part.** If a functor takes values in a subgroup on the paths in the
members of an open cover, then on all paths. -/
theorem LocalFunctor.mem_of_local {𝒰 : Set (Set X)} (Φ : LocalFunctor X G {univ})
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hc : ⋃₀ 𝒰 = univ) (S : Subgroup G)
    (hS : ∀ U ∈ 𝒰, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → Φ.F p ∈ S) {x y : X}
    (p : Path x y) : Φ.F p ∈ S := by
  let f : C(ℝ, X) := ⟨p.extend, p.continuous_extend⟩
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric_sUnion (s := Icc (0 : ℝ) 1)
    (c := (fun U => f ⁻¹' U) '' 𝒰) isCompact_Icc
    (by rintro _ ⟨U, hU, rfl⟩; exact (h𝒰 U hU).preimage f.continuous) (fun v _ => by
      obtain ⟨U, hU, hv⟩ : f v ∈ ⋃₀ 𝒰 := hc ▸ mem_univ _
      exact ⟨_, ⟨U, hU, rfl⟩, hv⟩)
  have h0 : Φ.F ((seg (0 : ℝ) 0).map f.continuous) ∈ S := by
    have h1 : Φ.F ((seg (0 : ℝ) 0).map f.continuous) = Φ.F (Path.refl (f 0)) := Φ.congr fun t => by
      rw [seg_self]; rfl
    rw [h1, Φ.refl (mem_singleton _) (mem_univ _)]; exact one_mem _
  have h1 := chain_unit (P := fun t => Φ.F ((seg (0 : ℝ) t).map f.continuous) ∈ S) h0 hδ
    fun s hs t ht hst hP => by
      rw [← Φ.triangle (mem_singleton _) f convex_univ (fun _ _ => mem_univ _) (mem_univ 0)
        (mem_univ s) (mem_univ t)]
      obtain ⟨_, ⟨U, hU, rfl⟩, hbU⟩ := hb s hs
      refine mul_mem (hS U hU _ fun r => hbU ?_) hP
      exact seg_mem (convex_ball s δ) (mem_ball_self hδ) (by rwa [mem_ball, Real.dist_eq]) r
  have e1 : Φ.F ((seg (0 : ℝ) 1).map f.continuous) = Φ.F p := Φ.congr fun t => by
    change p.extend (0 + (t : ℝ) • (1 - 0)) = p t
    simp
  rwa [e1] at h1

end BingProblem
