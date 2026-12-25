module

public import BingProblem.Glue
public import Mathlib.Topology.CompactOpen

/-!
# Section 4: the periodic family, the folding map, and the existence of `Closing`
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

theorem S1_rep (s : S1) : ∃ τ ∈ Ico (0 : ℝ) 1, (τ : S1) = s := by
  have h : s ∈ ((↑) '' Ico (0 : ℝ) (0 + 1) : Set S1) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ s
  simpa using h

theorem contOn_closed_cover {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    {O A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hO : O ⊆ A ∪ B)
    (h1 : ContinuousOn f (O ∩ A)) (h2 : ContinuousOn f (O ∩ B)) : ContinuousOn f O := by
  have e : O = (O ∩ A) ∪ (O ∩ B) := by rw [← inter_union_distrib_left, inter_eq_left.2 hO]
  intro x hx
  rw [e]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hxA : x ∈ A
    · exact h1 x ⟨hx, hxA⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxA (closure_minimal inter_subset_right hA hc)
  · by_cases hxB : x ∈ B
    · exact h2 x ⟨hx, hxB⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxB (closure_minimal inter_subset_right hB hc)

/-- The data of a clean step, a tube, and the inverse maps `Fi (τ, x) = (G τ)⁻¹ x`, with the size
estimate that makes the folding map possible. -/
structure FoldData (K : Set E3) (κ : ℝ → E3) (v₀ v₁ : ℝ) (Ua : Set E3) (G : ℝ → E3 → E3)
    (u : ℝ → ℝ) (e : ℝ) (O : Set E3) (θ : E3 → ℝ) (r : ℝ) (Fi : ℝ × E3 → E3) : Prop where
  step : IsCleanStep K κ v₀ v₁ Ua G u
  tube : IsTube K κ v₀ v₁ Ua (G 1) e O θ
  coord : IsCoord K κ
  lo : -1 / 2 < v₀
  hi : v₁ < 1 / 2
  trans : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), G 1 (κ v) = κ (v + (v₁ - v₀))
  Fi_cont : ContinuousOn Fi {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ G z.1 '' Ua}
  Fi_apply : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ua, Fi (τ, G τ y) = y
  dom : ∀ x ∈ O, ∀ τ ∈ Icc (0 : ℝ) 1, x ∈ G τ '' Ua
  small : ∀ x ∈ O, ∀ τ ∈ Icc (0 : ℝ) 1, Fi (τ, x) ∈ ball (κ v₀) r

namespace FoldData
variable {K : Set E3} {κ : ℝ → E3} {v₀ v₁ : ℝ} {Ua : Set E3} {G : ℝ → E3 → E3} {u : ℝ → ℝ}
  {e : ℝ} {O : Set E3} {θ : E3 → ℝ} {r : ℝ} {Fi : ℝ × E3 → E3}
  (d : FoldData K κ v₀ v₁ Ua G u e O θ r Fi)

/-- `τ(x) = (θ x - v₀)/L`. -/
def tauOf (θ : E3 → ℝ) (v₀ v₁ : ℝ) (x : E3) : ℝ := (θ x - v₀) / (v₁ - v₀)

include d

theorem L_pos : 0 < v₁ - v₀ := sub_pos.2 d.step.lt

theorem Fi_K {x : E3} (hx : x ∈ O) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Fi (τ, x) ∈ K ↔ x ∈ K := by
  obtain ⟨y, hy, rfl⟩ := d.dom x hx τ hτ
  rw [d.Fi_apply τ hτ y hy, d.step.inv τ hτ y hy]

theorem Fi_comp {O' : Set E3} {f : E3 → ℝ} {g : E3 → E3} (hf : ContinuousOn f O')
    (hg : ContinuousOn g O') (hf' : ∀ x ∈ O', f x ∈ Icc (0 : ℝ) 1) (hg' : ∀ x ∈ O', g x ∈ O) :
    ContinuousOn (fun x => Fi (f x, g x)) O' :=
  d.Fi_cont.comp (hf.prodMk hg) fun x hx => ⟨hf' x hx, d.dom _ (hg' x hx) _ (hf' x hx)⟩

theorem low_mem {x : E3} (hx : x ∈ O) (h : θ x ≤ v₀) : x ∈ OA O θ v₀ e := by
  have := d.tube.range x hx
  refine ⟨hx, ?_⟩; rw [abs_lt]; constructor <;> linarith [this.1, d.tube.e_pos]

theorem high_mem {x : E3} (hx : x ∈ O) (h : v₁ ≤ θ x) :
    ∃ y ∈ OA O θ v₀ e, G 1 y = x ∧ θ x = θ y + (v₁ - v₀) := by
  have := d.tube.range x hx
  have h1 : x ∈ G 1 '' OA O θ v₀ e := by
    rw [OA, d.tube.O2_image]
    refine ⟨hx, ?_⟩; rw [abs_lt]; constructor <;> linarith [this.2, d.tube.e_pos]
  obtain ⟨y, hy, rfl⟩ := h1
  exact ⟨y, hy, rfl, d.tube.theta_h hy⟩

theorem Fi_zero {x : E3} (hx : x ∈ Ua) : Fi (0, x) = x := by
  have := d.Fi_apply 0 ⟨le_rfl, zero_le_one⟩ x hx
  rwa [d.step.zero x hx] at this

theorem Fi_one {x : E3} (hx : x ∈ Ua) : Fi (1, G 1 x) = x :=
  d.Fi_apply 1 ⟨zero_le_one, le_rfl⟩ x hx

theorem tau_low {x : E3} (hx : x ∈ O) (h : θ x ≤ v₀) :
    1 + tauOf θ v₀ v₁ x ∈ Icc (0 : ℝ) 1 := by
  have h1 := (d.tube.range x hx).1
  have h2 := d.tube.e_lt
  have hL := d.L_pos
  have h3 : -1 ≤ (θ x - v₀) / (v₁ - v₀) := by rw [le_div_iff₀ hL]; linarith
  have h4 : (θ x - v₀) / (v₁ - v₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  unfold tauOf; constructor <;> linarith

theorem tau_mid {x : E3} (h : v₀ ≤ θ x) (h' : θ x ≤ v₁) : tauOf θ v₀ v₁ x ∈ Icc (0 : ℝ) 1 := by
  have hL := d.L_pos
  unfold tauOf
  exact ⟨div_nonneg (by linarith) hL.le, by rw [div_le_one hL]; linarith⟩

theorem tau_shift {x y : E3} (h : θ x = θ y + (v₁ - v₀)) :
    tauOf θ v₀ v₁ x = tauOf θ v₀ v₁ y + 1 := by
  have hL := d.L_pos.ne'
  unfold tauOf; rw [h]; field_simp; ring

theorem tau_cont : Continuous (tauOf θ v₀ v₁) := by
  have := d.tube.cont
  unfold tauOf; fun_prop

omit d in
/-- The folding map on `O`. -/
def psi (G : ℝ → E3 → E3) (Ua : Set E3) (θ : E3 → ℝ) (v₀ v₁ : ℝ) (Fi : ℝ × E3 → E3) (x : E3) :
    E3 := by
  classical
  exact if θ x ≤ v₀ then Fi (1 + tauOf θ v₀ v₁ x, G 1 x)
    else if θ x ≤ v₁ then Fi (tauOf θ v₀ v₁ x, x)
    else Fi (tauOf θ v₀ v₁ x - 1, Function.invFunOn (G 1) Ua x)

omit d in
theorem psi_low {x : E3} (h : θ x ≤ v₀) :
    psi G Ua θ v₀ v₁ Fi x = Fi (1 + tauOf θ v₀ v₁ x, G 1 x) := by
  unfold psi; rw [if_pos h]

theorem psi_mid {x : E3} (hx : x ∈ O) (h : v₀ ≤ θ x) (h' : θ x ≤ v₁) :
    psi G Ua θ v₀ v₁ Fi x = Fi (tauOf θ v₀ v₁ x, x) := by
  rcases h.eq_or_lt with h1 | h1
  · rw [psi_low h1.symm.le]
    have : tauOf θ v₀ v₁ x = 0 := by unfold tauOf; rw [← h1]; simp
    have hU := d.tube.OA_sub (d.low_mem hx h1.symm.le)
    rw [this, add_zero, d.Fi_one hU, d.Fi_zero hU]
  · unfold psi; rw [if_neg (not_le.2 h1), if_pos h']

theorem psi_high {x : E3} (hx : x ∈ O) (h : v₁ ≤ θ x) :
    psi G Ua θ v₀ v₁ Fi x = Fi (tauOf θ v₀ v₁ x - 1, Function.invFunOn (G 1) Ua x) := by
  have hlt := d.step.lt
  rcases h.eq_or_lt with h1 | h1
  · rw [d.psi_mid hx (hlt.le.trans h) h1.symm.le]
    have : tauOf θ v₀ v₁ x = 1 := by
      unfold tauOf; rw [← h1]; exact div_self d.L_pos.ne'
    obtain ⟨y, hy, rfl, -⟩ := d.high_mem hx h
    have hU := d.tube.OA_sub hy
    rw [this, sub_self, d.Fi_one hU,
      (injOn_of_emb (d.step.emb 1 ⟨zero_le_one, le_rfl⟩)).leftInvOn_invFunOn hU, d.Fi_zero hU]
  · unfold psi; rw [if_neg (not_le.2 (hlt.trans h1)), if_neg (not_le.2 h1)]

/-- `ψ x = (G τ)⁻¹ x'` for some `τ ∈ [0,1]` and a representative `x' ∈ O` of the same class. -/
theorem psi_form {x : E3} (hx : x ∈ O) : ∃ τ ∈ Icc (0 : ℝ) 1, ∃ x' ∈ O,
    psi G Ua θ v₀ v₁ Fi x = Fi (τ, x') ∧ (x' ∈ K ↔ x ∈ K) := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total (θ x) v₀ with h | h
  · have hA := d.low_mem hx h
    exact ⟨_, d.tau_low hx h, _, (d.tube.h_mem hA).1, psi_low h,
      d.step.inv 1 o1 _ (d.tube.OA_sub hA)⟩
  · rcases le_total (θ x) v₁ with h' | h'
    · exact ⟨_, d.tau_mid h h', x, hx, d.psi_mid hx h h', Iff.rfl⟩
    · obtain ⟨y, hy, rfl, hθ⟩ := d.high_mem hx h'
      have hU := d.tube.OA_sub hy
      refine ⟨tauOf θ v₀ v₁ y, ?_, y, hy.1, ?_, (d.step.inv 1 o1 _ hU).symm⟩
      · have h1 := abs_lt.1 hy.2
        refine d.tau_mid (by linarith) ?_
        linarith [d.tube.e_lt, h1.2]
      · rw [d.psi_high hx h', d.tau_shift hθ, add_sub_cancel_right,
          (injOn_of_emb (d.step.emb 1 o1)).leftInvOn_invFunOn hU]

theorem psi_cont : ContinuousOn (psi G Ua θ v₀ v₁ Fi) O := by
  have hθ := d.tube.cont
  have hτ := d.tau_cont
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG := contOn_of_emb (d.step.emb 1 o1)
  refine contOn_closed_cover (isClosed_le hθ continuous_const) (isClosed_le continuous_const hθ)
    (fun x _ => le_total (θ x) v₀) ?_ (contOn_closed_cover (isClosed_le hθ continuous_const)
      (isClosed_le continuous_const hθ) (fun x _ => le_total (θ x) v₁) ?_ ?_)
  · refine ContinuousOn.congr (d.Fi_comp (O' := O ∩ {x | θ x ≤ v₀}) (by fun_prop)
      (hG.mono fun x hx => d.tube.OA_sub (d.low_mem hx.1 hx.2)) (fun x hx => d.tau_low hx.1 hx.2)
      fun x hx => (d.tube.h_mem (d.low_mem hx.1 hx.2)).1) fun x hx => psi_low hx.2
  · refine ContinuousOn.congr (d.Fi_comp (O' := (O ∩ {x | v₀ ≤ θ x}) ∩ {x | θ x ≤ v₁})
      hτ.continuousOn continuousOn_id (fun x hx => d.tau_mid hx.1.2 hx.2) fun x hx => hx.1.1)
      fun x hx => d.psi_mid hx.1.1 hx.1.2 hx.2
  · have hi := invFunOn_contOn (d.step.emb 1 o1)
    refine ContinuousOn.congr (d.Fi_comp (O' := (O ∩ {x | v₀ ≤ θ x}) ∩ {x | v₁ ≤ θ x})
      (by fun_prop) (hi.mono fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_)
      fun x hx => d.psi_high hx.1.1 hx.2
    · obtain ⟨y, hy, rfl, -⟩ := d.high_mem hx.1.1 hx.2
      exact ⟨y, d.tube.OA_sub hy, rfl⟩
    · obtain ⟨y, hy, rfl, hθy⟩ := d.high_mem hx.1.1 hx.2
      rw [d.tau_shift hθy, add_sub_cancel_right]
      have h1 := abs_lt.1 hy.2
      have h2 : v₁ ≤ θ (G 1 y) := hx.2
      exact d.tau_mid (by linarith) (by linarith [d.tube.e_lt, h1.2])
    · obtain ⟨y, hy, rfl, -⟩ := d.high_mem hx.1.1 hx.2
      rw [(injOn_of_emb (d.step.emb 1 o1)).leftInvOn_invFunOn (d.tube.OA_sub hy)]; exact hy.1

theorem psi_resp {x : E3} (hx : x ∈ OA O θ v₀ e) :
    psi G Ua θ v₀ v₁ Fi x = psi G Ua θ v₀ v₁ Fi (G 1 x) := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hθ := d.tube.theta_h hx
  have h1 := abs_lt.1 hx.2
  have h2 := d.tube.e_lt
  have hGO := (d.tube.h_mem hx).1
  rcases le_total (θ x) v₀ with h | h
  · rw [psi_low h, d.psi_mid hGO (by linarith) (by linarith), d.tau_shift hθ, add_comm]
  · rw [d.psi_mid hx.1 h (by linarith), d.psi_high hGO (by linarith), d.tau_shift hθ,
      add_sub_cancel_right,
      (injOn_of_emb (d.step.emb 1 o1)).leftInvOn_invFunOn (d.tube.OA_sub hx)]

/-- **Lemma 4.6**: the folding map. -/
theorem exists_Phi : ∃ Φ : C(ClosedUp O (OA O θ v₀ e) (G 1), E3), ∀ x : O,
    Φ (closedUpProj O (OA O θ v₀ e) (G 1) x) = psi G Ua θ v₀ v₁ Fi x := by
  have hresp : ∀ a b : O, (glueSetoid O (OA O θ v₀ e) (G 1)).r a b →
      psi G Ua θ v₀ v₁ Fi a = psi G Ua θ v₀ v₁ Fi b := by
    intro a b hab
    have : closedUpProj O (OA O θ v₀ e) (G 1) a = closedUpProj O (OA O θ v₀ e) (G 1) b :=
      Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1)) hab
    rcases (d.tube.proj_eq_iff d.step _ _).1 this with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h2]; exact d.psi_resp h1
    · rw [h2]; exact (d.psi_resp h1).symm
  exact ⟨⟨Quotient.lift (s := glueSetoid O (OA O θ v₀ e) (G 1))
    (fun a : O => psi G Ua θ v₀ v₁ Fi a) hresp, Continuous.quotient_lift
      (continuousOn_iff_continuous_domRestrict.1 d.psi_cont) hresp⟩, fun x => rfl⟩

omit d in
/-- The homotopy `F_s` of Lemma 4.6. -/
def foldH (G : ℝ → E3 → E3) (θ : E3 → ℝ) (v₀ v₁ : ℝ) (Fi : ℝ × E3 → E3) (q : E3 × ℝ) : E3 := by
  classical
  exact if θ q.1 ≤ v₀ then Fi (1 + q.2 * tauOf θ v₀ v₁ q.1, G 1 q.1)
    else Fi (q.2 * tauOf θ v₀ v₁ q.1, q.1)

theorem foldH_high {q : E3 × ℝ} (hx : q.1 ∈ OA O θ v₀ e) (h : v₀ ≤ θ q.1) :
    foldH G θ v₀ v₁ Fi q = Fi (q.2 * tauOf θ v₀ v₁ q.1, q.1) := by
  rcases h.eq_or_lt with h1 | h1
  · have : tauOf θ v₀ v₁ q.1 = 0 := by unfold tauOf; rw [← h1]; simp
    unfold foldH; rw [if_pos h1.symm.le, this, mul_zero, add_zero, d.Fi_one (d.tube.OA_sub hx),
      d.Fi_zero (d.tube.OA_sub hx)]
  · unfold foldH; rw [if_neg (not_le.2 h1)]

theorem foldH_low_mem {x : E3} (hx : x ∈ O) (h : θ x ≤ v₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 + s * tauOf θ v₀ v₁ x ∈ Icc (0 : ℝ) 1 := by
  have h1 := d.tau_low hx h
  have h2 : tauOf θ v₀ v₁ x ≤ 0 := by linarith [h1.2]
  constructor <;> nlinarith [hs.1, hs.2, h1.1]

theorem foldH_high_mem {x : E3} (hx : x ∈ OA O θ v₀ e) (h : v₀ ≤ θ x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : s * tauOf θ v₀ v₁ x ∈ Icc (0 : ℝ) 1 := by
  have h1 := d.tau_mid h (by linarith [(abs_lt.1 hx.2).2, d.tube.e_lt])
  constructor <;> nlinarith [hs.1, hs.2, h1.1, h1.2]

theorem foldH_form {q : E3 × ℝ} (hx : q.1 ∈ OA O θ v₀ e) (hs : q.2 ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ Icc (0 : ℝ) 1, ∃ x' ∈ O, foldH G θ v₀ v₁ Fi q = Fi (τ, x') ∧ (x' ∈ K ↔ q.1 ∈ K) := by
  rcases le_total (θ q.1) v₀ with h | h
  · refine ⟨_, d.foldH_low_mem hx.1 h hs, _, (d.tube.h_mem hx).1, ?_,
      d.step.inv 1 ⟨zero_le_one, le_rfl⟩ _ (d.tube.OA_sub hx)⟩
    unfold foldH; rw [if_pos h]
  · exact ⟨_, d.foldH_high_mem hx h hs, _, hx.1, d.foldH_high hx h, Iff.rfl⟩

theorem foldH_cont : ContinuousOn (foldH G θ v₀ v₁ Fi) (OA O θ v₀ e ×ˢ Icc 0 1) := by
  have hθ := d.tube.cont
  have hτ := d.tau_cont
  have hG := contOn_of_emb (d.step.emb 1 ⟨zero_le_one, le_rfl⟩)
  refine contOn_closed_cover (A := {q : E3 × ℝ | θ q.1 ≤ v₀}) (B := {q : E3 × ℝ | v₀ ≤ θ q.1})
    (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop))
    (fun q _ => le_total (θ q.1) v₀) ?_ ?_
  · have : ContinuousOn (fun q : E3 × ℝ => Fi (1 + q.2 * tauOf θ v₀ v₁ q.1, G 1 q.1))
        ((OA O θ v₀ e ×ˢ Icc 0 1) ∩ {q | θ q.1 ≤ v₀}) := by
      refine d.Fi_cont.comp (ContinuousOn.prodMk (by fun_prop) ?_) fun q hq => ?_
      · exact hG.comp continuousOn_fst fun q hq => d.tube.OA_sub hq.1.1
      · have h1 := d.foldH_low_mem hq.1.1.1 hq.2 hq.1.2
        exact ⟨h1, d.dom _ (d.tube.h_mem hq.1.1).1 _ h1⟩
    refine this.congr fun q hq => ?_
    unfold foldH; rw [if_pos (show θ q.1 ≤ v₀ from hq.2)]
  · have : ContinuousOn (fun q : E3 × ℝ => Fi (q.2 * tauOf θ v₀ v₁ q.1, q.1))
        ((OA O θ v₀ e ×ˢ Icc 0 1) ∩ {q | v₀ ≤ θ q.1}) := by
      refine d.Fi_cont.comp (ContinuousOn.prodMk (by fun_prop) continuousOn_fst) fun q hq => ?_
      have h1 := d.foldH_high_mem hq.1.1 hq.2 hq.1.2
      exact ⟨h1, d.dom _ hq.1.1.1 _ h1⟩
    exact this.congr fun q hq => d.foldH_high hq.1.1 hq.2

theorem foldH_zero {x : E3} (hx : x ∈ OA O θ v₀ e) : foldH G θ v₀ v₁ Fi (x, 0) = x := by
  have hU := d.tube.OA_sub hx
  rcases le_total (θ x) v₀ with h | h
  · unfold foldH; simp only; rw [if_pos h, zero_mul, add_zero, d.Fi_one hU]
  · rw [d.foldH_high hx h]; simp only; rw [zero_mul, d.Fi_zero hU]

theorem foldH_one {x : E3} (hx : x ∈ OA O θ v₀ e) :
    foldH G θ v₀ v₁ Fi (x, 1) = psi G Ua θ v₀ v₁ Fi x := by
  rcases le_total (θ x) v₀ with h | h
  · rw [psi_low h]; unfold foldH; simp only; rw [if_pos h, one_mul]
  · rw [d.foldH_high hx h, d.psi_mid hx.1 h (by linarith [(abs_lt.1 hx.2).2, d.tube.e_lt])]
    simp only; rw [one_mul]

/-- **Lemma 4.4** and the injectivity of its time-`s` maps near `a`, and assembly of all data. -/
theorem closing : ∃ c : Closing K (κ v₀) r, c.arc = κ '' Icc v₀ v₁ := by
  have hlt := d.step.lt
  have hθ := d.tube.cont
  have hL := d.L_pos
  have he := d.tube.e_pos
  have o0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  haveI := d.tube.isManifold d.step
  set a := κ v₀
  set P := closedUpProj O (OA O θ v₀ e) (G 1) with hPdef
  have haA : a ∈ OA O θ v₀ e := d.tube.kap_mem_OA d.step ⟨by linarith, by linarith⟩
  -- the ball `V`
  have ev : ∀ᶠ y in 𝓝 a, ∀ τ ∈ Icc (0 : ℝ) 1, clamp G τ y ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    have c1 : ContinuousAt (fun q : E3 × ℝ => clamp G q.2 q.1) (a, τ) :=
      ContinuousAt.comp (x := (a, τ)) (f := fun q : E3 × ℝ => (q.2, q.1))
        (clamp_contAt d.step.isOpen d.step.cont τ d.step.mem) (by fun_prop)
    refine c1 (d.tube.isOpen.mem_nhds ?_)
    simp only [clamp_eq G hτ, a, d.step.track τ hτ]
    have := d.step.u_mem τ hτ
    exact (d.tube.arc_mem d.step ⟨by linarith [this.1], by linarith [this.2]⟩).1
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    (ev.and (d.tube.OA_open.mem_nhds haA))
  have hVA : ball a ρ₀ ⊆ OA O θ v₀ e := fun y hy => (hball hy).2
  have hVU : ball a ρ₀ ⊆ Ua := hVA.trans d.tube.OA_sub
  have hVO : ∀ y ∈ ball a ρ₀, ∀ τ, clamp G τ y ∈ O := fun y hy τ => by
    have := (hball hy).1 _ (clamp_mem τ)
    rwa [clamp_eq G (clamp_mem τ)] at this
  -- the periodic family
  have hGc : Continuous fun q : ℝ × ball a ρ₀ => clamp G q.1 (q.2 : E3) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨τ, y⟩
    exact ContinuousAt.comp (x := ((τ, y) : ℝ × ball a ρ₀))
      (f := fun q : ℝ × ball a ρ₀ => (q.1, (q.2 : E3)))
      (clamp_contAt d.step.isOpen d.step.cont τ (hVU y.2)) (by fun_prop)
  let T₀ : C(ℝ × ball a ρ₀, ClosedUp O (OA O θ v₀ e) (G 1)) :=
    ⟨fun q => P ⟨clamp G q.1 (q.2 : E3), hVO _ q.2.2 q.1⟩, P.continuous.comp (hGc.subtype_mk _)⟩
  have hT01 : T₀.curry 0 = T₀.curry 1 := by
    ext y
    change P _ = P _
    refine (d.tube.proj_eq_iff d.step _ _).2 (Or.inr (Or.inl ?_))
    simp only [clamp_eq G o0, clamp_eq G o1, d.step.zero _ (hVU y.2)]
    exact ⟨hVA y.2, trivial⟩
  let T₁ : C(S1, C(ball a ρ₀, ClosedUp O (OA O θ v₀ e) (G 1))) :=
    ⟨AddCircle.liftIco 1 0 T₀.curry, AddCircle.liftIco_zero_continuous hT01
      T₀.curry.continuous.continuousOn⟩
  haveI : LocallyCompactSpace (ball a ρ₀) := isOpen_ball.locallyCompactSpace
  let T : C(ball a ρ₀ × S1, ClosedUp O (OA O θ v₀ e) (G 1)) :=
    T₁.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  have hT : ∀ (y : ball a ρ₀) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1),
      T (y, (τ : S1)) = P ⟨G τ y, by have := hVO y y.2 τ; rwa [clamp_eq G hτ] at this⟩ := by
    intro y τ hτ
    have e1 : ∀ τ ∈ Ico (0 : ℝ) 1, T (y, (τ : S1)) = P ⟨clamp G τ y, hVO y y.2 τ⟩ := by
      intro τ hτ
      change (AddCircle.liftIco 1 0 T₀.curry (τ : S1)) y = _
      rw [AddCircle.liftIco_zero_coe_apply hτ]; rfl
    rcases hτ.2.lt_or_eq with h1 | h1
    · rw [e1 τ ⟨hτ.1, h1⟩]; congr 2; exact congrFun (clamp_eq G hτ) _
    · subst h1
      have e2 : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) := by
        rw [AddCircle.coe_period]; rfl
      rw [e2, e1 0 ⟨le_rfl, zero_lt_one⟩]
      have := congrArg (fun k : C(ball a ρ₀, ClosedUp O (OA O θ v₀ e) (G 1)) => k y) hT01
      change P _ = P _ at this
      rw [this]; congr 2; exact congrFun (clamp_eq G hτ) _
  -- `θ̂` and `q`
  obtain ⟨th, hth, q, hq, hthq⟩ := d.tube.exists_theta d.step d.coord d.lo d.hi d.trans
  let hom := AddCircle.homeomorphAddCircle (v₁ - v₀) (1 : ℝ) hL.ne' one_ne_zero
  have hθhat : ∀ x : O, hom (th (P x)) = ((θ x / (v₁ - v₀) : ℝ) : S1) := by
    intro x; rw [hth x]
    simp only [hom, AddCircle.homeomorphAddCircle_apply_mk, mul_one, div_eq_mul_inv]
  obtain ⟨Φ, hΦ⟩ := d.exists_Phi
  have hsurj : Function.Surjective P := fun x => Quotient.inductionOn x fun y => ⟨y, rfl⟩
  have hΦK : ∀ x : O, Φ (P x) ∈ K ↔ (x : E3) ∈ K := by
    intro x
    obtain ⟨τ, hτ, x', hx', he1, he2⟩ := d.psi_form x.2
    rw [hΦ x, he1, d.Fi_K hx' hτ, he2]
  -- injectivity of `T (·, s)` near `a`
  have hemb : ∃ ρ > 0, ∃ hh : ball a ρ ⊆ ball a ρ₀,
      ∀ s, IsOpenEmbedding fun y : ball a ρ => T (⟨y, hh y.2⟩, s) := by
    have hcomp : IsCompact (G 1 '' closure (OA O θ v₀ e)) :=
      d.tube.O2_compact.image_of_continuousOn
        ((contOn_of_emb (d.step.emb 1 o1)).mono d.tube.O2_sub)
    obtain ⟨δ, hδ, hdis⟩ := d.tube.O2_disj.exists_thickenings d.tube.O2_compact hcomp.isClosed
    obtain ⟨ρ, hρ, hρU, hρs⟩ := fam_small d.step.isOpen d.step.cont d.step.mem (half_pos hδ)
    refine ⟨min ρ ρ₀, lt_min hρ hρ₀, ball_subset_ball (min_le_right _ _), fun s => ?_⟩
    obtain ⟨τ, hτ', rfl⟩ := S1_rep s
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ'.1, hτ'.2.le⟩
    have hsub : ball a (min ρ ρ₀) ⊆ ball a ρ₀ := ball_subset_ball (min_le_right _ _)
    have hGO : ∀ y : ball a (min ρ ρ₀), G τ y ∈ O := fun y => by
      have := hVO y (hsub y.2) τ; rwa [clamp_eq G hτ] at this
    have hfe : (fun y : ball a (min ρ ρ₀) => T (⟨y, hsub y.2⟩, (τ : S1))) =
        P ∘ fun y : ball a (min ρ ρ₀) => (⟨G τ y, hGO y⟩ : O) := by
      ext y; exact hT _ τ hτ
    rw [hfe]
    have hGe : IsOpenEmbedding ((ball a (min ρ ρ₀)).domRestrict (G τ)) :=
      emb_mono (d.step.emb τ hτ) (hsub.trans hVU) isOpen_ball
    have hG' : IsOpenEmbedding fun y : ball a (min ρ ρ₀) => (⟨G τ y, hGO y⟩ : O) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hGe.continuous.subtype_mk _) ?_ ?_
      · intro y y' hyy; exact hGe.injective (congrArg Subtype.val hyy)
      · intro Z hZ
        have h1 := (hGe.isOpenMap Z hZ).preimage (continuous_subtype_val (p := (· ∈ O)))
        convert h1 using 1
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, Subtype.ext hyx⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (P.continuous.comp hG'.continuous) ?_ ((d.tube.proj_open d.step).comp hG'.isOpenMap)
    have hclose : ∀ y y' : ball a (min ρ ρ₀), dist (G τ y) (G τ y') < δ := by
      intro y y'
      have hm : ∀ y : ball a (min ρ ρ₀), (y : E3) ∈ closedBall a ρ := fun y =>
        ball_subset_closedBall (ball_subset_ball (min_le_left _ _) y.2)
      calc dist (G τ y) (G τ y') ≤ dist (G τ y) (G τ a) + dist (G τ y') (G τ a) :=
            dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hρs τ hτ y (hm y)) (hρs τ hτ y' (hm y'))
        _ = δ := add_halves δ
    have hno : ∀ y y' : ball a (min ρ ρ₀), G τ y ∈ OA O θ v₀ e → G τ y' = G 1 (G τ y) → False := by
      intro y y' h1 h2
      refine Set.disjoint_left.1 hdis (mem_thickening_iff.2 ⟨_, subset_closure h1, ?_⟩)
        (self_subset_thickening hδ _ ⟨_, subset_closure h1, h2.symm⟩)
      exact hclose y' y
    intro y y' hyy
    rcases (d.tube.proj_eq_iff d.step _ _).1 hyy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hG'.injective (Subtype.ext h1)
    · exact (hno y y' h1 h2).elim
    · exact (hno y' y h1 h2).elim
  refine ⟨{
    X := ClosedUp O (OA O θ v₀ e) (G 1)
    ori := d.tube.isOrientable d.step
    O := O
    O_open := d.tube.isOpen
    P := P
    P_lh := d.tube.proj_locHomeo d.step
    Khat := P '' {y | (y : E3) ∈ K}
    P_mem := d.tube.proj_mem_iff d.step
    arc := κ '' Icc v₀ v₁
    arc_sub := ?_
    Khat_eq := d.tube.Khat_arc d.step d.trans
    thetaHat := (⟨hom, hom.continuous⟩ : C(_, S1)).comp th
    q := q.comp ⟨hom.symm, hom.symm.continuous⟩
    q_range := ?_
    theta_q := ?_
    ρ₀ := ρ₀
    ρ₀_pos := hρ₀
    V_sub := fun y hy => (hVA hy).1
    P_lift := ⟨⟨fun y => θ y / (v₁ - v₀), by fun_prop⟩, fun y => hθhat _⟩
    T := T
    T_zero := ?_
    T_mem := ?_
    T_deg := ?_
    T_emb := hemb
    Φ := Φ
    Φ_mem := ?_
    Φ_K := ?_
    fold := ⟨fun z => foldH G θ v₀ v₁ Fi (z.1, z.2), ?_⟩
    fold_mem := ?_
    fold_K := ?_
    fold_zero := ?_
    fold_one := ?_ }, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact d.tube.arc_mem d.step ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · rw [← hq]
    exact hom.symm.surjective.range_comp q
  · intro s
    change hom (th (q (hom.symm s))) = s
    rw [hthq, hom.apply_symm_apply]
  · intro y
    have := hT y 0 o0
    rw [show ((0 : ℝ) : S1) = 0 from rfl] at this
    rw [this]; congr 2; exact d.step.zero _ (hVU y.2)
  · intro y s
    obtain ⟨τ, hτ', rfl⟩ := S1_rep s
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ'.1, hτ'.2.le⟩
    rw [hT y τ hτ]
    exact (d.tube.proj_mem_iff d.step _).trans (d.step.inv τ hτ _ (hVU y.2))
  · intro y
    have hc : Continuous fun s : I => θ (G s y) / (v₁ - v₀) := by
      have h1 : Continuous fun s : I => G s (y : E3) := by
        have := d.step.cont.comp (f := fun s : ℝ => (s, (y : E3))) (s := Icc 0 1) (by fun_prop)
          fun s hs => ⟨hs, hVU y.2⟩
        exact continuousOn_iff_continuous_domRestrict.1 this
      exact (d.tube.cont.comp h1).div_const _
    refine ⟨⟨_, hc⟩, fun s => ?_, ?_⟩
    · change _ = hom (th (T (y, ((s : ℝ) : S1))))
      rw [hT y s s.2, hθhat]; rfl
    · change θ (G ((1 : I) : ℝ) y) / (v₁ - v₀) - θ (G ((0 : I) : ℝ) y) / (v₁ - v₀) = ((1 : ℤ) : ℝ)
      rw [Set.Icc.coe_one, Set.Icc.coe_zero, d.tube.theta_h (hVA y.2), d.step.zero _ (hVU y.2)]
      field_simp; push_cast; ring
  · intro x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨τ, hτ, x', hx', he1, -⟩ := d.psi_form y.2
    rw [hΦ y, he1]; exact d.small x' hx' τ hτ
  · intro x
    obtain ⟨y, rfl⟩ := hsurj x
    rw [hΦK y]; exact (d.tube.proj_mem_iff d.step y).symm
  · exact (continuousOn_iff_continuous_domRestrict.1 d.foldH_cont).comp
      (g := (OA O θ v₀ e ×ˢ Icc (0 : ℝ) 1).domRestrict (foldH G θ v₀ v₁ Fi))
      (f := fun z : ball a ρ₀ × I => ⟨((z.1 : E3), (z.2 : ℝ)), hVA z.1.2, z.2.2⟩) (by fun_prop)
  · intro z
    obtain ⟨τ, hτ, x', hx', he1, -⟩ := d.foldH_form (q := ((z.1 : E3), (z.2 : ℝ))) (hVA z.1.2) z.2.2
    change foldH G θ v₀ v₁ Fi _ ∈ _
    rw [he1]; exact d.small x' hx' τ hτ
  · intro y s
    obtain ⟨τ, hτ, x', hx', he1, he2⟩ := d.foldH_form (q := ((y : E3), (s : ℝ))) (hVA y.2) s.2
    change foldH G θ v₀ v₁ Fi _ ∈ _ ↔ _
    rw [he1, d.Fi_K hx' hτ, he2]
  · intro y; exact d.foldH_zero (hVA y.2)
  · intro y; exact (d.foldH_one (hVA y.2)).trans (hΦ ⟨(y : E3), (hVA y.2).1⟩).symm

end FoldData

/-- **Section 4, summary.** -/
theorem IsTrackedMotion.closing_exists {K : Set E3} (hK : IsCompact K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ → diam (κ '' Icc v₀ v₁) < r' / 2 →
      ∃ c : Closing K (κ v₀) r, c.arc = κ '' Icc v₀ v₁ := by
  obtain ⟨r', hr', hstep⟩ := h.clean_step hr
  refine ⟨r', hr', fun v₀ hv₀ v₁ hv₁ hlt hdiam => ?_⟩
  obtain ⟨Ua, G, u, hG, hb⟩ := hstep v₀ hv₀ v₁ hv₁ hlt
  have hbd : ∀ v ∈ Icc α β, v ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := fun v hv => by
    rw [← h.image] at hv; obtain ⟨t, ht, rfl⟩ := hv; exact h.mem t ht
  have h0 := (hbd v₀ hv₀).1
  have h1 := (hbd v₁ hv₁).2
  obtain ⟨κ', u', δ, hδ, hκ', e0, e1, harc, hG', hu', htr⟩ := hG.translate h.coord h0 h1
  have hcI : Icc v₀ v₁ ⊆ Ioo (-1 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have harcC : IsCompact (κ '' Icc v₀ v₁) :=
    isCompact_Icc.image_of_continuousOn (h.coord.cont.mono hcI)
  obtain ⟨e, O, θ, hOΩ, heδ, ht⟩ := tube_exists hK hκ' hG' h0 h1 hδ
    (fun v hv => ⟨(htr v hv).1 ▸ (htr v hv).2.1, (htr v hv).2.2⟩)
    (Ω := thickening (r' / 2) (κ '' Icc v₀ v₁)) isOpen_thickening
    (harc ▸ self_subset_thickening (half_pos hr') _)
  obtain ⟨-, Fi, -, -, hFc, hFi⟩ := inverse_family hG'.isOpen hG'.cont hG'.emb
  have hthin : ∀ x ∈ O, ∀ τ ∈ Icc (0 : ℝ) 1, x ∈ ball (κ (u τ)) r' := by
    intro x hx τ hτ
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 (hOΩ hx)
    have hm : κ (u τ) ∈ κ '' Icc v₀ v₁ := ⟨_, hG.u_mem τ hτ, rfl⟩
    calc dist x (κ (u τ)) ≤ dist x z + dist z (κ (u τ)) := dist_triangle _ _ _
      _ < r' / 2 + r' / 2 := add_lt_add_of_lt_of_le hxz
          ((dist_le_diam_of_mem harcC.isBounded hz hm).trans hdiam.le)
      _ = r' := add_halves r'
  have d : FoldData K κ' v₀ v₁ Ua G u' e O θ r Fi := by
    refine ⟨hG', ht, hκ', h0, h1, fun v hv => ?_, hFc, hFi, fun x hx τ hτ =>
      (hb τ hτ).1 (hthin x hx τ hτ), fun x hx τ hτ => ?_⟩
    · exact (htr v (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])).2.2
    · obtain ⟨y, hy, hyx⟩ := (hb τ hτ).1 (hthin x hx τ hτ)
      have h2 := (hb τ hτ).2 y hy (by rw [hyx]; exact hthin x hx τ hτ)
      rw [← hyx, hFi τ hτ y hy, e0]; exact h2
  obtain ⟨c, hc⟩ := d.closing
  rw [← harc, ← e0]
  exact ⟨c, hc⟩

end BingProblem
