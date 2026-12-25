module

public import BingProblem.Region
public import BingProblem.ClosingExists

/-!
# Theorem 3.6 (small loops contract) and Remark 7.6
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

theorem ball_diff_nonempty {K : Set E3} (hK : IsSimpleClosedCurve K) (a : E3) :
    ∀ ρ > 0, (ball a ρ \ K).Nonempty := fun ρ hρ =>
  (isPathConnected_diff isOpen_ball ((convex_ball a ρ).isConnected ⟨a, mem_ball_self hρ⟩)
    (scc_compact hK).isClosed (scc_embeds hK)).nonempty

/-- `H₂(A) → H₂(X)` is zero if `A ⊆ N₁` and `N₁` is deep in some `N₀`. -/
theorem h2_zero {X : Type} [TopologicalSpace X] {A N₁ N₀ : Set X} (hA : A ⊆ N₁)
    (hd : ∃ h : N₁ ⊆ interior N₀, ∀ x, H2map (incl h) x = 0) (z : H2 A) :
    H2map (inclTop A) z = 0 := by
  obtain ⟨h, h0⟩ := hd
  have : inclTop A = (inclTop (interior N₀)).comp ((incl h).comp (incl hA)) := rfl
  rw [this, H2map_comp_apply, H2map_comp_apply, h0, map_zero]

/-- **Order of the choices (§7.1).** -/
theorem Closing.choices (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam) :
    ∃ e W, c.IsTorusNbhd lam e W ∧ ∀ U : Set c.X, IsOpen U → c.Khat ⊆ U →
      ∃ e' W', ∃ n : c.Nested lam e e' W W', W' ⊆ U ∧ n.HasCentral ∧
        ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0 := by
  have hne := ball_diff_nonempty hK a
  obtain ⟨N₀, -, h₀⟩ := c.exists_nbhd H.smallRegions hne ha isOpen_univ (subset_univ _)
  obtain ⟨Ns, hs, hNs, hcent⟩ := c.exists_central H.smallRegions hK ha h₀
  obtain ⟨N₁, hN₁s, h₁, hd₁⟩ := c.exists_deep H.smallRegions H.torusH2 h₀
    isOpen_interior hNs.sub
  obtain ⟨N₂, -, h₂, hd₂⟩ := c.exists_deep H.smallRegions H.torusH2 h₁
    isOpen_univ (subset_univ _)
  obtain ⟨e, W, hW, hWN₁, -⟩ := c.exists_torus H hK ha hl h₁ h₂ hd₂
  refine ⟨e, W, hW, fun U hU hKU => ?_⟩
  obtain ⟨N₃, hN₃, h₃⟩ := c.exists_nbhd H.smallRegions hne ha (hU.inter isOpen_interior)
    fun x hx => ⟨hKU hx, hW.sub hx⟩
  obtain ⟨N₄, -, h₄, hd₄⟩ := c.exists_deep H.smallRegions H.torusH2 h₃
    isOpen_univ (subset_univ _)
  obtain ⟨e', W', hW', hW'N₃, -⟩ := c.exists_torus H hK ha hl h₃ h₄ hd₄
  have hsub : W' ⊆ U ∩ interior W := hW'N₃.trans (interior_subset.trans hN₃)
  have hWN : W ⊆ N₁ := hWN₁.trans interior_subset
  have n : c.Nested lam e e' W W' := ⟨hW, hW', fun x hx => (hsub hx).2⟩
  exact ⟨e', W', n, fun x hx => (hsub hx).1,
    fun x => n.central (hs := hs) hcent (hWN.trans (hN₁s.trans interior_subset)) x,
    h2_zero (diff_subset.trans hWN) hd₁⟩

/-- A small torus around `K̂`. -/
theorem Closing.small_torus (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam)
    {U V : Set c.X} (hU : IsOpen (U ∩ V)) (hKU : c.Khat ⊆ U ∩ V) :
    ∃ e W, c.IsTorusNbhd lam e W ∧ W ⊆ U ∧ W ⊆ V := by
  have hne := ball_diff_nonempty hK a
  obtain ⟨N₃, hN₃, h₃⟩ := c.exists_nbhd H.smallRegions hne ha hU hKU
  obtain ⟨N₄, -, h₄, hd₄⟩ := c.exists_deep H.smallRegions H.torusH2 h₃
    isOpen_univ (subset_univ _)
  obtain ⟨e, W, hW, hWN₃, -⟩ := c.exists_torus H hK ha hl h₃ h₄ hd₄
  have hsub : W ⊆ U ∩ V := hWN₃.trans (interior_subset.trans hN₃)
  exact ⟨e, W, hW, fun x hx => (hsub hx).1, fun x hx => (hsub hx).2⟩

/-- **The choices of §7.1** (i)–(iv): once `W ⊆ int N₁`, `N₁ ⊆ N_*` deep in `N₀`, the region between
`∂W` and any smaller torus has a central loop, and `H₂(A) → H₂(X)` is zero. -/
theorem Closing.region_choices (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) :
    ∃ Ns : Set c.X, c.IsNbhd Ns ∧ Ns ⊆ interior N₀ ∧ ∀ N₁ ⊆ Ns, c.IsNbhd N₁ → c.Deep N₁ N₀ →
      ∀ e W, c.IsTorusNbhd lam e W → W ⊆ interior N₁ → ∀ e' W', c.IsTorusNbhd lam e' W' →
        W' ⊆ interior W → ∃ n : c.Nested lam e e' W W', n.HasCentral ∧
          ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0 := by
  obtain ⟨Ns, hs, hNs, hcent⟩ := c.exists_central H.smallRegions hK ha h₀
  refine ⟨Ns, hNs, hs, fun N₁ h1 h2 hd e W hW hWN e' W' hW' hWW => ?_⟩
  have n : c.Nested lam e e' W W' := ⟨hW, hW', hWW⟩
  have hWN₁ : W ⊆ N₁ := hWN.trans interior_subset
  exact ⟨n, fun x => n.central (hs := hs) hcent (hWN₁.trans h1) x,
    h2_zero (diff_subset.trans hWN₁) hd⟩

/-- Theorem 3.6 for a closed-up step. -/
theorem Closing.loops_contract (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (hr : 0 < r) (c : Closing K a r) :
    ∃ ρ > 0, ∃ hs : ball a ρ \ K ⊆ ball a r \ K, ∀ ω : C(S1, ↥(ball a ρ \ K)),
      NullHomologous ((incl fun _ h => h.2 : C(↥(ball a ρ \ K), ↥(Kᶜ))).comp ω) →
        ((incl hs).comp ω).Nullhomotopic := by
  obtain ⟨lam, hl⟩ := H.knotComplementH1 K hK
  obtain ⟨e, W, hW, hU⟩ := c.choices H hK ha hl
  obtain ⟨ρ₁, hρ₁, hs₁, hT⟩ := c.T_small ha isOpen_interior hW.sub
  have hs : ball a (min ρ₁ r) \ K ⊆ ball a r \ K :=
    diff_subset_diff_left (ball_subset_ball (min_le_right _ _))
  refine ⟨min ρ₁ r, lt_min hρ₁ hr, hs, fun ω hω => ?_⟩
  have hb : ∀ s, (ω s : E3) ∈ ball a ρ₁ := fun s => ball_subset_ball (min_le_left _ _) (ω s).2.1
  -- the loop `P ∘ ω`
  let Pω : C(S1, c.X) := ⟨fun s => c.P ⟨ω s, c.V_sub (hs₁ (hb s))⟩, by fun_prop⟩
  have hPW : ∀ s, Pω s ∈ interior W := fun s => by
    have := hT ⟨ω s, hb s⟩ 0; rwa [c.T_zero] at this
  have hPK : ∀ s, Pω s ∉ c.Khat := fun s h => (ω s).2.2 ((c.P_mem _).1 h)
  have hrc : IsClosed (range Pω) := (isCompact_range Pω.continuous).isClosed
  obtain ⟨e', W', n, hW'U, hc, h0⟩ := hU (range Pω)ᶜ hrc.isOpen_compl fun x hx => by
    rintro ⟨s, rfl⟩; exact hPK s hx
  have hPA : ∀ s, Pω s ∈ W \ interior W' := fun s =>
    ⟨interior_subset (hPW s), fun h => hW'U (interior_subset h) ⟨s, rfl⟩⟩
  let ωA : C(S1, ↥(W \ interior W')) := ⟨fun s => ⟨Pω s, hPA s⟩, by fun_prop⟩
  -- the homotopy `F_s` from `ω` to `Φ ∘ P ∘ ω`
  let ωr : C(S1, ↥(ball a r \ K)) := (incl hs).comp ω
  let ω' : C(S1, ↥(ball a r \ K)) := ⟨fun s => ⟨c.fold (⟨ω s, hs₁ (hb s)⟩, 1), c.fold_mem _,
    fun h => (ω s).2.2 ((c.fold_K _ _).1 h)⟩, by fun_prop⟩
  have hh : ωr.Homotopic ω' := ⟨{
    toFun := fun q => ⟨c.fold (⟨ω q.2, hs₁ (hb q.2)⟩, q.1), c.fold_mem _,
      fun h => (ω q.2).2.2 ((c.fold_K _ _).1 h)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun s => Subtype.ext (c.fold_zero _)
    map_one_left := fun s => rfl }⟩
  let ΦA : C(↥(W \ interior W'), ↥(ball a r \ K)) := ⟨fun x => ⟨c.Φ x, c.Φ_mem _,
    fun h => n.off x.2 ((c.Φ_K _).1 h)⟩, by fun_prop⟩
  have hω' : ω' = ΦA.comp ωA := by
    refine ContinuousMap.ext fun s => Subtype.ext ?_
    exact c.fold_one _
  -- `P ∘ ω` has winding numbers `(0, 0)`
  have hℓ : HasDegree ((c.ell lam).comp (incl n.off)) ωA 0 := by
    have h1 : HasDegree lam ((incl fun _ h => h.2 : C(↥(ball a r \ K), ↥(Kᶜ))).comp ωr) 0 :=
      hω.hasDegree lam
    have h2 := HasDegree.congr_loop h1 (ContinuousMap.Homotopic.comp (.refl _) hh)
    rw [hω'] at h2; exact h2
  have hθ : HasDegree (c.theta.comp (incl n.off)) ωA 0 := by
    obtain ⟨g, hg⟩ := c.P_lift
    refine ⟨⟨fun t => g ⟨ω ((t : ℝ) : S1), hs₁ (hb _)⟩, ?_⟩, fun t => ?_, ?_⟩
    · have : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
      fun_prop
    · exact (hg _).symm
    · have e1 : ((((1 : I) : ℝ)) : S1) = (((0 : I) : ℝ) : S1) := by
        simp [AddCircle.coe_period]
      change g _ - g _ = _
      have : (⟨ω (((1 : I) : ℝ) : S1), hs₁ (hb _)⟩ : ball a c.ρ₀) =
          ⟨ω (((0 : I) : ℝ) : S1), hs₁ (hb _)⟩ := Subtype.ext (by rw [e1])
      rw [this, sub_self]; simp
  have h1 : piClass (loopPath ωA) = 1 := by
    refine (n.pi_iso H hc h0 _).1 ?_
    rw [map_one, map_piClass, torus_eq_one_iff]
    unfold HasDegree at hℓ hθ
    rw [Int.cast_zero] at hℓ hθ
    exact ⟨hℓ, hθ⟩
  have h2 : ω'.Nullhomotopic := by
    rw [hω']
    obtain ⟨y, hy⟩ := nullhomotopic_of_trivial h1
    exact ⟨ΦA y, by
      have := ContinuousMap.Homotopic.comp (.refl ΦA) hy
      exact this⟩
  obtain ⟨y, hy⟩ := h2
  exact ⟨y, hh.trans hy⟩

theorem IsTrackedMotion.flip {K : Set E3} {κ p₀ U F w α β} (h : IsTrackedMotion K κ p₀ U F w α β) :
    IsTrackedMotion K (fun v => κ (-v)) p₀ U F (fun t => -(w t)) (-β) (-α) where
  coord := h.coord.neg
  motion := h.motion
  cont := h.cont.neg
  mem t ht := ⟨by linarith [(h.mem t ht).2], by linarith [(h.mem t ht).1]⟩
  track t ht := by rw [neg_neg]; exact h.track t ht
  image := by
    have : (fun t => -(w t)) '' Icc 0 1 = Neg.neg '' (w '' Icc 0 1) := by rw [image_image]
    rw [this, h.image, image_neg_eq_neg, neg_Icc]
  neg := by linarith [h.pos]
  pos := by linarith [h.neg]

theorem IsTrackedMotion.range_sub {K : Set E3} {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v : ℝ} (hv : v ∈ Icc α β) :
    v ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [← h.image] at hv; obtain ⟨t, ht, rfl⟩ := hv; exact h.mem t ht

/-- Short arcs. -/
theorem IsCoord.short_arc {K : Set E3} {κ : ℝ → E3} (h : IsCoord K κ) {v : ℝ}
    (hv : v ∈ Ioo (-1 : ℝ) 1) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ v₀ v₁, v - δ < v₀ → v₁ < v + δ → diam (κ '' Icc v₀ v₁) < d := by
  have hc : ContinuousAt κ v := h.cont.continuousAt (isOpen_Ioo.mem_nhds hv)
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 hc (d / 3) (by linarith)
  refine ⟨δ, hδ, fun v₀ v₁ h0 h1 => ?_⟩
  refine (diam_le_of_forall_dist_le (C := 2 * (d / 3)) (by linarith) ?_).trans_lt (by linarith)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' : dist x v < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hy' : dist y v < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  calc dist (κ x) (κ y) ≤ dist (κ x) (κ v) + dist (κ y) (κ v) := dist_triangle_right _ _ _
    _ ≤ 2 * (d / 3) := by linarith [hδs hx', hδs hy']

/-- **Theorem 3.6.** -/
theorem loops_contract (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K,
      ∀ ω : C(S1, ↥(ball (κ v₀) ρ \ K)),
        NullHomologous ((incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))).comp ω) →
        ((incl hs).comp ω).Nullhomotopic := by
  have key : ∀ {κ : ℝ → E3} {w : ℝ → ℝ} {α β v₀ : ℝ}, IsTrackedMotion K κ p₀ U F w α β →
      v₀ ∈ Icc α β → v₀ < β → ∀ a, κ v₀ = a → ∃ ρ > 0, ∃ hs : ball a ρ \ K ⊆ ball a r \ K,
      ∀ ω : C(S1, ↥(ball a ρ \ K)),
        NullHomologous ((incl fun _ h => h.2 : C(↥(ball a ρ \ K), ↥(Kᶜ))).comp ω) →
        ((incl hs).comp ω).Nullhomotopic := by
    rintro κ w α β v₀ h hv hlt a rfl
    have hv' := h.range_sub hv
    have hvI : v₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    obtain ⟨r', hr', hcl⟩ := h.closing_exists (scc_compact hK) hr
    obtain ⟨δ, hδ, hδd⟩ := h.coord.short_arc hvI (half_pos hr')
    set v₁ := min β (v₀ + δ / 2)
    have h01 : v₀ < v₁ := lt_min hlt (by linarith)
    obtain ⟨c, -⟩ := hcl v₀ hv v₁ ⟨hv.1.trans h01.le, min_le_left _ _⟩ h01
      (hδd v₀ v₁ (by linarith) ((min_le_right _ _).trans_lt (by linarith)))
    exact c.loops_contract H hK (h.coord.mem hvI) hr
  by_cases hlt : v₀ < β
  · exact key h hv hlt _ rfl
  · have hvβ : v₀ = β := le_antisymm hv.2 (not_lt.1 hlt)
    exact key h.flip (v₀ := -v₀) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      (by rw [hvβ]; linarith [h.neg, h.pos]) _ (by simp only [neg_neg])

/-- **Theorem 3.6**, last sentence. -/
theorem oneALG_of_tracked (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    {κ p₀ U F w α β} (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) :
    OneALG K (κ v₀) := by
  refine ⟨univ, isOpen_univ, mem_univ _, fun V _ hV hvV => ?_⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV _ hvV
  obtain ⟨ρ, hρ, hs, hω⟩ := loops_contract H hK h hv hr
  have hρV : ball (κ v₀) (min ρ r) ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hrV
  refine ⟨ball (κ v₀) (min ρ r), diff_subset_diff_left hρV, isOpen_ball,
    mem_ball_self (lt_min hρ hr), hρV, fun ω hnull => ?_⟩
  let ω' : C(S1, ↥(ball (κ v₀) ρ \ K)) :=
    (incl (diff_subset_diff_left (ball_subset_ball (min_le_left _ _)))).comp ω
  have h1 := hω ω' (hnull.comp (incl fun _ h => h.2 : C(↥(V \ K), ↥(Kᶜ))))
  obtain ⟨y, hy⟩ := h1
  exact ⟨incl (diff_subset_diff_left hrV) y,
    ContinuousMap.Homotopic.comp (.refl (incl (diff_subset_diff_left hrV))) hy⟩

/-- **Remark 7.6.** -/
theorem image_cyclic (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K, ∀ y : ↥(ball (κ v₀) ρ \ K),
      Nonempty ((FundamentalGroup.map (incl hs) y).range ≃* Multiplicative ℤ) := by
  obtain ⟨ρ, hρ, hs, hω⟩ := loops_contract H hK h hv hr
  refine ⟨ρ, hρ, hs, fun y => ?_⟩
  obtain ⟨lam, hl⟩ := H.knotComplementH1 K hK
  have hvI : v₀ ∈ Ioo (-1 : ℝ) 1 := by
    have := h.range_sub hv; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨hpc, hmer⟩ := small_meridian H.arcComplementH1 hK (h.coord.mem hvI) hρ
  haveI := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨c, hc⟩ := hmer lam hl
  let k : C(↥(ball (κ v₀) r \ K), ↥(Kᶜ)) := incl fun _ h => h.2
  let χ : (FundamentalGroup.map (incl hs) y).range →* Multiplicative ℤ :=
    (windZ (lam.comp k) (incl hs y)).comp (Subgroup.subtype _)
  refine ⟨MulEquiv.ofBijective χ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨_, g, rfl⟩ hg
    obtain ⟨γ, rfl⟩ := piClass_surj g
    have h1 : windZ (lam.comp k) (incl hs y) (piClass (γ.map (incl hs).continuous)) =
      Multiplicative.ofAdd 0 := hg
    rw [windZ_eq_iff] at h1
    obtain ⟨ω, h0, hωγ⟩ := exists_loop_of_path γ
    have h2 : HasDegree lam ((incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))).comp ω) 0 :=
      (winds_of_loop hωγ (φ := lam.comp (incl fun _ h => h.2 :
        C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))))).2 h1
    have h3 := loopPath_trivial (hω ω ((hl.zero_iff _).2 h2))
    apply Subtype.ext
    change piClass (γ.map (incl hs).continuous) = 1
    have key : ∀ (z : ↥(ball (κ v₀) ρ \ K)) (hz : ω 0 = z) (δ : Path z z),
        (∀ t : I, ω ((t : ℝ) : S1) = δ t) → piClass (δ.map (incl hs).continuous) = 1 := by
      rintro z rfl δ hδ
      have : δ = loopPath ω := Path.ext (funext fun t => (hδ t).symm)
      rw [this]; exact h3
    exact key y h0 γ hωγ
  · intro m
    let β : Path y (c 0) := PathConnectedSpace.somePath _ _
    let δ : Path y y := (β.trans (loopPath c)).trans β.symm
    have h1 : Winds (lam.comp (incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ)))) δ
        ((1 : ℤ) : ℝ) := by
      obtain ⟨s, hs⟩ := winds_exists (lam.comp (incl fun _ h => h.2 :
        C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ)))) β
      have hc' : Winds (lam.comp (incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))))
        (loopPath c) ((1 : ℤ) : ℝ) := hc
      have := (hs.trans hc').trans hs.symm
      convert this using 1; ring
    have hmem : piClass (δ.map (incl hs).continuous) ∈ (FundamentalGroup.map (incl hs) y).range :=
      ⟨piClass δ, rfl⟩
    refine ⟨⟨piClass (δ.map (incl hs).continuous) ^ m.toAdd, Subgroup.zpow_mem _ hmem _⟩, ?_⟩
    have h2 : windZ (lam.comp k) (incl hs y) (piClass (δ.map (incl hs).continuous)) =
      Multiplicative.ofAdd 1 := windZ_eq_iff.2 h1
    change windZ (lam.comp k) (incl hs y) (_ ^ m.toAdd) = m
    rw [map_zpow, h2, ← ofAdd_zsmul]; simp

end BingProblem
