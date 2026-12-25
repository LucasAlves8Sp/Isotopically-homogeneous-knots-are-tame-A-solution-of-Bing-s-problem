module

public import BingProblem.Homology
public import BingProblem.Meridian
public import BingProblem.CloseMaps

/-!
# Section 5: deep neighbourhoods and embedded tori around `K̂`
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

namespace Closing
variable {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)

theorem Khat_compact : IsCompact c.Khat := by rw [← c.q_range]; exact isCompact_range c.q.continuous

theorem Khat_connected : IsConnected c.Khat := by
  rw [← c.q_range]; exact isConnected_range c.q.continuous

theorem q_embedding : IsEmbedding c.q :=
  (c.q.continuous.isClosedEmbedding fun s t h => by
    rw [← c.theta_q s, ← c.theta_q t, h]).isEmbedding

theorem Khat_embeds : ∃ f : c.Khat → S1, IsEmbedding f :=
  scc_embeds ⟨c.q, c.q_embedding, c.q_range⟩

theorem q_theta {x : c.X} (hx : x ∈ c.Khat) : c.q (c.thetaHat x) = x := by
  rw [← c.q_range] at hx; obtain ⟨s, rfl⟩ := hx; rw [c.theta_q]

/-- The centre of `V`. -/
def ctr : ball a c.ρ₀ := ⟨a, mem_ball_self c.ρ₀_pos⟩

/-- `T` maps a small ball times the circle into a given neighbourhood of `K̂`. -/
theorem T_small (ha : a ∈ K) {U : Set c.X} (hU : IsOpen U) (hKU : c.Khat ⊆ U) :
    ∃ ρ > 0, ∃ h : ball a ρ ⊆ ball a c.ρ₀, ∀ (y : ball a ρ) (s : S1), c.T (⟨y, h y.2⟩, s) ∈ U := by
  have h1 : ∀ᶠ y in 𝓝 c.ctr, ∀ s ∈ (univ : Set S1), c.T (y, s) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    exact c.T.continuous.continuousAt (hU.mem_nhds (hKU ((c.T_mem _ _).2 ha)))
  obtain ⟨W, hW, hWo, hcW⟩ := _root_.mem_nhds_iff.1 h1
  obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.1 hWo
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hW'o.inter isOpen_ball) a
    ⟨hcW, mem_ball_self c.ρ₀_pos⟩
  exact ⟨ρ, hρ, fun y hy => (hρW hy).2, fun y s =>
    hW (show (⟨y, _⟩ : ball a c.ρ₀) ∈ Subtype.val ⁻¹' W' from (hρW y.2).1) s (mem_univ _)⟩

/-- The connected set `P(V)`. -/
theorem PV_preconnected : IsPreconnected (c.P '' {x : c.O | (x : E3) ∈ ball a c.ρ₀}) := by
  refine IsPreconnected.image ?_ _ c.P.continuous.continuousOn
  refine (IsInducing.subtypeVal (t := c.O)).isPreconnected_image.1 ?_
  have : (Subtype.val '' {x : c.O | (x : E3) ∈ ball a c.ρ₀}) = ball a c.ρ₀ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, c.V_sub hx⟩, hx, rfl⟩
  rw [this]
  exact (convex_ball a c.ρ₀).isPreconnected

theorem mem_PV {y : E3} (hy : y ∈ ball a c.ρ₀) :
    c.P ⟨y, c.V_sub hy⟩ ∈ c.P '' {x : c.O | (x : E3) ∈ ball a c.ρ₀} :=
  ⟨(⟨y, c.V_sub hy⟩ : c.O), hy, rfl⟩

/-- A small region around `K̂` that misses a point of `X ∖ K̂` close to `K̂` has nonempty boundary. -/
theorem exists_nbhd (H5 : SmallRegions) (hK : ∀ ρ > 0, (ball a ρ \ K).Nonempty) (ha : a ∈ K)
    {U : Set c.X} (hU : IsOpen U) (hKU : c.Khat ⊆ U) : ∃ N, N ⊆ U ∧ c.IsNbhd N := by
  obtain ⟨y, hy, hyK⟩ := hK c.ρ₀ c.ρ₀_pos
  let z := c.P ⟨y, c.V_sub hy⟩
  have hz : z ∉ c.Khat := fun h => hyK ((c.P_mem _).1 h)
  obtain ⟨N, h1, h2, h3, h4⟩ := H5 c.X c.Khat (U ∩ {z}ᶜ) c.Khat_compact c.Khat_connected
    (hU.inter isClosed_singleton.isOpen_compl) fun x hx => ⟨hKU hx, fun h => hz (h ▸ hx)⟩
  refine ⟨N, fun x hx => (h3 hx).1, h1, h2, h4, ?_⟩
  by_contra hne
  have hcl : IsClopen N := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  -- the connected set `P(V)` meets `N` and contains `z`
  have h0 : a ∈ ball a c.ρ₀ := mem_ball_self c.ρ₀_pos
  have ha2 : c.P ⟨a, c.V_sub h0⟩ ∈ N := interior_subset (h2 ((c.P_mem _).2 ha))
  have h5 := c.PV_preconnected.subset_isClopen hcl ⟨_, c.mem_PV h0, ha2⟩
  exact (h3 (h5 (c.mem_PV hy))).2 rfl

theorem Khat_compact_preimage {O : Set c.X} (h : c.Khat ⊆ O) :
    IsCompact (Subtype.val ⁻¹' c.Khat : Set O) := by
  refine IsInducing.subtypeVal.isCompact_iff.2 ?_
  rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right h]; exact c.Khat_compact

/-- **Lemma 5.2.** -/
theorem exists_deep (H5 : SmallRegions) (HT : TorusH2) {N : Set c.X}
    (hN : c.IsNbhd N) {U : Set c.X} (hU : IsOpen U) (hKU : c.Khat ⊆ U) :
    ∃ N' ⊆ U, c.IsNbhd N' ∧ c.Deep N' N := by
  haveI := Manifold3.of_isOpen (isOpen_interior (s := N))
  obtain ⟨𝒰, h𝒰o, h𝒰c, h𝒰⟩ :=
    close_maps_homotopic ↥(interior N) (c.Khat_compact_preimage hN.sub)
  -- the retraction `ϱ = q ∘ θ̂`
  let ϱ : C(c.X, c.X) := c.q.comp c.thetaHat
  have hϱ : ∀ x, ϱ x ∈ c.Khat := fun x => c.q_range ▸ ⟨_, rfl⟩
  set U₁ : Set c.X := ⋃ V ∈ 𝒰, ((↑) '' V) ∩ ϱ ⁻¹' ((↑) '' V)
  have hVo : ∀ V ∈ 𝒰, IsOpen ((↑) '' V : Set c.X) := fun V hV =>
    isOpen_interior.isOpenMap_subtype_val V (h𝒰o V hV)
  have hU₁ : IsOpen U₁ := isOpen_biUnion fun V hV =>
    (hVo V hV).inter ((hVo V hV).preimage ϱ.continuous)
  have hKU₁ : c.Khat ⊆ U₁ := by
    intro x hx
    have : (⟨x, hN.sub hx⟩ : ↥(interior N)) ∈ ⋃₀ 𝒰 := h𝒰c ▸ mem_univ _
    obtain ⟨V, hV, hxV⟩ := this
    refine mem_biUnion hV ⟨⟨_, hxV, rfl⟩, ?_⟩
    have : ϱ x = x := c.q_theta hx
    simp only [mem_preimage, this]; exact ⟨_, hxV, rfl⟩
  obtain ⟨N', h1, h2, h3, h4⟩ := H5 c.X c.Khat (U ∩ (U₁ ∩ interior N)) c.Khat_compact
    c.Khat_connected (hU.inter (hU₁.inter isOpen_interior)) fun x hx => ⟨hKU hx, hKU₁ hx, hN.sub hx⟩
  have hsub : N' ⊆ interior N := fun x hx => (h3 hx).2.2
  refine ⟨N', fun x hx => (h3 hx).1, ⟨h1, h2, h4, ?_⟩, hsub, fun x => ?_⟩
  · by_contra hne
    have hcl : IsClopen N' := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
    obtain ⟨k, hk⟩ := c.Khat_connected.nonempty
    have h5 := hN.conn.isPreconnected.subset_isClopen hcl ⟨k, hN.sub hk, interior_subset (h2 hk)⟩
    have h6 : N ⊆ interior N := by
      rw [← hN.region.closure_interior]
      calc closure (interior N) ⊆ N' := closure_minimal h5 hcl.1
        _ ⊆ interior N := hsub
        _ ⊆ interior (closure (interior N)) := by rw [hN.region.closure_interior]
    obtain ⟨y, hy⟩ := hN.bdry
    rw [hN.region.isClosed.frontier_eq] at hy
    exact hy.2 (h6 hy.1)
  · -- the inclusion is homotopic to a map through the circle
    let q' : C(S1, ↥(interior N)) := ⟨fun s => ⟨c.q s, hN.sub (c.q_range ▸ ⟨s, rfl⟩)⟩, by fun_prop⟩
    let t' : C(N', S1) := c.thetaHat.comp (inclTop N')
    have hh : (incl hsub).Homotopic (q'.comp t') := by
      refine h𝒰 N' _ _ (fun z => c.q_range ▸ ⟨_, rfl⟩) fun z => ?_
      obtain ⟨V, hV, ⟨x₁, hx₁, e₁⟩, x₂, hx₂, e₂⟩ := mem_iUnion₂.1 (h3 z.2).2.1
      refine ⟨V, hV, ?_, ?_⟩
      · convert hx₁; exact Subtype.ext e₁.symm
      · convert hx₂; exact Subtype.ext e₂.symm
    rw [H2map_homotopic hh, H2map_comp_apply, HT.circle (H2map t' x), map_zero]

end Closing

/-! ### Bounding tori -/

theorem Bicollared.injective {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
    (h : Bicollared f) : Function.Injective f := by
  obtain ⟨c, hc, hcf⟩ := h
  intro x y hxy
  rw [← hcf, ← hcf] at hxy
  exact congrArg Prod.fst (hc.injective hxy)

/-- **Step 3 of Prop. 5.3**: a null-homologous bicollared torus in the interior of a region bounds. -/
theorem torus_bounds (HI : IntersectionPairing) {X : Type} [TopologicalSpace X] [Manifold3 X]
    (hX : Orientable3 X) {N : Set X} (hN : IsRegion N) (e : C(Torus, N))
    (he : Bicollared fun x => (e x : X)) (hi : ∀ x, (e x : X) ∈ interior N)
    (h0 : ∀ x, H2map e x = 0) :
    ∃ W : Set X, IsRegion W ∧ IsPathConnected W ∧ W ⊆ interior N ∧
      frontier W = range fun x => (e x : X) := by
  set S : Set X := range fun x => (e x : X)
  obtain ⟨c₀, hc₀, hc₀e⟩ := he
  obtain ⟨ε, hε, hc₁, hc₁N⟩ := thin_collar hc₀ isOpen_interior fun s => by
    rw [hc₀e]; exact hi s
  -- choose the side that is not joined to `∂N`
  obtain ⟨c, hc, hce, hcN, hA, hB⟩ : ∃ c : Torus × ℝ → X, IsOpenEmbedding c ∧
      (∀ s, c (s, 0) = e s) ∧ (∀ q, c q ∈ interior N) ∧
      (∀ s, ¬ JoinedIn (N \ S) (c (s, 1)) (c (s, -1))) ∧
      ¬ ∃ z ∈ frontier N, JoinedIn (N \ S) (c (0, -1)) z := by
    set c := fun q : Torus × ℝ => c₀ (q.1, squash ε q.2)
    have hce : ∀ s, c (s, 0) = e s := fun s => by simp only [c, squash_zero]; exact hc₀e s
    have hr : range c ⊆ interior N := by rintro _ ⟨q, rfl⟩; exact hc₁N q
    have hP := HI X hX N hN e c hc₁ hce hr h0
    by_cases hside : ∃ z ∈ frontier N, JoinedIn (N \ S) (c (0, -1)) z
    · refine ⟨fun q => c (q.1, -q.2), collar_flip hc₁, fun s => by simp [hce], fun q => hc₁N _,
        fun s hj => (hP s).1 ?_, ?_⟩
      · simp only [neg_neg] at hj; exact hj.symm
      · rintro ⟨z, hz, hj⟩
        simp only [neg_neg] at hj
        obtain ⟨z', hz', hj'⟩ := hside
        exact (hP 0).2 ⟨z, hz, z', hz', hj, hj'⟩
    · exact ⟨c, hc₁, hce, fun q => hc₁N q, fun s => (hP s).1, hside⟩
  have hNcl := hN.isClosed
  have hScl : IsClosed S := (isCompact_range (by fun_prop)).isClosed
  have hSc : S = range fun s => c (s, 0) := by simp only [hce]; rfl
  have hoff : ∀ s, ∀ t ≠ (0 : ℝ), c (s, t) ∈ N \ S := by
    intro s t ht
    refine ⟨interior_subset (hcN _), ?_⟩
    rw [hSc]; rintro ⟨s', hs'⟩
    exact ht (congrArg Prod.snd (hc.injective hs')).symm
  -- each open side of the collar is path connected
  have hnegj : ∀ s s' : Torus, ∀ t < 0, ∀ t' < 0, JoinedIn (N \ S) (c (s, t)) (c (s', t')) := by
    intro s s' t ht t' ht'
    have h1 : IsPathConnected ((univ : Set Torus) ×ˢ Iio (0 : ℝ)) :=
      isPathConnected_univ.prod ((convex_Iio 0).isPathConnected ⟨-1, by simp⟩)
    refine ((h1.joinedIn (s, t) ⟨mem_univ _, ht⟩ (s', t') ⟨mem_univ _, ht'⟩).map
      hc.continuous.continuousOn).mono ?_
    rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩; exact hoff x y (ne_of_lt hy)
  have hposj : ∀ s : Torus, ∀ t > 0, ∀ t' > 0, JoinedIn (N \ S) (c (s, t)) (c (s, t')) := by
    intro s t ht t' ht'
    have h1 : IsPathConnected (Ioi (0 : ℝ)) := (convex_Ioi 0).isPathConnected ⟨1, by simp⟩
    refine ((h1.joinedIn t ht t' ht').map (f := fun t => c (s, t))
      (hc.continuous.comp (by fun_prop)).continuousOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩; exact hoff s y (ne_of_gt hy)
  set x₀ := c (0, -1)
  set W₀ : Set X := {x | JoinedIn (N \ S) x₀ x}
  have hW₀N : W₀ ⊆ N \ S := fun x hx => hx.target_mem
  -- local constancy
  have hloc : ∀ x ∈ N \ S, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ N, JoinedIn (N \ S) x y := by
    intro x hx
    obtain ⟨U, h1, h2, h3⟩ := hN.local_joined hx.1 hScl.isOpen_compl hx.2
    exact ⟨U, h1, h2, fun y hy => (h3 y hy).mono fun z hz => hz⟩
  have hW₀int : ∀ x ∈ W₀, x ∈ interior N := fun x hx => by
    rw [hN.mem_interior]
    exact ⟨(hW₀N hx).1, fun hf => hB ⟨x, hf, hx⟩⟩
  have hW₀o : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, h1, h2, h3⟩ := hloc x (hW₀N hx)
    refine mem_of_superset ((h1.inter isOpen_interior).mem_nhds ⟨h2, hW₀int x hx⟩) fun y hy => ?_
    exact hx.trans (h3 y ⟨hy.1, interior_subset hy.2⟩)
  set W := S ∪ W₀
  have hWcl : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxS : x ∉ S := fun h => hx (Or.inl h)
    by_cases hxN : x ∈ N
    · obtain ⟨U, h1, h2, h3⟩ := hloc x ⟨hxN, hxS⟩
      refine mem_of_superset ((h1.inter hScl.isOpen_compl).mem_nhds ⟨h2, hxS⟩) fun y hy hyW => ?_
      rcases hyW with h | h
      · exact hy.2 h
      · exact hx (Or.inr (h.trans (h3 y ⟨hy.1, (hW₀N h).1⟩).symm))
    · refine mem_of_superset (hNcl.isOpen_compl.mem_nhds hxN) fun y hy hyW => hy ?_
      rcases hyW with h | h
      · obtain ⟨s, rfl⟩ := h; exact (e s).2
      · exact (hW₀N h).1
  have hWN : W ⊆ interior N := by
    rintro x (⟨s, rfl⟩ | hx)
    · exact hi s
    · exact hW₀int x hx
  have hcW : ∀ s t, c (s, t) ∈ W ↔ t ≤ 0 := by
    intro s t
    constructor
    · intro h
      by_contra ht
      push_neg at ht
      rcases h with h | h
      · exact (hoff s t ht.ne').2 h
      · refine hA s ?_
        have h1 : JoinedIn (N \ S) (c (s, 1)) (c (s, t)) := hposj s 1 one_pos t ht
        have h2 : JoinedIn (N \ S) (c (s, -1)) x₀ :=
          hnegj s 0 (-1) (by norm_num) (-1) (by norm_num)
        exact h1.trans (h2.trans h).symm
    · intro ht
      rcases ht.lt_or_eq with h | h
      · exact Or.inr (hnegj 0 s (-1) (by norm_num) t h)
      · subst h; left; rw [hSc]; exact ⟨s, rfl⟩
  have hfr : frontier W = S := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      rw [hWcl.frontier_eq] at hx
      rcases hx.1 with h | h
      · exact h
      · exact (hx.2 (interior_maximal subset_union_right hW₀o h)).elim
    · rw [hSc]; rintro _ ⟨s, rfl⟩; exact collar_mem_frontier hc hcW s
  refine ⟨W, ⟨hN.1.of_isClosed_subset hWcl (hWN.trans interior_subset), Torus, inferInstance, c,
    torus_closedSurface, hc, hcW, hfr.trans hSc⟩, ?_, hWN, hfr⟩
  -- path connectedness
  have hx₀ : x₀ ∈ W := (hcW _ _).2 (by norm_num)
  refine ⟨x₀, hx₀, fun {x} hx => ?_⟩
  have hW₀j : ∀ y ∈ W₀, JoinedIn W x₀ y := by
    intro y hy
    have h1 : IsPathConnected (pathComponentIn (N \ S) x₀) :=
      isPathConnected_pathComponentIn (hoff 0 (-1) (by norm_num))
    exact (h1.joinedIn x₀ (mem_pathComponentIn_self (hoff 0 (-1) (by norm_num))) y hy).mono
      fun z hz => Or.inr hz
  rcases hx with h | h
  · rw [hSc] at h; obtain ⟨s, rfl⟩ := h
    have h1 := hW₀j (c (s, -1)) (hnegj 0 s (-1) (by norm_num) (-1) (by norm_num))
    have h2 : IsPathConnected (Iic (0 : ℝ)) := (convex_Iic 0).isPathConnected ⟨0, by simp⟩
    refine h1.trans (((h2.joinedIn (-1) (by simp) 0 (by simp)).map (f := fun t => c (s, t))
      (hc.continuous.comp (by fun_prop)).continuousOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩; exact (hcW s t).2 ht
  · exact hW₀j x h

/-- **Proposition 5.3.** -/
theorem Closing.exists_torus (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam)
    {N₁ N₂ : Set c.X} (h₁ : c.IsNbhd N₁) (h₂ : c.IsNbhd N₂) (hd : c.Deep N₂ N₁) :
    ∃ e W, c.IsTorusNbhd lam e W ∧ W ⊆ interior N₁ ∧ ∀ x, (e x : c.X) ∈ interior N₂ := by
  -- Step 1: the singular torus
  obtain ⟨ρ, hρ, hρs, hT⟩ := c.T_small ha isOpen_interior h₂.sub
  obtain ⟨ω, hω⟩ := (small_meridian H.arcComplementH1 hK ha hρ).2 lam hl
  let ω' : C(S1, ball a c.ρ₀) := ⟨fun s => ⟨ω s, hρs (ω s).2.1⟩, by fun_prop⟩
  obtain ⟨f, hf, hfid⟩ := eq_alpha H.torusH2 c ω' (fun s => (ω s).2.2) hω
  have hfN₂ : ∀ q, (f q : c.X) ∈ interior N₂ := fun q => by
    have := hf q.1 q.2
    rw [Prod.mk.eta] at this; rw [this]; exact hT ⟨ω q.1, (ω q.1).2.1⟩ q.2
  -- Step 2: embedded tori in `Y = N₂ ∖ int N'`
  have hrc : IsClosed (range fun q => (f q : c.X)) :=
    (isCompact_range (by fun_prop : Continuous fun q => (f q : c.X))).isClosed
  obtain ⟨N', hN'r, hN'K, hN'U, -⟩ := H.smallRegions c.X c.Khat
    (interior N₂ ∩ (range fun q => (f q : c.X))ᶜ) c.Khat_compact c.Khat_connected
    (isOpen_interior.inter hrc.isOpen_compl) fun x hx => ⟨h₂.sub hx, by
      rintro ⟨q, rfl⟩; exact (f q).2 hx⟩
  have hYr := (h₂.region.diff hN'r fun x hx => (hN'U hx).1).1
  set Y := N₂ \ interior N'
  have hYX : Y ⊆ c.Khatᶜ := fun x hx h => hx.2 (hN'K h)
  let fY : C(Torus, Y) := ⟨fun q => ⟨f q, interior_subset (hfN₂ q), fun h =>
    (hN'U (interior_subset h)).2 ⟨q, rfl⟩⟩, by fun_prop⟩
  have hfY : (incl hYX).comp fY = f := rfl
  obtain ⟨m, n, e, s, he, hs, -, -, -, hsum⟩ := H.torusNormZero c.X c.ori Y hYr fY
  let Pe : Fin m → C(Torus, Torus) := fun i => ((c.Pi lam).comp (incl hYX)).comp (e i)
  have hmat := fun i => exists_matrix (Pe i)
  choose A B C D hABCD using hmat
  obtain ⟨x₀, hx₀, hcancel, hgen⟩ := H.torusH2.exists_gen
  have hdet : ∀ i x, H2map (Pe i) x = (A i * D i - B i * C i) • x := fun i x =>
    H.torusH2.map_eq (hABCD i).2.2.1 (hABCD i).2.2.2.1 (hABCD i).2.2.2.2.1 (hABCD i).2.2.2.2.2 x
  have hsum1 : ∑ i, (A i * D i - B i * C i) = 1 := by
    obtain ⟨y, hy⟩ := hsum x₀
    have h1 := congrArg (H2map ((c.Pi lam).comp (incl hYX))) hy
    rw [map_add, map_sum, map_sum] at h1
    have h2 : H2map ((c.Pi lam).comp (incl hYX)) (H2map fY x₀) = x₀ := by
      rw [← H2map_comp_apply, ContinuousMap.comp_assoc, hfY]; exact hfid x₀
    have h3 : ∀ j, H2map ((c.Pi lam).comp (incl hYX)) (H2map (s j) (y j)) = 0 := fun j => by
      rw [← H2map_comp_apply]; exact H.torusH2.2.2 _ _
    have h4 : ∀ i, H2map ((c.Pi lam).comp (incl hYX)) (H2map (e i) x₀) =
        (A i * D i - B i * C i) • x₀ := fun i => by
      rw [← H2map_comp_apply]; exact hdet i x₀
    rw [h2] at h1
    simp only [h3, h4, Finset.sum_const_zero, add_zero] at h1
    have e : ∀ f : Fin m → ℤ, ∑ i, f i • x₀ = (∑ i, f i) • x₀ := fun f => by
      have h5 := map_sum (zmultiplesHom (H2 Torus) x₀) f Finset.univ
      simp only [zmultiplesHom_apply] at h5; exact h5.symm
    rw [e fun i => A i * D i - B i * C i] at h1
    refine (hcancel 1 _ ?_).symm
    rw [one_smul]; exact h1
  -- Steps 3 and 4: every torus of nonzero determinant bounds a region around `K̂`
  have hbound : ∀ i, A i * D i - B i * C i ≠ 0 → ∃ W : Set c.X, IsRegion W ∧ IsPathConnected W ∧
      W ⊆ interior N₁ ∧ (frontier W = range fun x => (e i x : c.X)) ∧ c.Khat ⊆ interior W := by
    intro i hi
    have hYN₂ : Y ⊆ N₂ := diff_subset
    let e₁ : C(Torus, N₁) := ⟨fun x => ⟨e i x, interior_subset (hd.1 (hYN₂ (e i x).2))⟩, by fun_prop⟩
    have h0 : ∀ x, H2map e₁ x = 0 := by
      intro x
      have : e₁ = ((incl (interior_subset (s := N₁))).comp (incl hd.1)).comp
          ((incl hYN₂).comp (e i)) := rfl
      rw [this, H2map_comp_apply, H2map_comp_apply, hd.2, map_zero]
    obtain ⟨W, hW, hWp, hWN, hWf⟩ := torus_bounds H.intersectionPairing c.ori h₁.region e₁
      (he i).1 (fun x => hd.1 (hYN₂ (e i x).2)) h0
    refine ⟨W, hW, hWp, hWN, hWf, ?_⟩
    -- `K̂` is connected and misses `∂W`
    have hKf : Disjoint c.Khat (frontier W) := by
      rw [Set.disjoint_left, hWf]; rintro x hx ⟨y, rfl⟩; exact hYX (e i y).2 hx
    have hcov : c.Khat ⊆ interior W ∪ Wᶜ := fun x hx => by
      by_cases hxW : x ∈ W
      · exact Or.inl (hW.mem_interior.2 ⟨hxW, Set.disjoint_left.1 hKf hx⟩)
      · exact Or.inr hxW
    rcases c.Khat_connected.isPreconnected.subset_or_subset isOpen_interior
      hW.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcov with h | h
    · exact h
    exfalso
    have hWX : W ⊆ c.Khatᶜ := fun x hx hxK => h hxK hx
    have hfW : ∀ x, (e i x : c.X) ∈ W := fun x =>
      hW.isClosed.frontier_subset (hWf ▸ ⟨x, rfl⟩)
    let eW : C(Torus, W) := ⟨fun x => ⟨e i x, hfW x⟩, by fun_prop⟩
    have heW : IsEmbedding eW := (eW.continuous.isClosedEmbedding fun x y hxy =>
      (he i).1.injective (congrArg (fun w : W => (w : c.X)) hxy)).isEmbedding
    obtain ⟨p, q, hpq, hnull⟩ := (H.halfLivesHalfDies c.X c.ori W hW hWp eW heW).1 hWf.symm
    have hPe : ((c.Pi lam).comp (incl hWX)).comp eW = Pe i := rfl
    have z1 : HasDegree (pr1.comp (Pe i)) (torusLoop p q) 0 :=
      hnull.hasDegree (pr1.comp ((c.Pi lam).comp (incl hWX)))
    have z2 : HasDegree (pr2.comp (Pe i)) (torusLoop p q) 0 :=
      hnull.hasDegree (pr2.comp ((c.Pi lam).comp (incl hWX)))
    obtain ⟨w1, w2⟩ := (hABCD i).1 _ (loopPath (torusLoop p q)) p q (hasDegree_torusLoop1 p q)
      (hasDegree_torusLoop2 p q)
    have e1 : A i * p + C i * q = 0 := by exact_mod_cast Winds.unique w1 z1
    have e2 : B i * p + D i * q = 0 := by exact_mod_cast Winds.unique w2 z2
    have hp0 : (A i * D i - B i * C i) * p = 0 := by linear_combination D i * e1 - C i * e2
    have hq0 : (A i * D i - B i * C i) * q = 0 := by linear_combination A i * e2 - B i * e1
    exact hpq (by rw [(mul_eq_zero.1 hp0).resolve_left hi, (mul_eq_zero.1 hq0).resolve_left hi])
  -- Step 5: all nonzero determinants agree up to sign with one number `d`, which divides `1`
  obtain ⟨g, -, hg⟩ := H.localOrientationClass c.X c.ori c.Khat c.Khat_compact c.Khat_connected
  obtain ⟨d, hdg⟩ := hgen (H2map (c.Pi lam) g)
  have hdi : ∀ i, d ∣ A i * D i - B i * C i := by
    intro i
    by_cases hi : A i * D i - B i * C i = 0
    · rw [hi]; exact dvd_zero d
    obtain ⟨W, hW, -, -, hWf, hKW⟩ := hbound i hi
    let eX : C(Torus, ↥(c.Khatᶜ)) := (incl hYX).comp (e i)
    have heX : IsEmbedding eX := (eX.continuous.isClosedEmbedding fun x y hxy =>
      (he i).1.injective (congrArg (fun w : ↥(c.Khatᶜ) => (w : c.X)) hxy)).isEmbedding
    have h1 := hg W hW hKW eX heX hWf.symm x₀ hx₀
    have h2 : H2map (c.Pi lam) (H2map eX x₀) = (A i * D i - B i * C i) • x₀ := by
      rw [← H2map_comp_apply]; exact hdet i x₀
    rcases h1 with h1 | h1
    · rw [h1, hdg] at h2; exact ⟨1, by rw [mul_one]; exact (hcancel _ _ h2).symm⟩
    · rw [h1, map_neg, hdg, ← neg_zsmul] at h2
      exact ⟨-1, by rw [mul_neg_one]; exact (hcancel _ _ h2).symm⟩
  have hd1 : d ∣ 1 := hsum1 ▸ Finset.dvd_sum fun i _ => hdi i
  obtain ⟨i, hi⟩ : ∃ i, A i * D i - B i * C i ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero fun i _ => hn i] at hsum1; exact zero_ne_one hsum1
  obtain ⟨W, hW, hWp, hWN, hWf, hKW⟩ := hbound i hi
  have hdet1 : A i * D i - B i * C i = 1 ∨ A i * D i - B i * C i = -1 := by
    let eX : C(Torus, ↥(c.Khatᶜ)) := (incl hYX).comp (e i)
    have heX : IsEmbedding eX := (eX.continuous.isClosedEmbedding fun x y hxy =>
      (he i).1.injective (congrArg (fun w : ↥(c.Khatᶜ) => (w : c.X)) hxy)).isEmbedding
    have h1 := hg W hW hKW eX heX hWf.symm x₀ hx₀
    have h2 : H2map (c.Pi lam) (H2map eX x₀) = (A i * D i - B i * C i) • x₀ := by
      rw [← H2map_comp_apply]; exact hdet i x₀
    have hdu : d = 1 ∨ d = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one hd1)
    rcases h1 with h1 | h1
    · rw [h1, hdg] at h2; rw [← hcancel _ _ h2]; exact hdu
    · rw [h1, map_neg, hdg, ← neg_zsmul] at h2; rw [← hcancel _ _ h2]
      rcases hdu with h | h <;> simp [h]
  refine ⟨(incl hYX).comp (e i), W, ⟨(he i).1, hW, hWp, hWf, hKW, ?_⟩, hWN, fun x => ?_⟩
  · intro t; exact (hABCD i).1.bijective hdet1 t
  · exact interior_mono diff_subset ((he i).2 x)

end BingProblem
