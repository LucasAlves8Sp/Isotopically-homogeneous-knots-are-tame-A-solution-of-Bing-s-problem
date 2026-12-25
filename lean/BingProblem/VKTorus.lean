module

public import BingProblem.VKUnion
public import BingProblem.Regions

/-!
# Van Kampen's theorem for a union along a torus

Proved here (no outside theorem): let `W'` be a region in the interior of `W`, bounded by a torus `e`,
and `A = W ∖ int W'`. If `e_* : π₁(𝕋²) → π₁(A)` is onto, then so is `π₁(W') → π₁(W)`. -/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

variable {X : Type*} [TopologicalSpace X]

section Push
variable {S : Type*} [TopologicalSpace S] {d : S × ℝ → X}

open Classical in
/-- Move the points of a collar along the fibres: `d (s, t) ↦ d (s, h r t)`. -/
def push (d : S × ℝ → X) (h : ℝ → ℝ → ℝ) (z : ℝ × X) : X :=
  if hx : ∃ q, d q = z.2 then d (hx.choose.1, h z.1 hx.choose.2) else z.2

theorem push_collar (hd : IsOpenEmbedding d) (h : ℝ → ℝ → ℝ) (r t : ℝ) (s : S) :
    push d h (r, d (s, t)) = d (s, h r t) := by
  have hx : ∃ q, d q = d (s, t) := ⟨_, rfl⟩
  have h1 : hx.choose = (s, t) := hd.injective hx.choose_spec
  unfold push
  rw [dif_pos hx, h1]

theorem push_fix (hd : IsOpenEmbedding d) {h : ℝ → ℝ → ℝ} {D : Set X}
    (hD : ∀ r s t, d (s, t) ∈ D → h r t = t) (r : ℝ) {x : X} (hx : x ∈ D) : push d h (r, x) = x := by
  by_cases h1 : ∃ q, d q = x
  · obtain ⟨⟨s, t⟩, rfl⟩ := h1
    rw [push_collar hd, hD r s t hx]
  · unfold push; rw [dif_neg h1]

theorem push_cont (hd : IsOpenEmbedding d) {h : ℝ → ℝ → ℝ} (hh : Continuous fun z : ℝ × ℝ => h z.1 z.2)
    {D : Set X} (hDo : IsOpen D) (hD : ∀ r s t, d (s, t) ∈ D → h r t = t) :
    ContinuousOn (push d h) (univ ×ˢ (D ∪ range d)) := by
  rintro ⟨r, x⟩ ⟨-, hx⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases hx with hx | ⟨⟨s, t⟩, rfl⟩
  · refine (continuous_snd.continuousAt (x := (r, x))).congr ?_
    filter_upwards [(hDo.preimage continuous_snd).mem_nhds (show (r, x) ∈ Prod.snd ⁻¹' D from hx)]
      with z hz
    exact (push_fix hd hD z.1 hz).symm
  · have h1 : IsOpenEmbedding (Prod.map id d : ℝ × (S × ℝ) → ℝ × X) := IsOpenEmbedding.id.prodMap hd
    have h2 : ContinuousAt (push d h ∘ (Prod.map id d : ℝ × (S × ℝ) → ℝ × X)) (r, (s, t)) := by
      have h3 : push d h ∘ (Prod.map id d : ℝ × (S × ℝ) → ℝ × X) =
          fun z => d (z.2.1, h z.1 z.2.2) := by
        ext ⟨r', s', t'⟩; exact push_collar hd h r' t' s'
      rw [h3]
      have h4 : Continuous fun z : ℝ × (S × ℝ) => h z.1 z.2.2 :=
        hh.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (hd.continuous.comp (by fun_prop)).continuousAt
    exact h1.continuousAt_iff.1 h2

/-- A loop in `D ∪ (collar)` is homotopic in `W` to the pushed loop. -/
theorem push_homotopic (hd : IsOpenEmbedding d) {h : ℝ → ℝ → ℝ}
    (hh : Continuous fun z : ℝ × ℝ => h z.1 z.2) (h0 : ∀ t, h 0 t = t) (h1 : ∀ r, h r 0 = 0)
    {D W : Set X} (hDo : IsOpen D) (hD : ∀ r s t, d (s, t) ∈ D → h r t = t) (hdW : range d ⊆ W)
    {y₀ : W} (hy₀ : ∃ s, d (s, 0) = y₀) (p : Path y₀ y₀) (hp : ∀ t, (p t : X) ∈ D ∪ range d) :
    ∃ q : Path y₀ y₀, p.Homotopic q ∧ ∀ t, (q t : X) = push d h (1, p t) := by
  have hmem : ∀ (r : ℝ) (t : I), push d h (r, p t) ∈ W := fun r t => by
    rcases hp t with hx | ⟨⟨s, u⟩, hx⟩
    · rw [push_fix hd hD r hx]; exact (p t).2
    · rw [← hx, push_collar hd]; exact hdW ⟨_, rfl⟩
  have hc : Continuous fun z : ℝ × I => (⟨push d h (z.1, p z.2), hmem z.1 z.2⟩ : W) := by
    refine Continuous.subtype_mk ?_ _
    exact (push_cont hd hh hDo hD).comp_continuous (f := fun z : ℝ × I => (z.1, (p z.2 : X)))
      (by fun_prop) fun z => ⟨mem_univ _, hp z.2⟩
  have hb : ∀ r, push d h (r, (y₀ : X)) = y₀ := fun r => by
    obtain ⟨s, hs⟩ := hy₀; rw [← hs, push_collar hd, h1]
  have hz : ∀ t, push d h (0, (p t : X)) = p t := fun t => by
    rcases hp t with hx | ⟨⟨s, u⟩, hx⟩
    · exact push_fix hd hD 0 hx
    · rw [← hx, push_collar hd, h0]
  let q : Path y₀ y₀ :=
    { toFun := fun t => ⟨push d h (1, p t), hmem 1 t⟩
      continuous_toFun := hc.comp (by fun_prop : Continuous fun t : I => ((1 : ℝ), t))
      source' := Subtype.ext (by simp [hb])
      target' := Subtype.ext (by simp [hb]) }
  refine ⟨q, ⟨{ toFun := fun z => ⟨push d h (z.1, p z.2), hmem z.1 z.2⟩
                continuous_toFun := hc.comp (by fun_prop : Continuous fun z : I × I => ((z.1 : ℝ), z.2))
                map_zero_left := fun t => Subtype.ext (hz t)
                map_one_left := fun t => rfl
                prop' := fun r t ht => Subtype.ext ?_ }⟩, fun t => rfl⟩
  change push d h (r, p t) = p t
  rcases ht with rfl | rfl <;> simp [hb]

end Push

theorem homotopic_congr {Y : Type*} [TopologicalSpace Y] {a b a' b' : Y} {p q : Path a b}
    {p' q' : Path a' b'} (h : p.Homotopic q) (hp : ∀ t, p' t = p t) (hq : ∀ t, q' t = q t) :
    p'.Homotopic q' := by
  have h0 : a' = a := by simpa using hp 0
  have h1 : b' = b := by simpa using hp 1
  subst h0 h1
  rwa [show p' = p from Path.ext (funext hp), show q' = q from Path.ext (funext hq)]

theorem isPathConnected_preimage {F W : Set X} (hF : IsPathConnected F) (h : F ⊆ W) :
    IsPathConnected (Subtype.val ⁻¹' F : Set W) := by
  rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right h]
  exact hF

/-- **Van Kampen along a torus** (surjectivity). -/
theorem vk_torus {W W' : Set X} (hW'W : W' ⊆ interior W) (hR : IsRegion W')
    [T2Space X] (hW' : IsPathConnected W') (hA : IsPathConnected (W \ interior W'))
    (e : C(Torus, ↥(W \ interior W'))) (he : (range fun x => (e x : X)) = frontier W')
    (hs : ∀ s, Function.Surjective (FundamentalGroup.map e s)) :
    ∃ y₀ : W', Function.Surjective
      (FundamentalGroup.map (incl (hW'W.trans interior_subset)) y₀) := by
  have hcl' := hR.isClosed
  obtain ⟨-, S, _, c, hS, hc⟩ := hR
  haveI := hS.1
  obtain ⟨d, ⟨hd, hdN, hdf⟩, hdW, -⟩ := CollarOf.thin (N := W') (c := c) hc isOpen_interior
    fun x hx => hW'W (hcl'.frontier_subset hx)
  have hdW' : range d ⊆ W := hdW.trans interior_subset
  have hsub : W' ⊆ W := hW'W.trans interior_subset
  -- the collar is path connected
  have hfr : IsPathConnected (frontier W') := by
    rw [← he]; exact isPathConnected_range (by fun_prop)
  have hSp : PathConnectedSpace S := by
    have h1 : IsInducing fun s : S => d (s, 0) :=
      hd.isInducing.comp (IsInducing.of_comp (f := fun s : S => (s, (0 : ℝ))) (g := Prod.fst)
        (by fun_prop) continuous_fst IsInducing.id)
    rw [pathConnectedSpace_iff_univ, h1.isPathConnected_iff, image_univ, ← hdf]; exact hfr
  have hdp : IsPathConnected (range d) := isPathConnected_range hd.continuous
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  have hy : ∀ s, d (s, 0) ∈ W' := fun s => (hdN s 0).2 le_rfl
  have hyA : ∀ s, d (s, 0) ∈ frontier W' := fun s => hdf ▸ ⟨s, rfl⟩
  have hfA : frontier W' ⊆ W \ interior W' := fun x hx =>
    ⟨hsub (hcl'.frontier_subset hx), fun h => disjoint_interior_frontier.le_bot ⟨h, hx⟩⟩
  -- the two open sets
  have hO1 : IsPathConnected (W' ∪ range d) := hW'.union hdp ⟨_, hy s₀, _, rfl⟩
  have hO2 : IsPathConnected (W \ interior W' ∪ range d) :=
    hA.union hdp ⟨_, hfA (hyA s₀), _, rfl⟩
  have e1 : W' ∪ range d = interior W' ∪ range d := by
    refine Subset.antisymm ?_ (union_subset_union_left _ interior_subset)
    rintro x (hx | hx)
    · by_cases h1 : x ∈ interior W'
      · exact Or.inl h1
      · right
        have : x ∈ frontier W' := by rw [hcl'.frontier_eq]; exact ⟨hx, h1⟩
        rw [hdf] at this; obtain ⟨s, rfl⟩ := this; exact ⟨_, rfl⟩
    · exact Or.inr hx
  have e2 : ∀ x ∈ W, (x ∈ W \ interior W' ∪ range d ↔ x ∈ W'ᶜ ∪ range d) := by
    intro x hxW; constructor
    · rintro (hx | hx)
      · by_cases h1 : x ∈ W'
        · right
          have : x ∈ frontier W' := by rw [hcl'.frontier_eq]; exact ⟨h1, hx.2⟩
          rw [hdf] at this; obtain ⟨s, rfl⟩ := this; exact ⟨_, rfl⟩
        · exact Or.inl h1
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl ⟨hxW, fun h => hx (interior_subset h)⟩
      · exact Or.inr hx
  have eI : (W' ∪ range d) ∩ (W \ interior W' ∪ range d) = range d := by
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, Or.inr hx⟩
    rintro x ⟨h1, h2⟩
    rw [e1] at h1
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h1 h2.2
      · exact h2
    · exact h1
  let U : Set W := Subtype.val ⁻¹' (W' ∪ range d)
  let V : Set W := Subtype.val ⁻¹' (W \ interior W' ∪ range d)
  have hUo : IsOpen U := by
    simp only [U, e1]
    exact (isOpen_interior.union hd.isOpen_range).preimage continuous_subtype_val
  have hVo : IsOpen V := by
    have : V = Subtype.val ⁻¹' (W'ᶜ ∪ range d) := by ext x; exact e2 x x.2
    rw [this]
    exact (hcl'.isOpen_compl.union hd.isOpen_range).preimage continuous_subtype_val
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h1 : (x : X) ∈ W'
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl ⟨x.2, fun h => h1 (interior_subset h)⟩)
  let y₀ : W' := ⟨d (s₀, 0), hy s₀⟩
  refine ⟨y₀, fun g => ?_⟩
  let y₁ : W := incl hsub y₀
  change g ∈ (FundamentalGroup.map (incl hsub) y₀).range
  refine vk_generate (x₀ := y₁) hUo hVo hUV
    (isPathConnected_preimage hO1 (union_subset hsub hdW'))
    (isPathConnected_preimage hO2 (union_subset diff_subset hdW'))
    (by rw [← preimage_inter, eI]; exact isPathConnected_preimage hdp hdW')
    ⟨Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩ _ (fun p hp => ?_) (fun p hp => ?_) g
  · -- loops near `W'` are pushed into `W'`
    obtain ⟨q, hpq, hq⟩ := push_homotopic (W := W) hd (h := fun r t => t - r * max t 0) (by fun_prop)
      (fun t => by ring) (fun r => by simp) (D := interior W') isOpen_interior (fun r s t h => by
        have := (collar_mem_interior hd hdN s t).1 h
        simp only [max_eq_right this.le, mul_zero, sub_zero]) hdW' ⟨s₀, rfl⟩ p
      (fun t => by have := hp t; rw [← e1]; exact this)
    have hqW : ∀ t, (q t : X) ∈ W' := fun t => by
      rw [hq]
      have h1 : (p t : X) ∈ interior W' ∪ range d := by have := hp t; rw [← e1]; exact this
      rcases h1 with h1 | ⟨⟨s, u⟩, h1⟩
      · rw [push_fix hd (D := interior W') (fun r s t h => by
          have := (collar_mem_interior hd hdN s t).1 h
          simp only [max_eq_right this.le, mul_zero, sub_zero]) 1 h1]
        exact interior_subset h1
      · rw [← h1, push_collar hd, hdN]
        rcases le_total u 0 with h2 | h2
        · simp [h2]
        · simp [h2]
    let q' : Path y₀ y₀ :=
      { toFun := fun t => ⟨q t, hqW t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (show (q 0 : X) = d (s₀, 0) by rw [q.source]; rfl)
        target' := Subtype.ext (show (q 1 : X) = d (s₀, 0) by rw [q.target]; rfl) }
    refine ⟨piClass q', ?_⟩
    rw [map_piClass, eq_comm, piClass_eq]
    exact hpq
  · -- loops near `A` are pushed into `A`, and there into the torus
    have hD : ∀ r s t, d (s, t) ∈ W'ᶜ → t - r * min t 0 = t := fun r s t h => by
      have h1 : 0 < t := by by_contra h2; exact h ((hdN s t).2 (not_lt.1 h2))
      simp only [min_eq_right h1.le, mul_zero, sub_zero]
    have hp' : ∀ t, (p t : X) ∈ W'ᶜ ∪ range d := fun t => (e2 _ (p t).2).1 (hp t)
    obtain ⟨q, hpq, hq⟩ := push_homotopic (W := W) hd (h := fun r t => t - r * min t 0) (by fun_prop)
      (fun t => by ring) (fun r => by simp) (D := W'ᶜ) hcl'.isOpen_compl hD hdW' ⟨s₀, rfl⟩ p hp'
    have hqA : ∀ t, (q t : X) ∈ W \ interior W' := fun t => by
      rw [hq]
      rcases hp' t with h1 | ⟨⟨s, u⟩, h1⟩
      · rw [push_fix hd hD 1 h1]; exact ⟨(p t).2, fun h => h1 (interior_subset h)⟩
      · rw [← h1, push_collar hd]
        refine ⟨hdW' ⟨_, rfl⟩, fun h => ?_⟩
        have h2 := (collar_mem_interior hd hdN s _).1 h
        rcases le_total u 0 with h3 | h3
        · rw [min_eq_left h3] at h2; linarith
        · rw [min_eq_right h3] at h2; linarith
    obtain ⟨z₀, hz₀⟩ : ∃ z, (e z : X) = d (s₀, 0) := by
      have := hyA s₀; rw [← he] at this; exact this
    let q' : Path (e z₀) (e z₀) :=
      { toFun := fun t => ⟨q t, hqA t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext ((congrArg Subtype.val q.source).trans hz₀.symm)
        target' := Subtype.ext ((congrArg Subtype.val q.target).trans hz₀.symm) }
    obtain ⟨g', hg'⟩ := hs z₀ (piClass q')
    obtain ⟨γ, rfl⟩ := piClass_surj g'
    rw [map_piClass, piClass_eq] at hg'
    have hγ : ∀ t, (e (γ t) : X) ∈ W' := fun t =>
      hcl'.frontier_subset (he ▸ ⟨_, rfl⟩)
    let γ' : Path y₀ y₀ :=
      { toFun := fun t => ⟨e (γ t), hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [y₀, hz₀])
        target' := Subtype.ext (by simp [y₀, hz₀]) }
    refine ⟨piClass γ', ?_⟩
    rw [map_piClass, piClass_eq]
    -- the homotopy in `A`, read in `W`
    let jA : C(↥(W \ interior W'), W) := incl diff_subset
    have h5 : (γ'.map (incl hsub).continuous).Homotopic q :=
      homotopic_congr (hg'.map jA) (fun t => rfl) fun t => rfl
    exact h5.trans hpq.symm

end BingProblem
