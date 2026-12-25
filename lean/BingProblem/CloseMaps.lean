module

public import BingProblem.Regions
import Mathlib.Topology.UrysohnsLemma

/-!
# Close maps into a manifold are homotopic

Proved here (no outside theorem): if `L` is a compact subset of a 3-manifold `Y`, then two maps
`f, g : Z → Y` with `g(Z) ⊆ L` that are close enough are homotopic. The map `f` is moved to `g` in one
chart after the other, along straight segments. -/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

variable {Y : Type*} [TopologicalSpace Y]

/-- One step: in the chart `e` the map `f` is moved to `g` over the compact set `C`. -/
theorem close_step [T2Space Y] [LocallyCompactSpace Y] (e : OpenPartialHomeomorph Y E3) {C : Set Y}
    (hC : IsCompact C) (hCe : C ⊆ e.source) {O : Set (Y × Y)} (hO : IsOpen O)
    (hd : ∀ y, (y, y) ∈ O) :
    ∃ O' : Set (Y × Y), IsOpen O' ∧ (∀ y, (y, y) ∈ O') ∧
      ∀ (Z : Type*) [TopologicalSpace Z] (f g : C(Z, Y)), (∀ z, (g z, f z) ∈ O') →
        ∃ f' : C(Z, Y), f.Homotopic f' ∧ (∀ z, (g z, f' z) ∈ O) ∧
          ∀ z, (f z = g z ∨ g z ∈ C) → f' z = g z := by
  obtain ⟨l, hl1, hlc, hls, hlI⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hC
    e.open_source hCe
  set D := tsupport l
  have hDcl : IsClosed D := isClosed_tsupport l
  -- the straight homotopy in the chart
  let s : (Y × Y) × ℝ → E3 := fun q => (1 - q.2) • e q.1.2 + q.2 • e q.1.1
  let B : Set (Y × Y) := e.source ×ˢ e.source
  have hBo : IsOpen B := e.open_source.prod e.open_source
  have hsc : ContinuousOn s (B ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : (Y × Y) × ℝ => e q.1.1) (B ×ˢ univ) :=
      e.continuousOn.comp (by fun_prop) fun q hq => hq.1.1
    have h2 : ContinuousOn (fun q : (Y × Y) × ℝ => e q.1.2) (B ×ˢ univ) :=
      e.continuousOn.comp (by fun_prop) fun q hq => hq.1.2
    exact ((continuous_const.sub continuous_snd).continuousOn.smul h2).add
      (continuous_snd.continuousOn.smul h1)
  let W₁ : Set ((Y × Y) × ℝ) := (B ×ˢ univ) ∩ s ⁻¹' e.target
  have hW₁ : IsOpen W₁ := hsc.isOpen_inter_preimage (hBo.prod isOpen_univ) e.open_target
  have hec : ContinuousOn (fun q => e.symm (s q)) W₁ :=
    e.continuousOn_symm.comp (hsc.mono inter_subset_left) fun q hq => hq.2
  let W : Set ((Y × Y) × ℝ) := W₁ ∩ (fun q => (q.1.1, e.symm (s q))) ⁻¹' O
  have hW : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hW₁ hO
    exact (continuous_fst.comp continuous_fst).continuousOn.prodMk hec
  let P : Set (Y × Y) := {p | ∀ t ∈ Icc (0 : ℝ) 1, (p, t) ∈ W}
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨u, v, hu, -, hpu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hW (s := {p}) (by
        rintro ⟨x, t⟩ ⟨hx, ht⟩; rw [mem_singleton_iff] at hx; subst hx; exact hp t ht)
    exact mem_of_superset (hu.mem_nhds (hpu rfl)) fun x hx t ht => huv ⟨hx, hv ht⟩
  refine ⟨O ∩ ({p | p.1 ∉ D} ∪ P), hO.inter ((hDcl.isOpen_compl.preimage continuous_fst).union hP),
    fun y => ⟨hd y, ?_⟩, fun Z _ f g h => ?_⟩
  · by_cases hy : y ∈ D
    · right
      intro t ht
      have hy' := hls hy
      have h1 : s ((y, y), t) = e y := by simp only [s]; module
      refine ⟨⟨⟨⟨hy', hy'⟩, mem_univ _⟩, ?_⟩, ?_⟩
      · rw [mem_preimage, h1]; exact e.map_source hy'
      · rw [mem_preimage, h1, e.left_inv hy']; exact hd y
    · exact Or.inl hy
  · classical
    -- the homotopy
    let q : I × Z → (Y × Y) × ℝ := fun p => ((g p.2, f p.2), (p.1 : ℝ) * l (g p.2))
    have hq : Continuous q := by fun_prop
    let G : I × Z → Y := fun p => if g p.2 ∈ D then e.symm (s (q p)) else f p.2
    have hmemI : ∀ (t : I) (z : Z), (t : ℝ) * l (g z) ∈ Icc (0 : ℝ) 1 := fun t z =>
      ⟨mul_nonneg t.2.1 (hlI _).1, mul_le_one₀ t.2.2 (hlI _).1 (hlI _).2⟩
    have hDP : ∀ z, g z ∈ D → (g z, f z) ∈ P := fun z hz => (h z).2.resolve_left fun h' => h' hz
    have hGP : ∀ p : I × Z, (g p.2, f p.2) ∈ P → G p = e.symm (s (q p)) := by
      intro p hp
      by_cases hz : g p.2 ∈ D
      · simp only [G, if_pos hz]
      · have h0 : l (g p.2) = 0 := image_eq_zero_of_notMem_tsupport hz
        have h1 : s (q p) = e (f p.2) := by simp only [s, q, h0, mul_zero]; module
        simp only [G, if_neg hz, h1]
        exact (e.left_inv (hp 0 (by simp)).1.1.1.2).symm
    have hGc : Continuous G := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hz : g p.2 ∈ D
      · have hopen : IsOpen {p : I × Z | (g p.2, f p.2) ∈ P} := hP.preimage (by fun_prop)
        have h1 : ContinuousOn (fun p => e.symm (s (q p))) {p : I × Z | (g p.2, f p.2) ∈ P} :=
          hec.comp hq.continuousOn fun p hp => (hp _ (hmemI p.1 p.2)).1
        refine (h1.congr fun p hp => hGP p hp).continuousAt (hopen.mem_nhds (hDP _ hz))
      · have hopen : IsOpen {p : I × Z | g p.2 ∉ D} := hDcl.isOpen_compl.preimage (by fun_prop)
        have h1 : ContinuousOn (fun p : I × Z => f p.2) {p : I × Z | g p.2 ∉ D} := by fun_prop
        exact (h1.congr fun p hp => if_neg hp).continuousAt (hopen.mem_nhds hz)
    refine ⟨⟨fun z => G (1, z), by fun_prop⟩, ⟨⟨⟨G, hGc⟩, fun z => ?_, fun z => rfl⟩⟩, fun z => ?_,
      fun z hz => ?_⟩
    · change G (0, z) = f z
      by_cases hz : g z ∈ D
      · have h1 : s (q (0, z)) = e (f z) := by simp [s, q]
        rw [hGP _ (hDP z hz), h1]
        exact e.left_inv (hDP z hz 0 (by simp)).1.1.1.2
      · exact if_neg hz
    · change (g z, G (1, z)) ∈ O
      by_cases hz : g z ∈ D
      · rw [hGP _ (hDP z hz)]
        exact (hDP z hz _ (hmemI 1 z)).2
      · rw [show G (1, z) = f z from if_neg hz]; exact (h z).1
    · change G (1, z) = g z
      by_cases hzD : g z ∈ D
      · have h1 : s (q (1, z)) = e (g z) := by
          rcases hz with hz | hz
          · simp only [s, q, hz]; module
          · have := hl1 hz
            simp only [Pi.one_apply] at this
            simp [s, q, this]
        rw [hGP _ (hDP z hzD), h1]
        exact e.left_inv (hls hzD)
      · rw [show G (1, z) = f z from if_neg hzD]
        rcases hz with hz | hz
        · exact hz
        · exact absurd (subset_tsupport l (by simp [Function.mem_support, hl1 hz])) hzD

/-- **Close maps into a manifold are homotopic.** -/
theorem close_maps_homotopic (Y : Type) [TopologicalSpace Y] [Manifold3 Y] {L : Set Y}
    (hL : IsCompact L) : ∃ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
      ∀ (Z : Type) [TopologicalSpace Z] (f g : C(Z, Y)), (∀ z, g z ∈ L) →
        (∀ z, ∃ U ∈ 𝒰, f z ∈ U ∧ g z ∈ U) → f.Homotopic g := by
  -- finitely many compact sets in charts cover `L`
  have h1 : ∀ x : Y, ∃ (e : OpenPartialHomeomorph Y E3) (C : Set Y), IsCompact C ∧ C ⊆ e.source ∧
      C ∈ 𝓝 x := fun x => by
    obtain ⟨e, he⟩ := Manifold3.exists_chart x
    obtain ⟨C, hC, hCe, hCc⟩ := local_compact_nhds (e.open_source.mem_nhds he)
    exact ⟨e, C, hCc, hCe, hC⟩
  choose e C hCc hCe hCn using h1
  obtain ⟨T, -, hT⟩ := hL.elim_nhds_subcover C fun x _ => hCn x
  have key : ∀ T : Finset Y, ∃ O : Set (Y × Y), IsOpen O ∧ (∀ y, (y, y) ∈ O) ∧
      ∀ (Z : Type) [TopologicalSpace Z] (f g : C(Z, Y)), (∀ z, (g z, f z) ∈ O) →
        ∃ f' : C(Z, Y), f.Homotopic f' ∧ ∀ z, (f z = g z ∨ g z ∈ ⋃ x ∈ T, C x) → f' z = g z := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨univ, isOpen_univ, fun _ => mem_univ _, fun Z _ f g _ =>
        ⟨f, .refl _, fun z hz => hz.resolve_right (by simp)⟩⟩
    | insert x T hx ih =>
      obtain ⟨O, hO, hOd, h⟩ := ih
      obtain ⟨O', hO', hOd', h'⟩ := close_step (e x) (hCc x) (hCe x) hO hOd
      refine ⟨O', hO', hOd', fun Z _ f g hfg => ?_⟩
      obtain ⟨f₁, h1, h2, h3⟩ := h' Z f g hfg
      obtain ⟨f₂, h4, h5⟩ := h Z f₁ g h2
      refine ⟨f₂, h1.trans h4, fun z hz => h5 z ?_⟩
      rcases hz with hz | hz
      · exact Or.inl (h3 z (Or.inl hz))
      · rw [Finset.set_biUnion_insert] at hz
        exact hz.elim (fun hz => Or.inl (h3 z (Or.inr hz))) Or.inr
  obtain ⟨O, hO, hOd, h⟩ := key T
  refine ⟨{U | IsOpen U ∧ U ×ˢ U ⊆ O}, fun U hU => hU.1, ?_, fun Z _ f g hg hfg => ?_⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨u, v, hu, hv, hyu, hyv, huv⟩ := isOpen_prod_iff.1 hO y y (hOd y)
    exact ⟨u ∩ v, ⟨hu.inter hv, fun p hp => huv ⟨hp.1.1, hp.2.2⟩⟩, hyu, hyv⟩
  · obtain ⟨f', h1, h2⟩ := h Z f g fun z => by
      obtain ⟨U, hU, h1, h2⟩ := hfg z
      exact hU.2 ⟨h2, h1⟩
    have : f' = g := ContinuousMap.ext fun z => h2 z (Or.inr (hT (hg z)))
    exact this ▸ h1

end BingProblem
