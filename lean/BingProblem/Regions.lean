module

public import BingProblem.Setup
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.Covering.AddCircle

/-!
# 3-manifolds and regions: point-set facts
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Manifolds -/

section Man
variable {M : Type*} [TopologicalSpace M] [Manifold3 M]

/-- The charted space structure given by all charts. -/
@[reducible] def Manifold3.charted (M : Type*) [TopologicalSpace M] [Manifold3 M] :
    ChartedSpace E3 M where
  atlas := univ
  chartAt x := (Manifold3.exists_chart x).choose
  mem_chart_source x := (Manifold3.exists_chart x).choose_spec
  chart_mem_atlas _ := mem_univ _

instance (priority := 80) : T2Space M := Manifold3.t2
instance (priority := 80) : SecondCountableTopology M := Manifold3.secondCountable
instance (priority := 80) : LocallyCompactSpace M :=
  letI := Manifold3.charted M; ChartedSpace.locallyCompactSpace E3 M
instance (priority := 80) : LocallyPathConnectedSpace M :=
  letI := Manifold3.charted M; ChartedSpace.locallyPathConnectedSpace E3 M
instance (priority := 80) : TopologicalSpace.MetrizableSpace M :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable M

/-- An open subset of a 3-manifold is a 3-manifold. -/
theorem Manifold3.of_isOpen {U : Set M} (hU : IsOpen U) : Manifold3 U where
  t2 := inferInstance
  secondCountable := inferInstance
  exists_chart x := by
    haveI : Nonempty U := ⟨x⟩
    obtain ⟨e, he⟩ := Manifold3.exists_chart (x : M)
    set i := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M)
    refine ⟨i.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simp [i], by simpa [i] using he⟩

/-- `ℝ³` is a 3-manifold. -/
instance : Manifold3 E3 where
  t2 := inferInstance
  secondCountable := inferInstance
  exists_chart x := ⟨OpenPartialHomeomorph.refl E3, mem_univ x⟩

/-- Small path connected open neighbourhoods. -/
theorem exists_pathConn_nhds {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsPathConnected U := by
  refine ⟨pathComponentIn O x, hO.pathComponentIn x, mem_pathComponentIn_self hx,
    pathComponentIn_subset, isPathConnected_pathComponentIn hx⟩

/-- Every point has a connected open neighbourhood inside a given open set (this replaces the open
cells of the paper; only connectedness is used). -/
theorem exists_cell {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ D, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧ IsConnected D := by
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_pathConn_nhds hO hx
  exact ⟨U, h1, h2, h3, h4.isConnected⟩

end Man

/-! ### The torus is a closed surface -/

theorem S1_chart (s : S1) : ∃ e : OpenPartialHomeomorph S1 ℝ, s ∈ e.source := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨e, he, h⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) r
  refine ⟨e.symm, ?_⟩
  have h1 := e.map_source he
  rw [OpenPartialHomeomorph.symm_source]
  have h2 : (r : S1) = e r := congrFun h r
  exact h2 ▸ h1

theorem torus_closedSurface : IsClosedSurface Torus := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨e, he⟩ := S1_chart x.1
  obtain ⟨f, hf⟩ := S1_chart x.2
  let E : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.finTwoArrow (X := ℝ)).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
  exact ⟨(e.prod f).trans E.toOpenPartialHomeomorph, by simp [he, hf]⟩

/-! ### Collars -/

section Collar
variable {X : Type*} [TopologicalSpace X]

/-- A set with a one-sided collar: the pattern of `IsRegion`. -/
def CollarOf {S : Type*} [TopologicalSpace S] (N : Set X) (c : S × ℝ → X) : Prop :=
  IsOpenEmbedding c ∧ (∀ s t, c (s, t) ∈ N ↔ t ≤ 0) ∧ frontier N = range fun s => c (s, 0)

/-- The function `t ↦ ε t / (1 + |t|)`, an open embedding of `ℝ` onto `(-ε, ε)`. -/
def squash (ε t : ℝ) : ℝ := ε * (t / (1 + |t|))

theorem squash_pos (t : ℝ) : 0 < 1 + |t| := by positivity

theorem squash_zero (ε : ℝ) : squash ε 0 = 0 := by simp [squash]

theorem squash_cont (ε : ℝ) : Continuous (squash ε) := by
  unfold squash
  exact continuous_const.mul (continuous_id.div (by fun_prop) fun t => (squash_pos t).ne')

theorem squash_lt {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |squash ε t| < ε := by
  unfold squash
  rw [abs_mul, abs_div, abs_of_pos hε, abs_of_pos (squash_pos t)]
  have : |t| / (1 + |t|) < 1 := by rw [div_lt_one (squash_pos t)]; linarith
  nlinarith

theorem squash_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (squash ε) := by
  intro a b hab
  unfold squash
  refine mul_lt_mul_of_pos_left ?_ hε
  rw [div_lt_div_iff₀ (squash_pos a) (squash_pos b)]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · exfalso; linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith

theorem squash_nonpos {ε : ℝ} (hε : 0 < ε) {t : ℝ} : squash ε t ≤ 0 ↔ t ≤ 0 := by
  have := (squash_strictMono hε).le_iff_le (a := t) (b := 0)
  rwa [squash_zero] at this

theorem squash_openEmbedding {ε : ℝ} (hε : 0 < ε) : IsOpenEmbedding (squash ε) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (squash_cont ε)
    (squash_strictMono hε).injective ?_
  intro A hA
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨δ, hδ, hδA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds hv)
  rw [Real.closedBall_eq_Icc] at hδA
  refine mem_of_superset (Icc_mem_nhds (squash_strictMono hε (by linarith : v - δ < v))
    (squash_strictMono hε (by linarith : v < v + δ))) ?_
  exact (intermediate_value_Icc (by linarith) (squash_cont ε).continuousOn).trans (image_mono hδA)

/-- A collar can be made thin. -/
theorem thin_collar {S : Type*} [TopologicalSpace S] [CompactSpace S] {c : S × ℝ → X}
    (hc : IsOpenEmbedding c) {U : Set X} (hU : IsOpen U) (h0 : ∀ s, c (s, 0) ∈ U) :
    ∃ ε > 0, IsOpenEmbedding (fun q : S × ℝ => c (q.1, squash ε q.2)) ∧
      ∀ q : S × ℝ, c (q.1, squash ε q.2) ∈ U := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set S), c (s, t) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have : ContinuousAt (fun q : ℝ × S => c (q.2, q.1)) (0, s) :=
      (hc.continuous.comp (by fun_prop : Continuous fun q : ℝ × S => (q.2, q.1))).continuousAt
    exact this (hU.mem_nhds (h0 s))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε, hε, ?_, fun q => hεU ?_ q.1 (mem_univ _)⟩
  · exact hc.comp (IsOpenEmbedding.id.prodMap (squash_openEmbedding hε))
  · rw [mem_ball, Real.dist_eq, sub_zero]; exact squash_lt hε _

theorem CollarOf.thin {S : Type*} [TopologicalSpace S] [CompactSpace S] {N : Set X}
    {c : S × ℝ → X} (h : CollarOf N c) {U : Set X} (hU : IsOpen U) (h0 : frontier N ⊆ U) :
    ∃ c' : S × ℝ → X, CollarOf N c' ∧ range c' ⊆ U ∧ ∀ s, c' (s, 0) = c (s, 0) := by
  obtain ⟨hc, hN, hf⟩ := h
  obtain ⟨ε, hε, h1, h2⟩ := thin_collar hc hU fun s => h0 (hf ▸ ⟨s, rfl⟩)
  refine ⟨_, ⟨h1, fun s t => ?_, ?_⟩, by rintro _ ⟨q, rfl⟩; exact h2 q, fun s => ?_⟩
  · simp only; rw [hN, squash_nonpos hε]
  · rw [hf]; simp only [squash_zero]
  · simp only [squash_zero]

/-- The points `c (s, 0)` are frontier points as soon as `c (s, t) ∈ N ↔ t ≤ 0`. -/
theorem collar_mem_frontier {S : Type*} [TopologicalSpace S] {N : Set X} {c : S × ℝ → X}
    (hc : IsOpenEmbedding c) (hN : ∀ s t, c (s, t) ∈ N ↔ t ≤ 0) (s : S) : c (s, 0) ∈ frontier N := by
  have hct : Continuous fun t : ℝ => c (s, t) := hc.continuous.comp (by fun_prop)
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure ((hN s 0).2 le_rfl), ?_⟩
  have h1 : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  have h2 := map_mem_closure hct h1 (t := Nᶜ) fun t ht => fun hh => not_le.2 ht ((hN s t).1 hh)
  exact h2

theorem IsRegion.isClosed [T2Space X] {N : Set X} (h : IsRegion N) : IsClosed N := h.1.isClosed

theorem IsRegion.mem_interior [T2Space X] {N : Set X} (h : IsRegion N) {x : X} :
    x ∈ interior N ↔ x ∈ N ∧ x ∉ frontier N := by
  rw [h.isClosed.frontier_eq]
  constructor
  · intro hx; exact ⟨interior_subset hx, fun hx' => hx'.2 hx⟩
  · rintro ⟨h1, h2⟩; by_contra hn; exact h2 ⟨h1, hn⟩

/-- A region is the closure of its interior. -/
theorem IsRegion.closure_interior [T2Space X] {N : Set X} (h : IsRegion N) :
    closure (interior N) = N := by
  refine h.isClosed.closure_interior_subset.antisymm fun x hx => ?_
  by_cases hx' : x ∈ frontier N
  · obtain ⟨-, S, _, c, -, hc, hN, hf⟩ := h
    have hh := hx'
    rw [hf] at hh
    obtain ⟨s, rfl⟩ := hh
    have hct : Continuous fun t : ℝ => c (s, t) := hc.continuous.comp (by fun_prop)
    have h1 : (0 : ℝ) ∈ closure (Iio 0) := by simp
    refine map_mem_closure (f := fun t : ℝ => c (s, t)) hct h1 fun t ht => ?_
    have ho : IsOpen (c '' (univ ×ˢ Iio 0)) := hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
    refine interior_maximal ?_ ho ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
    rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
    exact (hN s' t').2 (le_of_lt ht')
  · refine subset_closure ?_
    rw [h.isClosed.frontier_eq] at hx'
    by_contra hn; exact hx' ⟨hx, hn⟩

theorem closedSurface_sum {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']
    (h : IsClosedSurface S) (h' : IsClosedSurface S') : IsClosedSurface (S ⊕ S') := by
  obtain ⟨_, _, _, h4⟩ := h
  obtain ⟨_, _, _, h4'⟩ := h'
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rintro (x | x)
  · obtain ⟨e, he⟩ := h4 x
    haveI : Nonempty S := ⟨x⟩
    set i := (IsOpenEmbedding.inl (X := S) (Y := S')).toOpenPartialHomeomorph
    refine ⟨i.symm.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    have e1 : i.symm (Sum.inl x) = x :=
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ IsOpenEmbedding.inl
    exact ⟨by simp [i], by simp only [mem_preimage]; rw [e1]; exact he⟩
  · obtain ⟨e, he⟩ := h4' x
    haveI : Nonempty S' := ⟨x⟩
    set i := (IsOpenEmbedding.inr (X := S) (Y := S')).toOpenPartialHomeomorph
    refine ⟨i.symm.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    have e1 : i.symm (Sum.inr x) = x :=
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ IsOpenEmbedding.inr
    exact ⟨by simp [i], by simp only [mem_preimage]; rw [e1]; exact he⟩

theorem collar_flip {S : Type*} [TopologicalSpace S] {c : S × ℝ → X} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding fun q : S × ℝ => c (q.1, -q.2) :=
  hc.comp ((Homeomorph.refl S).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding

theorem collar_mem_interior {S : Type*} [TopologicalSpace S] {N : Set X} {c : S × ℝ → X}
    (hc : IsOpenEmbedding c) (hN : ∀ s t, c (s, t) ∈ N ↔ t ≤ 0) (s : S) (t : ℝ) :
    c (s, t) ∈ interior N ↔ t < 0 := by
  constructor
  · intro h
    have h1 := (hN s t).1 (interior_subset h)
    refine lt_of_le_of_ne h1 fun h2 => ?_
    subst h2
    exact Set.disjoint_left.1 disjoint_interior_frontier h (collar_mem_frontier hc hN s)
  · intro ht
    have ho : IsOpen (c '' (univ ×ˢ Iio 0)) := hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
    refine interior_maximal ?_ ho ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
    rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
    exact (hN s' t').2 (le_of_lt ht')

/-- The region between two nested regions. -/
theorem IsRegion.diff [T2Space X] {N N' : Set X} (h : IsRegion N) (h' : IsRegion N')
    (hs : N' ⊆ interior N) :
    IsRegion (N \ interior N') ∧ frontier (N \ interior N') = frontier N ∪ frontier N' := by
  have hcl := h.isClosed
  have hcl' := h'.isClosed
  have hcomp : IsCompact (N \ interior N') := h.1.diff isOpen_interior
  obtain ⟨hNc, S, _, c, hS, hc⟩ := h
  obtain ⟨hNc', S', _, c', hS', hc'⟩ := h'
  haveI := hS.1; haveI := hS'.1
  have hdisj : Disjoint (frontier N) N' := by
    rw [Set.disjoint_left]; intro x hx hx'
    rw [hcl.frontier_eq] at hx; exact hx.2 (hs hx')
  have hfc : IsCompact (frontier N) := hNc.of_isClosed_subset isClosed_frontier hcl.frontier_subset
  obtain ⟨A, B, hA, hB, hNA, hNB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact hfc hNc' hdisj
  -- thin collars with disjoint images
  obtain ⟨d, ⟨hd1, hd2, hd3⟩, hdA, -⟩ := CollarOf.thin (N := N) (c := c) hc hA hNA
  obtain ⟨d', ⟨hd1', hd2', hd3'⟩, hdB, -⟩ := CollarOf.thin (N := N') (c := c') hc'
    (hB.inter isOpen_interior) fun x hx =>
      ⟨hNB (hcl'.frontier_subset hx), hs (hcl'.frontier_subset hx)⟩
  have hf1 := collar_flip hd1'
  set C : (S ⊕ S') × ℝ → X :=
    Sum.elim d (fun q : S' × ℝ => d' (q.1, -q.2)) ∘ Homeomorph.sumProdDistrib
  have hCo : IsOpenEmbedding C := by
    refine IsOpenEmbedding.comp ?_ Homeomorph.sumProdDistrib.isOpenEmbedding
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hd1.continuous.sumElim hf1.continuous) ?_ (hd1.isOpenMap.sumElim hf1.isOpenMap)
    rintro (x | x) (y | y) hxy
    · exact congrArg _ (hd1.injective hxy)
    · exact (Set.disjoint_left.1 hAB (hdA ⟨x, hxy⟩) (hdB ⟨_, rfl⟩).1).elim
    · exact (Set.disjoint_left.1 hAB (hdA ⟨y, hxy.symm⟩) (hdB ⟨_, rfl⟩).1).elim
    · exact congrArg _ (hf1.injective hxy)
  have hC1 : ∀ s t, C (Sum.inl s, t) = d (s, t) := fun s t => rfl
  have hC2 : ∀ s t, C (Sum.inr s, t) = d' (s, -t) := fun s t => rfl
  have hCN : ∀ s t, C (s, t) ∈ N \ interior N' ↔ t ≤ 0 := by
    rintro (s | s) t
    · rw [hC1, mem_diff, hd2 s t]
      refine and_iff_left fun hh => ?_
      exact Set.disjoint_left.1 hAB (hdA ⟨_, rfl⟩) (hNB (interior_subset hh))
    · rw [hC2, mem_diff, collar_mem_interior hd1' hd2' s (-t)]
      have : d' (s, -t) ∈ N := interior_subset (hdB ⟨_, rfl⟩).2
      constructor
      · rintro ⟨-, h2⟩; by_contra h3; exact h2 (by linarith)
      · intro h2; exact ⟨this, by linarith⟩
  have hfr : frontier (N \ interior N') = frontier N ∪ frontier N' := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      have := frontier_inter_subset N (interior N')ᶜ (by rwa [← diff_eq])
      rcases this with h1 | h1
      · exact Or.inl h1.1
      · right; have h2 := h1.2; rw [frontier_compl] at h2
        exact frontier_interior_subset h2
    · rintro x (hx | hx)
      · rw [hd3] at hx; obtain ⟨s, rfl⟩ := hx
        exact collar_mem_frontier hCo hCN (Sum.inl s)
      · rw [hd3'] at hx; obtain ⟨s, rfl⟩ := hx
        have := collar_mem_frontier hCo hCN (Sum.inr s)
        rw [hC2, neg_zero] at this; exact this
  refine ⟨⟨hcomp, S ⊕ S', inferInstance, C, closedSurface_sum hS hS', hCo, hCN, ?_⟩, hfr⟩
  rw [hfr, hd3, hd3']
  ext x; constructor
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨Sum.inl s, rfl⟩
    · exact ⟨Sum.inr s, by simp only; rw [hC2, neg_zero]⟩
  · rintro ⟨(s | s), rfl⟩
    · exact Or.inl ⟨s, rfl⟩
    · right; exact ⟨s, by simp only; rw [hC2, neg_zero]⟩

/-! ### Local path connectedness of regions -/

/-- A closed surface is locally path connected. -/
theorem closedSurface_nhds {S : Type*} [TopologicalSpace S] (h : IsClosedSurface S) {s : S}
    {O : Set S} (hO : IsOpen O) (hs : s ∈ O) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ V ⊆ O ∧ IsPathConnected V := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := univ
      chartAt := fun x => (h.2.2.2 x).choose
      mem_chart_source := fun x => (h.2.2.2 x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  haveI : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  exact ⟨pathComponentIn O s, hO.pathComponentIn s, mem_pathComponentIn_self hs,
    pathComponentIn_subset, isPathConnected_pathComponentIn hs⟩

/-- Regions are locally path connected, in a strong form. -/
theorem IsRegion.local_joined [Manifold3 X] {N : Set X} (h : IsRegion N) {x : X} (hx : x ∈ N)
    {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ N, JoinedIn (N ∩ O) x y := by
  by_cases hf : x ∈ frontier N
  · obtain ⟨-, S, _, c, hS, hc, hN, hfr⟩ := h
    rw [hfr] at hf
    obtain ⟨s, rfl⟩ := hf
    -- a product neighbourhood `V × (-δ, δ)`
    have h1 : c ⁻¹' O ∈ 𝓝 (s, (0 : ℝ)) := hc.continuous.continuousAt (hO.mem_nhds hxO)
    rw [nhds_prod_eq] at h1
    obtain ⟨V₀, hV₀, J, hJ, hVJ⟩ := Filter.mem_prod_iff.1 h1
    obtain ⟨V₁, hV₁, hV₁o, hsV₁⟩ := mem_nhds_iff.1 hV₀
    obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 hJ
    obtain ⟨V, hVo, hsV, hVV, hVp⟩ := closedSurface_nhds hS hV₁o hsV₁
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδJ
    refine ⟨c '' (V ×ˢ Ioo (-δ) δ), hc.isOpenMap _ (hVo.prod isOpen_Ioo),
      ⟨(s, 0), ⟨hsV, by simp [hδ]⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨s', t⟩, ⟨hs', ht⟩, rfl⟩, hyN⟩
    have ht0 := (hN s' t).1 hyN
    have hmem : ∀ s'' ∈ V, ∀ t' ∈ Ioc (-δ) 0, c (s'', t') ∈ N ∩ O := fun s'' h1 t' h2 =>
      ⟨(hN _ _).2 h2.2, hVJ (mk_mem_prod (hV₁ (hVV h1)) (hδJ ⟨h2.1, by linarith [h2.2]⟩))⟩
    have hP : IsPathConnected (V ×ˢ Ioc (-δ) 0) :=
      hVp.prod ((convex_Ioc (-δ) 0).isPathConnected ⟨0, by simp [hδ]⟩)
    have hJ : JoinedIn (V ×ˢ Ioc (-δ) 0) (s, 0) (s', t) :=
      hP.joinedIn _ ⟨hsV, by simp [hδ]⟩ _ ⟨hs', ht.1, ht0⟩
    refine (hJ.map hc.continuous.continuousOn).mono ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hmem a ha b hb
  · have hxi := h.mem_interior.2 ⟨hx, hf⟩
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_pathConn_nhds (isOpen_interior.inter hO) ⟨hxi, hxO⟩
    exact ⟨U, h1, h2, fun y hy => (h4.joinedIn x h2 y hy.1).mono fun z hz =>
      ⟨interior_subset (h3 hz).1, (h3 hz).2⟩⟩

end Collar

end BingProblem
