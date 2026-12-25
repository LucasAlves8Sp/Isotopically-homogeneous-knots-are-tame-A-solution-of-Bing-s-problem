module

public import BingProblem.VKTorus

/-!
# The fundamental group of a region is finitely generated

Proved here (no outside theorem). `fg_of_local`: a compact, path connected, metrizable space that is
locally path connected and in which small loops are null-homotopic has a finitely generated fundamental
group. -/

public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- Finite generation from local conditions. -/
theorem fg_of_local {X : Type*} [MetricSpace X] [CompactSpace X] [PathConnectedSpace X]
    (h1 : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, JoinedIn O x y)
    (h2 : ∀ x : X, ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ (y z : X) (p q : Path y z), (∀ t, p t ∈ O) →
      (∀ t, q t ∈ O) → p.Homotopic q) (x₀ : X) : Group.FG (FundamentalGroup X x₀) := by
  classical
  -- uniform versions
  obtain ⟨ε₀, hε₀, hnull⟩ : ∃ ε > 0, ∀ (x y z : X) (p q : Path y z), (∀ t, p t ∈ ball x ε) →
      (∀ t, q t ∈ ball x ε) → p.Homotopic q := by
    choose O hO hxO hOn using h2
    obtain ⟨ε, hε, h⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) isCompact_univ hO
      fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
    refine ⟨ε, hε, fun x y z p q hp hq => ?_⟩
    obtain ⟨i, hi⟩ := h x (mem_univ x)
    exact hOn i y z p q (fun t => hi (hp t)) fun t => hi (hq t)
  have hjoin : ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist y x < δ → JoinedIn (ball x ε) x y := by
    intro ε hε
    choose U hU hxU hUj using fun x : X => h1 x (ball x (ε / 2)) isOpen_ball
      (mem_ball_self (by positivity))
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) isCompact_univ hU
      fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    obtain ⟨i, hi⟩ := h x (mem_univ x)
    have h3 := hUj i x (hi (mem_ball_self hδ))
    have h4 := hUj i y (hi hxy)
    refine (h3.symm.trans h4).mono fun w hw => ?_
    have h5 := h3.target_mem
    rw [mem_ball] at hw h5 ⊢
    linarith [dist_triangle_right w x i]
  set ε := ε₀ / 8
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hj⟩ := hjoin ε hε
  set δ := min δ₁ ε
  have hδ : 0 < δ := lt_min hδ₁ hε
  have hδε : δ ≤ ε := min_le_right _ _
  obtain ⟨T, -, hTf, hT⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hδ
  have hidx : ∀ y : X, ∃ p ∈ T, dist y p < δ := fun y => by
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y)); exact ⟨p, hp, hy⟩
  choose idx hidxT hidx using hidx
  let d : ∀ p, Path x₀ p := fun p => PathConnectedSpace.somePath _ _
  have hs : ∀ y, ∃ s : Path (idx y) y, ∀ t, s t ∈ ball (idx y) ε := fun y =>
    hj _ _ ((hidx y).trans_le (min_le_left _ _))
  choose s hs using hs
  let c : ∀ y, Path x₀ y := fun y => (d (idx y)).trans (s y)
  let e : ∀ p q : X, Path p q := fun p q =>
    if h : ∃ r : Path p q, ∀ t, r t ∈ ball p (4 * ε) then h.choose else PathConnectedSpace.somePath _ _
  let g : X → X → FundamentalGroup X x₀ := fun p q => piClass (((d p).trans (e p q)).trans (d q).symm)
  let gens : Set (FundamentalGroup X x₀) := insert (piClass (c x₀)) (image2 g T T)
  have hfin : gens.Finite := (hTf.image2 g hTf).insert _
  let S := Subgroup.closure gens
  -- short paths
  have hshort : ∀ {y z : X} (r : Path y z), (∀ t, r t ∈ ball y δ) → conj c r ∈ S := by
    intro y z r hr
    let k : Path (idx y) (idx z) := ((s y).trans r).trans (s z).symm
    have a1 : ∀ t, r t ∈ ball (idx y) (2 * ε) := fun t => by
      have h3 := hr t; have h4 := hidx y
      rw [mem_ball] at h3 ⊢
      linarith [dist_triangle (r t) y (idx y)]
    have a2 : dist (idx z) (idx y) < 3 * ε := by
      have h3 := a1 1; rw [r.target, mem_ball] at h3
      have h4 := hidx z
      linarith [dist_triangle_left (idx z) (idx y) z]
    have hk : ∀ t, k t ∈ ball (idx y) (4 * ε) := by
      refine trans_mem (trans_mem (fun t => ball_subset_ball (by linarith) (hs y t))
        fun t => ball_subset_ball (by linarith) (a1 t)) fun t => ?_
      have h3 := hs z (unitInterval.symm t)
      change s z (unitInterval.symm t) ∈ _
      rw [mem_ball] at h3 ⊢
      linarith [dist_triangle (s z (unitInterval.symm t)) (idx z) (idx y)]
    have he : ∀ t, e (idx y) (idx z) t ∈ ball (idx y) (4 * ε) := by
      have h : ∃ r : Path (idx y) (idx z), ∀ t, r t ∈ ball (idx y) (4 * ε) := ⟨k, hk⟩
      intro t
      simp only [e, dif_pos h]; exact h.choose_spec t
    have hke : k.Homotopic (e (idx y) (idx z)) := hnull (idx y) _ _ _ _
      (fun t => ball_subset_ball (by simp only [ε]; linarith) (hk t))
      (fun t => ball_subset_ball (by simp only [ε]; linarith) (he t))
    have h5 : conj c r = g (idx y) (idx z) := by
      refine piClass_eq.2 (Path.Homotopic.Quotient.eq.1 ?_)
      have h6 : Path.Homotopic.Quotient.mk (e (idx y) (idx z)) = .mk k :=
        Path.Homotopic.Quotient.eq.2 hke.symm
      simp only [c, k, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h6]
      have h7 : (Path.Homotopic.Quotient.mk (((d (idx z)).trans (s z)).symm)) =
          (Path.Homotopic.Quotient.mk (s z)).symm.trans (Path.Homotopic.Quotient.mk (d (idx z))).symm := by
        rw [Path.trans_symm]; rfl
      rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans] at h7
      rw [h7]
      simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [h5]
    exact Subgroup.subset_closure (mem_insert_of_mem _ (mem_image2_of_mem (hidxT y) (hidxT z)))
  -- all paths
  have hall : ∀ p : Path x₀ x₀, conj c p ∈ S := fun p =>
    (globalFunctor c).mem_of_local (𝒰 := range fun x => ball x (δ / 2))
      (by rintro _ ⟨x, rfl⟩; exact isOpen_ball)
      (eq_univ_of_forall fun x => ⟨_, ⟨x, rfl⟩, mem_ball_self (by positivity)⟩) S (by
        rintro _ ⟨x, rfl⟩ y z r hr
        refine hshort r fun t => ?_
        have h3 := hr t; have h4 := hr 0
        rw [r.source] at h4
        rw [mem_ball] at h3 h4 ⊢
        linarith [dist_triangle_right (r t) y x]) p
  refine Group.fg_iff.2 ⟨gens, ?_, hfin⟩
  rw [eq_top_iff]
  rintro u -
  obtain ⟨p, rfl⟩ := piClass_surj u
  have h3 := hall p
  have h4 : piClass (c x₀) ∈ S := Subgroup.subset_closure (mem_insert _ _)
  have h5 : conj c p = (piClass (c x₀))⁻¹ * piClass p * piClass (c x₀) := by
    unfold conj; rw [piClass_trans, piClass_trans, piClass_symm, mul_assoc]
  have h6 : piClass p = piClass (c x₀) * conj c p * (piClass (c x₀))⁻¹ := by rw [h5]; group
  rw [h6]
  exact mul_mem (mul_mem h4 h3) (inv_mem h4)

/-- Paths with the same ends in a set that is parametrized by a convex set are homotopic. -/
theorem homotopic_of_convex {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A O : Set X} {K : Set V} (hK : Convex ℝ K) {f : X → V} {g : V → X} (hf : ContinuousOn f O)
    (hfK : MapsTo f O K) (hg : ContinuousOn g K) (hgA : MapsTo g K A) (hgf : ∀ x ∈ O, g (f x) = x)
    {y z : A} (p q : Path y z) (hp : ∀ t, (p t : X) ∈ O) (hq : ∀ t, (q t : X) ∈ O) :
    p.Homotopic q := by
  have hpc : Continuous fun t => f (p t) := hf.comp_continuous (by fun_prop) hp
  have hqc : Continuous fun t => f (q t) := hf.comp_continuous (by fun_prop) hq
  let H : I × I → V := fun u => (1 - (u.1 : ℝ)) • f (p u.2) + (u.1 : ℝ) • f (q u.2)
  have hHc : Continuous H := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (hpc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      (hqc.comp continuous_snd))
  have hH : ∀ u, H u ∈ K := fun u =>
    hK (hfK (hp u.2)) (hfK (hq u.2)) (by linarith [u.1.2.2]) u.1.2.1 (by ring)
  refine ⟨{ toFun := fun u => ⟨g (H u), hgA (hH u)⟩
            continuous_toFun := (hg.comp_continuous hHc hH).subtype_mk _
            map_zero_left := fun t => Subtype.ext ?_
            map_one_left := fun t => Subtype.ext ?_
            prop' := fun s t ht => Subtype.ext ?_ }⟩
  · change g (H (0, t)) = p t
    have : H (0, t) = f (p t) := by simp [H]
    rw [this, hgf _ (hp t)]
  · change g (H (1, t)) = q t
    have : H (1, t) = f (q t) := by simp [H]
    rw [this, hgf _ (hq t)]
  · change g (H (s, t)) = p t
    have h1 : p t = q t := by rcases ht with rfl | rfl <;> simp
    have : H (s, t) = f (p t) := by simp only [H, h1]; module
    rw [this, hgf _ (hp t)]

/-- Hatcher, Cor. A.9 and Prop. A.11, for regions in 3-manifolds. -/
theorem region_group_fg (X : Type) [TopologicalSpace X] [Manifold3 X] (A : Set X) (hA : IsRegion A)
    (hAp : IsPathConnected A) (x : A) : Group.FG (FundamentalGroup A x) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  haveI := isPathConnected_iff_pathConnectedSpace.1 hAp
  haveI := isCompact_iff_compactSpace.1 hA.1
  refine fg_of_local (fun y O hO hy => ?_) (fun y => ?_) x
  · obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨U, hU, hyU, h⟩ := hA.local_joined y.2 hO' hy
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hyU, fun z hz => ?_⟩
    obtain ⟨γ, hγ⟩ := h z ⟨hz, z.2⟩
    exact ⟨pathIn γ fun t => (hγ t).1, fun t => (hγ t).2⟩
  · by_cases hf : (y : X) ∈ frontier A
    · obtain ⟨-, S, _, c, hS, hc, hN, hfr⟩ := hA
      rw [hfr] at hf
      obtain ⟨s, hs⟩ := hf
      obtain ⟨e, he⟩ := hS.2.2.2 s
      obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e s) (e.map_source he)
      haveI : Nonempty (S × ℝ) := ⟨(s, 0)⟩
      let k := (hc.toOpenPartialHomeomorph c).symm
      have hkc : ∀ q, k (c q) = q := fun q =>
        (hc.toOpenPartialHomeomorph c).left_inv (by simp)
      have hkon : ContinuousOn k (range c) := by
        have := (hc.toOpenPartialHomeomorph c).continuousOn_symm
        simpa using this
      let D : Set S := e.source ∩ e ⁻¹' ball (e s) r
      have hD : IsOpen D := e.isOpen_inter_preimage isOpen_ball
      let O : Set X := c '' (D ×ˢ univ) ∩ A
      refine ⟨Subtype.val ⁻¹' (c '' (D ×ˢ univ)), (hc.isOpenMap _ (hD.prod isOpen_univ)).preimage
        continuous_subtype_val, ⟨(s, 0), ⟨⟨he, mem_ball_self hr⟩, mem_univ _⟩, hs⟩, fun u v p q hp hq => ?_⟩
      refine homotopic_of_convex (A := A) (O := O)
        (K := ball (e s) r ×ˢ Iic (0 : ℝ)) ((convex_ball _ _).prod (convex_Iic 0))
        (f := fun x => (e (k x).1, (k x).2)) (g := fun v => c (e.symm v.1, v.2)) ?_ ?_ ?_ ?_ ?_ p q
        (fun t => ⟨hp t, (p t).2⟩) fun t => ⟨hq t, (q t).2⟩
      · have h1 : ContinuousOn k O := hkon.mono (by rintro _ ⟨⟨q, -, rfl⟩, -⟩; exact ⟨q, rfl⟩)
        refine (e.continuousOn.comp (continuous_fst.comp_continuousOn h1) ?_).prodMk
          (continuous_snd.comp_continuousOn h1)
        rintro _ ⟨⟨q, hq, rfl⟩, -⟩
        simp only [Function.comp, hkc]; exact hq.1.1
      · rintro _ ⟨⟨⟨a, b⟩, hq, rfl⟩, hA'⟩
        simp only [hkc]; exact ⟨hq.1.2, (hN a b).1 hA'⟩
      · refine hc.continuous.comp_continuousOn ?_
        exact (e.continuousOn_symm.comp continuous_fst.continuousOn fun v hv => hrt hv.1).prodMk
          continuous_snd.continuousOn
      · rintro ⟨a, b⟩ ⟨-, hb⟩; exact (hN _ _).2 hb
      · rintro _ ⟨⟨⟨a, b⟩, hq, rfl⟩, -⟩
        simp only [hkc, e.left_inv hq.1.1]
    · have hyi := hA.mem_interior.2 ⟨y.2, hf⟩
      obtain ⟨e, he⟩ := Manifold3.exists_chart (y : X)
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' interior A) :=
        e.isOpen_inter_preimage_symm isOpen_interior
      obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 hO (e y)
        ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact hyi⟩
      refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' ball (e y) r),
        (e.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val,
        ⟨he, mem_ball_self hr⟩, fun u v p q hp hq => ?_⟩
      exact homotopic_of_convex (A := A) (convex_ball (e y) r) (f := e) (g := e.symm)
        (e.continuousOn.mono inter_subset_left) (fun x hx => hx.2)
        (e.continuousOn_symm.mono fun v hv => (hrt hv).1)
        (fun v hv => interior_subset (hrt hv).2) (fun x hx => e.left_inv hx.1) p q hp hq

end BingProblem
