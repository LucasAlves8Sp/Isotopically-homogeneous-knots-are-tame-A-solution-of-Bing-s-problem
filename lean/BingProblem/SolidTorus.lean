module

public import BingProblem.Loops
public import BingProblem.Flat
public import BingProblem.VKTorus
public import BingProblem.InvDomain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Section 8: `W` is a solid torus, and local flatness
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- The solid torus embeds in `ℝ³`. -/
theorem solidTorus_embeds : ∃ j : SolidTorus → E3, Continuous j ∧ Function.Injective j := by
  let j : SolidTorus → E3 := fun z =>
    !₂[(2 + (z.1 : EuclideanSpace ℝ (Fin 2)) 0) * (AddCircle.toCircle z.2 : ℂ).re,
      (2 + (z.1 : EuclideanSpace ℝ (Fin 2)) 0) * (AddCircle.toCircle z.2 : ℂ).im,
      (z.1 : EuclideanSpace ℝ (Fin 2)) 1]
  have hcc : Continuous fun z : SolidTorus => (AddCircle.toCircle z.2 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
  refine ⟨j, ?_, ?_⟩
  · have h1 : Continuous fun z : SolidTorus => (AddCircle.toCircle z.2 : ℂ).re :=
      Complex.continuous_re.comp hcc
    have h2 : Continuous fun z : SolidTorus => (AddCircle.toCircle z.2 : ℂ).im :=
      Complex.continuous_im.comp hcc
    simp only [j]; fun_prop
  · rintro ⟨x, s⟩ ⟨y, t⟩ hxy
    have pos : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 < 2 + (x : EuclideanSpace ℝ (Fin 2)) 0 := by
      intro x
      have h1 := (EuclideanSpace.norm_eq (x : EuclideanSpace ℝ (Fin 2))) ▸
        mem_closedBall_zero_iff.1 x.2
      have h2 : |(x : EuclideanSpace ℝ (Fin 2)) 0| ≤ 1 :=
        (PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 2)) 0).trans (mem_closedBall_zero_iff.1 x.2)
      linarith [(abs_le.1 h2).1]
    have e0 := congrArg (fun v : E3 => v 0) hxy
    have e1 := congrArg (fun v : E3 => v 1) hxy
    have e2 := congrArg (fun v : E3 => v 2) hxy
    simp [j] at e0 e1 e2
    set z := (AddCircle.toCircle s : ℂ)
    set w := (AddCircle.toCircle t : ℂ)
    have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Circle.normSq_coe (AddCircle.toCircle s)
      rw [Complex.normSq_apply] at this; nlinarith
    have hw : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Circle.normSq_coe (AddCircle.toCircle t)
      rw [Complex.normSq_apply] at this; nlinarith
    have px := pos x
    have py := pos y
    set p := 2 + (x : EuclideanSpace ℝ (Fin 2)) 0
    set q := 2 + (y : EuclideanSpace ℝ (Fin 2)) 0
    have hpq : p = q := by
      have : p ^ 2 = q ^ 2 := by
        calc p ^ 2 = (p * z.re) ^ 2 + (p * z.im) ^ 2 := by linear_combination -(p ^ 2) * hz
          _ = (q * w.re) ^ 2 + (q * w.im) ^ 2 := by rw [e0, e1]
          _ = q ^ 2 := by linear_combination (q ^ 2) * hw
      nlinarith
    rw [hpq] at e0 e1
    have hzw : z = w := Complex.ext (mul_left_cancel₀ py.ne' e0) (mul_left_cancel₀ py.ne' e1)
    have hst : s = t := AddCircle.injective_toCircle one_ne_zero (Subtype.ext hzw)
    have hxy' : x = y := by
      apply Subtype.ext
      ext i; fin_cases i
      · simp only [p, q] at hpq; simpa using hpq
      · simpa using e2
    rw [hxy', hst]

/-- `N → W` homotopic to a map into `K̂`, for small `N`. -/
theorem Closing.small_homotopic {K : Set E3} {a : E3} {r : ℝ}
    (c : Closing K a r) {W : Set c.X} (hW : c.Khat ⊆ interior W) :
    ∃ U : Set c.X, IsOpen U ∧ c.Khat ⊆ U ∧ ∀ N ⊆ U, ∃ (h : N ⊆ W) (f : C(S1, W)),
      (incl h).Homotopic (f.comp (c.thetaHat.comp (inclTop N))) := by
  haveI := Manifold3.of_isOpen (isOpen_interior (s := W))
  obtain ⟨𝒰, h𝒰o, h𝒰c, h𝒰⟩ :=
    close_maps_homotopic ↥(interior W) (c.Khat_compact_preimage hW)
  let ϱ : C(c.X, c.X) := c.q.comp c.thetaHat
  have hVo : ∀ V ∈ 𝒰, IsOpen ((↑) '' V : Set c.X) := fun V hV =>
    isOpen_interior.isOpenMap_subtype_val V (h𝒰o V hV)
  refine ⟨⋃ V ∈ 𝒰, ((↑) '' V) ∩ ϱ ⁻¹' ((↑) '' V), isOpen_biUnion fun V hV =>
    (hVo V hV).inter ((hVo V hV).preimage ϱ.continuous), fun x hx => ?_, fun N hN => ?_⟩
  · have : (⟨x, hW hx⟩ : ↥(interior W)) ∈ ⋃₀ 𝒰 := h𝒰c ▸ mem_univ _
    obtain ⟨V, hV, hxV⟩ := this
    refine mem_biUnion hV ⟨⟨_, hxV, rfl⟩, ?_⟩
    have : ϱ x = x := c.q_theta hx
    simp only [mem_preimage, this]; exact ⟨_, hxV, rfl⟩
  · have hNi : N ⊆ interior W := fun x hx => by
      obtain ⟨V, -, ⟨y, -, rfl⟩, -⟩ := mem_iUnion₂.1 (hN hx); exact y.2
    let f' : C(S1, ↥(interior W)) := ⟨fun s => ⟨c.q s, hW (c.q_range ▸ ⟨s, rfl⟩)⟩, by fun_prop⟩
    have hh : (incl hNi).Homotopic (f'.comp (c.thetaHat.comp (inclTop N))) := by
      refine h𝒰 N _ _ (fun z => c.q_range ▸ ⟨_, rfl⟩) fun z => ?_
      obtain ⟨V, hV, ⟨x₁, hx₁, e₁⟩, x₂, hx₂, e₂⟩ := mem_iUnion₂.1 (hN z.2)
      refine ⟨V, hV, ?_, ?_⟩
      · convert hx₁; exact Subtype.ext e₁.symm
      · convert hx₂; exact Subtype.ext e₂.symm
    exact ⟨hNi.trans interior_subset, (incl interior_subset).comp f',
      ContinuousMap.Homotopic.comp (.refl (incl interior_subset)) hh⟩

/-- **Lemma 8.1.** -/
theorem Closing.solid_torus (H : MainInputs) {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)
    {lam : C(↥(Kᶜ), S1)} {e : C(Torus, ↥(c.Khatᶜ))} {W : Set c.X} (hW : c.IsTorusNbhd lam e W)
    (hU : ∀ U : Set c.X, IsOpen U → c.Khat ⊆ U →
      ∃ e' W', ∃ n : c.Nested lam e e' W W', W' ⊆ U ∧ n.HasCentral ∧
        ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0) :
    Nonempty (W ≃ₜ SolidTorus) := by
  obtain ⟨U, hUo, hKU, hUh⟩ := c.small_homotopic hW.sub
  obtain ⟨e', W', n, hW'U, hc, h0⟩ := hU U hUo hKU
  obtain ⟨hW'W, f, hf⟩ := hUh W' hW'U
  haveI := isPathConnected_iff_pathConnectedSpace.1 hW.conn
  haveI := isPathConnected_iff_pathConnectedSpace.1 n.inn.conn
  -- `π₁(S') → π₁(A)` is an isomorphism
  let eA : C(Torus, ↥(W \ interior W')) := ⟨fun x => ⟨e' x, n.mem_e' x⟩, by fun_prop⟩
  have hiso : ∀ s, Function.Bijective (FundamentalGroup.map eA s) := by
    intro s
    have h1 := n.pi_iso H.toLoopInputs hc h0 (eA s)
    have h2 := n.inn.iso s
    have h3 : (FundamentalGroup.map ((c.Pi lam).comp e') s : FundamentalGroup Torus s → _) =
        FundamentalGroup.map ((c.Pi lam).comp (incl n.off)) (eA s) ∘ FundamentalGroup.map eA s := by
      ext g; obtain ⟨γ, rfl⟩ := piClass_surj g; rfl
    rw [h3] at h2
    exact ⟨h2.1.of_comp, (h1.1.of_comp_iff _).1 h2.1 |> fun _ => by
      intro y
      obtain ⟨g, hg⟩ := h2.2 (FundamentalGroup.map ((c.Pi lam).comp (incl n.off)) (eA s) y)
      exact ⟨g, h1.1 hg⟩⟩
  have hWcl := hW.region.isClosed
  have hW'cl := n.inn.region.isClosed
  obtain ⟨y₀, hvk⟩ := vk_torus n.sub n.inn.region n.inn.conn n.conn eA n.inn.bdry.symm
    fun s => (hiso s).2
  -- `θ̂` is injective on `π₁(W)`
  let θW : C(W, S1) := c.thetaHat.comp (inclTop W)
  have hinj : ∀ (y : W) (γ : Path y y), Winds θW γ 0 → piClass γ = 1 := by
    -- first at a base point in `W'`
    have base : ∀ γ : Path (incl hW'W y₀) (incl hW'W y₀), Winds θW γ 0 → piClass γ = 1 := by
      intro γ hγ
      obtain ⟨g, hg⟩ := hvk (piClass γ)
      obtain ⟨δ, rfl⟩ := piClass_surj g
      rw [map_piClass, piClass_eq] at hg
      have h1 : Winds (c.thetaHat.comp (inclTop W')) δ 0 := hγ.homotopic hg.symm
      obtain ⟨ω, hω0, hω⟩ := exists_loop_of_path δ
      -- the loop is contractible in the circle, hence in `W`
      have h2 : ((c.thetaHat.comp (inclTop W')).comp ω).Nullhomotopic := by
        refine nullhomotopic_of_trivial ?_
        rw [← piClass_refl, piClass_eq]
        exact circle_trivial (by
          have := (winds_of_loop hω (φ := c.thetaHat.comp (inclTop W')) (n := 0)).2
            (by exact_mod_cast h1)
          have h3 : HasDegree (ContinuousMap.id S1) ((c.thetaHat.comp (inclTop W')).comp ω) 0 := this
          unfold HasDegree at h3; exact_mod_cast h3)
      have h3 : ((incl hW'W).comp ω).Nullhomotopic := by
        obtain ⟨s, hs⟩ := h2
        refine ⟨f s, ?_⟩
        have h4 := ContinuousMap.Homotopic.comp hf (.refl ω)
        have h5 := ContinuousMap.Homotopic.comp (.refl f) hs
        exact h4.trans h5
      have h4 := loopPath_trivial h3
      have key : ∀ (z : W') (hz : ω 0 = z) (δ : Path z z), (∀ t : I, ω ((t : ℝ) : S1) = δ t) →
          piClass (δ.map (incl hW'W).continuous) = 1 := by
        rintro z rfl δ hδ
        have : δ = loopPath ω := by ext t; exact congrArg Subtype.val (hδ t).symm
        rw [this]; exact h4
      rw [← key y₀ hω0 δ hω]; exact (piClass_eq.2 hg).symm
    intro y γ hγ
    let β : Path (incl hW'W y₀) y := PathConnectedSpace.somePath _ _
    obtain ⟨s, hs⟩ := winds_exists θW β
    have h1 : Winds θW ((β.trans γ).trans β.symm) 0 := by
      have := (hs.trans hγ).trans hs.symm; convert this using 1; ring
    have h2 := base _ h1
    have h3 : piClass ((β.trans γ).trans β.symm) = piClass ((β.trans (Path.refl y)).trans β.symm) := by
      rw [h2, eq_comm, ← piClass_refl, piClass_eq]
      refine Path.Homotopic.Quotient.eq.1 ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
    have h4 : ((Path.Homotopic.Quotient.mk β).trans (.mk γ)).trans
        (Path.Homotopic.Quotient.mk β).symm = ((Path.Homotopic.Quotient.mk β).trans
        (.refl y)).trans (Path.Homotopic.Quotient.mk β).symm := by
      have := h3
      simpa only [piClass, FundamentalGroup.fromPath, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] using this
    change Path.Homotopic.Quotient.mk γ = .refl y
    generalize Path.Homotopic.Quotient.mk β = b at h4
    generalize Path.Homotopic.Quotient.mk γ = q at h4 ⊢
    have h5 := congrArg (fun w => (b.symm.trans w).trans b) h4
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h5
    simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] using h5
  -- `e_*` is not injective on `π₁`
  have heW : ∀ x, (e x : c.X) ∈ W := fun x => hWcl.frontier_subset (hW.bdry ▸ ⟨x, rfl⟩)
  let eW : C(Torus, W) := ⟨fun x => ⟨e x, heW x⟩, by fun_prop⟩
  have heWe : IsEmbedding eW := (eW.continuous.isClosedEmbedding fun x y hxy =>
    hW.embedding.injective (congrArg (fun w : W => (w : c.X)) hxy)).isEmbedding
  obtain ⟨A, B, C, D, hM, -⟩ := exists_matrix ((c.Pi lam).comp e)
  have hdet := hM.det_of_surjective 0 (hW.iso 0).2
  have hni : ¬ Function.Injective (FundamentalGroup.map eW 0) := by
    intro hi
    obtain ⟨-, h2⟩ := hM 0 (torusPath 0 D (-B)) D (-B) (winds_torusPath1 _ _ _)
      (winds_torusPath2 _ _ _)
    have h3 : Winds θW ((torusPath 0 D (-B)).map eW.continuous) 0 := by
      have : B * D + D * -B = 0 := by ring
      rw [this] at h2; exact_mod_cast h2
    have h4 := hinj _ _ h3
    have h5 : piClass (torusPath 0 D (-B)) = 1 := hi (by rw [map_piClass, h4, map_one])
    obtain ⟨h6, h7⟩ := torus_eq_one_iff.1 h5
    have hD : D = 0 := by exact_mod_cast (winds_torusPath1 0 D (-B)).unique h6
    have hB : -B = 0 := by exact_mod_cast (winds_torusPath2 0 D (-B)).unique h7
    have hB' : B = 0 := by omega
    rw [hD, hB'] at hdet; simp at hdet
  obtain ⟨W₁, y, hW₁, hW₁p, ⟨sg, hsg, hsgf⟩, ⟨E⟩, hst⟩ := H.torusCompression c.X c.ori W hW.region
    hW.conn eW 0 heWe hW.bdry.symm hni
  -- `π₁(W)` is abelian and nontrivial, so `π₁(W₁) = 1`
  haveI := isPathConnected_iff_pathConnectedSpace.1 hW₁p
  have hcomm : ∀ g g' : FundamentalGroup W (eW 0), Commute g g' := by
    intro g g'
    have hi : Function.Injective (windZ θW (eW 0)) := by
      rw [injective_iff_map_eq_one]
      intro g hg
      obtain ⟨γ, rfl⟩ := piClass_surj g
      exact hinj _ γ (by exact_mod_cast (windZ_eq_iff (n := 0)).1 hg)
    exact hi (by rw [map_mul, map_mul, mul_comm])
  let z := (Monoid.Coprod.inr (Multiplicative.ofAdd 1) :
    Monoid.Coprod (FundamentalGroup W₁ y) (Multiplicative ℤ))
  have hz1 : z ≠ 1 := by
    intro h
    have := congrArg (Monoid.Coprod.snd : _ →* Multiplicative ℤ) h
    rw [Monoid.Coprod.snd_apply_inr, MonoidHom.map_one, ← ofAdd_zero] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective this)
  have hz : ∀ g, Commute g z := fun g => by
    have := (hcomm (E.symm g) (E.symm z)).map E.toMonoidHom
    simpa using this
  have htriv : ∀ g : FundamentalGroup W₁ y, g = 1 := by
    rcases coprod_center hz hz1 with h | h
    · exact h
    · exact absurd (h (Multiplicative.ofAdd 1)) fun h' =>
        one_ne_zero (Multiplicative.ofAdd.injective h')
  exact hst (H.poincareBall c.X W₁ hW₁ (simplyConnected_of_trivial htriv) ⟨sg, hsg, hsgf⟩)

/-- **End of the proof of Theorem A** in `ℝ³`: if `ℝ³ ∖ K` is 1-ALG along the arc that is closed up, `K` is
locally flat along it. -/
theorem Closing.flat (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) (halg : ∀ z ∈ c.arc, OneALG K z) :
    ∀ z ∈ c.arc, LocallyFlatAt K z := by
  obtain ⟨lam, hl⟩ := H.knotComplementH1 K hK
  obtain ⟨e, W, hW, hU⟩ := c.choices H.toLoopInputs hK ha hl
  obtain ⟨φ⟩ := c.solid_torus H hW hU
  obtain ⟨j, hjc, hji⟩ := solidTorus_embeds
  classical
  -- the embedding `ι : W → ℝ³`
  let f : c.X → E3 := fun x => if hx : x ∈ W then j (φ ⟨x, hx⟩) else 0
  have hf : ∀ x (hx : x ∈ W), f x = j (φ ⟨x, hx⟩) := fun x hx => dif_pos hx
  have hfi : InjOn f W := fun x hx y hy hxy => by
    rw [hf x hx, hf y hy] at hxy
    exact congrArg Subtype.val (φ.injective (hji hxy))
  have hfc : ContinuousOn f W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hjc.comp φ.continuous).congr fun x => (hf x x.2).symm
  have hKW : c.Khat ⊆ W := hW.sub.trans interior_subset
  set J := f '' c.Khat
  have hJ : IsSimpleClosedCurve J := by
    have hc : Continuous (f ∘ c.q) := hfc.comp_continuous c.q.continuous fun s =>
      hKW (c.q_range ▸ ⟨s, rfl⟩)
    refine ⟨f ∘ c.q, (hc.isClosedEmbedding fun s t hst => ?_).isEmbedding, ?_⟩
    · exact c.q_embedding.injective (hfi (hKW (c.q_range ▸ ⟨s, rfl⟩))
        (hKW (c.q_range ▸ ⟨t, rfl⟩)) hst)
    · rw [range_comp, c.q_range]
  -- local charts
  let F : E3 → E3 := fun z => if hz : z ∈ c.O then f (c.P ⟨z, hz⟩) else 0
  have hF : ∀ z (hz : z ∈ c.O), F z = f (c.P ⟨z, hz⟩) := fun z hz => dif_pos hz
  have hloc : ∀ z ∈ c.arc, ∃ Z : Set E3, IsOpen Z ∧ z ∈ Z ∧ IsOpenEmbedding (Z.domRestrict F) ∧
      ∀ y ∈ Z, F y ∈ J ↔ y ∈ K := by
    intro z hz
    have hzO := (c.arc_sub hz).1
    have hzK : c.P ⟨z, hzO⟩ ∈ c.Khat := (c.P_mem _).2 (c.arc_sub hz).2
    obtain ⟨g, hzg, hg⟩ := c.P_lh ⟨z, hzO⟩
    set Z₀ : Set c.O := g.source ∩ c.P ⁻¹' interior W
    have hZ₀ : IsOpen Z₀ := g.open_source.inter (isOpen_interior.preimage c.P.continuous)
    set Z : Set E3 := Subtype.val '' Z₀
    have hZ : IsOpen Z := c.O_open.isOpenMap_subtype_val _ hZ₀
    have hZO : ∀ y ∈ Z, ∃ hy : y ∈ c.O, (⟨y, hy⟩ : c.O) ∈ Z₀ := by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    have hFi : InjOn F Z := by
      intro y hy y' hy' hyy
      obtain ⟨h1, h2⟩ := hZO y hy
      obtain ⟨h1', h2'⟩ := hZO y' hy'
      rw [hF y h1, hF y' h1'] at hyy
      have h3 := hfi (interior_subset h2.2) (interior_subset h2'.2) hyy
      rw [hg] at h3
      exact congrArg Subtype.val (g.injOn h2.1 h2'.1 h3)
    have hFc : ContinuousOn F Z := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun y : Z => f (c.P ⟨y, (hZO y y.2).choose⟩) :=
        hfc.comp_continuous (c.P.continuous.comp (continuous_subtype_val.subtype_mk _))
          fun y => interior_subset (hZO y y.2).choose_spec.2
      exact this.congr fun y => (hF y _).symm
    refine ⟨Z, hZ, ⟨⟨z, hzO⟩, ⟨hzg, hW.sub hzK⟩, rfl⟩, emb_of_open hZ hFc hFi fun A hA hAo =>
      invariance_of_domain hAo (hFc.mono hA) (hFi.mono hA), fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hZO y hy
    rw [hF y h1, ← c.P_mem ⟨y, h1⟩]
    constructor
    · rintro ⟨x, hx, hxy⟩
      rwa [← hfi (hKW hx) (interior_subset h2.2) hxy]
    · exact fun h => ⟨_, h, rfl⟩
  have hJarc : ∀ y ∈ J, ∃ z ∈ c.arc, F z = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [c.Khat_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, hF z z.2⟩
  have hflat : ∀ y ∈ J, LocallyFlatAt J y := by
    refine H.boydWright J hJ fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hJarc y hy
    obtain ⟨Z, hZ, hzZ, hem, hKJ⟩ := hloc z hz
    exact oneALG_transfer hem hZ hKJ hzZ (halg z hz)
  intro z hz
  obtain ⟨Z, hZ, hzZ, hem, hKJ⟩ := hloc z hz
  have hzK := (c.arc_sub hz).2
  exact (flat_transfer hem hZ hKJ hzZ hzK).2 (hflat _ ((hKJ z hzZ).2 hzK))

/-- **Theorem A for knots in `ℝ³`.** -/
theorem flat_of_movable_R3 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {p : E3}
    (hp : p ∈ K) (hm : LocallyMovable K p) : LocallyFlatAt K p := by
  obtain ⟨κ, hκ, rfl⟩ := coord_exists hK hp
  obtain ⟨κ', hκ', p₀, U, F, w, α, β, h⟩ := tracked_motion_exists hκ hm
  have h0 : κ' 0 = κ 0 := by rcases hκ' with rfl | rfl <;> simp
  obtain ⟨r', hr', hcl⟩ := h.closing_exists (scc_compact hK) one_pos
  obtain ⟨δ, hδ, hδd⟩ := h.coord.short_arc (v := 0) (by norm_num) (half_pos hr')
  have hα := h.neg
  have hβ := h.pos
  set v₀ := max α (-(δ / 2))
  set v₁ := min β (δ / 2)
  have hv₀ : v₀ < 0 := max_lt hα (by linarith)
  have hv₁ : 0 < v₁ := lt_min hβ (by linarith)
  have hv₀I : v₀ ∈ Icc α β := ⟨le_max_left _ _, hv₀.le.trans hβ.le⟩
  have hv₁I : v₁ ∈ Icc α β := ⟨hα.le.trans hv₁.le, min_le_left _ _⟩
  obtain ⟨c, hc⟩ := hcl v₀ hv₀I v₁ hv₁I (hv₀.trans hv₁) (hδd v₀ v₁
    (by linarith [le_max_right α (-(δ / 2))]) (by linarith [min_le_right β (δ / 2)]))
  have hvI := h.range_sub hv₀I
  rw [← h0]
  refine c.flat H hK (h.coord.mem ⟨by linarith [hvI.1], by linarith [hvI.2]⟩) ?_ _ ?_
  · rw [hc]; rintro _ ⟨v, hv, rfl⟩
    exact oneALG_of_tracked H.toLoopInputs hK h ⟨hv₀I.1.trans hv.1, hv.2.trans hv₁I.2⟩
  · rw [hc]; exact ⟨0, ⟨hv₀.le, hv₁.le⟩, rfl⟩

end BingProblem
