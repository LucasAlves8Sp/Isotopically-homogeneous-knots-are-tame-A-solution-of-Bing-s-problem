module

public import BingProblem.VKTorus
public import BingProblem.Regions
public import Mathlib.Topology.Subpath
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.GroupTheory.Coset.Defs

/-!
# The covering space of a subgroup

Proved here (no outside theorem): for a path connected 3-manifold `Y` and a subgroup `Λ` of `π₁(Y, y₀)`
there is a path connected covering `p : E → Y` with `p_* π₁(E, m) = Λ`. The points of `E` over `x` are
the classes of paths from `y₀` to `x` modulo `Λ`. -/

public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

section
variable {Y : Type*} [TopologicalSpace Y]

/-- Homotopy classes of paths. -/
abbrev PQ (x y : Y) := Path.Homotopic.Quotient x y

/-- In `B` every two points are joined, and paths in `B` with the same ends are homotopic in `Y`. -/
def SmallSet (B : Set Y) : Prop :=
  IsPathConnected B ∧ ∀ (x y : Y) (p q : Path x y), (∀ t, p t ∈ B) → (∀ t, q t ∈ B) → p.Homotopic q

/-- `γ` on `[0, t]` followed by `γ` on `[t, t']` is homotopic to `γ` on `[0, t']`. -/
theorem mk_subpath_cast {x y : Y} (γ : Path x y) (t t' : I) :
    (Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl)).trans
      (Path.Homotopic.Quotient.mk (γ.subpath t t')) =
    Path.Homotopic.Quotient.mk ((γ.subpath 0 t').cast γ.source.symm rfl) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 ?_
  have h := Path.Homotopic.Quotient.eq.1 ((Path.Homotopic.Quotient.mk_trans _ _).trans
    (Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t t'))
  refine homotopic_congr h (fun s => ?_) fun s => rfl
  rw [Path.trans_apply, Path.trans_apply]; rfl

/-- The covering of a subgroup, for spaces with small open sets. -/
theorem covering_of_subgroup {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    (hloc : ∀ (y : Y), ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧ SmallSet B)
    (hlpc : ∀ (O : Set Y), IsOpen O → ∀ y ∈ O, ∃ N ⊆ O, IsOpen N ∧ y ∈ N ∧ IsPathConnected N)
    (y₀ : Y) (Λ : Subgroup (FundamentalGroup Y y₀)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, Y)) (m : E) (hm : p m = y₀),
      PathConnectedSpace E ∧ IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p hm).range = Λ := by
  classical
  choose B hBo hBm hBs using hloc
  -- the class of the good paths from `y₀` to `x` in the chart `j`
  let c : ∀ j, Path y₀ j := fun j => PathConnectedSpace.somePath _ _
  let s : ∀ j x, Path j x := fun j x =>
    if h : x ∈ B j then ((hBs j).1.joinedIn j (hBm j) x h).somePath else PathConnectedSpace.somePath _ _
  have hs : ∀ j, ∀ x ∈ B j, ∀ t, s j x t ∈ B j := fun j x h t => by
    simp only [s, dif_pos h]; exact ((hBs j).1.joinedIn j (hBm j) x h).somePath_mem t
  let a : ∀ (_ x : Y), PQ y₀ x := fun j x => (Path.Homotopic.Quotient.mk (c j)).trans (.mk (s j x))
  have ha : ∀ j, ∀ x ∈ B j, ∀ x' ∈ B j, ∀ n : Path x x', (∀ t, n t ∈ B j) →
      a j x' = (a j x).trans (.mk n) := by
    intro j x hx x' hx' n hn
    simp only [a, Path.Homotopic.Quotient.trans_assoc]
    congr 1
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 ((hBs j).2 _ _ _ _ (hs j x' hx')
      (trans_mem (hs j x hx) hn))
  -- the fibre
  let F := FundamentalGroup Y y₀ ⧸ Λ
  letI : TopologicalSpace F := ⊥
  haveI : DiscreteTopology F := ⟨rfl⟩
  let mk : FundamentalGroup Y y₀ → F := fun u => QuotientGroup.mk u
  let g : ∀ (_ _ x : Y), FundamentalGroup Y y₀ := fun i j x => (a i x).trans (a j x).symm
  have hgmul : ∀ i j k x, g j k x * g i j x = g i k x := fun i j k x => by
    change ((a i x).trans (a j x).symm).trans ((a j x).trans (a k x).symm) = (a i x).trans (a k x).symm
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (a j x).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hgone : ∀ i x, g i i x = 1 := fun i x => Path.Homotopic.Quotient.trans_symm _
  have hgloc : ∀ i j, ∀ x ∈ B i ∩ B j, ∀ x' ∈ B i ∩ B j, ∀ n : Path x x', (∀ t, n t ∈ B i ∩ B j) →
      g i j x' = g i j x := by
    intro i j x hx x' hx' n hn
    change (a i x').trans (a j x').symm = (a i x).trans (a j x).symm
    rw [ha i x hx.1 x' hx'.1 n fun t => (hn t).1, ha j x hx.2 x' hx'.2 n fun t => (hn t).2]
    generalize Path.Homotopic.Quotient.mk n = n
    have : ((a j x).trans n).symm = n.symm.trans (a j x).symm := by
      induction n using Quotient.inductionOn; generalize a j x = u
      induction u using Quotient.inductionOn; exact congrArg _ (Path.trans_symm _ _)
    rw [this, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc n,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  let Z : FiberBundleCore Y Y F :=
    { baseSet := B
      isOpen_baseSet := hBo
      indexAt := id
      mem_baseSet_at := hBm
      coordChange := fun i j x v => g i j x • v
      coordChange_self := fun i x _ v => by simp only [hgone, one_smul]
      continuousOn_coordChange := fun i j => by
        rintro ⟨x, v⟩ ⟨hx, -⟩
        obtain ⟨N, hNs, hNo, hxN, hNp⟩ := hlpc _ ((hBo i).inter (hBo j)) x hx
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : (fun p : Y × F => g i j p.1 • p.2) =ᶠ[𝓝 (x, v)] fun p => g i j x • p.2 := by
          filter_upwards [(hNo.preimage continuous_fst).mem_nhds
            (show (x, v) ∈ Prod.fst ⁻¹' N from hxN)] with p hp
          obtain ⟨n, hn⟩ := hNp.joinedIn x hxN p.1 hp
          rw [hgloc i j x hx p.1 (hNs hp) n fun t => hNs (hn t)]
        exact (((continuous_of_discreteTopology (f := fun v : F => g i j x • v)).comp
          continuous_snd).continuousAt).congr h1.symm
      coordChange_comp := fun i j k x _ v => by rw [← mul_smul, hgmul] }
  let p : C(Z.TotalSpace, Y) := ⟨Z.proj, Z.continuous_proj⟩
  have hcov : IsCoveringMap p :=
    IsCoveringMap.mk Z.proj (fun _ => F) (fun x => Z.localTrivAt x) fun x => Z.mem_localTrivAt_baseSet x
  -- the point given by a path class
  let pt : ∀ x : Y, PQ y₀ x → Z.TotalSpace := fun x q => ⟨x, mk (q.trans (a x x).symm)⟩
  have hpt : ∀ (x : Y) (q q' : PQ y₀ x), pt x q = pt x q' ↔
      (q'.trans q.symm : FundamentalGroup Y y₀) ∈ Λ := by
    intro x q q'
    have h1 : pt x q = pt x q' ↔ (mk (q.trans (a x x).symm : FundamentalGroup Y y₀) : F) =
        mk (q'.trans (a x x).symm : FundamentalGroup Y y₀) := by
      constructor
      · intro h; exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2
      · intro h; exact congrArg (Bundle.TotalSpace.mk x) h
    rw [h1]; refine QuotientGroup.eq.trans ?_
    have h2 : ((show FundamentalGroup Y y₀ from q.trans (a x x).symm)⁻¹ *
        (show FundamentalGroup Y y₀ from q'.trans (a x x).symm)) = q'.trans q.symm := by
      change (q'.trans (a x x).symm).trans (q.trans (a x x).symm).symm = _
      have : (q.trans (a x x).symm).symm = (a x x).trans q.symm := by
        generalize a x x = u
        induction u using Quotient.inductionOn; induction q using Quotient.inductionOn
        refine Quotient.sound ?_
        rw [Path.trans_symm, Path.symm_symm]
      rw [this, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (a x x).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact iff_of_eq (congrArg (· ∈ Λ) h2)
  have hptsurj : ∀ e : Z.TotalSpace, ∃ q, pt e.proj q = e := by
    rintro ⟨x, v⟩
    induction v using QuotientGroup.induction_on with | H u =>
    refine ⟨(show PQ y₀ y₀ from u).trans (a x x), ?_⟩
    change (⟨x, _⟩ : Z.TotalSpace) = ⟨x, _⟩
    congr 2
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  -- the canonical lift of a path from `y₀`
  let q : ∀ {x : Y} (γ : Path y₀ x) (t : I), PQ y₀ (γ t) := fun γ t =>
    .mk ((γ.subpath 0 t).cast γ.source.symm rfl)
  have hlift : ∀ {x : Y} (γ : Path y₀ x), Continuous fun t : I => pt (γ t) (q γ t) := by
    intro x γ
    rw [continuous_iff_continuousAt]
    intro t₀
    refine (FiberBundle.continuousAt_totalSpace F _).2 ⟨γ.continuous.continuousAt, ?_⟩
    change ContinuousAt (fun t => (Z.localTriv (γ t₀) (pt (γ t) (q γ t))).2) t₀
    simp only [FiberBundleCore.localTriv_apply]
    change ContinuousAt (fun t => (g (γ t) (γ t₀) (γ t) •
      (mk ((q γ t).trans (a (γ t) (γ t)).symm : FundamentalGroup Y y₀) : F))) t₀
    have h1 : ∀ t, (g (γ t) (γ t₀) (γ t) •
        (mk ((q γ t).trans (a (γ t) (γ t)).symm : FundamentalGroup Y y₀) : F)) =
        mk ((q γ t).trans (a (γ t₀) (γ t)).symm : FundamentalGroup Y y₀) := by
      intro t
      refine congrArg mk ?_
      change ((q γ t).trans (a (γ t) (γ t)).symm).trans ((a (γ t) (γ t)).trans (a (γ t₀) (γ t)).symm) = _
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        (a (γ t) (γ t)).symm, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    simp only [h1]
    -- locally constant
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
      (((hBo (γ t₀)).preimage γ.continuous).mem_nhds (hBm (γ t₀)))
    refine continuousAt_const.congr (f := fun _ =>
      mk ((q γ t₀).trans (a (γ t₀) (γ t₀)).symm : FundamentalGroup Y y₀)) ?_
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    congr 1
    have h2 : ∀ r, γ.subpath t₀ t r ∈ B (γ t₀) := fun r => by
      have : γ.subpath t₀ t r ∈ range (γ.subpath t₀ t) := ⟨r, rfl⟩
      rw [Path.range_subpath] at this
      obtain ⟨u, hu, hur⟩ := this
      rw [← hur]
      refine hεB ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
      refine lt_of_le_of_lt ?_ ht
      have h3 : (u : ℝ) ∈ uIcc (t₀ : ℝ) t := by
        rcases le_total t₀ t with h | h
        · rw [uIcc_of_le h] at hu; rw [uIcc_of_le (by exact_mod_cast h)]; exact ⟨hu.1, hu.2⟩
        · rw [uIcc_of_ge h] at hu; rw [uIcc_of_ge (by exact_mod_cast h)]; exact ⟨hu.1, hu.2⟩
      exact abs_sub_left_of_mem_uIcc h3
    have h4 : q γ t = (q γ t₀).trans (.mk (γ.subpath t₀ t)) := (mk_subpath_cast γ t₀ t).symm
    rw [h4, ha (γ t₀) (γ t₀) (hBm _) (γ t) (by simpa using h2 1) _ h2]
    generalize Path.Homotopic.Quotient.mk (γ.subpath t₀ t) = n
    generalize q γ t₀ = q₀
    generalize a (γ t₀) (γ t₀) = u
    have h5 : (u.trans n).symm = n.symm.trans u.symm := by
      induction n using Quotient.inductionOn
      induction u using Quotient.inductionOn; exact congrArg _ (Path.trans_symm _ _)
    rw [h5, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc n,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  let m : Z.TotalSpace := pt y₀ (.refl y₀)
  -- the lift as a path
  have hL : ∀ {x : Y} (γ : Path y₀ x), ∃ L : Path m (pt x (.mk γ)), ∀ t, p (L t) = γ t := by
    intro x γ
    refine ⟨{ toFun := fun t => pt (γ t) (q γ t), continuous_toFun := hlift γ,
              source' := ?_, target' := ?_ }, fun t => rfl⟩
    · have key : ∀ (z : Y) (hz : y₀ = z) (δ : Path y₀ z), (∀ t, δ t = y₀) →
          pt z (.mk δ) = pt y₀ (.refl y₀) := by
        rintro z rfl δ hδ
        have : δ = Path.refl y₀ := Path.ext (funext hδ)
        rw [this]; rfl
      refine key _ γ.source.symm _ fun t => ?_
      change (γ.subpath 0 0) t = y₀
      rw [Path.subpath_self]; exact γ.source
    · have key : ∀ (z : Y) (hz : z = x) (δ : Path y₀ z), (∀ t, δ t = γ t) →
          pt z (.mk δ) = pt x (.mk γ) := by
        rintro z rfl δ hδ
        have : δ = γ := Path.ext (funext hδ)
        rw [this]
      refine key _ γ.target _ fun t => ?_
      change (γ.subpath 0 1) t = γ t
      rw [Path.subpath_zero_one]; rfl
  refine ⟨Z.TotalSpace, inferInstance, p, m, rfl, ?_, hcov, ?_⟩
  · -- path connected
    have : ∀ e : Z.TotalSpace, Joined m e := by
      intro e
      obtain ⟨u, hu⟩ := hptsurj e
      induction u using Quotient.inductionOn with | _ γ =>
      obtain ⟨L, -⟩ := hL γ
      exact ⟨L.cast rfl hu.symm⟩
    exact ⟨⟨m⟩, fun e e' => (this e).symm.trans (this e')⟩
  · ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨δ, rfl⟩ := piClass_surj v
      let γ : Path y₀ y₀ := δ.map p.continuous
      obtain ⟨L, hL⟩ := hL γ
      have h1 : (L : I → Z.TotalSpace) = δ := by
        refine hcov.eq_of_comp_eq L.continuous δ.continuous ?_ 0 (by rw [L.source, δ.source])
        ext t; exact hL t
      have h2 : pt y₀ (.mk γ) = m := by
        have := congrFun h1 1; rwa [L.target, δ.target] at this
      have h3 := (hpt _ _ _).1 h2.symm
      have h4 : (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl y₀).symm =
          Path.Homotopic.Quotient.mk γ := by
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      rw [h4] at h3
      have h5 : (FundamentalGroup.mapOfEq p rfl) (piClass δ) = piClass γ :=
        FundamentalGroup.mapOfEq_apply p rfl _
      exact h5 ▸ h3
    · intro hu
      obtain ⟨γ, rfl⟩ := piClass_surj u
      obtain ⟨L, hL⟩ := hL γ
      have h2 : pt y₀ (.mk γ) = m := by
        refine ((hpt _ _ _).2 ?_).symm
        have h4 : (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl y₀).symm =
            Path.Homotopic.Quotient.mk γ := by
          rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
            Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
        rw [h4]; exact hu
      refine ⟨piClass (L.cast rfl h2.symm), ?_⟩
      refine (FundamentalGroup.mapOfEq_apply p rfl _).trans ?_
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk γ
      congr 1
      ext t; exact hL t

end

/-- Hatcher, Prop. 1.36, for 3-manifolds. -/
theorem coveringOfSubgroup (Y : Type) [TopologicalSpace Y] [Manifold3 Y] [PathConnectedSpace Y]
    (y : Y) (Λ : Subgroup (FundamentalGroup Y y)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, Y)) (m : E) (hm : p m = y),
      PathConnectedSpace E ∧ IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p hm).range = Λ := by
  refine covering_of_subgroup (fun y => ?_) (fun O hO y hy => ?_) y Λ
  · obtain ⟨e, he⟩ := Manifold3.exists_chart y
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target (e y) (e.map_source he)
    set D := Metric.ball (e y) r
    have hDc : Convex ℝ D := convex_ball _ _
    have hB : e.symm '' D = e.source ∩ e ⁻¹' D := by
      rw [e.symm_image_eq_source_inter_preimage hrt]
    refine ⟨e.symm '' D, ?_, ⟨e y, Metric.mem_ball_self hr, e.left_inv he⟩, ?_, ?_⟩
    · exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hrt
    · exact (hDc.isPathConnected ⟨_, Metric.mem_ball_self hr⟩).image' (e.symm.continuousOn.mono hrt)
    · intro x z p q hp hq
      rw [hB] at hp hq
      let H : ℝ × I → E3 := fun u => (1 - u.1) • e (p u.2) + u.1 • e (q u.2)
      have hpc : Continuous fun t => e (p t) :=
        e.continuousOn.comp_continuous p.continuous fun t => (hp t).1
      have hqc : Continuous fun t => e (q t) :=
        e.continuousOn.comp_continuous q.continuous fun t => (hq t).1
      have hH : ∀ (s t : I), H (s, t) ∈ e.target := fun s t => hrt
        (hDc (hp t).2 (hq t).2 (by linarith [s.2.2]) s.2.1 (by ring))
      refine ⟨{ toFun := fun u => e.symm (H (u.1, u.2)), continuous_toFun := ?_,
                map_zero_left := fun t => ?_, map_one_left := fun t => ?_, prop' := ?_ }⟩
      · exact e.continuousOn_symm.comp_continuous (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).smul (hpc.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hqc.comp continuous_snd)))
          fun u => hH u.1 u.2
      · simp only [H, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact e.left_inv (hp t).1
      · simp only [H, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
        exact e.left_inv (hq t).1
      · intro s t ht
        have h1 : p t = q t := by rcases ht with rfl | rfl <;> simp
        change e.symm (H (s, t)) = p t
        have h2 : H (s, t) = e (p t) := by simp only [H, h1]; module
        rw [h2]; exact e.left_inv (hp t).1
  · obtain ⟨N, h1, h2, h3, h4⟩ := exists_pathConn_nhds hO hy
    exact ⟨N, h3, h1, h2, h4⟩

end BingProblem
