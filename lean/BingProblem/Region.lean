module

public import BingProblem.Central
public import BingProblem.Free
public import BingProblem.FiniteGen
public import Mathlib.Topology.TietzeExtension
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.GroupTheory.Schreier

/-!
# Section 7: the region between two tori
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Connectedness of `W ∖ int W'` -/

theorem region_diff_connected {X : Type*} [TopologicalSpace X] [Manifold3 X] {W W' : Set X}
    (hW : IsRegion W) (hWp : IsPathConnected W) (hW' : IsRegion W') (hs : W' ⊆ interior W)
    (hS : IsPathConnected (frontier W)) (hS' : IsPreconnected (frontier W')) :
    IsPathConnected (W \ interior W') := by
  obtain ⟨hA, hAf⟩ := hW.diff hW' hs
  set A := W \ interior W'
  have hWcl := hW.isClosed
  have hW'cl := hW'.isClosed
  have hAcl := hA.isClosed
  have hSA : frontier W ⊆ A := fun x hx => hAcl.frontier_subset (hAf ▸ Or.inl hx)
  have hSA' : frontier W' ⊆ A := fun x hx => hAcl.frontier_subset (hAf ▸ Or.inr hx)
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  refine ⟨s₀, hSA hs₀, fun {x₁} hx₁ => ?_⟩
  by_contra hn
  choose! U hU1 hU2 hU3 using fun z (hz : z ∈ A) => hA.local_joined hz isOpen_univ (mem_univ z)
  simp only [inter_univ] at hU3
  set D := {x ∈ A | ¬ JoinedIn A s₀ x}
  have hSD : ∀ x ∈ frontier W, x ∉ D := fun x hx hxD =>
    hxD.2 ((hS.joinedIn s₀ hs₀ x hx).mono hSA)
  have hDloc : ∀ x ∈ D, ∀ y ∈ U x ∩ A, y ∈ D := fun x hx y hy =>
    ⟨hy.2, fun h => hx.2 (h.trans (hU3 x hx.1 y hy).symm)⟩
  have hDcl : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxA : x ∈ A
    · have hxj : JoinedIn A s₀ x := by by_contra h; exact hx ⟨hxA, h⟩
      refine mem_of_superset ((hU1 x hxA).mem_nhds (hU2 x hxA)) fun y hy hyD => ?_
      exact hyD.2 (hxj.trans (hU3 x hxA y ⟨hy, hyD.1⟩))
    · exact mem_of_superset (hAcl.isOpen_compl.mem_nhds hxA) fun y hy hyD => hy hyD.1
  have hDint : ∀ x ∈ D, x ∈ interior W := fun x hx =>
    hW.mem_interior.2 ⟨hx.1.1, fun h => hSD x h hx⟩
  -- `S'` lies in `D` or misses it
  have hdich : frontier W' ⊆ D ∨ Disjoint (frontier W') D := by
    by_cases h : (frontier W' ∩ D).Nonempty
    · left
      obtain ⟨z, hz, hzD⟩ := h
      have hUo : IsOpen (⋃ x ∈ D, U x) := isOpen_biUnion fun x hx => hU1 x hx.1
      refine fun y hy => ?_
      by_contra hyD
      obtain ⟨w, hw, hw1, hw2⟩ := hS' (⋃ x ∈ D, U x) Dᶜ hUo hDcl.isOpen_compl
        (fun x hx => by
          by_cases hxD : x ∈ D
          · exact Or.inl (mem_biUnion hxD (hU2 x hxD.1))
          · exact Or.inr hxD) ⟨z, hz, mem_biUnion hzD (hU2 z hzD.1)⟩ ⟨y, hy, hyD⟩
      obtain ⟨x, hx, hxw⟩ := mem_iUnion₂.1 hw1
      exact hw2 (hDloc x hx w ⟨hxw, hSA' hw⟩)
    · right; exact Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
  have hfin : ∀ E : Set X, IsClopen E → x₁ ∈ E → s₀ ∉ E → False := fun E hE h1 h2 =>
    h2 (hWp.isConnected.isPreconnected.subset_isClopen hE ⟨x₁, hx₁.1, h1⟩
      (hWcl.frontier_subset hs₀))
  have hs₀D : s₀ ∉ D := hSD s₀ hs₀
  have hs₀W' : s₀ ∉ W' := fun h => by
    have := hs h
    rw [hWcl.frontier_eq] at hs₀; exact hs₀.2 this
  rcases hdich with h | h
  · refine hfin (D ∪ W') ⟨hDcl.union hW'cl, ?_⟩ (Or.inl ⟨hx₁, hn⟩) fun h' => h'.elim hs₀D hs₀W'
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxi : x ∈ interior W'
    · exact mem_of_superset (isOpen_interior.mem_nhds hxi) fun y hy => Or.inr (interior_subset hy)
    · have hxD : x ∈ D := hx.elim id fun hx' => h (by
        rw [hW'cl.frontier_eq]; exact ⟨hx', hxi⟩)
      refine mem_of_superset (((hU1 x hxD.1).inter isOpen_interior).mem_nhds
        ⟨hU2 x hxD.1, hDint x hxD⟩) fun y hy => ?_
      by_cases hyi : y ∈ interior W'
      · exact Or.inr (interior_subset hyi)
      · exact Or.inl (hDloc x hxD y ⟨hy.1, interior_subset hy.2, hyi⟩)
  · refine hfin D ⟨hDcl, ?_⟩ ⟨hx₁, hn⟩ hs₀D
    rw [isOpen_iff_mem_nhds]
    intro x hxD
    have hxW' : x ∉ W' := fun hx' => Set.disjoint_left.1 h (by
      rw [hW'cl.frontier_eq]; exact ⟨hx', hxD.1.2⟩) hxD
    refine mem_of_superset ((((hU1 x hxD.1).inter isOpen_interior).inter
      hW'cl.isOpen_compl).mem_nhds ⟨⟨hU2 x hxD.1, hDint x hxD⟩, hxW'⟩) fun y hy => ?_
    exact hDloc x hxD y ⟨hy.1.1, interior_subset hy.1.2, fun h => hy.2 (interior_subset h)⟩

/-! ### Step 1: the retraction -/

namespace Closing
variable {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)}

theorem IsTorusNbhd.embedding {c : Closing K a r} {e : C(Torus, ↥(c.Khatᶜ))} {W : Set c.X}
    (h : c.IsTorusNbhd lam e W) : IsEmbedding fun x => (e x : c.X) := by
  obtain ⟨cc, hcc, hcce⟩ := h.collar
  have hinj : Function.Injective fun x => (e x : c.X) := fun x y hxy => by
    simp only [← hcce] at hxy; exact congrArg Prod.fst (hcc.injective hxy)
  exact ((by fun_prop : Continuous fun x => (e x : c.X)).isClosedEmbedding hinj).isEmbedding

/-- The normal form of `Π ∘ e`. -/
theorem IsTorusNbhd.normal {c : Closing K a r} {e : C(Torus, ↥(c.Khatᶜ))} {W : Set c.X}
    (h : c.IsTorusNbhd lam e W) : ∃ (g : C(Torus, ℝ × ℝ)) (L N : C(Torus, Torus)),
      (∀ x, (c.Pi lam) (e x) = L x + (((g x).1 : S1), ((g x).2 : S1))) ∧ ∀ x, N (L x) = x ∧
        L (N x) = x := by
  obtain ⟨A, B, C, D, h1, ⟨g, hg⟩, -⟩ := exists_matrix ((c.Pi lam).comp e)
  obtain ⟨N, hN1, hN2⟩ := linT_inverse (h1.det_of_surjective 0 (h.iso 0).2)
  exact ⟨g, linT A B C D, N, hg, fun x => ⟨hN1 x, hN2 x⟩⟩

/-- The pair of nested tori of §7.1. -/
structure Nested (lam : C(↥(Kᶜ), S1)) (e e' : C(Torus, ↥(c.Khatᶜ))) (W W' : Set c.X) : Prop where
  out : c.IsTorusNbhd lam e W
  inn : c.IsTorusNbhd lam e' W'
  sub : W' ⊆ interior W

namespace Nested
variable {c} {e e' : C(Torus, ↥(c.Khatᶜ))} {W W' : Set c.X} (n : c.Nested lam e e' W W')
include n

theorem off : W \ interior W' ⊆ c.Khatᶜ := fun _ hx h => hx.2 (n.inn.sub h)

theorem region : IsRegion (W \ interior W') := (n.out.region.diff n.inn.region n.sub).1

theorem bdry : frontier (W \ interior W') =
    (range fun x => (e x : c.X)) ∪ range fun x => (e' x : c.X) := by
  rw [(n.out.region.diff n.inn.region n.sub).2, n.out.bdry, n.inn.bdry]

theorem conn : IsPathConnected (W \ interior W') := by
  refine region_diff_connected n.out.region n.out.conn n.inn.region n.sub ?_ ?_
  · rw [n.out.bdry]; exact isPathConnected_range (by fun_prop)
  · rw [n.inn.bdry]; exact (isPathConnected_range (by fun_prop)).isConnected.isPreconnected

theorem mem_e (x : Torus) : (e x : c.X) ∈ W \ interior W' :=
  n.region.isClosed.frontier_subset (n.bdry ▸ Or.inl ⟨x, rfl⟩)

theorem mem_e' (x : Torus) : (e' x : c.X) ∈ W \ interior W' :=
  n.region.isClosed.frontier_subset (n.bdry ▸ Or.inr ⟨x, rfl⟩)

theorem disj : Disjoint (range fun x => (e x : c.X)) (range fun x => (e' x : c.X)) := by
  rw [Set.disjoint_left]
  rintro z hz hz'
  rw [← n.out.bdry, n.out.region.isClosed.frontier_eq] at hz
  rw [← n.inn.bdry] at hz'
  exact hz.2 (n.sub (n.inn.region.isClosed.frontier_subset hz'))

theorem toral : ToralBoundary (W \ interior W') := by
  let e₁ : C(Torus, c.X) := (inclTop _).comp e
  let e₂ : C(Torus, c.X) := (inclTop _).comp e'
  refine ⟨1, ![e₁, e₂], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact n.out.embedding
    · exact n.inn.embedding
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact n.disj
    · exact n.disj.symm
    · exact absurd rfl hij
  · rw [n.bdry]; ext x
    rw [mem_iUnion, Fin.exists_fin_two]; rfl

/-- **Step 1 of Prop. 7.1**: `A` is a retract of `X ∖ K̂`, by a retraction that does not change the
winding numbers of `θ`. -/
theorem retraction : ∃ g : C(↥(c.Khatᶜ), ↥(W \ interior W')),
    (∀ x : ↥(W \ interior W'), g (incl n.off x) = x) ∧
    ∀ (x : ↥(c.Khatᶜ)) (γ : Path x x) (t : ℝ), Winds c.theta γ t →
      Winds (c.theta.comp (incl n.off)) (γ.map g.continuous) t := by
  set A := W \ interior W'
  obtain ⟨g₁, L₁, N₁, hL₁, hN₁⟩ := n.out.normal
  obtain ⟨g₂, L₂, N₂, hL₂, hN₂⟩ := n.inn.normal
  haveI : Manifold3 ↥(c.Khatᶜ) := Manifold3.of_isOpen c.Khat_compact.isClosed.isOpen_compl
  -- `G` extends `g₁ ∘ e⁻¹` and `g₂ ∘ e'⁻¹`
  have hcl : IsClosedEmbedding (Sum.elim e e') := by
    refine (e.continuous.sumElim e'.continuous).isClosedEmbedding ?_
    rintro (x | x) (y | y) hxy
    · exact congrArg _ (n.out.embedding.injective (congrArg Subtype.val hxy))
    · exact (Set.disjoint_left.1 n.disj ⟨x, congrArg Subtype.val hxy⟩ ⟨y, rfl⟩).elim
    · exact (Set.disjoint_left.1 n.disj ⟨y, (congrArg Subtype.val hxy).symm⟩ ⟨x, rfl⟩).elim
    · exact congrArg _ (n.inn.embedding.injective (congrArg Subtype.val hxy))
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension hcl
    (⟨Sum.elim g₁ g₂, g₁.continuous.sumElim g₂.continuous⟩ : C(Torus ⊕ Torus, ℝ × ℝ))
  have hG₁ : ∀ x, G (e x) = g₁ x := fun x => congrArg (fun k => k (Sum.inl x)) hG
  have hG₂ : ∀ x, G (e' x) = g₂ x := fun x => congrArg (fun k => k (Sum.inr x)) hG
  have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
  let Pp : C(↥(c.Khatᶜ), Torus) :=
    ⟨fun x => c.Pi lam x - (((G x).1 : S1), ((G x).2 : S1)), by fun_prop⟩
  have hPc₁ : ∀ x, Pp (e x) = L₁ x := fun x => by
    change c.Pi lam (e x) - _ = _; rw [hG₁, hL₁, add_sub_cancel_right]
  have hPc₂ : ∀ x, Pp (e' x) = L₂ x := fun x => by
    change c.Pi lam (e' x) - _ = _; rw [hG₂, hL₂, add_sub_cancel_right]
  classical
  let k : ↥(c.Khatᶜ) → ↥(c.Khatᶜ) := fun x =>
    if (x : c.X) ∈ A then x else if (x : c.X) ∈ W' then e' (N₂ (Pp x)) else e (N₁ (Pp x))
  have hWcl := n.out.region.isClosed
  have hW'cl := n.inn.region.isClosed
  have hk₀ : ∀ x : ↥(c.Khatᶜ), (x : c.X) ∈ A → k x = x := fun x hx => if_pos hx
  have hk₁ : ∀ x : ↥(c.Khatᶜ), (x : c.X) ∉ interior W → k x = e (N₁ (Pp x)) := by
    intro x hx
    by_cases hxA : (x : c.X) ∈ A
    · rw [hk₀ x hxA]
      have : (x : c.X) ∈ frontier W := by rw [hWcl.frontier_eq]; exact ⟨hxA.1, hx⟩
      rw [n.out.bdry] at this
      obtain ⟨y, hy⟩ := this
      have hy' : e y = x := Subtype.ext hy
      rw [← hy', hPc₁, (hN₁ y).1]
    · have hxW' : (x : c.X) ∉ W' := fun h => hx (n.sub h)
      simp only [k]; rw [if_neg hxA, if_neg hxW']
  have hk₂ : ∀ x : ↥(c.Khatᶜ), (x : c.X) ∈ W' → k x = e' (N₂ (Pp x)) := by
    intro x hx
    by_cases hxA : (x : c.X) ∈ A
    · rw [hk₀ x hxA]
      have : (x : c.X) ∈ frontier W' := by rw [hW'cl.frontier_eq]; exact ⟨hx, hxA.2⟩
      rw [n.inn.bdry] at this
      obtain ⟨y, hy⟩ := this
      have hy' : e' y = x := Subtype.ext hy
      rw [← hy', hPc₂, (hN₂ y).1]
    · simp only [k]; rw [if_neg hxA, if_pos hx]
  have hcover : ∀ x : ↥(c.Khatᶜ), (x : c.X) ∈ A ∨ (x : c.X) ∉ interior W ∨ (x : c.X) ∈ W' := by
    intro x
    by_cases h1 : (x : c.X) ∈ interior W
    · by_cases h2 : (x : c.X) ∈ W'
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨interior_subset h1, fun h => h2 (interior_subset h)⟩
    · exact Or.inr (Or.inl h1)
  have hkc : Continuous k := by
    rw [← continuousOn_univ]
    have c1 : IsClosed {x : ↥(c.Khatᶜ) | (x : c.X) ∈ A} :=
      n.region.isClosed.preimage continuous_subtype_val
    have c2 : IsClosed {x : ↥(c.Khatᶜ) | (x : c.X) ∉ interior W} :=
      (isOpen_interior.preimage continuous_subtype_val).isClosed_compl
    have c3 : IsClosed {x : ↥(c.Khatᶜ) | (x : c.X) ∈ W'} :=
      hW'cl.preimage continuous_subtype_val
    have e0 : (univ : Set ↥(c.Khatᶜ)) = ({x : ↥(c.Khatᶜ) | (x : c.X) ∈ A} ∪
        {x : ↥(c.Khatᶜ) | (x : c.X) ∉ interior W}) ∪ {x : ↥(c.Khatᶜ) | (x : c.X) ∈ W'} := by
      ext x; simpa [or_assoc] using hcover x
    rw [e0]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ c1 c2) ?_
      (c1.union c2) c3
    · exact continuousOn_id.congr fun x hx => hk₀ x hx
    · exact (by fun_prop : Continuous fun x => e (N₁ (Pp x))).continuousOn.congr
        fun x hx => hk₁ x hx
    · exact (by fun_prop : Continuous fun x => e' (N₂ (Pp x))).continuousOn.congr
        fun x hx => hk₂ x hx
  have hkA : ∀ x, (k x : c.X) ∈ A := by
    intro x
    rcases hcover x with h | h | h
    · rw [hk₀ x h]; exact h
    · rw [hk₁ x h]; exact n.mem_e _
    · rw [hk₂ x h]; exact n.mem_e' _
  have hPck : ∀ x, Pp (k x) = Pp x := by
    intro x
    rcases hcover x with h | h | h
    · rw [hk₀ x h]
    · rw [hk₁ x h, hPc₁, (hN₁ _).2]
    · rw [hk₂ x h, hPc₂, (hN₂ _).2]
  refine ⟨⟨fun x => ⟨k x, hkA x⟩, by fun_prop⟩, fun x => Subtype.ext ?_, fun x γ t ht => ?_⟩
  · change (k (incl n.off x) : c.X) = x
    rw [hk₀ _ x.2]; rfl
  · -- compare `θ` with the second coordinate of `Pp`
    let G₂ : C(↥(c.Khatᶜ), ℝ) := ⟨fun x => (G x).2, by fun_prop⟩
    let ψ : C(↥(c.Khatᶜ), S1) := pr2.comp Pp
    have hψ : ∀ y, ψ y = c.theta y - ((G₂ y : ℝ) : S1) := fun y => rfl
    have hsub : ∀ {y : ↥(c.Khatᶜ)} {δ : Path y y} {s : ℝ}, Winds c.theta δ s ↔ Winds ψ δ s := by
      intro y δ s
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨⟨fun t => g t - G₂ (δ t), by fun_prop⟩, fun t => ?_, ?_⟩
        · change ((g t - G₂ (δ t) : ℝ) : S1) = _
          rw [AddCircle.coe_sub, hg, hψ]
        · change g 1 - G₂ (δ 1) - (g 0 - G₂ (δ 0)) = _
          rw [δ.source, δ.target]; ring
      · rintro ⟨g, hg, rfl⟩
        refine ⟨⟨fun t => g t + G₂ (δ t), by fun_prop⟩, fun t => ?_, ?_⟩
        · change ((g t + G₂ (δ t) : ℝ) : S1) = _
          rw [AddCircle.coe_add, hg, hψ, sub_add_cancel]
        · change g 1 + G₂ (δ 1) - (g 0 + G₂ (δ 0)) = _
          rw [δ.source, δ.target]; ring
    have h1 := hsub.1 ht
    have h2 : Winds ψ (γ.map hkc) t := by
      obtain ⟨g, hg, h3⟩ := h1
      exact ⟨g, fun s => (hg s).trans (congrArg Prod.snd (hPck (γ s))).symm, h3⟩
    exact hsub.2 h2

/-- Loops of `A` with prescribed winding numbers. -/
theorem exists_winds (x : ↥(W \ interior W')) (p q : ℤ) : ∃ γ : Path x x,
    Winds ((c.ell lam).comp (incl n.off)) γ p ∧ Winds (c.theta.comp (incl n.off)) γ q := by
  haveI : PathConnectedSpace ↥(W \ interior W') := isPathConnected_iff_pathConnectedSpace.1 n.conn
  let eA : C(Torus, ↥(W \ interior W')) := ⟨fun y => ⟨e y, n.mem_e y⟩, by fun_prop⟩
  have hPc : (c.Pi lam).comp e = ((c.Pi lam).comp (incl n.off)).comp eA := rfl
  obtain ⟨g, hg⟩ := (n.out.iso 0).2 (piClass (torusPath _ p q))
  obtain ⟨δ, rfl⟩ := piClass_surj g
  rw [map_piClass, piClass_eq] at hg
  have h1 := (winds_torusPath1 _ p q).homotopic hg.symm
  have h2 := (winds_torusPath2 _ p q).homotopic hg.symm
  let β : Path x (eA 0) := PathConnectedSpace.somePath _ _
  let δ' : Path (eA 0) (eA 0) := δ.map eA.continuous
  have h1' : Winds ((c.ell lam).comp (incl n.off)) δ' p := h1
  have h2' : Winds (c.theta.comp (incl n.off)) δ' q := h2
  obtain ⟨s, hs⟩ := winds_exists ((c.ell lam).comp (incl n.off)) β
  obtain ⟨s', hs'⟩ := winds_exists (c.theta.comp (incl n.off)) β
  refine ⟨(β.trans δ').trans β.symm, ?_, ?_⟩
  · have := (hs.trans h1').trans hs.symm; convert this using 1; ring
  · have := (hs'.trans h2').trans hs'.symm; convert this using 1; ring

/-- **Step 2 of Prop. 7.1**: a central element `ξ` with `θ(ξ) = 1`. -/
theorem central {N₀ Ns : Set c.X} {hs : Ns ⊆ interior N₀}
    (hc : ∀ x : ↥(Ns \ c.Khat), ∃ (Λ : Subgroup (FundamentalGroup ↥(interior N₀ \ c.Khat)
          (incl (diff_subset_diff_left hs) x)))
        (ζ : Path (incl (diff_subset_diff_left hs) x) (incl (diff_subset_diff_left hs) x)),
        (FundamentalGroup.map (incl (diff_subset_diff_left hs)) x).range ≤ Λ ∧ piClass ζ ∈ Λ ∧
        (∀ g ∈ Λ, Commute g (piClass ζ)) ∧ Winds (c.thetaHat.comp (inclTop _)) ζ 1)
    (hW : W ⊆ Ns) (x : ↥(W \ interior W')) : ∃ ξ : Path x x,
      (∀ g : FundamentalGroup ↥(W \ interior W') x, Commute g (piClass ξ)) ∧
      Winds (c.theta.comp (incl n.off)) ξ 1 := by
  obtain ⟨g, hg1, hg2⟩ := n.retraction
  have hAN : W \ interior W' ⊆ Ns \ c.Khat := fun y hy => ⟨hW hy.1, n.off hy⟩
  obtain ⟨Λ, ζ, h1, -, h3, h4⟩ := hc (incl hAN x)
  -- `M₀ → X ∖ K̂ → A`
  have hM : interior N₀ \ c.Khat ⊆ c.Khatᶜ := fun y hy => hy.2
  let k : C(↥(interior N₀ \ c.Khat), ↥(W \ interior W')) := g.comp (incl hM)
  have hkx : ∀ y : ↥(W \ interior W'), k (incl (diff_subset_diff_left hs) (incl hAN y)) = y :=
    fun y => hg1 y
  refine ⟨(ζ.map k.continuous).cast (hkx x).symm (hkx x).symm, fun α => ?_, ?_⟩
  · obtain ⟨γ, rfl⟩ := piClass_surj α
    have h5 := h3 (piClass ((γ.map (incl hAN).continuous).map
      (incl (diff_subset_diff_left hs)).continuous)) (h1 ⟨piClass (γ.map (incl hAN).continuous), rfl⟩)
    have h6 := h5.map (FundamentalGroup.mapOfEq k (hkx x))
    rw [mapOfEq_piClass, mapOfEq_piClass] at h6
    convert h6 using 2
    ext t; exact congrArg Subtype.val (hkx (γ t)).symm
  · have h5 : Winds c.theta (ζ.map (incl hM).continuous) 1 := h4
    exact hg2 _ _ _ h5

end Nested

end Closing

/-! ### Algebra for Steps 3 and 4 -/

/-- Let `ξ` be a central element of `π` and `θ : π → ℤ` with `θ ξ = 1`; then `ker θ` is a retract. -/
theorem exists_kernel_retraction {π : Type*} [Group π] (θ : π →* Multiplicative ℤ) {ξ : π}
    (hξ : ∀ g, Commute g ξ) (h1 : θ ξ = Multiplicative.ofAdd 1) :
    ∃ ρ : π →* θ.ker, (∀ g : θ.ker, ρ g = g) ∧ ρ ξ = 1 := by
  have hθ : ∀ n : ℤ, θ (ξ ^ n) = Multiplicative.ofAdd n := fun n => by
    rw [map_zpow, h1, ← ofAdd_zsmul]; simp
  refine ⟨{ toFun := fun g => ⟨g * ξ ^ (-(θ g).toAdd), ?_⟩
            map_one' := ?_
            map_mul' := ?_ }, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, hθ, ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
  · ext; simp
  · intro g h
    ext
    simp only [map_mul, toAdd_mul, Subgroup.coe_mul, neg_add, zpow_add]
    have := (hξ h).zpow_right (-(θ g).toAdd)
    calc g * h * (ξ ^ (-(θ g).toAdd) * ξ ^ (-(θ h).toAdd))
        = g * (h * ξ ^ (-(θ g).toAdd)) * ξ ^ (-(θ h).toAdd) := by group
      _ = g * (ξ ^ (-(θ g).toAdd) * h) * ξ ^ (-(θ h).toAdd) := by rw [this.eq]
      _ = g * ξ ^ (-(θ g).toAdd) * (h * ξ ^ (-(θ h).toAdd)) := by group
  · rintro ⟨g, hg⟩
    ext
    have : (θ g).toAdd = 0 := by rw [MonoidHom.mem_ker] at hg; rw [hg]; rfl
    simp [this]
  · ext; simp [h1]

/-- **Step 4, algebra.** `π` has a central `ξ` with `θ ξ = 1`, `ker θ ≅ F_n`, and `H₁(π)` has rank at most
two: then `n ≤ 1`. -/
theorem free_rank_le_one {π : Type*} [Group π] (θ : π →* Multiplicative ℤ) {ξ : π}
    (hξ : ∀ g, Commute g ξ) (h1 : θ ξ = Multiplicative.ofAdd 1) {n : ℕ}
    (E : θ.ker ≃* FreeGroup (Fin n)) (hfin : Module.Finite ℤ (Additive (Abelianization π)))
    (hr : Module.finrank ℤ (Additive (Abelianization π)) ≤ 2) : n ≤ 1 := by
  obtain ⟨ρ, hρ, hρξ⟩ := exists_kernel_retraction θ hξ h1
  let ab : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)
  let Ψ : π →* Multiplicative ((Fin n → ℤ) × ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd ((ab (E (ρ g))).toAdd, (θ g).toAdd)
      map_one' := by simp
      map_mul' := fun g h => by simp [← ofAdd_add] }
  let Ψa : Abelianization π →* Multiplicative ((Fin n → ℤ) × ℤ) := Abelianization.lift Ψ
  let Ψz : Additive (Abelianization π) →+ (Fin n → ℤ) × ℤ := MonoidHom.toAdditiveLeft Ψa
  let Ψl : Additive (Abelianization π) →ₗ[ℤ] (Fin n → ℤ) × ℤ := Ψz.toIntLinearMap
  have hval : ∀ g : π, Ψl (Additive.ofMul (Abelianization.of g)) =
      ((ab (E (ρ g))).toAdd, (θ g).toAdd) := fun g => rfl
  have habs : ∀ v : Fin n → ℤ, ∃ w, (ab w).toAdd = v := by
    intro v
    refine ⟨(List.ofFn fun i => FreeGroup.of i ^ v i).prod, ?_⟩
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
    simp only [Function.comp, map_zpow, ab, FreeGroup.lift_apply_of, toAdd_zpow, toAdd_ofAdd]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsurj : Function.Surjective Ψl := by
    rintro ⟨v, m⟩
    obtain ⟨w, hw⟩ := habs v
    refine ⟨Additive.ofMul (Abelianization.of (((E.symm w : θ.ker) : π) * ξ ^ m)), ?_⟩
    rw [hval]
    have e1 : ρ (((E.symm w : θ.ker) : π) * ξ ^ m) = E.symm w := by
      rw [map_mul, map_zpow, hρξ, one_zpow, mul_one, hρ]
    have e2 : θ (((E.symm w : θ.ker) : π) * ξ ^ m) = Multiplicative.ofAdd m := by
      rw [map_mul, (E.symm w).2, one_mul, map_zpow, h1, ← ofAdd_zsmul]; simp
    rw [e1, e2, E.apply_symm_apply, hw]; rfl
  have h2 := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin] at h2
  omega

/-- In a free group of rank at most one every element is a power of one element. -/
theorem free_cyclic {n : ℕ} (hn : n ≤ 1) : ∃ t : FreeGroup (Fin n), ∀ g, ∃ k : ℤ, g = t ^ k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · refine ⟨1, fun g => ⟨0, ?_⟩⟩
    induction g using FreeGroup.induction_on with
    | one => simp
    | of i => exact i.elim0
    | inv_of i => exact i.elim0
    | mul x y hx hy => rw [hx, hy]; simp
  · refine ⟨FreeGroup.of 0, fun g => ?_⟩
    induction g using FreeGroup.induction_on with
    | one => exact ⟨0, by simp⟩
    | of i => exact ⟨1, by rw [Subsingleton.elim i 0]; simp⟩
    | inv_of i _ => exact ⟨-1, by rw [Subsingleton.elim i 0]; simp⟩
    | mul x y hx hy =>
      obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy
      exact ⟨k + l, by rw [zpow_add]⟩

theorem simplyConnected_of_trivial {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] {y : Y}
    (h : ∀ g : FundamentalGroup Y y, g = 1) : SimplyConnectedSpace Y := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun z γ => ?_⟩
  let β : Path y z := PathConnectedSpace.somePath _ _
  have h1 := h (piClass ((β.trans γ).trans β.symm))
  rw [← piClass_refl, piClass_eq] at h1
  have h2 : ((Path.Homotopic.Quotient.mk β).trans (.mk γ)).trans
      (Path.Homotopic.Quotient.mk β).symm = .refl y := by
    have := Path.Homotopic.Quotient.eq.2 h1
    simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] using this
  have h3 : Path.Homotopic.Quotient.mk γ = .refl z := by
    generalize Path.Homotopic.Quotient.mk β = b at h2
    generalize Path.Homotopic.Quotient.mk γ = q at h2 ⊢
    have h4 := congrArg (fun w => (b.symm.trans w).trans b) h2
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h4
    simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] using h4
  exact Path.Homotopic.Quotient.eq.1 (h3.trans (Path.Homotopic.Quotient.mk_refl z).symm)

namespace Closing.Nested
variable {K : Set E3} {a : E3} {r : ℝ} {c : Closing K a r} {lam : C(↥(Kᶜ), S1)}
  {e e' : C(Torus, ↥(c.Khatᶜ))} {W W' : Set c.X} (n : c.Nested lam e e' W W')

/-- The hypothesis produced by Step 2. -/
def HasCentral (_n : c.Nested lam e e' W W') : Prop :=
  ∀ x : ↥(W \ interior W'), ∃ ξ : Path x x,
    (∀ g : FundamentalGroup ↥(W \ interior W') x, Commute g (piClass ξ)) ∧
    Winds (c.theta.comp (incl _n.off)) ξ 1

include n

/-- **Remark 7.3**: `A` is irreducible. -/
theorem irreducible (H : LoopInputs) (hc : n.HasCentral) :
    IrreducibleRegion (W \ interior W') := by
  intro s hs hsi
  haveI : PathConnectedSpace ↥(W \ interior W') := isPathConnected_iff_pathConnectedSpace.1 n.conn
  let x : ↥(W \ interior W') := ⟨e 0, n.mem_e 0⟩
  obtain ⟨ξ, hξ, hξw⟩ := hc x
  have hξ1 : piClass ξ ≠ 1 := by
    intro h
    rw [← piClass_refl, piClass_eq] at h
    have := (hξw.homotopic h).unique (winds_refl _ _)
    exact one_ne_zero this
  -- a toral boundary component cannot lie in a simply connected piece
  have key : ∀ (A₁ F₁ F₂ : Set c.X), IsRegion A₁ → IsPathConnected A₁ → A₁ ⊆ W \ interior W' →
      IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ → F₁ ∪ F₂ = frontier (W \ interior W') →
      frontier A₁ = range s ∪ F₁ → SimplyConnectedSpace A₁ →
      ∃ B ⊆ W \ interior W', IsRegion B ∧ frontier B = range s ∧ Nonempty (B ≃ₜ Ball3) := by
    intro A₁ F₁ F₂ hA₁ hA₁p hsub hF₁ hF₂ hdis hun hfr hsc
    have hno : ∀ (f : C(Torus, ↥(c.Khatᶜ))), IsEmbedding (fun y => (f y : c.X)) →
        (range fun y => (f y : c.X)) ⊆ frontier (W \ interior W') →
        Disjoint (range fun y => (f y : c.X)) F₁ := by
      intro f hf hff
      rw [← hun] at hff
      have hpre : IsPreconnected (range fun y => (f y : c.X)) :=
        (isPathConnected_range hf.continuous).isConnected.isPreconnected
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre F₁ F₂ hF₁ hF₂ hff
        (by rw [Set.disjoint_iff_inter_eq_empty.1 hdis, inter_empty]) with h | h
      · exfalso
        have hin : ∀ y, (f y : c.X) ∈ A₁ := fun y =>
          hA₁.isClosed.frontier_subset (hfr ▸ Or.inr (h ⟨y, rfl⟩))
        let f₁ : C(Torus, A₁) := ⟨fun y => ⟨f y, hin y⟩, by fun_prop⟩
        have hf₁ : IsEmbedding f₁ := (f₁.continuous.isClosedEmbedding fun u v huv =>
          hf.injective (congrArg (fun w : A₁ => (w : c.X)) huv)).isEmbedding
        exact (H.halfLivesHalfDies c.X c.ori A₁ hA₁ hA₁p f₁ hf₁).2
          (by rintro _ ⟨y, rfl⟩; rw [hfr]; exact Or.inr (h ⟨y, rfl⟩)) hsc
      · exact (hdis.mono_right h).symm
    have hF₁e : F₁ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      have : z ∈ frontier (W \ interior W') := hun ▸ Or.inl hz
      rw [n.bdry] at this
      rcases this with h | h
      · exact Set.disjoint_left.1 (hno e n.out.embedding (by rw [n.bdry]; exact subset_union_left))
          h hz
      · exact Set.disjoint_left.1 (hno e' n.inn.embedding (by rw [n.bdry]; exact subset_union_right))
          h hz
    rw [hF₁e, union_empty] at hfr
    obtain ⟨cc, hcc, hcce⟩ := hs
    have hse : IsEmbedding s := (s.continuous.isClosedEmbedding fun u v huv => by
      rw [← hcce, ← hcce] at huv; exact congrArg Prod.fst (hcc.injective huv)).isEmbedding
    exact ⟨A₁, hsub, hA₁, hfr, H.poincareBall c.X A₁ hA₁ hsc ⟨s, hse, hfr.symm⟩⟩
  rcases H.sphereSplitting c.X (W \ interior W') n.region n.conn s hs hsi x with
    ⟨A₁, A₂, F₁, F₂, x₁, x₂, hA₁, hA₂, hp₁, hp₂, hun, -, hF₁, hF₂, hdis, hFF, hf₁, hf₂, ⟨E⟩⟩ |
    ⟨G, _, ⟨E⟩⟩
  · haveI := isPathConnected_iff_pathConnectedSpace.1 hp₁
    haveI := isPathConnected_iff_pathConnectedSpace.1 hp₂
    have hz : ∀ g, Commute g (E (piClass ξ)) := fun g => by
      have := (hξ (E.symm g)).map E.toMonoidHom
      simpa using this
    rcases coprod_center hz (fun h => hξ1 (E.injective (by rw [h, map_one]))) with h | h
    · exact key A₁ F₁ F₂ hA₁ hp₁ (hun ▸ subset_union_left) hF₁ hF₂ hdis hFF hf₁
        (simplyConnected_of_trivial h)
    · exact key A₂ F₂ F₁ hA₂ hp₂ (hun ▸ subset_union_right) hF₂ hF₁ hdis.symm
        (by rw [union_comm]; exact hFF) hf₂ (simplyConnected_of_trivial h)
  · exfalso
    have hz : ∀ g, Commute g (E (piClass ξ)) := fun g => by
      have := (hξ (E.symm g)).map E.toMonoidHom
      simpa using this
    have hG : ∀ g : G, g = 1 := by
      rcases coprod_center hz (fun h => hξ1 (E.injective (by rw [h, map_one]))) with h | h
      · exact h
      · exact absurd (h (Multiplicative.ofAdd 1)) (by
          intro h'; exact one_ne_zero (Multiplicative.ofAdd.injective h'))
    -- `π₁(A)` would be cyclic, but it maps onto `ℤ²`
    have hcyc : ∀ g : FundamentalGroup ↥(W \ interior W') x, ∃ k : ℤ,
        g = (E.symm (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) ^ k := by
      intro g
      obtain ⟨m, hm⟩ := coprod_inr_surj hG (E g)
      refine ⟨m.toAdd, E.injective ?_⟩
      rw [hm, map_zpow, E.apply_symm_apply, ← map_zpow, ← ofAdd_zsmul]; simp
    set t := E.symm (Monoid.Coprod.inr (Multiplicative.ofAdd 1))
    obtain ⟨μ, hμ1, hμ2⟩ := n.exists_winds x 1 0
    obtain ⟨ν, hν1, hν2⟩ := n.exists_winds x 0 1
    obtain ⟨k, hk⟩ := hcyc (piClass μ)
    obtain ⟨l, hl⟩ := hcyc (piClass ν)
    set f₁ := windZ ((c.ell lam).comp (incl n.off)) x
    set f₂ := windZ (c.theta.comp (incl n.off)) x
    have a1 : k * (f₁ t).toAdd = 1 := by
      have := windZ_eq_iff.2 hμ1; rw [hk, map_zpow] at this
      simpa using congrArg Multiplicative.toAdd this
    have a2 : k * (f₂ t).toAdd = 0 := by
      have := windZ_eq_iff.2 hμ2; rw [hk, map_zpow] at this
      simpa using congrArg Multiplicative.toAdd this
    have a3 : l * (f₂ t).toAdd = 1 := by
      have := windZ_eq_iff.2 hν2; rw [hl, map_zpow] at this
      simpa using congrArg Multiplicative.toAdd this
    rcases mul_eq_zero.1 a2 with h | h
    · rw [h, zero_mul] at a1; exact zero_ne_one a1
    · rw [h, mul_zero] at a3; exact zero_ne_one a3

attribute [-instance] AddCommGroup.toIntModule in
/-- `H₂(A)` has rank at most one, if `H₂(A) → H₂(X)` is zero. -/
theorem h2_rank (H : LoopInputs) (h0 : ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0) :
    Module.finrank ℤ (H2 ↥(W \ interior W')) ≤ 1 := by
  obtain ⟨g, hg1, -⟩ := n.retraction
  have hinj : Function.Injective (H2map (incl n.off)) := by
    intro u v huv
    have : g.comp (incl n.off) = ContinuousMap.id _ := by ext x; exact congrArg _ (hg1 x)
    have h1 : ∀ w, H2map g (H2map (incl n.off) w) = w := fun w => by
      rw [← H2map_comp_apply, this, H2map_id]; rfl
    rw [← h1 u, ← h1 v, huv]
  obtain ⟨γ, hγ, -⟩ := H.localOrientationClass c.X c.ori c.Khat c.Khat_compact c.Khat_connected
  have hrange : ∀ z, H2map (incl n.off) z ∈ Submodule.span ℤ {γ} := by
    intro z
    obtain ⟨m, hm⟩ := hγ (H2map (incl n.off) z) (by
      rw [← H2map_comp_apply]; exact h0 z)
    rw [hm]; exact (Submodule.span ℤ {γ}).toAddSubgroup.zsmul_mem
      (Submodule.mem_span_singleton_self γ) m
  let L : H2 ↥(W \ interior W') →ₗ[ℤ] Submodule.span ℤ {γ} :=
    LinearMap.codRestrict _ (H2map (incl n.off)) hrange
  have hL : Function.Injective L := fun u v huv => hinj (congrArg Subtype.val huv)
  haveI : Module.Finite ℤ (Submodule.span ℤ {γ}) := Module.Finite.span_singleton ℤ γ
  refine (LinearMap.finrank_le_finrank_of_injective hL).trans ?_
  refine finrank_le_one ⟨γ, Submodule.mem_span_singleton_self γ⟩ fun w => ?_
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 w.2
  exact ⟨m, Subtype.ext hm⟩

/-- Steps 3 and 4: `θ : π₁(A) → ℤ` has a kernel that is infinite cyclic, and `A` fibres. -/
theorem fibration (H : LoopInputs) (hc : n.HasCentral)
    (h0 : ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0) (x : ↥(W \ interior W')) :
    ∃ (F : Type) (_ : TopologicalSpace F) (p : C(↥(W \ interior W'), S1)) (y : F) (k : ℕ),
      IsCompactSurface F ∧ PathConnectedSpace F ∧ SurfaceHasBoundary F ∧ IsBundle (F := F) p ∧
      k ≤ 1 ∧ Nonempty (FundamentalGroup F y ≃* FreeGroup (Fin k)) ∧
      Nonempty (FundamentalGroup F y ≃* (windZ (c.theta.comp (incl n.off)) x).ker) := by
  set φ : C(↥(W \ interior W'), S1) := c.theta.comp (incl n.off)
  obtain ⟨ξ, hξ, hξw⟩ := hc x
  set θ := windZ φ x
  have hθξ : θ (piClass ξ) = Multiplicative.ofAdd 1 := windZ_eq_iff.2 (by exact_mod_cast hξw)
  -- `θ` and `φ_*` have the same kernel
  have hid : Function.Injective (windZ (ContinuousMap.id S1) (φ x)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨γ, rfl⟩ := piClass_surj g
    have : Winds (ContinuousMap.id S1) γ 0 := by
      exact_mod_cast (windZ_eq_iff (n := 0)).1 hg
    rw [← piClass_refl, piClass_eq]; exact circle_trivial this
  have hcomp : (windZ (ContinuousMap.id S1) (φ x)).comp (FundamentalGroup.map φ x) = θ :=
    windZ_map (ContinuousMap.id S1) φ x
  have hker : (FundamentalGroup.map φ x).ker = θ.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hcomp, MonoidHom.comp_apply,
      map_eq_one_iff _ hid]
  have hsurj : Function.Surjective (FundamentalGroup.map φ x) := by
    intro g
    refine ⟨piClass ξ ^ (windZ (ContinuousMap.id S1) (φ x) g).toAdd, hid ?_⟩
    have := DFunLike.congr_fun hcomp (piClass ξ ^ (windZ (ContinuousMap.id S1) (φ x) g).toAdd)
    rw [MonoidHom.comp_apply] at this
    rw [this, map_zpow, hθξ, ← ofAdd_zsmul]; simp
  obtain ⟨ρ, hρ, -⟩ := exists_kernel_retraction θ hξ hθξ
  have hfgA : Group.FG (FundamentalGroup ↥(W \ interior W') x) :=
    region_group_fg c.X _ n.region n.conn x
  have hfg : Group.FG θ.ker := by
    haveI := hfgA
    exact Group.fg_of_surjective (f := ρ) fun g => ⟨g, hρ g⟩
  -- a loop around `K̂` has infinite order in the kernel
  obtain ⟨μ, hμ1, hμ2⟩ := n.exists_winds x 1 0
  have hμk : piClass μ ∈ θ.ker := (windZ_eq_iff (n := 0)).2 (by exact_mod_cast hμ2)
  have hno2 : ¬ Nonempty (θ.ker ≃* Multiplicative (ZMod 2)) := by
    rintro ⟨E⟩
    have h1 : (⟨piClass μ, hμk⟩ : θ.ker) ^ 2 = 1 := by
      apply E.injective
      rw [map_pow, map_one]
      generalize E _ = w
      revert w; decide
    have h2 : piClass μ ^ 2 = 1 := congrArg Subtype.val h1
    have h3 := congrArg (windZ ((c.ell lam).comp (incl n.off)) x) h2
    rw [map_pow, MonoidHom.map_one, (windZ_eq_iff (n := 1)).2 (by exact_mod_cast hμ1),
      ← ofAdd_nsmul] at h3
    have := Multiplicative.ofAdd.injective (h3.trans ofAdd_zero.symm)
    norm_num at this
  obtain ⟨F, _, p, y, hF, hFp, hFb, hbun, -, ⟨E⟩⟩ := H.stallingsFibration c.X c.ori _ n.region
    n.conn (n.irreducible H hc) n.toral φ x hsurj (hker ▸ hfg) (hker ▸ hno2)
  obtain ⟨k, ⟨E'⟩⟩ := H.surfaceGroupsFree F hF hFp hFb y
  obtain ⟨hf1, -, hr⟩ := H.eulerCharTori c.X c.ori _ n.region n.conn n.toral x
  have hE : FundamentalGroup F y ≃* θ.ker := E.trans (MulEquiv.subgroupCongr hker)
  have hk : k ≤ 1 := free_rank_le_one θ hξ hθξ (hE.symm.trans E') hf1 (by
    rw [hr]; have := n.h2_rank H h0; omega)
  exact ⟨F, inferInstance, p, y, k, hF, hFp, hFb, hbun, hk, ⟨E'⟩, ⟨hE⟩⟩

/-- **Proposition 7.1.** -/
theorem pi_iso (H : LoopInputs) (hc : n.HasCentral)
    (h0 : ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0) (x : ↥(W \ interior W')) :
    Function.Bijective (FundamentalGroup.map ((c.Pi lam).comp (incl n.off)) x) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨γ, rfl⟩ := piClass_surj g
    rw [map_piClass, torus_eq_one_iff] at hg
    have h1 : Winds ((c.ell lam).comp (incl n.off)) γ 0 := hg.1
    have h2 : Winds (c.theta.comp (incl n.off)) γ 0 := hg.2
    obtain ⟨F, _, p, y, k, -, -, -, -, hk, ⟨E'⟩, ⟨E⟩⟩ := n.fibration H hc h0 x
    obtain ⟨t, ht⟩ := free_cyclic hk
    set θ := windZ (c.theta.comp (incl n.off)) x
    set q : θ.ker := E (E'.symm t)
    have hcyc : ∀ g : θ.ker, ∃ k : ℤ, g = q ^ k := by
      intro g
      obtain ⟨m, hm⟩ := ht (E' (E.symm g))
      refine ⟨m, ?_⟩
      have := congrArg (fun w => E (E'.symm w)) hm
      simpa [q] using this
    obtain ⟨μ, hμ1, hμ2⟩ := n.exists_winds x 1 0
    have hμk : piClass μ ∈ θ.ker := (windZ_eq_iff (n := 0)).2 (by exact_mod_cast hμ2)
    have hγk : piClass γ ∈ θ.ker := (windZ_eq_iff (n := 0)).2 (by exact_mod_cast h2)
    obtain ⟨i, hi⟩ := hcyc ⟨_, hμk⟩
    obtain ⟨j, hj⟩ := hcyc ⟨_, hγk⟩
    have hi' : piClass μ = (q : FundamentalGroup _ x) ^ i := by
      have := congrArg Subtype.val hi; simpa using this
    have hj' : piClass γ = (q : FundamentalGroup _ x) ^ j := by
      have := congrArg Subtype.val hj; simpa using this
    set f₁ := windZ ((c.ell lam).comp (incl n.off)) x
    have a1 : i * (f₁ q).toAdd = 1 := by
      have := (windZ_eq_iff (n := 1)).2 (by exact_mod_cast hμ1)
      rw [hi', map_zpow] at this
      simpa using congrArg Multiplicative.toAdd this
    have a2 : j * (f₁ q).toAdd = 0 := by
      have := (windZ_eq_iff (n := 0)).2 (by exact_mod_cast h1)
      rw [hj', map_zpow] at this
      simpa using congrArg Multiplicative.toAdd this
    rcases mul_eq_zero.1 a2 with h | h
    · rw [hj', h, zpow_zero]
    · rw [h, mul_zero] at a1; exact absurd a1 zero_ne_one
  · intro g
    obtain ⟨γ, rfl⟩ := piClass_surj g
    obtain ⟨p, hp⟩ := winds_int pr1 γ
    obtain ⟨q, hq⟩ := winds_int pr2 γ
    obtain ⟨δ, hδ1, hδ2⟩ := n.exists_winds x p q
    refine ⟨piClass δ, (torusHom_bijective _).1 (Prod.ext ?_ ?_)⟩
    · change windZ pr1 _ _ = windZ pr1 _ _
      rw [windZ_eq_iff.2 hp, map_piClass, windZ_eq_iff]; exact hδ1
    · change windZ pr2 _ _ = windZ pr2 _ _
      rw [windZ_eq_iff.2 hq, map_piClass, windZ_eq_iff]; exact hδ2

/-- **Corollary 7.5.** -/
theorem product (H : LoopInputs) (HB : AnnulusBundles) (hc : n.HasCentral)
    (h0 : ∀ z : H2 ↥(W \ interior W'), H2map (inclTop _) z = 0) :
    Nonempty (↥(W \ interior W') ≃ₜ Torus × I) := by
  let x : ↥(W \ interior W') := ⟨e 0, n.mem_e 0⟩
  obtain ⟨F, _, p, y, k, hF, hFp, hFb, hbun, hk, ⟨E'⟩, ⟨E⟩⟩ := n.fibration H hc h0 x
  -- `k = 1`, because the kernel is not trivial
  have hk1 : k = 1 := by
    refine le_antisymm hk (Nat.one_le_iff_ne_zero.2 ?_)
    rintro rfl
    obtain ⟨μ, hμ1, hμ2⟩ := n.exists_winds x 1 0
    have hμk : piClass μ ∈ (windZ (c.theta.comp (incl n.off)) x).ker :=
      (windZ_eq_iff (n := 0)).2 (by exact_mod_cast hμ2)
    have h1 : (⟨_, hμk⟩ : (windZ (c.theta.comp (incl n.off)) x).ker) = 1 := by
      apply E.symm.injective; apply E'.injective
      exact Subsingleton.elim _ _
    have h2 : piClass μ = 1 := congrArg Subtype.val h1
    rw [← piClass_refl, piClass_eq] at h2
    have h3 := (hμ1.homotopic h2).unique (winds_refl _ _)
    simp at h3
  subst hk1
  have E1 : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let e₁ : C(Torus, c.X) := (inclTop _).comp e
  let e₂ : C(Torus, c.X) := (inclTop _).comp e'
  exact HB c.X c.ori _ n.region n.conn e₁ e₂ n.out.embedding n.inn.embedding n.disj n.bdry F p y hF
    hFp hFb hbun ⟨E'.trans E1⟩

end Closing.Nested

end BingProblem
