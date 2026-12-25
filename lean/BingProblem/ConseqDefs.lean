module

public import BingProblem.Setup
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Path

/-!
# Definitions and outside theorems for the consequences (Section 9) -/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- A homeomorphism `g` of a circle `K` **preserves orientation** (`g ∈ Homeo₊(K)`): in a
parametrization `f : S¹ ≅ K` the map `f⁻¹ g f : S¹ → S¹` is homotopic to the identity (degree
one). -/
def PreservesCircleOrientation {K : Set E3} (g : K ≃ₜ K) : Prop :=
  ∃ f : S1 ≃ₜ K, (⟨fun s => f.symm (g (f s)), by fun_prop⟩ : C(S1, S1)).Homotopic
    (ContinuousMap.id S1)

/-- The closed unit disk of the plane. -/
abbrev Disk2 : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The boundary circle of the unit disk, `t ↦ (cos 2πt, sin 2πt)`. -/
def diskBoundary : C(S1, Disk2) where
  toFun := fun s => AddCircle.liftIco 1 0 (fun t : ℝ => (⟨!₂[Real.cos (2 * Real.pi * t),
    Real.sin (2 * Real.pi * t)], by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩ : Disk2)) s
  continuous_toFun := by
    refine AddCircle.liftIco_zero_continuous (by simp) (Continuous.continuousOn ?_)
    fun_prop

/-- `K` **pierces a disk at `p`** (§1.3): there is an embedded disk `D` with `K ∩ D = {p} ⊆ int D`
whose boundary curve has linking number `± 1` with `K`. -/
def PiercesDiskAt (K : Set E3) (p : E3) : Prop :=
  ∃ f : C(Disk2, E3), IsEmbedding f ∧ (∃ z : Disk2, ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1 ∧ f z = p) ∧
    range f ∩ K = {p} ∧ ∃ (h : ∀ s, f (diskBoundary s) ∈ Kᶜ) (lam : C(↥(Kᶜ), S1)),
      IsLinkingClass K lam ∧ HasDegree lam ⟨fun s => ⟨f (diskBoundary s), h s⟩, by fun_prop⟩ 1

/-- A tame **solid torus** in `ℝ³`: a region homeomorphic to `D² × S¹`. -/
def IsSolidTorus (T : Set E3) : Prop := IsRegion T ∧ Nonempty (T ≃ₜ SolidTorus)

/-- **Incompressible tori in `𝕋² × [0,1]`** (Waldhausen). Let `e` be a bicollared torus in
`𝕋² × (0,1)` that induces injections on `π₁`. Then a homeomorphism of `𝕋² × [0,1]` takes it to
`𝕋² × {1/2}`. Source: F. Waldhausen, *On irreducible 3-manifolds which are sufficiently large*, Ann.
of Math. 87 (1968), Prop. 3.1 and Cor. 3.2 (p. 65): a system of incompressible surfaces in `F × I`
is isotopic to one whose components project homeomorphically to `F`. A torus that is injective on
`π₁` is incompressible in his sense; a graph over the torus can be moved to a level; bicollared
surfaces are PL for some PL structure (Moise). -/
def WaldhausenProduct : Prop :=
  ∀ e : C(Torus, Torus × I), Bicollared e → (∀ x, (e x).2 ∈ Ioo (0 : I) 1) →
    (∀ s, Function.Injective (FundamentalGroup.map e s)) →
      ∃ h : (Torus × I) ≃ₜ (Torus × I), h '' range e = {z | (z.2 : ℝ) = 1 / 2}

/-- The group `𝓗 = {h ∈ Homeo(ℝ³) : h(K) = K}` of Section 9.3, as a set. -/
def KHomeo (K : Set E3) : Type := {h : E3 ≃ₜ E3 // h '' K = K}

/-- The compact-open topology on `𝓗`, for `h` and `h⁻¹` (for `ℝ³` the compact-open topology for `h`
alone is the same, by Arens 1946). -/
instance (K : Set E3) : TopologicalSpace (KHomeo K) :=
  TopologicalSpace.induced (fun h => ((⟨h.1, h.1.continuous⟩ : C(E3, E3)),
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(E3, E3)))) inferInstance

/-! ### Continua (Theorem C) -/

/-- Covering dimension at most one: every finite open cover has a finite open refinement such that
no point lies in three different members. For a nondegenerate continuum this means **dimension
one**. -/
def DimLEOne (C : Type*) [TopologicalSpace C] : Prop :=
  ∀ (n : ℕ) (U : Fin n → Set C), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ (m : ℕ) (V : Fin m → Set C), (∀ j, IsOpen (V j)) ∧ ⋃ j, V j = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ j₁ j₂ j₃, j₁ ≠ j₂ → j₂ ≠ j₃ → j₁ ≠ j₃ → V j₁ ∩ V j₂ ∩ V j₃ = ∅

/-- The **Menger universal curve** in the unit cube: `v` is removed if for some `n` two of the
numbers `3ⁿ vᵢ` have fractional part in the open middle third. -/
def MengerCurve : Set (Fin 3 → ℝ) :=
  {v | (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ ∀ (n : ℕ) (i j : Fin 3), i ≠ j →
    ¬ (Int.fract (3 ^ n * v i) ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧
       Int.fract (3 ^ n * v j) ∈ Ioo (1 / 3 : ℝ) (2 / 3))}

/-- **Anderson's theorems.** A homogeneous locally connected nondegenerate continuum of dimension
one is a simple closed curve or the Menger universal curve. Source: R. D. Anderson, Ann. of Math. 67
(1958), 313–324, and 68 (1958), 1–16. -/
def AndersonCurves : Prop :=
  ∀ (C : Type) [TopologicalSpace C] [CompactSpace C] [TopologicalSpace.MetrizableSpace C]
    [ConnectedSpace C] [Nontrivial C] [LocallyConnectedSpace C], DimLEOne C →
    (∀ x y : C, ∃ h : C ≃ₜ C, h x = y) → Nonempty (S1 ≃ₜ C) ∨ Nonempty (MengerCurve ≃ₜ C)

end BingProblem
