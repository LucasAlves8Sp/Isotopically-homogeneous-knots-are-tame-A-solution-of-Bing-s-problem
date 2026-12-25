module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Definitions

The notions of Sections 1 and 2 of the paper "Isotopically homogeneous knots are tame".
Every definition has a docstring with its ordinary meaning. -/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- Euclidean 3-space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The circle `ℝ/ℤ`. -/
abbrev S1 : Type := UnitAddCircle

/-- The torus `𝕋² = ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus : Type := S1 × S1

/-- The unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-! ### Curves -/

section Curves
variable {M : Type*} [TopologicalSpace M]

/-- A **simple closed curve**: the image of the circle under a topological embedding. In `ℝ³` this
is a *knot* in the sense of the paper. -/
def IsSimpleClosedCurve (K : Set M) : Prop := ∃ f : S1 → M, IsEmbedding f ∧ range f = K

/-- An **arc**: the image of `[0,1]` under a topological embedding. -/
def IsArc (C : Set M) : Prop := ∃ f : I → M, IsEmbedding f ∧ range f = C

/-- `K` is a **1-manifold, possibly with boundary**, in the subspace topology: every point has a
neighbourhood, open in `K`, homeomorphic to `ℝ` or to `[0,∞)`. -/
def IsOneManifold (K : Set M) : Prop :=
  ∀ x : K, ∃ A : Set K, IsOpen A ∧ x ∈ A ∧ (Nonempty (A ≃ₜ ℝ) ∨ Nonempty (A ≃ₜ Ici (0 : ℝ)))

/-- `p` is a point of `K` that has a neighbourhood, open in `K`, homeomorphic to `ℝ`. For a
1-manifold `K` this says that `p ∈ K` is **not an endpoint**. -/
def IsInteriorPoint (K : Set M) (p : M) : Prop :=
  ∃ A : Set K, IsOpen A ∧ p ∈ ((↑) '' A : Set M) ∧ Nonempty (A ≃ₜ ℝ)

end Curves

/-- A **3-manifold without boundary**: Hausdorff, second countable, locally homeomorphic to `ℝ³`. No
smooth structure is involved. -/
class Manifold3 (M : Type*) [TopologicalSpace M] : Prop where
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  exists_chart : ∀ x : M, ∃ e : OpenPartialHomeomorph M E3, x ∈ e.source

/-- The straight line `ℝ ⊂ ℝ³`. -/
def line : Set E3 := {v | v 1 = 0 ∧ v 2 = 0}

section Flat
variable {M : Type*} [TopologicalSpace M]

/-- `K` is **locally flat** at `p`: there is an open `W ∋ p` with `(W, W ∩ K) ≅ (ℝ³, ℝ)`. (Used for
`p ∈ K`.) -/
def LocallyFlatAt (K : Set M) (p : M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ φ : W ≃ₜ E3, ∀ x : W, (x : M) ∈ K ↔ φ x ∈ line

/-- The set of **wild points** of `K`. -/
def Wild (K : Set M) : Set M := {p | p ∈ K ∧ ¬ LocallyFlatAt K p}

/-- **Definition 1.2 (motion).** `(U, H)` is a motion of `p` for `K`: `U` is an open neighbourhood
of `p`, `H : [0,1] × U → M` is continuous, (M1) `H 0` is the inclusion and each `H t` is an open
embedding, (M2) `(H t)⁻¹(K) = U ∩ K` for every `t`, (M3) `H t p ≠ p` for some `t`. (`H` is a total
function; only its values on `[0,1] × U` matter.) -/
structure IsMotion (K : Set M) (p : M) (U : Set M) (H : ℝ → M → M) : Prop where
  isOpen : IsOpen U
  mem : p ∈ U
  cont : ContinuousOn (fun z : ℝ × M => H z.1 z.2) (Icc 0 1 ×ˢ U)
  zero : ∀ x ∈ U, H 0 x = x
  emb : ∀ t ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (U.domRestrict (H t))
  inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, H t x ∈ K ↔ x ∈ K
  moves : ∃ t ∈ Icc (0 : ℝ) 1, H t p ≠ p

/-- `p` is **locally movable**: it has a motion. -/
def LocallyMovable (K : Set M) (p : M) : Prop := ∃ U H, IsMotion K p U H

/-- **Definition 1.1 (`K`-preserving isotopy)** of `M`: a level-preserving homeomorphism `(x, t) ↦
(H_t x, t)` of `M × [0,1]` with `H₀ = id` and `H_t(K) = K` for every `t`. -/
structure KIsotopy (K : Set M) where
  toHomeo : (M × I) ≃ₜ (M × I)
  level : ∀ x t, (toHomeo (x, t)).2 = t
  zero : ∀ x, (toHomeo (x, 0)).1 = x
  pres : ∀ t, (fun x => (toHomeo (x, t)).1) '' K = K

/-- The map `H_t` of a `K`-preserving isotopy. -/
def KIsotopy.at {K : Set M} (H : KIsotopy K) (t : I) (x : M) : M := (H.toHomeo (x, t)).1

/-- `K` is **isotopically homogeneous**: every point of `K` is carried to every other one by a
`K`-preserving isotopy of `M`. -/
def IsotopicallyHomogeneous (K : Set M) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∃ H : KIsotopy K, H.at 1 p = q

/-- `K` is **ambiently homogeneous**. -/
def AmbientlyHomogeneous (K : Set M) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∃ h : M ≃ₜ M, h '' K = K ∧ h p = q

end Flat

/-- A **polygon** in `ℝ³`: a simple closed curve that is a finite union of line segments. -/
def IsPolygon (P : Set E3) : Prop :=
  IsSimpleClosedCurve P ∧ ∃ s : Finset (E3 × E3), P = ⋃ ab ∈ s, segment ℝ ab.1 ab.2

/-- A knot in `ℝ³` is **tame** if a homeomorphism of `ℝ³` takes it to a polygon. -/
def Tame (K : Set E3) : Prop := ∃ h : E3 ≃ₜ E3, IsPolygon (h '' K)

/-! ### Loops, homology in degree one, winding numbers -/

section Loops
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The inclusion of one subspace into a larger one. -/
def incl {A B : Set Y} (h : A ⊆ B) : C(A, B) := ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The inclusion of a subspace into the whole space. -/
def inclTop (A : Set Y) : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A loop, i.e. a map of the circle, as a path from `ω 0` to itself. -/
def loopPath (ω : C(S1, Y)) : Path (ω 0) (ω 0) where
  toFun t := ω ((t : ℝ) : S1)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The class of a closed path in the fundamental group. -/
def piClass {y : Y} (γ : Path y y) : FundamentalGroup Y y :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)

/-- A closed path is **null-homologous** (its class in `H₁(Y; ℤ)` is zero): by Hurewicz's theorem
`H₁` of the path component of `y` is the abelianization of `π₁(Y, y)`, so this says that its class
lies in the commutator subgroup. -/
def PathNullHomologous {y : Y} (γ : Path y y) : Prop :=
  piClass γ ∈ commutator (FundamentalGroup Y y)

/-- A loop is **null-homologous**, i.e. it *bounds*. -/
def NullHomologous (ω : C(S1, Y)) : Prop := PathNullHomologous (loopPath ω)

/-- The path `γ`, followed by `φ : Y → ℝ/ℤ`, **winds** by `r`: a lift of `φ ∘ γ` to `ℝ` changes by
`r`. For a closed path `r` is an integer, the degree of `φ ∘ γ`. A map `φ : Y → ℝ/ℤ` represents a
class in `H¹(Y; ℤ)`, whose value on a loop is this degree. -/
def Winds (φ : C(Y, S1)) {x y : Y} (γ : Path x y) (r : ℝ) : Prop :=
  ∃ g : C(I, ℝ), (∀ t, ((g t : ℝ) : S1) = φ (γ t)) ∧ g 1 - g 0 = r

/-- The degree of `φ ∘ ω` is `n`. -/
def HasDegree (φ : C(Y, S1)) (ω : C(S1, Y)) (n : ℤ) : Prop := Winds φ (loopPath ω) n

/-- Second singular homology `H₂(Y; ℤ)` (Mathlib's singular homology). -/
abbrev H2 (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)

/-- The homomorphism induced on `H₂` by a continuous map. -/
def H2map {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) :
    H2 Y →ₗ[ℤ] H2 Z :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom

end Loops

/-- **Linking numbers.** For a knot `K ⊂ ℝ³` the group `H₁(ℝ³ ∖ K)` is infinite cyclic. A map `lam :
ℝ³ ∖ K → ℝ/ℤ` is a *linking class* if it represents an isomorphism `H₁(ℝ³ ∖ K) ≅ ℤ`: a loop is
null-homologous iff its `lam`-degree is `0`, and some loop has degree `1`. The linking number `lk(ω,
K)` is the degree of `lam ∘ ω`; a choice of `lam` up to homotopy is a choice of a generator. -/
structure IsLinkingClass (K : Set E3) (lam : C(↥(Kᶜ), S1)) : Prop where
  zero_iff : ∀ ω : C(S1, ↥(Kᶜ)), NullHomologous ω ↔ HasDegree lam ω 0
  one : ∃ ω : C(S1, ↥(Kᶜ)), HasDegree lam ω 1

/-- The complement of `J` in `M` is **1-ALG** at `x`: every sufficiently small open `U ∋ x` contains
an open `U' ∋ x` such that each loop in `U' ∖ J` that is null-homologous in `U ∖ J` is
null-homotopic in `U ∖ J`. -/
def OneALG {M : Type*} [TopologicalSpace M] (J : Set M) (x : M) : Prop :=
  ∃ U₀ : Set M, IsOpen U₀ ∧ x ∈ U₀ ∧ ∀ U ⊆ U₀, IsOpen U → x ∈ U →
    ∃ (U' : Set M) (h : U' \ J ⊆ U \ J), IsOpen U' ∧ x ∈ U' ∧ U' ⊆ U ∧
      ∀ ω : C(S1, ↥(U' \ J)), NullHomologous ((incl h).comp ω) →
        ((incl h).comp ω).Nullhomotopic

/-! ### Orientation, surfaces, regions -/

/-- The map `f` **preserves orientation at `x ∈ ℝ³`**: `f` is continuous and injective on a closed
ball around `x`, and on its boundary sphere `z ↦ f (x + z) - f x`, as a map to `ℝ³ ∖ 0`, is
homotopic to the inclusion `z ↦ z`; that is, the local degree of `f` at `x` is `1` (Hopf). -/
def OrientationPreservingAt (f : E3 → E3) (x : E3) : Prop :=
  ∃ r > 0, ContinuousOn f (Metric.closedBall x r) ∧
    InjOn f (Metric.closedBall x r) ∧ ∃ F : ℝ × E3 → E3,
    ContinuousOn F (Icc 0 1 ×ˢ Metric.sphere 0 r) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : E3) r, F (t, z) ≠ 0) ∧
    (∀ z ∈ Metric.sphere (0 : E3) r, F (0, z) = z) ∧
    ∀ z ∈ Metric.sphere (0 : E3) r, F (1, z) = f (x + z) - f x

/-- A 3-manifold is **orientable** if it has an atlas whose coordinate changes preserve the
orientation of `ℝ³`. -/
def Orientable3 (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ 𝒜 : Set (OpenPartialHomeomorph M E3), (∀ x, ∃ e ∈ 𝒜, x ∈ e.source) ∧
    ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, OrientationPreservingAt (e' ∘ e.symm) (e x)

/-- A **closed surface**: a compact 2-manifold (possibly empty or disconnected). -/
def IsClosedSurface (S : Type*) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ SecondCountableTopology S ∧
    ∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source

section Regions
variable {X : Type*} [TopologicalSpace X]

/-- A map `e : S → X` is a **bicollared embedding**: it extends to an open embedding of `S × ℝ`,
with `S` at height `0`. -/
def Bicollared {S : Type*} [TopologicalSpace S] (e : S → X) : Prop :=
  ∃ c : S × ℝ → X, IsOpenEmbedding c ∧ ∀ s, c (s, 0) = e s

/-- A **region** in a 3-manifold `X`: a compact 3-dimensional submanifold with bicollared boundary.
The boundary is the topological frontier, a closed surface with a product neighbourhood `S × ℝ` that
meets `N` in `S × (-∞, 0]`. -/
def IsRegion (N : Set X) : Prop :=
  IsCompact N ∧ ∃ (S : Type) (_ : TopologicalSpace S) (c : S × ℝ → X),
    IsClosedSurface S ∧ IsOpenEmbedding c ∧ (∀ s t, c (s, t) ∈ N ↔ t ≤ 0) ∧
      frontier N = range fun s => c (s, 0)

end Regions

/-- The closed unit ball of `ℝ³`. -/
abbrev Ball3 : Type := Metric.closedBall (0 : E3) 1

/-- The solid torus `D² × S¹`. -/
abbrev SolidTorus : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × S1

end BingProblem
