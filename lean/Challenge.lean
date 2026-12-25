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
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Real.Cardinality

/-!
# Challenge: isotopically homogeneous knots are tame

Statement file for the paper *Isotopically homogeneous knots are tame: a solution of Bing's problem*
(Lucas Alves de Almeida). It contains the definitions of the library, copied verbatim (blank lines removed, docstrings rewrapped), and every compared statement with `sorry` in place of the proof; `Solution.lean` proves the same statements.

**Most theorems are proved from explicit hypotheses.** The outside theorems of 3-manifold topology that
Mathlib lacks are named `Prop`s (`SmallRegions`, …) or the bundles `LoopInputs`, `MainInputs`; every
theorem that uses one takes it as an argument, and its docstring says so. `LoopInputs` contains the
Poincaré conjecture. The answer to Bing's question (`cor_1_3`) and Theorem A (`theorem_A`) are proved from
`MainInputs` (and (T6)); they are NOT unconditional. Theorems marked "Unconditional" have no hypothesis.
Not formalized: Theorem D; the last sentence of Corollary 9.7; tameness (as opposed to local flatness) in
3-manifolds other than `ℝ³`; the remarks except 7.3 and 7.6. Lemmas 4.4 and 4.6 appear as fields of
`Closing`, and Lemmas 6.3–6.6 are inside the proof of `prop_6_2`; they are not separate statements.
-/

@[expose] public section
noncomputable section
namespace BingProblem
/-! ### Copied verbatim from `BingProblem/Defs.lean` -/
section DefsFile
open Set Topology Filter
open scoped unitInterval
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
/-- A **simple closed curve**: the image of the circle under a topological embedding. In `ℝ³` this is a *knot* in the sense of the paper. -/
def IsSimpleClosedCurve (K : Set M) : Prop := ∃ f : S1 → M, IsEmbedding f ∧ range f = K
/-- An **arc**: the image of `[0,1]` under a topological embedding. -/
def IsArc (C : Set M) : Prop := ∃ f : I → M, IsEmbedding f ∧ range f = C
/-- `K` is a **1-manifold, possibly with boundary**, in the subspace topology: every point has a neighbourhood, open in `K`, homeomorphic to `ℝ` or to
`[0,∞)`. -/
def IsOneManifold (K : Set M) : Prop :=
  ∀ x : K, ∃ A : Set K, IsOpen A ∧ x ∈ A ∧ (Nonempty (A ≃ₜ ℝ) ∨ Nonempty (A ≃ₜ Ici (0 : ℝ)))
/-- `p` is a point of `K` that has a neighbourhood, open in `K`, homeomorphic to `ℝ`. For a 1-manifold `K` this says that `p ∈ K` is **not an endpoint**. -/
def IsInteriorPoint (K : Set M) (p : M) : Prop :=
  ∃ A : Set K, IsOpen A ∧ p ∈ ((↑) '' A : Set M) ∧ Nonempty (A ≃ₜ ℝ)
end Curves
/-- A **3-manifold without boundary**: Hausdorff, second countable, locally homeomorphic to `ℝ³`. No smooth structure is involved. -/
class Manifold3 (M : Type*) [TopologicalSpace M] : Prop where
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  exists_chart : ∀ x : M, ∃ e : OpenPartialHomeomorph M E3, x ∈ e.source
/-- The straight line `ℝ ⊂ ℝ³`. -/
def line : Set E3 := {v | v 1 = 0 ∧ v 2 = 0}
section Flat
variable {M : Type*} [TopologicalSpace M]
/-- `K` is **locally flat** at `p`: there is an open `W ∋ p` with `(W, W ∩ K) ≅ (ℝ³, ℝ)`. (Used for `p ∈ K`.) -/
def LocallyFlatAt (K : Set M) (p : M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ φ : W ≃ₜ E3, ∀ x : W, (x : M) ∈ K ↔ φ x ∈ line
/-- The set of **wild points** of `K`. -/
def Wild (K : Set M) : Set M := {p | p ∈ K ∧ ¬ LocallyFlatAt K p}
/-- **Definition 1.2 (motion).** `(U, H)` is a motion of `p` for `K`: `U` is an open neighbourhood of `p`, `H : [0,1] × U → M` is continuous, (M1) `H 0` is the
inclusion and each `H t` is an open embedding, (M2) `(H t)⁻¹(K) = U ∩ K` for every `t`, (M3) `H t p ≠ p` for some `t`. (`H` is a total function; only its values
on `[0,1] × U` matter.) -/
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
/-- **Definition 1.1 (`K`-preserving isotopy)** of `M`: a level-preserving homeomorphism `(x, t) ↦ (H_t x, t)` of `M × [0,1]` with `H₀ = id` and `H_t(K) = K`
for every `t`. -/
structure KIsotopy (K : Set M) where
  toHomeo : (M × I) ≃ₜ (M × I)
  level : ∀ x t, (toHomeo (x, t)).2 = t
  zero : ∀ x, (toHomeo (x, 0)).1 = x
  pres : ∀ t, (fun x => (toHomeo (x, t)).1) '' K = K
/-- The map `H_t` of a `K`-preserving isotopy. -/
def KIsotopy.at {K : Set M} (H : KIsotopy K) (t : I) (x : M) : M := (H.toHomeo (x, t)).1
/-- `K` is **isotopically homogeneous**: every point of `K` is carried to every other one by a `K`-preserving isotopy of `M`. -/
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
/-- A closed path is **null-homologous** (its class in `H₁(Y; ℤ)` is zero): by Hurewicz's theorem `H₁` of the path component of `y` is the abelianization of
`π₁(Y, y)`, so this says that its class lies in the commutator subgroup. -/
def PathNullHomologous {y : Y} (γ : Path y y) : Prop :=
  piClass γ ∈ commutator (FundamentalGroup Y y)
/-- A loop is **null-homologous**, i.e. it *bounds*. -/
def NullHomologous (ω : C(S1, Y)) : Prop := PathNullHomologous (loopPath ω)
/-- The path `γ`, followed by `φ : Y → ℝ/ℤ`, **winds** by `r`: a lift of `φ ∘ γ` to `ℝ` changes by `r`. For a closed path `r` is an integer, the degree of `φ ∘
γ`. A map `φ : Y → ℝ/ℤ` represents a class in `H¹(Y; ℤ)`, whose value on a loop is this degree. -/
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
/-- **Linking numbers.** For a knot `K ⊂ ℝ³` the group `H₁(ℝ³ ∖ K)` is infinite cyclic. A map `lam : ℝ³ ∖ K → ℝ/ℤ` is a *linking class* if it represents an
isomorphism `H₁(ℝ³ ∖ K) ≅ ℤ`: a loop is null-homologous iff its `lam`-degree is `0`, and some loop has degree `1`. The linking number `lk(ω, K)` is the degree
of `lam ∘ ω`; a choice of `lam` up to homotopy is a choice of a generator. -/
structure IsLinkingClass (K : Set E3) (lam : C(↥(Kᶜ), S1)) : Prop where
  zero_iff : ∀ ω : C(S1, ↥(Kᶜ)), NullHomologous ω ↔ HasDegree lam ω 0
  one : ∃ ω : C(S1, ↥(Kᶜ)), HasDegree lam ω 1
/-- The complement of `J` in `M` is **1-ALG** at `x`: every sufficiently small open `U ∋ x` contains an open `U' ∋ x` such that each loop in `U' ∖ J` that is
null-homologous in `U ∖ J` is null-homotopic in `U ∖ J`. -/
def OneALG {M : Type*} [TopologicalSpace M] (J : Set M) (x : M) : Prop :=
  ∃ U₀ : Set M, IsOpen U₀ ∧ x ∈ U₀ ∧ ∀ U ⊆ U₀, IsOpen U → x ∈ U →
    ∃ (U' : Set M) (h : U' \ J ⊆ U \ J), IsOpen U' ∧ x ∈ U' ∧ U' ⊆ U ∧
      ∀ ω : C(S1, ↥(U' \ J)), NullHomologous ((incl h).comp ω) →
        ((incl h).comp ω).Nullhomotopic
/-! ### Orientation, surfaces, regions -/
/-- The map `f` **preserves orientation at `x ∈ ℝ³`**: `f` is continuous and injective on a closed ball around `x`, and on its boundary sphere `z ↦ f (x + z) -
f x`, as a map to `ℝ³ ∖ 0`, is homotopic to the inclusion `z ↦ z`; that is, the local degree of `f` at `x` is `1` (Hopf). -/
def OrientationPreservingAt (f : E3 → E3) (x : E3) : Prop :=
  ∃ r > 0, ContinuousOn f (Metric.closedBall x r) ∧
    InjOn f (Metric.closedBall x r) ∧ ∃ F : ℝ × E3 → E3,
    ContinuousOn F (Icc 0 1 ×ˢ Metric.sphere 0 r) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : E3) r, F (t, z) ≠ 0) ∧
    (∀ z ∈ Metric.sphere (0 : E3) r, F (0, z) = z) ∧
    ∀ z ∈ Metric.sphere (0 : E3) r, F (1, z) = f (x + z) - f x
/-- A 3-manifold is **orientable** if it has an atlas whose coordinate changes preserve the orientation of `ℝ³`. -/
def Orientable3 (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ 𝒜 : Set (OpenPartialHomeomorph M E3), (∀ x, ∃ e ∈ 𝒜, x ∈ e.source) ∧
    ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source, OrientationPreservingAt (e' ∘ e.symm) (e x)
/-- A **closed surface**: a compact 2-manifold (possibly empty or disconnected). -/
def IsClosedSurface (S : Type*) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ SecondCountableTopology S ∧
    ∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source
section Regions
variable {X : Type*} [TopologicalSpace X]
/-- A map `e : S → X` is a **bicollared embedding**: it extends to an open embedding of `S × ℝ`, with `S` at height `0`. -/
def Bicollared {S : Type*} [TopologicalSpace S] (e : S → X) : Prop :=
  ∃ c : S × ℝ → X, IsOpenEmbedding c ∧ ∀ s, c (s, 0) = e s
/-- A **region** in a 3-manifold `X`: a compact 3-dimensional submanifold with bicollared boundary. The boundary is the topological frontier, a closed surface
with a product neighbourhood `S × ℝ` that meets `N` in `S × (-∞, 0]`. -/
def IsRegion (N : Set X) : Prop :=
  IsCompact N ∧ ∃ (S : Type) (_ : TopologicalSpace S) (c : S × ℝ → X),
    IsClosedSurface S ∧ IsOpenEmbedding c ∧ (∀ s t, c (s, t) ∈ N ↔ t ≤ 0) ∧
      frontier N = range fun s => c (s, 0)
end Regions
/-- The closed unit ball of `ℝ³`. -/
abbrev Ball3 : Type := Metric.closedBall (0 : E3) 1
/-- The solid torus `D² × S¹`. -/
abbrev SolidTorus : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × S1
end DefsFile
/-! ### Copied verbatim from `BingProblem/Hypotheses.lean` -/
section HypothesesFile
open Set Topology Filter
open scoped unitInterval
/-! ### Inputs of Theorem 3.6 -/
/-- `H₁(ℝ³ ∖ K) ≅ ℤ` for every simple closed curve `K`, with the isomorphism represented by a map to the circle. Source: Hatcher, *Algebraic Topology*, Prop.
2B.1(b) (`H₁(S³ ∖ K) ≅ ℤ`), and `Hom(H₁(Y), ℤ) = H¹(Y; ℤ) = [Y, S¹]` (loc. cit., Thm. 4.57, for the manifold `Y = ℝ³ ∖ K`). -/
def KnotComplementH1 : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K → ∃ lam : C(↥(Kᶜ), S1), IsLinkingClass K lam
/-- `H₁(ℝ³ ∖ C) = 0` for every arc `C`. Source: Hatcher, Prop. 2B.1(a). -/
def ArcComplementH1 : Prop :=
  ∀ C : Set E3, IsArc C → ∀ ω : C(S1, ↥(Cᶜ)), NullHomologous ω
/-- **(T5)** Small compact regions. Every compact connected nonempty subset `C` of a 3-manifold has arbitrarily small neighbourhoods that are regions with
connected interior. Source: Moise 1952, Bing 1959 (3-manifolds are triangulable); take a regular neighbourhood, in a fine subdivision, of the finite subcomplex
carried by the simplices that meet `C` (connected, because `C` is). Its boundary is a closed PL surface, hence bicollared. -/
def SmallRegions : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X] (C U : Set X), IsCompact C → IsConnected C →
    IsOpen U → C ⊆ U → ∃ N : Set X, IsRegion N ∧ C ⊆ interior N ∧ N ⊆ U ∧ IsConnected (interior N)
/-- The loop `t ↦ (m t, n t)` on the torus. -/
def torusLoop (m n : ℤ) : C(S1, Torus) := ⟨fun t => (m • t, n • t), by fun_prop⟩
/-- The first and second coordinate of the torus, as classes in `H¹`. -/
def pr1 : C(Torus, S1) := ⟨Prod.fst, continuous_fst⟩
/-- See `pr1`. -/
def pr2 : C(Torus, S1) := ⟨Prod.snd, continuous_snd⟩
/-- **`H₂` of the torus.** (i) `H₂(𝕋²) ≅ ℤ`. (ii) If `F : 𝕋² → 𝕋²` has degrees `a, b` on the first generator loop and `c, d` on the second, then `F_* = (a d - b
c) · id` on `H₂(𝕋²)`. (iii) Maps `S² → 𝕋²` are zero on `H₂`. Source: Hatcher, Examples 2.3 and 3.7 (the cup product of the torus: a map multiplies the top class
by the determinant on `H¹`), Prop. 1.33 (maps `S² → 𝕋²` lift to `ℝ²`). -/
def TorusH2 : Prop :=
  Nonempty (H2 Torus ≃ₗ[ℤ] ℤ) ∧
  (∀ (F : C(Torus, Torus)) (a b c d : ℤ),
    HasDegree (pr1.comp F) (torusLoop 1 0) a → HasDegree (pr2.comp F) (torusLoop 1 0) b →
    HasDegree (pr1.comp F) (torusLoop 0 1) c → HasDegree (pr2.comp F) (torusLoop 0 1) d →
    ∀ x, H2map F x = (a * d - b * c) • x) ∧
  ∀ (s : C(S2, Torus)) (x), H2map s x = 0
/-- **(T2)** Equality of the singular and the Thurston norm, in the form used: if `Y` is a compact region in an orientable 3-manifold, the class in `H₂(Y)` of a
map of a torus is represented by a disjoint union of embedded (bicollared) tori `e i` and spheres `s j` in the interior of `Y`. Source: Gabai, *Foliations and
the topology of 3-manifolds* (1983), Cor. 6.18; Person 1993. For closed `Y` the class has singular norm `0`, hence Thurston norm `0`, so it is represented by an
embedded surface without components of negative Euler characteristic. Lemma 2.3 of the paper deduces the case with boundary from the closed case (doubling, cut
and paste); that proof is not formalized, so this hypothesis is the case of Lemma 2.3 in which the class is that of one torus. -/
def TorusNormZero : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (Y : Set X), IsRegion Y →
    ∀ f : C(Torus, Y), ∃ (m n : ℕ) (e : Fin m → C(Torus, Y)) (s : Fin n → C(S2, Y)),
      (∀ i, Bicollared (fun x => (e i x : X)) ∧ ∀ x, (e i x : X) ∈ interior Y) ∧
      (∀ j, Bicollared (fun x => (s j x : X)) ∧ ∀ x, (s j x : X) ∈ interior Y) ∧
      (∀ i i', i ≠ i' → Disjoint (range (e i)) (range (e i'))) ∧
      (∀ j j', j ≠ j' → Disjoint (range (s j)) (range (s j'))) ∧
      (∀ i j, Disjoint (range (e i)) (range (s j))) ∧
      ∀ x, ∃ y : Fin n → H2 S2, H2map f x = ∑ i, H2map (e i) x + ∑ j, H2map (s j) (y j)
/-- **Intersection numbers.** Let `e` be a bicollared torus in the interior of a region `N` of an orientable 3-manifold, with collar `c`, and suppose that its
class in `H₂(N)` is zero. Then its intersection number with every closed curve, and with every arc in `N` with ends on `∂N`, is zero. Hence no such curve
crosses it exactly once: (i) the two sides `c (s, 1)`, `c (s, -1)` are not joined by a path in `N` off the torus; (ii) they are not both joined to `∂N` by such
paths. Source: Poincaré–Lefschetz duality, `H₂(N) × H₁(N, ∂N) → ℤ` (Hatcher, Thm. 3.43 and pp. 249–254); the pairing with a surface is the signed count of
transverse intersections. -/
def IntersectionPairing : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (N : Set X), IsRegion N →
    ∀ (e : C(Torus, N)) (c : Torus × ℝ → X), IsOpenEmbedding c → (∀ s, c (s, 0) = e s) →
      range c ⊆ interior N → (∀ x, H2map e x = 0) →
      ∀ s, ¬ JoinedIn (N \ range fun x => (e x : X)) (c (s, 1)) (c (s, -1)) ∧
        ¬ ∃ z ∈ frontier N, ∃ z' ∈ frontier N,
          JoinedIn (N \ range fun x => (e x : X)) (c (s, 1)) z ∧
          JoinedIn (N \ range fun x => (e x : X)) (c (s, -1)) z'
/-- **(T4)** "Half lives, half dies": for a compact orientable 3-manifold `W` the kernel of `H₁(∂W; ℚ) → H₁(W; ℚ)` has half the dimension of `H₁(∂W; ℚ)`. Two
consequences are used: (i) if `∂W` is one torus, some loop `(m, n) ≠ (0, 0)` on it is null-homologous in `W`; (ii) if `W` is simply connected, no component of
`∂W` is a torus. Source: Hatcher, *Notes on basic 3-manifold topology*, Lemma 3.5. -/
def HalfLivesHalfDies : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X →
    ∀ (W : Set X), IsRegion W → IsPathConnected W → ∀ (e : C(Torus, W)), IsEmbedding e →
      ((range fun x => (e x : X)) = frontier W → ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧
        NullHomologous (e.comp (torusLoop m n))) ∧
      ((range fun x => (e x : X)) ⊆ frontier W → ¬ SimplyConnectedSpace W)
/-- **(T8)** Let `C` be a nonempty compact connected subset of an orientable 3-manifold `X`. Then `H₃(X, X ∖ C) ≅ ℤ`, and a class is determined by its local
value at one point of `C`. With `g = ∂γ ∈ H₂(X ∖ C)`, `γ` a generator, this gives: (i) the kernel of `H₂(X ∖ C) → H₂(X)` is generated by `g` (exact sequence of
the pair); (ii) if `W` is a region with `C ⊆ int W` whose boundary is an embedded torus `e`, then `e_*` takes each generator of `H₂(𝕋²)` to `± g` (because `∂[W,
∂W] = [∂W]`). Source: Hatcher, Lemma 3.27, Thm. 3.43 (fundamental class of `(W, ∂W)`). -/
def LocalOrientationClass : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (C : Set X), IsCompact C →
    IsConnected C → ∃ g : H2 ↥(Cᶜ),
      (∀ z : H2 ↥(Cᶜ), H2map (inclTop (Cᶜ)) z = 0 → ∃ n : ℤ, z = n • g) ∧
      ∀ (W : Set X), IsRegion W → C ⊆ interior W → ∀ e : C(Torus, ↥(Cᶜ)), IsEmbedding e →
        (range fun x => (e x : X)) = frontier W →
        ∀ x : H2 Torus, Submodule.span ℤ {x} = ⊤ → H2map e x = g ∨ H2map e x = -g
/-- A region `A` is **irreducible** if every bicollared 2-sphere in its interior bounds a ball in `A`. -/
def IrreducibleRegion {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ s : C(S2, X), Bicollared s → range s ⊆ interior A →
    ∃ B ⊆ A, IsRegion B ∧ frontier B = range s ∧ Nonempty (B ≃ₜ Ball3)
/-- **(T9), first part: splitting along a sphere** (van Kampen). Let `s` be a bicollared 2-sphere in the interior of a path connected region `A`, `x ∈ A`.
Either it separates `A` into two path connected regions `A₁`, `A₂` with common part the sphere, the rest of `∂A` being divided between them, and `π₁(A) ≅ π₁(A₁)
* π₁(A₂)`; or it does not separate, and `π₁(A) ≅ G * ℤ` for some group `G`. Source: Hatcher, *Algebraic Topology*, Thm. 1.20 (van Kampen; `S²` is simply
connected); Hempel, *3-Manifolds*, Ch. 3. -/
def SphereSplitting : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X] (A : Set X), IsRegion A → IsPathConnected A →
    ∀ s : C(S2, X), Bicollared s → range s ⊆ interior A → ∀ x : A,
      (∃ (A₁ A₂ F₁ F₂ : Set X) (x₁ : A₁) (x₂ : A₂), IsRegion A₁ ∧ IsRegion A₂ ∧
        IsPathConnected A₁ ∧ IsPathConnected A₂ ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = range s ∧
        IsClosed F₁ ∧ IsClosed F₂ ∧ Disjoint F₁ F₂ ∧ F₁ ∪ F₂ = frontier A ∧
        frontier A₁ = range s ∪ F₁ ∧ frontier A₂ = range s ∪ F₂ ∧ Nonempty (FundamentalGroup A x ≃*
          Monoid.Coprod (FundamentalGroup A₁ x₁) (FundamentalGroup A₂ x₂))) ∨
      ∃ (G : Type) (_ : Group G),
        Nonempty (FundamentalGroup A x ≃* Monoid.Coprod G (Multiplicative ℤ))
/-- **(T10)** Poincaré conjecture, for manifolds bounded by a sphere: a simply connected region whose boundary is one 2-sphere is a ball. Source: Perelman
2002–03 (cap off with a ball to get a closed simply connected 3-manifold, which is `S³`; the complement of an open bicollared ball in `S³` is a ball, by Brown's
Schoenflies theorem). -/
def PoincareBall : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X] (B : Set X), IsRegion B →
    SimplyConnectedSpace B → (∃ s : C(S2, X), IsEmbedding s ∧ range s = frontier B) →
      Nonempty (B ≃ₜ Ball3)
/-- A **compact surface with boundary**: compact, locally homeomorphic to open subsets of the closed half plane. -/
def IsCompactSurface (F : Type*) [TopologicalSpace F] : Prop :=
  CompactSpace F ∧ T2Space F ∧ SecondCountableTopology F ∧
    ∀ x : F, ∃ (A : Set F) (O : Set (EuclideanSpace ℝ (Fin 2))), IsOpen A ∧ x ∈ A ∧ IsOpen O ∧
      Nonempty (A ≃ₜ ↥(O ∩ {v | 0 ≤ v 1}))
/-- The surface `F` has nonempty boundary: some point has no neighbourhood homeomorphic to the plane. -/
def SurfaceHasBoundary (F : Type*) [TopologicalSpace F] : Prop :=
  ∃ x : F, ¬ ∃ A : Set F, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ EuclideanSpace ℝ (Fin 2))
/-- `p : A → S¹` is a fibre bundle with fibre `F`. -/
def IsBundle {A F : Type*} [TopologicalSpace A] [TopologicalSpace F] (p : A → S1) : Prop :=
  ∀ b : S1, ∃ t : Bundle.Trivialization F p, b ∈ t.baseSet
/-- The boundary of `A` is a nonempty disjoint union of finitely many embedded tori. -/
def ToralBoundary {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ (k : ℕ) (e : Fin (k + 1) → C(Torus, X)), (∀ i, IsEmbedding (e i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))) ∧ frontier A = ⋃ i, range (e i)
/-- **(T3)** Stallings' fibration theorem. Let `A` be a connected irreducible region in an orientable 3-manifold whose boundary is a nonempty union of tori, and
let `φ : A → S¹` be a map such that `φ_* : π₁(A, x) → π₁(S¹) = ℤ` is onto with finitely generated kernel `Q ≇ ℤ/2`. Then `A` is a fibre bundle over `S¹` whose
projection `p` induces the same homomorphism, and whose fibre is a compact connected surface `F` with nonempty boundary (`∂A ≠ ∅` is a bundle with fibre `∂F`)
and `π₁(F) ≅ Q`. Source: Stallings 1962, in the form of Hempel, *3-Manifolds*, Thm. 11.6 (aspherical boundary; tori are aspherical). Wording taken from the
paper; source not opened. -/
def StallingsFibration : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → IrreducibleRegion A → ToralBoundary A →
    ∀ (φ : C(A, S1)) (x : A), Function.Surjective (FundamentalGroup.map φ x) →
      Group.FG (FundamentalGroup.map φ x).ker →
      ¬ Nonempty ((FundamentalGroup.map φ x).ker ≃* Multiplicative (ZMod 2)) →
      ∃ (F : Type) (_ : TopologicalSpace F) (p : C(A, S1)) (y : F), IsCompactSurface F ∧
        PathConnectedSpace F ∧ SurfaceHasBoundary F ∧ IsBundle (F := F) p ∧ p.Homotopic φ ∧
        Nonempty (FundamentalGroup F y ≃* (FundamentalGroup.map φ x).ker)
/-- The fundamental group of a compact connected surface with nonempty boundary is free of finite rank. Source: classification of surfaces; e.g. Hatcher,
*Algebraic Topology*, §1.A and p. 52. -/
def SurfaceGroupsFree : Prop :=
  ∀ (F : Type) [TopologicalSpace F], IsCompactSurface F → PathConnectedSpace F →
    SurfaceHasBoundary F → ∀ y : F, ∃ n : ℕ, Nonempty (FundamentalGroup F y ≃* FreeGroup (Fin n))
/-- **Euler characteristic.** For a connected region `A` in an orientable 3-manifold whose boundary is a nonempty disjoint union of tori, `H₁(A)` and `H₂(A)`
are finitely generated and `rank H₁(A) = rank H₂(A) + 1`. Source: `χ(A) = ½ χ(∂A) = 0` (Hatcher, *Algebraic Topology*, Cor. 3.37 applied to the double), `H₃(A)
= 0`. -/
def EulerCharTori : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → ToralBoundary A → ∀ x : A,
        Module.Finite ℤ (Additive (Abelianization (FundamentalGroup A x))) ∧
        Module.Finite ℤ (H2 A) ∧
        Module.finrank ℤ (Additive (Abelianization (FundamentalGroup A x))) =
          Module.finrank ℤ (H2 A) + 1
/-- The outside theorems used in the proof of Theorem 3.6 (small loops contract). They contain the Poincaré conjecture (`PoincareBall`). -/
structure LoopInputs : Prop where
  knotComplementH1 : KnotComplementH1
  arcComplementH1 : ArcComplementH1
  smallRegions : SmallRegions
  torusH2 : TorusH2
  torusNormZero : TorusNormZero
  intersectionPairing : IntersectionPairing
  halfLivesHalfDies : HalfLivesHalfDies
  localOrientationClass : LocalOrientationClass
  sphereSplitting : SphereSplitting
  poincareBall : PoincareBall
  stallingsFibration : StallingsFibration
  surfaceGroupsFree : SurfaceGroupsFree
  eulerCharTori : EulerCharTori
/-! ### Further inputs of Theorem A -/
/-- **(T1)** Boyd–Wright: a simple closed curve in `ℝ³` whose complement is 1-ALG at each of its points is tame, and so locally flat at each point. Source:
Boyd–Wright, *A 1-ALG simple closed curve in `E³` is tame*, Main Theorem, p. 646 (stated there for all 3-manifolds; only `ℝ³` is used). -/
def BoydWright : Prop :=
  ∀ J : Set E3, IsSimpleClosedCurve J → (∀ x ∈ J, OneALG J x) → ∀ x ∈ J, LocallyFlatAt J x
/-- **(T9), second part: compressing a torus** (a standard consequence of the loop theorem). Let `W` be a path connected region in an orientable 3-manifold
whose boundary is an embedded torus `e` such that `e_*` is not injective on `π₁`. Then `W` is obtained from a path connected region `W₁` whose boundary is a
2-sphere by attaching a 1-handle; so `π₁(W) ≅ π₁(W₁) * ℤ`, and `W` is a solid torus if `W₁` is a ball. Source: Papakyriakopoulos 1957 (Dehn's lemma and the loop
theorem), Hempel, *3-Manifolds*, Thm. 4.2: there is a properly embedded disk whose boundary is essential, hence nonseparating, on the torus; cut `W` along it.
The orientable 1-handle is untwisted. -/
def TorusCompression : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (W : Set X), IsRegion W →
    IsPathConnected W → ∀ (e : C(Torus, W)) (s : Torus), IsEmbedding e →
      (range fun x => (e x : X)) = frontier W → ¬ Function.Injective (FundamentalGroup.map e s) →
      ∃ (W₁ : Set X) (y : W₁), IsRegion W₁ ∧ IsPathConnected W₁ ∧
        (∃ j : C(S2, X), IsEmbedding j ∧ range j = frontier W₁) ∧
        Nonempty (FundamentalGroup W (e s) ≃*
          Monoid.Coprod (FundamentalGroup W₁ y) (Multiplicative ℤ)) ∧
        (Nonempty (W₁ ≃ₜ Ball3) → Nonempty (W ≃ₜ SolidTorus))
/-- The outside theorems used in the proof of Theorem A. They contain `LoopInputs`, and so the Poincaré conjecture. -/
structure MainInputs : Prop extends LoopInputs where
  boydWright : BoydWright
  torusCompression : TorusCompression
/-! ### Inputs of the consequences and of variants -/
/-- **(T6)** A locally flat simple closed curve in `ℝ³` is tame. Source: Bing, *Locally tame sets are tame*, Ann. of Math. 59 (1954); Moise, Ann. of Math. 59
(1954). -/
def LocallyFlatIsTame : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K → (∀ p ∈ K, LocallyFlatAt K p) → Tame K
/-- **Tubular neighbourhoods.** Let `K ⊂ ℝ³` be a simple closed curve and `Ω = ℝ³ ∖ Wild(K)`. The locally flat 1-manifold `J = K ∖ Wild(K)` has a closed tubular
neighbourhood in `Ω`: a closed embedding `φ : J × D² → Ω` with `φ(v, 0) = v`, mapping `J × int D²` onto an open set. Source: Moise 1954 (locally tame closed
subsets of 3-manifolds are tame), and regular neighbourhoods of PL 1-manifolds (trivial disk bundles, since `J` consists of open arcs or is a circle in the
orientable `ℝ³`). A consequence of these; source not opened. -/
def TubularNeighborhood : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K →
    ∃ φ : ↥(K \ Wild K) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ↥((Wild K)ᶜ),
      IsClosedEmbedding φ ∧ (∀ v, (φ (v, ⟨0, by simp⟩) : E3) = v) ∧
      IsOpen (φ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < 1})
/-- **Annulus bundles.** A region in an orientable 3-manifold with exactly two boundary components, both tori, that is a fibre bundle over `S¹` whose fibre is a
compact connected surface with infinite cyclic fundamental group and nonempty boundary, is `𝕋² × [0,1]`. Source: the fibre is an annulus or a Möbius band
(classification of surfaces); two boundary components and orientability leave the annulus with monodromy isotopic to the identity (a standard consequence of
these two facts; e.g. Farb–Margalit, *A Primer on Mapping Class Groups*, Prop. 2.4). -/
def AnnulusBundles : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → ∀ e e' : C(Torus, X), IsEmbedding e → IsEmbedding e' →
      Disjoint (range e) (range e') → frontier A = range e ∪ range e' →
      ∀ (F : Type) [TopologicalSpace F] (p : C(A, S1)) (y : F), IsCompactSurface F →
        PathConnectedSpace F → SurfaceHasBoundary F → IsBundle (F := F) p →
        Nonempty (FundamentalGroup F y ≃* Multiplicative ℤ) → Nonempty (A ≃ₜ Torus × I)
end HypothesesFile
/-! ### Copied verbatim from `BingProblem/Setup.lean` -/
section SetupFile
open Set Topology Filter Metric
open scoped unitInterval
/-- A **coordinate on `K`**: a homeomorphism `κ` of `(-1, 1)` onto an open arc of `K` (continuous, injective, and open as a map to `K`). -/
structure IsCoord (K : Set E3) (κ : ℝ → E3) : Prop where
  cont : ContinuousOn κ (Ioo (-1) 1)
  inj : InjOn κ (Ioo (-1) 1)
  image_open : ∀ A ⊆ Ioo (-1 : ℝ) 1, IsOpen A → ∃ O : Set E3, IsOpen O ∧ κ '' A = O ∩ K
/-- The motion of **Lemma 3.1**: a motion `(U, H)` of `p₀` whose track is `t ↦ κ (w t)` with `w t ∈ (-1/2, 1/2)`, and `w` runs over the interval `[α, β]` with
`α < 0 < β`. -/
structure IsTrackedMotion (K : Set E3) (κ : ℝ → E3) (p₀ : E3) (U : Set E3) (H : ℝ → E3 → E3)
    (w : ℝ → ℝ) (α β : ℝ) : Prop where
  coord : IsCoord K κ
  motion : IsMotion K p₀ U H
  cont : ContinuousOn w (Icc 0 1)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
  track : ∀ t ∈ Icc (0 : ℝ) 1, H t p₀ = κ (w t)
  image : w '' Icc 0 1 = Icc α β
  neg : α < 0
  pos : 0 < β
/-- **Definition 3.4 (clean step)** from `a = κ v₀` to `b = κ v₁`: a continuous family of open embeddings `G τ : Uₐ → ℝ³`, `τ ∈ [0,1]`, with `G 0` the
inclusion, `(G τ)⁻¹(K) = Uₐ ∩ K`, and `G τ a = κ (u τ)` with `u τ ∈ [v₀, v₁]`, `u 0 = v₀`, `u 1 = v₁`. -/
structure IsCleanStep (K : Set E3) (κ : ℝ → E3) (v₀ v₁ : ℝ) (Ua : Set E3) (G : ℝ → E3 → E3)
    (u : ℝ → ℝ) : Prop where
  lt : v₀ < v₁
  isOpen : IsOpen Ua
  mem : κ v₀ ∈ Ua
  cont : ContinuousOn (fun z : ℝ × E3 => G z.1 z.2) (Icc 0 1 ×ˢ Ua)
  zero : ∀ x ∈ Ua, G 0 x = x
  emb : ∀ τ ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (Ua.domRestrict (G τ))
  inv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ua, G τ x ∈ K ↔ x ∈ K
  u_cont : ContinuousOn u (Icc 0 1)
  u_mem : ∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ Icc v₀ v₁
  track : ∀ τ ∈ Icc (0 : ℝ) 1, G τ (κ v₀) = κ (u τ)
  u_zero : u 0 = v₀
  u_one : u 1 = v₁
/-- The conclusion of **Lemma 4.1**: a number `e`, an open set `O` around the arc `κ [v₀, v₁]` and a function `θ` (defined and continuous on all of `ℝ³`) with
(O1), (O2), (O3). Here `h` is the gluing map `G 1` and `Uₐ` its domain. -/
structure IsTube (K : Set E3) (κ : ℝ → E3) (v₀ v₁ : ℝ) (Ua : Set E3) (h : E3 → E3)
    (e : ℝ) (O : Set E3) (θ : E3 → ℝ) : Prop where
  e_pos : 0 < e
  e_lt : e < (v₁ - v₀) / 4
  isOpen : IsOpen O
  cont : Continuous θ
  range : ∀ x ∈ O, θ x ∈ Ioo (v₀ - e) (v₁ + e)
  O1 : O ∩ K = κ '' Ioo (v₀ - e) (v₁ + e)
  O1' : ∀ v ∈ Ioo (v₀ - e) (v₁ + e), θ (κ v) = v
  O2_sub : closure {x ∈ O | |θ x - v₀| < e} ⊆ Ua
  O2_compact : IsCompact (closure {x ∈ O | |θ x - v₀| < e})
  O2_disj : Disjoint (closure {x ∈ O | |θ x - v₀| < e}) (h '' closure {x ∈ O | |θ x - v₀| < e})
  O2_image : h '' {x ∈ O | |θ x - v₀| < e} = {x ∈ O | |θ x - v₁| < e}
  O3 : ∀ x ∈ closure {x ∈ O | |θ x - v₀| < e}, θ (h x) = θ x + (v₁ - v₀)
/-- The gluing relation of Def. 4.2: `x ∼ h x` for `x ∈ Oₐ`, as the equivalence relation it generates on `O`. -/
def glueSetoid (O Oa : Set E3) (h : E3 → E3) : Setoid O :=
  Relation.EqvGen.setoid fun x y => (x : E3) ∈ Oa ∧ (y : E3) = h x
/-- **Definition 4.2**: the closed-up space `X = O/(x ∼ h x, x ∈ Oₐ)`, with the quotient topology. -/ def ClosedUp (O Oa : Set E3) (h : E3 → E3) : Type := Quotient (glueSetoid O Oa h)
instance (O Oa : Set E3) (h : E3 → E3) : TopologicalSpace (ClosedUp O Oa h) := inferInstanceAs
(TopologicalSpace (Quotient (glueSetoid O Oa h)))
/-- The projection `P : O → X`. -/
def closedUpProj (O Oa : Set E3) (h : E3 → E3) : C(O, ClosedUp O Oa h) :=
  ⟨Quotient.mk (glueSetoid O Oa h), continuous_quotient_mk'⟩
/-- **The output of Section 4**, for a point `a ∈ K` and a radius `r`: the closed-up manifold `X`, the projection `P : O → X`, the closed curve `K̂ = P(O ∩ K)`,
the map `θ̂ : X → ℝ/ℤ` (the paper's `θ̂ : X → ℝ/Lℤ`, rescaled), the ball `V = B(a, ρ₀) ⊆ O`, the periodic family `T : V × ℝ/ℤ → X` and the folding map `Φ : X →
B(a, r)`, with the properties proved in Lemmas 4.3, 4.4 and 4.6. Sections 5–8 use nothing else about the construction. -/
structure Closing (K : Set E3) (a : E3) (r : ℝ) where
  X : Type
  [top : TopologicalSpace X]
  [man : Manifold3 X]
  ori : Orientable3 X
  O : Set E3
  O_open : IsOpen O
  P : C(O, X)
  P_lh : IsLocalHomeomorph P
  Khat : Set X
  P_mem : ∀ x : O, P x ∈ Khat ↔ (x : E3) ∈ K
  /-- the arc of `K` that is closed up -/
  arc : Set E3
  arc_sub : arc ⊆ O ∩ K
  Khat_eq : Khat = P '' {x : O | (x : E3) ∈ arc}
  thetaHat : C(X, S1)
  /-- the inverse of `θ̂` on `K̂` -/
  q : C(S1, X)
  q_range : range q = Khat
  theta_q : ∀ s, thetaHat (q s) = s
  ρ₀ : ℝ
  ρ₀_pos : 0 < ρ₀
  V_sub : ball a ρ₀ ⊆ O
  /-- `θ̂ ∘ P` lifts to `ℝ` on `V` -/
  P_lift : ∃ g : C(ball a ρ₀, ℝ), ∀ y : ball a ρ₀, thetaHat (P ⟨y, V_sub y.2⟩) = (g y : S1)
  T : C(ball a ρ₀ × S1, X)
  T_zero : ∀ y : ball a ρ₀, T (y, 0) = P ⟨y, V_sub y.2⟩
  T_mem : ∀ y s, T (y, s) ∈ Khat ↔ (y : E3) ∈ K
  /-- going once around `T` winds once along `K̂` -/
  T_deg : ∀ y, HasDegree thetaHat ⟨fun s => T (y, s), by fun_prop⟩ 1
  /-- on a smaller ball all the maps `T (·, s)` are open embeddings -/
  T_emb : ∃ ρ > 0, ∃ h : ball a ρ ⊆ ball a ρ₀,
    ∀ s, IsOpenEmbedding fun y : ball a ρ => T (⟨y, h y.2⟩, s)
  Φ : C(X, E3)
  Φ_mem : ∀ x, Φ x ∈ ball a r
  Φ_K : ∀ x, Φ x ∈ K ↔ x ∈ Khat
  /-- `Φ ∘ P` is homotopic on `V` to the inclusion, inside `B(a, r)` and off `K` -/
  fold : C(ball a ρ₀ × I, E3)
  fold_mem : ∀ z, fold z ∈ ball a r
  fold_K : ∀ y s, fold (y, s) ∈ K ↔ (y : E3) ∈ K
  fold_zero : ∀ y, fold (y, 0) = y
  fold_one : ∀ y : ball a ρ₀, fold (y, 1) = Φ (P ⟨y, V_sub y.2⟩)
attribute [instance] Closing.top Closing.man
namespace Closing
variable {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)
/-- The class `ℓ` of Section 4.5: `ℓ(ω) = lk(Φ ∘ ω, K)`, as a map `X ∖ K̂ → ℝ/ℤ`. -/
def ell (lam : C(↥(Kᶜ), S1)) : C(↥(c.Khatᶜ), S1) :=
  lam.comp ⟨fun x => ⟨c.Φ x, fun h => x.2 ((c.Φ_K x).1 h)⟩, by fun_prop⟩
/-- The class `θ` of Section 4.5 on `X ∖ K̂`. -/
def theta : C(↥(c.Khatᶜ), S1) := c.thetaHat.comp (inclTop _)
/-- The pair `(ℓ, θ)`, as a map `Π : X ∖ K̂ → 𝕋²`. The class `ν = ℓ ∪ θ` is the pull-back of the generator of `H²(𝕋²)` under `Π`. -/
def Pi (lam : C(↥(Kᶜ), S1)) : C(↥(c.Khatᶜ), Torus) := (c.ell lam).prodMk c.theta
/-- A **neighbourhood of `K̂`** in the special sense of Section 5: a region `N` with `K̂ ⊆ int N`, `int N` connected, and `∂N ≠ ∅`. -/
structure IsNbhd (N : Set c.X) : Prop where
  region : IsRegion N
  sub : c.Khat ⊆ interior N
  conn : IsConnected (interior N)
  bdry : (frontier N).Nonempty
/-- **Definition 5.1**: `N'` is **deep** in `N`: `N' ⊆ int N` and `H₂(N') → H₂(int N)` is zero. -/
def Deep (N' N : Set c.X) : Prop :=
  ∃ h : N' ⊆ interior N, ∀ x, H2map (incl h) x = 0
/-- The conclusion of **Proposition 5.3**: `e` parametrizes a bicollared torus `S ⊂ X ∖ K̂` that bounds the connected region `W ⊇ K̂` (`K̂ ⊆ int W`), and `(ℓ,
θ) : H₁(S) → ℤ²` is an isomorphism (stated as: `Π ∘ e : 𝕋² → 𝕋²` induces an isomorphism of `π₁(𝕋²) = ℤ²`). -/
structure IsTorusNbhd (lam : C(↥(Kᶜ), S1)) (e : C(Torus, ↥(c.Khatᶜ))) (W : Set c.X) : Prop where
  collar : Bicollared fun x => (e x : c.X)
  region : IsRegion W
  conn : IsPathConnected W
  bdry : frontier W = range fun x => (e x : c.X)
  sub : c.Khat ⊆ interior W
  iso : ∀ s, Function.Bijective (FundamentalGroup.map ((c.Pi lam).comp e) s)
/-- "For the choices of §7.1": there is a neighbourhood `N_*` of `K̂` in `int N₀` such that `P W W'` holds whenever `N₁ ⊆ N_*` is a neighbourhood of `K̂` that
is deep in `N₀`, `W ⊆ int N₁` and `W' ⊆ int W`, and `W`, `W'` are bounded by tori as in Prop. 5.3 (parametrized by `e`, `e'`). -/
def ForChoices (lam : C(↥(Kᶜ), S1)) (N₀ : Set c.X) (P : Set c.X → Set c.X → Prop) : Prop :=
  ∃ Ns, c.IsNbhd Ns ∧ Ns ⊆ interior N₀ ∧ ∀ N₁ ⊆ Ns, c.IsNbhd N₁ → c.Deep N₁ N₀ →
    ∀ e W, c.IsTorusNbhd lam e W → W ⊆ interior N₁ → ∀ e' W', c.IsTorusNbhd lam e' W' →
      W' ⊆ interior W → P W W'
end Closing
end SetupFile
/-! ### Copied verbatim from `BingProblem/ConseqDefs.lean` -/
section ConseqDefsFile
open Set Topology Filter Metric
open scoped unitInterval
/-- A homeomorphism `g` of a circle `K` **preserves orientation** (`g ∈ Homeo₊(K)`): in a parametrization `f : S¹ ≅ K` the map `f⁻¹ g f : S¹ → S¹` is homotopic
to the identity (degree one). -/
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
/-- `K` **pierces a disk at `p`** (§1.3): there is an embedded disk `D` with `K ∩ D = {p} ⊆ int D` whose boundary curve has linking number `± 1` with `K`. -/
def PiercesDiskAt (K : Set E3) (p : E3) : Prop :=
  ∃ f : C(Disk2, E3), IsEmbedding f ∧ (∃ z : Disk2, ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1 ∧ f z = p) ∧
    range f ∩ K = {p} ∧ ∃ (h : ∀ s, f (diskBoundary s) ∈ Kᶜ) (lam : C(↥(Kᶜ), S1)),
      IsLinkingClass K lam ∧ HasDegree lam ⟨fun s => ⟨f (diskBoundary s), h s⟩, by fun_prop⟩ 1
/-- A tame **solid torus** in `ℝ³`: a region homeomorphic to `D² × S¹`. -/
def IsSolidTorus (T : Set E3) : Prop := IsRegion T ∧ Nonempty (T ≃ₜ SolidTorus)
/-- **Incompressible tori in `𝕋² × [0,1]`** (Waldhausen). Let `e` be a bicollared torus in `𝕋² × (0,1)` that induces injections on `π₁`. Then a homeomorphism of
`𝕋² × [0,1]` takes it to `𝕋² × {1/2}`. Source: F. Waldhausen, *On irreducible 3-manifolds which are sufficiently large*, Ann. of Math. 87 (1968), Prop. 3.1 and
Cor. 3.2 (p. 65): a system of incompressible surfaces in `F × I` is isotopic to one whose components project homeomorphically to `F`. A torus that is injective
on `π₁` is incompressible in his sense; a graph over the torus can be moved to a level; bicollared surfaces are PL for some PL structure (Moise). -/
def WaldhausenProduct : Prop :=
  ∀ e : C(Torus, Torus × I), Bicollared e → (∀ x, (e x).2 ∈ Ioo (0 : I) 1) →
    (∀ s, Function.Injective (FundamentalGroup.map e s)) →
      ∃ h : (Torus × I) ≃ₜ (Torus × I), h '' range e = {z | (z.2 : ℝ) = 1 / 2}
/-- The group `𝓗 = {h ∈ Homeo(ℝ³) : h(K) = K}` of Section 9.3, as a set. -/
def KHomeo (K : Set E3) : Type := {h : E3 ≃ₜ E3 // h '' K = K}
/-- The compact-open topology on `𝓗`, for `h` and `h⁻¹` (for `ℝ³` the compact-open topology for `h` alone is the same, by Arens 1946). -/
instance (K : Set E3) : TopologicalSpace (KHomeo K) :=
  TopologicalSpace.induced (fun h => ((⟨h.1, h.1.continuous⟩ : C(E3, E3)),
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(E3, E3)))) inferInstance
/-! ### Continua (Theorem C) -/
/-- Covering dimension at most one: every finite open cover has a finite open refinement such that no point lies in three different members. For a nondegenerate
continuum this means **dimension one**. -/
def DimLEOne (C : Type*) [TopologicalSpace C] : Prop :=
  ∀ (n : ℕ) (U : Fin n → Set C), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ (m : ℕ) (V : Fin m → Set C), (∀ j, IsOpen (V j)) ∧ ⋃ j, V j = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ j₁ j₂ j₃, j₁ ≠ j₂ → j₂ ≠ j₃ → j₁ ≠ j₃ → V j₁ ∩ V j₂ ∩ V j₃ = ∅
/-- The **Menger universal curve** in the unit cube: `v` is removed if for some `n` two of the numbers `3ⁿ vᵢ` have fractional part in the open middle third. -/
def MengerCurve : Set (Fin 3 → ℝ) :=
  {v | (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ ∀ (n : ℕ) (i j : Fin 3), i ≠ j →
    ¬ (Int.fract (3 ^ n * v i) ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧
       Int.fract (3 ^ n * v j) ∈ Ioo (1 / 3 : ℝ) (2 / 3))}
/-- **Anderson's theorems.** A homogeneous locally connected nondegenerate continuum of dimension one is a simple closed curve or the Menger universal curve.
Source: R. D. Anderson, Ann. of Math. 67 (1958), 313–324, and 68 (1958), 1–16. -/
def AndersonCurves : Prop :=
  ∀ (C : Type) [TopologicalSpace C] [CompactSpace C] [TopologicalSpace.MetrizableSpace C]
    [ConnectedSpace C] [Nontrivial C] [LocallyConnectedSpace C], DimLEOne C →
    (∀ x y : C, ∃ h : C ≃ₜ C, h x = y) → Nonempty (S1 ≃ₜ C) ∨ Nonempty (MengerCurve ≃ₜ C)
end ConseqDefsFile
/-! ## The statements -/
namespace Paper
open Set Topology Filter Metric
open scoped unitInterval
/-! ### Section 1 -/
/-- **Theorem A.** `M` a 3-manifold without boundary, `K ⊆ M` a 1-manifold in the subspace topology, `p ∈ K` not an endpoint: `K` is locally flat at `p` iff `p`
is locally movable. Proved from the outside theorems in `MainInputs`, which contain the Poincaré conjecture; it is NOT unconditional. -/
theorem theorem_A (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M] {K : Set M}
    (hK : IsOneManifold K) {p : M} (hp : IsInteriorPoint K p) :
    LocallyFlatAt K p ↔ LocallyMovable K p := by sorry
/-- **Corollary 1.3 (Bing's problem)**, in `ℝ³`. Bing's question (Problem 52 in Lewis, *Continuum theory problems*, Topology Proc. 8 (1983), p. 373): is a
simple closed curve `K` in `E³` tame if, for all `p, q ∈ K`, an isotopy of `E³` that preserves `K` at every time carries `p` to `q`? The answer is yes, relative
to `MainInputs` (which contains the Poincaré conjecture) and (T6) `LocallyFlatIsTame`; NOT unconditional. -/
theorem cor_1_3 (H : MainInputs) (H6 : LocallyFlatIsTame) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) : Tame K := by sorry
/-- **Corollary 1.3** in any 3-manifold without boundary, in the form "locally flat at every point" (tameness in `M` then follows from (T6) in `M`, which is not
formalized). Proved from `MainInputs`. -/
theorem cor_1_3_manifold (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M]
    {K : Set M} (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) :
    ∀ p ∈ K, LocallyFlatAt K p := by sorry
/-- **Theorem B.** A path `g` in `Homeo(K)` with `g 0 = id` is realized by a `K`-preserving isotopy of `ℝ³` iff every `g t` fixes every wild point. Proved from
`MainInputs` and `TubularNeighborhood`. -/
theorem theorem_B (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : I → K ≃ₜ K) (hg : Continuous fun z : I × K => g z.1 z.2)
    (h0 : ∀ x, g 0 x = x) :
    (∃ F : KIsotopy K, ∀ t (x : K), F.at t x = g t x) ↔ ∀ t (w : K), (w : E3) ∈ Wild K → g t w = w := by sorry
/-- **Theorem B**, last statement: `g : K → K` is the restriction of `F₁` for a `K`-preserving isotopy iff `g ∈ Homeo₊(K)` and `g` fixes `Wild(K)` pointwise.
Same hypotheses. -/
theorem theorem_B_endpoint (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (g : K ≃ₜ K) : (∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ↔
      PreservesCircleOrientation g ∧ ∀ w : K, (w : E3) ∈ Wild K → g w = w := by sorry
/-- **Theorem C.** A nondegenerate continuum `C` of dimension one in a 3-manifold `M` without boundary that is isotopically homogeneous in `M` is a simple
closed curve and is locally flat at every point (so it is tame, by (T6) in `M`). Proved from `MainInputs` and `AndersonCurves`; NOT unconditional. -/
theorem theorem_C (H : MainInputs) (HA : AndersonCurves) {M : Type} [TopologicalSpace M]
    [Manifold3 M] {C : Set M}
    (hc : IsCompact C) (hconn : IsConnected C) (hn : C.Nontrivial) (hd : DimLEOne C)
    (hom : IsotopicallyHomogeneous C) : IsSimpleClosedCurve C ∧ ∀ p ∈ C, LocallyFlatAt C p := by sorry
/-- **Theorem C** in `ℝ³`, with "tame" as conclusion; from the same hypotheses and (T6). -/
theorem theorem_C_R3 (H : MainInputs) (HA : AndersonCurves) (H6 : LocallyFlatIsTame) {C : Set E3} (hc : IsCompact C)
    (hconn : IsConnected C) (hn : C.Nontrivial) (hd : DimLEOne C)
    (hom : IsotopicallyHomogeneous C) : IsSimpleClosedCurve C ∧ Tame C := by sorry
/-- **Theorem C, Steps 1 and 2** (intrinsic part). A nondegenerate continuum of dimension one on which the group of all paths in `Homeo(C)` that start at the
identity acts transitively (`h · x = h₁ x`) is a simple closed curve. Proved from `AndersonCurves` alone. -/
theorem theorem_C_intrinsic (HA : AndersonCurves)
    (C : Type) [TopologicalSpace C] [CompactSpace C] [TopologicalSpace.MetrizableSpace C]
    [ConnectedSpace C] [Nontrivial C] (hd : DimLEOne C)
    (ht : ∀ x y : C, ∃ h : I → C ≃ₜ C, Continuous (fun z : I × C => h z.1 z.2) ∧
      (∀ z, h 0 z = z) ∧ h 1 x = y) : Nonempty (S1 ≃ₜ C) := by sorry
/-! ### Section 2 -/
/-- **(T7)** of Table 1, in the form used. A closed subset of a connected 3-manifold `M` that embeds in a circle does not separate `M`. Unconditional. -/
theorem fact_T7 {M : Type*} [TopologicalSpace M] [Manifold3 M] [ConnectedSpace M] {C : Set M}
    (hC : IsClosed C) (hf : ∃ f : C → S1, IsEmbedding f) : IsPathConnected (Cᶜ) := by sorry
/-- **Lemma 2.1 (reduction to `ℝ³`).** Unconditional. -/
theorem lemma_2_1 {M : Type*} [TopologicalSpace M] [Manifold3 M] {K : Set M}
    {p : M} (hp : IsInteriorPoint K p) (hm : LocallyMovable K p) :
    ∃ (ψ : OpenPartialHomeomorph M E3) (K' : Set E3) (N : Set M), p ∈ N ∧ IsOpen N ∧ N ⊆ ψ.source ∧
      IsSimpleClosedCurve K' ∧ (∀ x ∈ N, ψ x ∈ K' ↔ x ∈ K) ∧ ψ p ∈ K' ∧ LocallyMovable K' (ψ p) := by sorry
/-- **Lemma 2.2 (small meridians).** Proved from `ArcComplementH1` alone. -/
theorem lemma_2_2 (HA : ArcComplementH1) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball a r \ K) ∧ ∀ lam : C(↥(Kᶜ), S1), IsLinkingClass K lam →
      ∃ c : C(S1, ↥(ball a r \ K)), HasDegree lam ((incl fun _ h => h.2).comp c) 1 := by sorry
/-! ### Section 3 -/
/-- **Lemma 3.1.** Unconditional. (`κ` is replaced by `v ↦ κ (-v)` if necessary.) -/
theorem lemma_3_1 {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ)
    (hm : LocallyMovable K (κ 0)) : ∃ κ' : ℝ → E3, (κ' = κ ∨ κ' = fun v => κ (-v)) ∧
      ∃ p₀ U H w α β, IsTrackedMotion K κ' p₀ U H w α β := by sorry
/-- **Lemma 3.2 (transport).** Unconditional. -/
theorem lemma_3_2 {K : Set E3} {κ p₀ U H w α β} (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ}
    (hr : 0 < r) : ∃ r' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ball (κ (w t)) r' ⊆ H t '' U ∧
      ∀ y ∈ U, H t y ∈ ball (κ (w t)) r' → H s y ∈ ball (κ (w s)) r := by sorry
/-- **Lemma 3.3 (inverse families are jointly continuous)** for families of open embeddings. Unconditional; this is the form used in the proof of Theorem A. -/
theorem lemma_3_3 {U : Set E3} (hU : IsOpen U) {F : ℝ → E3 → E3}
    (hF : ContinuousOn (fun z : ℝ × E3 => F z.1 z.2) (Icc 0 1 ×ˢ U))
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (U.domRestrict (F τ))) :
    ∃ (𝒪 : Set (ℝ × E3)) (Finv : ℝ × E3 → E3), IsOpen 𝒪 ∧
      {z : ℝ × E3 | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} = 𝒪 ∩ Icc 0 1 ×ˢ univ ∧
      ContinuousOn Finv {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Finv (τ, F τ y) = y := by sorry
/-- **Lemma 3.3** for families of injective maps. Unconditional (invariance of domain is proved in the library). -/
theorem lemma_3_3_injective {U : Set E3} (hU : IsOpen U)
    {F : ℝ → E3 → E3} (hF : ContinuousOn (fun z : ℝ × E3 => F z.1 z.2) (Icc 0 1 ×ˢ U))
    (hi : ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) U) :
    ∃ (𝒪 : Set (ℝ × E3)) (Finv : ℝ × E3 → E3), IsOpen 𝒪 ∧
      {z : ℝ × E3 | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} = 𝒪 ∩ Icc 0 1 ×ˢ univ ∧
      ContinuousOn Finv {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Finv (τ, F τ y) = y := by sorry
/-- **Lemma 3.5 (a) and (b)**: clean steps exist between any two points of the track interval, with a scale `r'` that depends only on `r` and the motion.
Unconditional. -/
theorem lemma_3_5 {K : Set E3} {κ p₀ U H w α β} (h : IsTrackedMotion K κ p₀ U H w α β) {r : ℝ}
    (hr : 0 < r) : ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ →
      ∃ Ua G u, IsCleanStep K κ v₀ v₁ Ua G u ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        ball (κ (u τ)) r' ⊆ G τ '' Ua ∧ ∀ y ∈ Ua, G τ y ∈ ball (κ (u τ)) r' → y ∈ ball (κ v₀) r := by sorry
/-- **Theorem 3.6 (small loops contract).** (`LoopInputs` contains the Poincaré conjecture (T10), used for the irreducibility of `A`; the variant of Remark 7.4
that avoids it is not formalized.) Every loop in `B(a, ρ) ∖ K` with linking number `0` with `K` (null-homologous in `ℝ³ ∖ K`) is null-homotopic in `B(a, r) ∖
K`. Proved from `LoopInputs`. -/
theorem theorem_3_6 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K, ∀ ω : C(S1, ↥(ball (κ v₀) ρ \ K)),
        NullHomologous ((incl fun _ h => h.2 : C(↥(ball (κ v₀) ρ \ K), ↥(Kᶜ))).comp ω) →
        ((incl hs).comp ω).Nullhomotopic := by sorry
/-- **Theorem 3.6**, last sentence: `ℝ³ ∖ K` is 1-ALG at `a`. Proved from `LoopInputs`. -/
theorem theorem_3_6_oneALG (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    {κ p₀ U F w α β} (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) :
    OneALG K (κ v₀) := by sorry
/-! ### Section 4 -/
/-- **§4.1, orientation**: the maps of a clean step preserve orientation. Unconditional. -/
theorem sec_4_1_orientation {K : Set E3} {κ v₀ v₁ Ua G u} (h : IsCleanStep K κ v₀ v₁ Ua G u) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ua, OrientationPreservingAt (G τ) y := by sorry
/-- **§4.1, equation (translate)**: after a change of the coordinate `κ` that fixes `v₀`, `v₁` and the arc `κ [v₀, v₁]`, the gluing map `h = G 1` is `κ v ↦ κ (v
+ L)` near `v₀`. Unconditional. -/
theorem sec_4_1_translate {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ)
    {v₀ v₁ Ua G u} (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) :
    ∃ (κ' : ℝ → E3) (u' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ IsCoord K κ' ∧ κ' v₀ = κ v₀ ∧ κ' v₁ = κ v₁ ∧
      κ' '' Icc v₀ v₁ = κ '' Icc v₀ v₁ ∧ IsCleanStep K κ' v₀ v₁ Ua G u' ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, κ' (u' τ) = κ (u τ)) ∧
      ∀ v, |v - v₀| < δ → κ v = κ' v ∧ κ v ∈ Ua ∧ G 1 (κ' v) = κ' (v + (v₁ - v₀)) := by sorry
/-- **Lemma 4.1 (tube).** Unconditional. -/
theorem lemma_4_1 {K : Set E3} (hK : IsCompact K) {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ v, |v - v₀| < δ → κ v ∈ Ua ∧ G 1 (κ v) = κ (v + (v₁ - v₀))) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hs : κ '' Icc v₀ v₁ ⊆ Ω) :
    ∃ e O θ, O ⊆ Ω ∧ IsTube K κ v₀ v₁ Ua (G 1) e O θ := by sorry
/-- **Lemma 4.3.** `X` is an orientable 3-manifold, `P` a local homeomorphism with `P⁻¹(K̂) = O ∩ K`, `θ` induces `θ̂ : X → ℝ/Lℤ`, and `θ̂` maps the simple
closed curve `K̂` homeomorphically onto `ℝ/Lℤ` (`q` is the inverse). Unconditional. -/
theorem lemma_4_3 {K : Set E3} {κ : ℝ → E3} (hκ : IsCoord K κ) {v₀ v₁ Ua G u}
    (h : IsCleanStep K κ v₀ v₁ Ua G u) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2) {e O θ}
    (t : IsTube K κ v₀ v₁ Ua (G 1) e O θ)
    (ht : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), G 1 (κ v) = κ (v + (v₁ - v₀))) :
    let P := closedUpProj O {x ∈ O | |θ x - v₀| < e} (G 1)
    Manifold3 (ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)) ∧
    Orientable3 (ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)) ∧
    IsLocalHomeomorph P ∧
    (∀ x : O, P x ∈ P '' {y | (y : E3) ∈ K} ↔ (x : E3) ∈ K) ∧
    P '' {y | (y : E3) ∈ K} = P '' {y | (y : E3) ∈ κ '' Icc v₀ v₁} ∧
    ∃ th : C(ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1), AddCircle (v₁ - v₀)),
      (∀ x : O, th (P x) = (θ x : AddCircle (v₁ - v₀))) ∧
      ∃ q : C(AddCircle (v₁ - v₀), ClosedUp O {x ∈ O | |θ x - v₀| < e} (G 1)),
        range q = P '' {y | (y : E3) ∈ K} ∧ ∀ s, th (q s) = s := by sorry
/-- **Section 4, summary** (Lemmas 4.1, 4.3, 4.4, 4.6): every short clean step of the motion can be closed up. For each `r` there is `r'` such that if `v₀ < v₁`
in `[α, β]` and `diam κ [v₀, v₁] < r'/2`, all the data of `Closing` exist, for the arc `κ [v₀, v₁]`. The structure records the conclusions of the lemmas; that
`X` is the space of Definition 4.2, and the formulas for `T` and `Φ`, are in the proof, not in the statement. Unconditional. -/
theorem section_4_closing {K : Set E3} (hK : IsCompact K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ v₀ ∈ Icc α β, ∀ v₁ ∈ Icc α β, v₀ < v₁ → diam (κ '' Icc v₀ v₁) < r' / 2 →
      ∃ c : Closing K (κ v₀) r, c.arc = κ '' Icc v₀ v₁ := by sorry
/-- **Equation (alpha) of §4.5.** If `c` is a loop in `V ∖ K` with linking number `1`, the swept torus `f(s, τ) = T(c s, τ)` satisfies `⟨ν, f_*[𝕋²]⟩ = ± 1`:
here `Π ∘ f : 𝕋² → 𝕋²` is the identity on `H₂`. Proved from `TorusH2`. -/
theorem eq_4_alpha (HT : TorusH2) {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)
    {lam : C(↥(Kᶜ), S1)} (ω : C(S1, ball a c.ρ₀)) (hω : ∀ s, (ω s : E3) ∉ K)
    (h1 : HasDegree lam ⟨fun s => ⟨ω s, hω s⟩, by fun_prop⟩ 1) :
    ∃ f : C(Torus, ↥(c.Khatᶜ)), (∀ s τ, (f (s, τ) : c.X) = c.T (ω s, τ)) ∧
      ∀ x, H2map ((c.Pi lam).comp f) x = x := by sorry
/-! ### Section 5 -/
/-- **Lemma 5.2.** Every neighbourhood of `K̂` contains arbitrarily small deep ones. Proved from (T5) and `TorusH2` (for `H₂(S¹) = 0`). -/
theorem lemma_5_2 (H5 : SmallRegions) (HT : TorusH2) {K : Set E3} {a : E3} {r : ℝ}
    (c : Closing K a r) {N : Set c.X} (hN : c.IsNbhd N) {U : Set c.X}
    (hU : IsOpen U) (hKU : c.Khat ⊆ U) : ∃ N' ⊆ U, c.IsNbhd N' ∧ c.Deep N' N := by sorry
/-- **Proposition 5.3.** Proved from `LoopInputs`. -/
theorem prop_5_3 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam) {N₁ N₂ : Set c.X}
    (h₁ : c.IsNbhd N₁) (h₂ : c.IsNbhd N₂) (hd : c.Deep N₂ N₁) :
    ∃ e W, c.IsTorusNbhd lam e W ∧ W ⊆ interior N₁ ∧ ∀ x, (e x : c.X) ∈ interior N₂ := by sorry
/-! ### Section 6 -/
/-- **Lemma 6.1.** The path `ζ` of `y₀` commutes in `π₁(X ∖ K̂)` (indeed in any subspace that contains the image of `T`) with every loop `P ∘ ω`, `ω` a loop in
`V ∖ K` at `y₀`. Unconditional: for a map `f` of `B × S¹`, the loops `f(ω, 0)` and `f(y₀, ·)` commute. -/
theorem lemma_6_1 {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] (f : C(B × S1, Y)) (y : B)
    (ω : Path y y) : Commute (piClass (ω.map (f := fun x => f (x, 0)) (by fun_prop)))
      (piClass (loopPath ⟨fun s => f (y, s), by fun_prop⟩)) := by sorry
/-- **Proposition 6.2**, consequence form: for `x ∈ N_* ∖ K̂` there is a subgroup `Λₓ` of `π₁(M₀, x)`, `M₀ = int N₀ ∖ K̂`, that contains the image of `π₁(N_* ∖
K̂, x)` and has a central element `ζₓ` with `θ(ζₓ) = 1`. Proved from (T5) alone. -/
theorem prop_6_2 (H5 : SmallRegions) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3}
    (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) : ∃ (Ns : Set c.X) (hs : Ns ⊆ interior N₀), c.IsNbhd Ns ∧
      ∀ x : ↥(Ns \ c.Khat), ∃ (Λ : Subgroup (FundamentalGroup ↥(interior N₀ \ c.Khat)
          (incl (diff_subset_diff_left hs) x)))
        (ζ : Path (incl (diff_subset_diff_left hs) x) (incl (diff_subset_diff_left hs) x)),
        (FundamentalGroup.map (incl (diff_subset_diff_left hs)) x).range ≤ Λ ∧ piClass ζ ∈ Λ ∧
        (∀ g ∈ Λ, Commute g (piClass ζ)) ∧ Winds (c.thetaHat.comp (inclTop _)) ζ 1 := by sorry
/-! ### Section 7 -/
/-- **Proposition 7.1.** For the choices of §7.1 let `A = W ∖ int W'`. Then `A` is a path connected region and `(ℓ, θ) : π₁(A) → ℤ²` (`= π₁(𝕋²)`) is an
isomorphism. Proved from `LoopInputs`. -/
theorem prop_7_1 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X} (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => IsRegion (W \ interior W') ∧ IsPathConnected (W \ interior W') ∧
      ∃ hA : W \ interior W' ⊆ c.Khatᶜ, ∀ x,
        Function.Bijective (FundamentalGroup.map ((c.Pi lam).comp (incl hA)) x) := by sorry
/-- **Remark 7.3.** For the choices of §7.1, `A` is irreducible. Proved from `LoopInputs`. -/
theorem remark_7_3 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X} (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => IrreducibleRegion (W \ interior W') := by sorry
/-- **Corollary 7.5.** For the choices of §7.1, `A ≅ 𝕋² × [0,1]`. Proved from `LoopInputs` and `AnnulusBundles`. -/
theorem cor_7_5 (H : LoopInputs) (HB : AnnulusBundles) {K : Set E3} (hK : IsSimpleClosedCurve K)
    {a : E3} (ha : a ∈ K) {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) :
    c.ForChoices lam N₀ fun W W' => Nonempty (↥(W \ interior W') ≃ₜ Torus × I) := by sorry
/-- **Remark 7.6 (the strongest form of Theorem 3.6).** The image of `π₁(B(a, ρ) ∖ K, y) → π₁(B(a, r) ∖ K, y)` is infinite cyclic. Proved from `LoopInputs`. -/
theorem remark_7_6 (H : LoopInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {κ p₀ U F w α β}
    (h : IsTrackedMotion K κ p₀ U F w α β) {v₀ : ℝ} (hv : v₀ ∈ Icc α β) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ hs : ball (κ v₀) ρ \ K ⊆ ball (κ v₀) r \ K, ∀ y : ↥(ball (κ v₀) ρ \ K),
      Nonempty ((FundamentalGroup.map (incl hs) y).range ≃* Multiplicative ℤ) := by sorry
/-! ### Section 8 -/
/-- **Lemma 8.1.** Every `W` as in (iii) of §7.1 is a solid torus. Proved from `MainInputs`. -/
theorem lemma_8_1 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) {a : E3} (ha : a ∈ K)
    {r : ℝ} (c : Closing K a r) {lam : C(↥(Kᶜ), S1)} (hl : IsLinkingClass K lam) {N₀ : Set c.X}
    (h₀ : c.IsNbhd N₀) :
    ∃ Ns : Set c.X, c.IsNbhd Ns ∧ Ns ⊆ interior N₀ ∧ ∀ N₁ ⊆ Ns, c.IsNbhd N₁ → c.Deep N₁ N₀ →
      ∀ e W, c.IsTorusNbhd lam e W → W ⊆ interior N₁ → Nonempty (W ≃ₜ SolidTorus) := by sorry
/-! ### Section 9 -/
/-- **Corollary 9.1.** Wild points are pinned; if every point of `K` is wild, in particular if `K` has a wild point and is ambiently homogeneous, every
`K`-preserving isotopy is the identity on `K`. Proved from `MainInputs`. -/
theorem cor_9_1 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K) (F : KIsotopy K) :
    (∀ w ∈ Wild K, ∀ t, F.at t w = w) ∧
    ((K ⊆ Wild K ∨ ((Wild K).Nonempty ∧ AmbientlyHomogeneous K)) → ∀ t, ∀ x ∈ K, F.at t x = x) := by sorry
/-- **Corollary 9.3.** The orbits on `K` of the group of all `F₁` are the single wild points and the components of `K ∖ Wild(K)`. Proved from `MainInputs` and
`TubularNeighborhood`. -/
theorem cor_9_3 (H : MainInputs) (HT : TubularNeighborhood) {K : Set E3}
    (hK : IsSimpleClosedCurve K) {x : E3} (hx : x ∈ K) :
    (x ∈ Wild K → {y | ∃ F : KIsotopy K, F.at 1 x = y} = {x}) ∧
    (x ∉ Wild K → {y | ∃ F : KIsotopy K, F.at 1 x = y} = connectedComponentIn (K \ Wild K) x) := by sorry
/-- **Corollary 9.3**, second part: an ambiently homogeneous `K` is either tame, and all of `Homeo₊(K)` is realized by isotopies, or has a wild point, and every
`K`-preserving isotopy is the identity on `K`. Proved from `MainInputs`, `TubularNeighborhood` and (T6). -/
theorem cor_9_3_homogeneous (H : MainInputs) (HT : TubularNeighborhood) (H6 : LocallyFlatIsTame)
    {K : Set E3} (hK : IsSimpleClosedCurve K) (ha : AmbientlyHomogeneous K) :
    (Tame K ∧ ∀ g : K ≃ₜ K, PreservesCircleOrientation g →
        ∃ F : KIsotopy K, ∀ x : K, F.at 1 x = g x) ∨
      ((Wild K).Nonempty ∧ ∀ (F : KIsotopy K) (t), ∀ x ∈ K, F.at t x = x) := by sorry
/-- **Corollary 9.4, first part of the proof: toroidal knots with non-concentric tori are wild.** If `T 0 ⊃ T 1 ⊃ ⋯` are tame solid tori, each in the interior
of the previous one, no two of them concentric (`T i ∖ int T j ≇ 𝕋² × [0,1]` for `i < j`), and `⋂ T i` is a simple closed curve, then it has a wild point.
Proved from `TubularNeighborhood` and `WaldhausenProduct`. -/
theorem cor_9_4_wild (HT : TubularNeighborhood) (HW : WaldhausenProduct) (T : ℕ → Set E3)
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hc : ∀ i j, i < j → ¬ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I))
    (hK : IsSimpleClosedCurve (⋂ i, T i)) : (Wild (⋂ i, T i)).Nonempty := by sorry
/-- **Corollary 9.4 (toroidal knots).** Proved from `MainInputs`, `TubularNeighborhood` and `WaldhausenProduct`. -/
theorem cor_9_4 (H : MainInputs) (HT : TubularNeighborhood) (HW : WaldhausenProduct)
    (T : ℕ → Set E3)
    (hT : ∀ i, IsSolidTorus (T i)) (hn : ∀ i, T (i + 1) ⊆ interior (T i))
    (hc : ∀ i j, i < j → ¬ Nonempty (↥(T i \ interior (T j)) ≃ₜ Torus × I))
    (hK : IsSimpleClosedCurve (⋂ i, T i)) :
    ¬ IsotopicallyHomogeneous (⋂ i, T i) ∧ (AmbientlyHomogeneous (⋂ i, T i) →
      ∀ (F : KIsotopy (⋂ i, T i)) (t), ∀ x ∈ ⋂ i, T i, F.at t x = x) := by sorry
/-- **Corollary 9.5.** If `K` pierces no disk, every `K`-preserving isotopy is the identity on `K`. Proved from `MainInputs`. -/
theorem cor_9_5 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hp : ∀ p ∈ K, ¬ PiercesDiskAt K p) (F : KIsotopy K) : ∀ t, ∀ x ∈ K, F.at t x = x := by sorry
/-- **Corollary 9.6**, for one path. `K` wild at every point, `γ` a nonconstant path in `Homeo(K)`: no jointly continuous family `s t` of homeomorphisms of `ℝ³`
preserving `K` (with jointly continuous inverses) restricts to `γ t`. Proved from `MainInputs`. -/
theorem cor_9_6 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : ∀ p ∈ K, p ∈ Wild K) (γ : I → K ≃ₜ K) (hγ : ∃ t x, γ t x ≠ γ 0 x) :
    ¬ ∃ s : I → E3 ≃ₜ E3, Continuous (fun z : I × E3 => s z.1 z.2) ∧
      Continuous (fun z : I × E3 => (s z.1).symm z.2) ∧ (∀ t, s t '' K = K) ∧
      ∀ t (x : K), s t x = γ t x := by sorry
/-- **Corollary 9.6.** `K` wild at every point, `Γ ⊆ Homeo(K)` (with the compact-open topology) containing a nonconstant path `γ`: there is no continuous `s : Γ
→ 𝓗 = {h ∈ Homeo(ℝ³) : h(K) = K}` with `s(g)|_K = g` for all `g ∈ Γ`. Proved from `MainInputs`. -/
theorem cor_9_6_group (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : ∀ p ∈ K, p ∈ Wild K) (Γ : Set (K ≃ₜ K)) (γ : I → Γ)
    (hγc : Continuous fun z : I × K => (γ z.1).1 z.2) (hγ : ∃ t x, (γ t).1 x ≠ (γ 0).1 x) :
    letI : TopologicalSpace (K ≃ₜ K) :=
      .induced (fun g => (⟨g, g.continuous⟩ : C(K, K))) inferInstance
    ¬ ∃ s : Γ → KHomeo K, Continuous s ∧ ∀ (g : Γ) (x : K), (s g).1 x = g.1 x := by sorry
/-- **Corollary 9.7.** For `K` ambiently homogeneous with a wild point, the set of path components of `𝓗` has the cardinality of the continuum, and no point `h`
of `𝓗` has a neighbourhood contained in its path component; so `𝓗` is not locally path connected at any point. Proved from `MainInputs`. (The sentence about
Bothe's knot is not included.) -/
theorem cor_9_7 (H : MainInputs) {K : Set E3} (hK : IsSimpleClosedCurve K)
    (hw : (Wild K).Nonempty) (ha : AmbientlyHomogeneous K) :
    Cardinal.mk (ZerothHomotopy (KHomeo K)) = Cardinal.continuum ∧
      ∀ h : KHomeo K, pathComponent h ∉ 𝓝 h := by sorry
/-- **Corollary 9.8.** A topological group `𝒢` acts continuously on `M`, `K` is an invariant 1-manifold; a non-endpoint moved by an element of the path
component of `1` is a locally flat point. Proved from `MainInputs`. -/
theorem cor_9_8 (H : MainInputs) {𝒢 M : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [TopologicalSpace M] [Manifold3 M] [MulAction 𝒢 M] [ContinuousSMul 𝒢 M] {K : Set M}
    (hK : IsOneManifold K) (hinv : ∀ g : 𝒢, ∀ x ∈ K, g • x ∈ K) {p : M} (hp : IsInteriorPoint K p)
    {g : 𝒢} (hg : Joined 1 g) (hm : g • p ≠ p) : LocallyFlatAt K p := by sorry
/-- **Corollary 9.8**, last sentence: an orbit of a path connected group that is a nondegenerate 1-manifold is locally flat at every point. Proved from
`MainInputs`. -/
theorem cor_9_8_orbit (H : MainInputs) {𝒢 M : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [PathConnectedSpace 𝒢] [TopologicalSpace M] [Manifold3 M] [MulAction 𝒢 M]
    [ContinuousSMul 𝒢 M] (x : M) (hK : IsOneManifold (MulAction.orbit 𝒢 x))
    (hn : (MulAction.orbit 𝒢 x).Nontrivial) : ∀ p ∈ MulAction.orbit 𝒢 x,
      LocallyFlatAt (MulAction.orbit 𝒢 x) p := by sorry
/-- **Corollary 9.9 (laminations).** `C ∩ D` is parametrized by `χ : Z × (-1,1) → D ∩ C`, `Z` totally disconnected; if a motion for `C` moves `p = χ(z₀, 0)`,
the local leaf of `p` is locally flat at `p`. Proved from `MainInputs`. -/
theorem cor_9_9 (H : MainInputs) {M : Type*} [TopologicalSpace M] [Manifold3 M] {C D : Set M}
    (hD : IsOpen D) {Z : Type*} [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
    (χ : (Z × ↥(Ioo (-1 : ℝ) 1)) ≃ₜ ↥(D ∩ C)) (z₀ : Z)
    (hm : LocallyMovable C (χ (z₀, ⟨0, by norm_num⟩) : M)) :
    LocallyFlatAt (range fun s : ↥(Ioo (-1 : ℝ) 1) => (χ (z₀, s) : M)) (χ (z₀, ⟨0, by norm_num⟩)) := by sorry
/-! ### Section 10 -/
/-- **Lemma 10.1.** `m ≥ 3`, `α ⊂ ℝᵐ` an arc whose complement is not simply connected: every open `V ⊇ α` contains a loop in `V ∖ α` that is not null-homotopic
in `ℝᵐ ∖ α`. Unconditional. -/
theorem lemma_10_1 {m : ℕ} (hm : 3 ≤ m)
    {α : Set (EuclideanSpace ℝ (Fin m))} (hα : IsArc α) (h1 : ¬ SimplyConnectedSpace ↥(αᶜ))
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V) (hαV : α ⊆ V) :
    ∃ (a : ↥(αᶜ)) (p : Path a a), (∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ V) ∧
      ¬ p.Homotopic (Path.refl a) := by sorry
end Paper
end BingProblem
