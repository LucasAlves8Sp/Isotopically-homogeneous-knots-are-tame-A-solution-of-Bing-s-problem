module

public import BingProblem.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Outside theorems, stated as explicit hypotheses

Each published theorem that the formalized part of the paper uses, and that is neither in Mathlib nor
proved here, is a named `Prop`. None is an axiom: every theorem that depends on one takes it as an argument. The labels (T1)–(T10) are those of
Table 1 of the paper. The ledger `reports/ledger.md` records sources, uses and review verdicts. -/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

/-! ### Inputs of Theorem 3.6 -/

/-- `H₁(ℝ³ ∖ K) ≅ ℤ` for every simple closed curve `K`, with the isomorphism represented by a map to
the circle. Source: Hatcher, *Algebraic Topology*, Prop. 2B.1(b) (`H₁(S³ ∖ K) ≅ ℤ`), and `Hom(H₁(Y),
ℤ) = H¹(Y; ℤ) = [Y, S¹]` (loc. cit., Thm. 4.57, for the manifold `Y = ℝ³ ∖ K`). -/
def KnotComplementH1 : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K → ∃ lam : C(↥(Kᶜ), S1), IsLinkingClass K lam

/-- `H₁(ℝ³ ∖ C) = 0` for every arc `C`. Source: Hatcher, Prop. 2B.1(a). -/
def ArcComplementH1 : Prop :=
  ∀ C : Set E3, IsArc C → ∀ ω : C(S1, ↥(Cᶜ)), NullHomologous ω

/-- **(T5)** Small compact regions. Every compact connected nonempty subset `C` of a 3-manifold has
arbitrarily small neighbourhoods that are regions with connected interior. Source: Moise 1952, Bing
1959 (3-manifolds are triangulable); take a regular neighbourhood, in a fine subdivision, of the
finite subcomplex carried by the simplices that meet `C` (connected, because `C` is). Its boundary
is a closed PL surface, hence bicollared. -/
def SmallRegions : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X] (C U : Set X), IsCompact C → IsConnected C →
    IsOpen U → C ⊆ U → ∃ N : Set X, IsRegion N ∧ C ⊆ interior N ∧ N ⊆ U ∧ IsConnected (interior N)

/-- The loop `t ↦ (m t, n t)` on the torus. -/
def torusLoop (m n : ℤ) : C(S1, Torus) := ⟨fun t => (m • t, n • t), by fun_prop⟩

/-- The first and second coordinate of the torus, as classes in `H¹`. -/
def pr1 : C(Torus, S1) := ⟨Prod.fst, continuous_fst⟩
/-- See `pr1`. -/
def pr2 : C(Torus, S1) := ⟨Prod.snd, continuous_snd⟩

/-- **`H₂` of the torus.** (i) `H₂(𝕋²) ≅ ℤ`. (ii) If `F : 𝕋² → 𝕋²` has degrees `a, b` on the first
generator loop and `c, d` on the second, then `F_* = (a d - b c) · id` on `H₂(𝕋²)`. (iii) Maps `S² →
𝕋²` are zero on `H₂`. Source: Hatcher, Examples 2.3 and 3.7 (the cup product of the torus: a map
multiplies the top class by the determinant on `H¹`), Prop. 1.33 (maps `S² → 𝕋²` lift to `ℝ²`). -/
def TorusH2 : Prop :=
  Nonempty (H2 Torus ≃ₗ[ℤ] ℤ) ∧
  (∀ (F : C(Torus, Torus)) (a b c d : ℤ),
    HasDegree (pr1.comp F) (torusLoop 1 0) a → HasDegree (pr2.comp F) (torusLoop 1 0) b →
    HasDegree (pr1.comp F) (torusLoop 0 1) c → HasDegree (pr2.comp F) (torusLoop 0 1) d →
    ∀ x, H2map F x = (a * d - b * c) • x) ∧
  ∀ (s : C(S2, Torus)) (x), H2map s x = 0

/-- **(T2)** Equality of the singular and the Thurston norm, in the form used: if `Y` is a compact
region in an orientable 3-manifold, the class in `H₂(Y)` of a map of a torus is represented by a
disjoint union of embedded (bicollared) tori `e i` and spheres `s j` in the interior of `Y`. Source:
Gabai, *Foliations and the topology of 3-manifolds* (1983), Cor. 6.18; Person 1993. For closed `Y` the
class has singular norm `0`, hence Thurston norm `0`, so it is represented by an embedded surface
without components of negative Euler characteristic. Lemma 2.3 of the paper deduces the case with
boundary from the closed case (doubling, cut and paste); that proof is not formalized, so this
hypothesis is the case of Lemma 2.3 in which the class is that of one torus. -/
def TorusNormZero : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (Y : Set X), IsRegion Y →
    ∀ f : C(Torus, Y), ∃ (m n : ℕ) (e : Fin m → C(Torus, Y)) (s : Fin n → C(S2, Y)),
      (∀ i, Bicollared (fun x => (e i x : X)) ∧ ∀ x, (e i x : X) ∈ interior Y) ∧
      (∀ j, Bicollared (fun x => (s j x : X)) ∧ ∀ x, (s j x : X) ∈ interior Y) ∧
      (∀ i i', i ≠ i' → Disjoint (range (e i)) (range (e i'))) ∧
      (∀ j j', j ≠ j' → Disjoint (range (s j)) (range (s j'))) ∧
      (∀ i j, Disjoint (range (e i)) (range (s j))) ∧
      ∀ x, ∃ y : Fin n → H2 S2, H2map f x = ∑ i, H2map (e i) x + ∑ j, H2map (s j) (y j)

/-- **Intersection numbers.** Let `e` be a bicollared torus in the interior of a region `N` of an
orientable 3-manifold, with collar `c`, and suppose that its class in `H₂(N)` is zero. Then its
intersection number with every closed curve, and with every arc in `N` with ends on `∂N`, is zero.
Hence no such curve crosses it exactly once: (i) the two sides `c (s, 1)`, `c (s, -1)` are not
joined by a path in `N` off the torus; (ii) they are not both joined to `∂N` by such paths. Source:
Poincaré–Lefschetz duality, `H₂(N) × H₁(N, ∂N) → ℤ` (Hatcher, Thm. 3.43 and pp. 249–254); the
pairing with a surface is the signed count of transverse intersections. -/
def IntersectionPairing : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (N : Set X), IsRegion N →
    ∀ (e : C(Torus, N)) (c : Torus × ℝ → X), IsOpenEmbedding c → (∀ s, c (s, 0) = e s) →
      range c ⊆ interior N → (∀ x, H2map e x = 0) →
      ∀ s, ¬ JoinedIn (N \ range fun x => (e x : X)) (c (s, 1)) (c (s, -1)) ∧
        ¬ ∃ z ∈ frontier N, ∃ z' ∈ frontier N,
          JoinedIn (N \ range fun x => (e x : X)) (c (s, 1)) z ∧
          JoinedIn (N \ range fun x => (e x : X)) (c (s, -1)) z'

/-- **(T4)** "Half lives, half dies": for a compact orientable 3-manifold `W` the kernel of `H₁(∂W;
ℚ) → H₁(W; ℚ)` has half the dimension of `H₁(∂W; ℚ)`. Two consequences are used: (i) if `∂W` is one
torus, some loop `(m, n) ≠ (0, 0)` on it is null-homologous in `W`; (ii) if `W` is simply connected,
no component of `∂W` is a torus. Source: Hatcher, *Notes on basic 3-manifold topology*, Lemma
3.5. -/
def HalfLivesHalfDies : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X →
    ∀ (W : Set X), IsRegion W → IsPathConnected W → ∀ (e : C(Torus, W)), IsEmbedding e →
      ((range fun x => (e x : X)) = frontier W → ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧
        NullHomologous (e.comp (torusLoop m n))) ∧
      ((range fun x => (e x : X)) ⊆ frontier W → ¬ SimplyConnectedSpace W)

/-- **(T8)** Let `C` be a nonempty compact connected subset of an orientable 3-manifold `X`. Then
`H₃(X, X ∖ C) ≅ ℤ`, and a class is determined by its local value at one point of `C`. With `g = ∂γ ∈
H₂(X ∖ C)`, `γ` a generator, this gives: (i) the kernel of `H₂(X ∖ C) → H₂(X)` is generated by `g`
(exact sequence of the pair); (ii) if `W` is a region with `C ⊆ int W` whose boundary is an embedded
torus `e`, then `e_*` takes each generator of `H₂(𝕋²)` to `± g` (because `∂[W, ∂W] = [∂W]`). Source:
Hatcher, Lemma 3.27, Thm. 3.43 (fundamental class of `(W, ∂W)`). -/
def LocalOrientationClass : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (C : Set X), IsCompact C →
    IsConnected C → ∃ g : H2 ↥(Cᶜ),
      (∀ z : H2 ↥(Cᶜ), H2map (inclTop (Cᶜ)) z = 0 → ∃ n : ℤ, z = n • g) ∧
      ∀ (W : Set X), IsRegion W → C ⊆ interior W → ∀ e : C(Torus, ↥(Cᶜ)), IsEmbedding e →
        (range fun x => (e x : X)) = frontier W →
        ∀ x : H2 Torus, Submodule.span ℤ {x} = ⊤ → H2map e x = g ∨ H2map e x = -g

/-- A region `A` is **irreducible** if every bicollared 2-sphere in its interior bounds a ball in
`A`. -/
def IrreducibleRegion {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ s : C(S2, X), Bicollared s → range s ⊆ interior A →
    ∃ B ⊆ A, IsRegion B ∧ frontier B = range s ∧ Nonempty (B ≃ₜ Ball3)

/-- **(T9), first part: splitting along a sphere** (van Kampen). Let `s` be a bicollared 2-sphere in
the interior of a path connected region `A`, `x ∈ A`. Either it separates `A` into two path
connected regions `A₁`, `A₂` with common part the sphere, the rest of `∂A` being divided between
them, and `π₁(A) ≅ π₁(A₁) * π₁(A₂)`; or it does not separate, and `π₁(A) ≅ G * ℤ` for some group
`G`. Source: Hatcher, *Algebraic Topology*, Thm. 1.20 (van Kampen; `S²` is simply connected);
Hempel, *3-Manifolds*, Ch. 3. -/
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

/-- **(T10)** Poincaré conjecture, for manifolds bounded by a sphere: a simply connected region
whose boundary is one 2-sphere is a ball. Source: Perelman 2002–03 (cap off with a ball to get a
closed simply connected 3-manifold, which is `S³`; the complement of an open bicollared ball in `S³`
is a ball, by Brown's Schoenflies theorem). -/
def PoincareBall : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X] (B : Set X), IsRegion B →
    SimplyConnectedSpace B → (∃ s : C(S2, X), IsEmbedding s ∧ range s = frontier B) →
      Nonempty (B ≃ₜ Ball3)

/-- A **compact surface with boundary**: compact, locally homeomorphic to open subsets of the closed
half plane. -/
def IsCompactSurface (F : Type*) [TopologicalSpace F] : Prop :=
  CompactSpace F ∧ T2Space F ∧ SecondCountableTopology F ∧
    ∀ x : F, ∃ (A : Set F) (O : Set (EuclideanSpace ℝ (Fin 2))), IsOpen A ∧ x ∈ A ∧ IsOpen O ∧
      Nonempty (A ≃ₜ ↥(O ∩ {v | 0 ≤ v 1}))

/-- The surface `F` has nonempty boundary: some point has no neighbourhood homeomorphic to the
plane. -/
def SurfaceHasBoundary (F : Type*) [TopologicalSpace F] : Prop :=
  ∃ x : F, ¬ ∃ A : Set F, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- `p : A → S¹` is a fibre bundle with fibre `F`. -/
def IsBundle {A F : Type*} [TopologicalSpace A] [TopologicalSpace F] (p : A → S1) : Prop :=
  ∀ b : S1, ∃ t : Bundle.Trivialization F p, b ∈ t.baseSet

/-- The boundary of `A` is a nonempty disjoint union of finitely many embedded tori. -/
def ToralBoundary {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ (k : ℕ) (e : Fin (k + 1) → C(Torus, X)), (∀ i, IsEmbedding (e i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))) ∧ frontier A = ⋃ i, range (e i)

/-- **(T3)** Stallings' fibration theorem. Let `A` be a connected irreducible region in an
orientable 3-manifold whose boundary is a nonempty union of tori, and let `φ : A → S¹` be a map such
that `φ_* : π₁(A, x) → π₁(S¹) = ℤ` is onto with finitely generated kernel `Q ≇ ℤ/2`. Then `A` is a
fibre bundle over `S¹` whose projection `p` induces the same homomorphism, and whose fibre is a
compact connected surface `F` with nonempty boundary (`∂A ≠ ∅` is a bundle with fibre `∂F`) and
`π₁(F) ≅ Q`. Source: Stallings 1962, in the form of Hempel, *3-Manifolds*, Thm. 11.6
(aspherical boundary; tori are aspherical). Wording taken from the paper; source not opened. -/
def StallingsFibration : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → IrreducibleRegion A → ToralBoundary A →
    ∀ (φ : C(A, S1)) (x : A), Function.Surjective (FundamentalGroup.map φ x) →
      Group.FG (FundamentalGroup.map φ x).ker →
      ¬ Nonempty ((FundamentalGroup.map φ x).ker ≃* Multiplicative (ZMod 2)) →
      ∃ (F : Type) (_ : TopologicalSpace F) (p : C(A, S1)) (y : F), IsCompactSurface F ∧
        PathConnectedSpace F ∧ SurfaceHasBoundary F ∧ IsBundle (F := F) p ∧ p.Homotopic φ ∧
        Nonempty (FundamentalGroup F y ≃* (FundamentalGroup.map φ x).ker)

/-- The fundamental group of a compact connected surface with nonempty boundary is free of finite
rank. Source: classification of surfaces; e.g. Hatcher, *Algebraic Topology*, §1.A and p. 52. -/
def SurfaceGroupsFree : Prop :=
  ∀ (F : Type) [TopologicalSpace F], IsCompactSurface F → PathConnectedSpace F →
    SurfaceHasBoundary F → ∀ y : F, ∃ n : ℕ, Nonempty (FundamentalGroup F y ≃* FreeGroup (Fin n))

/-- **Euler characteristic.** For a connected region `A` in an orientable 3-manifold whose boundary
is a nonempty disjoint union of tori, `H₁(A)` and `H₂(A)` are finitely generated and `rank H₁(A) =
rank H₂(A) + 1`. Source: `χ(A) = ½ χ(∂A) = 0` (Hatcher, *Algebraic Topology*, Cor. 3.37 applied to
the double), `H₃(A) = 0`. -/
def EulerCharTori : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → ToralBoundary A → ∀ x : A,
        Module.Finite ℤ (Additive (Abelianization (FundamentalGroup A x))) ∧
        Module.Finite ℤ (H2 A) ∧
        Module.finrank ℤ (Additive (Abelianization (FundamentalGroup A x))) =
          Module.finrank ℤ (H2 A) + 1

/-- The outside theorems used in the proof of Theorem 3.6 (small loops contract). They contain the
Poincaré conjecture (`PoincareBall`). -/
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

/-- **(T1)** Boyd–Wright: a simple closed curve in `ℝ³` whose complement is 1-ALG at each of its
points is tame, and so locally flat at each point. Source: Boyd–Wright, *A 1-ALG simple closed curve
in `E³` is tame*, Main Theorem, p. 646 (stated there for all 3-manifolds; only `ℝ³` is used). -/
def BoydWright : Prop :=
  ∀ J : Set E3, IsSimpleClosedCurve J → (∀ x ∈ J, OneALG J x) → ∀ x ∈ J, LocallyFlatAt J x

/-- **(T9), second part: compressing a torus** (a standard consequence of the loop theorem). Let `W`
be a path connected region in an orientable 3-manifold whose boundary is an embedded torus `e` such
that `e_*` is not injective on `π₁`. Then `W` is obtained from a path connected region `W₁` whose
boundary is a 2-sphere by attaching a 1-handle; so `π₁(W) ≅ π₁(W₁) * ℤ`, and `W` is a solid torus if
`W₁` is a ball. Source: Papakyriakopoulos 1957 (Dehn's lemma and the loop theorem), Hempel,
*3-Manifolds*, Thm. 4.2: there is a properly embedded disk whose boundary is essential, hence
nonseparating, on the torus; cut `W` along it. The orientable 1-handle is untwisted. -/
def TorusCompression : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (W : Set X), IsRegion W →
    IsPathConnected W → ∀ (e : C(Torus, W)) (s : Torus), IsEmbedding e →
      (range fun x => (e x : X)) = frontier W → ¬ Function.Injective (FundamentalGroup.map e s) →
      ∃ (W₁ : Set X) (y : W₁), IsRegion W₁ ∧ IsPathConnected W₁ ∧
        (∃ j : C(S2, X), IsEmbedding j ∧ range j = frontier W₁) ∧
        Nonempty (FundamentalGroup W (e s) ≃*
          Monoid.Coprod (FundamentalGroup W₁ y) (Multiplicative ℤ)) ∧
        (Nonempty (W₁ ≃ₜ Ball3) → Nonempty (W ≃ₜ SolidTorus))

/-- The outside theorems used in the proof of Theorem A. They contain `LoopInputs`, and so the
Poincaré conjecture. -/
structure MainInputs : Prop extends LoopInputs where
  boydWright : BoydWright
  torusCompression : TorusCompression

/-! ### Inputs of the consequences and of variants -/

/-- **(T6)** A locally flat simple closed curve in `ℝ³` is tame. Source: Bing, *Locally tame sets
are tame*, Ann. of Math. 59 (1954); Moise, Ann. of Math. 59 (1954). -/
def LocallyFlatIsTame : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K → (∀ p ∈ K, LocallyFlatAt K p) → Tame K

/-- **Tubular neighbourhoods.** Let `K ⊂ ℝ³` be a simple closed curve and `Ω = ℝ³ ∖ Wild(K)`. The
locally flat 1-manifold `J = K ∖ Wild(K)` has a closed tubular neighbourhood in `Ω`: a closed
embedding `φ : J × D² → Ω` with `φ(v, 0) = v`, mapping `J × int D²` onto an open set. Source: Moise
1954 (locally tame closed subsets of 3-manifolds are tame), and regular neighbourhoods of PL
1-manifolds (trivial disk bundles, since `J` consists of open arcs or is a circle in the orientable
`ℝ³`). A consequence of these; source not opened. -/
def TubularNeighborhood : Prop :=
  ∀ K : Set E3, IsSimpleClosedCurve K →
    ∃ φ : ↥(K \ Wild K) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ↥((Wild K)ᶜ),
      IsClosedEmbedding φ ∧ (∀ v, (φ (v, ⟨0, by simp⟩) : E3) = v) ∧
      IsOpen (φ '' {z | ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ < 1})

/-- **Annulus bundles.** A region in an orientable 3-manifold with exactly two boundary components,
both tori, that is a fibre bundle over `S¹` whose fibre is a compact connected surface with infinite
cyclic fundamental group and nonempty boundary, is `𝕋² × [0,1]`. Source: the fibre is an annulus or
a Möbius band (classification of surfaces); two boundary components and orientability leave the
annulus with monodromy isotopic to the identity (a standard consequence of these two facts; e.g.
Farb–Margalit, *A Primer on Mapping Class Groups*, Prop. 2.4). -/
def AnnulusBundles : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Manifold3 X], Orientable3 X → ∀ (A : Set X), IsRegion A →
    IsPathConnected A → ∀ e e' : C(Torus, X), IsEmbedding e → IsEmbedding e' →
      Disjoint (range e) (range e') → frontier A = range e ∪ range e' →
      ∀ (F : Type) [TopologicalSpace F] (p : C(A, S1)) (y : F), IsCompactSurface F →
        PathConnectedSpace F → SurfaceHasBoundary F → IsBundle (F := F) p →
        Nonempty (FundamentalGroup F y ≃* Multiplicative ℤ) → Nonempty (A ≃ₜ Torus × I)

end BingProblem
