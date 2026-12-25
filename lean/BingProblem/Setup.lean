module

public import BingProblem.Hypotheses
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# The objects of Sections 3–7

Coordinates on `K`, clean steps (Def. 3.4), the tube of Lemma 4.1, the closed-up manifold `X`
(Def. 4.2), the bundle `Closing` of everything that Section 4 constructs, neighbourhoods of `K̂`,
deep neighbourhoods (Def. 5.1), and the tori of Proposition 5.3. -/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

/-- A **coordinate on `K`**: a homeomorphism `κ` of `(-1, 1)` onto an open arc of `K` (continuous,
injective, and open as a map to `K`). -/
structure IsCoord (K : Set E3) (κ : ℝ → E3) : Prop where
  cont : ContinuousOn κ (Ioo (-1) 1)
  inj : InjOn κ (Ioo (-1) 1)
  image_open : ∀ A ⊆ Ioo (-1 : ℝ) 1, IsOpen A → ∃ O : Set E3, IsOpen O ∧ κ '' A = O ∩ K

/-- The motion of **Lemma 3.1**: a motion `(U, H)` of `p₀` whose track is `t ↦ κ (w t)` with `w t ∈
(-1/2, 1/2)`, and `w` runs over the interval `[α, β]` with `α < 0 < β`. -/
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

/-- **Definition 3.4 (clean step)** from `a = κ v₀` to `b = κ v₁`: a continuous family of open
embeddings `G τ : Uₐ → ℝ³`, `τ ∈ [0,1]`, with `G 0` the inclusion, `(G τ)⁻¹(K) = Uₐ ∩ K`, and `G τ a
= κ (u τ)` with `u τ ∈ [v₀, v₁]`, `u 0 = v₀`, `u 1 = v₁`. -/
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

/-- The conclusion of **Lemma 4.1**: a number `e`, an open set `O` around the arc `κ [v₀, v₁]` and a
function `θ` (defined and continuous on all of `ℝ³`) with (O1), (O2), (O3). Here `h` is the gluing
map `G 1` and `Uₐ` its domain. -/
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

/-- The gluing relation of Def. 4.2: `x ∼ h x` for `x ∈ Oₐ`, as the equivalence relation it
generates on `O`. -/
def glueSetoid (O Oa : Set E3) (h : E3 → E3) : Setoid O :=
  Relation.EqvGen.setoid fun x y => (x : E3) ∈ Oa ∧ (y : E3) = h x

/-- **Definition 4.2**: the closed-up space `X = O/(x ∼ h x, x ∈ Oₐ)`, with the quotient
topology. -/ def ClosedUp (O Oa : Set E3) (h : E3 → E3) : Type := Quotient (glueSetoid O Oa h)

instance (O Oa : Set E3) (h : E3 → E3) : TopologicalSpace (ClosedUp O Oa h) := inferInstanceAs
(TopologicalSpace (Quotient (glueSetoid O Oa h)))

/-- The projection `P : O → X`. -/
def closedUpProj (O Oa : Set E3) (h : E3 → E3) : C(O, ClosedUp O Oa h) :=
  ⟨Quotient.mk (glueSetoid O Oa h), continuous_quotient_mk'⟩

/-- **The output of Section 4**, for a point `a ∈ K` and a radius `r`: the closed-up manifold `X`,
the projection `P : O → X`, the closed curve `K̂ = P(O ∩ K)`, the map `θ̂ : X → ℝ/ℤ` (the paper's
`θ̂ : X → ℝ/Lℤ`, rescaled), the ball `V = B(a, ρ₀) ⊆ O`, the periodic family `T : V × ℝ/ℤ → X` and
the folding map `Φ : X → B(a, r)`, with the properties proved in Lemmas 4.3, 4.4 and 4.6. Sections
5–8 use nothing else about the construction. -/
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

/-- The pair `(ℓ, θ)`, as a map `Π : X ∖ K̂ → 𝕋²`. The class `ν = ℓ ∪ θ` is the pull-back of the
generator of `H²(𝕋²)` under `Π`. -/
def Pi (lam : C(↥(Kᶜ), S1)) : C(↥(c.Khatᶜ), Torus) := (c.ell lam).prodMk c.theta

/-- A **neighbourhood of `K̂`** in the special sense of Section 5: a region `N` with `K̂ ⊆ int N`,
`int N` connected, and `∂N ≠ ∅`. -/
structure IsNbhd (N : Set c.X) : Prop where
  region : IsRegion N
  sub : c.Khat ⊆ interior N
  conn : IsConnected (interior N)
  bdry : (frontier N).Nonempty

/-- **Definition 5.1**: `N'` is **deep** in `N`: `N' ⊆ int N` and `H₂(N') → H₂(int N)` is zero. -/
def Deep (N' N : Set c.X) : Prop :=
  ∃ h : N' ⊆ interior N, ∀ x, H2map (incl h) x = 0

/-- The conclusion of **Proposition 5.3**: `e` parametrizes a bicollared torus `S ⊂ X ∖ K̂` that
bounds the connected region `W ⊇ K̂` (`K̂ ⊆ int W`), and `(ℓ, θ) : H₁(S) → ℤ²` is an isomorphism
(stated as: `Π ∘ e : 𝕋² → 𝕋²` induces an isomorphism of `π₁(𝕋²) = ℤ²`). -/
structure IsTorusNbhd (lam : C(↥(Kᶜ), S1)) (e : C(Torus, ↥(c.Khatᶜ))) (W : Set c.X) : Prop where
  collar : Bicollared fun x => (e x : c.X)
  region : IsRegion W
  conn : IsPathConnected W
  bdry : frontier W = range fun x => (e x : c.X)
  sub : c.Khat ⊆ interior W
  iso : ∀ s, Function.Bijective (FundamentalGroup.map ((c.Pi lam).comp e) s)

/-- "For the choices of §7.1": there is a neighbourhood `N_*` of `K̂` in `int N₀` such that `P W W'`
holds whenever `N₁ ⊆ N_*` is a neighbourhood of `K̂` that is deep in `N₀`, `W ⊆ int N₁` and `W' ⊆
int W`, and `W`, `W'` are bounded by tori as in Prop. 5.3 (parametrized by `e`, `e'`). -/
def ForChoices (lam : C(↥(Kᶜ), S1)) (N₀ : Set c.X) (P : Set c.X → Set c.X → Prop) : Prop :=
  ∃ Ns, c.IsNbhd Ns ∧ Ns ⊆ interior N₀ ∧ ∀ N₁ ⊆ Ns, c.IsNbhd N₁ → c.Deep N₁ N₀ →
    ∀ e W, c.IsTorusNbhd lam e W → W ⊆ interior N₁ → ∀ e' W', c.IsTorusNbhd lam e' W' →
      W' ⊆ interior W → P W W'

end Closing

end BingProblem
