module

public import BingProblem.TorusMaps
public import BingProblem.Setup
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Second homology: functoriality, homotopy invariance, and the consequences of `TorusH2`
-/

@[expose] public section

open Set Topology Filter CategoryTheory
open scoped unitInterval

noncomputable section

namespace BingProblem

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem H2map_id : H2map (ContinuousMap.id X) = LinearMap.id := by
  unfold H2map
  have : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  rw [this, CategoryTheory.Functor.map_id]; rfl

theorem H2map_comp (g : C(Y, Z)) (f : C(X, Y)) : H2map (g.comp f) = (H2map g).comp (H2map f) := by
  unfold H2map
  have : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl
  rw [this, CategoryTheory.Functor.map_comp]; rfl

theorem H2map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (x : H2 X) :
    H2map (g.comp f) x = H2map g (H2map f x) := by rw [H2map_comp]; rfl

theorem H2map_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : H2map f = H2map g := by
  obtain ⟨F⟩ := h
  have F' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := F
  have := F'.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2
  unfold H2map
  exact congrArg ModuleCat.Hom.hom this

/-- `H₂(S¹) = 0`: the circle is a retract of the torus, and the retraction has determinant `0`. -/
theorem TorusH2.circle (H : TorusH2) (x : H2 S1) : x = 0 := by
  let i : C(S1, Torus) := ⟨fun s => (s, 0), by fun_prop⟩
  let r : C(Torus, S1) := pr1
  have hri : r.comp i = ContinuousMap.id S1 := rfl
  have h0 : ∀ y, H2map (i.comp r) y = 0 := by
    intro y
    obtain ⟨a, ha⟩ := hasDegree_exists (pr1.comp (i.comp r)) (torusLoop 1 0)
    obtain ⟨c, hc⟩ := hasDegree_exists (pr1.comp (i.comp r)) (torusLoop 0 1)
    have hz : ∀ ω : C(S1, Torus), HasDegree (pr2.comp (i.comp r)) ω 0 := fun ω =>
      hasDegree_of_lift (ContinuousMap.const _ 0) fun y => rfl
    rw [H.map_eq ha (hz _) hc (hz _) y]; simp
  have h1 : H2map (r.comp i) x = x := by rw [hri, H2map_id]; rfl
  rw [← h1, H2map_comp_apply]
  have h2 := h0 (H2map i x)
  rw [H2map_comp_apply] at h2
  have h3 : H2map r (H2map i x) = H2map (r.comp i) (H2map r (H2map i x)) := by
    rw [hri, H2map_id]; rfl
  rw [h3, H2map_comp_apply, h2, map_zero]

/-- A generator of `H₂(𝕋²)` with its cancellation property. -/
theorem TorusH2.exists_gen (H : TorusH2) : ∃ x : H2 Torus, Submodule.span ℤ {x} = ⊤ ∧
    (∀ m n : ℤ, m • x = n • x → m = n) ∧ ∀ y, ∃ n : ℤ, y = n • x := by
  obtain ⟨⟨E⟩, -⟩ := H
  refine ⟨E.symm 1, ?_, fun m n h => ?_, fun y => ⟨E y, ?_⟩⟩
  · rw [eq_top_iff]
    intro y _
    refine Submodule.mem_span_singleton.2 ⟨E y, ?_⟩
    apply E.injective; simp
  · have := congrArg E h
    simpa using this
  · apply E.injective; simp

/-- **Equation (alpha).** -/
theorem eq_alpha (HT : TorusH2) {K : Set E3} {a : E3} {r : ℝ} (c : Closing K a r)
    {lam : C(↥(Kᶜ), S1)} (ω : C(S1, Metric.ball a c.ρ₀)) (hω : ∀ s, (ω s : E3) ∉ K)
    (h1 : HasDegree lam ⟨fun s => ⟨ω s, hω s⟩, by fun_prop⟩ 1) :
    ∃ f : C(Torus, ↥(c.Khatᶜ)), (∀ s τ, (f (s, τ) : c.X) = c.T (ω s, τ)) ∧
      ∀ x, H2map ((c.Pi lam).comp f) x = x := by
  let f : C(Torus, ↥(c.Khatᶜ)) :=
    ⟨fun q => ⟨c.T (ω q.1, q.2), fun h => hω q.1 ((c.T_mem _ _).1 h)⟩, by fun_prop⟩
  refine ⟨f, fun s τ => rfl, fun x => ?_⟩
  -- the degrees of `Π ∘ f`
  have e10 : torusLoop 1 0 = ⟨fun s => (s, 0), by fun_prop⟩ := by
    ext s <;> simp [torusLoop]
  have e01 : torusLoop 0 1 = ⟨fun s => (0, s), by fun_prop⟩ := by
    ext s <;> simp [torusLoop]
  have ha : HasDegree (pr1.comp ((c.Pi lam).comp f)) (torusLoop 1 0) 1 := by
    -- the folded loop is homotopic to `ω` off `K`
    let ω₀ : C(S1, ↥(Kᶜ)) := ⟨fun s => ⟨ω s, hω s⟩, by fun_prop⟩
    let ω₁ : C(S1, ↥(Kᶜ)) := ⟨fun s => ⟨c.fold (ω s, 1), fun h => hω s ((c.fold_K _ _).1 h)⟩,
      by fun_prop⟩
    have hh : ω₀.Homotopic ω₁ := ⟨{
      toFun := fun q => ⟨c.fold (ω q.2, q.1), fun h => hω q.2 ((c.fold_K _ _).1 h)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun s => Subtype.ext (c.fold_zero _)
      map_one_left := fun s => rfl }⟩
    have h2 : HasDegree lam ω₁ 1 := HasDegree.congr_loop h1 hh
    have h3 : lam.comp ω₁ = (pr1.comp ((c.Pi lam).comp f)).comp (torusLoop 1 0) := by
      rw [e10]; ext s
      change lam _ = lam _
      congr 1; apply Subtype.ext
      change c.fold (ω s, 1) = c.Φ (c.T (ω s, 0))
      rw [c.fold_one, c.T_zero]
    have h4 : HasDegree (lam.comp ω₁) (ContinuousMap.id S1) 1 := h2
    rw [h3] at h4; exact h4
  have hb : HasDegree (pr2.comp ((c.Pi lam).comp f)) (torusLoop 1 0) 0 := by
    obtain ⟨g, hg⟩ := c.P_lift
    have h2 : HasDegree (⟨fun s => ((g (ω s) : ℝ) : S1), by
        have : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
        fun_prop⟩ : C(S1, S1)) (ContinuousMap.id S1) 0 :=
      hasDegree_of_lift (g.comp ω) fun s => rfl
    have h3 : (⟨fun s => ((g (ω s) : ℝ) : S1), by
        have : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
        fun_prop⟩ : C(S1, S1)) = (pr2.comp ((c.Pi lam).comp f)).comp (torusLoop 1 0) := by
      rw [e10]; ext s
      change _ = c.thetaHat (c.T (ω s, 0))
      rw [c.T_zero, hg]; rfl
    rw [h3] at h2; exact h2
  obtain ⟨m, hm⟩ := hasDegree_exists (pr1.comp ((c.Pi lam).comp f)) (torusLoop 0 1)
  have hd : HasDegree (pr2.comp ((c.Pi lam).comp f)) (torusLoop 0 1) 1 := by
    have h2 := c.T_deg (ω 0)
    have h3 : c.thetaHat.comp ⟨fun s => c.T (ω 0, s), by fun_prop⟩ =
        (pr2.comp ((c.Pi lam).comp f)).comp (torusLoop 0 1) := by
      rw [e01]; rfl
    have h4 : HasDegree (c.thetaHat.comp ⟨fun s => c.T (ω 0, s), by fun_prop⟩)
      (ContinuousMap.id S1) 1 := h2
    rw [h3] at h4; exact h4
  rw [HT.map_eq ha hb hm hd]; simp

end BingProblem
