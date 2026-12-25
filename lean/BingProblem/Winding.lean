module

public import BingProblem.Defs
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Winding numbers, and the fundamental groups of the circle and the torus
-/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

section
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {φ ψ : C(Y, S1)} {x y z : Y}

/-- The covering `ℝ → ℝ/ℤ`. -/
theorem cov : IsCoveringMap ((↑) : ℝ → S1) := AddCircle.isCoveringMap_coe (1 : ℝ)

theorem coe_eq_zero {r : ℝ} : (r : S1) = 0 ↔ ∃ n : ℤ, (n : ℝ) = r := by
  rw [AddCircle.coe_eq_zero_iff]; simp

theorem coe_surj (s : S1) : ∃ r : ℝ, (r : S1) = s := QuotientAddGroup.mk_surjective s

theorem winds_exists (φ : C(Y, S1)) (γ : Path x y) : ∃ r, Winds φ γ r := by
  obtain ⟨e, he⟩ := coe_surj (φ x)
  have h0 : (φ.comp γ.toContinuousMap) 0 = (e : S1) := by simp [he]
  refine ⟨_, cov.liftPath (φ.comp γ.toContinuousMap) e h0, fun t => ?_, rfl⟩
  exact congrFun (cov.liftPath_lifts (φ.comp γ.toContinuousMap) e h0) t

theorem lift_unique {g g' : C(I, ℝ)} (h : ∀ t, (g t : S1) = g' t) : g 1 - g 0 = g' 1 - g' 0 := by
  have h1 : (fun t => g' t + (g 0 - g' 0)) = g := by
    refine cov.eq_of_comp_eq (by fun_prop) g.continuous ?_ 0 (by simp)
    ext t
    simp [Function.comp, AddCircle.coe_add, AddCircle.coe_sub, h]
  have := congrFun h1 1
  linarith

theorem Winds.unique {γ : Path x y} {r r' : ℝ} (h : Winds φ γ r) (h' : Winds φ γ r') : r = r' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact lift_unique fun t => (hg t).trans (hg' t).symm

theorem Winds.int {γ : Path x x} {r : ℝ} (h : Winds φ γ r) : ∃ n : ℤ, (n : ℝ) = r := by
  obtain ⟨g, hg, rfl⟩ := h
  rw [← coe_eq_zero, AddCircle.coe_sub, hg, hg]; simp

theorem Winds.homotopic {γ γ' : Path x y} {r : ℝ} (h : Winds φ γ r) (hh : γ.Homotopic γ') :
    Winds φ γ' r := by
  obtain ⟨e, he⟩ := coe_surj (φ x)
  have h0 : ∀ γ : Path x y, (γ.map φ.continuous).toContinuousMap 0 = (e : S1) := by
    intro γ; simp [he]
  have key : ∀ γ : Path x y, Winds φ γ (cov.liftPath (γ.map φ.continuous).toContinuousMap e (h0 γ) 1
      - e) := by
    intro γ
    refine ⟨cov.liftPath (γ.map φ.continuous).toContinuousMap e (h0 γ), fun t => ?_, ?_⟩
    · exact congrFun (cov.liftPath_lifts (γ.map φ.continuous).toContinuousMap e (h0 γ)) t
    · rw [cov.liftPath_zero]
  have h1 := cov.liftPath_apply_one_eq_of_homotopicRel (hh.map φ) e (h0 γ) (h0 γ')
  have h2 := key γ'
  rw [← h1, (key γ).unique h] at h2
  exact h2

theorem Winds.trans {γ : Path x y} {γ' : Path y z} {r r' : ℝ} (h : Winds φ γ r)
    (h' : Winds φ γ' r') : Winds φ (γ.trans γ') (r + r') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  let p : Path (g 0) (g 1) := ⟨g, rfl, rfl⟩
  have hc : ((g 1 - g' 0 : ℝ) : S1) = 0 := by
    rw [AddCircle.coe_sub, hg, hg']; simp
  let p' : Path (g 1) (g' 1 + (g 1 - g' 0)) :=
    ⟨⟨fun t => g' t + (g 1 - g' 0), by fun_prop⟩, by simp, rfl⟩
  refine ⟨(p.trans p').toContinuousMap, fun t => ?_, ?_⟩
  · change (((p.trans p') t : ℝ) : S1) = φ ((γ.trans γ') t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact hg _
    · change ((g' _ + (g 1 - g' 0) : ℝ) : S1) = _
      rw [AddCircle.coe_add, hc, add_zero]; exact hg' _
  · change (p.trans p') 1 - (p.trans p') 0 = _
    rw [Path.target, Path.source]; ring

theorem Winds.symm {γ : Path x y} {r : ℝ} (h : Winds φ γ r) : Winds φ γ.symm (-r) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩, fun t => hg _, ?_⟩
  simp

theorem winds_refl (φ : C(Y, S1)) (x : Y) : Winds φ (Path.refl x) 0 := by
  obtain ⟨e, he⟩ := coe_surj (φ x)
  exact ⟨ContinuousMap.const I e, fun t => by simp [he], by simp⟩

theorem winds_map {φ : C(Z, S1)} {f : C(Y, Z)} {γ : Path x y} {r : ℝ} :
    Winds φ (γ.map f.continuous) r ↔ Winds (φ.comp f) γ r := Iff.rfl

theorem Winds.sub {γ : Path x y} {r r' : ℝ} (h : Winds φ γ r) (h' : Winds ψ γ r') :
    Winds (φ - ψ) γ (r - r') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g - g', fun t => by simp [AddCircle.coe_sub, hg, hg'], by simp; ring⟩

theorem winds_of_lift {γ : Path x y} (g : C(Y, ℝ)) (hg : ∀ y, (g y : S1) = φ y) :
    Winds φ γ (g y - g x) := ⟨g.comp γ.toContinuousMap, fun t => hg _, by simp⟩

/-- Homotopic maps to the circle have the same winding numbers on closed paths. -/
theorem Winds.congr_homotopic {γ : Path x x} {r : ℝ} (h : Winds φ γ r) (hh : φ.Homotopic ψ) :
    Winds ψ γ r := by
  obtain ⟨F⟩ := hh
  -- `D(s, t) = F(s, γ t) - F(0, γ t)`
  let D : C(I × I, S1) := ⟨fun q => F (q.1, γ q.2) - F (0, γ q.2), by fun_prop⟩
  have hD0 : ∀ a, D (0, a) = (((ContinuousMap.const I (0 : ℝ)) a : ℝ) : S1) := fun a => by simp [D]
  let G := cov.liftHomotopy D (ContinuousMap.const I (0 : ℝ)) hD0
  have hG : ∀ q, ((G q : ℝ) : S1) = D q := fun q => congrFun (cov.liftHomotopy_lifts D _ hD0) q
  have hG0 : ∀ a, G (0, a) = 0 := fun a => cov.liftHomotopy_zero D _ hD0 a
  have h1 : G (1, 1) = G (1, 0) := by
    have : (fun s : I => G (s, 1)) = fun s : I => G (s, 0) := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp only [hG0])
      ext s; simp only [Function.comp, hG]; simp [D]
    exact congrFun this 1
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g + ⟨fun t => G (1, t), by fun_prop⟩, fun t => ?_, ?_⟩
  · change ((g t + G (1, t) : ℝ) : S1) = _
    rw [AddCircle.coe_add, hG, hg]; simp [D]
  · change g 1 + G (1, 1) - (g 0 + G (1, 0)) = _
    rw [h1]; ring

/-- The winding homomorphism `π₁(Y, y) → ℤ` of a map `φ : Y → ℝ/ℤ`. -/
def windZ (φ : C(Y, S1)) (y : Y) : FundamentalGroup Y y →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (Quotient.lift (s := Path.Homotopic.setoid y y)
    (fun γ => ((winds_exists φ γ).choose_spec.int).choose) (by
      intro γ γ' hh
      have h1 := (winds_exists φ γ).choose_spec
      have h2 := (winds_exists φ γ').choose_spec
      have e1 := h1.int.choose_spec
      have e2 := h2.int.choose_spec
      have : (h1.int.choose : ℝ) = h2.int.choose := by
        rw [e1, e2]; exact (h1.homotopic hh).unique h2
      exact_mod_cast this) g)
  map_one' := by
    change Multiplicative.ofAdd ((winds_exists φ (Path.refl y)).choose_spec.int).choose = 1
    have h1 := (winds_exists φ (Path.refl y)).choose_spec
    have := h1.int.choose_spec
    have h2 : h1.int.choose = 0 := by exact_mod_cast this.trans (h1.unique (winds_refl φ y))
    rw [h2]; rfl
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with | _ γ => ?_
    induction b using Quotient.inductionOn with | _ γ' => ?_
    change Multiplicative.ofAdd ((winds_exists φ (γ'.trans γ)).choose_spec.int).choose =
      Multiplicative.ofAdd ((winds_exists φ γ).choose_spec.int).choose *
        Multiplicative.ofAdd ((winds_exists φ γ').choose_spec.int).choose
    have h1 := (winds_exists φ γ).choose_spec
    have h2 := (winds_exists φ γ').choose_spec
    have h3 := (winds_exists φ (γ'.trans γ)).choose_spec
    have e1 := h1.int.choose_spec
    have e2 := h2.int.choose_spec
    have e3 := h3.int.choose_spec
    rw [← ofAdd_add]; congr 1
    have : (h3.int.choose : ℝ) = h1.int.choose + h2.int.choose := by
      rw [e1, e2, e3, h3.unique (h2.trans h1), add_comm]
    exact_mod_cast this

theorem windZ_eq_iff {γ : Path y y} {n : ℤ} :
    windZ φ y (piClass γ) = Multiplicative.ofAdd n ↔ Winds φ γ n := by
  have h1 := (winds_exists φ γ).choose_spec
  have e1 := h1.int.choose_spec
  change Multiplicative.ofAdd h1.int.choose = Multiplicative.ofAdd n ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · intro h; rw [← h, e1]; exact h1
  · intro h; have := h1.unique h; rw [← e1] at this; exact_mod_cast this

theorem piClass_surj (g : FundamentalGroup Y y) : ∃ γ : Path y y, piClass γ = g := by
  induction g using Quotient.inductionOn with | _ γ => exact ⟨γ, rfl⟩

theorem piClass_eq {γ γ' : Path y y} : piClass γ = piClass γ' ↔ γ.Homotopic γ' :=
  Path.Homotopic.Quotient.eq

theorem piClass_trans (γ γ' : Path y y) : piClass (γ.trans γ') = piClass γ' * piClass γ := rfl

theorem piClass_symm (γ : Path y y) : piClass γ.symm = (piClass γ)⁻¹ := rfl

theorem piClass_refl (y : Y) : piClass (Path.refl y) = 1 := rfl

theorem map_piClass (f : C(Y, Z)) (γ : Path y y) :
    FundamentalGroup.map f y (piClass γ) = piClass (γ.map f.continuous) := rfl

theorem windZ_map (φ : C(Z, S1)) (f : C(Y, Z)) (y : Y) :
    (windZ φ (f y)).comp (FundamentalGroup.map f y) = windZ (φ.comp f) y := by
  ext g
  obtain ⟨γ, rfl⟩ := piClass_surj g
  obtain ⟨r, hr⟩ := winds_exists (φ.comp f) γ
  obtain ⟨n, rfl⟩ := hr.int
  rw [MonoidHom.comp_apply, map_piClass, windZ_eq_iff.2 hr, windZ_eq_iff.2 (winds_map.2 hr)]

/-- A null-homologous closed path has winding number `0` for every class. -/
theorem PathNullHomologous.winds {γ : Path y y} (h : PathNullHomologous γ) (φ : C(Y, S1)) :
    Winds φ γ 0 := by
  have h1 : piClass γ ∈ (windZ φ y).ker := Abelianization.commutator_subset_ker _ h
  have h2 : windZ φ y (piClass γ) = Multiplicative.ofAdd 0 := h1
  exact_mod_cast windZ_eq_iff.1 h2

theorem NullHomologous.hasDegree {ω : C(S1, Y)} (h : NullHomologous ω) (φ : C(Y, S1)) :
    HasDegree φ ω 0 := by
  have := PathNullHomologous.winds h φ
  unfold HasDegree; exact_mod_cast this

theorem PathNullHomologous.map {γ : Path y y} (h : PathNullHomologous γ) (f : C(Y, Z)) :
    PathNullHomologous (γ.map f.continuous) := by
  have : FundamentalGroup.map f y (piClass γ) ∈ commutator (FundamentalGroup Z (f y)) := by
    have h1 : (commutator (FundamentalGroup Y y)).map (FundamentalGroup.map f y) ≤
        commutator (FundamentalGroup Z (f y)) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h1 ⟨_, h, rfl⟩
  exact this

theorem NullHomologous.comp {ω : C(S1, Y)} (h : NullHomologous ω) (f : C(Y, Z)) :
    NullHomologous (f.comp ω) := PathNullHomologous.map h f

/-! ### Degrees of loops -/

theorem hasDegree_exists (φ : C(Y, S1)) (ω : C(S1, Y)) : ∃ n : ℤ, HasDegree φ ω n := by
  obtain ⟨r, hr⟩ := winds_exists φ (loopPath ω)
  obtain ⟨n, rfl⟩ := hr.int
  exact ⟨n, hr⟩

theorem HasDegree.unique {ω : C(S1, Y)} {m n : ℤ} (h : HasDegree φ ω m) (h' : HasDegree φ ω n) :
    m = n := by exact_mod_cast Winds.unique h h'

theorem HasDegree.congr_homotopic {ω : C(S1, Y)} {n : ℤ} (h : HasDegree φ ω n)
    (hh : φ.Homotopic ψ) : HasDegree ψ ω n := Winds.congr_homotopic h hh

/-- The degree depends only on the free homotopy class of the loop. -/
theorem HasDegree.congr_loop {ω ω' : C(S1, Y)} {n : ℤ} (h : HasDegree φ ω n)
    (hh : ω.Homotopic ω') : HasDegree φ ω' n := by
  have h1 : HasDegree (φ.comp ω) (ContinuousMap.id S1) n := h
  exact Winds.congr_homotopic (φ := φ.comp ω) (ψ := φ.comp ω') (γ := loopPath (ContinuousMap.id S1)) h1
    (ContinuousMap.Homotopic.comp (.refl φ) hh)

theorem hasDegree_of_lift {ω : C(S1, Y)} (g : C(Y, ℝ)) (hg : ∀ y, (g y : S1) = φ y) :
    HasDegree φ ω 0 := by
  have := winds_of_lift (γ := loopPath ω) g hg
  unfold HasDegree; simpa using this

/-! ### Squares and commuting loops -/

/-- The boundary of a square: bottom then right is homotopic to left then top. -/
theorem square (Q : C(I × I, Y)) :
    ((⟨⟨fun s => Q (s, 0), by fun_prop⟩, rfl, rfl⟩ : Path (Q (0, 0)) (Q (1, 0))).trans
      (⟨⟨fun t => Q (1, t), by fun_prop⟩, rfl, rfl⟩ : Path (Q (1, 0)) (Q (1, 1)))).Homotopic
    ((⟨⟨fun t => Q (0, t), by fun_prop⟩, rfl, rfl⟩ : Path (Q (0, 0)) (Q (0, 1))).trans
      (⟨⟨fun s => Q (s, 1), by fun_prop⟩, rfl, rfl⟩ : Path (Q (0, 1)) (Q (1, 1)))) := by
  let b : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let r : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let l : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let t : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h := (SimplyConnectedSpace.paths_homotopic (b.trans r) (l.trans t)).map Q
  rw [Path.map_trans, Path.map_trans] at h
  exact h

/-- **Lemma 6.1.** For `f : B × S¹ → Y`, the loops `f(ω, 0)` and `f(y, ·)` commute. -/
theorem commute_of_torus {B : Type*} [TopologicalSpace B] (f : C(B × S1, Y)) (y : B)
    (ω : Path y y) :
    Commute (piClass (ω.map (f := fun x => f (x, 0)) (by fun_prop)))
      (piClass (loopPath ⟨fun s => f (y, s), by fun_prop⟩)) := by
  let Q : C(I × I, Y) := ⟨fun q => f (ω q.1, ((q.2 : ℝ) : S1)), by fun_prop⟩
  have h := square Q
  have h00 : Q (0, 0) = f (y, 0) := by simp [Q]
  have h2 := h.pathCast (x₂ := f (y, 0)) (x₃ := f (y, 0)) h00.symm (by simp [Q, AddCircle.coe_period])
  unfold Commute SemiconjBy
  rw [← piClass_trans, ← piClass_trans, piClass_eq]
  refine Path.Homotopic.symm ?_
  convert h2 using 1
  · ext t
    simp only [Path.trans_apply, Path.cast_coe]
    split_ifs <;> simp [Q, loopPath, AddCircle.coe_period]
  · ext t
    simp only [Path.trans_apply, Path.cast_coe]
    split_ifs <;> simp [Q, loopPath, AddCircle.coe_period]

/-- A loop that is freely null-homotopic is null-homotopic as a based loop. -/
theorem loopPath_trivial {ω : C(S1, Y)} (h : ω.Nullhomotopic) : piClass (loopPath ω) = 1 := by
  obtain ⟨c, ⟨F⟩⟩ := h
  let Q : C(I × I, Y) := ⟨fun q => F (q.2, ((q.1 : ℝ) : S1)), by fun_prop⟩
  have h := square Q
  set b : Path (Q (0, 0)) (Q (1, 0)) := ⟨⟨fun s => Q (s, 0), by fun_prop⟩, rfl, rfl⟩
  set r : Path (Q (1, 0)) (Q (1, 1)) := ⟨⟨fun t => Q (1, t), by fun_prop⟩, rfl, rfl⟩
  set l : Path (Q (0, 0)) (Q (0, 1)) := ⟨⟨fun t => Q (0, t), by fun_prop⟩, rfl, rfl⟩
  set t : Path (Q (0, 1)) (Q (1, 1)) := ⟨⟨fun s => Q (s, 1), by fun_prop⟩, rfl, rfl⟩
  have e00 : ω 0 = Q (0, 0) := by simp [Q]
  have e10 : ω 0 = Q (1, 0) := by simp [Q, AddCircle.coe_period]
  have e01 : c = Q (0, 1) := by simp [Q]
  have e11 : c = Q (1, 1) := by simp [Q]
  let ld : Path (ω 0) c := l.cast e00 e01
  have h2 := h.pathCast e00 e11
  have h3 : (loopPath ω).trans ld |>.Homotopic (ld.trans (Path.refl c)) := by
    convert h2 using 1
    · ext s
      simp only [Path.trans_apply, Path.cast_coe]
      split_ifs <;> simp [Q, loopPath, ld, l, b, r, AddCircle.coe_period]
    · ext s
      simp only [Path.trans_apply, Path.cast_coe]
      split_ifs <;> simp [Q, ld, l, t]
  have h4 : (loopPath ω).Homotopic (Path.refl (ω 0)) := by
    have a1 : (Path.Homotopic.Quotient.mk (loopPath ω)).trans (.mk ld) = .mk ld := by
      have := Path.Homotopic.Quotient.eq.2 h3
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_refl] at this
      simpa using this
    have a2 := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk ld).symm) a1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at a2
    exact Path.Homotopic.Quotient.eq.1 a2
  exact piClass_eq.2 h4

/-- Conversely, a based null-homotopy gives a free one. -/
theorem nullhomotopic_of_trivial {ω : C(S1, Y)} (h : piClass (loopPath ω) = 1) :
    ω.Nullhomotopic := by
  rw [← piClass_refl, piClass_eq] at h
  obtain ⟨F⟩ := h
  let F' : C(ℝ, C(I, Y)) := ⟨fun t => ⟨fun u => F (u, projIcc 0 1 zero_le_one t), by fun_prop⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun q : ℝ × I => F (q.2, projIcc 0 1 zero_le_one q.1)
      have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
      fun_prop)⟩
  have h01 : F' 0 = F' 1 := by
    ext u
    change F (u, projIcc 0 1 zero_le_one (0 : ℝ)) = F (u, projIcc 0 1 zero_le_one (1 : ℝ))
    rw [projIcc_left, projIcc_right]
    exact (F.source u).trans (F.target u).symm
  let G : C(S1, C(I, Y)) :=
    ⟨AddCircle.liftIco 1 0 F', AddCircle.liftIco_zero_continuous h01 F'.continuous.continuousOn⟩
  have hG : ∀ s : S1, ∃ t : I, ((t : ℝ) : S1) = s ∧ ∀ u, G s u = F (u, t) := by
    intro s
    have : s ∈ ((↑) '' Ico (0 : ℝ) (0 + 1) : Set S1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ s
    obtain ⟨t, ht, rfl⟩ := this
    rw [zero_add] at ht
    refine ⟨⟨t, ht.1, ht.2.le⟩, rfl, fun u => ?_⟩
    change (AddCircle.liftIco 1 0 F' (t : S1)) u = _
    rw [AddCircle.liftIco_zero_coe_apply ht]
    change F (u, projIcc 0 1 zero_le_one t) = _
    rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩]
  refine ⟨ω 0, ⟨⟨⟨fun q => G q.2 q.1, by fun_prop⟩, fun s => ?_, fun s => ?_⟩⟩⟩
  · obtain ⟨t, rfl, ht⟩ := hG s
    change G _ 0 = _
    rw [ht, F.apply_zero]; rfl
  · obtain ⟨t, rfl, ht⟩ := hG s
    change G _ 1 = _
    rw [ht, F.apply_one]; rfl

end

/-! ### The circle, and lifts to `ℝ` -/

/-- A closed path in the circle with winding number `0` is null-homotopic. -/
theorem circle_trivial {s : S1} {γ : Path s s} (h : Winds (ContinuousMap.id S1) γ 0) :
    γ.Homotopic (Path.refl s) := by
  obtain ⟨g, hg, h0⟩ := h
  have hg' : ∀ t, ((g t : ℝ) : S1) = γ t := hg
  let δ : Path (g 0) (g 0) := ⟨g, rfl, by change g 1 = g 0; linarith⟩
  have h1 := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
    (⟨fun r : ℝ => (r : S1), AddCircle.continuous_mk' 1⟩ : C(ℝ, S1))
  have e0 : s = ((g 0 : ℝ) : S1) := by rw [hg' 0]; simp
  have h2 := h1.pathCast e0 e0
  convert h2 using 1
  · ext t; exact (hg' t).symm
  · ext t; exact e0

/-- A map to the circle without winding numbers lifts to `ℝ`. -/
theorem exists_real_lift {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (φ : C(Y, S1)) (y : Y) (h : ∀ γ : Path y y, Winds φ γ 0) :
    ∃ g : C(Y, ℝ), ∀ x, ((g x : ℝ) : S1) = φ x := by
  obtain ⟨e, he⟩ := coe_surj (φ y)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le (f := φ) (a₀ := y)
    (e₀ := e) he (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨γ, rfl⟩ := piClass_surj g
      have : FundamentalGroup.map φ y (piClass γ) = 1 := by
        rw [map_piClass, ← piClass_refl, piClass_eq]
        exact circle_trivial (h γ)
      rw [this]; exact one_mem _)
  exact ⟨g, fun x => congrFun hg x⟩

end BingProblem
