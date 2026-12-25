module

public import BingProblem.Conseq
public import BingProblem.Effros
public import BingProblem.OneDim
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Theorem C: isotopically homogeneous one-dimensional continua
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

section Paths
variable (C : Type) [TopologicalSpace C]

/-- The group `𝒬` of all paths in `Homeo(C)` that start at the identity (with the inverse path). -/
structure HPath where
  f : C(I × C, C)
  g : C(I × C, C)
  gf : ∀ t x, g (t, f (t, x)) = x
  fg : ∀ t x, f (t, g (t, x)) = x
  zero : ∀ x, f (0, x) = x

variable {C}

namespace HPath

@[ext] theorem ext' {a b : HPath C} (h : a.f = b.f) : a = b := by
  have h2 : a.g = b.g := by
    ext ⟨t, x⟩
    rw [← b.fg t x, ← h, a.gf, h, b.fg]
  cases a; cases b; simp_all

theorem zero' (a : HPath C) (x : C) : a.g (0, x) = x := by
  conv_lhs => rw [← a.zero x]
  exact a.gf 0 x

/-- `(t, x) ↦ h (t, k (t, x))`. -/
def compF (h k : C(I × C, C)) : C(I × C, C) := ⟨fun z => h (z.1, k z), by fun_prop⟩

instance : Mul (HPath C) := ⟨fun a b => ⟨compF a.f b.f, compF b.g a.g,
  fun t x => by simp [compF, a.gf, b.gf], fun t x => by simp [compF, a.fg, b.fg],
  fun x => by simp [compF, a.zero, b.zero]⟩⟩

instance : One (HPath C) := ⟨⟨⟨Prod.snd, continuous_snd⟩, ⟨Prod.snd, continuous_snd⟩,
  fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

instance : Inv (HPath C) := ⟨fun a => ⟨a.g, a.f, a.fg, a.gf, a.zero'⟩⟩

theorem mul_f (a b : HPath C) (t : I) (x : C) : (a * b).f (t, x) = a.f (t, b.f (t, x)) := rfl
theorem one_f (t : I) (x : C) : (1 : HPath C).f (t, x) = x := rfl
theorem inv_f (a : HPath C) (t : I) (x : C) : (a⁻¹).f (t, x) = a.g (t, x) := rfl

instance : Group (HPath C) := Group.ofLeftAxioms
  (fun a b c => HPath.ext' (by ext ⟨t, x⟩; simp only [mul_f]))
  (fun a => HPath.ext' (by ext ⟨t, x⟩; simp only [mul_f, one_f]))
  (fun a => HPath.ext' (by ext ⟨t, x⟩; simp only [mul_f, one_f, inv_f, a.gf]))

instance : MulAction (HPath C) C where
  smul a x := a.f (1, x)
  one_smul x := rfl
  mul_smul a b x := rfl

theorem smul_def (a : HPath C) (x : C) : a • x = a.f (1, x) := rfl

/-- The pair of maps. -/
def pair (a : HPath C) : C(I × C, C) × C(I × C, C) := (a.f, a.g)

instance : TopologicalSpace (HPath C) := TopologicalSpace.induced pair inferInstance

theorem pair_cont : Continuous (pair : HPath C → _) := continuous_induced_dom

theorem pair_emb : IsEmbedding (pair : HPath C → _) :=
  ⟨⟨rfl⟩, fun _ _ h => HPath.ext' (congrArg Prod.fst h)⟩

variable [CompactSpace C] [T2Space C]

theorem compF_cont : Continuous fun z : C(I × C, C) × C(I × C, C) => compF z.1 z.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Continuous fun q : (C(I × C, C) × C(I × C, C)) × (I × C) =>
      q.1.1 (q.2.1, q.1.2 q.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  exact this

instance : IsTopologicalGroup (HPath C) where
  continuous_mul := by
    refine continuous_induced_rng.2 ?_
    have h1 : Continuous fun z : HPath C × HPath C => pair z.1 := pair_cont.comp continuous_fst
    have h2 : Continuous fun z : HPath C × HPath C => pair z.2 := pair_cont.comp continuous_snd
    exact (compF_cont.comp ((continuous_fst.comp h1).prodMk (continuous_fst.comp h2))).prodMk
      (compF_cont.comp ((continuous_snd.comp h2).prodMk (continuous_snd.comp h1)))
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_snd.comp pair_cont).prodMk (continuous_fst.comp pair_cont)

instance : ContinuousSMul (HPath C) C where
  continuous_smul := by
    have h1 : Continuous fun z : HPath C × C => (pair z.1).1 :=
      continuous_fst.comp (pair_cont.comp continuous_fst)
    exact continuous_eval.comp (h1.prodMk (continuous_const.prodMk continuous_snd))

theorem pair_closed : IsClosed (range (pair : HPath C → _)) := by
  have h1 : range (pair : HPath C → _) =
      (⋂ (t : I) (x : C), {z : C(I × C, C) × C(I × C, C) | z.2 (t, z.1 (t, x)) = x}) ∩
      (⋂ (t : I) (x : C), {z : C(I × C, C) × C(I × C, C) | z.1 (t, z.2 (t, x)) = x}) ∩
      ⋂ x : C, {z : C(I × C, C) × C(I × C, C) | z.1 (0, x) = x} := by
    ext z; constructor
    · rintro ⟨a, rfl⟩
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
      exact ⟨⟨a.gf, a.fg⟩, a.zero⟩
    · intro h
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq] at h
      exact ⟨⟨z.1, z.2, h.1.1, h.1.2, h.2⟩, rfl⟩
  have ev : ∀ (p : I × C), Continuous fun z : C(I × C, C) × C(I × C, C) => z.1 p := fun p =>
    (continuous_eval_const p).comp continuous_fst
  have ev' : ∀ (p : I × C), Continuous fun z : C(I × C, C) × C(I × C, C) => z.2 p := fun p =>
    (continuous_eval_const p).comp continuous_snd
  rw [h1]
  refine ((isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq ?_ continuous_const)).inter
    (isClosed_iInter fun x => isClosed_eq (ev _) continuous_const)
  · exact continuous_eval.comp (continuous_snd.prodMk (continuous_const.prodMk (ev _)))
  · exact continuous_eval.comp (continuous_fst.prodMk (continuous_const.prodMk (ev' _)))

instance [TopologicalSpace.MetrizableSpace C] : PolishSpace (HPath C) := by
  letI := TopologicalSpace.metrizableSpaceMetric C
  haveI : SecondCountableTopology C := inferInstance
  haveI : PolishSpace C(I × C, C) := by
    haveI : SecondCountableTopology C(I × C, C) := inferInstance
    exact inferInstance
  exact (⟨pair_emb, pair_closed⟩ : IsClosedEmbedding (pair : HPath C → _)).polishSpace

end HPath

/-- A path of homeomorphisms that starts at the identity, as an element of `𝒬`. -/
def HPath.ofHomeos [CompactSpace C] [T2Space C] (h : I → C ≃ₜ C)
    (hc : Continuous fun z : I × C => h z.1 z.2) (h0 : ∀ x, h 0 x = x) : HPath C where
  f := ⟨fun z => h z.1 z.2, hc⟩
  g := ⟨fun z => (h z.1).symm z.2, by
    let E : I × C ≃ I × C :=
      { toFun := fun z => (z.1, h z.1 z.2)
        invFun := fun z => (z.1, (h z.1).symm z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have hE : Continuous E := continuous_fst.prodMk hc
    exact continuous_snd.comp (hE.homeoOfEquivCompactToT2 (f := E)).symm.continuous⟩
  gf t x := (h t).symm_apply_apply x
  fg t x := (h t).apply_symm_apply x
  zero := h0

/-- **Step 1.** If `𝒬` acts transitively, `C` is locally path connected. -/
theorem locPath_of_transitive [CompactSpace C]
    [TopologicalSpace.MetrizableSpace C] [MulAction.IsPretransitive (HPath C) C] :
    LocallyPathConnectedSpace C := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U hU hxU
  have h1 : {a : HPath C | ∀ t : I, a.f (t, x) ∈ U} ∈ 𝓝 (1 : HPath C) := by
    have h2 : IsOpen {φ : C(I × C, C) | MapsTo φ (univ ×ˢ {x}) U} :=
      ContinuousMap.isOpen_setOf_mapsTo (isCompact_univ.prod isCompact_singleton) hU
    have h3 : IsOpen {a : HPath C | ∀ t : I, a.f (t, x) ∈ U} := by
      have := h2.preimage (continuous_fst.comp (HPath.pair_cont (C := C)))
      convert this using 1
      ext a; constructor
      · rintro h ⟨t, y⟩ ⟨-, rfl⟩; exact h t
      · intro h t; exact h ⟨mem_univ _, rfl⟩
    exact h3.mem_nhds fun t => hxU
  refine mem_of_superset (effros (HPath C) C x h1) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨⟨fun t => a.f (t, x), by fun_prop⟩, a.zero x, rfl⟩, ha⟩

end Paths

/-! ### Three squares in the Menger curve -/

/-- An embedding of the circle in the plane whose image is contained in the boundary of the unit square and
contains `(0, 0)`. -/
theorem square_curve : ∃ q : S1 → ℝ × ℝ, Continuous q ∧ Function.Injective q ∧
    (∀ s, (q s).1 ∈ Icc (0 : ℝ) 1 ∧ (q s).2 ∈ Icc (0 : ℝ) 1 ∧
      ((q s).1 = 0 ∨ (q s).1 = 1 ∨ (q s).2 = 0 ∨ (q s).2 = 1)) ∧ ∃ s, q s = (0, 0) := by
  let x : S1 → ℝ := fun s => (AddCircle.toCircle s : ℂ).re
  let y : S1 → ℝ := fun s => (AddCircle.toCircle s : ℂ).im
  have hcc : Continuous fun s : S1 => (AddCircle.toCircle s : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hx : Continuous x := Complex.continuous_re.comp hcc
  have hy : Continuous y := Complex.continuous_im.comp hcc
  have h1 : ∀ s, x s ^ 2 + y s ^ 2 = 1 := fun s => by
    have := Circle.normSq_coe (AddCircle.toCircle s)
    rw [Complex.normSq_apply] at this; simp only [x, y]; nlinarith
  let m : S1 → ℝ := fun s => max |x s| |y s|
  have hm : ∀ s, 0 < m s := fun s => by
    by_contra h
    have h2 : |x s| ≤ 0 := (le_max_left _ _).trans (not_lt.1 h)
    have h3 : |y s| ≤ 0 := (le_max_right _ _).trans (not_lt.1 h)
    have h4 := abs_nonpos_iff.1 h2
    have h5 := abs_nonpos_iff.1 h3
    have := h1 s; rw [h4, h5] at this; norm_num at this
  have hmc : Continuous m := hx.abs.max hy.abs
  have hbd : ∀ s (z : ℝ), |z| ≤ m s → (z / m s + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun s z hz => by
    have h2 : |z / m s| ≤ 1 := by rw [abs_div, abs_of_pos (hm s)]; exact (div_le_one (hm s)).2 hz
    have h3 := abs_le.1 h2
    constructor <;> linarith [h3.1, h3.2]
  have hedge : ∀ s (z : ℝ), |z| = m s → (z / m s + 1) / 2 = 0 ∨ (z / m s + 1) / 2 = 1 := by
    intro s z hz
    rcases abs_cases z with ⟨h2, -⟩ | ⟨h2, -⟩
    · right; rw [← hz, h2, div_self (by rw [← h2, hz]; exact (hm s).ne')]; norm_num
    · left
      have h3 : z = -m s := by linarith
      rw [h3, neg_div, div_self (hm s).ne']; norm_num
  refine ⟨fun s => ((x s / m s + 1) / 2, (y s / m s + 1) / 2), ?_, ?_, fun s => ⟨hbd s _ (le_max_left _ _),
    hbd s _ (le_max_right _ _), ?_⟩, ?_⟩
  · exact (((hx.div hmc fun s => (hm s).ne').add continuous_const).div_const _).prodMk
      (((hy.div hmc fun s => (hm s).ne').add continuous_const).div_const _)
  · intro s t hst
    have e1 := congrArg Prod.fst hst
    have e2 := congrArg Prod.snd hst
    simp only at e1 e2
    have e1' : x s / m s = x t / m t := by linarith
    have e2' : y s / m s = y t / m t := by linarith
    have a1 := h1 s; have a2 := h1 t
    have hs := hm s; have ht := hm t
    set c := m s / m t
    have hc : 0 < c := div_pos hs ht
    have b1 : x s = c * x t := by
      rw [div_eq_div_iff hs.ne' ht.ne'] at e1'; simp only [c]; field_simp; linarith
    have b2 : y s = c * y t := by
      rw [div_eq_div_iff hs.ne' ht.ne'] at e2'; simp only [c]; field_simp; linarith
    have hc1 : c = 1 := by
      have : c ^ 2 = 1 := by
        rw [b1, b2] at a1; linear_combination a1 - c ^ 2 * a2
      nlinarith
    rw [hc1, one_mul] at b1 b2
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (Complex.ext b1 b2))
  · rcases max_choice |x s| |y s| with h | h
    · rcases hedge s (x s) h.symm with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · rcases hedge s (y s) h.symm with h2 | h2
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h2))
  · -- the direction `(-1, -1)`
    set a : ℝ := Real.sqrt 2 / 2
    have ha : 0 < a := by positivity
    have ha2 : a ^ 2 = 1 / 2 := by
      simp only [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hmem : (⟨-a, -a⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere]
      simp [Complex.norm_def, Complex.normSq_apply]; nlinarith
    obtain ⟨s, hs'⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective ⟨_, hmem⟩
    have hs : AddCircle.toCircle s = (⟨⟨-a, -a⟩, hmem⟩ : Circle) := by
      rw [← hs', AddCircle.homeomorphCircle_apply]
    have hxs : x s = -a := by simp only [x, hs]
    have hys : y s = -a := by simp only [y, hs]
    have hms : m s = a := by simp only [m, hxs, hys, abs_neg, abs_of_pos ha, max_self]
    refine ⟨s, ?_⟩
    simp only [hxs, hys, hms, neg_div, div_self ha.ne']; norm_num

/-- A point of the unit cube with two coordinates in `{0, 1}` lies in the Menger curve. -/
theorem mem_menger {v : Fin 3 → ℝ} (h : ∀ i, v i ∈ Icc (0 : ℝ) 1) (k : Fin 3)
    (hk : ∀ i ≠ k, v i = 0 ∨ v i = 1) : v ∈ MengerCurve := by
  refine ⟨h, fun n i j hij hn => ?_⟩
  have key : ∀ i ≠ k, Int.fract (3 ^ n * v i) = 0 := by
    intro i hi
    rcases hk i hi with h1 | h1
    · rw [h1]; simp
    · rw [h1, mul_one]
      have : (3 ^ n : ℝ) = ((3 ^ n : ℤ) : ℝ) := by push_cast; rfl
      rw [this, Int.fract_intCast]
  by_cases hi : i = k
  · have := hn.2.1; rw [key j (fun h => hij (hi.trans h.symm))] at this; norm_num at this
  · have := hn.1.1; rw [key i hi] at this; norm_num at this

/-- Three simple closed curves in the Menger curve with exactly one common point. -/
theorem menger_curves : ∃ (S : Fin 3 → C(S1, MengerCurve)) (v : MengerCurve),
    (∀ i, IsEmbedding (S i)) ∧ ⋂ i, range (S i) = {v} := by
  obtain ⟨q, hq, hqi, hqb, s₀, hs₀⟩ := square_curve
  -- the square in the plane `vᵢ = 0`
  let w : Fin 3 → S1 → Fin 3 → ℝ := fun i s => ![![0, (q s).1, (q s).2], ![(q s).1, 0, (q s).2],
    ![(q s).1, (q s).2, 0]] i
  have hwc : ∀ i, Continuous (w i) := fun i => by
    refine continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [w] <;> fun_prop
  have hwi : ∀ i, Function.Injective (w i) := fun i s t h => by
    refine hqi (Prod.ext ?_ ?_)
    · fin_cases i
      · simpa [w] using congrFun h 1
      · simpa [w] using congrFun h 0
      · simpa [w] using congrFun h 0
    · fin_cases i
      · simpa [w] using congrFun h 2
      · simpa [w] using congrFun h 2
      · simpa [w] using congrFun h 1
  have hw0 : ∀ i s, w i s i = 0 := fun i s => by fin_cases i <;> simp [w]
  have hws : ∀ i, w i s₀ = 0 := fun i => by
    ext j; fin_cases i <;> fin_cases j <;> simp [w, hs₀]
  have hwm : ∀ i s, w i s ∈ MengerCurve := fun i s => by
    obtain ⟨h1, h2, h3⟩ := hqb s
    have hb : ∀ j, w i s j ∈ Icc (0 : ℝ) 1 := fun j => by
      fin_cases i <;> fin_cases j <;> simp [w] <;> first | exact h1 | exact h2
    have h3' : ((q s).1 = 0 ∨ (q s).1 = 1) ∨ ((q s).2 = 0 ∨ (q s).2 = 1) := by tauto
    rcases h3' with h4 | h4
    · refine mem_menger hb (![2, 2, 1] i) fun j hj => ?_
      fin_cases i <;> fin_cases j <;> simp [w] at hj ⊢ <;> exact h4
    · refine mem_menger hb (![1, 0, 0] i) fun j hj => ?_
      fin_cases i <;> fin_cases j <;> simp [w] at hj ⊢ <;> exact h4
  refine ⟨fun i => ⟨fun s => ⟨w i s, hwm i s⟩, (hwc i).subtype_mk _⟩, ⟨w 0 s₀, hwm 0 s₀⟩,
    fun i => ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding ((hwc i).subtype_mk _)
      fun s t h => hwi i (congrArg Subtype.val h)).isEmbedding
  · ext z
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      simp only [hws]
      ext i
      obtain ⟨s, rfl⟩ := h i
      exact hw0 i s
    · rintro rfl i
      exact ⟨s₀, Subtype.ext (by simp only [ContinuousMap.coe_mk, hws])⟩

/-! ### Theorem C -/

/-- **Steps 1 and 2.** A continuum of dimension one on which `𝒬` is transitive is a simple closed
curve. -/
theorem circle_of_transitive (HA : AndersonCurves)
    (C : Type) [TopologicalSpace C] [CompactSpace C] [TopologicalSpace.MetrizableSpace C]
    [ConnectedSpace C] [Nontrivial C] (hd : DimLEOne C)
    [MulAction.IsPretransitive (HPath C) C] : Nonempty (S1 ≃ₜ C) := by
  haveI := locPath_of_transitive (C := C)
  haveI : LocallyConnectedSpace C := inferInstance
  have hom : ∀ x y : C, ∃ h : C ≃ₜ C, h x = y := by
    intro x y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (HPath C) x y
    exact ⟨⟨⟨fun x => a.f (1, x), fun x => a.g (1, x), a.gf 1, a.fg 1⟩, by fun_prop, by fun_prop⟩, ha⟩
  rcases HA C hd hom with h | ⟨⟨χ⟩⟩
  · exact h
  exfalso
  obtain ⟨S, v, hS, hSv⟩ := menger_curves
  -- every `a ∈ 𝒬` fixes `χ v`
  have hfix : ∀ a : HPath C, a • χ v = χ v := by
    intro a
    let φ : C(MengerCurve, C) := ⟨χ, χ.continuous⟩
    let b : C(C, C) := ⟨fun x => a.f (1, x), by fun_prop⟩
    have hbi : Function.Injective b := fun x y h => by
      rw [← a.gf 1 x, ← a.gf 1 y]; exact congrArg (fun z => a.g (1, z)) h
    have h1 : ∀ i, range (φ.comp (S i)) = range (b.comp (φ.comp (S i))) := by
      intro i
      have e1 : IsEmbedding (φ.comp (S i)) := χ.isEmbedding.comp (hS i)
      refine embedded_loops_rigid hd e1 ?_ ⟨⟨⟨fun z : I × S1 => a.f (z.1, χ (S i z.2)), by fun_prop⟩,
        fun s => a.zero _, fun s => rfl⟩⟩
      exact ((b.comp (φ.comp (S i))).continuous.isClosedEmbedding
        (hbi.comp e1.injective)).isEmbedding
    have h2 : ∀ z : MengerCurve, z = v ↔ ∀ i, z ∈ range (S i) := fun z => by
      rw [← mem_iInter, hSv, mem_singleton_iff]
    have h3 : χ.symm (a • χ v) = v := by
      rw [h2]
      intro i
      obtain ⟨s, hs⟩ := (h2 v).1 rfl i
      have h4 : a • χ v ∈ range (b.comp (φ.comp (S i))) := ⟨s, by
        change a.f (1, χ (S i s)) = a.f (1, χ v); rw [hs]⟩
      rw [← h1 i] at h4
      obtain ⟨t, ht⟩ := h4
      exact ⟨t, by rw [← ht]; exact (χ.symm_apply_apply _).symm⟩
    have h4 := congrArg χ h3
    rwa [χ.apply_symm_apply] at h4
  obtain ⟨y, hy⟩ := exists_ne (χ v)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (HPath C) (χ v) y
  exact hy (ha.symm.trans (hfix a))

section Main
variable {M : Type} [TopologicalSpace M] {C : Set M}

/-- The restriction of a `C`-preserving isotopy to `C`. -/
def KIsotopy.restrict (F : KIsotopy C) : HPath C where
  f := ⟨fun z => ⟨F.at z.1 z.2, (F.mem_iff z.1 _).2 z.2.2⟩,
    (F.at_cont.comp (by fun_prop : Continuous fun z : I × C => (z.1, (z.2 : M)))).subtype_mk _⟩
  g := ⟨fun z => ⟨(F.homeo z.1).symm z.2, (F.mem_iff z.1 _).1 (by
      have := (F.homeo z.1).apply_symm_apply (z.2 : M)
      simp only [KIsotopy.homeo_apply] at this; rw [this]; exact z.2.2)⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.comp (F.toHomeo.symm.continuous.comp
      (by fun_prop : Continuous fun z : I × C => ((z.2 : M), z.1)))⟩
  gf t x := Subtype.ext ((F.homeo t).symm_apply_apply (x : M))
  fg t x := Subtype.ext ((F.homeo t).apply_symm_apply (x : M))
  zero x := Subtype.ext (F.at_zero x)

theorem continuum_scc (HA : AndersonCurves)
    [Manifold3 M] (hc : IsCompact C) (hconn : IsConnected C) (hn : C.Nontrivial) (hd : DimLEOne C)
    (hom : IsotopicallyHomogeneous C) : IsSimpleClosedCurve C := by
  haveI : T2Space M := Manifold3.t2
  haveI : SecondCountableTopology M := Manifold3.secondCountable
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hc
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.1 hconn
  haveI : Nontrivial C := nontrivial_coe_sort.2 hn
  haveI : TopologicalSpace.MetrizableSpace C := TopologicalSpace.metrizableSpace_of_t3_secondCountable C
  haveI : MulAction.IsPretransitive (HPath C) C := ⟨fun x y => by
    obtain ⟨F, hF⟩ := hom x x.2 y y.2
    exact ⟨F.restrict, Subtype.ext hF⟩⟩
  obtain ⟨e⟩ := circle_of_transitive HA C hd
  exact ⟨fun s => e s, IsEmbedding.subtypeVal.comp e.isEmbedding, by
    ext x; constructor
    · rintro ⟨s, rfl⟩; exact (e s).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

end Main

end BingProblem
