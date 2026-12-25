module

public import BingProblem.ConseqDefs
public import BingProblem.Separation
public import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lemma 10.1: loops near an arc

If the complement of an arc `α ⊂ ℝᵐ`, `m ≥ 3`, is not simply connected, then every open `V ⊇ α`
contains a loop in `V ∖ α` that is not null-homotopic in `ℝᵐ ∖ α`. The proof works with a fine grid
in the square: the straight null-homotopy of a loop is approximated along the edges of the grid by
paths off `α`, and each small square is null-homotopic off `α`, by assumption or by convexity. -/

public section

open Set Topology Filter Metric CategoryTheory
open scoped unitInterval

noncomputable section

namespace BingProblem

section Ladder

variable {C : Type*} [Groupoid C]

/-- The composition of the first `n` morphisms of a sequence. -/
def compSeq {v : ℕ → C} (e : ∀ i, v i ⟶ v (i + 1)) : ∀ n, v 0 ⟶ v n
  | 0 => 𝟙 _
  | n + 1 => compSeq e n ≫ e n

theorem compSeq_ladder {v w : ℕ → C} (e : ∀ i, v i ⟶ v (i + 1)) (e' : ∀ i, w i ⟶ w (i + 1))
    (c : ∀ i, v i ⟶ w i) (h : ∀ i, e i ≫ c (i + 1) = c i ≫ e' i) (n : ℕ) :
    compSeq e n ≫ c n = c 0 ≫ compSeq e' n := by
  induction n with
  | zero => simp [compSeq]
  | succ n ih => simp only [compSeq, Category.assoc, h n]; rw [← Category.assoc, ih, Category.assoc]

end Ladder

variable {m : ℕ} {α : Set (EuclideanSpace ℝ (Fin m))}

theorem homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb; exact h

/-- A homotopy class of paths off `α` that is represented by a path in `S`. -/
def ClassIn (S : Set (EuclideanSpace ℝ (Fin m))) {x y : FundamentalGroupoid ↥(αᶜ)} (g : x ⟶ y) :
    Prop :=
  ∃ p : Path x.as y.as, Path.Homotopic.Quotient.mk p = g ∧ ∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ S

variable {S T : Set (EuclideanSpace ℝ (Fin m))} {x y z : FundamentalGroupoid ↥(αᶜ)}

theorem ClassIn.mono {g : x ⟶ y} (h : ClassIn S g) (hST : S ⊆ T) : ClassIn T g := by
  obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, fun t => hST (h t)⟩

theorem ClassIn.comp {g : x ⟶ y} {k : y ⟶ z} (h : ClassIn S g) (h' : ClassIn S k) :
    ClassIn S (g ≫ k) := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, rfl, hq⟩ := h'
  refine ⟨p.trans q, rfl, fun t => ?_⟩
  have : p.trans q t ∈ range (p.trans q) := ⟨t, rfl⟩
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp s
  · rw [← hs]; exact hq s

theorem ClassIn.inv {g : x ⟶ y} (h : ClassIn S g) : ClassIn S (Groupoid.inv g) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p.symm, rfl, fun t => hp _⟩

theorem ClassIn.compSeq {v : ℕ → FundamentalGroupoid ↥(αᶜ)} {e : ∀ i, v i ⟶ v (i + 1)}
    (h : ∀ i, ClassIn S (e i)) (n : ℕ) : ClassIn S (compSeq e (n + 1)) := by
  induction n with
  | zero => simpa [BingProblem.compSeq] using h 0
  | succ n ih => exact ih.comp (h _)

/-- `δ` is a scale at which every ball lies in `V` or misses `α`, and loops off `α` in balls are
null-homotopic off `α`. -/
theorem exists_scale (hα : IsCompact α) {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    (hαV : α ⊆ V) (H : ∀ (a : ↥(αᶜ)) (p : Path a a), (∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ V) →
      p.Homotopic (Path.refl a)) :
    ∃ δ > 0, ∀ (c : EuclideanSpace ℝ (Fin m)) (x : FundamentalGroupoid ↥(αᶜ)) (g : x ⟶ x),
      ClassIn (ball c (6 * δ)) g → g = 𝟙 x := by
  obtain ⟨ε, hε, hεV⟩ := hα.exists_thickening_subset_open hV hαV
  refine ⟨ε / 12, by positivity, fun c x g ⟨p, hp, hpS⟩ => ?_⟩
  subst hp
  have key : p.Homotopic (Path.refl _) := by
    by_cases hd : Disjoint (ball c (6 * (ε / 12))) α
    · have hcon : Convex ℝ (ball c (6 * (ε / 12))) := convex_ball _ _
      have hne : (ball c (6 * (ε / 12))).Nonempty := ⟨_, hpS 0⟩
      have := hcon.contractibleSpace hne
      let j : C(ball c (6 * (ε / 12)), ↥(αᶜ)) :=
        ⟨fun u => ⟨u, fun hu => hd.le_bot ⟨u.2, hu⟩⟩, by fun_prop⟩
      have hx : (x.as : EuclideanSpace ℝ (Fin m)) ∈ ball c (6 * (ε / 12)) := by
        have := hpS 0; rwa [p.source] at this
      let q : Path (⟨x.as, hx⟩ : ball c (6 * (ε / 12))) ⟨x.as, hx⟩ :=
        { toFun := fun t => ⟨p t, hpS t⟩
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      have h1 : q.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
      exact h1.map j
    · obtain ⟨b, hb, hbα⟩ := not_disjoint_iff.1 hd
      refine H _ p fun t => hεV (mem_thickening_iff.2 ⟨b, hbα, ?_⟩)
      have h1 := hpS t
      rw [mem_ball] at h1 hb
      linarith [dist_triangle_right (p t : EuclideanSpace ℝ (Fin m)) b c]
  exact Path.Homotopic.Quotient.eq.2 key

/-- A row of vertices off `α`, close to `a`, joined by short paths off `α`. -/
def IsRow (δ : ℝ) (a : ℕ → EuclideanSpace ℝ (Fin m)) (v : ℕ → FundamentalGroupoid ↥(αᶜ))
    (e : ∀ i, v i ⟶ v (i + 1)) : Prop :=
  (∀ i, ((v i).as : EuclideanSpace ℝ (Fin m)) ∈ ball (a i) δ) ∧ ∀ i, ClassIn (ball (a i) (2 * δ)) (e i)

variable (hJ : ∀ (c : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r → IsPathConnected (ball c r \ α))

include hJ in
theorem exists_classIn {c : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hx : (x.as : EuclideanSpace ℝ (Fin m)) ∈ ball c r)
    (hy : (y.as : EuclideanSpace ℝ (Fin m)) ∈ ball c r) : ∃ g : x ⟶ y, ClassIn (ball c r) g := by
  have hr : 0 < r := pos_of_mem_ball hx
  obtain ⟨p, hp⟩ := (hJ c r hr).joinedIn _ ⟨hx, x.as.2⟩ _ ⟨hy, y.as.2⟩
  let q : Path x.as y.as :=
    { toFun := fun t => ⟨p t, (hp t).2⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact ⟨Path.Homotopic.Quotient.mk q, q, rfl, fun t => (hp t).1⟩

include hJ in
theorem exists_row {δ : ℝ} (hδ : 0 < δ) (a : ℕ → EuclideanSpace ℝ (Fin m))
    (ha : ∀ i, dist (a i) (a (i + 1)) < δ) :
    ∃ (v : ℕ → FundamentalGroupoid ↥(αᶜ)) (e : ∀ i, v i ⟶ v (i + 1)), IsRow δ a v e := by
  choose v hv using fun i => (hJ (a i) δ hδ).nonempty
  let v' : ℕ → FundamentalGroupoid ↥(αᶜ) := fun i => ⟨⟨v i, (hv i).2⟩⟩
  have h : ∀ i, ∃ g : v' i ⟶ v' (i + 1), ClassIn (ball (a i) (2 * δ)) g := fun i => by
    refine exists_classIn hJ (ball_subset_ball (by linarith) (hv i).1) ?_
    have h1 := (hv (i + 1)).1
    rw [mem_ball] at h1 ⊢
    change dist (v (i + 1)) (a i) < _
    linarith [dist_triangle (v (i + 1)) (a (i + 1)) (a i), ha i, dist_comm (a i) (a (i + 1))]
  choose e he using h
  exact ⟨v', e, fun i => (hv i).1, he⟩

include hJ in
/-- Neighbouring rows have the same composition up to short paths at the ends. -/
theorem row_step {δ : ℝ}
    (hN : ∀ (c : EuclideanSpace ℝ (Fin m)) (x : FundamentalGroupoid ↥(αᶜ)) (g : x ⟶ x),
      ClassIn (ball c (6 * δ)) g → g = 𝟙 x)
    {a b : ℕ → EuclideanSpace ℝ (Fin m)} (ha : ∀ i, dist (a i) (a (i + 1)) < δ)
    (hab : ∀ i, dist (a i) (b i) < δ) {v w : ℕ → FundamentalGroupoid ↥(αᶜ)}
    {e : ∀ i, v i ⟶ v (i + 1)} {e' : ∀ i, w i ⟶ w (i + 1)} (h : IsRow δ a v e)
    (h' : IsRow δ b w e') (n : ℕ) :
    ∃ (A : v 0 ⟶ w 0) (B : v n ⟶ w n), ClassIn (ball (a 0) (2 * δ)) A ∧
      ClassIn (ball (a n) (2 * δ)) B ∧ compSeq e n ≫ B = A ≫ compSeq e' n := by
  have hδ : 0 < δ := pos_of_mem_ball (h.1 0)
  have hc : ∀ i, ∃ g : v i ⟶ w i, ClassIn (ball (a i) (2 * δ)) g := fun i => by
    refine exists_classIn hJ (ball_subset_ball (by linarith) (h.1 i)) ?_
    have h1 := h'.1 i
    rw [mem_ball] at h1 ⊢
    linarith [dist_triangle ((w i).as : EuclideanSpace ℝ (Fin m)) (b i) (a i), hab i,
      dist_comm (a i) (b i)]
  choose c hc using hc
  refine ⟨c 0, c n, hc 0, hc n, compSeq_ladder e e' c (fun i => ?_) n⟩
  have h1 : ClassIn (ball (a i) (6 * δ)) (e i) := (h.2 i).mono (ball_subset_ball (by linarith))
  have h2 : ClassIn (ball (a i) (6 * δ)) (c (i + 1)) := (hc (i + 1)).mono
    (ball_subset_ball' (by linarith [ha i, dist_comm (a i) (a (i + 1))]))
  have h3 : ClassIn (ball (a i) (6 * δ)) (e' i) := (h'.2 i).mono
    (ball_subset_ball' (by linarith [hab i, dist_comm (a i) (b i)]))
  have h4 : ClassIn (ball (a i) (6 * δ)) (c i) := (hc i).mono (ball_subset_ball (by linarith))
  have h5 := hN (a i) _ _ ((h1.comp h2).comp (h4.comp h3).inv)
  have h6 := congrArg (· ≫ (c i ≫ e' i)) h5
  simpa using h6

/-- **Lemma 10.1**, contrapositive form: if loops in `V ∖ α` are null-homotopic off `α`, then all
loops off `α` are. -/
theorem null_of_null_near (hα : IsCompact α) {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    (hαV : α ⊆ V)
    (hJ : ∀ (c : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r → IsPathConnected (ball c r \ α))
    (H : ∀ (a : ↥(αᶜ)) (p : Path a a), (∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ V) →
      p.Homotopic (Path.refl a)) (x₀ : ↥(αᶜ)) (l : Path x₀ x₀) : l.Homotopic (Path.refl x₀) := by
  obtain ⟨δ, hδ, hN⟩ := exists_scale hα hV hαV H
  -- the subdivision of the interval
  have huc : UniformContinuous fun t : I => (l t : EuclideanSpace ℝ (Fin m)) :=
    CompactSpace.uniformContinuous_of_continuous (by fun_prop)
  obtain ⟨η, hη, hl⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  let s : ℕ → I := fun i => projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (n + 1))
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s (n + 1) = 1 := by
    have : ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 := by push_cast; exact div_self (by positivity)
    simp only [s, this, projIcc_right]; rfl
  have hstep : ∀ i, |((i + 1 : ℕ) : ℝ) / (n + 1) - (i : ℝ) / (n + 1)| < η := fun i => by
    rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact hn
  have hsd : ∀ i, ∀ t ∈ uIcc (s i) (s (i + 1)), dist t (s i) < η := fun i t ht => by
    refine lt_of_le_of_lt ?_ (hstep i)
    have h1 : dist (s (i + 1)) (s i) ≤ |((i + 1 : ℕ) : ℝ) / (n + 1) - (i : ℝ) / (n + 1)| :=
      abs_projIcc_sub_projIcc zero_le_one
    refine le_trans ?_ h1
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have h2 : (t : ℝ) ∈ uIcc (s i : ℝ) (s (i + 1)) := by
      rcases le_total (s i) (s (i + 1)) with h | h
      · rw [uIcc_of_le h] at ht; rw [uIcc_of_le (by exact_mod_cast h)]; exact ⟨ht.1, ht.2⟩
      · rw [uIcc_of_ge h] at ht; rw [uIcc_of_ge (by exact_mod_cast h)]; exact ⟨ht.1, ht.2⟩
    exact abs_sub_left_of_mem_uIcc h2
  -- the grid
  let K : EuclideanSpace ℝ (Fin m) := x₀
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ t : I, ‖K - (l t : EuclideanSpace ℝ (Fin m))‖ ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range (f := fun t : I => ‖K - (l t : EuclideanSpace ℝ (Fin m))‖)
      (by fun_prop)).bddAbove
    exact ⟨R, fun t => hR ⟨t, rfl⟩⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  obtain ⟨N, hN1⟩ := exists_nat_one_div_lt (show 0 < δ / (R + 1) by positivity)
  let a : ℕ → ℕ → EuclideanSpace ℝ (Fin m) := fun j i =>
    (l (s i) : EuclideanSpace ℝ (Fin m)) + ((j : ℝ) / (N + 1)) • (K - l (s i))
  have ha0 : ∀ i, a 0 i = l (s i) := fun i => by simp [a]
  have haN : ∀ i, a (N + 1) i = K := fun i => by
    have : ((N + 1 : ℕ) : ℝ) / (N + 1) = 1 := by push_cast; exact div_self (by positivity)
    simp only [a, this, one_smul]; abel
  have haj0 : ∀ j, a j 0 = K := fun j => by simp [a, hs0, K]
  have hajn : ∀ j, a j (n + 1) = K := fun j => by simp [a, hs1, K]
  have hl' : ∀ i, dist (l (s i) : EuclideanSpace ℝ (Fin m)) (l (s (i + 1))) < δ := fun i => by
    rw [dist_comm]; exact hl (hsd i _ right_mem_uIcc)
  have hai : ∀ j ≤ N + 1, ∀ i, dist (a j i) (a j (i + 1)) < δ := fun j hj i => by
    have hq0 : 0 ≤ (j : ℝ) / (N + 1) := by positivity
    have hq1 : (j : ℝ) / (N + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hj
    have : a j i - a j (i + 1) = (1 - (j : ℝ) / (N + 1)) •
        ((l (s i) : EuclideanSpace ℝ (Fin m)) - l (s (i + 1))) := by
      simp only [a]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg (by linarith)) (hl' i)
  have haj : ∀ j i, dist (a j i) (a (j + 1) i) < δ := fun j i => by
    have : a j i - a (j + 1) i = (-(1 / ((N : ℝ) + 1))) • (K - l (s i)) := by
      simp only [a]; push_cast; rw [add_div]; module
    rw [dist_eq_norm, this, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 / ((N : ℝ) + 1) * (R + 1) := by gcongr; linarith [hR (s i)]
      _ < δ / (R + 1) * (R + 1) := by gcongr
      _ = δ := by field_simp
  -- induction over the rows
  let L : (⟨l 0⟩ : FundamentalGroupoid ↥(αᶜ)) ⟶ ⟨l 1⟩ := Path.Homotopic.Quotient.mk (l.subpath 0 1)
  have hrows : ∀ j ≤ N + 1, ∃ (v : ℕ → FundamentalGroupoid ↥(αᶜ)) (e : ∀ i, v i ⟶ v (i + 1)),
      IsRow δ (a j) v e ∧ ∃ (A : (⟨l 0⟩ : FundamentalGroupoid ↥(αᶜ)) ⟶ v 0)
        (B : (⟨l 1⟩ : FundamentalGroupoid ↥(αᶜ)) ⟶ v (n + 1)), ClassIn (ball K (2 * δ)) A ∧
        ClassIn (ball K (2 * δ)) B ∧ L ≫ B = A ≫ compSeq e (n + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      let v : ℕ → FundamentalGroupoid ↥(αᶜ) := fun i => ⟨l (s i)⟩
      let e : ∀ i, v i ⟶ v (i + 1) := fun i =>
        Path.Homotopic.Quotient.mk (l.subpath (s i) (s (i + 1)))
      have hcomp : ∀ k, compSeq e k = Path.Homotopic.Quotient.mk (l.subpath (s 0) (s k)) := by
        intro k
        induction k with
        | zero => simp only [compSeq, Path.subpath_self]; rfl
        | succ k ih =>
          simp only [compSeq, ih]
          exact Path.Homotopic.mk_subpath_trans_mk_subpath l _ _ _
      have hconst : ∀ t u : I, t = u → (l t : EuclideanSpace ℝ (Fin m)) = K →
          ∀ r, (l.subpath t u r : EuclideanSpace ℝ (Fin m)) ∈ ball K (2 * δ) := by
        rintro t _ rfl ht r
        rw [Path.subpath_self]
        simp only [Path.refl_apply, ht]
        exact mem_ball_self (by positivity)
      refine ⟨v, e, ⟨fun i => ?_, fun i => ⟨l.subpath (s i) (s (i + 1)), rfl, fun t => ?_⟩⟩,
        Path.Homotopic.Quotient.mk (l.subpath 0 (s 0)),
        Path.Homotopic.Quotient.mk (l.subpath 1 (s (n + 1))), ⟨_, rfl, hconst _ _ hs0.symm (by simp [K])⟩,
        ⟨_, rfl, hconst _ _ hs1.symm (by simp [K])⟩, ?_⟩
      · rw [ha0]; exact mem_ball_self hδ
      · rw [ha0]
        have : l.subpath (s i) (s (i + 1)) t ∈ range (l.subpath (s i) (s (i + 1))) := ⟨t, rfl⟩
        rw [Path.range_subpath] at this
        obtain ⟨u, hu, h⟩ := this
        rw [← h, mem_ball]
        linarith [hl (hsd i u hu)]
      · rw [hcomp]
        exact (Path.Homotopic.mk_subpath_trans_mk_subpath l _ _ _).trans
          (Path.Homotopic.mk_subpath_trans_mk_subpath l _ _ _).symm
    | succ j ih =>
      intro hj
      obtain ⟨v, e, hve, A, B, hA, hB, hL⟩ := ih (by omega)
      obtain ⟨w, e', hwe⟩ := exists_row hJ hδ (a (j + 1)) (hai _ hj)
      obtain ⟨A', B', hA', hB', h⟩ := row_step hJ hN (hai j (by omega)) (haj j) hve hwe (n + 1)
      rw [haj0] at hA'
      rw [hajn] at hB'
      exact ⟨w, e', hwe, A ≫ A', B ≫ B', hA.comp hA', hB.comp hB', by
        rw [← Category.assoc, hL, Category.assoc, h, Category.assoc]⟩
  obtain ⟨v, e, hve, A, B, hA, hB, hL⟩ := hrows (N + 1) le_rfl
  have hLin : ClassIn (ball K (6 * δ)) L := by
    have h1 : ClassIn (ball K (2 * δ)) (compSeq e (n + 1)) :=
      ClassIn.compSeq (fun i => by have := hve.2 i; rwa [haN] at this) n
    have h2 : L = (A ≫ compSeq e (n + 1)) ≫ Groupoid.inv B := by
      rw [← hL]; simp
    rw [h2]
    exact ((hA.comp h1).comp hB.inv).mono (ball_subset_ball (by linarith))
  obtain ⟨p, hp, hpS⟩ := hLin
  have h3 : p.Homotopic (l.subpath 0 1) := Path.Homotopic.Quotient.eq.1 hp
  rw [Path.subpath_zero_one] at h3
  let q : Path x₀ x₀ := p.cast l.source.symm l.target.symm
  have hq : l.Homotopic q := by
    exact homotopic_cast h3.symm l.source.symm l.target.symm
  refine hq.trans (Path.Homotopic.Quotient.eq.1 (hN K ⟨x₀⟩ (Path.Homotopic.Quotient.mk q) ⟨q, rfl, ?_⟩))
  intro t; exact hpS t

/-- **Lemma 10.1.** -/
theorem exists_essential_near (hm : 3 ≤ m) (hα : IsArc α)
    (h1 : ¬ SimplyConnectedSpace ↥(αᶜ)) {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    (hαV : α ⊆ V) : ∃ (a : ↥(αᶜ)) (p : Path a a), (∀ t, (p t : EuclideanSpace ℝ (Fin m)) ∈ V) ∧
      ¬ p.Homotopic (Path.refl a) := by
  by_contra hno
  push Not at hno
  have hJ := fun c r hr => ball_diff_arc m hm α hα c r hr
  have hc : IsCompact α := by
    obtain ⟨f, hf, rfl⟩ := hα; exact isCompact_range hf.continuous
  refine h1 (simply_connected_iff_loops_nullhomotopic.2 ⟨isPathConnected_iff_pathConnectedSpace.1 ?_,
    fun {x} l => null_of_null_near hc hV hαV hJ (fun a p hp => hno a p hp) x l⟩)
  obtain ⟨y, hy⟩ := (hJ 0 1 one_pos).nonempty
  refine ⟨y, hy.2, fun {z} hz => ?_⟩
  have hr : 0 < ‖y‖ + ‖z‖ + 1 := by positivity
  refine ((hJ 0 _ hr).joinedIn y ⟨?_, hy.2⟩ z ⟨?_, hz⟩).mono fun _ h => h.2
  · rw [mem_ball_zero_iff]; linarith [norm_nonneg z]
  · rw [mem_ball_zero_iff]; linarith [norm_nonneg y]

end BingProblem
