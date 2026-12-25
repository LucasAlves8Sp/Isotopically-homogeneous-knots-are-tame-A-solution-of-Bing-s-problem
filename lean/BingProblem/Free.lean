module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI

/-!
# A free product of two nontrivial groups has trivial centre
-/

@[expose] public section

open Monoid

namespace BingProblem

section Word
variable {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]

/-- The product of a list of letters. -/
def lprod (l : List (Σ i, M i)) : CoprodI M := (l.map fun x => CoprodI.of x.2).prod

theorem lprod_inj {l₁ l₂ : List (Σ i, M i)} (h₁ : ∀ x ∈ l₁, x.2 ≠ 1)
    (c₁ : l₁.IsChain fun x y => x.1 ≠ y.1) (h₂ : ∀ x ∈ l₂, x.2 ≠ 1)
    (c₂ : l₂.IsChain fun x y => x.1 ≠ y.1) (h : lprod l₁ = lprod l₂) : l₁ = l₂ := by
  classical
  have : (⟨l₁, h₁, c₁⟩ : CoprodI.Word M) = ⟨l₂, h₂, c₂⟩ :=
    CoprodI.Word.equiv.symm.injective h
  exact congrArg CoprodI.Word.toList this

theorem exists_list (z : CoprodI M) : ∃ l : List (Σ i, M i), (∀ x ∈ l, x.2 ≠ 1) ∧
    (l.IsChain fun x y => x.1 ≠ y.1) ∧ lprod l = z := by
  classical
  exact ⟨(CoprodI.Word.equiv z).toList, (CoprodI.Word.equiv z).ne_one,
    (CoprodI.Word.equiv z).chain_ne, CoprodI.Word.equiv.symm_apply_apply z⟩

/-- A central element of a free product with (at least) two nontrivial factors is trivial. -/
theorem coprodI_center {z : CoprodI M} (hz : ∀ g, g * z = z * g) {i j : ι} (hij : i ≠ j) {a : M i}
    (ha : a ≠ 1) {b : M j} (hb : b ≠ 1) : z = 1 := by
  obtain ⟨l, h1, h2, rfl⟩ := exists_list z
  cases l with
  | nil => rfl
  | cons x t =>
    exfalso
    obtain ⟨y, hy⟩ : ∃ y, (x :: t).getLast? = some y := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil x t)⟩
    by_cases hxy : x.1 = y.1
    · obtain ⟨q, c, hc, hq⟩ : ∃ (q : ι) (c : M q), c ≠ 1 ∧ q ≠ x.1 := by
        by_cases h : i = x.1
        · exact ⟨j, b, hb, fun h' => hij (h.trans h'.symm)⟩
        · exact ⟨i, a, ha, h⟩
      have e : (⟨q, c⟩ :: x :: t : List (Σ i, M i)) = (x :: t) ++ [⟨q, c⟩] := by
        refine lprod_inj ?_ ?_ ?_ ?_ ?_
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact hc
          · exact h1 w hw
        · exact List.IsChain.cons_cons hq h2
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact h1 w hw
          · rw [List.mem_singleton.1 hw]; exact hc
        · refine List.isChain_append.2 ⟨h2, List.isChain_singleton _, fun u hu v hv => ?_⟩
          rw [hy] at hu
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
          subst hu; subst hv; exact fun h => hq (h.symm.trans hxy.symm)
        · have := hz (CoprodI.of c)
          simpa [lprod, List.map_append, List.prod_append, mul_assoc] using this
      have := congrArg List.head? e
      simp only [List.head?_cons, List.cons_append, Option.some.injEq] at this
      exact hq (congrArg Sigma.fst this)
    · cases t with
      | nil => simp at hy; exact hxy (congrArg Sigma.fst hy)
      | cons x' t' =>
        have e : (x' :: t') ++ [x] = x :: x' :: t' := by
          refine lprod_inj ?_ ?_ h1 h2 ?_
          · intro w hw
            rcases List.mem_append.1 hw with hw | hw
            · exact h1 w (List.mem_cons_of_mem _ hw)
            · rw [List.mem_singleton.1 hw]; exact h1 x List.mem_cons_self
          · refine List.isChain_append.2 ⟨h2.tail, List.isChain_singleton _, fun u hu v hv => ?_⟩
            rw [List.getLast?_cons_cons] at hy
            rw [hy] at hu
            simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
            subst hu; subst hv; exact fun h => hxy h.symm
          · have h3 := hz (CoprodI.of x.2)
            have h4 : lprod (x :: x' :: t') = CoprodI.of x.2 * lprod (x' :: t') := by
              simp [lprod]
            have h5 : lprod ((x' :: t') ++ [x]) = lprod (x' :: t') * CoprodI.of x.2 := by
              simp [lprod, List.map_append, List.prod_append, mul_assoc]
            rw [h5]
            rw [h4, mul_assoc] at h3
            exact (mul_left_cancel h3).symm ▸ h4.symm ▸ rfl
        have h6 := congrArg List.head? e
        simp only [List.head?_cons, List.cons_append, Option.some.injEq] at h6
        have h7 : x.1 ≠ x'.1 := by
          rcases h2 with _ | _ | ⟨h, -⟩; exact h
        exact h7 (congrArg Sigma.fst h6).symm

end Word

section Coprod
variable {G H : Type} [Group G] [Group H]

/-- The two factors, as a family. -/
def Fam (G H : Type) : Bool → Type
  | true => G
  | false => H

instance : ∀ b, Group (Fam G H b)
  | true => inferInstanceAs (Group G)
  | false => inferInstanceAs (Group H)

/-- `G * H` embeds in the free product of the family. -/
def toFam : Monoid.Coprod G H →* CoprodI (Fam G H) :=
  Monoid.Coprod.lift (CoprodI.of (M := Fam G H) (i := true)) (CoprodI.of (M := Fam G H) (i := false))

/-- The inverse. -/
def ofFam : CoprodI (Fam G H) →* Monoid.Coprod G H :=
  CoprodI.lift fun b => match b with
    | true => (Monoid.Coprod.inl : G →* Monoid.Coprod G H)
    | false => (Monoid.Coprod.inr : H →* Monoid.Coprod G H)

theorem ofFam_true (g : G) : ofFam (CoprodI.of (M := Fam G H) (i := true) g) =
    (Monoid.Coprod.inl g : Monoid.Coprod G H) := by
  unfold ofFam; exact CoprodI.lift_of (M := Fam G H) _ (i := true) g

theorem ofFam_false (h : H) : ofFam (CoprodI.of (M := Fam G H) (i := false) h) =
    (Monoid.Coprod.inr h : Monoid.Coprod G H) := by
  unfold ofFam; exact CoprodI.lift_of (M := Fam G H) _ (i := false) h

theorem ofFam_toFam (z : Monoid.Coprod G H) : ofFam (toFam z) = z := by
  have : (ofFam (G := G) (H := H)).comp toFam = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · ext g; exact ofFam_true (G := G) (H := H) g
    · ext h; exact ofFam_false (G := G) (H := H) h
  exact DFunLike.congr_fun this z

theorem toFam_ofFam (z : CoprodI (Fam G H)) : toFam (ofFam z) = z := by
  have : (toFam (G := G) (H := H)).comp ofFam = MonoidHom.id _ := by
    apply CoprodI.ext_hom
    rintro (_ | _)
    · ext h
      exact congrArg toFam (ofFam_false (G := G) (H := H) h)
    · ext g
      exact congrArg toFam (ofFam_true (G := G) (H := H) g)
  exact DFunLike.congr_fun this z

/-- If `G * H` has a nontrivial central element, then `G` or `H` is trivial. -/
theorem coprod_center {z : Monoid.Coprod G H} (hz : ∀ g, Commute g z) (h1 : z ≠ 1) :
    (∀ g : G, g = 1) ∨ ∀ h : H, h = 1 := by
  by_contra hn
  push_neg at hn
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hn
  have h2 : toFam z = 1 := by
    refine coprodI_center (M := Fam G H) (fun g => ?_) (i := true) (j := false) (by simp)
      (a := a) ha (b := b) hb
    have := congrArg toFam (hz (ofFam g)).eq
    rwa [map_mul, map_mul, toFam_ofFam] at this
  apply h1
  rw [← ofFam_toFam z, h2, map_one]

/-- If `G` is trivial, `H → G * H` is onto. -/
theorem coprod_inr_surj (hG : ∀ g : G, g = 1) (z : Monoid.Coprod G H) :
    ∃ h : H, z = Monoid.Coprod.inr h := by
  induction z using Monoid.Coprod.induction_on with
  | inl g => exact ⟨1, by rw [hG g]; simp⟩
  | inr h => exact ⟨h, rfl⟩
  | mul x y hx hy =>
    obtain ⟨g, rfl⟩ := hx; obtain ⟨g', rfl⟩ := hy
    exact ⟨g * g', by simp⟩

end Coprod

end BingProblem
