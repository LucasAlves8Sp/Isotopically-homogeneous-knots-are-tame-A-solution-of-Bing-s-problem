module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sections along a path that may go back and forth

An abstract form of the argument of Section 6. `A t` is an open interval of levels around `u t`, on
which a "local section" with index `t` is defined; `R t t' d` says that the sections `t` and `t'` agree
near the level `d`. If neighbouring sections agree, then any two sections agree at a common level
that the path `u` visits twice: on a line there is no monodromy.
-/

@[expose] public section

open Set Topology Filter

namespace BingProblem

variable {u : ℝ → ℝ} {A : ℝ → Set ℝ} {R : ℝ → ℝ → ℝ → Prop}

/-- The sections along `[t₀, T]` fit together to one section `E` over an interval `J`. -/
def Glued (u : ℝ → ℝ) (A : ℝ → Set ℝ) (R : ℝ → ℝ → ℝ → Prop) (t₀ T : ℝ) : Prop :=
  ∃ (J : Set ℝ) (E : ℝ → ℝ), IsOpen J ∧ J.OrdConnected ∧ (∀ d ∈ J, d ∈ A (E d)) ∧
    (∀ d ∈ J, ∀ᶠ d' in 𝓝 d, R (E d) (E d') d') ∧ ∀ t ∈ Icc t₀ T, u t ∈ J ∧ R (E (u t)) t (u t)

theorem glued_all (hu : Continuous u) (hAo : ∀ t, IsOpen (A t)) (hAc : ∀ t, (A t).OrdConnected)
    (hA : ∀ t, u t ∈ A t) (hrefl : ∀ t, ∀ d ∈ A t, R t t d)
    (hsymm : ∀ t t' d, R t t' d → R t' t d)
    (htrans : ∀ t t' t'' d, d ∈ A t' → R t t' d → R t' t'' d → R t t'' d)
    (hmove : ∀ t t', ∀ d ∈ A t ∩ A t', ∀ d' ∈ A t ∩ A t', R t t' d → R t t' d')
    (hloc : ∀ t, ∀ᶠ t' in 𝓝 t, R t t' (u t')) (t₀ : ℝ) : ∀ T, t₀ ≤ T → Glued u A R t₀ T := by
  have hmono : ∀ T T', T' ≤ T → Glued u A R t₀ T → Glued u A R t₀ T' := by
    rintro T T' h ⟨J, E, h1, h2, h3, h4, h5⟩
    exact ⟨J, E, h1, h2, h3, h4, fun t ht => h5 t ⟨ht.1, ht.2.trans h⟩⟩
  have hbase : Glued u A R t₀ t₀ := by
    refine ⟨A t₀, fun _ => t₀, hAo t₀, hAc t₀, fun d hd => hd, fun d hd => ?_, fun t ht => ?_⟩
    · filter_upwards [(hAo t₀).mem_nhds hd] with d' hd' using hrefl t₀ d' hd'
    · have : t = t₀ := le_antisymm ht.2 ht.1
      subst this; exact ⟨hA t, hrefl t _ (hA t)⟩
  -- the local step
  have hstep : ∀ s, ∃ η > 0, ∀ T ∈ Ioo (s - η) (s + η), ∀ T' ∈ Ioo (s - η) (s + η), t₀ ≤ T →
      Glued u A R t₀ T → Glued u A R t₀ T' := by
    intro s
    have h1 : ∀ᶠ t' in 𝓝 s, u t' ∈ A s := hu.continuousAt ((hAo s).mem_nhds (hA s))
    obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1 (h1.and (hloc s))
    rw [Real.ball_eq_Ioo] at hηs
    refine ⟨η, hη, fun T hT T' hT' h0T hG => ?_⟩
    rcases le_total T' T with hle | hle
    · exact hmono T T' hle hG
    obtain ⟨J, E, hJo, hJc, hJA, hJl, hJt⟩ := hG
    have huT := hJt T ⟨h0T, le_rfl⟩
    -- compatibility of `E` with the section `s` on `J ∩ A s`
    have hcomp : ∀ d ∈ J ∩ A s, R (E d) s d := by
      have hT1 : u T ∈ J ∩ A s := ⟨huT.1, (hηs hT).1⟩
      have hRT : R (E (u T)) s (u T) :=
        htrans _ T _ _ (hA T) huT.2 (hsymm _ _ _ (hηs hT).2)
      have hlc : ∀ d ∈ J ∩ A s, ∀ᶠ d' in 𝓝 d, d' ∈ J ∩ A s ∧ (R (E d') s d' ↔ R (E d) s d) := by
        intro d hd
        filter_upwards [hJl d hd.1, (hAo (E d)).mem_nhds (hJA d hd.1), hJo.mem_nhds hd.1,
          (hAo s).mem_nhds hd.2] with d' h1 h2 h3 h4
        refine ⟨⟨h3, h4⟩, fun h => ?_, fun h => ?_⟩
        · exact hmove _ _ d' ⟨h2, h4⟩ d ⟨hJA d hd.1, hd.2⟩
            (htrans _ (E d') _ _ (hJA d' h3) h1 h)
        · exact htrans _ (E d) _ _ h2 (hsymm _ _ _ h1)
            (hmove _ _ d ⟨hJA d hd.1, hd.2⟩ d' ⟨h2, h4⟩ h)
      have hpre : IsPreconnected (J ∩ A s) := (hJc.inter (hAc s)).isPreconnected
      intro d hd
      by_contra hn
      have hP : IsOpen {d | d ∈ J ∩ A s ∧ R (E d) s d} := by
        rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hx'⟩
        filter_upwards [hlc x hx] with y hy using ⟨hy.1, hy.2.2 hx'⟩
      have hQ : IsOpen {d | d ∈ J ∩ A s ∧ ¬ R (E d) s d} := by
        rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hx'⟩
        filter_upwards [hlc x hx] with y hy using ⟨hy.1, fun h => hx' (hy.2.1 h)⟩
      obtain ⟨x, -, hx1, hx2⟩ := hpre _ _ hP hQ (fun x hx => by
        by_cases h : R (E x) s x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩) ⟨u T, hT1, hT1, hRT⟩ ⟨d, hd, hd, hn⟩
      exact hx2.2 hx1.2
    classical
    refine ⟨J ∪ A s, fun d => if d ∈ J then E d else s, hJo.union (hAo s), ?_, ?_, ?_, ?_⟩
    · exact (IsPreconnected.union (u T) huT.1 (hηs hT).1 hJc.isPreconnected
        (hAc s).isPreconnected).ordConnected
    · intro d hd
      by_cases h : d ∈ J
      · simp only [h, ite_true]; exact hJA d h
      · simp only [h, ite_false]; exact hd.resolve_left h
    · intro d hd
      by_cases h : d ∈ J
      · filter_upwards [hJl d h, hJo.mem_nhds h] with d' h1 h2
        simp only [h, h2, ite_true]; exact h1
      · have hds := hd.resolve_left h
        filter_upwards [(hAo s).mem_nhds hds] with d' h1
        by_cases h2 : d' ∈ J
        · simp only [h, h2, ite_true, ite_false]; exact hsymm _ _ _ (hcomp d' ⟨h2, h1⟩)
        · simp only [h, h2, ite_false]; exact hrefl s d' h1
    · intro t ht
      by_cases htT : t ≤ T
      · obtain ⟨h1, h2⟩ := hJt t ⟨ht.1, htT⟩
        refine ⟨Or.inl h1, ?_⟩
        simp only [h1, ite_true]; exact h2
      · have htI : t ∈ Ioo (s - η) (s + η) := ⟨hT.1.trans (not_le.1 htT), ht.2.trans_lt hT'.2⟩
        obtain ⟨h1, h2⟩ := hηs htI
        refine ⟨Or.inr h1, ?_⟩
        by_cases h3 : u t ∈ J
        · simp only [h3, ite_true]
          exact htrans _ s _ _ h1 (hcomp _ ⟨h3, h1⟩) h2
        · simp only [h3, ite_false]; exact h2
  -- connectedness of `[t₀, ∞)`
  intro T hT
  by_contra hn
  choose η hη hηs using hstep
  set P := ⋃ s ∈ {s | t₀ ≤ s ∧ Glued u A R t₀ s}, Ioo (s - η s) (s + η s)
  set Q := ⋃ s ∈ {s | t₀ ≤ s ∧ ¬ Glued u A R t₀ s}, Ioo (s - η s) (s + η s)
  have hP : IsOpen P := isOpen_biUnion fun s _ => isOpen_Ioo
  have hQ : IsOpen Q := isOpen_biUnion fun s _ => isOpen_Ioo
  have hself : ∀ s, s ∈ Ioo (s - η s) (s + η s) := fun s =>
    ⟨by linarith [hη s], by linarith [hη s]⟩
  obtain ⟨x, hx, hxP, hxQ⟩ := isPreconnected_Ici (a := t₀) P Q hP hQ (fun s hs => by
      by_cases h : Glued u A R t₀ s
      · exact Or.inl (mem_biUnion (show s ∈ {s | t₀ ≤ s ∧ Glued u A R t₀ s} from ⟨hs, h⟩) (hself s))
      · exact Or.inr (mem_biUnion (show s ∈ {s | t₀ ≤ s ∧ ¬ Glued u A R t₀ s} from ⟨hs, h⟩)
          (hself s)))
    ⟨t₀, self_mem_Ici, mem_biUnion
      (show t₀ ∈ {s | t₀ ≤ s ∧ Glued u A R t₀ s} from ⟨le_rfl, hbase⟩) (hself t₀)⟩
    ⟨T, hT, mem_biUnion (show T ∈ {s | t₀ ≤ s ∧ ¬ Glued u A R t₀ s} from ⟨hT, hn⟩) (hself T)⟩
  obtain ⟨s, ⟨hs0, hs⟩, hxs⟩ := mem_iUnion₂.1 hxP
  obtain ⟨s', ⟨hs0', hs'⟩, hxs'⟩ := mem_iUnion₂.1 hxQ
  exact hs' (hηs s' x hxs' s' (hself s') hx (hηs s s (hself s) x hxs hs0 hs))

/-- **No monodromy over a line.** -/
theorem agree_of_same_level (hu : Continuous u) (hAo : ∀ t, IsOpen (A t))
    (hAc : ∀ t, (A t).OrdConnected) (hA : ∀ t, u t ∈ A t) (hrefl : ∀ t, ∀ d ∈ A t, R t t d)
    (hsymm : ∀ t t' d, R t t' d → R t' t d)
    (htrans : ∀ t t' t'' d, d ∈ A t' → R t t' d → R t' t'' d → R t t'' d)
    (hmove : ∀ t t', ∀ d ∈ A t ∩ A t', ∀ d' ∈ A t ∩ A t', R t t' d → R t t' d')
    (hloc : ∀ t, ∀ᶠ t' in 𝓝 t, R t t' (u t')) {t t' : ℝ} (h : u t = u t') : R t t' (u t) := by
  have key : ∀ t t', t ≤ t' → u t = u t' → R t t' (u t) := by
    intro t t' hle h
    obtain ⟨J, E, -, -, hJA, -, hJ⟩ :=
      glued_all hu hAo hAc hA hrefl hsymm htrans hmove hloc t t' hle
    obtain ⟨h1, h2⟩ := hJ t ⟨le_rfl, hle⟩
    obtain ⟨-, h4⟩ := hJ t' ⟨hle, le_rfl⟩
    rw [← h] at h4
    exact htrans _ (E (u t)) _ _ (hJA _ h1) (hsymm _ _ _ h2) h4
  rcases le_total t t' with hle | hle
  · exact key t t' hle h
  · have := key t' t hle h.symm
    rw [h]; exact hsymm _ _ _ this

end BingProblem
