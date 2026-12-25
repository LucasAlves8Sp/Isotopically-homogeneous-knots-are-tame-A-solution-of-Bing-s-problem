module

public import BingProblem.Setup
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Compactness.Compact

/-!
# Section 3: families of open embeddings, transport, clean steps

`KFam K U H` is a continuous family `H t : U → M`, `t ∈ [0,1]`, of open embeddings that preserve `K` and
its complement. `KFam.restart` runs such a family from time `s` to time `t`.
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

section General
variable {M : Type*} [TopologicalSpace M]

/-- A continuous family of open embeddings that preserve `K` and its complement. -/
structure KFam (K U : Set M) (H : ℝ → M → M) : Prop where
  isOpen : IsOpen U
  cont : ContinuousOn (fun z : ℝ × M => H z.1 z.2) (Icc 0 1 ×ˢ U)
  emb : ∀ t ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (U.domRestrict (H t))
  inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, H t x ∈ K ↔ x ∈ K

variable {K U : Set M} {H : ℝ → M → M}

theorem IsMotion.kfam {p : M} (h : IsMotion K p U H) : KFam K U H :=
  ⟨h.isOpen, h.cont, h.emb, h.inv⟩

theorem image_restrict {N : Type*} (f : M → N) (A : Set M) (hA : A ⊆ U) :
    U.domRestrict f '' (Subtype.val ⁻¹' A) = f '' A := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hA hx⟩, hx, rfl⟩

theorem injOn_of_emb {N : Type*} [TopologicalSpace N] {f : M → N}
    (h : IsOpenEmbedding (U.domRestrict f)) : InjOn f U :=
  injOn_iff_injective.2 h.injective

theorem contOn_of_emb {N : Type*} [TopologicalSpace N] {f : M → N}
    (h : IsOpenEmbedding (U.domRestrict f)) : ContinuousOn f U :=
  continuousOn_iff_continuous_domRestrict.2 h.continuous

theorem isOpen_image_of_emb {N : Type*} [TopologicalSpace N] {f : M → N}
    (h : IsOpenEmbedding (U.domRestrict f)) {A : Set M} (hA : A ⊆ U) (ho : IsOpen A) :
    IsOpen (f '' A) := by
  rw [← image_restrict f A hA]
  exact h.isOpenMap _ (ho.preimage continuous_subtype_val)

theorem emb_mono {N : Type*} [TopologicalSpace N] {f : M → N}
    (h : IsOpenEmbedding (U.domRestrict f)) {A : Set M} (hA : A ⊆ U) (ho : IsOpen A) :
    IsOpenEmbedding (A.domRestrict f) := by
  have : A.domRestrict f = U.domRestrict f ∘ Set.inclusion hA := rfl
  rw [this]
  refine h.comp ⟨IsEmbedding.inclusion hA, ?_⟩
  rw [Set.range_inclusion]
  exact ho.preimage continuous_subtype_val

/-- A continuous injective map that maps open subsets of `U` to open sets is an open embedding. -/
theorem emb_of_open {N : Type*} [TopologicalSpace N] {f : M → N} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) (ho : ∀ A ⊆ U, IsOpen A → IsOpen (f '' A)) :
    IsOpenEmbedding (U.domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 hc) (injOn_iff_injective.1 hi) ?_
  intro A hA
  have h1 : IsOpen (Subtype.val '' A : Set M) := hU.isOpenMap_subtype_val A hA
  have := ho _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) h1
  convert this using 1
  ext y; simp [Set.domRestrict]

theorem invFunOn_contOn {N : Type*} [TopologicalSpace N] [Nonempty M] {f : M → N}
    (h : IsOpenEmbedding (U.domRestrict f)) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  have hinv : Function.invFunOn f U (f x) = x := (injOn_of_emb h).leftInvOn_invFunOn hx
  intro V hV
  rw [hinv] at hV
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
  have hUo : IsOpen (f '' U) := by
    have := h.isOpen_range
    rwa [Set.range_domRestrict] at this
  by_cases hU : IsOpen U
  · refine mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((isOpen_image_of_emb h inter_subset_left (hU.inter hV'o)).mem_nhds ⟨x, ⟨hx, hxV'⟩, rfl⟩) ?_)
    rintro _ ⟨y, ⟨hy, hyV⟩, rfl⟩
    have : Function.invFunOn f U (f y) = y := (injOn_of_emb h).leftInvOn_invFunOn hy
    simpa [this] using hV'V hyV
  · have ho : IsOpen (U.domRestrict f '' (Subtype.val ⁻¹' V')) :=
      h.isOpenMap _ (hV'o.preimage continuous_subtype_val)
    refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds ⟨⟨x, hx⟩, hxV', rfl⟩) ?_)
    rintro _ ⟨⟨y, hy⟩, hyV, rfl⟩
    have : Function.invFunOn f U (f y) = y := (injOn_of_emb h).leftInvOn_invFunOn hy
    simpa [this] using hV'V hyV

/-- The family that runs `H` from time `s` to time `t`, defined on `H s '' U`. -/
def restart [Nonempty M] (U : Set M) (H : ℝ → M → M) (s t : ℝ) (τ : ℝ) (x : M) : M :=
  H (s + τ * (t - s)) (Function.invFunOn (H s) U x)

theorem conv_mem {s t τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : s + τ * (t - s) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hs; obtain ⟨h3, h4⟩ := ht; obtain ⟨h5, h6⟩ := hτ
  constructor <;> nlinarith

namespace KFam
variable (h : KFam K U H)
include h

theorem restart_apply [Nonempty M] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t τ : ℝ) {y : M}
    (hy : y ∈ U) : restart U H s t τ (H s y) = H (s + τ * (t - s)) y := by
  unfold restart
  rw [(injOn_of_emb (h.emb s hs)).leftInvOn_invFunOn hy]

theorem restart_kfam [Nonempty M] {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    KFam K (H s '' U) (restart U H s t) where
  isOpen := isOpen_image_of_emb (h.emb s hs) Subset.rfl h.isOpen
  cont := by
    have h1 : ContinuousOn (fun z : ℝ × M => (s + z.1 * (t - s), Function.invFunOn (H s) U z.2))
        (Icc 0 1 ×ˢ (H s '' U)) := by
      refine ContinuousOn.prodMk (by fun_prop) ?_
      exact (invFunOn_contOn (h.emb s hs)).comp continuous_snd.continuousOn fun z hz => hz.2
    refine h.cont.comp h1 ?_
    rintro ⟨τ, _⟩ ⟨hτ, y, hy, rfl⟩
    refine ⟨conv_mem hs ht hτ, ?_⟩
    simp only [(injOn_of_emb (h.emb s hs)).leftInvOn_invFunOn hy]
    exact hy
  emb := by
    intro τ hτ
    have hem := h.emb _ (conv_mem hs ht hτ)
    refine emb_of_open (isOpen_image_of_emb (h.emb s hs) Subset.rfl h.isOpen) ?_ ?_ ?_
    · refine (contOn_of_emb hem).comp (invFunOn_contOn (h.emb s hs)) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [(injOn_of_emb (h.emb s hs)).leftInvOn_invFunOn hy]; exact hy
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ he
      rw [h.restart_apply hs t τ hy, h.restart_apply hs t τ hy'] at he
      rw [injOn_of_emb hem hy hy' he]
    · intro A hA hAo
      have : restart U H s t τ '' A = H (s + τ * (t - s)) '' (U ∩ H s ⁻¹' A) := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y, hy, rfl⟩ := hA hx
          exact ⟨y, ⟨hy, hx⟩, (h.restart_apply hs t τ hy).symm⟩
        · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
          exact ⟨H s y, hyA, h.restart_apply hs t τ hy⟩
      rw [this]
      exact isOpen_image_of_emb hem inter_subset_left
        ((contOn_of_emb (h.emb s hs)).isOpen_inter_preimage h.isOpen hAo)
  inv := by
    rintro τ hτ _ ⟨y, hy, rfl⟩
    rw [h.restart_apply hs t τ hy, h.inv _ (conv_mem hs ht hτ) y hy, h.inv s hs y hy]

theorem restart_zero [Nonempty M] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∀ x ∈ H s '' U, restart U H s t 0 x = x := by
  rintro _ ⟨y, hy, rfl⟩
  rw [h.restart_apply hs t 0 hy]; simp

theorem mono {V : Set M} (hV : V ⊆ U) (ho : IsOpen V) : KFam K V H :=
  ⟨ho, h.cont.mono (prod_mono Subset.rfl hV), fun t ht => emb_mono (h.emb t ht) hV ho,
    fun t ht x hx => h.inv t ht x (hV hx)⟩

theorem track_cont {y : M} (hy : y ∈ U) : ContinuousOn (fun t => H t y) (Icc 0 1) :=
  h.cont.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t, y)) _) fun t ht => ⟨ht, hy⟩

end KFam

/-- A motion can be cut and rescaled so that `p` is moved at every positive time. -/
theorem IsMotion.trim [T2Space M] {p : M} (h : IsMotion K p U H) :
    ∃ U' H', IsMotion K p U' H' ∧ ∀ t ∈ Ioc (0 : ℝ) 1, H' t p ≠ p := by
  haveI : Nonempty M := ⟨p⟩
  obtain ⟨t₁, ht₁, hne⟩ := h.moves
  set S : Set ℝ := Icc 0 t₁ ∩ (fun t => H t p) ⁻¹' {p}
  have hc : ContinuousOn (fun t => H t p) (Icc 0 t₁) :=
    (h.kfam.track_cont h.mem).mono (Icc_subset_Icc_right ht₁.2)
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, h.zero p h.mem⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hS.exists_isGreatest ⟨0, hS0⟩
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.1, ht₀.1.2.trans ht₁.2⟩
  have hp : H t₀ p = p := ht₀.2
  have hlt : t₀ < t₁ := lt_of_le_of_ne ht₀.1.2 fun he => hne (he ▸ hp)
  have hk := h.kfam.restart_kfam ht₀' ht₁
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, restart U H t₀ t₁ t p ≠ p := by
    intro t ht he
    have e1 : restart U H t₀ t₁ t p = H (t₀ + t * (t₁ - t₀)) p := by
      conv_lhs => rw [← hp]
      exact h.kfam.restart_apply ht₀' t₁ t h.mem
    rw [e1] at he
    have hpos : 0 < t * (t₁ - t₀) := mul_pos ht.1 (sub_pos.2 hlt)
    have hle : t * (t₁ - t₀) ≤ t₁ - t₀ := by
      have := mul_le_mul_of_nonneg_right ht.2 (sub_pos.2 hlt).le
      linarith
    have : t₀ + t * (t₁ - t₀) ∈ S := ⟨⟨by linarith [ht₀.1.1], by linarith⟩, he⟩
    have := hmax this
    linarith
  exact ⟨H t₀ '' U, restart U H t₀ t₁, ⟨hk.isOpen, ⟨p, h.mem, hp⟩, hk.cont,
    h.kfam.restart_zero ht₀' t₁, hk.emb, hk.inv, 1, ⟨zero_le_one, le_rfl⟩,
    key 1 ⟨zero_lt_one, le_rfl⟩⟩, key⟩

end General

/-! ### Families in `ℝ³` -/

/-- The family `H`, frozen outside `[0,1]`. -/
def clamp {α : Type*} (H : ℝ → α) (t : ℝ) : α := H (max 0 (min 1 t))

theorem clamp_eq {α : Type*} (H : ℝ → α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp H t = H t := by
  unfold clamp; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_contAt {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {U : Set M}
    (hU : IsOpen U) {H : ℝ → M → N}
    (hc : ContinuousOn (fun z : ℝ × M => H z.1 z.2) (Icc 0 1 ×ˢ U)) (t : ℝ) {y : M} (hy : y ∈ U) :
    ContinuousAt (fun z : ℝ × M => clamp H z.1 z.2) (t, y) := by
  have h1 : ContinuousOn (fun z : ℝ × M => clamp H z.1 z.2) (univ ×ˢ U) := by
    have : ContinuousOn (fun z : ℝ × M => (max 0 (min 1 z.1), z.2)) (univ ×ˢ U) := by fun_prop
    exact hc.comp this fun z hz => ⟨clamp_mem z.1, hz.2⟩
  exact h1.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hy⟩)

/-- The ball argument of Lemma 3.2: if `f` maps the sphere around `y` off `B(x, δ)` and `f y ∈ B(x, δ)`,
then the image of the ball contains `B(x, δ)`. -/
theorem ball_subset_image {U : Set E3} {f : E3 → E3} (h : IsOpenEmbedding (U.domRestrict f)) {y x : E3}
    {ρ δ : ℝ} (hρ : 0 < ρ) (hU : closedBall y ρ ⊆ U) (hy : f y ∈ ball x δ)
    (hs : ∀ z ∈ sphere y ρ, δ ≤ dist (f z) x) : ball x δ ⊆ f '' ball y ρ := by
  have hc : IsCompact (f '' closedBall y ρ) :=
    (isCompact_closedBall y ρ).image_of_continuousOn ((contOn_of_emb h).mono hU)
  refine (convex_ball x δ).isPreconnected.subset_left_of_subset_union
    (isOpen_image_of_emb h (ball_subset_closedBall.trans hU) isOpen_ball)
    hc.isClosed.isOpen_compl ?_ ?_ ⟨f y, hy, y, mem_ball_self hρ, rfl⟩
  · exact disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  · intro w hw
    by_cases hw' : w ∈ f '' closedBall y ρ
    · obtain ⟨z, hz, rfl⟩ := hw'
      rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, hlt, rfl⟩
      · exact absurd (mem_ball.1 hw) (not_lt.2 (hs z heq))
    · exact Or.inr hw'

section Fam
variable {U : Set E3} {F : ℝ → E3 → E3} (hU : IsOpen U)
  (hF : ContinuousOn (fun z : ℝ × E3 => F z.1 z.2) (Icc 0 1 ×ˢ U))
  (he : ∀ τ ∈ Icc (0 : ℝ) 1, IsOpenEmbedding (U.domRestrict (F τ)))
include hU hF

/-- Uniform continuity of the family at a point. -/
theorem fam_small {y : E3} (hy : y ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, closedBall y ρ ⊆ U ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall y ρ,
      dist (F s z) (F s y) < r := by
  have h1 : ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1, dist (clamp F s z) (clamp F s y) < r := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have c1 : ContinuousAt (fun q : E3 × ℝ => dist (clamp F q.2 q.1) (clamp F q.2 y)) (y, s) := by
      refine Filter.Tendsto.dist ?_ ?_
      · exact ContinuousAt.comp (x := (y, s)) (f := fun q : E3 × ℝ => (q.2, q.1))
          (clamp_contAt hU hF s hy) (by fun_prop)
      · exact ContinuousAt.comp (x := (y, s)) (f := fun q : E3 × ℝ => (q.2, y))
          (clamp_contAt hU hF s hy) (by fun_prop)
    exact c1.eventually_lt continuousAt_const (by simpa using hr)
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.and (hU.mem_nhds hy))
  refine ⟨ρ, hρ, fun z hz => (hball hz).2, fun s hs z hz => ?_⟩
  have := (hball hz).1 s hs
  rwa [clamp_eq F hs] at this

include he

/-- Joint openness of the family. -/
theorem fam_open {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {y : E3} (hy : y ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 ((τ₀, F τ₀ y) : ℝ × E3), ∃ y' ∈ U, dist y' y < ε ∧ clamp F z.1 y' = z.2 := by
  obtain ⟨ρ', hρ', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
  set ρ := min ρ' (ε / 2)
  have hρ : 0 < ρ := lt_min hρ' (half_pos hε)
  have hsub : closedBall y ρ ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hball
  have h1 : ∀ᶠ q in 𝓝 ((τ₀, (0 : ℝ)) : ℝ × ℝ), ∀ z ∈ sphere y ρ,
      q.2 < dist (clamp F q.1 z) (F τ₀ y) := by
    refine (isCompact_sphere y ρ).eventually_forall_of_forall_eventually fun z hz => ?_
    have hzU : z ∈ U := hsub (sphere_subset_closedBall hz)
    have c1 : ContinuousAt (fun q : (ℝ × ℝ) × E3 => dist (clamp F q.1.1 q.2) (F τ₀ y))
        ((τ₀, (0 : ℝ)), z) := by
      refine Filter.Tendsto.dist ?_ continuousAt_const
      exact ContinuousAt.comp (x := (((τ₀, (0 : ℝ)), z) : (ℝ × ℝ) × E3))
        (f := fun q : (ℝ × ℝ) × E3 => (q.1.1, q.2)) (clamp_contAt hU hF τ₀ hzU) (by fun_prop)
    have c2 : ContinuousAt (fun q : (ℝ × ℝ) × E3 => q.1.2) ((τ₀, (0 : ℝ)), z) := by fun_prop
    refine c2.eventually_lt c1 ?_
    simp only [clamp_eq F hτ₀]
    refine dist_pos.2 fun heq => ?_
    have := injOn_of_emb (he τ₀ hτ₀) hzU hy heq
    rw [this] at hz
    simp only [mem_sphere, dist_self] at hz
    exact hρ.ne hz
  rw [nhds_prod_eq] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h1
  obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.1 hB
  have hδB : η / 2 ∈ B := hηB (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη)
  have c3 : ∀ᶠ τ in 𝓝 τ₀, dist (clamp F τ y) (F τ₀ y) < η / 2 := by
    have : ContinuousAt (fun τ => dist (clamp F τ y) (F τ₀ y)) τ₀ := by
      refine Filter.Tendsto.dist ?_ continuousAt_const
      exact ContinuousAt.comp (x := τ₀) (f := fun τ : ℝ => (τ, y)) (clamp_contAt hU hF τ₀ hy)
        (by fun_prop)
    exact this.eventually_lt continuousAt_const (by simp [clamp_eq F hτ₀, hη])
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem hA c3) (ball_mem_nhds (F τ₀ y) (half_pos hη))]
  rintro ⟨τ, x⟩ ⟨⟨hτA, hτ⟩, hx⟩
  have hem : IsOpenEmbedding (U.domRestrict (clamp F τ)) := he _ (clamp_mem τ)
  have hsph : ∀ z ∈ sphere y ρ, η / 2 ≤ dist (clamp F τ z) (F τ₀ y) := fun z hz =>
    (hAB (mk_mem_prod hτA hδB) z hz).le
  obtain ⟨y', hy', hy'x⟩ := ball_subset_image hem hρ hsub hτ hsph hx
  refine ⟨y', hsub (ball_subset_closedBall hy'), ?_, hy'x⟩
  calc dist y' y < ρ := hy'
    _ ≤ ε / 2 := min_le_right _ _
    _ < ε := half_lt_self hε

/-- **Lemma 3.3** for open embeddings. -/
theorem inverse_family :
    ∃ (𝒪 : Set (ℝ × E3)) (Finv : ℝ × E3 → E3), IsOpen 𝒪 ∧
      {z : ℝ × E3 | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} = 𝒪 ∩ Icc 0 1 ×ˢ univ ∧
      ContinuousOn Finv {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U} ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Finv (τ, F τ y) = y := by
  set D : Set (ℝ × E3) := {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ F z.1 '' U}
  have hD : ∀ z ∈ D, ∀ᶠ z' in 𝓝 z, z' ∈ {z : ℝ × E3 | z.2 ∈ clamp F z.1 '' U} := by
    rintro ⟨τ, x⟩ ⟨hτ, y, hy, hyx⟩
    simp only at hyx; subst hyx
    filter_upwards [fam_open hU hF he hτ hy one_pos] with z' hz'
    obtain ⟨y', hy', -, h⟩ := hz'
    exact ⟨y', hy', h⟩
  refine ⟨interior {z : ℝ × E3 | z.2 ∈ clamp F z.1 '' U},
    fun z => Function.invFunOn (F z.1) U z.2, isOpen_interior, ?_, ?_, ?_⟩
  · ext z; constructor
    · intro hz; exact ⟨mem_interior_iff_mem_nhds.2 (hD z hz), hz.1, mem_univ _⟩
    · rintro ⟨hz, hz1, -⟩
      refine ⟨hz1, ?_⟩
      have := interior_subset hz
      simpa only [mem_setOf_eq, clamp_eq F hz1] using this
  · rintro ⟨τ, x⟩ ⟨hτ, y, hy, hyx⟩
    simp only at hyx hτ; subst hyx
    have e1 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, Function.invFunOn (F τ) U (F τ y) = y :=
      fun τ hτ y hy => (injOn_of_emb (he τ hτ)).leftInvOn_invFunOn hy
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    simp only [e1 τ hτ y hy]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (fam_open hU hF he hτ hy hε), self_mem_nhdsWithin]
    rintro ⟨τ', x'⟩ ⟨y', hy', hd, hyx'⟩ ⟨hτ', -⟩
    simp only at hyx' hτ' ⊢
    rw [clamp_eq F hτ'] at hyx'
    rw [← hyx', e1 τ' hτ' y' hy']; exact hd
  · intro τ hτ y hy
    exact (injOn_of_emb (he τ hτ)).leftInvOn_invFunOn hy

/-- **Lemma 3.2 (transport)**, for a family and a base point. -/
theorem fam_transport {p : E3} (hp : p ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ball (F t p) r' ⊆ F t '' U ∧
      ∀ y ∈ U, F t y ∈ ball (F t p) r' → F s y ∈ ball (F s p) r := by
  obtain ⟨ρ, hρ, hsub, hsmall⟩ := fam_small hU hF hp hr
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ sphere p ρ,
      δ < dist (clamp F q.1 q.2) (clamp F q.1 p) := by
    refine (isCompact_Icc.prod (isCompact_sphere p ρ)).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    simp only at ht hz
    have hzU : z ∈ U := hsub (sphere_subset_closedBall hz)
    have c1 : ContinuousAt (fun q : ℝ × (ℝ × E3) => dist (clamp F q.2.1 q.2.2) (clamp F q.2.1 p))
        ((0 : ℝ), (t, z)) := by
      refine Filter.Tendsto.dist ?_ ?_
      · exact ContinuousAt.comp (x := (((0 : ℝ), (t, z)) : ℝ × (ℝ × E3)))
          (f := fun q : ℝ × (ℝ × E3) => (q.2.1, q.2.2)) (clamp_contAt hU hF t hzU) (by fun_prop)
      · exact ContinuousAt.comp (x := (((0 : ℝ), (t, z)) : ℝ × (ℝ × E3)))
          (f := fun q : ℝ × (ℝ × E3) => (q.2.1, p)) (clamp_contAt hU hF t hp) (by fun_prop)
    have c2 : ContinuousAt (fun q : ℝ × (ℝ × E3) => q.1) ((0 : ℝ), (t, z)) := by fun_prop
    refine c2.eventually_lt c1 ?_
    simp only [clamp_eq F ht]
    refine dist_pos.2 fun heq => ?_
    have := injOn_of_emb (he t ht) hzU hp heq
    rw [this] at hz
    simp only [mem_sphere, dist_self] at hz
    exact hρ.ne hz
  obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.1 h1
  have hδ := hηB (show η / 2 ∈ ball 0 η by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη)
  refine ⟨η / 2, half_pos hη, fun s hs t ht => ?_⟩
  have hb : ball (F t p) (η / 2) ⊆ F t '' ball p ρ :=
    ball_subset_image (he t ht) hρ hsub (mem_ball_self (half_pos hη)) fun z hz => by
      have := hδ (t, z) ⟨ht, hz⟩
      simp only [clamp_eq F ht] at this; exact this.le
  refine ⟨hb.trans (image_mono (ball_subset_closedBall.trans hsub)), fun y hy hyt => ?_⟩
  obtain ⟨y', hy', heq⟩ := hb hyt
  have := injOn_of_emb (he t ht) (hsub (ball_subset_closedBall hy')) hy heq
  subst this
  exact hsmall s hs y' (ball_subset_closedBall hy')

end Fam

end BingProblem
