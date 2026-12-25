module

public import BingProblem.Tube
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lemma 4.3: the closed-up manifold `X`
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

section Chart
variable {O : Set E3} {X : Type} [TopologicalSpace X] {P : O → X}

/-- The charts of `X` that are inverse to `P`. -/
def InvChart (P : O → X) (φ : OpenPartialHomeomorph X E3) : Prop :=
  ∀ z ∈ φ.target, ∃ hz : z ∈ O, φ.symm z = P ⟨z, hz⟩

/-- A local homeomorphism from an open subset of `ℝ³` has inverse charts. -/
theorem exists_invChart (hO : IsOpen O) (hP : IsLocalHomeomorph P) (y : O) :
    ∃ φ : OpenPartialHomeomorph X E3, P y ∈ φ.source ∧ InvChart P φ := by
  haveI : Nonempty O := ⟨y⟩
  obtain ⟨e, hy, he⟩ := hP y
  set i := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O → E3)
  refine ⟨e.symm.trans i, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, by simp [i]⟩
    rw [he]; exact e.map_source hy
  · intro z hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    have hz1 : z ∈ O := by simpa [i] using hz.1
    refine ⟨hz1, ?_⟩
    have : i.symm z = ⟨z, hz1⟩ := by
      have h2 := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
        (Subtype.val : O → E3) (x := ⟨z, hz1⟩)
      exact h2
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, this,
      OpenPartialHomeomorph.symm_symm, he]

end Chart

/-- `f` preserves orientation at `x`, tested on the sphere of radius `r`. -/
def OrientationAtScale (f : E3 → E3) (x : E3) (r : ℝ) : Prop :=
  ContinuousOn f (closedBall x r) ∧ InjOn f (closedBall x r) ∧ ∃ F : ℝ × E3 → E3,
    ContinuousOn F (Icc 0 1 ×ˢ sphere 0 r) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : E3) r, F (t, z) ≠ 0) ∧
    (∀ z ∈ sphere (0 : E3) r, F (0, z) = z) ∧ ∀ z ∈ sphere (0 : E3) r, F (1, z) = f (x + z) - f x

theorem orientation_congr {f g : E3 → E3} {x : E3} (hfg : f =ᶠ[𝓝 x] g) {R : ℝ} (hR : 0 < R)
    (hg : ∀ r, 0 < r → r < R → OrientationAtScale g x r) : OrientationPreservingAt f x := by
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hfg
  set r := min ε (R / 2)
  have hr : 0 < r := lt_min hε (half_pos hR)
  have hs : ∀ y ∈ closedBall x r, f y = g y := fun y hy =>
    hεs (closedBall_subset_closedBall (min_le_left _ _) hy)
  obtain ⟨h1, h2, F, h3, h4, h5, h6⟩ := hg r hr ((min_le_right _ _).trans_lt (half_lt_self hR))
  refine ⟨r, hr, h1.congr hs, fun a ha b hb hab => h2 ha hb (by rw [← hs a ha, ← hs b hb, hab]),
    F, h3, h4, h5, fun z hz => ?_⟩
  rw [h6 z hz, hs x (mem_closedBall_self hr.le), hs (x + z) (by
    simpa [mem_closedBall, dist_eq_norm] using (mem_sphere_zero_iff_norm.1 hz).le)]

theorem orientationAtScale_id (x : E3) (r : ℝ) (hr : 0 < r) : OrientationAtScale id x r :=
  ⟨continuousOn_id, injOn_id _, fun q => q.2, by fun_prop,
    fun t _ z hz h => by simp only at h; rw [h] at hz; simp at hz; exact hr.ne hz,
    fun z _ => rfl, fun z _ => by simp⟩

section Step
variable {K : Set E3} {κ : ℝ → E3} {v₀ v₁ : ℝ} {Ua : Set E3} {G : ℝ → E3 → E3} {u : ℝ → ℝ}
  (h : IsCleanStep K κ v₀ v₁ Ua G u)
include h

theorem orientationAtScale_step {y : E3} {r : ℝ} (hr : 0 < r) (hsub : closedBall y r ⊆ Ua) :
    OrientationAtScale (G 1) y r := by
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy : y ∈ Ua := hsub (mem_closedBall_self hr.le)
  have hs : ∀ z ∈ sphere (0 : E3) r, y + z ∈ Ua := fun z hz => hsub (by
    simpa [mem_closedBall, dist_eq_norm] using (mem_sphere_zero_iff_norm.1 hz).le)
  refine ⟨(contOn_of_emb (h.emb 1 o1)).mono hsub, (injOn_of_emb (h.emb 1 o1)).mono hsub,
    fun q => G q.1 (y + q.2) - G q.1 y, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.sub ?_ ?_
    · exact h.cont.comp (f := fun q : ℝ × E3 => (q.1, y + q.2)) (by fun_prop)
        fun q hq => ⟨hq.1, hs _ hq.2⟩
    · exact h.cont.comp (f := fun q : ℝ × E3 => (q.1, y)) (by fun_prop) fun q hq => ⟨hq.1, hy⟩
  · intro t ht z hz he
    have := injOn_of_emb (h.emb _ ht) (hs z hz) hy (sub_eq_zero.1 he)
    have hz0 : z = 0 := by simpa using this
    rw [hz0] at hz; simp at hz; exact hr.ne hz
  · intro z hz; simp only; rw [h.zero _ (hs z hz), h.zero _ hy]; simp
  · intro z _; rfl

/-- The inverse of the gluing map preserves orientation: use the inverse maps `(G t)⁻¹`. -/
theorem orientationAtScale_inv {y : E3} (hy : y ∈ Ua) :
    ∃ R > 0, ∀ r, 0 < r → r < R →
      OrientationAtScale (Function.invFunOn (G 1) Ua) (G 1 y) r := by
  have o0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, Fi, -, -, hFc, hFi⟩ := inverse_family h.isOpen h.cont h.emb
  obtain ⟨R, hR, hRs⟩ := fam_transport h.isOpen h.cont h.emb hy one_pos
  have him : ∀ t ∈ Icc (0 : ℝ) 1, ball (G t y) R ⊆ G t '' Ua := fun t ht => (hRs t ht t ht).1
  have hinv : ∀ x ∈ G 1 '' Ua, Function.invFunOn (G 1) Ua x = Fi (1, x) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hFi 1 o1 x hx]; exact (injOn_of_emb (h.emb 1 o1)).leftInvOn_invFunOn hx
  refine ⟨R, hR, fun r hr hrR => ?_⟩
  have hs : ∀ t, ∀ z ∈ sphere (0 : E3) r, G t y + z ∈ ball (G t y) R := fun t z hz => by
    simpa [mem_ball, dist_eq_norm, mem_sphere_zero_iff_norm.1 hz] using hrR
  have hcb : closedBall (G 1 y) r ⊆ G 1 '' Ua := (closedBall_subset_ball hrR).trans (him 1 o1)
  refine ⟨(invFunOn_contOn (h.emb 1 o1)).mono hcb, ?_, fun q => Fi (q.1, G q.1 y + q.2) - y,
    ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := hcb ha
    obtain ⟨b', hb', rfl⟩ := hcb hb
    have i := (injOn_of_emb (h.emb 1 o1)).leftInvOn_invFunOn
    rw [i ha', i hb'] at hab; rw [hab]
  · refine ContinuousOn.sub ?_ continuousOn_const
    refine hFc.comp (f := fun q : ℝ × E3 => (q.1, G q.1 y + q.2)) ?_
      fun q hq => ⟨hq.1, him _ hq.1 (hs _ _ hq.2)⟩
    refine continuousOn_fst.prodMk (ContinuousOn.add ?_ continuousOn_snd)
    exact h.cont.comp (f := fun q : ℝ × E3 => (q.1, y)) (by fun_prop) fun q hq => ⟨hq.1, hy⟩
  · intro t ht z hz he
    obtain ⟨x, hx, hxe⟩ := him t ht (hs t z hz)
    simp only [← hxe, hFi t ht x hx] at he
    rw [sub_eq_zero.1 he] at hxe
    have hz0 : z = 0 := by simpa using hxe.symm
    rw [hz0] at hz; simp at hz; exact hr.ne hz
  · intro z hz
    obtain ⟨x, hx, hxe⟩ := him 0 o0 (hs 0 z hz)
    simp only [← hxe, hFi 0 o0 x hx]
    rw [h.zero x hx, h.zero y hy] at hxe
    rw [hxe]; simp
  · intro z hz
    rw [hinv _ (him 1 o1 (hs 1 z hz)), hinv _ ⟨y, hy, rfl⟩, hFi 1 o1 y hy]

end Step

section Glue
variable {K : Set E3} {κ : ℝ → E3} {v₀ v₁ : ℝ} {Ua : Set E3} {G : ℝ → E3 → E3} {u : ℝ → ℝ}
  (h : IsCleanStep K κ v₀ v₁ Ua G u) {e : ℝ} {O : Set E3} {θ : E3 → ℝ}
  (t : IsTube K κ v₀ v₁ Ua (G 1) e O θ)

/-- `Oₐ`. -/
abbrev OA (O : Set E3) (θ : E3 → ℝ) (v₀ e : ℝ) : Set E3 := {x ∈ O | |θ x - v₀| < e}

include t

theorem IsTube.OA_sub : OA O θ v₀ e ⊆ Ua := subset_closure.trans t.O2_sub

theorem IsTube.OA_open : IsOpen (OA O θ v₀ e) :=
  t.isOpen.inter (isOpen_lt ((t.cont.sub continuous_const).abs) continuous_const)

theorem IsTube.h_mem {x : E3} (hx : x ∈ OA O θ v₀ e) : G 1 x ∈ OA O θ v₁ e := by
  have := t.O2_image; rw [OA, ← this]; exact ⟨x, hx, rfl⟩

theorem IsTube.theta_h {x : E3} (hx : x ∈ OA O θ v₀ e) : θ (G 1 x) = θ x + (v₁ - v₀) :=
  t.O3 x (subset_closure hx)

theorem IsTube.not_both {x : E3} (hx : x ∈ OA O θ v₀ e) : x ∉ OA O θ v₁ e := by
  intro hx'
  have h1 := abs_lt.1 hx.2; have h2 := abs_lt.1 hx'.2
  have := t.e_lt; have := t.e_pos; linarith [h1.2, h2.1]

/-- The gluing relation, explicitly. -/
def GlueRel (O : Set E3) (θ : E3 → ℝ) (v₀ e : ℝ) (h : E3 → E3) (x y : E3) : Prop :=
  x = y ∨ (x ∈ OA O θ v₀ e ∧ y = h x) ∨ (y ∈ OA O θ v₀ e ∧ x = h y)

include h

theorem IsTube.proj_eq_iff (x y : O) :
    closedUpProj O (OA O θ v₀ e) (G 1) x = closedUpProj O (OA O θ v₀ e) (G 1) y ↔
      GlueRel O θ v₀ e (G 1) x y := by
  have hinj : InjOn (G 1) (OA O θ v₀ e) :=
    (injOn_of_emb (h.emb 1 ⟨zero_le_one, le_rfl⟩)).mono t.OA_sub
  constructor
  · intro hxy
    have h1 : Relation.EqvGen (fun x y : O => (x : E3) ∈ OA O θ v₀ e ∧ (y : E3) = G 1 x) x y :=
      Quotient.exact (s := glueSetoid O (OA O θ v₀ e) (G 1)) hxy
    induction h1 with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b hab ih =>
      rcases ih (Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1)) hab) with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    | trans a b c hab hbc ih1 ih2 =>
      have r1 := ih1 (Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1)) hab)
      have r2 := ih2 (Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1)) hbc)
      rcases r1 with r1 | ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [r1]; exact r2
      · rcases r2 with r2 | ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact Or.inr (Or.inl ⟨a1, r2 ▸ a2⟩)
        · exact absurd (a2 ▸ t.h_mem a1) (t.not_both b1)
        · exact Or.inl (hinj a1 b1 (a2.symm.trans b2))
      · rcases r2 with r2 | ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact Or.inr (Or.inr ⟨r2 ▸ a1, r2 ▸ a2⟩)
        · exact Or.inl (a2.trans b2.symm)
        · exact absurd (b2 ▸ t.h_mem b1) (t.not_both a1)
  · have key : ∀ a b : O, (a : E3) ∈ OA O θ v₀ e → (b : E3) = G 1 a →
        closedUpProj O (OA O θ v₀ e) (G 1) a = closedUpProj O (OA O θ v₀ e) (G 1) b :=
      fun a b h1 h2 => Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1))
        (Relation.EqvGen.rel _ _ ⟨h1, h2⟩)
    rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [Subtype.ext h1]
    · exact key x y h1 h2
    · exact (key y x h1 h2).symm

theorem IsTube.proj_open : IsOpenMap (closedUpProj O (OA O θ v₀ e) (G 1)) := by
  intro Z hZ
  obtain ⟨Z', hZ', rfl⟩ := isOpen_induced_iff.1 hZ
  have hem := h.emb 1 ⟨zero_le_one, le_rfl⟩
  have e1 : closedUpProj O (OA O θ v₀ e) (G 1) ⁻¹'
      (closedUpProj O (OA O θ v₀ e) (G 1) '' (Subtype.val ⁻¹' Z')) = Subtype.val ⁻¹'
        (Z' ∪ (G 1 '' (Z' ∩ OA O θ v₀ e) ∪ (OA O θ v₀ e ∩ G 1 ⁻¹' Z'))) := by
    ext y; constructor
    · rintro ⟨x, hx, hxy⟩
      rcases (t.proj_eq_iff h x y).1 hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← h1]; exact hx
      · right; left; exact ⟨x, ⟨hx, h1⟩, h2.symm⟩
      · right; right; exact ⟨h1, by simp only [mem_preimage]; rw [← h2]; exact hx⟩
    · rintro (hy | ⟨x, ⟨hx, hxa⟩, hxy⟩ | ⟨hya, hy⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨⟨x, hxa.1⟩, hx, (t.proj_eq_iff h _ _).2 (Or.inr (Or.inl ⟨hxa, hxy.symm⟩))⟩
      · exact ⟨⟨G 1 y, (t.h_mem hya).1⟩, hy, (t.proj_eq_iff h _ _).2 (Or.inr (Or.inr ⟨hya, rfl⟩))⟩
  have h2 : IsOpen (closedUpProj O (OA O θ v₀ e) (G 1) ⁻¹'
      (closedUpProj O (OA O θ v₀ e) (G 1) '' (Subtype.val ⁻¹' Z'))) := by
    rw [e1]
    refine IsOpen.preimage continuous_subtype_val (hZ'.union (IsOpen.union ?_ ?_))
    · exact isOpen_image_of_emb hem (inter_subset_right.trans t.OA_sub) (hZ'.inter t.OA_open)
    · exact ((contOn_of_emb hem).mono t.OA_sub).isOpen_inter_preimage t.OA_open hZ'
  exact h2

theorem IsTube.proj_locInj (x : O) : ∃ Z : Set E3, IsOpen Z ∧ (x : E3) ∈ Z ∧
    ∀ y y' : O, (y : E3) ∈ Z → (y' : E3) ∈ Z → closedUpProj O (OA O θ v₀ e) (G 1) y =
      closedUpProj O (OA O θ v₀ e) (G 1) y' → y = y' := by
  have hcomp : IsCompact (G 1 '' closure (OA O θ v₀ e)) := t.O2_compact.image_of_continuousOn
    ((contOn_of_emb (h.emb 1 ⟨zero_le_one, le_rfl⟩)).mono t.O2_sub)
  by_cases hx : (x : E3) ∈ closure (OA O θ v₀ e)
  · refine ⟨(G 1 '' closure (OA O θ v₀ e))ᶜ, hcomp.isClosed.isOpen_compl,
      fun hx' => Set.disjoint_left.1 t.O2_disj hx hx', fun y y' hy hy' hyy => ?_⟩
    rcases (t.proj_eq_iff h y y').1 hyy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exact absurd ⟨y, subset_closure h1, h2.symm⟩ hy'
    · exact absurd ⟨y', subset_closure h1, h2.symm⟩ hy
  · refine ⟨(closure (OA O θ v₀ e))ᶜ, isClosed_closure.isOpen_compl, hx, fun y y' hy hy' hyy => ?_⟩
    rcases (t.proj_eq_iff h y y').1 hyy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exact absurd (subset_closure h1) hy
    · exact absurd (subset_closure h1) hy'

theorem IsTube.proj_locHomeo : IsLocalHomeomorph (closedUpProj O (OA O θ v₀ e) (G 1)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨Z, hZ, hxZ, hinj⟩ := t.proj_locInj h x
  have hZ' : IsOpen (Subtype.val ⁻¹' Z : Set O) := hZ.preimage continuous_subtype_val
  refine ⟨Subtype.val ⁻¹' Z, hZ'.mem_nhds hxZ, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (closedUpProj O (OA O θ v₀ e) (G 1)).continuous.comp continuous_subtype_val
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    exact Subtype.ext (hinj y y' hy hy' hyy)
  · exact (t.proj_open h).comp hZ'.isOpenMap_subtype_val

theorem IsTube.isManifold : Manifold3 (ClosedUp O (OA O θ v₀ e) (G 1)) := by
  have hsurj : Function.Surjective (closedUpProj O (OA O θ v₀ e) (G 1)) :=
    fun x => Quotient.inductionOn x fun y => ⟨y, rfl⟩
  have hq : IsOpenQuotientMap (closedUpProj O (OA O θ v₀ e) (G 1)) :=
    ⟨hsurj, (closedUpProj O (OA O θ v₀ e) (G 1)).continuous, t.proj_open h⟩
  refine ⟨?_, hq.secondCountableTopology, fun x => ?_⟩
  · rw [t2Space_iff_of_isOpenQuotientMap hq]
    -- the graph of the gluing map is closed in `O × O`
    have hA : IsClosed {q : O × O | (q.1 : E3) ∈ OA O θ v₀ e ∧ (q.2 : E3) = G 1 q.1} := by
      have e1 : {q : O × O | (q.1 : E3) ∈ OA O θ v₀ e ∧ (q.2 : E3) = G 1 q.1} =
          {q : O × O | (q.1 : E3) ∈ closure (OA O θ v₀ e)} ∩
            (fun q : O × O => dist (q.2 : E3) (G 1 q.1)) ⁻¹' {0} := by
        ext q; constructor
        · rintro ⟨h1, h2⟩; exact ⟨subset_closure h1, by simp [h2]⟩
        · rintro ⟨h1, h2⟩
          have h2' : (q.2 : E3) = G 1 q.1 := by simpa using h2
          refine ⟨⟨q.1.2, ?_⟩, h2'⟩
          have h3 := t.O3 _ h1
          have h4 := (t.range _ q.1.2).1
          have h5 := (t.range _ q.2.2).2
          rw [h2', h3] at h5
          rw [abs_lt]; constructor <;> linarith
      rw [e1]
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_
        (isClosed_closure.preimage (by fun_prop)) isClosed_singleton
      refine continuous_dist.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      exact (contOn_of_emb (h.emb 1 ⟨zero_le_one, le_rfl⟩)).comp (by fun_prop)
        fun q hq => t.O2_sub hq
    have e2 : {q : O × O | closedUpProj O (OA O θ v₀ e) (G 1) q.1 =
        closedUpProj O (OA O θ v₀ e) (G 1) q.2} = diagonal O ∪
          ({q : O × O | (q.1 : E3) ∈ OA O θ v₀ e ∧ (q.2 : E3) = G 1 q.1} ∪
          Prod.swap ⁻¹' {q : O × O | (q.1 : E3) ∈ OA O θ v₀ e ∧ (q.2 : E3) = G 1 q.1}) := by
      ext ⟨x, y⟩
      simp only [mem_setOf_eq, t.proj_eq_iff h, GlueRel, mem_union, mem_diagonal_iff,
        mem_preimage, Prod.swap, Subtype.ext_iff]
    rw [e2]
    exact isClosed_diagonal.union (hA.union (hA.preimage continuous_swap))
  · obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨φ, hφ, -⟩ := exists_invChart t.isOpen (t.proj_locHomeo h) y
    exact ⟨φ, hφ⟩

theorem IsTube.isOrientable : Orientable3 (ClosedUp O (OA O θ v₀ e) (G 1)) := by
  set P := closedUpProj O (OA O θ v₀ e) (G 1)
  have hsurj : Function.Surjective P := fun x => Quotient.inductionOn x fun y => ⟨y, rfl⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hem := h.emb 1 o1
  refine ⟨{φ | InvChart P φ}, fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨φ, h1, h2⟩ := exists_invChart t.isOpen (t.proj_locHomeo h) y
    exact ⟨φ, h2, h1⟩
  intro φ hφ φ' hφ' x hx
  -- the two preimages `z = φ x`, `z' = φ' x` of `x`
  set z := φ x
  set z' := φ' x
  have hz : z ∈ φ.target := φ.map_source hx.1
  have hz' : z' ∈ φ'.target := φ'.map_source hx.2
  obtain ⟨hzO, hzP⟩ := hφ z hz
  obtain ⟨hzO', hzP'⟩ := hφ' z' hz'
  rw [φ.left_inv hx.1] at hzP
  rw [φ'.left_inv hx.2] at hzP'
  obtain ⟨Z, hZ, hzZ, hinj⟩ := t.proj_locInj h ⟨z', hzO'⟩
  -- the transition map near `z` is any continuous local solution `f` of `P (f w) = P w`
  have hcφ : ContinuousAt φ.symm z := φ.continuousAt_symm hz
  have hcφ' : ContinuousAt φ' (φ.symm z) := by
    rw [φ.left_inv hx.1]; exact φ'.continuousAt hx.2
  have hctr : Tendsto (φ' ∘ φ.symm) (𝓝 z) (𝓝 z') := by
    have : ContinuousAt (φ' ∘ φ.symm) z := ContinuousAt.comp hcφ' hcφ
    have e1 : (φ' ∘ φ.symm) z = z' := by simp only [Function.comp, z, φ.left_inv hx.1]; rfl
    rw [ContinuousAt, e1] at this; exact this
  have hsrc : ∀ᶠ w in 𝓝 z, φ.symm w ∈ φ'.source := by
    refine hcφ (φ'.open_source.mem_nhds ?_); rw [φ.left_inv hx.1]; exact hx.2
  have key : ∀ f : E3 → E3, Tendsto f (𝓝 z) (𝓝 z') → (∀ᶠ w in 𝓝 z, ∀ hw : w ∈ O,
      ∃ hfw : f w ∈ O, P ⟨f w, hfw⟩ = P ⟨w, hw⟩) → (φ' ∘ φ.symm) =ᶠ[𝓝 z] f := by
    intro f hf hfP
    filter_upwards [hf (hZ.mem_nhds hzZ), hctr (hZ.mem_nhds hzZ), hsrc,
      φ.open_target.mem_nhds hz, hfP] with w h1 h2 h3 h4 h5
    obtain ⟨hwO, hwP⟩ := hφ w h4
    obtain ⟨hfw, hfP⟩ := h5 hwO
    obtain ⟨hvO, hvP⟩ := hφ' _ (φ'.map_source h3)
    have hvP' := (hfP.trans hwP.symm).trans ((φ'.left_inv h3).symm.trans hvP)
    exact congrArg Subtype.val (hinj ⟨_, hvO⟩ ⟨_, hfw⟩ h2 h1 hvP'.symm)
  have hPzz : P ⟨z, hzO⟩ = P ⟨z', hzO'⟩ := hzP.symm.trans hzP'
  rcases (t.proj_eq_iff h _ _).1 hPzz with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine orientation_congr (key id ?_ ?_) one_pos fun r hr _ => orientationAtScale_id z r hr
    · simp only at h1; rw [← h1]; exact tendsto_id
    · exact Eventually.of_forall fun w hw => ⟨hw, rfl⟩
  · simp only at h1 h2
    have hzU : z ∈ Ua := t.OA_sub h1
    obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hzU)
    refine orientation_congr (key (G 1) ?_ ?_) hR fun r hr hrR =>
      orientationAtScale_step h hr ((closedBall_subset_closedBall hrR.le).trans hRU)
    · rw [h2]; exact (contOn_of_emb hem).continuousAt (h.isOpen.mem_nhds hzU)
    · filter_upwards [t.OA_open.mem_nhds h1] with w hw hwO
      exact ⟨(t.h_mem hw).1, (t.proj_eq_iff h _ _).2 (Or.inr (Or.inr ⟨hw, rfl⟩))⟩
  · simp only at h1 h2
    have hzU : z' ∈ Ua := t.OA_sub h1
    have i := (injOn_of_emb hem).leftInvOn_invFunOn
    obtain ⟨R, hR, hRo⟩ := orientationAtScale_inv h hzU
    have hUo : IsOpen (G 1 '' Ua) := isOpen_image_of_emb hem Subset.rfl h.isOpen
    rw [h2]
    rw [h2] at key
    refine orientation_congr (key (Function.invFunOn (G 1) Ua) ?_ ?_) hR hRo
    · have := (invFunOn_contOn hem).continuousAt (hUo.mem_nhds ⟨z', hzU, rfl⟩)
      rw [ContinuousAt, i hzU] at this; exact this
    · have hOo : IsOpen (G 1 '' OA O θ v₀ e) := isOpen_image_of_emb hem t.OA_sub t.OA_open
      filter_upwards [hOo.mem_nhds ⟨z', h1, rfl⟩]
      rintro _ ⟨w, hw, rfl⟩ hwO
      have e1 : Function.invFunOn (G 1) Ua (G 1 w) = w := i (t.OA_sub hw)
      refine ⟨by rw [e1]; exact hw.1, (t.proj_eq_iff h _ _).2 (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
      · simp only [e1]; exact hw
      · simp only [e1]

theorem IsTube.proj_mem_iff (x : O) : closedUpProj O (OA O θ v₀ e) (G 1) x ∈
    closedUpProj O (OA O θ v₀ e) (G 1) '' {y | (y : E3) ∈ K} ↔ (x : E3) ∈ K := by
  have hinv := h.inv 1 ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨y, hy, hyx⟩
    rcases (t.proj_eq_iff h y x).1 hyx with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1]; exact hy
    · rw [h2]; exact (hinv _ (t.OA_sub h1)).2 hy
    · simp only [mem_setOf_eq] at hy; rw [h2] at hy; exact (hinv _ (t.OA_sub h1)).1 hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The arc `κ [v₀, v₁]` lies in `O`. -/
theorem IsTube.arc_mem {v : ℝ} (hv : v ∈ Ioo (v₀ - e) (v₁ + e)) : κ v ∈ O ∩ K := by
  rw [t.O1]; exact ⟨v, hv, rfl⟩

theorem IsTube.kap_mem_OA {v : ℝ} (hv : v ∈ Ioo (v₀ - e) (v₀ + e)) : κ v ∈ OA O θ v₀ e := by
  have hlt := h.lt; have he := t.e_pos
  have hv' : v ∈ Ioo (v₀ - e) (v₁ + e) := ⟨hv.1, by linarith [hv.2]⟩
  refine ⟨(t.arc_mem h hv').1, ?_⟩
  rw [t.O1' v hv', abs_lt]; constructor <;> linarith [hv.1, hv.2]

theorem IsTube.Khat_arc (ht : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), G 1 (κ v) = κ (v + (v₁ - v₀))) :
    closedUpProj O (OA O θ v₀ e) (G 1) '' {y | (y : E3) ∈ K} =
      closedUpProj O (OA O θ v₀ e) (G 1) '' {y | (y : E3) ∈ κ '' Icc v₀ v₁} := by
  have hlt := h.lt; have he := t.e_pos; have heL := t.e_lt
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, hyO⟩, hy, rfl⟩
    have : y ∈ O ∩ K := ⟨hyO, hy⟩
    rw [t.O1] at this
    obtain ⟨v, hv, rfl⟩ := this
    by_cases h1 : v < v₀
    · have hvI : v ∈ Ioo (v₀ - e) (v₀ + e) := ⟨hv.1, by linarith⟩
      have h2 : v + (v₁ - v₀) ∈ Ioo (v₀ - e) (v₁ + e) :=
        ⟨by linarith [hv.1], by linarith⟩
      refine ⟨⟨κ (v + (v₁ - v₀)), (t.arc_mem h h2).1⟩,
        ⟨_, ⟨by linarith [hv.1], by linarith⟩, rfl⟩, (t.proj_eq_iff h _ _).2 (Or.inr (Or.inr ?_))⟩
      exact ⟨t.kap_mem_OA h hvI, (ht v hvI).symm⟩
    · by_cases h2 : v₁ < v
      · have hvI : v - (v₁ - v₀) ∈ Ioo (v₀ - e) (v₀ + e) := ⟨by linarith, by linarith [hv.2]⟩
        have h3 : v - (v₁ - v₀) ∈ Ioo (v₀ - e) (v₁ + e) := ⟨hvI.1, by linarith [hvI.2]⟩
        refine ⟨⟨κ (v - (v₁ - v₀)), (t.arc_mem h h3).1⟩,
          ⟨_, ⟨by linarith, by linarith [hv.2]⟩, rfl⟩,
          (t.proj_eq_iff h _ _).2 (Or.inr (Or.inl ⟨t.kap_mem_OA h hvI, ?_⟩))⟩
        have := ht _ hvI
        simp only; rw [this, sub_add_cancel]
      · exact ⟨⟨κ v, hyO⟩, ⟨v, ⟨not_lt.1 h1, not_lt.1 h2⟩, rfl⟩, rfl⟩
  · rintro _ ⟨y, ⟨v, hv, hve⟩, rfl⟩
    refine ⟨y, ?_, rfl⟩
    have := (t.arc_mem h (v := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩).2
    simp only [mem_setOf_eq]; rw [← hve]; exact this

/-- `θ̂ : X → ℝ/Lℤ` and the inverse `q` of its restriction to `K̂`. -/
theorem IsTube.exists_theta (hκ : IsCoord K κ) (h0 : -1 / 2 < v₀) (h1 : v₁ < 1 / 2)
    (ht : ∀ v ∈ Ioo (v₀ - e) (v₀ + e), G 1 (κ v) = κ (v + (v₁ - v₀))) :
    ∃ th : C(ClosedUp O (OA O θ v₀ e) (G 1), AddCircle (v₁ - v₀)),
      (∀ x : O, th (closedUpProj O (OA O θ v₀ e) (G 1) x) = (θ x : AddCircle (v₁ - v₀))) ∧
      ∃ q : C(AddCircle (v₁ - v₀), ClosedUp O (OA O θ v₀ e) (G 1)),
        Set.range q = closedUpProj O (OA O θ v₀ e) (G 1) '' {y | (y : E3) ∈ K} ∧ ∀ s, th (q s) = s := by
  have hlt := h.lt; have he := t.e_pos; have heL := t.e_lt
  haveI : Fact (0 < v₁ - v₀) := ⟨sub_pos.2 hlt⟩
  set P := closedUpProj O (OA O θ v₀ e) (G 1)
  have hresp : ∀ a b : O, (glueSetoid O (OA O θ v₀ e) (G 1)).r a b →
      ((θ a : ℝ) : AddCircle (v₁ - v₀)) = (θ b : AddCircle (v₁ - v₀)) := by
    intro a b hab
    have : P a = P b := Quotient.sound (s := glueSetoid O (OA O θ v₀ e) (G 1)) hab
    rcases (t.proj_eq_iff h _ _).1 this with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h2, t.theta_h h1, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · rw [h2, t.theta_h h1, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hthc : Continuous (Quotient.lift (s := glueSetoid O (OA O θ v₀ e) (G 1))
      (fun a : O => ((θ a : ℝ) : AddCircle (v₁ - v₀))) hresp) := by
    refine Continuous.quotient_lift ?_ hresp
    have := t.cont
    exact (AddCircle.continuous_mk' _).comp (this.comp continuous_subtype_val)
  classical
  have hIcc : Icc v₀ (v₀ + (v₁ - v₀)) ⊆ Ioo (v₀ - e) (v₁ + e) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hv0I : v₀ ∈ Ioo (v₀ - e) (v₁ + e) := ⟨by linarith, by linarith⟩
  have hv0J : v₀ ∈ Ioo (v₀ - e) (v₀ + e) := ⟨by linarith, by linarith⟩
  set f : ℝ → ClosedUp O (OA O θ v₀ e) (G 1) := fun v =>
    if hv : κ v ∈ O then P ⟨κ v, hv⟩ else P ⟨κ v₀, (t.arc_mem h hv0I).1⟩
  have hf : ∀ v (hv : v ∈ Ioo (v₀ - e) (v₁ + e)), f v = P ⟨κ v, (t.arc_mem h hv).1⟩ :=
    fun v hv => dif_pos (t.arc_mem h hv).1
  have hv1I : v₀ + (v₁ - v₀) ∈ Ioo (v₀ - e) (v₁ + e) := hIcc ⟨by linarith, le_rfl⟩
  have hfe : f v₀ = f (v₀ + (v₁ - v₀)) := by
    rw [hf _ hv0I, hf _ hv1I]
    exact (t.proj_eq_iff h _ _).2 (Or.inr (Or.inl ⟨t.kap_mem_OA h hv0J, (ht _ hv0J).symm⟩))
  have hfc : ContinuousOn f (Icc v₀ (v₀ + (v₁ - v₀))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hκc : ContinuousOn κ (Icc v₀ (v₀ + (v₁ - v₀))) := hκ.cont.mono fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h2 : Continuous fun v : Icc v₀ (v₀ + (v₁ - v₀)) =>
        P ⟨κ v, (t.arc_mem h (hIcc v.2)).1⟩ :=
      P.continuous.comp (Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.1 hκc) _)
    refine h2.congr fun v => ?_
    exact (hf v (hIcc v.2)).symm
  refine ⟨⟨_, hthc⟩, fun x => rfl, ⟨AddCircle.liftIco (v₁ - v₀) v₀ f,
    AddCircle.liftIco_continuous hfe hfc⟩, ?_, ?_⟩
  · rw [t.Khat_arc h ht]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨v, hv, rfl⟩ := AddCircle.coe_image_Ico_eq (v₁ - v₀) v₀ ▸ mem_univ s
      simp only [ContinuousMap.coe_mk]
      rw [AddCircle.liftIco_coe_apply hv, hf v (hIcc ⟨hv.1, hv.2.le⟩)]
      exact ⟨_, ⟨v, ⟨hv.1, by linarith [hv.2]⟩, rfl⟩, rfl⟩
    · rintro _ ⟨⟨y, hyO⟩, ⟨v, hv, hve⟩, rfl⟩
      simp only at hve; subst hve
      by_cases h2 : v < v₁
      · refine ⟨(v : AddCircle (v₁ - v₀)), ?_⟩
        simp only [ContinuousMap.coe_mk]
        rw [AddCircle.liftIco_coe_apply ⟨hv.1, by linarith⟩,
          hf v (hIcc ⟨hv.1, by linarith [hv.2]⟩)]
      · have : v = v₁ := le_antisymm hv.2 (not_lt.1 h2)
        subst this
        refine ⟨(v₀ : AddCircle _), ?_⟩
        simp only [ContinuousMap.coe_mk]
        rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, hfe, hf _ hv1I]
        congr 2; ring
  · intro s
    obtain ⟨v, hv, rfl⟩ := AddCircle.coe_image_Ico_eq (v₁ - v₀) v₀ ▸ mem_univ s
    simp only [ContinuousMap.coe_mk]
    rw [AddCircle.liftIco_coe_apply hv, hf v (hIcc ⟨hv.1, hv.2.le⟩)]
    change ((θ (κ v) : ℝ) : AddCircle (v₁ - v₀)) = v
    rw [t.O1' v (hIcc ⟨hv.1, hv.2.le⟩)]

end Glue

end BingProblem
