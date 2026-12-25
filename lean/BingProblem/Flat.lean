module

public import BingProblem.Meridian
public import BingProblem.Motion
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Local flatness and 1-ALG are local properties
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

section
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Local flatness in terms of an open embedding of `(ℝ³, ℝ)`. -/
theorem flat_iff {K : Set M} {p : M} : LocallyFlatAt K p ↔
    ∃ f : E3 → M, IsOpenEmbedding f ∧ p ∈ range f ∧ ∀ v, f v ∈ K ↔ v ∈ line := by
  constructor
  · rintro ⟨W, hW, hp, φ, hφ⟩
    refine ⟨fun v => φ.symm v, hW.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding,
      ⟨φ ⟨p, hp⟩, by simp⟩, fun v => ?_⟩
    rw [hφ]; simp
  · rintro ⟨f, hf, hp, hK⟩
    refine ⟨range f, hf.isOpen_range, hp, hf.isEmbedding.toHomeomorph.symm, ?_⟩
    rintro ⟨_, v, rfl⟩
    have : hf.isEmbedding.toHomeomorph.symm ⟨f v, v, rfl⟩ = v :=
      hf.isEmbedding.toHomeomorph.symm_apply_apply v
    rw [this]; exact hK v

theorem line_smul {t : ℝ} {v : E3} (ht : t ≠ 0) : t • v ∈ line ↔ v ∈ line := by
  simp [line, ht]

theorem line_add {c v : E3} (hc : c ∈ line) : c + v ∈ line ↔ v ∈ line := by
  obtain ⟨h1, h2⟩ := hc
  simp [line, h1, h2]

/-- Flat neighbourhoods can be taken arbitrarily small. -/
theorem flat_small {K : Set M} {p : M} (hp : p ∈ K) (h : LocallyFlatAt K p) {O : Set M}
    (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ f : E3 → M, IsOpenEmbedding f ∧ p ∈ range f ∧ (∀ v, f v ∈ K ↔ v ∈ line) ∧ range f ⊆ O := by
  obtain ⟨f, hf, ⟨c, rfl⟩, hK⟩ := flat_iff.1 h
  have hc : c ∈ line := (hK c).1 hp
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage hf.continuous) c hpO
  -- `ℝ³ ≅ B(0,1) → B(c, r)`
  let k : E3 → E3 := fun v => c + r • ((Homeomorph.unitBall v : ball (0 : E3) 1) : E3)
  have hk : IsOpenEmbedding k := by
    have h1 : IsOpenEmbedding fun v : E3 => ((Homeomorph.unitBall v : ball (0 : E3) 1) : E3) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
    exact ((Homeomorph.addLeft c).isOpenEmbedding.comp
      (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding).comp h1
  have hform : ∀ v : E3, ∃ t : ℝ, t ≠ 0 ∧ k v = c + t • v := fun v => by
    refine ⟨r * (√(1 + ‖v‖ ^ 2))⁻¹, by positivity, ?_⟩
    have : ((Homeomorph.unitBall v : ball (0 : E3) 1) : E3) = (√(1 + ‖v‖ ^ 2))⁻¹ • v := rfl
    simp only [k, this, smul_smul]
  refine ⟨f ∘ k, hf.comp hk, ⟨0, ?_⟩, fun v => ?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := hform 0
    simp only [Function.comp, ht, smul_zero, add_zero]
  · obtain ⟨t, ht0, ht⟩ := hform v
    simp only [Function.comp, hK, ht]
    rw [line_add hc, line_smul ht0]
  · rintro _ ⟨v, rfl⟩
    refine hrO (?_ : k v ∈ ball c r)
    have h2 := (Homeomorph.unitBall v : ball (0 : E3) 1).2
    rw [mem_ball_zero_iff] at h2
    simp only [k, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith

/-- Local flatness is transported by an open embedding of a neighbourhood. -/
theorem flat_transfer {K : Set M} {J : Set N} {Z : Set M} {f : M → N}
    (hf : IsOpenEmbedding (Z.domRestrict f)) (hZ : IsOpen Z) (hKJ : ∀ y ∈ Z, f y ∈ J ↔ y ∈ K)
    {x : M} (hx : x ∈ Z) (hxK : x ∈ K) : LocallyFlatAt K x ↔ LocallyFlatAt J (f x) := by
  constructor
  · intro h
    obtain ⟨g, hg, ⟨v, hv⟩, hgK, hgZ⟩ := flat_small hxK h hZ hx
    refine flat_iff.2 ⟨f ∘ g, ?_, ⟨v, by simp [hv]⟩, fun w => ?_⟩
    · have h1 : IsOpenEmbedding fun w => (⟨g w, hgZ ⟨w, rfl⟩⟩ : Z) :=
        IsOpenEmbedding.of_comp _ hZ.isOpenEmbedding_subtypeVal hg
      exact hf.comp h1
    · simp only [Function.comp]; rw [hKJ _ (hgZ ⟨w, rfl⟩), hgK]
  · intro h
    have ho : IsOpen (f '' Z) := by
      have := hf.isOpen_range; rwa [Set.range_domRestrict] at this
    obtain ⟨g, hg, ⟨v, hv⟩, hgJ, hgZ⟩ := flat_small ((hKJ x hx).2 hxK) h ho ⟨x, hx, rfl⟩
    choose k hkZ hk using fun w => hgZ ⟨w, rfl⟩
    have h1 : IsOpenEmbedding fun w => (⟨k w, hkZ w⟩ : Z) := by
      refine IsOpenEmbedding.of_comp _ hf ?_
      have : (Z.domRestrict f ∘ fun w => (⟨k w, hkZ w⟩ : Z)) = g := funext hk
      rw [this]; exact hg
    refine flat_iff.2 ⟨k, hZ.isOpenEmbedding_subtypeVal.comp h1, ⟨v, ?_⟩, fun w => ?_⟩
    · exact injOn_of_emb hf (hkZ v) hx ((hk v).trans hv)
    · rw [← hKJ _ (hkZ w), hk, hgJ]

/-- 1-ALG is transported by an open embedding of a neighbourhood. -/
theorem oneALG_transfer {K : Set M} {J : Set N} {Z : Set M} {f : M → N}
    (hf : IsOpenEmbedding (Z.domRestrict f)) (hZ : IsOpen Z) (hKJ : ∀ y ∈ Z, f y ∈ J ↔ y ∈ K)
    {x : M} (hx : x ∈ Z) (h : OneALG K x) : OneALG J (f x) := by
  haveI : Nonempty M := ⟨x⟩
  obtain ⟨U₀, hU₀, hxU₀, h⟩ := h
  have hcf := contOn_of_emb hf
  have hinj := injOn_of_emb hf
  set g := Function.invFunOn f Z
  have hg : ∀ y ∈ Z, g (f y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hcg : ContinuousOn g (f '' Z) := invFunOn_contOn hf
  refine ⟨f '' (U₀ ∩ Z), isOpen_image_of_emb hf inter_subset_right (hU₀.inter hZ),
    ⟨x, ⟨hxU₀, hx⟩, rfl⟩, fun U hU hUo hxU => ?_⟩
  set V := Z ∩ f ⁻¹' U
  have hVo : IsOpen V := hcf.isOpen_inter_preimage hZ hUo
  have hVZ : V ⊆ Z := inter_subset_left
  have hVU₀ : V ⊆ U₀ := by
    rintro y ⟨hy, hyU⟩
    obtain ⟨z, ⟨hz, hzZ⟩, hzy⟩ := hU hyU
    rwa [← hinj hzZ hy hzy]
  obtain ⟨V', hV's, hV'o, hxV', hV'V, hloop⟩ := h V hVU₀ hVo ⟨hx, hxU⟩
  have hV'Z : V' ⊆ Z := hV'V.trans hVZ
  have hsub : f '' V' ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact (hV'V hy).2
  refine ⟨f '' V', diff_subset_diff_left hsub, isOpen_image_of_emb hf hV'Z hV'o, ⟨x, hxV', rfl⟩,
    hsub, fun ω hω => ?_⟩
  -- `U ∖ J → V ∖ K` and back
  have hgU : ∀ y ∈ U, g y ∈ V ∧ f (g y) = y := by
    intro y hy
    obtain ⟨z, ⟨-, hzZ⟩, rfl⟩ := hU hy
    rw [hg z hzZ]; exact ⟨⟨hzZ, hy⟩, rfl⟩
  have hUZ : U ⊆ f '' Z := hU.trans (image_mono inter_subset_right)
  let b : C(↥(U \ J), ↥(V \ K)) := ⟨fun y => ⟨g y, (hgU y y.2.1).1, fun hk => y.2.2 (by
      have := (hKJ _ (hgU y y.2.1).1.1).2 hk; rwa [(hgU y y.2.1).2] at this)⟩,
    (hcg.comp_continuous continuous_subtype_val fun y => hUZ y.2.1).subtype_mk _⟩
  let a : C(↥(V \ K), ↥(U \ J)) := ⟨fun y => ⟨f y, y.2.1.2, fun hj => y.2.2 ((hKJ _ y.2.1.1).1 hj)⟩,
    (hcf.comp_continuous continuous_subtype_val fun y => y.2.1.1).subtype_mk _⟩
  have hgV' : ∀ y ∈ f '' V', g y ∈ V' := by
    rintro _ ⟨z, hz, rfl⟩; rw [hg z (hV'Z hz)]; exact hz
  let ω' : C(S1, ↥(V' \ K)) := ⟨fun s => ⟨g (ω s), hgV' _ (ω s).2.1,
      (b (incl (diff_subset_diff_left hsub) (ω s))).2.2⟩,
    (hcg.comp_continuous (continuous_subtype_val.comp ω.continuous)
      fun s => hUZ (hsub (ω s).2.1)).subtype_mk _⟩
  have e1 : (incl hV's).comp ω' = b.comp ((incl (diff_subset_diff_left hsub)).comp ω) := rfl
  have h1 := hloop ω' (by rw [e1]; exact hω.comp b)
  obtain ⟨y, hy⟩ := h1
  refine ⟨a y, ?_⟩
  have h2 := ContinuousMap.Homotopic.comp (.refl a) hy
  have e2 : a.comp ((incl hV's).comp ω') = (incl (diff_subset_diff_left hsub)).comp ω := by
    refine ContinuousMap.ext fun s => Subtype.ext ?_
    change f (g (ω s)) = ω s
    exact (hgU _ (hsub (ω s).2.1)).2
  rw [e2] at h2; exact h2

/-- A locally flat point of `K` is locally movable (translate in a flat chart). -/
theorem movable_of_flat {K : Set M} {p : M} (hp : p ∈ K) (h : LocallyFlatAt K p) :
    LocallyMovable K p := by
  obtain ⟨W, hW, hpW, φ, hφ⟩ := h
  haveI : Nonempty M := ⟨p⟩
  classical
  let u : E3 := EuclideanSpace.single 0 1
  have hu : u ∈ line := by simp [line, u]
  let H : ℝ → M → M := fun t x => if hx : x ∈ W then φ.symm (φ ⟨x, hx⟩ + t • u) else x
  have hH : ∀ t (x : W), H t x = φ.symm (φ x + t • u) := fun t x => dif_pos x.2
  refine ⟨W, H, hW, hpW, ?_, fun x hx => ?_, fun t _ => ?_, fun t _ x hx => ?_, 1,
    ⟨zero_le_one, le_rfl⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ˢ W) =>
        ((φ.symm (φ ⟨z.1.2, z.2.2⟩ + z.1.1 • u) : W) : M) := by fun_prop
    exact this.congr fun z => (hH z.1.1 ⟨z.1.2, z.2.2⟩).symm
  · rw [hH 0 ⟨x, hx⟩]; simp
  · have : W.domRestrict (H t) = Subtype.val ∘ φ.symm ∘ (Homeomorph.addRight (t • u)) ∘ φ :=
      funext fun x => hH t x
    rw [this]
    exact hW.isOpenEmbedding_subtypeVal.comp (φ.symm.isOpenEmbedding.comp
      ((Homeomorph.addRight (t • u)).isOpenEmbedding.comp φ.isOpenEmbedding))
  · rw [hH t ⟨x, hx⟩, hφ, φ.apply_symm_apply, hφ ⟨x, hx⟩, add_comm]
    refine line_add ?_
    obtain ⟨h1, h2⟩ := hu; simp [line, h1, h2]
  · rw [hH 1 ⟨p, hpW⟩]
    intro he
    have h1 : φ.symm (φ ⟨p, hpW⟩ + (1 : ℝ) • u) = ⟨p, hpW⟩ := Subtype.ext he
    have h2 := congrArg φ h1
    rw [φ.apply_symm_apply] at h2
    have h3 : (1 : ℝ) • u = 0 := by simpa using h2
    have h4 := congrArg (fun v : E3 => v 0) h3
    simp [u] at h4

end

end BingProblem
