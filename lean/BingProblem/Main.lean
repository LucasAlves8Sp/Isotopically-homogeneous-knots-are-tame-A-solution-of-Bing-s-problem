module

public import BingProblem.SolidTorus
public import BingProblem.Reduce
public import BingProblem.ConseqDefs
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorem A, Corollary 1.3, and the consequences that need no construction
-/

@[expose] public section

open Set Topology Filter Metric
open scoped unitInterval

noncomputable section

namespace BingProblem

section General
variable {M : Type*} [TopologicalSpace M]

/-- **Theorem A.** Only a neighbourhood of `p` in `K` has to be an open arc. -/
theorem flat_iff_movable (H : MainInputs) [Manifold3 M] {K : Set M} {p : M}
    (hp : IsInteriorPoint K p) : LocallyFlatAt K p ↔ LocallyMovable K p := by
  have hpK : p ∈ K := by obtain ⟨A, -, ⟨x, -, rfl⟩, -⟩ := hp; exact x.2
  refine ⟨movable_of_flat hpK, fun hm => ?_⟩
  obtain ⟨ψ, K', N, hpN, hN, hNs, hK', hNK, hpK', hm'⟩ := reduce_to_R3 hp hm
  have h1 := flat_of_movable_R3 H hK' hpK' hm'
  have hem : IsOpenEmbedding (N.domRestrict ψ) := emb_of_open hN (ψ.continuousOn.mono hNs)
    (ψ.injOn.mono hNs) fun A hA hAo => ψ.isOpen_image_of_subset_source hAo (hA.trans hNs)
  exact (flat_transfer hem hN hNK hpN hpK).2 h1

/-- Every point of a simple closed curve is an interior point. -/
theorem scc_interior {K : Set M} (hK : IsSimpleClosedCurve K) {p : M} (hp : p ∈ K) :
    IsInteriorPoint K p := by
  obtain ⟨f, hf, rfl⟩ := hK
  obtain ⟨s₀, rfl⟩ := hp
  let e := (orderIsoIooNegOneOne ℝ).toHomeomorph
  -- `v ↦ s₀ + v/2` on `(-1, 1)`
  have h1 : IsOpenEmbedding fun v : ↥(Ioo (-1 : ℝ) 1) => s₀ + (((v : ℝ) / 2 : ℝ) : S1) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · have : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
      fun_prop
    · intro a b hab
      have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
        (x := (a : ℝ) / 2) (y := (b : ℝ) / 2) ⟨by linarith [a.2.1], by linarith [a.2.2]⟩
        ⟨by linarith [b.2.1], by linarith [b.2.2]⟩).1 (add_left_cancel hab)
      exact Subtype.ext (by linarith)
    · intro A hA
      have h2 : IsOpen (Subtype.val '' A : Set ℝ) := isOpen_Ioo.isOpenMap_subtype_val A hA
      have h3 : (fun v : ↥(Ioo (-1 : ℝ) 1) => s₀ + (((v : ℝ) / 2 : ℝ) : S1)) '' A =
          (fun s => s₀ + s) '' ((fun x : ℝ => (x : S1)) '' ((fun v : ℝ => v * 2⁻¹) ''
            (Subtype.val '' A))) := by
        simp only [image_image, div_eq_mul_inv]
      rw [h3]
      exact (Homeomorph.addLeft s₀).isOpenMap _ (QuotientAddGroup.isOpenMap_coe _
        ((Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num)).isOpenMap _ h2))
  have hF : IsOpenEmbedding hf.toHomeomorph := hf.toHomeomorph.isOpenEmbedding
  let k : ℝ → range f := fun x => hf.toHomeomorph (s₀ + (((e x : ℝ) / 2 : ℝ) : S1))
  have hk : IsOpenEmbedding k := hF.comp (h1.comp e.isOpenEmbedding)
  refine ⟨range k, hk.isOpen_range, ⟨k (e.symm ⟨0, by norm_num⟩), ⟨_, rfl⟩, ?_⟩,
    ⟨hk.isEmbedding.toHomeomorph.symm⟩⟩
  simp only [k, e.apply_symm_apply]
  change f (s₀ + ((0 / 2 : ℝ) : S1)) = f s₀
  simp

/-- A path of homeomorphisms that preserve `K` and moves `p` is a motion. -/
theorem motion_of_homeos {K : Set M} {p : M} (h : I → M ≃ₜ M)
    (hc : Continuous fun z : I × M => h z.1 z.2) (h0 : ∀ x, h 0 x = x)
    (hK : ∀ t x, h t x ∈ K ↔ x ∈ K) (hm : ∃ t, h t p ≠ p) : LocallyMovable K p := by
  obtain ⟨t, ht⟩ := hm
  have e : ∀ t : I, projIcc 0 1 zero_le_one (t : ℝ) = t := fun t => projIcc_val zero_le_one t
  refine ⟨univ, fun s x => h (projIcc 0 1 zero_le_one s) x, isOpen_univ, mem_univ _, ?_, ?_, ?_, ?_,
    t, t.2, ?_⟩
  · have h1 : Continuous fun z : ℝ × M => (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (hc.comp h1).continuousOn
  · intro x _
    have : projIcc 0 1 zero_le_one (0 : ℝ) = 0 := projIcc_left _
    simp only [this, h0]
  · intro s _
    exact (h _).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  · intro s _ x _; exact hK _ x
  · simp only [e]; exact ht

namespace KIsotopy
variable {K : Set M} (F : KIsotopy K)

theorem symm_level (x : M) (t : I) : (F.toHomeo.symm (x, t)).2 = t := by
  have h := F.level (F.toHomeo.symm (x, t)).1 (F.toHomeo.symm (x, t)).2
  rw [Prod.mk.eta, F.toHomeo.apply_symm_apply] at h; exact h.symm

/-- The homeomorphism `H_t`. -/
def homeo (t : I) : M ≃ₜ M where
  toFun x := F.at t x
  invFun x := (F.toHomeo.symm (x, t)).1
  left_inv x := by
    have : (F.at t x, t) = F.toHomeo (x, t) := Prod.ext rfl (F.level x t).symm
    simp only [this, F.toHomeo.symm_apply_apply]
  right_inv x := by
    have : ((F.toHomeo.symm (x, t)).1, t) = F.toHomeo.symm (x, t) :=
      Prod.ext rfl (F.symm_level x t).symm
    simp only [KIsotopy.at, this, F.toHomeo.apply_symm_apply]
  continuous_toFun := by unfold KIsotopy.at; fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem homeo_apply (t : I) (x : M) : F.homeo t x = F.at t x := rfl

theorem at_cont : Continuous fun z : I × M => F.at z.1 z.2 := by unfold KIsotopy.at; fun_prop

theorem at_zero (x : M) : F.at 0 x = x := F.zero x

theorem mem_iff (t : I) (x : M) : F.at t x ∈ K ↔ x ∈ K := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (F.pres t).ge h
    exact (F.homeo t).injective hyx ▸ hy
  · intro h; exact (F.pres t).le ⟨x, h, rfl⟩

/-- A `K`-preserving isotopy that moves `p` gives a motion. -/
theorem movable {p : M} (h : ∃ t, F.at t p ≠ p) : LocallyMovable K p :=
  motion_of_homeos F.homeo F.at_cont F.at_zero F.mem_iff h

end KIsotopy

/-- An isotopically homogeneous simple closed curve in a 3-manifold is locally flat at each point. -/
theorem flat_of_homogeneous (H : MainInputs) [Manifold3 M] {K : Set M}
    (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) :
    ∀ p ∈ K, LocallyFlatAt K p := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ K, q ≠ p := by
    obtain ⟨f, hf, rfl⟩ := hK
    obtain ⟨s, rfl⟩ := hp
    refine ⟨f (s + ((1 / 2 : ℝ) : S1)), ⟨_, rfl⟩, fun h => ?_⟩
    have h1 : ((1 / 2 : ℝ) : S1) = 0 := by
      have := hf.injective h; simpa using this
    obtain ⟨n, hn⟩ := coe_eq_zero.1 h1
    have : (2 * n : ℤ) = 1 := by
      have h2 : (2 * n : ℝ) = 1 := by linarith
      exact_mod_cast h2
    omega
  obtain ⟨F, hF⟩ := hom p hp q hq
  exact (flat_iff_movable H (scc_interior hK hp)).2 (F.movable ⟨1, by rw [hF]; exact hqp⟩)

end General

section Wild
variable {K : Set E3}

/-- **Corollary 9.1**, first part: wild points are pinned. -/
theorem pinned (H : MainInputs) (hK : IsSimpleClosedCurve K) (F : KIsotopy K) {w : E3}
    (hw : w ∈ Wild K) (t : I) : F.at t w = w := by
  by_contra h
  exact hw.2 ((flat_iff_movable H (scc_interior hK hw.1)).2 (F.movable ⟨t, h⟩))

/-- An ambiently homogeneous knot with a wild point is wild at every point. -/
theorem wild_everywhere (hw : (Wild K).Nonempty) (ha : AmbientlyHomogeneous K) : K ⊆ Wild K := by
  obtain ⟨w, hwK, hw⟩ := hw
  intro x hx
  refine ⟨hx, fun hf => hw ?_⟩
  obtain ⟨h, hhK, hhx⟩ := ha w hwK x hx
  have hem : IsOpenEmbedding ((univ : Set E3).domRestrict h) :=
    h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  refine (flat_transfer (J := K) hem isOpen_univ (fun y _ => ?_) (mem_univ w) hwK).2 (hhx ▸ hf)
  constructor
  · intro hy; rw [← hhK] at hy; obtain ⟨z, hz, hzy⟩ := hy; rwa [← h.injective hzy]
  · intro hy; rw [← hhK]; exact ⟨y, hy, rfl⟩

/-- The set of wild points is closed. -/
theorem wild_closed (hK : IsCompact K) : IsClosed (Wild K) := by
  have : Wild K = K ∩ {p | ∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ ∃ φ : W ≃ₜ E3,
      ∀ x : W, (x : E3) ∈ K ↔ φ x ∈ line}ᶜ := rfl
  rw [this]
  refine hK.isClosed.inter (IsOpen.isClosed_compl ?_)
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨W, hW, hpW, φ, hφ⟩
  exact mem_of_superset (hW.mem_nhds hpW) fun q hq => ⟨W, hW, hq, φ, hφ⟩

end Wild

/-! ### Corollary 9.7 -/

section Components
variable {K : Set E3}

theorem KHomeo.cont_apply : Continuous fun z : KHomeo K × E3 => z.1.1 z.2 := by
  have h1 : Continuous fun h : KHomeo K => ((⟨h.1, h.1.continuous⟩ : C(E3, E3)),
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(E3, E3))) := continuous_induced_dom
  have h2 : Continuous fun z : KHomeo K × E3 => ((⟨z.1.1, z.1.1.continuous⟩ : C(E3, E3)), z.2) :=
    ((continuous_fst.comp h1).comp continuous_fst).prodMk continuous_snd
  exact continuous_eval.comp h2

theorem KHomeo.cont_symm_apply : Continuous fun z : KHomeo K × E3 => z.1.1.symm z.2 := by
  have h1 : Continuous fun h : KHomeo K => ((⟨h.1, h.1.continuous⟩ : C(E3, E3)),
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(E3, E3))) := continuous_induced_dom
  have h2 : Continuous fun z : KHomeo K × E3 =>
      ((⟨z.1.1.symm, z.1.1.symm.continuous⟩ : C(E3, E3)), z.2) :=
    ((continuous_snd.comp h1).comp continuous_fst).prodMk continuous_snd
  exact continuous_eval.comp h2

/-- A path of homeomorphisms `s t` that preserve `K` is constant on `K` if `K` is wild everywhere. -/
theorem const_of_path (H : MainInputs) (hK : IsSimpleClosedCurve K) (hw : K ⊆ Wild K)
    (s : I → E3 ≃ₜ E3) (h1 : Continuous fun z : I × E3 => s z.1 z.2) (hs : ∀ t, s t '' K = K) :
    ∀ t, ∀ x ∈ K, s t x = s 0 x := by
  intro t x hx
  have hmem : ∀ t y, s t y ∈ K ↔ y ∈ K := fun t y => by
    constructor
    · intro hy; rw [← hs t] at hy; obtain ⟨z, hz, hzy⟩ := hy; rwa [← (s t).injective hzy]
    · intro hy; rw [← hs t]; exact ⟨y, hy, rfl⟩
  by_contra hne
  -- the family `t ↦ s t ∘ (s 0)⁻¹` moves `s 0 x`
  have hy : s 0 x ∈ K := (hmem 0 x).2 hx
  have h2 : LocallyMovable K (s 0 x) := by
    refine motion_of_homeos (fun t => (s 0).symm.trans (s t)) ?_ (fun y => by simp)
      (fun t y => ?_) ⟨t, by simpa using hne⟩
    · exact h1.comp (continuous_fst.prodMk ((s 0).symm.continuous.comp continuous_snd))
    · simp only [Homeomorph.trans_apply]
      rw [hmem, ← hmem 0, (s 0).apply_symm_apply]
  exact (hw hy).2 ((flat_iff_movable H (scc_interior hK hy)).2 h2)

theorem KHomeo.joined_eq (H : MainInputs) (hK : IsSimpleClosedCurve K) (hw : K ⊆ Wild K)
    {h h' : KHomeo K} (hj : Joined h h') : ∀ x ∈ K, h.1 x = h'.1 x := by
  obtain ⟨γ⟩ := hj
  intro x hx
  have := const_of_path H hK hw (fun t => (γ t).1)
    (KHomeo.cont_apply.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun t => (γ t).2) 1 x hx
  simp only [γ.source, γ.target] at this; exact this.symm

theorem image_comp_eq {f g : E3 → E3} (hf : f '' K = K) (hg : g '' K = K) :
    (fun x => g (f x)) '' K = K := by
  rw [← image_image g f, hf, hg]

theorem image_symm_eq {M : Type*} [TopologicalSpace M] {K : Set M} (e : M ≃ₜ M) (h : e '' K = K) :
    e.symm '' K = K := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.ge hy
    rwa [e.symm_apply_apply]
  · intro hx; exact ⟨e x, h.le ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- Left translation of `𝓗`. -/
def KHomeo.mul (g h : KHomeo K) : KHomeo K := ⟨h.1.trans g.1, image_comp_eq (f := h.1) (g := g.1) h.2 g.2⟩

theorem KHomeo.mul_cont (g : KHomeo K) : Continuous fun h => KHomeo.mul g h := by
  refine continuous_induced_rng.2 ?_
  have h1 : Continuous fun h : KHomeo K => ((⟨h.1, h.1.continuous⟩ : C(E3, E3)),
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(E3, E3))) := continuous_induced_dom
  have a1 : Continuous fun f : C(E3, E3) => (⟨g.1, g.1.continuous⟩ : C(E3, E3)).comp f :=
    ContinuousMap.continuous_postcomp _
  have a2 : Continuous fun f : C(E3, E3) => f.comp (⟨g.1.symm, g.1.symm.continuous⟩ : C(E3, E3)) :=
    ContinuousMap.continuous_precomp _
  exact (a1.comp (continuous_fst.comp h1)).prodMk (a2.comp (continuous_snd.comp h1))

theorem KHomeo.mul_assoc' (g h k : KHomeo K) : (g.mul h).mul k = g.mul (h.mul k) := rfl

/-- The inverse. -/
def KHomeo.inv (g : KHomeo K) : KHomeo K := ⟨g.1.symm, image_symm_eq g.1 g.2⟩

theorem KHomeo.inv_mul (g h : KHomeo K) : g.inv.mul (g.mul h) = h :=
  Subtype.ext (Homeomorph.ext fun x => g.1.symm_apply_apply (h.1 x))

theorem KHomeo.mul_inv (g h : KHomeo K) : g.mul (g.inv.mul h) = h :=
  Subtype.ext (Homeomorph.ext fun x => g.1.apply_symm_apply (h.1 x))

instance : SecondCountableTopology (KHomeo K) :=
  Topology.IsInducing.secondCountableTopology ⟨rfl⟩

theorem scc_card (hK : IsSimpleClosedCurve K) : Cardinal.mk K = Cardinal.continuum := by
  obtain ⟨f, hf, rfl⟩ := hK
  have h1 : Cardinal.mk S1 = Cardinal.continuum := by
    have := Cardinal.mk_congr (AddCircle.equivIco (1 : ℝ) 0)
    rw [this, Cardinal.mk_Ico_real (by norm_num)]
  rw [← h1]; exact (Cardinal.mk_congr hf.toHomeomorph.toEquiv).symm

/-- **Corollary 9.7.** -/
theorem KHomeo.components (H : MainInputs) (hK : IsSimpleClosedCurve K) (hw : (Wild K).Nonempty)
    (ha : AmbientlyHomogeneous K) :
    Cardinal.mk (ZerothHomotopy (KHomeo K)) = Cardinal.continuum ∧
      ∀ h : KHomeo K, pathComponent h ∉ 𝓝 h := by
  have hwe := wild_everywhere hw ha
  obtain ⟨w, hwK, -⟩ := hw
  -- the restriction to `w` is a surjection of the set of components onto `K`
  let ev : ZerothHomotopy (KHomeo K) → K := Quotient.lift
    (fun h : KHomeo K => (⟨h.1 w, h.2.le ⟨w, hwK, rfl⟩⟩ : K))
    fun h h' hj => Subtype.ext (KHomeo.joined_eq H hK hwe hj w hwK)
  have hev : Function.Surjective ev := by
    rintro ⟨x, hx⟩
    obtain ⟨h, hhK, hhx⟩ := ha w hwK x hx
    exact ⟨Quotient.mk _ ⟨h, hhK⟩, Subtype.ext hhx⟩
  have hge : Cardinal.continuum ≤ Cardinal.mk (ZerothHomotopy (KHomeo K)) := by
    rw [← scc_card hK]; exact Cardinal.mk_le_of_surjective hev
  have hle : Cardinal.mk (ZerothHomotopy (KHomeo K)) ≤ Cardinal.continuum := by
    refine (Cardinal.mk_le_of_surjective (Quotient.mk_surjective)).trans ?_
    -- a homeomorphism is determined by its values on a countable dense set
    obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense E3
    have hinj : Function.Injective fun (h : KHomeo K) (x : S) => h.1 x := by
      intro h h' hh
      refine Subtype.ext (Homeomorph.ext fun x => ?_)
      exact congrFun (Continuous.ext_on hSd h.1.continuous h'.1.continuous
        fun x hx => congrFun hh ⟨x, hx⟩) x
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    haveI := hS.to_subtype
    rw [← Cardinal.power_def]
    have h3 : Cardinal.mk E3 = Cardinal.continuum := by
      have e : E3 ≃ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toEquiv
      rw [Cardinal.mk_congr e, ← Cardinal.power_def, Cardinal.mk_real, Cardinal.mk_fin]
      exact Cardinal.power_nat_eq (n := 3) Cardinal.aleph0_le_continuum (by norm_num)
    rw [h3]
    calc Cardinal.continuum ^ Cardinal.mk S ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero (Cardinal.mk_le_aleph0)
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  refine ⟨le_antisymm hle hge, fun h hn => ?_⟩
  -- all path components would be open
  have hopen : ∀ g : KHomeo K, pathComponent g ∈ 𝓝 g := by
    intro g
    -- translate by `k = h g⁻¹`
    set k := h.mul g.inv
    have hkg : k.mul g = h := by
      simp only [k]; rw [KHomeo.mul_assoc']
      have : g.inv.mul g = ⟨Homeomorph.refl E3, image_id K⟩ :=
        Subtype.ext (Homeomorph.ext fun x => g.1.symm_apply_apply x)
      rw [this]; rfl
    have h1 : (fun x => k.mul x) ⁻¹' pathComponent h ∈ 𝓝 g :=
      (KHomeo.mul_cont k).continuousAt (by rw [hkg]; exact hn)
    refine mem_of_superset h1 fun x hx => ?_
    have h2 : Joined h (k.mul x) := hx
    have h3 := h2.map (KHomeo.mul_cont k.inv)
    rw [KHomeo.inv_mul, ← hkg, KHomeo.inv_mul] at h3
    exact h3
  have hopen' : ∀ g : KHomeo K, IsOpen (pathComponent g) := by
    intro g
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have : pathComponent g = pathComponent x := (pathComponent_congr hx).symm
    rw [this]; exact hopen x
  have hcount : Countable (ZerothHomotopy (KHomeo K)) := by
    obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (KHomeo K)
    haveI := hS.to_subtype
    refine Function.Surjective.countable (f := fun x : S => (Quotient.mk _ (x : KHomeo K) :
      ZerothHomotopy (KHomeo K))) fun q => ?_
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨x, hx, hxS⟩ := hSd.inter_open_nonempty _ (hopen' g) ⟨g, mem_pathComponent_self g⟩
    exact ⟨⟨x, hxS⟩, Quotient.sound hx.symm⟩
  have := Cardinal.mk_le_aleph0_iff.2 hcount
  exact absurd (hge.trans this) (not_le.2 Cardinal.aleph0_lt_continuum)

end Components

end BingProblem
