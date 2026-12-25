module

public import BingProblem.Winding
public import BingProblem.Hypotheses

/-!
# Self-maps of the torus

Every map `𝕋² → 𝕋²` is a linear map plus (the image of) a map to `ℝ²`; it induces an isomorphism of
`π₁` iff the determinant of its matrix is `± 1`.
-/

@[expose] public section

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace BingProblem

theorem torus_trivial {s : Torus} {γ : Path s s} (h1 : Winds pr1 γ 0) (h2 : Winds pr2 γ 0) :
    γ.Homotopic (Path.refl s) := by
  obtain ⟨g, hg, h0⟩ := h1
  obtain ⟨g', hg', h0'⟩ := h2
  have hg1 : ∀ t, ((g t : ℝ) : S1) = (γ t).1 := hg
  have hg2 : ∀ t, ((g' t : ℝ) : S1) = (γ t).2 := hg'
  let δ : Path ((g 0, g' 0) : ℝ × ℝ) (g 0, g' 0) := ⟨g.prodMk g', rfl, by
    change (g 1, g' 1) = (g 0, g' 0); rw [Prod.mk.injEq]; constructor <;> linarith⟩
  have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
  have h1 := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
    (⟨fun r : ℝ × ℝ => ((r.1 : S1), (r.2 : S1)), by fun_prop⟩ : C(ℝ × ℝ, Torus))
  have e0 : s = (((g 0 : ℝ) : S1), ((g' 0 : ℝ) : S1)) := by rw [hg1 0, hg2 0]; simp
  have h2 := h1.pathCast e0 e0
  convert h2 using 1
  · ext t
    · exact (hg1 t).symm
    · exact (hg2 t).symm
  · ext t
    · exact congrArg Prod.fst e0
    · exact congrArg Prod.snd e0

/-- The closed path `t ↦ s + (m t, n t)`. -/
def torusPath (s : Torus) (m n : ℤ) : Path s s where
  toFun t := (s.1 + ((m * (t : ℝ) : ℝ) : S1), s.2 + ((n * (t : ℝ) : ℝ) : S1))
  continuous_toFun := by
    have hc : Continuous fun r : ℝ => (r : S1) := AddCircle.continuous_mk' 1
    fun_prop
  source' := by simp
  target' := by
    have h : ∀ k : ℤ, ((k * ((1 : I) : ℝ) : ℝ) : S1) = 0 := fun k =>
      coe_eq_zero.2 ⟨k, by simp⟩
    rw [h, h]; simp

theorem winds_torusPath1 (s : Torus) (m n : ℤ) : Winds pr1 (torusPath s m n) m := by
  obtain ⟨e, he⟩ := coe_surj s.1
  refine ⟨⟨fun t => e + m * (t : ℝ), by fun_prop⟩, fun t => ?_, by simp⟩
  change ((e + m * (t : ℝ) : ℝ) : S1) = s.1 + ((m * (t : ℝ) : ℝ) : S1)
  rw [AddCircle.coe_add, he]

theorem winds_torusPath2 (s : Torus) (m n : ℤ) : Winds pr2 (torusPath s m n) n := by
  obtain ⟨e, he⟩ := coe_surj s.2
  refine ⟨⟨fun t => e + n * (t : ℝ), by fun_prop⟩, fun t => ?_, by simp⟩
  change ((e + n * (t : ℝ) : ℝ) : S1) = s.2 + ((n * (t : ℝ) : ℝ) : S1)
  rw [AddCircle.coe_add, he]

theorem hasDegree_torusLoop1 (m n : ℤ) : HasDegree pr1 (torusLoop m n) m := by
  refine ⟨⟨fun t => m * (t : ℝ), by fun_prop⟩, fun t => ?_, by simp⟩
  change ((m * (t : ℝ) : ℝ) : S1) = m • ((t : ℝ) : S1)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem hasDegree_torusLoop2 (m n : ℤ) : HasDegree pr2 (torusLoop m n) n := by
  refine ⟨⟨fun t => n * (t : ℝ), by fun_prop⟩, fun t => ?_, by simp⟩
  change ((n * (t : ℝ) : ℝ) : S1) = n • ((t : ℝ) : S1)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- `π₁(𝕋², s) → ℤ × ℤ`. -/
def torusHom (s : Torus) : FundamentalGroup Torus s →* Multiplicative ℤ × Multiplicative ℤ :=
  (windZ pr1 s).prod (windZ pr2 s)

theorem torusHom_bijective (s : Torus) : Function.Bijective (torusHom s) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨γ, rfl⟩ := piClass_surj g
    have h1 : windZ pr1 s (piClass γ) = Multiplicative.ofAdd 0 := congrArg Prod.fst hg
    have h2 : windZ pr2 s (piClass γ) = Multiplicative.ofAdd 0 := congrArg Prod.snd hg
    rw [windZ_eq_iff] at h1 h2
    rw [← piClass_refl, piClass_eq]
    exact torus_trivial (by exact_mod_cast h1) (by exact_mod_cast h2)
  · rintro ⟨m, n⟩
    refine ⟨piClass (torusPath s m.toAdd n.toAdd), Prod.ext ?_ ?_⟩
    · exact windZ_eq_iff.2 (winds_torusPath1 s _ _)
    · exact windZ_eq_iff.2 (winds_torusPath2 s _ _)

/-- The linear self-map of the torus with matrix `(a, b; c, d)`: `(1,0) ↦ (a, b)`, `(0,1) ↦ (c, d)`. -/
def linT (a b c d : ℤ) : C(Torus, Torus) :=
  ⟨fun x => (a • x.1 + c • x.2, b • x.1 + d • x.2), by fun_prop⟩

instance : LocallyPathConnectedSpace S1 :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.isOpenMap.isQuotientMap
    (AddCircle.continuous_mk' 1) QuotientAddGroup.mk_surjective |>.locallyPathConnectedSpace

/-- `F` has matrix `(a, b; c, d)`: a closed path with winding numbers `m, n` goes to one with
winding numbers `a m + c n`, `b m + d n`. -/
def HasMatrix (F : C(Torus, Torus)) (a b c d : ℤ) : Prop :=
  ∀ (s : Torus) (γ : Path s s) (m n : ℤ), Winds pr1 γ m → Winds pr2 γ n →
    Winds (pr1.comp F) γ ((a * m + c * n : ℤ) : ℝ) ∧ Winds (pr2.comp F) γ ((b * m + d * n : ℤ) : ℝ)

/-- **Normal form**: `F = linT + (a map that lifts to ℝ²)`, with matrix given by the degrees. -/
theorem torus_normal_form (F : C(Torus, Torus)) {a b c d : ℤ}
    (ha : HasDegree (pr1.comp F) (torusLoop 1 0) a) (hb : HasDegree (pr2.comp F) (torusLoop 1 0) b)
    (hc : HasDegree (pr1.comp F) (torusLoop 0 1) c) (hd : HasDegree (pr2.comp F) (torusLoop 0 1) d) :
    ∃ g : C(Torus, ℝ × ℝ), ∀ x, F x = linT a b c d x + (((g x).1 : S1), ((g x).2 : S1)) := by
  have key : ∀ (φ : C(Torus, S1)) (a c : ℤ), HasDegree φ (torusLoop 1 0) a →
      HasDegree φ (torusLoop 0 1) c → ∃ g : C(Torus, ℝ), ∀ x,
        ((g x : ℝ) : S1) = φ x - (a • x.1 + c • x.2) := by
    intro φ a c ha hc
    let ψ : C(Torus, S1) := ⟨fun x => a • x.1 + c • x.2, by fun_prop⟩
    have lin : ∀ {γ : Path (0 : Torus) 0} {m n : ℤ}, Winds pr1 γ m → Winds pr2 γ n →
        Winds ψ γ ((a * m + c * n : ℤ) : ℝ) := by
      rintro γ m n ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
      refine ⟨⟨fun t => a * g t + c * g' t, by fun_prop⟩, fun t => ?_, ?_⟩
      · have e1 : ((g t : ℝ) : S1) = (γ t).1 := hg t
        have e2 : ((g' t : ℝ) : S1) = (γ t).2 := hg' t
        change ((a * g t + c * g' t : ℝ) : S1) = a • (γ t).1 + c • (γ t).2
        rw [AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_zsmul, e1, e2]
      · change a * g 1 + c * g' 1 - (a * g 0 + c * g' 0) = _
        push_cast; rw [← h1, ← h2]; ring
    have base : ∀ m n, torusLoop m n 0 = 0 := fun m n => by simp [torusLoop]
    let A : Path (0 : Torus) 0 := (loopPath (torusLoop 1 0)).cast (base 1 0).symm (base 1 0).symm
    let B : Path (0 : Torus) 0 := (loopPath (torusLoop 0 1)).cast (base 0 1).symm (base 0 1).symm
    have wA1 : windZ pr1 0 (piClass A) = Multiplicative.ofAdd 1 :=
      windZ_eq_iff.2 (hasDegree_torusLoop1 1 0)
    have wA2 : windZ pr2 0 (piClass A) = Multiplicative.ofAdd 0 :=
      windZ_eq_iff.2 (hasDegree_torusLoop2 1 0)
    have wB1 : windZ pr1 0 (piClass B) = Multiplicative.ofAdd 0 :=
      windZ_eq_iff.2 (hasDegree_torusLoop1 0 1)
    have wB2 : windZ pr2 0 (piClass B) = Multiplicative.ofAdd 1 :=
      windZ_eq_iff.2 (hasDegree_torusLoop2 0 1)
    have hdA : windZ (φ - ψ) 0 (piClass A) = 1 := by
      have h1 : Winds φ A a := ha
      have h2 : Winds ψ A ((a * 1 + c * 0 : ℤ) : ℝ) :=
        lin (windZ_eq_iff.1 wA1) (windZ_eq_iff.1 wA2)
      have h3 := h1.sub h2
      refine (windZ_eq_iff (n := 0)).2 ?_
      convert h3 using 1; push_cast; ring
    have hdB : windZ (φ - ψ) 0 (piClass B) = 1 := by
      have h1 : Winds φ B c := hc
      have h2 : Winds ψ B ((a * 0 + c * 1 : ℤ) : ℝ) :=
        lin (windZ_eq_iff.1 wB1) (windZ_eq_iff.1 wB2)
      have h3 := h1.sub h2
      refine (windZ_eq_iff (n := 0)).2 ?_
      convert h3 using 1; push_cast; ring
    have gen : ∀ g : FundamentalGroup Torus 0, ∃ m n : ℤ, g = piClass A ^ m * piClass B ^ n := by
      intro g
      refine ⟨(torusHom 0 g).1.toAdd, (torusHom 0 g).2.toAdd, (torusHom_bijective 0).1 ?_⟩
      rw [map_mul, map_zpow, map_zpow]
      refine Prod.ext ?_ ?_
      · change (torusHom 0 g).1 = windZ pr1 0 (piClass A) ^ (torusHom 0 g).1.toAdd *
          windZ pr1 0 (piClass B) ^ (torusHom 0 g).2.toAdd
        rw [wA1, wB1, ofAdd_zero, one_zpow, mul_one, ← ofAdd_zsmul]; simp
      · change (torusHom 0 g).2 = windZ pr2 0 (piClass A) ^ (torusHom 0 g).1.toAdd *
          windZ pr2 0 (piClass B) ^ (torusHom 0 g).2.toAdd
        rw [wA2, wB2, ofAdd_zero, one_zpow, one_mul, ← ofAdd_zsmul]; simp
    obtain ⟨g, hg⟩ := exists_real_lift (φ - ψ) (0 : Torus) (fun γ => by
      obtain ⟨m, n, hmn⟩ := gen (piClass γ)
      have : windZ (φ - ψ) 0 (piClass γ) = Multiplicative.ofAdd 0 := by
        rw [hmn, map_mul, map_zpow, map_zpow, hdA, hdB]; simp
      exact_mod_cast windZ_eq_iff.1 this)
    exact ⟨g, hg⟩
  obtain ⟨g₁, h₁⟩ := key (pr1.comp F) a c ha hc
  obtain ⟨g₂, h₂⟩ := key (pr2.comp F) b d hb hd
  refine ⟨g₁.prodMk g₂, fun x => Prod.ext ?_ ?_⟩
  · change (F x).1 = (a • x.1 + c • x.2) + ((g₁ x : ℝ) : S1)
    rw [h₁]; change _ = _ + ((F x).1 - _); abel
  · change (F x).2 = (b • x.1 + d • x.2) + ((g₂ x : ℝ) : S1)
    rw [h₂]; change _ = _ + ((F x).2 - _); abel

/-- The winding numbers of a map given in normal form. -/
theorem winds_normal {Y : Type*} [TopologicalSpace Y] (φ ψ₁ ψ₂ : C(Y, S1)) (a c : ℤ) (g : C(Y, ℝ))
    (h : ∀ y, φ y = a • ψ₁ y + c • ψ₂ y + ((g y : ℝ) : S1)) {y : Y} {γ : Path y y} {m n : ℝ}
    (h1 : Winds ψ₁ γ m) (h2 : Winds ψ₂ γ n) : Winds φ γ (a * m + c * n) := by
  obtain ⟨g₁, hg₁, rfl⟩ := h1
  obtain ⟨g₂, hg₂, rfl⟩ := h2
  refine ⟨⟨fun t => a * g₁ t + c * g₂ t + g (γ t), by fun_prop⟩, fun t => ?_, ?_⟩
  · change ((a * g₁ t + c * g₂ t + g (γ t) : ℝ) : S1) = _
    rw [h, AddCircle.coe_add, AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul,
      AddCircle.coe_zsmul, AddCircle.coe_zsmul, hg₁, hg₂]
  · change a * g₁ 1 + c * g₂ 1 + g (γ 1) - (a * g₁ 0 + c * g₂ 0 + g (γ 0)) = _
    rw [γ.source, γ.target]; ring

theorem hasMatrix_of_normal {F : C(Torus, Torus)} {a b c d : ℤ} {g : C(Torus, ℝ × ℝ)}
    (h : ∀ x, F x = linT a b c d x + (((g x).1 : S1), ((g x).2 : S1))) : HasMatrix F a b c d := by
  intro s γ m n h1 h2
  constructor
  · have := winds_normal (pr1.comp F) pr1 pr2 a c ⟨fun x => (g x).1, by fun_prop⟩
      (fun x => congrArg Prod.fst (h x)) h1 h2
    push_cast; exact this
  · have := winds_normal (pr2.comp F) pr1 pr2 b d ⟨fun x => (g x).2, by fun_prop⟩
      (fun x => congrArg Prod.snd (h x)) h1 h2
    push_cast; exact this

theorem exists_matrix (F : C(Torus, Torus)) : ∃ a b c d : ℤ, HasMatrix F a b c d ∧
    (∃ g : C(Torus, ℝ × ℝ), ∀ x, F x = linT a b c d x + (((g x).1 : S1), ((g x).2 : S1))) ∧
    HasDegree (pr1.comp F) (torusLoop 1 0) a ∧ HasDegree (pr2.comp F) (torusLoop 1 0) b ∧
    HasDegree (pr1.comp F) (torusLoop 0 1) c ∧ HasDegree (pr2.comp F) (torusLoop 0 1) d := by
  obtain ⟨a, ha⟩ := hasDegree_exists (pr1.comp F) (torusLoop 1 0)
  obtain ⟨b, hb⟩ := hasDegree_exists (pr2.comp F) (torusLoop 1 0)
  obtain ⟨c, hc⟩ := hasDegree_exists (pr1.comp F) (torusLoop 0 1)
  obtain ⟨d, hd⟩ := hasDegree_exists (pr2.comp F) (torusLoop 0 1)
  obtain ⟨g, hg⟩ := torus_normal_form F ha hb hc hd
  exact ⟨a, b, c, d, hasMatrix_of_normal hg, ⟨g, hg⟩, ha, hb, hc, hd⟩

/-- An element of `π₁(𝕋², s)` is trivial iff both winding numbers vanish. -/
theorem torus_eq_one_iff {s : Torus} {γ : Path s s} :
    piClass γ = 1 ↔ Winds pr1 γ 0 ∧ Winds pr2 γ 0 := by
  constructor
  · intro h
    rw [← piClass_refl, piClass_eq] at h
    exact ⟨(winds_refl pr1 s).homotopic h.symm, (winds_refl pr2 s).homotopic h.symm⟩
  · rintro ⟨h1, h2⟩
    rw [← piClass_refl, piClass_eq]; exact torus_trivial h1 h2

theorem winds_int {Y : Type*} [TopologicalSpace Y] (φ : C(Y, S1)) {y : Y} (γ : Path y y) :
    ∃ n : ℤ, Winds φ γ n := by
  obtain ⟨r, hr⟩ := winds_exists φ γ
  obtain ⟨n, rfl⟩ := hr.int
  exact ⟨n, hr⟩

theorem HasMatrix.injective {F : C(Torus, Torus)} {a b c d : ℤ} (h : HasMatrix F a b c d)
    (hne : a * d - b * c ≠ 0) (s : Torus) : Function.Injective (FundamentalGroup.map F s) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨γ, rfl⟩ := piClass_surj g
  rw [map_piClass, torus_eq_one_iff] at hg
  obtain ⟨m, hm⟩ := winds_int pr1 γ
  obtain ⟨n, hn⟩ := winds_int pr2 γ
  obtain ⟨e1, e2⟩ := h s γ m n hm hn
  have e1' : a * m + c * n = 0 := by exact_mod_cast Winds.unique e1 hg.1
  have e2' : b * m + d * n = 0 := by exact_mod_cast Winds.unique e2 hg.2
  have hm0 : (a * d - b * c) * m = 0 := by linear_combination d * e1' - c * e2'
  have hn0 : (a * d - b * c) * n = 0 := by linear_combination a * e2' - b * e1'
  have m0 := (mul_eq_zero.1 hm0).resolve_left hne
  have n0 := (mul_eq_zero.1 hn0).resolve_left hne
  subst m0; subst n0
  exact torus_eq_one_iff.2 ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

theorem HasMatrix.bijective {F : C(Torus, Torus)} {a b c d : ℤ} (h : HasMatrix F a b c d)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (s : Torus) :
    Function.Bijective (FundamentalGroup.map F s) := by
  refine ⟨h.injective (by rcases hdet with h | h <;> rw [h] <;> norm_num) s, ?_⟩
  intro g
  obtain ⟨γ, rfl⟩ := piClass_surj g
  obtain ⟨p, hp⟩ := winds_int pr1 γ
  obtain ⟨q, hq⟩ := winds_int pr2 γ
  set ε := a * d - b * c
  have hε : ε * ε = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  obtain ⟨e1, e2⟩ := h s (torusPath s (ε * (d * p - c * q)) (ε * (a * q - b * p))) _ _
    (winds_torusPath1 _ _ _) (winds_torusPath2 _ _ _)
  refine ⟨piClass (torusPath s (ε * (d * p - c * q)) (ε * (a * q - b * p))),
    (torusHom_bijective (F s)).1 (Prod.ext ?_ ?_)⟩
  · change windZ pr1 (F s) _ = windZ pr1 (F s) _
    rw [map_piClass, windZ_eq_iff.2 hp, windZ_eq_iff]
    have : a * (ε * (d * p - c * q)) + c * (ε * (a * q - b * p)) = p := by
      have : a * (ε * (d * p - c * q)) + c * (ε * (a * q - b * p)) = ε * ε * p := by
        simp only [ε]; ring
      rw [this, hε, one_mul]
    rw [this] at e1; exact e1
  · change windZ pr2 (F s) _ = windZ pr2 (F s) _
    rw [map_piClass, windZ_eq_iff.2 hq, windZ_eq_iff]
    have : b * (ε * (d * p - c * q)) + d * (ε * (a * q - b * p)) = q := by
      have : b * (ε * (d * p - c * q)) + d * (ε * (a * q - b * p)) = ε * ε * q := by
        simp only [ε]; ring
      rw [this, hε, one_mul]
    rw [this] at e2; exact e2

theorem HasMatrix.det_of_surjective {F : C(Torus, Torus)} {a b c d : ℤ} (h : HasMatrix F a b c d)
    (s : Torus) (hs : Function.Surjective (FundamentalGroup.map F s)) :
    a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  have key : ∀ p q : ℤ, ∃ m n : ℤ, a * m + c * n = p ∧ b * m + d * n = q := by
    intro p q
    obtain ⟨g, hg⟩ := hs (piClass (torusPath (F s) p q))
    obtain ⟨γ, rfl⟩ := piClass_surj g
    obtain ⟨m, hm⟩ := winds_int pr1 γ
    obtain ⟨n, hn⟩ := winds_int pr2 γ
    obtain ⟨e1, e2⟩ := h s γ m n hm hn
    rw [map_piClass, piClass_eq] at hg
    have e3 := (winds_torusPath1 (F s) p q).homotopic hg.symm
    have e4 := (winds_torusPath2 (F s) p q).homotopic hg.symm
    exact ⟨m, n, by exact_mod_cast Winds.unique e1 e3, by exact_mod_cast Winds.unique e2 e4⟩
  obtain ⟨m, n, h1, h2⟩ := key 1 0
  obtain ⟨m', n', h3, h4⟩ := key 0 1
  have : (a * d - b * c) * (m * n' - n * m') = 1 := by
    have e : (a * d - b * c) * (m * n' - n * m') =
      (a * m + c * n) * (b * m' + d * n') - (a * m' + c * n') * (b * m + d * n) := by ring
    rw [e, h1, h2, h3, h4]; norm_num
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ this)

/-- A linear map of determinant `± 1` is invertible. -/
theorem linT_inverse {a b c d : ℤ} (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ∃ N : C(Torus, Torus), (∀ x, N (linT a b c d x) = x) ∧ ∀ x, linT a b c d (N x) = x := by
  set ε := a * d - b * c with hεd
  have hε : ε * ε = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  have h1 : a * (ε * d) + c * (ε * -b) = 1 := by rw [← hε]; simp only [ε]; ring
  have h2 : a * (ε * -c) + c * (ε * a) = 0 := by ring
  have h3 : b * (ε * d) + d * (ε * -b) = 0 := by ring
  have h4 : b * (ε * -c) + d * (ε * a) = 1 := by rw [← hε]; simp only [ε]; ring
  refine ⟨linT (ε * d) (ε * -b) (ε * -c) (ε * a), fun x => Prod.ext ?_ ?_, fun x => Prod.ext ?_ ?_⟩
  · change (ε * d) • (a • x.1 + c • x.2) + (ε * -c) • (b • x.1 + d • x.2) = x.1
    have : (ε * d) • (a • x.1 + c • x.2) + (ε * -c) • (b • x.1 + d • x.2) =
      (a * (ε * d) + b * (ε * -c)) • x.1 + (c * (ε * d) + d * (ε * -c)) • x.2 := by
      simp only [smul_add, smul_smul, add_smul, mul_comm]; abel
    rw [this, show a * (ε * d) + b * (ε * -c) = 1 by rw [← hε]; simp only [ε]; ring,
      show c * (ε * d) + d * (ε * -c) = 0 by ring]; simp
  · change (ε * -b) • (a • x.1 + c • x.2) + (ε * a) • (b • x.1 + d • x.2) = x.2
    have : (ε * -b) • (a • x.1 + c • x.2) + (ε * a) • (b • x.1 + d • x.2) =
      (a * (ε * -b) + b * (ε * a)) • x.1 + (c * (ε * -b) + d * (ε * a)) • x.2 := by
      simp only [smul_add, smul_smul, add_smul, mul_comm]; abel
    rw [this, show a * (ε * -b) + b * (ε * a) = 0 by ring,
      show c * (ε * -b) + d * (ε * a) = 1 by rw [← hε]; simp only [ε]; ring]; simp
  · change a • ((ε * d) • x.1 + (ε * -c) • x.2) + c • ((ε * -b) • x.1 + (ε * a) • x.2) = x.1
    have : a • ((ε * d) • x.1 + (ε * -c) • x.2) + c • ((ε * -b) • x.1 + (ε * a) • x.2) =
      (a * (ε * d) + c * (ε * -b)) • x.1 + (a * (ε * -c) + c * (ε * a)) • x.2 := by
      simp only [smul_add, smul_smul, add_smul]; abel
    rw [this, h1, h2]; simp
  · change b • ((ε * d) • x.1 + (ε * -c) • x.2) + d • ((ε * -b) • x.1 + (ε * a) • x.2) = x.2
    have : b • ((ε * d) • x.1 + (ε * -c) • x.2) + d • ((ε * -b) • x.1 + (ε * a) • x.2) =
      (b * (ε * d) + d * (ε * -b)) • x.1 + (b * (ε * -c) + d * (ε * a)) • x.2 := by
      simp only [smul_add, smul_smul, add_smul]; abel
    rw [this, h3, h4]; simp

/-- The determinant formula of `TorusH2`, through the matrix. -/
theorem TorusH2.map_eq (H : TorusH2) {F : C(Torus, Torus)} {a b c d : ℤ}
    (ha : HasDegree (pr1.comp F) (torusLoop 1 0) a) (hb : HasDegree (pr2.comp F) (torusLoop 1 0) b)
    (hc : HasDegree (pr1.comp F) (torusLoop 0 1) c) (hd : HasDegree (pr2.comp F) (torusLoop 0 1) d)
    (x : H2 Torus) : H2map F x = (a * d - b * c) • x := H.2.1 F a b c d ha hb hc hd x

end BingProblem
