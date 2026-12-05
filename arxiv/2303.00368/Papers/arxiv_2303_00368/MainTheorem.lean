module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.NormalizedRemainder

/-!
# Main Surjectivity Theorem, Corollaries, and Examples

This module establishes the polynomial-in-`x` normalized remainder `R(x q - p)` and its degree
dominance property (Lemma `\label{lemma:G1}`), proves the main sufficient condition for surjectivity
of radical curve parametrizations (Theorem `\label{th:main}`), derives the rational, polynomial,
and mixed-component consequences (Remark `\label{rem-rat}`, Corollary `\label{cor-pol}`, repaired
Corollary `\label{cor-3}` together with a counterexample to the unreduced statement), and verifies
surjectivity on radical graphs, Fermat curves, and the unit circle (Remark L420–431, Remark
`\label{rem-fermat}`, Example `\label{ex-circle}`).

## Main declarations

* `Papers.«arxiv-2303.00368».RadicalTower.conjVarPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.conjProdPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.remStepPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRemPolyStage`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRemPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.degreeOf_coeff_normRemPolyStage_eq_zero`,
  `Papers.«arxiv-2303.00368».RadicalTower.coeff_normRemPolyStage_zero`,
  `Papers.«arxiv-2303.00368».RadicalTower.eval₂_normRemPoly_eq_zero_of_eval₂_eq_zero`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRemPolyStage_const_deg_gt`.
* `Papers.«arxiv-2303.00368».RadicalTower.embedBivarPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.leadingCoeff_normRemPoly_t_eq_C`,
  `Papers.«arxiv-2303.00368».RadicalParam.normRemPoly_mem_vanishingIdeal_AP`.
* `Papers.«arxiv-2303.00368».RadicalParam.isSurjective_of_not_isGuilty_of_deg_gt`.
* `Papers.«arxiv-2303.00368».RadicalParam.satisfies_main_of_rational_coprime`,
  `Papers.«arxiv-2303.00368».RadicalParam.isSurjective_of_polynomial_components`,
  `Papers.«arxiv-2303.00368».RadicalParam.isSurjective_of_rational_and_polynomial`,
  `Papers.«arxiv-2303.00368».RadicalParam.cor3_unreduced_counterexample`.
* `Papers.«arxiv-2303.00368».RadicalTower.radicalGraphTower`,
  `Papers.«arxiv-2303.00368».RadicalParam.radicalGraphParam`,
  `Papers.«arxiv-2303.00368».RadicalParam.isSurjective_radicalGraphParam`,
  `Papers.«arxiv-2303.00368».RadicalParam.radicalGraphParam_XP_eq`.
* `Papers.«arxiv-2303.00368».RadicalTower.fermatTower`,
  `Papers.«arxiv-2303.00368».RadicalParam.fermatParam`,
  `Papers.«arxiv-2303.00368».RadicalParam.fermatParam_isSurjective`,
  `Papers.«arxiv-2303.00368».RadicalParam.fermatParam_XP_eq`.
* `Papers.«arxiv-2303.00368».RadicalTower.circleTower`,
  `Papers.«arxiv-2303.00368».RadicalParam.circleParam`,
  `Papers.«arxiv-2303.00368».RadicalParam.circleParam_XP_eq`,
  `Papers.«arxiv-2303.00368».RadicalParam.circleParam_XPBar_eq`,
  `Papers.«arxiv-2303.00368».RadicalParam.circleParam_isSurjective`.

## Source correspondence

* Section 2 (`\label{sec:previos}`): Example `\label{ex-circle}` (`circleTower`, `circleParam`,
  `circleParam_XP_eq`, `circleParam_XPBar_eq`, `circleParam_isSurjective`).
* Section 3 (`\label{sec-suff}`): Lemma `\label{lemma:G1}` (`normRemPolyStage_const_deg_gt`,
  `leadingCoeff_normRemPoly_t_eq_C`), Theorem `\label{th:main}`
  (`isSurjective_of_not_isGuilty_of_deg_gt`), Remark `\label{rem-rat}`
  (`satisfies_main_of_rational_coprime`), Corollary `\label{cor-pol}`
  (`isSurjective_of_polynomial_components`), Corollary `\label{cor-3}`
  (`isSurjective_of_rational_and_polynomial`), Remark L420–431 (`radicalGraphTower`,
  `radicalGraphParam`, `isSurjective_radicalGraphParam`, `radicalGraphParam_XP_eq`), Remark
  `\label{rem-fermat}` (`fermatTower`, `fermatParam`, `fermatParam_isSurjective`,
  `fermatParam_XP_eq`).
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

/-! ### 1. Polynomial-in-`x` normalized remainder `R(x q - p)` and Lemma `\label{lemma:G1}` -/

namespace RadicalTower

section NormRemPoly

variable {m : ℕ} (T : RadicalTower m)

/-- Coefficientwise conjugation ring endomorphism on `(ℂ[t, Δ])[x]` induced by `T.conjVar k j`.
-/
@[expose]
noncomputable def conjVarPoly (k : Fin m) (j : ℕ) :
    Polynomial (MvPolynomial (TowerVar m) ℂ) →+* Polynomial (MvPolynomial (TowerVar m) ℂ) :=
  Polynomial.mapRingHom (T.conjVar k j).toRingHom

theorem conjVarPoly_def (k : Fin m) (j : ℕ) :
    T.conjVarPoly k j = Polynomial.mapRingHom (T.conjVar k j).toRingHom :=
  rfl

theorem conjVarPoly_apply (k : Fin m) (j : ℕ) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k j f = f.map (T.conjVar k j).toRingHom :=
  rfl

@[simp]
theorem coeff_conjVarPoly (k : Fin m) (j : ℕ) (f : Polynomial (MvPolynomial (TowerVar m) ℂ))
    (r : ℕ) :
    (T.conjVarPoly k j f).coeff r = T.conjVar k j (f.coeff r) :=
  Polynomial.coeff_map (T.conjVar k j).toRingHom r

@[simp]
theorem conjVarPoly_C (k : Fin m) (j : ℕ) (a : MvPolynomial (TowerVar m) ℂ) :
    T.conjVarPoly k j (Polynomial.C a) = Polynomial.C (T.conjVar k j a) :=
  Polynomial.map_C (T.conjVar k j).toRingHom

@[simp]
theorem conjVarPoly_X (k : Fin m) (j : ℕ) :
    T.conjVarPoly k j Polynomial.X = Polynomial.X :=
  Polynomial.map_X (T.conjVar k j).toRingHom

@[simp]
theorem conjVarPoly_zero_index (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k 0 f = f := by
  ext r
  simp

theorem conjVarPoly_conjVarPoly (k : Fin m) (j₁ j₂ : ℕ)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k j₁ (T.conjVarPoly k j₂ f) = T.conjVarPoly k (j₁ + j₂) f := by
  ext r
  simp [T.conjVar_conjVar]

theorem conjVarPoly_add_e (k : Fin m) (j : ℕ) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k (j + T.e k) f = T.conjVarPoly k j f := by
  ext r
  simp [T.conjVar_add_e]

@[simp]
theorem conjVarPoly_e (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k (T.e k) f = f := by
  ext r
  simp

/-- Conjugate product `∏_{j=1}^{e_k} conjVarPoly k j f` in `(ℂ[t, Δ])[x]`. -/
@[expose]
noncomputable def conjProdPoly (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    Polynomial (MvPolynomial (TowerVar m) ℂ) :=
  ∏ j ∈ Finset.Icc 1 (T.e k), T.conjVarPoly k j f

theorem conjProdPoly_def (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjProdPoly k f = ∏ j ∈ Finset.Icc 1 (T.e k), T.conjVarPoly k j f :=
  rfl

private lemma coeff_zero_finset_prod {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → Polynomial R) :
    (∏ i ∈ s, g i).coeff 0 = ∏ i ∈ s, (g i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]

/-- The constant `x`-coefficient of `T.conjProdPoly k f` equals `T.conjProd k (f.coeff 0)`. -/
theorem coeff_conjProdPoly_zero (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    (T.conjProdPoly k f).coeff 0 = T.conjProd k (f.coeff 0) := by
  rw [conjProdPoly_def, T.conjProd_def, coeff_zero_finset_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact T.coeff_conjVarPoly k j f 0

/-- `T.conjProdPoly k f` is invariant under `T.conjVarPoly k 1`. -/
theorem conjVarPoly_one_conjProdPoly (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjVarPoly k 1 (T.conjProdPoly k f) = T.conjProdPoly k f := by
  rw [conjProdPoly_def, map_prod]
  refine Finset.prod_bij (fun j _ ↦ if j = T.e k then 1 else j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    split_ifs with hje
    · exact ⟨le_rfl, T.e_pos k⟩
    · exact ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    split_ifs at heq with h1 h2 h2
    · rw [h1, h2]
    · omega
    · omega
    · omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    by_cases hb1 : b = 1
    · refine ⟨T.e k, Finset.mem_Icc.mpr ⟨T.e_pos k, le_rfl⟩, ?_⟩
      simp [hb1]
    · refine ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hne : b - 1 ≠ T.e k := by omega
      simp only [hne, ↓reduceIte]
      omega
  · intro j _
    rw [T.conjVarPoly_conjVarPoly]
    split_ifs with hje
    · rw [hje, T.conjVarPoly_add_e]
    · rw [add_comm]

/-- Every monomial in every `x`-coefficient of `T.conjProdPoly k f` has `Δ_k`-exponent divisible
by `T.e k`. -/
theorem dvd_of_mem_support_coeff_conjProdPoly (k : Fin m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (r : ℕ) :
    ∀ d ∈ ((T.conjProdPoly k f).coeff r).support, T.e k ∣ d (.delta k) := by
  intro d hd
  have hcoeff : ((T.conjProdPoly k f).coeff r).coeff d ≠ 0 := mem_support_iff.mp hd
  have hinv := congrArg (fun P : Polynomial (MvPolynomial (TowerVar m) ℂ) ↦ (P.coeff r).coeff d)
    (T.conjVarPoly_one_conjProdPoly k f)
  rw [T.coeff_conjVarPoly, T.coeff_conjVar, pow_one] at hinv
  have hpow : rootOfUnity (T.e k) ^ d (.delta k) = 1 :=
    mul_left_cancel₀ hcoeff (by simpa using hinv)
  exact (rootOfUnity_pow_eq_one_iff (T.e_pos k) (d (.delta k))).mp hpow

theorem dvd_conjProdPoly (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    f ∣ T.conjProdPoly k f := by
  rw [conjProdPoly_def]
  have hmem : T.e k ∈ Finset.Icc 1 (T.e k) := Finset.mem_Icc.mpr ⟨T.e_pos k, le_rfl⟩
  simpa [T.conjVarPoly_e] using Finset.dvd_prod_of_mem (fun j ↦ T.conjVarPoly k j f) hmem

private lemma degreeOf_coeff_mul_eq_zero {v : TowerVar m}
    {P Q : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hP : ∀ r : ℕ, (P.coeff r).degreeOf v = 0)
    (hQ : ∀ r : ℕ, (Q.coeff r).degreeOf v = 0) (r : ℕ) :
    ((P * Q).coeff r).degreeOf v = 0 := by
  rw [Polynomial.coeff_mul]
  induction (Finset.antidiagonal r) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ ih.le))
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [hP a.1, hQ a.2]

theorem degreeOf_coeff_conjProdPoly_eq_zero_of_eq_zero (k : Fin m) {v : TowerVar m}
    {f : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hf : ∀ r : ℕ, (f.coeff r).degreeOf v = 0) (r : ℕ) :
    ((T.conjProdPoly k f).coeff r).degreeOf v = 0 := by
  rw [conjProdPoly_def]
  revert r
  refine Finset.prod_induction (fun j ↦ T.conjVarPoly k j f)
    (fun P : Polynomial (MvPolynomial (TowerVar m) ℂ) ↦ ∀ r : ℕ, (P.coeff r).degreeOf v = 0)
    (fun _ _ hP hQ r ↦ degreeOf_coeff_mul_eq_zero hP hQ r)
    (fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp
      · simp [Polynomial.coeff_one, hr])
    fun j _ r ↦ by
      rw [T.coeff_conjVarPoly, T.degreeOf_conjVar, hf r]

/-- Coefficientwise single-variable remainder modulo `T.E k` on `(ℂ[t, Δ])[x]`. -/
@[expose]
noncomputable def remStepPoly (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    Polynomial (MvPolynomial (TowerVar m) ℂ) :=
  f.sum fun j a ↦ Polynomial.monomial j (T.remStep k a)

theorem remStepPoly_def (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.remStepPoly k f = f.sum fun j a ↦ Polynomial.monomial j (T.remStep k a) :=
  rfl

@[simp]
theorem coeff_remStepPoly (k : Fin m) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (r : ℕ) :
    (T.remStepPoly k f).coeff r = T.remStep k (f.coeff r) := by
  rw [remStepPoly_def, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases hr : r ∈ f.support
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; simp [hbr]
    · intro hnt; exact absurd hr hnt
  · rw [Polynomial.notMem_support_iff.mp hr, T.remStep_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ r := fun h ↦ hr (h ▸ hb)
    simp [hne]

@[simp]
theorem remStepPoly_zero (k : Fin m) : T.remStepPoly k 0 = 0 := by
  ext r
  simp

/-- Evaluating `(T.remStepPoly k f)` at a zero of `T.E k` and any `x₀ : ℂ` agrees with evaluating
`f`. -/
theorem eval₂_remStepPoly_of_E_eq_zero (k : Fin m) {v : TowerVar m → ℂ}
    (hE : aeval v (T.E k) = 0) (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (x₀ : ℂ) :
    (T.remStepPoly k f).eval₂ (aeval v).toRingHom x₀ = f.eval₂ (aeval v).toRingHom x₀ := by
  rw [remStepPoly_def, Polynomial.sum_def, ← Polynomial.coe_eval₂RingHom, map_sum,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval₂_monomial]
  congr 1
  exact T.aeval_remStep_of_E_eq_zero k hE (f.coeff j)

private noncomputable def normRemPolyStageAux (T : RadicalTower m) :
    (d : ℕ) → d ≤ m → Polynomial (MvPolynomial (TowerVar m) ℂ) →
      Polynomial (MvPolynomial (TowerVar m) ℂ)
  | 0, _, f => f
  | d + 1, hd, f =>
    let k : Fin m := ⟨m - (d + 1), by omega⟩
    T.remStepPoly k (T.conjProdPoly k (normRemPolyStageAux T d (Nat.le_of_succ_le hd) f))

private lemma normRemPolyStageAux_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ m) (h₂ : d₂ ≤ m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    normRemPolyStageAux T d₁ h₁ f = normRemPolyStageAux T d₂ h₂ f := by
  subst hd
  rfl

/-- Stage `f_k ∈ (ℂ[t, Δ])[x]` of the polynomial-in-`x` recursive normalized remainder
(Lemma `\label{lemma:G1}`): `f_m = f` and `f_k = remStepPoly k (conjProdPoly k f_{k+1})`. -/
noncomputable def normRemPolyStage (k : ℕ) (_hk : k ≤ m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    Polynomial (MvPolynomial (TowerVar m) ℂ) :=
  normRemPolyStageAux T (m - k) (Nat.sub_le m k) f

@[simp]
theorem normRemPolyStage_self (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.normRemPolyStage m le_rfl f = f := by
  rw [normRemPolyStage,
    T.normRemPolyStageAux_congr (Nat.sub_self m) (Nat.sub_le m m) (Nat.zero_le m)]
  rfl

theorem normRemPolyStage_step {k : ℕ} (hk : k < m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.normRemPolyStage k hk.le f =
      T.remStepPoly ⟨k, hk⟩ (T.conjProdPoly ⟨k, hk⟩ (T.normRemPolyStage (k + 1) hk f)) := by
  rw [normRemPolyStage]
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  have hle : (m - (k + 1)) + 1 ≤ m := by omega
  rw [T.normRemPolyStageAux_congr hsub (Nat.sub_le m k) hle, normRemPolyStageAux]
  have hfin : (⟨m - (m - (k + 1) + 1), by omega⟩ : Fin m) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin]
  rfl

private lemma descending_stage_induction {m : ℕ} {P : ∀ k : ℕ, k ≤ m → Prop}
    (hbase : P m le_rfl)
    (hstep : ∀ k (hk : k < m), P (k + 1) hk → P k hk.le) :
    ∀ k (hk : k ≤ m), P k hk := by
  suffices h : ∀ d (hd : d ≤ m), P (m - d) (Nat.sub_le m d) by
    intro k hk
    have heq : m - (m - k) = k := Nat.sub_sub_self hk
    have hle : m - k ≤ m := Nat.sub_le m k
    simpa [heq] using h (m - k) hle
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hbase
  | succ d ih =>
    intro hd
    have hlt : m - (d + 1) < m := by omega
    have hsucc : m - (d + 1) + 1 = m - d := by omega
    have hprev : P (m - (d + 1) + 1) hlt := by
      have := ih (Nat.le_of_succ_le hd)
      simpa [hsucc] using this
    exact hstep (m - (d + 1)) hlt hprev

/-- After stage `k`, every `x`-coefficient of `T.normRemPolyStage k hk f` is independent of all
radical variables `Δ_j` with `k ≤ j`. -/
theorem degreeOf_coeff_normRemPolyStage_eq_zero (k : ℕ) (hk : k ≤ m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (r : ℕ) (j : Fin m) (hjk : k ≤ j.1) :
    ((T.normRemPolyStage k hk f).coeff r).degreeOf (.delta j) = 0 := by
  revert r
  induction k, hk using descending_stage_induction with
  | hbase =>
    intro _
    exact absurd hjk (Nat.not_le_of_gt j.2)
  | hstep k hk ih =>
    intro r
    rw [T.normRemPolyStage_step hk, T.coeff_remStepPoly]
    by_cases hkj : k = j.1
    · have hfin : (⟨k, hk⟩ : Fin m) = j := Fin.ext hkj
      rw [hfin]
      exact T.degreeOf_remStep_eq_zero_of_dvd j
        (T.dvd_of_mem_support_coeff_conjProdPoly j _ r)
    · have hlt : (⟨k, hk⟩ : Fin m) < j := Fin.mk_lt_mk.mpr (lt_of_le_of_ne hjk hkj)
      have hsucc : k + 1 ≤ j.1 := Nat.succ_le_of_lt (lt_of_le_of_ne hjk hkj)
      exact T.degreeOf_remStep_eq_zero_of_lt ⟨k, hk⟩ j hlt
        (T.degreeOf_coeff_conjProdPoly_eq_zero_of_eq_zero ⟨k, hk⟩ (fun s ↦ ih hsucc s) r)

/-- The constant `x`-coefficient of `T.normRemPolyStage k hk f` coincides with
`T.normRemStage k hk (f.coeff 0)`. -/
theorem coeff_normRemPolyStage_zero (k : ℕ) (hk : k ≤ m)
    (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    (T.normRemPolyStage k hk f).coeff 0 = T.normRemStage k hk (f.coeff 0) := by
  induction k, hk using descending_stage_induction with
  | hbase => simp
  | hstep k hk ih =>
    rw [T.normRemPolyStage_step hk, T.normRemStage_step hk, T.coeff_remStepPoly,
      T.coeff_conjProdPoly_zero, ih]

/-- Normalized remainder `R(f) ∈ (ℂ[t])[x]` of a polynomial `f ∈ (ℂ[t, Δ])[x]`, obtained by
mapping each `x`-coefficient of stage `0` via `toTPoly m`. -/
@[expose]
noncomputable def normRemPoly (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    Polynomial (Polynomial ℂ) :=
  (T.normRemPolyStage 0 (Nat.zero_le m) f).map (toTPoly m).toRingHom

theorem normRemPoly_def (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.normRemPoly f = (T.normRemPolyStage 0 (Nat.zero_le m) f).map (toTPoly m).toRingHom :=
  rfl

@[simp]
theorem coeff_normRemPoly (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (r : ℕ) :
    (T.normRemPoly f).coeff r = toTPoly m ((T.normRemPolyStage 0 (Nat.zero_le m) f).coeff r) :=
  Polynomial.coeff_map (toTPoly m).toRingHom r

theorem coeff_normRemPoly_zero (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    (T.normRemPoly f).coeff 0 = T.normRem (f.coeff 0) := by
  rw [T.coeff_normRemPoly, T.coeff_normRemPolyStage_zero, T.normRem_def]

/-- Lifting the `r`-th `x`-coefficient of `T.normRemPoly f` back to `ℂ[t, Δ]` recovers the `r`-th
coefficient of stage `0`. -/
theorem liftTPoly_coeff_normRemPoly (f : Polynomial (MvPolynomial (TowerVar m) ℂ)) (r : ℕ) :
    liftTPoly m ((T.normRemPoly f).coeff r) = (T.normRemPolyStage 0 (Nat.zero_le m) f).coeff r := by
  have hmem : (T.normRemPolyStage 0 (Nat.zero_le m) f).coeff r ∈ Set.range (liftTPoly m) :=
    mem_range_liftTPoly_iff.mpr fun j ↦
      T.degreeOf_coeff_normRemPolyStage_eq_zero 0 (Nat.zero_le m) f r j (Nat.zero_le j.1)
  obtain ⟨p, hp⟩ := hmem
  rw [T.coeff_normRemPoly, ← hp, toTPoly_liftTPoly]

private lemma aeval_liftTPoly_eq_evalRingHom (v : TowerVar m → ℂ) :
    (aeval v).toRingHom.comp (liftTPoly m).toRingHom = Polynomial.evalRingHom (v .t) := by
  apply Polynomial.ringHom_ext'
  · ext c; simp
  · simp

private lemma eval₂_normRemPolyStage_eq_zero (k : ℕ) (hk : k ≤ m)
    {t₀ x₀ : ℂ} {δ : Fin m → ℂ} {f : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hE : ∀ i : Fin m, aeval (TowerVar.elim t₀ δ) (T.E i) = 0)
    (hf : f.eval₂ (aeval (TowerVar.elim t₀ δ)).toRingHom x₀ = 0) :
    (T.normRemPolyStage k hk f).eval₂ (aeval (TowerVar.elim t₀ δ)).toRingHom x₀ = 0 := by
  induction k, hk using descending_stage_induction with
  | hbase => simpa using hf
  | hstep k hk ih =>
    rw [T.normRemPolyStage_step hk, T.eval₂_remStepPoly_of_E_eq_zero ⟨k, hk⟩ (hE ⟨k, hk⟩)]
    obtain ⟨Q, hQ⟩ := T.dvd_conjProdPoly ⟨k, hk⟩ (T.normRemPolyStage (k + 1) hk f)
    rw [hQ, Polynomial.eval₂_mul, ih, zero_mul]

/-- If `(t₀, δ)` solves all tower equations `T.E i = 0` and `f(t₀, δ, x₀) = 0`, then
`(T.normRemPoly f)(t₀, x₀) = 0`. -/
theorem eval₂_normRemPoly_eq_zero_of_eval₂_eq_zero {t₀ x₀ : ℂ} {δ : Fin m → ℂ}
    {f : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hE : ∀ i : Fin m, aeval (TowerVar.elim t₀ δ) (T.E i) = 0)
    (hf : f.eval₂ (aeval (TowerVar.elim t₀ δ)).toRingHom x₀ = 0) :
    (T.normRemPoly f).eval₂ (Polynomial.evalRingHom t₀) x₀ = 0 := by
  have h0 := T.eval₂_normRemPolyStage_eq_zero 0 (Nat.zero_le m) hE hf
  have hmap : (T.normRemPoly f).map (liftTPoly m).toRingHom =
      T.normRemPolyStage 0 (Nat.zero_le m) f := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_)
    rw [Polynomial.coeff_map]
    exact T.liftTPoly_coeff_normRemPoly f r
  rw [← hmap, Polynomial.eval₂_map, aeval_liftTPoly_eq_evalRingHom, TowerVar.elim_t] at h0
  exact h0

private lemma towerDeg_sum_lt {ι : Type*} (s : Finset ι)
    (h : ι → MvPolynomial (TowerVar m) ℂ) {M : ℝ} (hM : -1 < M)
    (hh : ∀ x ∈ s, T.towerDeg (h x) < M) :
    T.towerDeg (∑ x ∈ s, h x) < M := by
  by_cases hsum : ∑ x ∈ s, h x = 0
  · rw [hsum, T.towerDeg_zero]
    exact hM
  · refine (T.towerDeg_lt_iff hsum).mpr fun d hd ↦ ?_
    rw [mem_support_iff, coeff_sum] at hd
    obtain ⟨x, hx, hxd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    exact lt_of_le_of_lt (T.weight_le_towerDeg (mem_support_iff.mpr hxd)) (hh x hx)

private lemma poly_mul_const_deg_gt
    {A B : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hA0 : A.coeff 0 ≠ 0) (hA : ∀ r > 0, T.towerDeg (A.coeff r) < T.towerDeg (A.coeff 0))
    (hB0 : B.coeff 0 ≠ 0) (hB : ∀ r > 0, T.towerDeg (B.coeff r) < T.towerDeg (B.coeff 0)) :
    (A * B).coeff 0 ≠ 0 ∧
      T.towerDeg ((A * B).coeff 0) = T.towerDeg (A.coeff 0) + T.towerDeg (B.coeff 0) ∧
      ∀ j > 0, T.towerDeg ((A * B).coeff j) < T.towerDeg ((A * B).coeff 0) := by
  have h0_ne : (A * B).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hA0 hB0
  have h0_deg : T.towerDeg ((A * B).coeff 0) = T.towerDeg (A.coeff 0) + T.towerDeg (B.coeff 0) := by
    rw [Polynomial.mul_coeff_zero, T.towerDeg_mul hA0 hB0]
  refine ⟨h0_ne, h0_deg, fun j hj ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  have h0_nonneg : 0 ≤ T.towerDeg ((A * B).coeff 0) := T.towerDeg_nonneg h0_ne
  refine T.towerDeg_sum_lt _ _ (by linarith) fun x hx ↦ ?_
  by_cases hxa : A.coeff x.1 = 0
  · rw [hxa, zero_mul, T.towerDeg_zero]
    linarith
  by_cases hxb : B.coeff x.2 = 0
  · rw [hxb, mul_zero, T.towerDeg_zero]
    linarith
  rw [T.towerDeg_mul hxa hxb, h0_deg]
  have hsum_eq : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  have hAle : T.towerDeg (A.coeff x.1) ≤ T.towerDeg (A.coeff 0) := by
    by_cases hx1 : x.1 = 0
    · rw [hx1]
    · exact (hA x.1 (Nat.pos_of_ne_zero hx1)).le
  have hBle : T.towerDeg (B.coeff x.2) ≤ T.towerDeg (B.coeff 0) := by
    by_cases hx2 : x.2 = 0
    · rw [hx2]
    · exact (hB x.2 (Nat.pos_of_ne_zero hx2)).le
  by_cases hx1 : 0 < x.1
  · linarith [hA x.1 hx1]
  · have hx2 : 0 < x.2 := by omega
    linarith [hB x.2 hx2]

private lemma poly_prod_const_deg_gt {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial (MvPolynomial (TowerVar m) ℂ))
    (hP0 : ∀ i ∈ s, (P i).coeff 0 ≠ 0)
    (hP : ∀ i ∈ s, ∀ r > 0, T.towerDeg ((P i).coeff r) < T.towerDeg ((P i).coeff 0)) :
    (∏ i ∈ s, P i).coeff 0 ≠ 0 ∧
      T.towerDeg ((∏ i ∈ s, P i).coeff 0) = ∑ i ∈ s, T.towerDeg ((P i).coeff 0) ∧
      ∀ j > 0, T.towerDeg ((∏ i ∈ s, P i).coeff j) < T.towerDeg ((∏ i ∈ s, P i).coeff 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun j hj ↦ ?_⟩
    simp [Polynomial.coeff_one, hj.ne']
  | insert a s ha ih =>
    have hih := ih (fun i hi ↦ hP0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
    obtain ⟨h0_ne, h0_deg, hlt⟩ := T.poly_mul_const_deg_gt
      (hP0 a (Finset.mem_insert_self a s))
      (hP a (Finset.mem_insert_self a s)) hih.1 hih.2.2
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨h0_ne, by rw [h0_deg, hih.2.1], hlt⟩

private lemma towerDeg_neg_one_pow_mul (n : ℕ) {h : MvPolynomial (TowerVar m) ℂ} (hh : h ≠ 0) :
    T.towerDeg (((-1 : MvPolynomial (TowerVar m) ℂ) ^ n) * h) = T.towerDeg h := by
  have hC : ((-1 : MvPolynomial (TowerVar m) ℂ) ^ n) = C ((-1 : ℂ) ^ n) := by
    rw [map_pow, map_neg, map_one]
  have hc : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  have hCne : (C ((-1 : ℂ) ^ n) : MvPolynomial (TowerVar m) ℂ) ≠ 0 :=
    mt C_eq_zero.mp hc
  rw [hC, T.towerDeg_mul hCne hh, T.towerDeg_C hc, zero_add]

/-- **Lemma `\label{lemma:G1}`**: for `p, q ∈ ℂ[t, Δ]` with `p` not guilty and
`deg(q) < deg(p)`, every stage `f_k` of `R(x q - p)` has nonzero constant `x`-coefficient of
weighted degree `(∏_{i ≥ k} e_i) · deg(p)`, strictly larger than the weighted degree of every
higher `x`-coefficient. -/
theorem normRemPolyStage_const_deg_gt (k : ℕ) (hk : k ≤ m)
    {p q : MvPolynomial (TowerVar m) ℂ}
    (hng : ¬ T.IsGuilty p) (hdeg : T.towerDeg q < T.towerDeg p) :
    let f : Polynomial (MvPolynomial (TowerVar m) ℂ) :=
      Polynomial.X * Polynomial.C q - Polynomial.C p
    (T.normRemPolyStage k hk f).coeff 0 ≠ 0 ∧
      T.towerDeg ((T.normRemPolyStage k hk f).coeff 0) = (T.tailEProd k : ℝ) * T.towerDeg p ∧
      ∀ j > 0, T.towerDeg ((T.normRemPolyStage k hk f).coeff j) <
        T.towerDeg ((T.normRemPolyStage k hk f).coeff 0) := by
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, T.towerDeg_zero] at hdeg
    linarith [T.towerDeg_ge_neg_one q]
  set f : Polynomial (MvPolynomial (TowerVar m) ℂ) :=
    Polynomial.X * Polynomial.C q - Polynomial.C p
  have hf0 : f.coeff 0 = -p := by
    simp [f]
  induction k, hk using descending_stage_induction with
  | hbase =>
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · rw [T.normRemPolyStage_self, hf0]
      exact neg_ne_zero.mpr hp
    · rw [T.normRemPolyStage_self, hf0, T.towerDeg_neg, T.tailEProd_self, Nat.cast_one, one_mul]
    · rw [T.normRemPolyStage_self, hf0, T.towerDeg_neg]
      by_cases hj1 : j = 1
      · subst hj1
        have hf1 : f.coeff 1 = q := by simp [f]
        rw [hf1]
        exact hdeg
      · have hfj : f.coeff j = 0 := by
          have hj0 : j ≠ 0 := hj.ne'
          simp [f, Polynomial.coeff_X, Polynomial.coeff_C, hj0, Ne.symm hj1]
        rw [hfj, T.towerDeg_zero]
        linarith [T.towerDeg_nonneg hp]
  | hstep k hk ih =>
    obtain ⟨ih0, ihdeg, ihlt⟩ := ih
    set g := T.normRemPolyStage (k + 1) hk f
    set F := T.conjProdPoly ⟨k, hk⟩ g
    have hprod := T.poly_prod_const_deg_gt (Finset.Icc 1 (T.e ⟨k, hk⟩))
      (fun j ↦ T.conjVarPoly ⟨k, hk⟩ j g)
      (fun j _ ↦ by
        rw [T.coeff_conjVarPoly]
        exact (T.conjVar_eq_zero_iff ⟨k, hk⟩ j (g.coeff 0)).not.mpr ih0)
      (fun j _ r hr ↦ by
        rw [T.coeff_conjVarPoly, T.coeff_conjVarPoly, T.towerDeg_conjVar, T.towerDeg_conjVar]
        exact ihlt r hr)
    have hF0_deg : T.towerDeg (F.coeff 0) = (T.tailEProd k : ℝ) * T.towerDeg p := by
      have hsum : ∑ j ∈ Finset.Icc 1 (T.e ⟨k, hk⟩),
          T.towerDeg ((T.conjVarPoly ⟨k, hk⟩ j g).coeff 0) =
          (T.e ⟨k, hk⟩ : ℝ) * T.towerDeg (g.coeff 0) := by
        simp [T.coeff_conjVarPoly, T.towerDeg_conjVar, Nat.card_Icc]
      change T.towerDeg ((∏ j ∈ Finset.Icc 1 (T.e ⟨k, hk⟩), T.conjVarPoly ⟨k, hk⟩ j g).coeff 0) = _
      rw [hprod.2.1, hsum, ihdeg, T.tailEProd_step hk, Nat.cast_mul, mul_assoc]
    have hfk0_eq : (T.normRemPolyStage k hk.le f).coeff 0 =
        (-1 : MvPolynomial (TowerVar m) ℂ) ^ T.tailEProd k * T.normRemStage k hk.le p := by
      rw [T.coeff_normRemPolyStage_zero, hf0, T.normRemStage_neg]
    have hstage_ne : T.normRemStage k hk.le p ≠ 0 :=
      T.normRemStage_ne_zero_of_not_isGuilty k hk.le hp hng
    have hfk0_ne : (T.normRemPolyStage k hk.le f).coeff 0 ≠ 0 := by
      rw [hfk0_eq]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hstage_ne
    have hfk0_deg : T.towerDeg ((T.normRemPolyStage k hk.le f).coeff 0) =
        (T.tailEProd k : ℝ) * T.towerDeg p := by
      rw [hfk0_eq, T.towerDeg_neg_one_pow_mul _ hstage_ne,
        T.towerDeg_normRemStage_eq_of_not_isGuilty k hk.le hp hng]
    refine ⟨hfk0_ne, hfk0_deg, fun j hj ↦ ?_⟩
    rw [hfk0_deg, ← hF0_deg, T.normRemPolyStage_step hk, T.coeff_remStepPoly]
    exact lt_of_le_of_lt (T.towerDeg_remStep_le ⟨k, hk⟩ (F.coeff j)) (hprod.2.2 j hj)

/-- Embeds a bivariate polynomial `G ∈ (ℂ[t])[x]` into `ℂ[t, x₀, …, x_{n-1}]`
(`MvPolynomial (Option (Fin n)) ℂ`) sending inner `t ↦ X none` and outer `x ↦ X (some i)`. -/
@[expose]
noncomputable def embedBivarPoly (n : ℕ) (i : Fin n) :
    Polynomial (Polynomial ℂ) →+* MvPolynomial (Option (Fin n)) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X none)) (X (some i))

theorem embedBivarPoly_def (n : ℕ) (i : Fin n) :
    embedBivarPoly n i =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X none)) (X (some i)) :=
  rfl

theorem aeval_embedBivarPoly (n : ℕ) (i : Fin n) (t₀ : ℂ) (x : Fin n → ℂ)
    (G : Polynomial (Polynomial ℂ)) :
    aeval (Option.elim' t₀ x) (embedBivarPoly n i G) =
      G.eval₂ (Polynomial.evalRingHom t₀) (x i) := by
  have hinner : (aeval (Option.elim' t₀ x)).toRingHom.comp (Polynomial.eval₂RingHom C (X none)) =
      Polynomial.evalRingHom t₀ := by
    apply Polynomial.ringHom_ext'
    · ext c; simp
    · simp
  change (aeval (Option.elim' t₀ x)).toRingHom (embedBivarPoly n i G) = _
  rw [embedBivarPoly_def, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hinner]
  simp

private lemma optionEquivLeft_embedBivarPoly_coeff (n : ℕ) (i : Fin n)
    (G : Polynomial (Polynomial ℂ)) (d : ℕ) :
    (optionEquivLeft ℂ (Fin n) (embedBivarPoly n i G)).coeff d =
      ∑ r ∈ G.support, C ((G.coeff r).coeff d) * X i ^ r := by
  have hinner : (optionEquivLeft ℂ (Fin n)).toRingHom.comp
      (Polynomial.eval₂RingHom C (X none)) =
      Polynomial.mapRingHom (C : ℂ →+* MvPolynomial (Fin n) ℂ) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp
    · simp
  have hcomp : optionEquivLeft ℂ (Fin n) (embedBivarPoly n i G) =
      G.eval₂ (Polynomial.mapRingHom (C : ℂ →+* MvPolynomial (Fin n) ℂ))
        (Polynomial.C (X i)) := by
    change (optionEquivLeft ℂ (Fin n)).toRingHom (embedBivarPoly n i G) = _
    rw [embedBivarPoly_def, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hinner]
    simp
  rw [hcomp, Polynomial.eval₂_eq_sum, Polynomial.coeff_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Polynomial.C_pow, Polynomial.coeff_mul_C, Polynomial.coe_mapRingHom, Polynomial.coeff_map]

/-- If the constant `x`-coefficient of `G ∈ (ℂ[t])[x]` is nonzero and strictly dominates all
higher `x`-coefficients in `t`-degree, then the leading coefficient of `embedBivarPoly n i G`
with respect to `t` (`X none`) is the nonzero constant `C ((G.coeff 0).leadingCoeff)`. -/
theorem leadingCoeff_optionEquivLeft_embedBivarPoly (n : ℕ) (i : Fin n)
    {G : Polynomial (Polynomial ℂ)} (h0 : G.coeff 0 ≠ 0)
    (hdom : ∀ r > 0, G.coeff r ≠ 0 → (G.coeff r).natDegree < (G.coeff 0).natDegree) :
    (optionEquivLeft ℂ (Fin n) (embedBivarPoly n i G)).leadingCoeff =
      C ((G.coeff 0).leadingCoeff) := by
  set Q := optionEquivLeft ℂ (Fin n) (embedBivarPoly n i G)
  set D := (G.coeff 0).natDegree
  have hcoeff_gt : ∀ d, D < d → Q.coeff d = 0 := by
    intro d hd
    rw [optionEquivLeft_embedBivarPoly_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hcoeff0 : (G.coeff r).coeff d = 0 := by
      by_cases hr0 : r = 0
      · subst hr0
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hd
      · have hlt : (G.coeff r).natDegree < d :=
          lt_trans (hdom r (Nat.pos_of_ne_zero hr0) (Polynomial.mem_support_iff.mp hr)) hd
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hcoeff0, map_zero, zero_mul]
  have hcoeff_D : Q.coeff D = C ((G.coeff 0).leadingCoeff) := by
    rw [optionEquivLeft_embedBivarPoly_coeff, Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one, Polynomial.coeff_natDegree]
    · intro r hr hr0
      have hlt : (G.coeff r).natDegree < D :=
        hdom r (Nat.pos_of_ne_zero hr0) (Polynomial.mem_support_iff.mp hr)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]
    · intro hnt
      exact absurd (Polynomial.mem_support_iff.mpr h0) hnt
  have hcoeff_D_ne : Q.coeff D ≠ 0 := by
    rw [hcoeff_D]
    exact mt C_eq_zero.mp (Polynomial.leadingCoeff_ne_zero.mpr h0)
  have hnatDeg : Q.natDegree = D :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_D_ne)
  rw [Polynomial.leadingCoeff, hnatDeg, hcoeff_D]

/-- Consequence of Lemma `\label{lemma:G1}`: viewing `R(x_i q - p)` in `ℂ[t, x₀, …, x_{n-1}]`
as a polynomial in `t` (`X none`), its leading coefficient is a nonzero constant `C c`. -/
theorem leadingCoeff_normRemPoly_t_eq_C (n : ℕ) (i : Fin n)
    {p q : MvPolynomial (TowerVar m) ℂ}
    (hng : ¬ T.IsGuilty p) (hdeg : T.towerDeg q < T.towerDeg p) :
    ∃ c : ℂ, c ≠ 0 ∧
      (optionEquivLeft ℂ (Fin n)
        (embedBivarPoly n i
          (T.normRemPoly (Polynomial.X * Polynomial.C q - Polynomial.C p)))).leadingCoeff =
        C c := by
  set f : Polynomial (MvPolynomial (TowerVar m) ℂ) :=
    Polynomial.X * Polynomial.C q - Polynomial.C p
  set G : Polynomial (Polynomial ℂ) := T.normRemPoly f
  obtain ⟨h0_ne, -, hlt⟩ := T.normRemPolyStage_const_deg_gt 0 (Nat.zero_le m) hng hdeg
  have hG0 : G.coeff 0 ≠ 0 := by
    intro h0
    apply h0_ne
    rw [← T.liftTPoly_coeff_normRemPoly f 0, h0, map_zero]
  have hdom : ∀ r > 0, G.coeff r ≠ 0 → (G.coeff r).natDegree < (G.coeff 0).natDegree := by
    intro r hr hGr
    have hlt' := hlt r hr
    rw [← T.liftTPoly_coeff_normRemPoly f r, ← T.liftTPoly_coeff_normRemPoly f 0,
      T.towerDeg_liftTPoly hGr, T.towerDeg_liftTPoly hG0] at hlt'
    exact Nat.cast_lt.mp hlt'
  refine ⟨(G.coeff 0).leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hG0,
    leadingCoeff_optionEquivLeft_embedBivarPoly n i hG0 hdom⟩

end NormRemPoly

end RadicalTower

/-! ### 2. Main surjectivity theorem (`\label{th:main}`) -/

namespace RadicalParam

open RadicalTower

section MainTheorem

variable {m n : ℕ} {T : RadicalTower m}

/-- For each component `i : Fin n`, the polynomial `G_i(t, x_i) = R(x_i q_i - p_i)` lies in the
contraction `I(AP) ∩ ℂ[t, x]`. -/
theorem normRemPoly_mem_vanishingIdeal_AP (P : RadicalParam T n) (i : Fin n) :
    embedBivarPoly n i (T.normRemPoly (Polynomial.X * Polynomial.C (P.q i) - Polynomial.C (P.p i)))
      ∈ (MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (RadicalTower.apTXVar m n)) := by
  rw [Ideal.mem_comap, P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap,
    MvPolynomial.mem_vanishingIdeal_iff]
  intro pt hpt
  rw [aeval_rename, aeval_rename]
  let t₀ : ℂ := pt (Option.some (Sum.inl .t))
  let δ : Fin m → ℂ := fun k ↦ pt (Option.some (Sum.inl (.delta k)))
  let x : Fin n → ℂ := fun j ↦ pt (Option.some (Sum.inr j))
  have hcomp : (pt ∘ Option.some) ∘ RadicalTower.apTXVar m n = Option.elim' t₀ x := by
    funext v
    cases v <;> rfl
  rw [hcomp, aeval_embedBivarPoly]
  have hv : TowerVar.elim t₀ δ = fun v ↦ pt (Option.some (Sum.inl v)) := by
    funext v
    cases v <;> rfl
  obtain ⟨-, hE, hpq⟩ := (P.mem_DP_iff pt).mp hpt
  refine T.eval₂_normRemPoly_eq_zero_of_eval₂_eq_zero (δ := δ) (fun k ↦ by rw [hv]; exact hE k) ?_
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hv]
  have h0 := hpq i
  have hsub : x i * aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.q i) -
      aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.p i) =
      -(aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.p i) -
        x i * aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.q i)) := by ring
  rw [hsub, h0, neg_zero]

private lemma rename_E_mem_vanishingIdeal_AP (P : RadicalParam T n) (k : Fin m) :
    rename Sum.inl (T.E k) ∈ MvPolynomial.vanishingIdeal ℂ P.AP := by
  rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename,
    MvPolynomial.mem_vanishingIdeal_iff]
  intro pt hpt
  rw [aeval_rename]
  exact ((P.mem_DP_iff pt).mp hpt).2.1 k

private lemma rename_pq_mem_vanishingIdeal_AP (P : RadicalParam T n) (j : Fin n) :
    rename Sum.inl (P.p j) - X (Sum.inr j) * rename Sum.inl (P.q j) ∈
      MvPolynomial.vanishingIdeal ℂ P.AP := by
  rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
  intro pt hpt
  rw [map_sub, map_mul, rename_X, rename_rename, rename_rename, map_sub, map_mul, aeval_X,
    aeval_rename, aeval_rename]
  exact ((P.mem_DP_iff pt).mp hpt).2.2 j

/-- **Main Theorem (`\label{th:main}`)**: if a radical curve parametrization `P` has at least one
component `i` with `P.p i` not guilty and `deg(P.q i) < deg(P.p i)`, and every indetermination
ideal `P.indetIdeal j = ⟨E, p_j, q_j⟩` equals `⊤`, then `P` is surjective. -/
theorem isSurjective_of_not_isGuilty_of_deg_gt (P : RadicalParam T n)
    (h1 : ∃ i : Fin n, ¬ T.IsGuilty (P.p i) ∧ T.towerDeg (P.q i) < T.towerDeg (P.p i))
    (h2 : ∀ i : Fin n, P.indetIdeal i = ⊤) : P.IsSurjective := by
  refine P.isSurjective_of_XPBar_subset fun x hx ↦ ?_
  obtain ⟨i, hng, hdeg⟩ := h1
  set I : Ideal (MvPolynomial (Option (Fin n)) ℂ) :=
    (MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (RadicalTower.apTXVar m n))
  have hxI : x ∈ MvPolynomial.zeroLocus ℂ (I.comap (rename Option.some)) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename] at hf
    have hcomp : RadicalTower.apTXVar m n ∘ Option.some = (Sum.inr : Fin n → APVar m n) := rfl
    rw [hcomp, P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename] at hf
    rw [P.XPBar_eq_zeroLocus_vanishingIdeal, MvPolynomial.mem_zeroLocus_iff] at hx
    exact hx f hf
  set g : MvPolynomial (Option (Fin n)) ℂ :=
    embedBivarPoly n i (T.normRemPoly (Polynomial.X * Polynomial.C (P.q i) - Polynomial.C (P.p i)))
  have hgI : g ∈ I := P.normRemPoly_mem_vanishingIdeal_AP i
  obtain ⟨c, hc, hlead_eq⟩ := T.leadingCoeff_normRemPoly_t_eq_C n i hng hdeg
  have hlead : aeval x (optionEquivLeft ℂ (Fin n) g).leadingCoeff ≠ 0 := by
    rw [hlead_eq, aeval_C]
    exact hc
  obtain ⟨t₀, ht₀⟩ := exists_mem_zeroLocus_extension hxI hgI hlead
  obtain ⟨δ, hAP⟩ := P.exists_lift_AP_of_mem_comap_t_x ht₀
  have hE : ∀ k : Fin m, aeval (TowerVar.elim t₀ δ) (T.E k) = 0 := by
    intro k
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp (P.rename_E_mem_vanishingIdeal_AP k)) _ hAP
    simpa [aeval_rename] using h0
  have hpq : ∀ j : Fin n,
      aeval (TowerVar.elim t₀ δ) (P.p j) - x j * aeval (TowerVar.elim t₀ δ) (P.q j) = 0 := by
    intro j
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp (P.rename_pq_mem_vanishingIdeal_AP j)) _ hAP
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename] at h0
    exact h0
  have hq : ∀ j : Fin n, aeval (TowerVar.elim t₀ δ) (P.q j) ≠ 0 := by
    intro j hqj
    have hpj : aeval (TowerVar.elim t₀ δ) (P.p j) = 0 := by
      have h0 := hpq j
      rwa [hqj, mul_zero, sub_zero] at h0
    have hmem_zero : TowerVar.elim t₀ δ ∈ MvPolynomial.zeroLocus ℂ (P.indetIdeal j) := by
      rw [P.indetIdeal_eq_span_insert, MvPolynomial.zeroLocus_span]
      rintro f (rfl | rfl | ⟨k, rfl⟩)
      · exact hpj
      · exact hqj
      · exact hE k
    have h1_zero := (MvPolynomial.mem_zeroLocus_iff.mp hmem_zero) 1 (by rw [h2 j]; trivial)
    rw [map_one] at h1_zero
    exact one_ne_zero h1_zero
  rw [P.XP_def]
  refine ⟨t₀, δ, hE, hq, ?_⟩
  funext j
  rw [P.evalAt_def, div_eq_iff (hq j)]
  exact sub_eq_zero.mp (hpq j)

end MainTheorem

/-! ### 3. Rational, polynomial, and mixed parametrizations (`\label{rem-rat}`, `\label{cor-pol}`,
`\label{cor-3}`) -/

section Corollaries

variable {m n : ℕ} {T : RadicalTower m}

private lemma indetIdeal_eq_top_of_liftTPoly_isCoprime (P : RadicalParam T n) (i : Fin n)
    {p₀ q₀ : Polynomial ℂ} (hp : P.p i = liftTPoly m p₀) (hq : P.q i = liftTPoly m q₀)
    (hcop : IsCoprime p₀ q₀) : P.indetIdeal i = ⊤ := by
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : liftTPoly m a * P.p i + liftTPoly m b * P.q i = 1 := by
    rw [hp, hq, ← map_mul, ← map_mul, ← map_add, hab, map_one]
  refine (Ideal.eq_top_iff_one (P.indetIdeal i)).mpr ?_
  rw [← h1, P.indetIdeal_def]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
  · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))

private lemma indetIdeal_eq_top_of_q_eq_one (P : RadicalParam T n) (i : Fin n)
    (hq : P.q i = 1) : P.indetIdeal i = ⊤ := by
  refine (Ideal.eq_top_iff_one (P.indetIdeal i)).mpr ?_
  rw [← hq, P.indetIdeal_def]
  exact Ideal.mem_sup_right (Ideal.subset_span (by simp))

private lemma not_isGuilty_and_deg_gt_of_liftTPoly (P : RadicalParam T n) (i₀ : Fin n)
    {p₀ q₀ : Polynomial ℂ} (hp : P.p i₀ = liftTPoly m p₀) (hq : P.q i₀ = liftTPoly m q₀)
    (hdeg : q₀.natDegree < p₀.natDegree) :
    ¬ T.IsGuilty (P.p i₀) ∧ T.towerDeg (P.q i₀) < T.towerDeg (P.p i₀) := by
  have hq0 : q₀ ≠ 0 := by
    intro h0
    apply P.q_ne_zero i₀
    rw [hq, h0, map_zero]
  have hp0 : p₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.not_lt_zero _ hdeg
  refine ⟨by rw [hp]; exact T.not_isGuilty_liftTPoly p₀, ?_⟩
  rw [hp, hq, T.towerDeg_liftTPoly hq0, T.towerDeg_liftTPoly hp0]
  exact Nat.cast_lt.mpr hdeg

/-- **Remark `\label{rem-rat}`**: a rational parametrization in reduced form (`IsCoprime p₀ q₀`
componentwise) having some component with `deg(q₀) < deg(p₀)` satisfies both hypotheses of
Theorem `\label{th:main}` and is therefore surjective. -/
theorem satisfies_main_of_rational_coprime (P : RadicalParam T n)
    (p₀ q₀ : Fin n → Polynomial ℂ)
    (hp : ∀ i : Fin n, P.p i = liftTPoly m (p₀ i))
    (hq : ∀ i : Fin n, P.q i = liftTPoly m (q₀ i))
    (hcop : ∀ i : Fin n, IsCoprime (p₀ i) (q₀ i))
    (hdeg : ∃ i₀ : Fin n, (q₀ i₀).natDegree < (p₀ i₀).natDegree) :
    (∃ i : Fin n, ¬ T.IsGuilty (P.p i) ∧ T.towerDeg (P.q i) < T.towerDeg (P.p i)) ∧
    (∀ i : Fin n, P.indetIdeal i = ⊤) ∧
    P.IsSurjective := by
  obtain ⟨i₀, hi₀⟩ := hdeg
  have h1 : ∃ i : Fin n, ¬ T.IsGuilty (P.p i) ∧ T.towerDeg (P.q i) < T.towerDeg (P.p i) :=
    ⟨i₀, P.not_isGuilty_and_deg_gt_of_liftTPoly i₀ (hp i₀) (hq i₀) hi₀⟩
  have h2 : ∀ i : Fin n, P.indetIdeal i = ⊤ := fun i ↦
    P.indetIdeal_eq_top_of_liftTPoly_isCoprime i (hp i) (hq i) (hcop i)
  exact ⟨h1, h2, P.isSurjective_of_not_isGuilty_of_deg_gt h1 h2⟩

/-- **Corollary `\label{cor-pol}`**: if every component of `P` is a polynomial (`P.q i = 1`) and
some component `P.p i` is not guilty and has positive weighted degree, then `P` is surjective. -/
theorem isSurjective_of_polynomial_components (P : RadicalParam T n)
    (hq : ∀ i : Fin n, P.q i = 1)
    (h1 : ∃ i : Fin n, ¬ T.IsGuilty (P.p i) ∧ 0 < T.towerDeg (P.p i)) :
    P.IsSurjective := by
  obtain ⟨i, hng, hpos⟩ := h1
  refine P.isSurjective_of_not_isGuilty_of_deg_gt
    ⟨i, hng, by rw [hq i, T.towerDeg_one]; exact hpos⟩
    (fun j ↦ P.indetIdeal_eq_top_of_q_eq_one j (hq j))

/-- **Repaired Corollary `\label{cor-3}`**: if every component of `P` is either a reduced rational
function in `ℂ(t)` (`IsCoprime p₀ q₀`) or a polynomial in `ℂ[t, Δ]` (`P.q i = 1`), and some
rational component satisfies `deg(q₀) < deg(p₀)`, then `P` is surjective. -/
theorem isSurjective_of_rational_and_polynomial (P : RadicalParam T n)
    (hcomp : ∀ i : Fin n,
      (∃ p₀ q₀ : Polynomial ℂ,
        P.p i = liftTPoly m p₀ ∧ P.q i = liftTPoly m q₀ ∧ IsCoprime p₀ q₀) ∨
      P.q i = 1)
    (hrat : ∃ (i₀ : Fin n) (p₀ q₀ : Polynomial ℂ),
      P.p i₀ = liftTPoly m p₀ ∧ P.q i₀ = liftTPoly m q₀ ∧ q₀.natDegree < p₀.natDegree) :
    P.IsSurjective := by
  obtain ⟨i₀, p₀, q₀, hp₀, hq₀, hdeg⟩ := hrat
  refine P.isSurjective_of_not_isGuilty_of_deg_gt
    ⟨i₀, P.not_isGuilty_and_deg_gt_of_liftTPoly i₀ hp₀ hq₀ hdeg⟩ fun i ↦ ?_
  rcases hcomp i with ⟨p, q, hp, hq, hcop⟩ | hq1
  · exact P.indetIdeal_eq_top_of_liftTPoly_isCoprime i hp hq hcop
  · exact P.indetIdeal_eq_top_of_q_eq_one i hq1

/-- **Erratum 2 disproof (`\label{cor-3}`, L412–418)**: without requiring coprimality on rational
components, over `E₀ = Δ₀² - t` the radical parametrization `P(t, Δ₀) = (t(t - 1)/(t - 1), Δ₀)`
has rational component `p₀/q₀` with `deg p₀ = 2 > 1 = deg q₀`, non-rational polynomial component
`Δ₀`, `N(pᵢ) = pᵢ`, and `N(qᵢ) = qᵢ`, yet `(1, 1) ∈ XPBar \ XP`, so `P` is not surjective. -/
theorem cor3_unreduced_counterexample :
    ∃ (T : RadicalTower 1) (P : RadicalParam T 2) (p₀ q₀ : Polynomial ℂ),
      T.e 0 = 2 ∧
      T.g 0 = X (.t : TowerVar 1) ∧
      p₀ = Polynomial.X * (Polynomial.X - 1) ∧
      q₀ = Polynomial.X - 1 ∧
      P.p 0 = liftTPoly 1 p₀ ∧
      P.q 0 = liftTPoly 1 q₀ ∧
      P.p 1 = X (.delta 0 : TowerVar 1) ∧
      P.q 1 = 1 ∧
      p₀.natDegree = 2 ∧
      q₀.natDegree = 1 ∧
      ¬ IsCoprime p₀ q₀ ∧
      (∀ i : Fin 2, T.normalForm (P.p i) = P.p i) ∧
      (∀ i : Fin 2, T.normalForm (P.q i) = P.q i) ∧
      (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ P.XPBar \ P.XP ∧
      ¬ P.IsSurjective := by
  let T : RadicalTower 1 :=
    RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.X_ne_zero)
  have he0 : T.e 0 = 2 := rfl
  have hg0 : T.g 0 = X (.t : TowerVar 1) := by simp [T]
  let p₀ : Polynomial ℂ := Polynomial.X * (Polynomial.X - 1)
  let q₀ : Polynomial ℂ := Polynomial.X - 1
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun r : Polynomial ℂ ↦ r.eval 0) h0
    norm_num [q₀] at h
  have hq_ne : ∀ j : Fin 2,
      (match j with | 0 => liftTPoly 1 q₀ | 1 => (1 : MvPolynomial _ ℂ)) ≠ 0 := by
    intro j
    fin_cases j
    · exact (liftTPoly_eq_zero_iff 1 q₀).not.mpr hq₀_ne
    · exact one_ne_zero
  let P : RadicalParam T 2 :=
    RadicalParam.mk
      (fun j ↦ match j with | 0 => liftTPoly 1 p₀ | 1 => X (.delta 0 : TowerVar 1))
      (fun j ↦ match j with | 0 => liftTPoly 1 q₀ | 1 => 1)
      hq_ne
  have hp₀_deg : p₀.natDegree = 2 := by
    have hp₀_eq : p₀ = Polynomial.X ^ 2 - Polynomial.X := by
      simp only [p₀]
      ring
    rw [hp₀_eq]
    compute_degree!
  have hq₀_deg : q₀.natDegree = 1 := by
    change (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1
    compute_degree!
  have hnot_cop : ¬ IsCoprime p₀ q₀ := by
    rintro ⟨a, b, hab⟩
    have h := congrArg (fun r : Polynomial ℂ ↦ r.eval 1) hab
    norm_num [p₀, q₀] at h
  have hnf_p : ∀ i : Fin 2, T.normalForm (P.p i) = P.p i := by
    intro i
    fin_cases i
    · exact T.normalForm_liftTPoly p₀
    · refine T.normalForm_of_degreeOf_lt fun k ↦ ?_
      rw [Subsingleton.elim k 0, he0]
      change (X (.delta 0 : TowerVar 1) : MvPolynomial (TowerVar 1) ℂ).degreeOf (.delta 0) < 2
      rw [degreeOf_X]; norm_num
  have hnf_q : ∀ i : Fin 2, T.normalForm (P.q i) = P.q i := by
    intro i
    fin_cases i
    · exact T.normalForm_liftTPoly q₀
    · simpa [P] using T.normalForm_liftTPoly 1
  have hmem_XPBar : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ P.XPBar := by
    rw [P.XPBar_def, MvPolynomial.mem_zariskiClosure_iff]
    intro f hf
    let toPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun j : Fin 2 ↦ match j with | 0 => Polynomial.X ^ 2 | 1 => Polynomial.X
    let r : Polynomial ℂ := toPoly f
    have hr_eval (s : ℂ) : r.eval s = aeval ![s ^ 2, s] f := by
      have hcomp : (Polynomial.aeval s).comp toPoly = aeval ![s ^ 2, s] := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j <;> simp [toPoly]
      simpa [r, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp f
    have hinf : ({s : ℂ | s ^ 2 ≠ 1}).Infinite := by
      refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)) fun a b h ↦
        Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)).mono ?_
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq, ← sub_ne_zero, show ((n + 2 : ℕ) : ℂ) ^ 2 - 1 =
        ((n + 1 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ) by push_cast; ring]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hr_root (s : ℂ) (hs : s ^ 2 ≠ 1) : r.eval s = 0 := by
      rw [hr_eval s]
      refine hf _ ?_
      rw [P.XP_def]
      refine ⟨s ^ 2, fun _ ↦ s, fun k ↦ ?_, ?_, ?_⟩
      · rw [Subsingleton.elim k 0, RadicalTower.E_def, he0, hg0]
        simp
      · intro j
        fin_cases j
        · change aeval (TowerVar.elim (s ^ 2) fun _ ↦ s) (liftTPoly 1 (Polynomial.X - 1)) ≠ 0
          simp [sub_ne_zero.mpr hs]
        · simp [P]
      · funext j
        fin_cases j
        · change aeval (TowerVar.elim (s ^ 2) fun _ ↦ s)
              (liftTPoly 1 (Polynomial.X * (Polynomial.X - 1))) /
            aeval (TowerVar.elim (s ^ 2) fun _ ↦ s) (liftTPoly 1 (Polynomial.X - 1)) = s ^ 2
          simp only [map_mul, map_sub, map_one, liftTPoly_X, aeval_X, TowerVar.elim_t]
          exact mul_div_cancel_right₀ (s ^ 2) (sub_ne_zero.mpr hs)
        · change aeval (TowerVar.elim (s ^ 2) fun _ ↦ s) (X (.delta 0 : TowerVar 1)) /
            aeval (TowerVar.elim (s ^ 2) fun _ ↦ s) (1 : MvPolynomial (TowerVar 1) ℂ) = s
          simp
    have hr0 : r = 0 := by
      by_contra hne
      obtain ⟨s, hs_ne, hs_nmem⟩ := hinf.exists_notMem_finset r.roots.toFinset
      apply hs_nmem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hr_root s hs_ne
    have h1 := hr_eval 1
    rw [hr0, Polynomial.eval_zero, one_pow] at h1
    have hvec : ![(1 : ℂ), 1] = fun _ : Fin 2 ↦ (1 : ℂ) := by
      funext j; fin_cases j <;> rfl
    rw [hvec] at h1
    exact h1.symm
  have hnot_XP : (fun _ : Fin 2 ↦ (1 : ℂ)) ∉ P.XP := by
    rintro ⟨t₀, δ, hE, hq, hval⟩
    have hd1 : δ 0 = 1 := by
      have hv := congrFun hval 1
      change aeval (TowerVar.elim t₀ δ) (X (.delta 0 : TowerVar 1)) /
        aeval (TowerVar.elim t₀ δ) (1 : MvPolynomial (TowerVar 1) ℂ) = 1 at hv
      simpa using hv
    have ht1 : t₀ = 1 := by
      have h0 := hE 0
      rw [RadicalTower.E_def, he0, hg0] at h0
      simp only [map_sub, map_pow, aeval_X, TowerVar.elim_delta, TowerVar.elim_t, hd1, one_pow]
        at h0
      exact (sub_eq_zero.mp h0).symm
    have hq0 := hq 0
    change aeval (TowerVar.elim t₀ δ) (liftTPoly 1 (Polynomial.X - 1)) ≠ 0 at hq0
    simp [ht1] at hq0
  have hnot_surj : ¬ P.IsSurjective := by
    intro hsurj
    rw [P.isSurjective_iff_XPBar_eq_XP] at hsurj
    exact hnot_XP (hsurj ▸ hmem_XPBar)
  exact ⟨T, P, p₀, q₀, he0, hg0, rfl, rfl, rfl, rfl, rfl, rfl, hp₀_deg, hq₀_deg, hnot_cop, hnf_p,
    hnf_q, ⟨hmem_XPBar, hnot_XP⟩, hnot_surj⟩

end Corollaries

end RadicalParam

/-! ### 4. Radical graphs, Fermat curves, and the unit circle (Remark L420–431,
`\label{rem-fermat}`, `\label{ex-circle}`) -/

namespace RadicalTower

/-- Unnested radical tower `E_i = Δ_i^{e_i} - g_i(t)` for the radical graph curve
`{y_i^{e_i} - g_i(x) = 0}` in `ℂ^{m + 1}` (Remark L420–431). -/
@[expose]
noncomputable def radicalGraphTower {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) : RadicalTower m :=
  RadicalTower.ofUnnested e he g hg

theorem radicalGraphTower_def {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    radicalGraphTower e he g hg = RadicalTower.ofUnnested e he g hg :=
  rfl

/-- The Fermat radicand `a - t^k ∈ ℂ[t]` is nonzero whenever `0 < k`. -/
theorem fermat_radicand_ne_zero {k : ℕ} (hk : 0 < k) (a : ℂ) :
    (Polynomial.C a - Polynomial.X ^ k : Polynomial ℂ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) h0
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hk.ne', Polynomial.coeff_X_pow_self,
    Polynomial.coeff_zero, zero_sub] at hc
  exact one_ne_zero (neg_eq_zero.mp hc)

/-- Radical tower `E₀ = Δ₀^k - (a - t^k)` for the Fermat curve `x^k + y^k = a`
(Remark `\label{rem-fermat}`). -/
@[expose]
noncomputable def fermatTower (k : ℕ) (hk : 0 < k) (a : ℂ) : RadicalTower 1 :=
  radicalGraphTower (fun _ : Fin 1 ↦ k) (fun _ ↦ hk)
    (fun _ ↦ Polynomial.C a - Polynomial.X ^ k) (fun _ ↦ fermat_radicand_ne_zero hk a)

theorem fermatTower_def (k : ℕ) (hk : 0 < k) (a : ℂ) :
    fermatTower k hk a =
      radicalGraphTower (fun _ : Fin 1 ↦ k) (fun _ ↦ hk)
        (fun _ ↦ Polynomial.C a - Polynomial.X ^ k) (fun _ ↦ fermat_radicand_ne_zero hk a) :=
  rfl

/-- Radical tower `E₀ = Δ₀² - (1 - t²)` for the unit circle `x² + y² = 1`
(Example `\label{ex-circle}`). -/
@[expose]
noncomputable def circleTower : RadicalTower 1 :=
  fermatTower 2 (by norm_num) 1

theorem circleTower_def : circleTower = fermatTower 2 (by norm_num) 1 :=
  rfl

end RadicalTower

namespace RadicalParam

open RadicalTower

/-- Radical parametrization `P(t, Δ) = (t, Δ₀, …, Δ_{m-1})` of the curve
`{y_i^{e_i} - g_i(x) = 0}` in `ℂ^{m + 1}` (Remark L420–431). -/
@[expose]
noncomputable def radicalGraphParam {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    RadicalParam (radicalGraphTower e he g hg) (m + 1) :=
  RadicalParam.mk
    (Fin.cons (X (.t : TowerVar m)) fun i : Fin m ↦ X (.delta i))
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)

theorem radicalGraphParam_def {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    radicalGraphParam e he g hg =
      RadicalParam.mk
        (Fin.cons (X (.t : TowerVar m)) fun i : Fin m ↦ X (.delta i))
        (fun _ ↦ 1) (fun _ ↦ one_ne_zero) :=
  rfl

/-- **Remark L420–431**: the radical parametrization `(t, Δ₀, …, Δ_{m-1})` of the curve
`{y_i^{e_i} - g_i(x) = 0}` is surjective by Corollary `\label{cor-3}`. -/
theorem isSurjective_radicalGraphParam {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    (radicalGraphParam e he g hg).IsSurjective := by
  refine (radicalGraphParam e he g hg).isSurjective_of_rational_and_polynomial
    (fun _ ↦ Or.inr rfl) ?_
  refine ⟨0, Polynomial.X, 1, ?_, ?_, ?_⟩
  · rw [radicalGraphParam_def, mk_p, Fin.cons_zero, liftTPoly_X]
  · rw [radicalGraphParam_def, mk_q, map_one]
  · simp

/-- The image `X(P)` of `radicalGraphParam e he g hg` is precisely the affine curve
`{x ∈ ℂ^{m + 1} | ∀ i, x_{i+1}^{e_i} = g_i(x_0)}` (Remark L420–431). -/
theorem radicalGraphParam_XP_eq {m : ℕ} (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    (radicalGraphParam e he g hg).XP =
      {x : Fin (m + 1) → ℂ | ∀ i : Fin m, x i.succ ^ e i = (g i).eval (x 0)} := by
  have hlift_eval (t₀ : ℂ) (δ : Fin m → ℂ) (p : Polynomial ℂ) :
      aeval (TowerVar.elim t₀ δ) (liftTPoly m p) = p.eval t₀ := by
    have hcomp : (aeval (TowerVar.elim t₀ δ)).comp (liftTPoly m) = Polynomial.aeval t₀ := by
      apply Polynomial.algHom_ext
      simp
    simpa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp p
  ext x
  rw [XP_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t₀, δ, hE, -, rfl⟩ i
    have h0 := hE i
    rw [E_def, radicalGraphTower_def, ofUnnested_e, ofUnnested_g, map_sub, map_pow, aeval_X,
      TowerVar.elim_delta, hlift_eval] at h0
    have hx0 : (radicalGraphParam e he g hg).evalAt t₀ δ 0 = t₀ := by
      rw [evalAt_def, radicalGraphParam_def, mk_p, mk_q, Fin.cons_zero, aeval_X, map_one,
        div_one, TowerVar.elim_t]
    have hxs : (radicalGraphParam e he g hg).evalAt t₀ δ i.succ = δ i := by
      rw [evalAt_def, radicalGraphParam_def, mk_p, mk_q, Fin.cons_succ, aeval_X, map_one,
        div_one, TowerVar.elim_delta]
    rw [hx0, hxs]
    exact sub_eq_zero.mp h0
  · intro hx
    refine ⟨x 0, fun i ↦ x i.succ, ?_, ?_, ?_⟩
    · intro i
      rw [E_def, radicalGraphTower_def, ofUnnested_e, ofUnnested_g, map_sub, map_pow, aeval_X,
        TowerVar.elim_delta, hlift_eval, hx i, sub_self]
    · intro j
      rw [radicalGraphParam_def, mk_q, map_one]
      exact one_ne_zero
    · funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · rw [evalAt_def, radicalGraphParam_def, mk_p, mk_q, Fin.cons_zero, aeval_X, map_one,
          div_one, TowerVar.elim_t]
      · rw [evalAt_def, radicalGraphParam_def, mk_p, mk_q, Fin.cons_succ, aeval_X, map_one,
          div_one, TowerVar.elim_delta]

/-- Radical parametrization `P(t, Δ₀) = (t, Δ₀)` of the Fermat curve `x^k + y^k = a`
(Remark `\label{rem-fermat}`). -/
@[expose]
noncomputable def fermatParam (k : ℕ) (hk : 0 < k) (a : ℂ) :
    RadicalParam (fermatTower k hk a) 2 :=
  radicalGraphParam (fun _ : Fin 1 ↦ k) (fun _ ↦ hk)
    (fun _ ↦ Polynomial.C a - Polynomial.X ^ k) (fun _ ↦ fermat_radicand_ne_zero hk a)

theorem fermatParam_def (k : ℕ) (hk : 0 < k) (a : ℂ) :
    fermatParam k hk a =
      radicalGraphParam (fun _ : Fin 1 ↦ k) (fun _ ↦ hk)
        (fun _ ↦ Polynomial.C a - Polynomial.X ^ k) (fun _ ↦ fermat_radicand_ne_zero hk a) :=
  rfl

/-- **Remark `\label{rem-fermat}`**: the radical parametrization `(t, Δ₀)` of the Fermat curve
`x^k + y^k = a` (`k > 0`, `a ∈ ℂ`) is surjective. -/
theorem fermatParam_isSurjective (k : ℕ) (hk : 0 < k) (a : ℂ) :
    (fermatParam k hk a).IsSurjective :=
  isSurjective_radicalGraphParam _ _ _ _

/-- The image `X(P)` of `fermatParam k hk a` is the Fermat curve `{x ∈ ℂ² | x₀^k + x₁^k = a}`
(Remark `\label{rem-fermat}`). -/
theorem fermatParam_XP_eq (k : ℕ) (hk : 0 < k) (a : ℂ) :
    (fermatParam k hk a).XP = {x : Fin 2 → ℂ | x 0 ^ k + x 1 ^ k = a} := by
  change (radicalGraphParam (fun _ : Fin 1 ↦ k) (fun _ ↦ hk)
    (fun _ ↦ Polynomial.C a - Polynomial.X ^ k) (fun _ ↦ fermat_radicand_ne_zero hk a)).XP = _
  rw [radicalGraphParam_XP_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  constructor
  · intro h
    have h0 := h 0
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [h1] at h0
    linear_combination h0
  · intro h i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [h1]
    linear_combination h

/-- Radical parametrization `P(t, Δ₀) = (t, Δ₀)` of the unit circle `x² + y² = 1` over
`Δ₀² = 1 - t²` (Example `\label{ex-circle}`). -/
@[expose]
noncomputable def circleParam : RadicalParam circleTower 2 :=
  fermatParam 2 (by norm_num) 1

theorem circleParam_def : circleParam = fermatParam 2 (by norm_num) 1 :=
  rfl

/-- **Example `\label{ex-circle}`**: the image `X(P)` of `(t, Δ)` over `Δ² = 1 - t²` is the
complex unit circle `{x ∈ ℂ² | x₀² + x₁² = 1}`. -/
theorem circleParam_XP_eq :
    circleParam.XP = {x : Fin 2 → ℂ | x 0 ^ 2 + x 1 ^ 2 = 1} :=
  fermatParam_XP_eq 2 (by norm_num) 1

/-- **Example `\label{ex-circle}`**: the radical parametrization `(t, Δ)` of the unit circle is
surjective. -/
theorem circleParam_isSurjective : circleParam.IsSurjective :=
  fermatParam_isSurjective 2 (by norm_num) 1

/-- **Example `\label{ex-circle}`**: the Zariski closure `\overline{X(P)}` of `(t, Δ)` over
`Δ² = 1 - t²` is the complex unit circle `{x ∈ ℂ² | x₀² + x₁² = 1}`. -/
theorem circleParam_XPBar_eq :
    circleParam.XPBar = {x : Fin 2 → ℂ | x 0 ^ 2 + x 1 ^ 2 = 1} := by
  rw [(circleParam.isSurjective_iff_XPBar_eq_XP).mp circleParam_isSurjective, circleParam_XP_eq]

end RadicalParam

end

end Papers.arxiv_2303_00368
