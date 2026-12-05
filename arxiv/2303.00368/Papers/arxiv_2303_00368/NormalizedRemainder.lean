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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_00368.NormalForm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.RingTheory.Nullstellensatz

/-!
# Normalized Remainder Modulo Radical Towers and Guiltiness

This module constructs the recursive normalized remainder operator `R(f) ∈ ℂ[t]` attached to a
radical tower `T : RadicalTower m`, proves its variable-elimination, algebraic, degree, and
vanishing properties, introduces guiltiness (`IsGuilty`), and proves the coprimality criterion
for the indetermination ideals `Iᵢ(P)` (`main.tex`, Section 3):

- **Primitive roots of unity**: `rootOfUnity e = exp(2πi / e)` with exact order `e` for `0 < e`
  (`rootOfUnity_pow_eq_one_iff`).
- **Variable conjugation and conjugate product** (`\label{eq:Fk}`): `RadicalTower.conjVar` scales
  `Δ_k` by `rootOfUnity (T.e k) ^ j` while fixing all other variables, and `RadicalTower.conjProd`
  takes `∏_{j=1}^{e_k} conjVar k j f`, yielding invariance under `conjVar k 1` and divisibility
  `T.e k ∣ d (.delta k)` on every monomial in the support.
- **Single-variable remainder modulo `E_k`** (`\label{eq:fk}`): `RadicalTower.remStep` reduces
  modulo the monic univariate polynomial `T.E k = Δ_k^{e_k} - g_k` over the remaining variables,
  satisfies the explicit substitution formula when `e_k` divides all `Δ_k`-exponents, preserves
  independence of higher variables `Δ_j` (`k < j`), and never increases `towerDeg`.
- **Recursive normalized remainder `R(f)`** (`\label{def:Rf}`, `\label{lema:unavariablemenos}`):
  `RadicalTower.normRemStage` eliminates `Δ_{m-1}, …, Δ_0` in descending order, producing
  `RadicalTower.normRem f ∈ ℂ[t]`.
- **Degree bound and guiltiness** (L331, `\label{def:guilty}`, `\label{rem-rat-guilty}`):
  `towerDeg (liftTPoly m (T.normRem f)) ≤ T.eProd * towerDeg f` for `f ≠ 0`, `IsGuilty f` captures
  strict degree drop, no polynomial in `ℂ[t]` is guilty, and non-guilty nonzero polynomials achieve
  exact degree equality at every intermediate stage.
- **Vanishing and coprimality criterion** (Proposition L645–651, Corollary L654–656): vanishing of
  `f` and all `T.E i` at `(t₀, δ)` forces `(T.normRem f).eval t₀ = 0`; consequently, coprimality of
  `T.normRem (P.q i)` and `T.normRem (P.p i)` forces `P.indetIdeal i = ⊤` via the Weak
  Nullstellensatz.

## Main declarations

* `Papers.«arxiv-2303.00368».rootOfUnity`, `Papers.«arxiv-2303.00368».rootOfUnity_pow_eq_one_iff`.
* `Papers.«arxiv-2303.00368».RadicalTower.conjVar`,
  `Papers.«arxiv-2303.00368».RadicalTower.conjProd`,
  `Papers.«arxiv-2303.00368».RadicalTower.conjProd_eq_prod_fin`,
  `Papers.«arxiv-2303.00368».RadicalTower.conjVar_one_conjProd`,
  `Papers.«arxiv-2303.00368».RadicalTower.dvd_of_mem_support_conjProd`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_conjProd`,
  `Papers.«arxiv-2303.00368».RadicalTower.topComp_conjProd`.
* `Papers.«arxiv-2303.00368».RadicalTower.isolateDeltaEquiv`,
  `Papers.«arxiv-2303.00368».RadicalTower.remStep`,
  `Papers.«arxiv-2303.00368».RadicalTower.remStep_eq_subst_of_dvd`,
  `Papers.«arxiv-2303.00368».RadicalTower.degreeOf_remStep_eq_zero_of_dvd`,
  `Papers.«arxiv-2303.00368».RadicalTower.remStep_mul_of_dvd`,
  `Papers.«arxiv-2303.00368».RadicalTower.degreeOf_remStep_eq_zero_of_lt`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_remStep_le`.
* `Papers.«arxiv-2303.00368».RadicalTower.tailEProd`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRemStage`,
  `Papers.«arxiv-2303.00368».RadicalTower.degreeOf_normRemStage_eq_zero`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRem`,
  `Papers.«arxiv-2303.00368».RadicalTower.liftTPoly_normRem`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRem_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.normRem_liftTPoly_ne_self_counterexample`.
* `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_normRemStage_le`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_normRem_le`,
  `Papers.«arxiv-2303.00368».RadicalTower.IsGuilty`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isGuilty_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_normRemStage_eq_of_not_isGuilty`.
* `Papers.«arxiv-2303.00368».RadicalTower.eval_normRem_eq_zero_of_aeval_eq_zero`,
  `Papers.«arxiv-2303.00368».RadicalParam.indetIdeal_eq_top_of_isCoprime_normRem`.

## Source correspondence

* Section 3 (`\label{sec-suff}`): Definition `\label{def:Rf}` (`rootOfUnity`, `conjVar`,
  `conjProd`, `remStep`, `normRemStage`, `normRem`), Lemma `\label{lema:unavariablemenos}`
  (`degreeOf_normRemStage_eq_zero`), degree bound L331 (`towerDeg_normRem_le`), Definition
  `\label{def:guilty}` (`IsGuilty`), Remark `\label{rem-rat-guilty}` (`not_isGuilty_liftTPoly`),
  Proposition L645–651 (`eval_normRem_eq_zero_of_aeval_eq_zero`), Corollary L654–656
  (`indetIdeal_eq_top_of_isCoprime_normRem`).
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

/-! ### 1. Primitive roots of unity (`\label{def:Rf}`) -/

/-- The canonical primitive `e`-th root of unity `\exp(2 \pi \mathrm{i} / e)` (`\label{def:Rf}`).
-/
@[expose]
noncomputable def rootOfUnity (e : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))

theorem rootOfUnity_def (e : ℕ) :
    rootOfUnity e = Complex.exp (2 * Real.pi * Complex.I / (e : ℂ)) :=
  rfl

@[simp]
theorem rootOfUnity_ne_zero (e : ℕ) : rootOfUnity e ≠ 0 :=
  Complex.exp_ne_zero _

/-- Raising `rootOfUnity e` to the `e`-th power equals `1` whenever `e ≠ 0`. -/
theorem rootOfUnity_pow_self {e : ℕ} (he : e ≠ 0) : rootOfUnity e ^ e = 1 := by
  rw [rootOfUnity_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he), Complex.exp_two_pi_mul_I]

/-- For `0 < e`, `rootOfUnity e ^ h = 1` if and only if `e ∣ h`. -/
theorem rootOfUnity_pow_eq_one_iff {e : ℕ} (he : 0 < e) (h : ℕ) :
    rootOfUnity e ^ h = 1 ↔ e ∣ h := by
  rw [rootOfUnity_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  constructor
  · rintro ⟨n, hn⟩
    have hmul : ((h : ℂ) / (e : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div, mul_comm, mul_left_comm] using hn
    have hdiv : (h : ℂ) / (e : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hmul
    have heqC : (h : ℂ) = (n : ℂ) * (e : ℂ) := (div_eq_iff heC).mp hdiv
    have heqZ : (h : ℤ) = n * (e : ℤ) := by
      exact_mod_cast heqC
    exact Int.ofNat_dvd.mp ⟨n, by linarith⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    rw [hq]
    push_cast
    field_simp [heC]

/-- For `0 < e`, if `e` does not divide `h` then `rootOfUnity e ^ h ≠ 1`. -/
theorem rootOfUnity_pow_ne_one_of_not_dvd {e : ℕ} (he : 0 < e) {h : ℕ} (hdvd : ¬ e ∣ h) :
    rootOfUnity e ^ h ≠ 1 :=
  (rootOfUnity_pow_eq_one_iff he h).not.mpr hdvd

namespace RadicalTower

/-! ### 2. Variable conjugation and conjugate product (`\label{eq:Fk}`) -/

section Conj

variable {m : ℕ} (T : RadicalTower m)

/-- Conjugation automorphism on `ℂ[t, Δ]` multiplying `Δ_k` by `rootOfUnity (T.e k) ^ j` and
fixing all other variables (`\label{eq:Fk}`). -/
@[expose]
noncomputable def conjVar (k : Fin m) (j : ℕ) :
    MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] MvPolynomial (TowerVar m) ℂ :=
  scaleVars fun v ↦ if v = .delta k then rootOfUnity (T.e k) ^ j else 1

theorem conjVar_def (k : Fin m) (j : ℕ) :
    T.conjVar k j = scaleVars fun v ↦ if v = .delta k then rootOfUnity (T.e k) ^ j else 1 :=
  rfl

private lemma conjVar_scale_ne_zero (k : Fin m) (j : ℕ) (v : TowerVar m) :
    (if v = .delta k then rootOfUnity (T.e k) ^ j else 1) ≠ 0 := by
  split_ifs
  · exact pow_ne_zero _ (rootOfUnity_ne_zero _)
  · exact one_ne_zero

theorem conjVar_C (k : Fin m) (j : ℕ) (c : ℂ) : T.conjVar k j (C c) = C c := by
  rw [conjVar_def, scaleVars_C]

@[simp]
theorem conjVar_X_t (k : Fin m) (j : ℕ) :
    T.conjVar k j (X (.t : TowerVar m)) = X (.t : TowerVar m) := by
  rw [conjVar_def, scaleVars_X]
  simp

@[simp]
theorem conjVar_X_delta_self (k : Fin m) (j : ℕ) :
    T.conjVar k j (X (.delta k : TowerVar m)) =
      C (rootOfUnity (T.e k) ^ j) * X (.delta k : TowerVar m) := by
  rw [conjVar_def, scaleVars_X]
  simp

theorem conjVar_X_delta_of_ne (k : Fin m) (j : ℕ) {i : Fin m} (hik : i ≠ k) :
    T.conjVar k j (X (.delta i : TowerVar m)) = X (.delta i : TowerVar m) := by
  rw [conjVar_def, scaleVars_X]
  have hne : (TowerVar.delta i : TowerVar m) ≠ .delta k := fun h ↦ hik (TowerVar.delta.inj h)
  simp [hne]

@[simp]
theorem conjVar_liftTPoly (k : Fin m) (j : ℕ) (p : Polynomial ℂ) :
    T.conjVar k j (liftTPoly m p) = liftTPoly m p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X,
      map_mul, map_pow, T.conjVar_C, T.conjVar_X_t]

@[simp]
theorem conjVar_zero_index (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k 0 f = f := by
  have hcomp : T.conjVar k 0 = AlgHom.id ℂ (MvPolynomial (TowerVar m) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | t => simp
    | delta i =>
      by_cases hik : i = k
      · subst hik; simp
      · simp [T.conjVar_X_delta_of_ne k 0 hik]
  exact AlgHom.congr_fun hcomp f

theorem conjVar_comp (k : Fin m) (j₁ j₂ : ℕ) :
    (T.conjVar k j₁).comp (T.conjVar k j₂) = T.conjVar k (j₁ + j₂) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | t => simp
  | delta i =>
    by_cases hik : i = k
    · subst hik
      simp only [AlgHom.comp_apply, T.conjVar_X_delta_self, map_mul, T.conjVar_C]
      rw [← mul_assoc, ← map_mul, ← pow_add, add_comm]
    · simp [T.conjVar_X_delta_of_ne k _ hik]

theorem conjVar_conjVar (k : Fin m) (j₁ j₂ : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k j₁ (T.conjVar k j₂ f) = T.conjVar k (j₁ + j₂) f :=
  AlgHom.congr_fun (T.conjVar_comp k j₁ j₂) f

theorem conjVar_add_e (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k (j + T.e k) f = T.conjVar k j f := by
  have hcomp : T.conjVar k (j + T.e k) = T.conjVar k j := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | t => simp
    | delta i =>
      by_cases hik : i = k
      · subst hik
        rw [T.conjVar_X_delta_self, T.conjVar_X_delta_self, pow_add,
          rootOfUnity_pow_self (T.e_pos i).ne', mul_one]
      · rw [T.conjVar_X_delta_of_ne k _ hik, T.conjVar_X_delta_of_ne k _ hik]
  exact AlgHom.congr_fun hcomp f

@[simp]
theorem conjVar_e (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k (T.e k) f = f := by
  simpa using T.conjVar_add_e k 0 f

theorem coeff_conjVar (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ)
    (d : TowerVar m →₀ ℕ) :
    (T.conjVar k j f).coeff d = f.coeff d * (rootOfUnity (T.e k) ^ j) ^ d (.delta k) := by
  rw [conjVar_def, coeff_scaleVars]
  congr 1
  by_cases hmem : (.delta k : TowerVar m) ∈ d.support
  · rw [Finset.prod_eq_single (.delta k)]
    · simp
    · intro v _ hv
      simp [hv]
    · intro hnt
      exact absurd hmem hnt
  · rw [Finsupp.notMem_support_iff.mp hmem, pow_zero]
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hne : v ≠ .delta k := fun heq ↦ hmem (heq ▸ hv)
    simp [hne]

theorem support_conjVar (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    (T.conjVar k j f).support = f.support :=
  support_scaleVars_of_ne_zero (T.conjVar_scale_ne_zero k j) f

theorem conjVar_eq_zero_iff (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k j f = 0 ↔ f = 0 := by
  rw [← support_eq_empty, T.support_conjVar, support_eq_empty]

theorem degreeOf_conjVar (k : Fin m) (j : ℕ) (v : TowerVar m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    (T.conjVar k j f).degreeOf v = f.degreeOf v := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, T.support_conjVar]

@[simp]
theorem towerDeg_conjVar (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.towerDeg (T.conjVar k j f) = T.towerDeg f :=
  T.towerDeg_scaleVars (T.conjVar_scale_ne_zero k j) f

@[simp]
theorem topComp_conjVar (k : Fin m) (j : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.topComp (T.conjVar k j f) = T.conjVar k j (T.topComp f) :=
  T.topComp_scaleVars (T.conjVar_scale_ne_zero k j) f

/-- Conjugate product `F_k = ∏_{j=1}^{e_k} conjVar k j f` (`\label{eq:Fk}`). -/
@[expose]
noncomputable def conjProd (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  ∏ j ∈ Finset.Icc 1 (T.e k), T.conjVar k j f

theorem conjProd_def (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjProd k f = ∏ j ∈ Finset.Icc 1 (T.e k), T.conjVar k j f :=
  rfl

/-- Reindexing the conjugate product over `Fin (T.e k)` (identifying `0` with `T.e k`). -/
theorem conjProd_eq_prod_fin (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjProd k f = ∏ j : Fin (T.e k), T.conjVar k j.1 f := by
  rw [conjProd_def]
  symm
  refine Finset.prod_bij (fun (j : Fin (T.e k)) _ ↦ if j.1 = 0 then T.e k else j.1) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Icc]
    split_ifs with h0
    · exact ⟨T.e_pos k, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, j.2.le⟩
  · intro j₁ _ j₂ _ heq
    ext
    split_ifs at heq with h1 h2 h2
    · rw [h1, h2]
    · exact absurd heq (Nat.ne_of_gt j₂.2)
    · exact absurd heq (Nat.ne_of_lt j₁.2)
    · exact heq
  · intro b hb
    rw [Finset.mem_Icc] at hb
    by_cases hbe : b = T.e k
    · refine ⟨⟨0, T.e_pos k⟩, Finset.mem_univ _, ?_⟩
      simp [hbe]
    · have hlt : b < T.e k := lt_of_le_of_ne hb.2 hbe
      refine ⟨⟨b, hlt⟩, Finset.mem_univ _, ?_⟩
      have hb0 : b ≠ 0 := Nat.ne_of_gt hb.1
      simp [hb0]
  · intro j _
    split_ifs with h0
    · rw [h0, T.conjVar_zero_index, T.conjVar_e]
    · rfl

/-- The conjugate product `conjProd k f` is invariant under `conjVar k 1` (L298). -/
theorem conjVar_one_conjProd (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k 1 (T.conjProd k f) = T.conjProd k f := by
  rw [conjProd_def, map_prod]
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
    rw [T.conjVar_conjVar]
    split_ifs with hje
    · rw [hje, T.conjVar_add_e]
    · rw [add_comm]

/-- Every monomial in `conjProd k f` has `Δ_k`-exponent divisible by `T.e k` (L300). -/
theorem dvd_of_mem_support_conjProd (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    ∀ d ∈ (T.conjProd k f).support, T.e k ∣ d (.delta k) := by
  intro d hd
  have hcoeff : (T.conjProd k f).coeff d ≠ 0 := mem_support_iff.mp hd
  have hinv := congrArg (fun p : MvPolynomial (TowerVar m) ℂ ↦ p.coeff d)
    (T.conjVar_one_conjProd k f)
  rw [T.coeff_conjVar, pow_one] at hinv
  have hpow : rootOfUnity (T.e k) ^ d (.delta k) = 1 :=
    mul_left_cancel₀ hcoeff (by simpa using hinv)
  exact (rootOfUnity_pow_eq_one_iff (T.e_pos k) (d (.delta k))).mp hpow

theorem conjProd_mul (k : Fin m) (f h : MvPolynomial (TowerVar m) ℂ) :
    T.conjProd k (f * h) = T.conjProd k f * T.conjProd k h := by
  simp only [conjProd_def, map_mul, Finset.prod_mul_distrib]

@[simp]
theorem conjProd_zero (k : Fin m) : T.conjProd k 0 = 0 := by
  rw [conjProd_def]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨T.e_pos k, le_rfl⟩) (map_zero _)

@[simp]
theorem conjProd_one (k : Fin m) : T.conjProd k 1 = 1 := by
  simp [conjProd_def]

@[simp]
theorem conjProd_C (k : Fin m) (c : ℂ) : T.conjProd k (C c) = C c ^ T.e k := by
  rw [conjProd_def]
  simp [T.conjVar_C, Nat.card_Icc]

@[simp]
theorem conjProd_liftTPoly (k : Fin m) (p : Polynomial ℂ) :
    T.conjProd k (liftTPoly m p) = liftTPoly m p ^ T.e k := by
  rw [conjProd_def]
  simp [T.conjVar_liftTPoly, Nat.card_Icc]

theorem conjProd_eq_zero_iff (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjProd k f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    rw [conjProd_def, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact (T.conjVar_eq_zero_iff k j f).mp hj
  · rintro rfl
    exact T.conjProd_zero k

theorem dvd_conjProd (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    f ∣ T.conjProd k f := by
  rw [conjProd_def]
  have hmem : T.e k ∈ Finset.Icc 1 (T.e k) := Finset.mem_Icc.mpr ⟨T.e_pos k, le_rfl⟩
  simpa [T.conjVar_e] using Finset.dvd_prod_of_mem (fun j ↦ T.conjVar k j f) hmem

theorem degreeOf_conjProd_eq_zero_of_eq_zero (k : Fin m) {v : TowerVar m}
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f.degreeOf v = 0) :
    (T.conjProd k f).degreeOf v = 0 := by
  rw [conjProd_def]
  refine Nat.eq_zero_of_le_zero ((degreeOf_prod_le v _ _).trans ?_)
  have h0 : ∑ j ∈ Finset.Icc 1 (T.e k), (T.conjVar k j f).degreeOf v = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [T.degreeOf_conjVar, hf]
  exact h0.le

/-- Weighted degree multiplies by `e_k` under the `k`-th conjugate product (L331). -/
theorem towerDeg_conjProd (k : Fin m) {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) :
    T.towerDeg (T.conjProd k f) = (T.e k : ℝ) * T.towerDeg f := by
  rw [conjProd_def, T.towerDeg_prod _ _ (fun j _ ↦ (T.conjVar_eq_zero_iff k j f).not.mpr hf)]
  simp [T.towerDeg_conjVar]

/-- Taking the top homogeneous component commutes with the conjugate product. -/
theorem topComp_conjProd (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.topComp (T.conjProd k f) = T.conjProd k (T.topComp f) := by
  rw [conjProd_def, conjProd_def, T.topComp_prod]
  refine Finset.prod_congr rfl fun j _ ↦ T.topComp_conjVar k j f

end Conj

/-! ### 3. Single-variable remainder modulo `E_k` (`\label{eq:fk}`) -/

section IsolateDelta

variable {m : ℕ}

/-- Algebra isomorphism `ℂ[t, Δ] ≃ₐ[ℂ] (ℂ[TowerVar m \ {Δ_k}])[Δ_k]` isolating the single variable
`Δ_k` as the univariate indeterminate. -/
@[expose]
noncomputable def isolateDeltaEquiv (m : ℕ) (k : Fin m) :
    MvPolynomial (TowerVar m) ℂ ≃ₐ[ℂ]
      Polynomial (MvPolynomial {v : TowerVar m // v ≠ .delta k} ℂ) :=
  (renameEquiv ℂ (Equiv.optionSubtypeNe (.delta k : TowerVar m)).symm).trans
    (optionEquivLeft ℂ {v : TowerVar m // v ≠ .delta k})

theorem isolateDeltaEquiv_def (m : ℕ) (k : Fin m) :
    isolateDeltaEquiv m k =
      (renameEquiv ℂ (Equiv.optionSubtypeNe (.delta k : TowerVar m)).symm).trans
        (optionEquivLeft ℂ {v : TowerVar m // v ≠ .delta k}) :=
  rfl

@[simp]
theorem isolateDeltaEquiv_C (k : Fin m) (c : ℂ) :
    isolateDeltaEquiv m k (C c) = Polynomial.C (C c) := by
  simp [isolateDeltaEquiv_def]

@[simp]
theorem isolateDeltaEquiv_X_delta_self (k : Fin m) :
    isolateDeltaEquiv m k (X (.delta k : TowerVar m)) = Polynomial.X := by
  simp [isolateDeltaEquiv_def]

theorem isolateDeltaEquiv_X_of_ne (k : Fin m) {v : TowerVar m} (hv : v ≠ .delta k) :
    isolateDeltaEquiv m k (X v) = Polynomial.C (X ⟨v, hv⟩) := by
  rw [isolateDeltaEquiv_def, AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
    Equiv.optionSubtypeNe_symm_of_ne hv, optionEquivLeft_X_some]

@[simp]
theorem isolateDeltaEquiv_symm_X (k : Fin m) :
    (isolateDeltaEquiv m k).symm Polynomial.X = X (.delta k : TowerVar m) := by
  apply (isolateDeltaEquiv m k).injective
  simp

theorem isolateDeltaEquiv_symm_C (k : Fin m)
    (q : MvPolynomial {v : TowerVar m // v ≠ .delta k} ℂ) :
    (isolateDeltaEquiv m k).symm (Polynomial.C q) = rename Subtype.val q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    apply (isolateDeltaEquiv m k).injective
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, rename_X]
    congr 1
    apply (isolateDeltaEquiv m k).injective
    rw [AlgEquiv.apply_symm_apply, isolateDeltaEquiv_X_of_ne k v.2]

theorem support_isolateDeltaEquiv (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    (isolateDeltaEquiv m k f).support = f.support.image fun d ↦ d (.delta k) := by
  let e := (Equiv.optionSubtypeNe (.delta k : TowerVar m)).symm
  rw [isolateDeltaEquiv_def, AlgEquiv.trans_apply, support_optionEquivLeft, renameEquiv_apply,
    support_rename_of_injective e.injective, Finset.image_image]
  refine Finset.image_congr fun d _ ↦ ?_
  change (Finsupp.mapDomain e d) none = d (.delta k)
  rw [← Equiv.optionSubtypeNe_symm_self (.delta k : TowerVar m)]
  exact Finsupp.mapDomain_apply_of_injective e.injective d (.delta k)

theorem natDegree_isolateDeltaEquiv_eq_degreeOf (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    (isolateDeltaEquiv m k f).natDegree = f.degreeOf (.delta k) := by
  by_cases hf : f = 0
  · simp [hf]
  have hne : isolateDeltaEquiv m k f ≠ 0 :=
    mt (map_eq_zero_iff _ (isolateDeltaEquiv m k).injective).mp hf
  refine le_antisymm ?_ (degreeOf_le_iff.mpr fun d hd ↦ ?_)
  · have hmem : (isolateDeltaEquiv m k f).natDegree ∈ (isolateDeltaEquiv m k f).support :=
      Polynomial.natDegree_mem_support_of_ne_zero hne
    rw [support_isolateDeltaEquiv, Finset.mem_image] at hmem
    obtain ⟨d, hd, hdk⟩ := hmem
    rw [← hdk]
    exact le_degreeOf_of_mem_support (.delta k) hd
  · have hmem : d (.delta k) ∈ (isolateDeltaEquiv m k f).support := by
      rw [support_isolateDeltaEquiv]
      exact Finset.mem_image_of_mem _ hd
    exact Polynomial.le_natDegree_of_mem_supp _ hmem

theorem degree_isolateDeltaEquiv_lt_iff (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ)
    {n : ℕ} (hn : 0 < n) :
    (isolateDeltaEquiv m k f).degree < (n : WithBot ℕ) ↔ f.degreeOf (.delta k) < n := by
  by_cases hf : f = 0
  · subst hf
    simp [hn]
  have hne : isolateDeltaEquiv m k f ≠ 0 :=
    mt (map_eq_zero_iff _ (isolateDeltaEquiv m k).injective).mp hf
  rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt,
    natDegree_isolateDeltaEquiv_eq_degreeOf]

theorem isolateDeltaEquiv_eq_C_of_degreeOf_eq_zero (k : Fin m)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f.degreeOf (.delta k) = 0) :
    isolateDeltaEquiv m k f = Polynomial.C ((isolateDeltaEquiv m k f).coeff 0) := by
  refine Polynomial.eq_C_of_natDegree_eq_zero ?_
  rw [natDegree_isolateDeltaEquiv_eq_degreeOf, hf]

end IsolateDelta

section RemStep

variable {m : ℕ} (T : RadicalTower m)

theorem isolateDeltaEquiv_E (k : Fin m) :
    isolateDeltaEquiv m k (T.E k) =
      Polynomial.X ^ T.e k - Polynomial.C ((isolateDeltaEquiv m k (T.g k)).coeff 0) := by
  rw [E_def, map_sub, map_pow, isolateDeltaEquiv_X_delta_self]
  congr 1
  exact isolateDeltaEquiv_eq_C_of_degreeOf_eq_zero k (T.g_vars k k le_rfl)

theorem monic_isolateDeltaEquiv_E (k : Fin m) :
    (isolateDeltaEquiv m k (T.E k)).Monic := by
  rw [T.isolateDeltaEquiv_E k]
  exact Polynomial.monic_X_pow_sub_C _ (T.e_pos k).ne'

theorem degree_isolateDeltaEquiv_E (k : Fin m) :
    (isolateDeltaEquiv m k (T.E k)).degree = (T.e k : WithBot ℕ) := by
  rw [T.isolateDeltaEquiv_E k]
  exact Polynomial.degree_X_pow_sub_C (T.e_pos k) _

/-- Single-variable remainder `\mathrm{rem}(f, E_k)` of `f ∈ ℂ[t, Δ]` modulo the monic defining
polynomial `T.E k = Δ_k^{e_k} - g_k` viewed as a univariate polynomial in `Δ_k`
(`\label{eq:fk}`). -/
@[expose]
noncomputable def remStep (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  (isolateDeltaEquiv m k).symm
    (Polynomial.modByMonic (isolateDeltaEquiv m k f) (isolateDeltaEquiv m k (T.E k)))

theorem remStep_def (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.remStep k f =
      (isolateDeltaEquiv m k).symm
        (Polynomial.modByMonic (isolateDeltaEquiv m k f) (isolateDeltaEquiv m k (T.E k))) :=
  rfl

/-- `f - T.remStep k f` is a multiple of `T.E k`. -/
theorem sub_remStep_mem_span_E (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    f - T.remStep k f ∈ Ideal.span {T.E k} := by
  rw [Ideal.mem_span_singleton]
  refine ⟨(isolateDeltaEquiv m k).symm
    (Polynomial.divByMonic (isolateDeltaEquiv m k f) (isolateDeltaEquiv m k (T.E k))), ?_⟩
  apply (isolateDeltaEquiv m k).injective
  rw [map_sub, map_mul, remStep_def, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have h := Polynomial.modByMonic_add_div (isolateDeltaEquiv m k f) (isolateDeltaEquiv m k (T.E k))
  exact sub_eq_of_eq_add' h.symm

theorem sub_remStep_mem_ideal (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    f - T.remStep k f ∈ T.ideal :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (T.E_mem_ideal k))
    (T.sub_remStep_mem_span_E k f)

@[simp]
theorem degreeOf_remStep_lt (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    (T.remStep k f).degreeOf (.delta k) < T.e k := by
  rw [← degree_isolateDeltaEquiv_lt_iff k (T.remStep k f) (T.e_pos k), remStep_def,
    AlgEquiv.apply_symm_apply, ← T.degree_isolateDeltaEquiv_E k]
  exact Polynomial.degree_modByMonic_lt _ (T.monic_isolateDeltaEquiv_E k)

/-- Uniqueness characterization of `T.remStep k f`: it is the unique polynomial congruent to `f`
modulo `Ideal.span {T.E k}` whose `Δ_k`-degree is strictly less than `T.e k`. -/
theorem remStep_eq_iff (k : Fin m) {f r : MvPolynomial (TowerVar m) ℂ} :
    T.remStep k f = r ↔ r.degreeOf (.delta k) < T.e k ∧ f - r ∈ Ideal.span {T.E k} := by
  constructor
  · rintro rfl
    exact ⟨T.degreeOf_remStep_lt k f, T.sub_remStep_mem_span_E k f⟩
  · rintro ⟨hdeg, hmem⟩
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hsum : isolateDeltaEquiv m k r +
        isolateDeltaEquiv m k (T.E k) * isolateDeltaEquiv m k q =
        isolateDeltaEquiv m k f := by
      rw [← map_mul, ← map_add, ← hq, add_sub_cancel]
    have hlt : (isolateDeltaEquiv m k r).degree < (isolateDeltaEquiv m k (T.E k)).degree := by
      rw [T.degree_isolateDeltaEquiv_E k, degree_isolateDeltaEquiv_lt_iff k r (T.e_pos k)]
      exact hdeg
    have hmod := (Polynomial.div_modByMonic_unique (isolateDeltaEquiv m k q)
      (isolateDeltaEquiv m k r) (T.monic_isolateDeltaEquiv_E k) ⟨hsum, hlt⟩).2
    rw [remStep_def, hmod, AlgEquiv.symm_apply_apply]

theorem remStep_eq_remStep_of_sub_mem (k : Fin m) {f h : MvPolynomial (TowerVar m) ℂ}
    (hfh : f - h ∈ Ideal.span {T.E k}) : T.remStep k f = T.remStep k h := by
  refine (T.remStep_eq_iff k).mpr ⟨T.degreeOf_remStep_lt k h, ?_⟩
  have hsplit : f - T.remStep k h = (f - h) + (h - T.remStep k h) := by ring
  rw [hsplit]
  exact Ideal.add_mem _ hfh (T.sub_remStep_mem_span_E k h)

theorem remStep_eq_self_of_degreeOf_lt (k : Fin m) {f : MvPolynomial (TowerVar m) ℂ}
    (hf : f.degreeOf (.delta k) < T.e k) : T.remStep k f = f :=
  (T.remStep_eq_iff k).mpr ⟨hf, by simp⟩

theorem remStep_add (k : Fin m) (f h : MvPolynomial (TowerVar m) ℂ) :
    T.remStep k (f + h) = T.remStep k f + T.remStep k h := by
  refine (T.remStep_eq_iff k).mpr ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (degreeOf_add_le _ _ _)
      (max_lt (T.degreeOf_remStep_lt k f) (T.degreeOf_remStep_lt k h))
  · have hsplit : (f + h) - (T.remStep k f + T.remStep k h) =
        (f - T.remStep k f) + (h - T.remStep k h) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ (T.sub_remStep_mem_span_E k f) (T.sub_remStep_mem_span_E k h)

theorem remStep_C_mul (k : Fin m) (c : ℂ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.remStep k (C c * f) = C c * T.remStep k f := by
  refine (T.remStep_eq_iff k).mpr ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add]
    exact T.degreeOf_remStep_lt k f
  · rw [← mul_sub]
    exact Ideal.mul_mem_left _ (C c) (T.sub_remStep_mem_span_E k f)

@[simp]
theorem remStep_zero (k : Fin m) : T.remStep k 0 = 0 :=
  T.remStep_eq_self_of_degreeOf_lt k (by simpa using T.e_pos k)

@[simp]
theorem remStep_one (k : Fin m) : T.remStep k 1 = 1 :=
  T.remStep_eq_self_of_degreeOf_lt k (by simpa using T.e_pos k)

@[simp]
theorem remStep_C (k : Fin m) (c : ℂ) : T.remStep k (C c) = C c :=
  T.remStep_eq_self_of_degreeOf_lt k (by rw [degreeOf_C]; exact T.e_pos k)

@[simp]
theorem remStep_liftTPoly (k : Fin m) (p : Polynomial ℂ) :
    T.remStep k (liftTPoly m p) = liftTPoly m p :=
  T.remStep_eq_self_of_degreeOf_lt k (by rw [degreeOf_delta_liftTPoly]; exact T.e_pos k)

private lemma erase_add_single_self (d : TowerVar m →₀ ℕ) (v : TowerVar m) :
    d.erase v + Finsupp.single v (d v) = d := by
  ext w
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw]

private lemma degreeOf_sum_eq_zero {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (TowerVar m) ℂ) (v : TowerVar m)
    (hg : ∀ x ∈ s, (g x).degreeOf v = 0) :
    (∑ x ∈ s, g x).degreeOf v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans ?_)
    rw [hg a (Finset.mem_insert_self a s),
      ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)]
    simp

private lemma degreeOf_monomial_le (d : TowerVar m →₀ ℕ) (c : ℂ) (v : TowerVar m) :
    (monomial d c : MvPolynomial (TowerVar m) ℂ).degreeOf v ≤ d v := by
  refine degreeOf_le_iff.mpr fun e he ↦ ?_
  have hed : e = d := by
    rw [mem_support_iff, coeff_monomial] at he
    by_contra hne
    exact he (ite_eq_right (Ne.symm hne))
  rw [hed]

private lemma degreeOf_monomial_erase_self (d : TowerVar m →₀ ℕ) (c : ℂ) (v : TowerVar m) :
    (monomial (d.erase v) c : MvPolynomial (TowerVar m) ℂ).degreeOf v = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_monomial_le (d.erase v) c v).trans (by simp))

/-- Explicit substitution formula (L306): when `T.e k` divides the `Δ_k`-exponent of every
monomial in `f`, `T.remStep k f` substitutes `Δ_k^{e_k} ↦ T.g k` termwise. -/
theorem remStep_eq_subst_of_dvd (k : Fin m) {f : MvPolynomial (TowerVar m) ℂ}
    (hdvd : ∀ d ∈ f.support, T.e k ∣ d (.delta k)) :
    T.remStep k f =
      ∑ d ∈ f.support,
        monomial (d.erase (.delta k)) (f.coeff d) * (T.g k) ^ (d (.delta k) / T.e k) := by
  set r := ∑ d ∈ f.support,
    monomial (d.erase (.delta k)) (f.coeff d) * (T.g k) ^ (d (.delta k) / T.e k)
  have hr_deg0 : r.degreeOf (.delta k) = 0 := by
    refine degreeOf_sum_eq_zero _ _ (.delta k) fun d _ ↦ ?_
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
    have h2 : ((T.g k) ^ (d (.delta k) / T.e k)).degreeOf (.delta k) = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans
        (by rw [T.g_vars k k le_rfl, mul_zero]))
    rw [degreeOf_monomial_erase_self, h2]
  refine (T.remStep_eq_iff k).mpr ⟨by rw [hr_deg0]; exact T.e_pos k, ?_⟩
  have hdiff : f - r = ∑ d ∈ f.support,
      monomial (d.erase (.delta k)) (f.coeff d) *
        ((X (.delta k : TowerVar m) ^ T.e k) ^ (d (.delta k) / T.e k) -
          (T.g k) ^ (d (.delta k) / T.e k)) := by
    conv_lhs => rw [f.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [mul_sub]
    congr 1
    rw [← pow_mul, Nat.mul_div_cancel' (hdvd d hd), X_pow_eq_monomial, monomial_mul_monomial,
      mul_one, erase_add_single_self]
  rw [hdiff]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  refine Ideal.mul_mem_left _ _ ?_
  rw [Ideal.mem_span_singleton, E_def]
  exact sub_dvd_pow_sub_pow (X (.delta k : TowerVar m) ^ T.e k) (T.g k) _

/-- When `T.e k` divides every `Δ_k`-exponent of `f`, `T.remStep k f` is independent of `Δ_k`. -/
theorem degreeOf_remStep_eq_zero_of_dvd (k : Fin m) {f : MvPolynomial (TowerVar m) ℂ}
    (hdvd : ∀ d ∈ f.support, T.e k ∣ d (.delta k)) :
    (T.remStep k f).degreeOf (.delta k) = 0 := by
  rw [T.remStep_eq_subst_of_dvd k hdvd]
  refine degreeOf_sum_eq_zero _ _ (.delta k) fun d _ ↦ ?_
  refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
  have h2 : ((T.g k) ^ (d (.delta k) / T.e k)).degreeOf (.delta k) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans
      (by rw [T.g_vars k k le_rfl, mul_zero]))
  rw [degreeOf_monomial_erase_self, h2]

/-- `T.remStep k` is multiplicative on polynomials whose `Δ_k`-exponents are all divisible by
`T.e k`. -/
theorem remStep_mul_of_dvd (k : Fin m) {f h : MvPolynomial (TowerVar m) ℂ}
    (hf : ∀ d ∈ f.support, T.e k ∣ d (.delta k))
    (hh : ∀ d ∈ h.support, T.e k ∣ d (.delta k)) :
    T.remStep k (f * h) = T.remStep k f * T.remStep k h := by
  refine (T.remStep_eq_iff k).mpr ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
    rw [T.degreeOf_remStep_eq_zero_of_dvd k hf, T.degreeOf_remStep_eq_zero_of_dvd k hh, zero_add]
    exact T.e_pos k
  · have hsplit : f * h - T.remStep k f * T.remStep k h =
        (f - T.remStep k f) * h + T.remStep k f * (h - T.remStep k h) := by ring
    rw [hsplit]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (T.sub_remStep_mem_span_E k f))
      (Ideal.mul_mem_left _ _ (T.sub_remStep_mem_span_E k h))

private noncomputable def topDeltaCoeff (k : Fin m) (n : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  ∑ d ∈ f.support.filter (fun d ↦ d (.delta k) = n), monomial (d.erase (.delta k)) (f.coeff d)

private lemma topDeltaCoeff_mul_X_pow (k : Fin m) (n : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    topDeltaCoeff k n f * X (.delta k : TowerVar m) ^ n =
      ∑ d ∈ f.support.filter (fun d ↦ d (.delta k) = n), monomial d (f.coeff d) := by
  rw [topDeltaCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d (.delta k) = n := (Finset.mem_filter.mp hd).2
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hdn, erase_add_single_self]

private lemma coeff_topDeltaCoeff_mul_X_pow (k : Fin m) (n : ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) (d : TowerVar m →₀ ℕ) :
    (topDeltaCoeff k n f * X (.delta k : TowerVar m) ^ n).coeff d =
      if d (.delta k) = n then f.coeff d else 0 := by
  rw [topDeltaCoeff_mul_X_pow, coeff_sum]
  simp only [coeff_monomial]
  by_cases hmem : d ∈ f.support.filter (fun d ↦ d (.delta k) = n)
  · have hdn : d (.delta k) = n := (Finset.mem_filter.mp hmem).2
    rw [ite_eq_left hdn, Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd]
    · intro hnt; exact absurd hmem hnt
  · rw [Finset.sum_eq_zero]
    · split_ifs with hdn
      · symm
        rw [← notMem_support_iff]
        intro hds
        exact hmem (Finset.mem_filter.mpr ⟨hds, hdn⟩)
      · rfl
    · intro b hb
      have hne : b ≠ d := fun h ↦ hmem (h ▸ hb)
      simp [hne]

private lemma support_sub_topDeltaCoeff_mul_subset (k : Fin m) (n : ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    (f - topDeltaCoeff k n f * X (.delta k : TowerVar m) ^ n).support ⊆ f.support := by
  intro d hd
  rw [mem_support_iff, coeff_sub, coeff_topDeltaCoeff_mul_X_pow] at hd
  by_cases hdn : d (.delta k) = n
  · simp [hdn] at hd
  · simp only [hdn, ↓reduceIte, sub_zero] at hd
    exact mem_support_iff.mpr hd

private lemma support_topDeltaCoeff_mul_subset (k : Fin m) (n : ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    (topDeltaCoeff k n f * X (.delta k : TowerVar m) ^ n).support ⊆ f.support := by
  intro d hd
  rw [mem_support_iff, coeff_topDeltaCoeff_mul_X_pow] at hd
  split_ifs at hd with hdn
  · exact mem_support_iff.mpr hd
  · exact absurd rfl hd

private lemma degreeOf_topDeltaCoeff_self (k : Fin m) (n : ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    (topDeltaCoeff k n f).degreeOf (.delta k) = 0 :=
  degreeOf_sum_eq_zero _ _ (.delta k) fun d _ ↦
    degreeOf_monomial_erase_self d (f.coeff d) (.delta k)

private lemma degreeOf_topDeltaCoeff_eq_zero (k : Fin m) (n : ℕ) {v : TowerVar m}
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f.degreeOf v = 0) :
    (topDeltaCoeff k n f).degreeOf v = 0 := by
  refine degreeOf_sum_eq_zero _ _ v fun d hd ↦ ?_
  have hdv : d v = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hf.le) d (Finset.mem_filter.mp hd).1)
  refine Nat.eq_zero_of_le_zero ((degreeOf_monomial_le (d.erase (.delta k)) (f.coeff d) v).trans ?_)
  by_cases hvk : v = .delta k
  · subst hvk; simp
  · rw [Finsupp.erase_ne hvk, hdv]

private lemma remStep_reduction_step (k : Fin m) {f : MvPolynomial (TowerVar m) ℂ}
    (hle : T.e k ≤ f.degreeOf (.delta k)) :
    let n := f.degreeOf (.delta k)
    let f' := f - topDeltaCoeff k n f * X (.delta k : TowerVar m) ^ (n - T.e k) * T.E k
    T.remStep k f = T.remStep k f' ∧
      f'.degreeOf (.delta k) < n ∧
      T.towerDeg f' ≤ T.towerDeg f ∧
      ∀ j : Fin m, k < j → f.degreeOf (.delta j) = 0 → f'.degreeOf (.delta j) = 0 := by
  set n := f.degreeOf (.delta k)
  set a := topDeltaCoeff k n f
  set f' := f - a * X (.delta k : TowerVar m) ^ (n - T.e k) * T.E k
  have hpos : 0 < n := lt_of_lt_of_le (T.e_pos k) hle
  have hpow :
      (X (.delta k : TowerVar m) : MvPolynomial (TowerVar m) ℂ) ^ (n - T.e k) *
        X (.delta k : TowerVar m) ^ T.e k = X (.delta k : TowerVar m) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hf'_eq : f' = (f - a * X (.delta k : TowerVar m) ^ n) +
      a * X (.delta k : TowerVar m) ^ (n - T.e k) * T.g k := by
    simp only [f', E_def, mul_sub]
    rw [mul_assoc a, hpow]
    abel
  have hrem : T.remStep k f = T.remStep k f' := by
    refine T.remStep_eq_remStep_of_sub_mem k ?_
    have hsub : f - f' = a * X (.delta k : TowerVar m) ^ (n - T.e k) * T.E k := by
      simp only [f']
      abel
    rw [hsub]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hdeg_lt : f'.degreeOf (.delta k) < n := by
    rw [hf'_eq]
    refine lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ?_ ?_)
    · refine (degreeOf_lt_iff hpos).mpr fun d hd ↦ ?_
      have hds : d ∈ f.support := support_sub_topDeltaCoeff_mul_subset k n f hd
      have hdle : d (.delta k) ≤ n := le_degreeOf_of_mem_support (.delta k) hds
      have hdne : d (.delta k) ≠ n := by
        intro heq
        rw [mem_support_iff, coeff_sub, coeff_topDeltaCoeff_mul_X_pow, ite_eq_left heq,
          sub_self] at hd
        exact hd rfl
      exact lt_of_le_of_ne hdle hdne
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [T.g_vars k k le_rfl, add_zero]
      refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_topDeltaCoeff_self, zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X_self, mul_one]
      exact Nat.sub_lt hpos (T.e_pos k)
  have hdeg_le : T.towerDeg f' ≤ T.towerDeg f := by
    by_cases hf'0 : f' = 0
    · rw [hf'0, T.towerDeg_zero]
      exact T.towerDeg_ge_neg_one f
    refine (T.towerDeg_le_iff hf'0).mpr fun d hd ↦ ?_
    rw [hf'_eq] at hd
    rcases Finset.mem_union.mp (support_add hd) with hd1 | hd2
    · exact T.weight_le_towerDeg (support_sub_topDeltaCoeff_mul_subset k n f hd1)
    · have hterm_ne : a * X (.delta k : TowerVar m) ^ (n - T.e k) * T.g k ≠ 0 := by
        intro h0
        simp [h0] at hd2
      have ha_ne : a ≠ 0 := fun h0 ↦ hterm_ne (by simp [h0])
      have hX_ne : (X (.delta k : TowerVar m) : MvPolynomial (TowerVar m) ℂ) ≠ 0 := X_ne_zero _
      have haX_ne : a * X (.delta k : TowerVar m) ^ n ≠ 0 :=
        mul_ne_zero ha_ne (pow_ne_zero _ hX_ne)
      have hterm_deg :
          T.towerDeg (a * X (.delta k : TowerVar m) ^ (n - T.e k) * T.g k) =
            T.towerDeg (a * X (.delta k : TowerVar m) ^ n) := by
        rw [T.towerDeg_mul (mul_ne_zero ha_ne (pow_ne_zero _ hX_ne)) (T.g_ne_zero k),
          T.towerDeg_mul ha_ne (pow_ne_zero _ hX_ne),
          T.towerDeg_mul ha_ne (pow_ne_zero _ hX_ne),
          ← T.towerDeg_X_delta_pow_eq k, add_assoc,
          ← T.towerDeg_mul (pow_ne_zero _ hX_ne) (pow_ne_zero _ hX_ne), hpow]
      have haX_le : T.towerDeg (a * X (.delta k : TowerVar m) ^ n) ≤ T.towerDeg f :=
        (T.towerDeg_le_iff haX_ne).mpr fun c hc ↦
          T.weight_le_towerDeg (support_topDeltaCoeff_mul_subset k n f hc)
      exact (T.weight_le_towerDeg hd2).trans (hterm_deg.trans_le haX_le)
  have hvars : ∀ j : Fin m, k < j → f.degreeOf (.delta j) = 0 → f'.degreeOf (.delta j) = 0 := by
    intro j hkj hfj
    rw [hf'_eq]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
    · refine degreeOf_le_iff.mpr fun d hd ↦ ?_
      exact (degreeOf_le_iff.mp hfj.le) d (support_sub_topDeltaCoeff_mul_subset k n f hd)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [T.g_vars k j hkj.le, add_zero]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_topDeltaCoeff_eq_zero k n hfj, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      have hne : (TowerVar.delta j : TowerVar m) ≠ .delta k :=
        fun h ↦ hkj.ne' (TowerVar.delta.inj h)
      rw [degreeOf_X_of_ne hne, mul_zero]
  exact ⟨hrem, hdeg_lt, hdeg_le, hvars⟩

/-- Reducing modulo `E_k` preserves independence from any higher radical variable `Δ_j` (`k < j`).
-/
theorem degreeOf_remStep_eq_zero_of_lt (k j : Fin m) (hkj : k < j)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f.degreeOf (.delta j) = 0) :
    (T.remStep k f).degreeOf (.delta j) = 0 := by
  induction hn : f.degreeOf (.delta k) using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hlt : f.degreeOf (.delta k) < T.e k
    · rwa [T.remStep_eq_self_of_degreeOf_lt k hlt]
    · have hle : T.e k ≤ f.degreeOf (.delta k) := not_lt.mp hlt
      obtain ⟨hrem, hdeg_lt, -, hvars⟩ := T.remStep_reduction_step k hle
      rw [hrem]
      exact ih _ (hn ▸ hdeg_lt) (hvars j hkj hf) rfl

/-- Single-variable remainder modulo `E_k` never increases `towerDeg` (L331). -/
theorem towerDeg_remStep_le (k : Fin m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.towerDeg (T.remStep k f) ≤ T.towerDeg f := by
  induction hn : f.degreeOf (.delta k) using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hlt : f.degreeOf (.delta k) < T.e k
    · rw [T.remStep_eq_self_of_degreeOf_lt k hlt]
    · have hle : T.e k ≤ f.degreeOf (.delta k) := not_lt.mp hlt
      obtain ⟨hrem, hdeg_lt, hdeg_le, -⟩ := T.remStep_reduction_step k hle
      rw [hrem]
      exact (ih _ (hn ▸ hdeg_lt) _ rfl).trans hdeg_le

/-- Evaluating at a zero of `T.E k` is unchanged by `T.remStep k`. -/
theorem aeval_remStep_of_E_eq_zero (k : Fin m) {v : TowerVar m → ℂ}
    (hE : aeval v (T.E k) = 0) (f : MvPolynomial (TowerVar m) ℂ) :
    aeval v (T.remStep k f) = aeval v f := by
  have hmem := T.sub_remStep_mem_span_E k f
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h0 : aeval v f - aeval v (T.remStep k f) = 0 := by
    rw [← map_sub, hq, map_mul, hE, zero_mul]
  exact (sub_eq_zero.mp h0).symm

end RemStep

/-! ### 4. Tail exponent product and recursive normalized remainder `R(f)` (`\label{def:Rf}`) -/

section NormRem

variable {m : ℕ} (T : RadicalTower m)

/-- Product `∏_{i ≥ k} e_i` of the radical exponents from stage `k` upward. -/
@[expose]
def tailEProd (k : ℕ) : ℕ :=
  ∏ i : Fin m with k ≤ i.1, T.e i

theorem tailEProd_def (k : ℕ) : T.tailEProd k = ∏ i : Fin m with k ≤ i.1, T.e i :=
  rfl

theorem tailEProd_pos (k : ℕ) : 0 < T.tailEProd k :=
  Finset.prod_pos fun i _ ↦ T.e_pos i

@[simp]
theorem tailEProd_zero : T.tailEProd 0 = T.eProd := by
  rw [tailEProd_def, eProd_def]
  congr 1
  ext i
  simp

@[simp]
theorem tailEProd_self : T.tailEProd m = 1 := by
  rw [tailEProd_def]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact absurd hi.2 (Nat.not_le_of_gt i.2)

theorem tailEProd_step {k : ℕ} (hk : k < m) :
    T.tailEProd k = T.e ⟨k, hk⟩ * T.tailEProd (k + 1) := by
  rw [tailEProd_def, tailEProd_def]
  have hset : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin m ↦ k + 1 ≤ i.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin m) ∉ (Finset.univ.filter fun i : Fin m ↦ k + 1 ≤ i.1) := by
    simp
  rw [hset, Finset.prod_insert hnotmem]

private noncomputable def normRemStageAux (T : RadicalTower m) :
    (d : ℕ) → d ≤ m → MvPolynomial (TowerVar m) ℂ → MvPolynomial (TowerVar m) ℂ
  | 0, _, f => f
  | d + 1, hd, f =>
    let k : Fin m := ⟨m - (d + 1), by omega⟩
    T.remStep k (T.conjProd k (normRemStageAux T d (Nat.le_of_succ_le hd) f))

private lemma normRemStageAux_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ m) (h₂ : d₂ ≤ m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    normRemStageAux T d₁ h₁ f = normRemStageAux T d₂ h₂ f := by
  subst hd
  rfl

/-- Stage `f_k` of the recursive normalized remainder (`\label{def:Rf}`): `f_m = f` and
`f_k = remStep k (conjProd k f_{k+1})` for `k < m`. -/
noncomputable def normRemStage (k : ℕ) (_hk : k ≤ m) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  normRemStageAux T (m - k) (Nat.sub_le m k) f

@[simp]
theorem normRemStage_self (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemStage m le_rfl f = f := by
  rw [normRemStage, T.normRemStageAux_congr (Nat.sub_self m) (Nat.sub_le m m) (Nat.zero_le m)]
  rfl

theorem normRemStage_step {k : ℕ} (hk : k < m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemStage k hk.le f =
      T.remStep ⟨k, hk⟩ (T.conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f)) := by
  rw [normRemStage]
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  have hle : (m - (k + 1)) + 1 ≤ m := by omega
  rw [T.normRemStageAux_congr hsub (Nat.sub_le m k) hle, normRemStageAux]
  have hfin : (⟨m - (m - (k + 1) + 1), by omega⟩ : Fin m) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin]
  rfl

private lemma normRemStage_induction {m : ℕ} {P : ∀ k : ℕ, k ≤ m → Prop}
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

/-- **Lemma `\label{lema:unavariablemenos}`**: after stage `k`, `f_k` no longer involves any
radical variable `Δ_j` with `k ≤ j`. -/
theorem degreeOf_normRemStage_eq_zero (k : ℕ) (hk : k ≤ m)
    (f : MvPolynomial (TowerVar m) ℂ) (j : Fin m) (hjk : k ≤ j.1) :
    (T.normRemStage k hk f).degreeOf (.delta j) = 0 := by
  induction k, hk using normRemStage_induction with
  | hbase => exact absurd hjk (Nat.not_le_of_gt j.2)
  | hstep k hk ih =>
    rw [T.normRemStage_step hk]
    by_cases hkj : k = j.1
    · have hfin : (⟨k, hk⟩ : Fin m) = j := Fin.ext hkj
      rw [hfin]
      exact T.degreeOf_remStep_eq_zero_of_dvd j (T.dvd_of_mem_support_conjProd j _)
    · have hlt : (⟨k, hk⟩ : Fin m) < j := Fin.mk_lt_mk.mpr (lt_of_le_of_ne hjk hkj)
      have hsucc : k + 1 ≤ j.1 := Nat.succ_le_of_lt (lt_of_le_of_ne hjk hkj)
      exact T.degreeOf_remStep_eq_zero_of_lt ⟨k, hk⟩ j hlt
        (T.degreeOf_conjProd_eq_zero_of_eq_zero ⟨k, hk⟩ (ih hsucc))

/-- The normalized remainder `R(f) ∈ ℂ[t]` of `f ∈ ℂ[t, Δ]` (Definition `\label{def:Rf}`). -/
@[expose]
noncomputable def normRem (f : MvPolynomial (TowerVar m) ℂ) : Polynomial ℂ :=
  toTPoly m (T.normRemStage 0 (Nat.zero_le m) f)

theorem normRem_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRem f = toTPoly m (T.normRemStage 0 (Nat.zero_le m) f) :=
  rfl

/-- Lifting `R(f) ∈ ℂ[t]` back to `ℂ[t, Δ]` recovers stage `0` of the normalized remainder. -/
theorem liftTPoly_normRem (f : MvPolynomial (TowerVar m) ℂ) :
    liftTPoly m (T.normRem f) = T.normRemStage 0 (Nat.zero_le m) f := by
  have hmem : T.normRemStage 0 (Nat.zero_le m) f ∈ Set.range (liftTPoly m) :=
    mem_range_liftTPoly_iff.mpr fun j ↦
      T.degreeOf_normRemStage_eq_zero 0 (Nat.zero_le m) f j (Nat.zero_le j.1)
  obtain ⟨p, hp⟩ := hmem
  rw [normRem_def, ← hp, toTPoly_liftTPoly]

@[simp]
theorem normRemStage_zero (k : ℕ) (hk : k ≤ m) :
    T.normRemStage k hk 0 = 0 := by
  induction k, hk using normRemStage_induction with
  | hbase => exact T.normRemStage_self 0
  | hstep k hk ih => rw [T.normRemStage_step hk, ih, T.conjProd_zero, T.remStep_zero]

@[simp]
theorem normRemStage_one (k : ℕ) (hk : k ≤ m) :
    T.normRemStage k hk 1 = 1 := by
  induction k, hk using normRemStage_induction with
  | hbase => exact T.normRemStage_self 1
  | hstep k hk ih => rw [T.normRemStage_step hk, ih, T.conjProd_one, T.remStep_one]

theorem normRemStage_mul (k : ℕ) (hk : k ≤ m) (f h : MvPolynomial (TowerVar m) ℂ) :
    T.normRemStage k hk (f * h) = T.normRemStage k hk f * T.normRemStage k hk h := by
  induction k, hk using normRemStage_induction with
  | hbase => simp
  | hstep k hk ih =>
    rw [T.normRemStage_step hk, T.normRemStage_step hk, T.normRemStage_step hk, ih,
      T.conjProd_mul, T.remStep_mul_of_dvd ⟨k, hk⟩
        (T.dvd_of_mem_support_conjProd _ _) (T.dvd_of_mem_support_conjProd _ _)]

@[simp]
theorem normRemStage_liftTPoly (k : ℕ) (hk : k ≤ m) (p : Polynomial ℂ) :
    T.normRemStage k hk (liftTPoly m p) = liftTPoly m p ^ T.tailEProd k := by
  induction k, hk using normRemStage_induction with
  | hbase => simp
  | hstep k hk ih =>
    rw [T.normRemStage_step hk, ih, ← map_pow, T.conjProd_liftTPoly, ← map_pow, ← pow_mul,
      T.remStep_liftTPoly, mul_comm, ← T.tailEProd_step hk, map_pow]

@[simp]
theorem normRemStage_C (k : ℕ) (hk : k ≤ m) (c : ℂ) :
    T.normRemStage k hk (C c) = C c ^ T.tailEProd k := by
  simpa using T.normRemStage_liftTPoly k hk (Polynomial.C c)

theorem normRemStage_neg (k : ℕ) (hk : k ≤ m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemStage k hk (-f) = (-1) ^ T.tailEProd k * T.normRemStage k hk f := by
  have hneg : (-f : MvPolynomial (TowerVar m) ℂ) = C (-1) * f := by simp
  rw [hneg, T.normRemStage_mul, T.normRemStage_C, map_neg, map_one]

@[simp]
theorem normRem_zero : T.normRem 0 = 0 := by
  rw [normRem_def, T.normRemStage_zero, map_zero]

@[simp]
theorem normRem_one : T.normRem 1 = 1 := by
  rw [normRem_def, T.normRemStage_one, map_one]

theorem normRem_mul (f h : MvPolynomial (TowerVar m) ℂ) :
    T.normRem (f * h) = T.normRem f * T.normRem h := by
  rw [normRem_def, T.normRemStage_mul, map_mul, ← normRem_def, ← normRem_def]

/-- True formula for `f ∈ ℂ[t]`: `R(f) = f^{e_1 ⋯ e_m}` (correcting Erratum 1 at L288). -/
@[simp]
theorem normRem_liftTPoly (p : Polynomial ℂ) :
    T.normRem (liftTPoly m p) = p ^ T.eProd := by
  rw [normRem_def, T.normRemStage_liftTPoly, map_pow, toTPoly_liftTPoly, T.tailEProd_zero]

@[simp]
theorem normRem_C (c : ℂ) : T.normRem (C c) = Polynomial.C c ^ T.eProd := by
  simpa using T.normRem_liftTPoly (Polynomial.C c)

theorem normRem_neg (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRem (-f) = (-1) ^ T.eProd * T.normRem f := by
  rw [normRem_def, T.normRemStage_neg, map_mul, map_pow, map_neg, map_one, T.tailEProd_zero,
    ← normRem_def]

end NormRem

/-- **Erratum 1 counterexample (L288)**: refutes the source claim "If `f ∈ ℂ[t]`, observe that
`R(f) = f`" by exhibiting the radical tower `Δ₀² = t` and `p = t`, for which `R(t) = t² ≠ t`. -/
theorem normRem_liftTPoly_ne_self_counterexample :
    ∃ (T : RadicalTower 1) (p : Polynomial ℂ),
      T.e 0 = 2 ∧ T.g 0 = X (.t : TowerVar 1) ∧ p = Polynomial.X ∧
      T.normRem (liftTPoly 1 p) = Polynomial.X ^ 2 ∧
      T.normRem (liftTPoly 1 p) ≠ p := by
  let T : RadicalTower 1 :=
    RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.X_ne_zero)
  have he : T.e 0 = 2 := rfl
  have hg : T.g 0 = X (.t : TowerVar 1) := by
    simp [T]
  have heProd : T.eProd = 2 := by
    rw [eProd_def]
    simp [he]
  have hR : T.normRem (liftTPoly 1 Polynomial.X) = Polynomial.X ^ 2 := by
    rw [T.normRem_liftTPoly, heProd]
  have hne : (Polynomial.X ^ 2 : Polynomial ℂ) ≠ Polynomial.X := by
    intro h
    have h2 := congrArg (fun q : Polynomial ℂ ↦ q.eval 2) h
    norm_num at h2
  exact ⟨T, Polynomial.X, he, hg, rfl, hR, by rw [hR]; exact hne⟩

/-! ### 5. Degree bound (L331), guiltiness (`\label{def:guilty}`), and `\label{rem-rat-guilty}` -/

section Guiltiness

variable {m : ℕ} (T : RadicalTower m)

/-- Intermediate degree bound (L331): for `f ≠ 0`, `deg(f_k) ≤ (∏_{i ≥ k} e_i) · deg(f)`. -/
theorem towerDeg_normRemStage_le (k : ℕ) (hk : k ≤ m)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) :
    T.towerDeg (T.normRemStage k hk f) ≤ (T.tailEProd k : ℝ) * T.towerDeg f := by
  induction k, hk using normRemStage_induction with
  | hbase => simp
  | hstep k hk ih =>
    rw [T.normRemStage_step hk]
    set fk1 := T.normRemStage (k + 1) hk f
    by_cases hfk1 : fk1 = 0
    · rw [hfk1, T.conjProd_zero, T.remStep_zero, T.towerDeg_zero]
      have hnonneg : 0 ≤ (T.tailEProd k : ℝ) * T.towerDeg f :=
        mul_nonneg (Nat.cast_nonneg _) (T.towerDeg_nonneg hf)
      linarith
    · calc
        T.towerDeg (T.remStep ⟨k, hk⟩ (T.conjProd ⟨k, hk⟩ fk1))
            ≤ T.towerDeg (T.conjProd ⟨k, hk⟩ fk1) := T.towerDeg_remStep_le ⟨k, hk⟩ _
        _ = (T.e ⟨k, hk⟩ : ℝ) * T.towerDeg fk1 := T.towerDeg_conjProd ⟨k, hk⟩ hfk1
        _ ≤ (T.e ⟨k, hk⟩ : ℝ) * ((T.tailEProd (k + 1) : ℝ) * T.towerDeg f) :=
            mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
        _ = (T.tailEProd k : ℝ) * T.towerDeg f := by
            rw [T.tailEProd_step hk, Nat.cast_mul, mul_assoc]

/-- Global degree bound (L331): for `f ≠ 0`, `deg(R(f)) ≤ e_1 ⋯ e_m · deg(f)`. -/
theorem towerDeg_normRem_le {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) :
    T.towerDeg (liftTPoly m (T.normRem f)) ≤ (T.eProd : ℝ) * T.towerDeg f := by
  rw [T.liftTPoly_normRem, ← T.tailEProd_zero]
  exact T.towerDeg_normRemStage_le 0 (Nat.zero_le m) hf

/-- A polynomial `f ∈ ℂ[t, Δ]` is **guilty** when `deg(R(f)) < e_1 ⋯ e_m · deg(f)`
(Definition `\label{def:guilty}`). -/
@[expose]
def IsGuilty (f : MvPolynomial (TowerVar m) ℂ) : Prop :=
  T.towerDeg (liftTPoly m (T.normRem f)) < (T.eProd : ℝ) * T.towerDeg f

theorem isGuilty_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.IsGuilty f ↔ T.towerDeg (liftTPoly m (T.normRem f)) < (T.eProd : ℝ) * T.towerDeg f :=
  Iff.rfl

theorem not_isGuilty_zero : ¬ T.IsGuilty 0 := by
  rw [isGuilty_def, T.normRem_zero, map_zero, T.towerDeg_zero]
  have h1 : (1 : ℝ) ≤ (T.eProd : ℝ) := by
    exact_mod_cast T.eProd_pos
  linarith

/-- **Remark `\label{rem-rat-guilty}`**: no polynomial in `ℂ[t]` is guilty. -/
theorem not_isGuilty_liftTPoly (p : Polynomial ℂ) : ¬ T.IsGuilty (liftTPoly m p) := by
  by_cases hp : p = 0
  · subst hp
    simpa using T.not_isGuilty_zero
  · rw [isGuilty_def, T.normRem_liftTPoly, map_pow,
      T.towerDeg_pow ((liftTPoly_eq_zero_iff m p).not.mpr hp)]
    exact lt_irrefl _

/-- A nonzero non-guilty polynomial has nonzero normalized remainder. -/
theorem normRem_ne_zero_of_not_isGuilty {f : MvPolynomial (TowerVar m) ℂ}
    (hf : f ≠ 0) (hg : ¬ T.IsGuilty f) : T.normRem f ≠ 0 := by
  intro h0
  apply hg
  rw [isGuilty_def, h0, map_zero, T.towerDeg_zero]
  have hnonneg : 0 ≤ (T.eProd : ℝ) * T.towerDeg f :=
    mul_nonneg (Nat.cast_nonneg _) (T.towerDeg_nonneg hf)
  linarith

/-- For nonzero non-guilty `f`, `deg(R(f)) = e_1 ⋯ e_m · deg(f)`. -/
theorem towerDeg_normRem_eq_of_not_isGuilty {f : MvPolynomial (TowerVar m) ℂ}
    (hf : f ≠ 0) (hg : ¬ T.IsGuilty f) :
    T.towerDeg (liftTPoly m (T.normRem f)) = (T.eProd : ℝ) * T.towerDeg f :=
  le_antisymm (T.towerDeg_normRem_le hf) (not_lt.mp hg)

private lemma normRemStage_eq_zero_of_le {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m)
    {f : MvPolynomial (TowerVar m) ℂ} (h0 : T.normRemStage k₂ hk₂ f = 0) :
    T.normRemStage k₁ (hk₁.trans hk₂) f = 0 := by
  induction hk₁ with
  | refl => exact h0
  | @step n hle ih =>
    have hlt : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) hk₂
    have hn : T.normRemStage n hlt.le f = 0 := by
      rw [T.normRemStage_step hlt, h0, T.conjProd_zero, T.remStep_zero]
    exact ih (Nat.le_of_succ_le hk₂) hn

/-- Every intermediate stage `f_k` of a nonzero non-guilty polynomial is nonzero. -/
theorem normRemStage_ne_zero_of_not_isGuilty (k : ℕ) (hk : k ≤ m)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) (hg : ¬ T.IsGuilty f) :
    T.normRemStage k hk f ≠ 0 := by
  intro h0
  have h00 := T.normRemStage_eq_zero_of_le (Nat.zero_le k) hk h0
  apply T.normRem_ne_zero_of_not_isGuilty hf hg
  rw [normRem_def, h00, map_zero]

/-- For nonzero non-guilty `f`, no degree drop occurs at any intermediate stage `k ≤ m`:
`deg(f_k) = (∏_{i ≥ k} e_i) · deg(f)`. -/
theorem towerDeg_normRemStage_eq_of_not_isGuilty (k : ℕ) (hk : k ≤ m)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) (hg : ¬ T.IsGuilty f) :
    T.towerDeg (T.normRemStage k hk f) = (T.tailEProd k : ℝ) * T.towerDeg f := by
  induction k with
  | zero =>
    rw [← T.liftTPoly_normRem, T.tailEProd_zero]
    exact T.towerDeg_normRem_eq_of_not_isGuilty hf hg
  | succ k ih =>
    have hlt : k < m := hk
    have hprev := ih hlt.le
    have hfk1_ne : T.normRemStage (k + 1) hk f ≠ 0 :=
      T.normRemStage_ne_zero_of_not_isGuilty (k + 1) hk hf hg
    have hle_upper : T.towerDeg (T.normRemStage (k + 1) hk f) ≤
        (T.tailEProd (k + 1) : ℝ) * T.towerDeg f :=
      T.towerDeg_normRemStage_le (k + 1) hk hf
    have hle_mul : (T.e ⟨k, hlt⟩ : ℝ) * ((T.tailEProd (k + 1) : ℝ) * T.towerDeg f) ≤
        (T.e ⟨k, hlt⟩ : ℝ) * T.towerDeg (T.normRemStage (k + 1) hk f) := by
      calc
        (T.e ⟨k, hlt⟩ : ℝ) * ((T.tailEProd (k + 1) : ℝ) * T.towerDeg f)
            = (T.tailEProd k : ℝ) * T.towerDeg f := by
              rw [T.tailEProd_step hlt, Nat.cast_mul, mul_assoc]
        _ = T.towerDeg (T.normRemStage k hlt.le f) := hprev.symm
        _ ≤ T.towerDeg (T.conjProd ⟨k, hlt⟩ (T.normRemStage (k + 1) hk f)) := by
              rw [T.normRemStage_step hlt]
              exact T.towerDeg_remStep_le ⟨k, hlt⟩ _
        _ = (T.e ⟨k, hlt⟩ : ℝ) * T.towerDeg (T.normRemStage (k + 1) hk f) :=
              T.towerDeg_conjProd ⟨k, hlt⟩ hfk1_ne
    have he_pos : (0 : ℝ) < (T.e ⟨k, hlt⟩ : ℝ) := Nat.cast_pos.mpr (T.e_pos ⟨k, hlt⟩)
    exact le_antisymm hle_upper (le_of_mul_le_mul_left hle_mul he_pos)

end Guiltiness

/-! ### 6. Vanishing of `R(f)` (Proposition L645–651) and coprimality criterion (L654–656) -/

section Vanishing

variable {m : ℕ} (T : RadicalTower m)

private lemma aeval_liftTPoly (v : TowerVar m → ℂ) (p : Polynomial ℂ) :
    aeval v (liftTPoly m p) = p.eval (v .t) := by
  have hcomp : (aeval v).comp (liftTPoly m) = Polynomial.aeval (v .t) := by
    apply Polynomial.algHom_ext
    simp
  simpa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp p

private lemma aeval_normRemStage_eq_zero_of_aeval_eq_zero (k : ℕ) (hk : k ≤ m)
    {v : TowerVar m → ℂ} {f : MvPolynomial (TowerVar m) ℂ}
    (hf : aeval v f = 0) (hE : ∀ i : Fin m, aeval v (T.E i) = 0) :
    aeval v (T.normRemStage k hk f) = 0 := by
  induction k, hk using normRemStage_induction with
  | hbase => simpa using hf
  | hstep k hk ih =>
    rw [T.normRemStage_step hk, T.aeval_remStep_of_E_eq_zero ⟨k, hk⟩ (hE ⟨k, hk⟩)]
    obtain ⟨q, hq⟩ := T.dvd_conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f)
    rw [hq, map_mul, ih, zero_mul]

/-- **Proposition (L645–651)**: if `(t₀, δ)` is a common zero of `f` and all tower equations
`T.E i`, then `t₀` is a root of the normalized remainder `T.normRem f`. -/
theorem eval_normRem_eq_zero_of_aeval_eq_zero {f : MvPolynomial (TowerVar m) ℂ}
    {t₀ : ℂ} {δ : Fin m → ℂ}
    (hf : aeval (TowerVar.elim t₀ δ) f = 0)
    (hE : ∀ i : Fin m, aeval (TowerVar.elim t₀ δ) (T.E i) = 0) :
    (T.normRem f).eval t₀ = 0 := by
  have h0 := T.aeval_normRemStage_eq_zero_of_aeval_eq_zero 0 (Nat.zero_le m) hf hE
  rw [← T.liftTPoly_normRem, aeval_liftTPoly, TowerVar.elim_t] at h0
  exact h0

end Vanishing

end RadicalTower

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-- **Corollary (L654–656)**: if `T.normRem (P.q i)` and `T.normRem (P.p i)` are coprime in `ℂ[t]`
for every component `i`, then every indetermination ideal `P.indetIdeal i` is the whole ring
`ℂ[t, Δ]`. -/
theorem indetIdeal_eq_top_of_isCoprime_normRem (P : RadicalParam T n)
    (hcop : ∀ i : Fin n, IsCoprime (T.normRem (P.q i)) (T.normRem (P.p i))) :
    ∀ i : Fin n, P.indetIdeal i = ⊤ := by
  intro i
  by_contra hne
  have hne_locus : (MvPolynomial.zeroLocus ℂ (P.indetIdeal i)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr ((MvPolynomial.zeroLocus_eq_empty_iff (K := ℂ)).not.mpr hne)
  obtain ⟨v, hv⟩ := hne_locus
  have hmem := MvPolynomial.mem_zeroLocus_iff.mp hv
  let t₀ : ℂ := v .t
  let δ : Fin m → ℂ := fun j ↦ v (.delta j)
  have hveq : TowerVar.elim t₀ δ = v := by
    funext w
    cases w <;> rfl
  have hE : ∀ j : Fin m, aeval (TowerVar.elim t₀ δ) (T.E j) = 0 := by
    intro j
    rw [hveq]
    exact hmem (T.E j) (by rw [P.indetIdeal_def]; exact Ideal.mem_sup_left (T.E_mem_ideal j))
  have hp : aeval (TowerVar.elim t₀ δ) (P.p i) = 0 := by
    rw [hveq]
    refine hmem (P.p i) ?_
    rw [P.indetIdeal_def]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have hq : aeval (TowerVar.elim t₀ δ) (P.q i) = 0 := by
    rw [hveq]
    refine hmem (P.q i) ?_
    rw [P.indetIdeal_def]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have hRp : (T.normRem (P.p i)).eval t₀ = 0 :=
    T.eval_normRem_eq_zero_of_aeval_eq_zero hp hE
  have hRq : (T.normRem (P.q i)).eval t₀ = 0 :=
    T.eval_normRem_eq_zero_of_aeval_eq_zero hq hE
  obtain ⟨a, b, hab⟩ := hcop i
  have hev := congrArg (fun r : Polynomial ℂ ↦ r.eval t₀) hab
  simp [hRp, hRq] at hev

end RadicalParam

end

end Papers.arxiv_2303_00368
