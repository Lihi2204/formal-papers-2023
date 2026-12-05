module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.Defs
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic `(A₂)_{-1}` Kac–Moody Coxeter Orbits (§2.3)

This module formalizes Subsection 2.3 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. The integer unit `sigmaHUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ` representing the hyperbolic
   Coxeter element `σ_h = σ_{-1} σ_0 σ_1 σ_2` (Eq. (302)) on root coordinates, together with
   its two-sided action `a2ExtWeylRep_sigmaH_zpow` and 5th-order recurrence
   `M̂^{k+5} = 2 M̂^{k+4} + 2 M̂^{k+3} - 2 M̂^{k+2} - 2 M̂^{k+1} + M̂^k` (Eq. (348), `k : ℤ`).
2. Factorization of the characteristic polynomial `X^5 - 2X^4 - 2X^3 + 2X^2 + 2X - 1` over `ℝ` as
   `(X - 1)(X^2 - (1 + √21)/2 X + 1)(X^2 - (1 - √21)/2 X + 1)` and verification of all five
   complex eigenvalues `λ₁, …, λ₅` (Eq. (356)).
3. The hyperbolic basis sequences `hypLambda2..hypLambda5 : ℤ → ℝ` expressed on canonical
   two-sided Lucas sequences `LinearRecurrence.lucasUZ` / `lucasVZ`, together with their complex
   eigenvalue-power formulas (Eqs. (369–371)).
4. The closed-form root-orbit formula `sigmaH_zpow_eq_closed` for `σ_h^k(α)` for all `k : ℤ`
   (repaired Eqs. (375–423)), infinite order `sigmaH_infinite_order`, and Case-1 counterexamples
   for the four spurious `1/√21` factors in Eqs. (409), (415), (418), and (420).

## Source correspondence

* `LorentzianWeyl.tex` §2.3 (Eqs. (302–429)).

## Formalization Notes

* Eq. (340) prints `bc_{-1}^q(0)` instead of `b_{-1}^q(0)`.
* Eq. (426) prints `\mu_\pm` twice; the second pair is `\varphi_\pm := \sqrt{2\sqrt{21} \pm 3}`.
* Four entries in Eqs. (397–423) carry an extraneous factor of `1/√21` in one or all terms:
  - Eq. (409) (`b_1^n`): prints `-τ_+ μ_-^3 / (3 √21) Λ_4^k` instead of `-τ_+ μ_-^3 / 3 Λ_4^k`.
  - Eq. (415) (`b_2^q`): prints `2 μ_- / √21 Λ_4^k` instead of `2 μ_- Λ_4^k`.
  - Eq. (418) (`b_2^m`): prints `-μ_- / (3 √7) Λ_2^k` instead of `-μ_- / √3 Λ_2^k`.
  - Eq. (420) (`b_2^n`): prints overall prefactor `-1/126` instead of `-1/(6 √21)`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap LinearRecurrence
open scoped Matrix

private lemma hvec5_ext {α : Type*} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : α}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    ![a₀, a₁, a₂, a₃, a₄] = ![b₀, b₁, b₂, b₃, b₄] := by
  ext i; fin_cases i <;> assumption

private lemma hfin5_fun_ext {α : Type*} {f g : Fin 5 → α}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (h₃ : f 3 = g 3) (h₄ : f 4 = g 4) :
    f = g := by
  ext i; fin_cases i <;> assumption

/-! ### Unit matrix, two-sided group action, and 5th-order recurrence -/

/-- Inverse of `sigmaHMat` over `ℤ`, formed by reversing the simple reflections. -/
def sigmaHMatInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 4 *
    Matrix.reflMatrix a2ExtCartanMatrix 3 *
    Matrix.reflMatrix a2ExtCartanMatrix 2 *
    Matrix.reflMatrix a2ExtCartanMatrix 1

/-- `sigmaHMat` packaged as a unit in `Matrix (Fin 5) (Fin 5) ℤ`. -/
def sigmaHUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ where
  val := sigmaHMat
  inv := sigmaHMatInv
  val_inv := by
    rw [sigmaHMat_def, sigmaAMat_def, sigmaHMatInv]
    calc
      (Matrix.reflMatrix a2ExtCartanMatrix 1 * (Matrix.reflMatrix a2ExtCartanMatrix 2 *
          Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4)) *
        (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1)
        = Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 2 *
            Matrix.reflMatrix a2ExtCartanMatrix 3 *
            (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 4) *
            Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 2 *
            Matrix.reflMatrix a2ExtCartanMatrix 1 := by simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 2 *
            (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
            Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1 := by
            rw [a2ExtReflMatrix_sq 4, mul_one]; simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 1 *
            (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 2) *
            Matrix.reflMatrix a2ExtCartanMatrix 1 := by
            rw [a2ExtReflMatrix_sq 3, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [a2ExtReflMatrix_sq 2, mul_one, a2ExtReflMatrix_sq 1]
  inv_val := by
    rw [sigmaHMat_def, sigmaAMat_def, sigmaHMatInv]
    calc
      (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1) *
        (Matrix.reflMatrix a2ExtCartanMatrix 1 * (Matrix.reflMatrix a2ExtCartanMatrix 2 *
          Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4))
        = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
            Matrix.reflMatrix a2ExtCartanMatrix 2 *
            (Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 1) *
            Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
            Matrix.reflMatrix a2ExtCartanMatrix 4 := by simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
            (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 2) *
            Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4 := by
            rw [a2ExtReflMatrix_sq 1, mul_one]; simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 4 *
            (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
            Matrix.reflMatrix a2ExtCartanMatrix 4 := by
            rw [a2ExtReflMatrix_sq 2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [a2ExtReflMatrix_sq 3, mul_one, a2ExtReflMatrix_sq 4]

@[simp] theorem sigmaHUnit_val : (sigmaHUnit : Matrix (Fin 5) (Fin 5) ℤ) = sigmaHMat := (rfl)

theorem sigmaHUnit_inv_val :
    ((sigmaHUnit⁻¹ : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) = sigmaHMatInv :=
  (rfl)

/-- Action of `σ_h^k` (`k : ℤ`) on root coordinates equals multiplication by
`(sigmaHUnit ^ k).val`. -/
theorem a2ExtWeylRep_sigmaH_zpow (k : ℤ) (c : Fin 5 → ℤ) :
    a2ExtWeylRep (sigmaH ^ k) (a2ExtRootVec c) =
      a2ExtRootVec ((sigmaHUnit ^ k).val *ᵥ c) := by
  have h1 : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaH (a2ExtRootVec c') = a2ExtRootVec (sigmaHMat *ᵥ c') := by
    intro c'
    rw [sigmaH_def, sigmaHMat_def, sigmaAMat_def, map_mul, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have h1inv : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaH⁻¹ (a2ExtRootVec c') = a2ExtRootVec (sigmaHMatInv *ᵥ c') := by
    intro c'
    have sinv (i : Fin 5) : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
      a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
    have hinv : sigmaH⁻¹ = a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 3 *
        a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 1 := by
      simp only [sigmaH_def, mul_inv_rev, sinv, mul_assoc]
    rw [hinv, sigmaHMatInv, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have hnat : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaH ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaHUnit ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaHUnit_val]
  have hneg : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaH⁻¹ ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaHUnit⁻¹ ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1inv, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaHUnit_inv_val]
  cases k with
  | ofNat n => simpa using hnat n c
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact hneg (n + 1) c

/-- Two-sided 5th-order recurrence for `(sigmaHUnit ^ k).val` over all `k : ℤ` (Eq. (348)). -/
theorem sigmaHUnit_recurrence (k : ℤ) :
    (sigmaHUnit ^ (k + 5)).val =
      (2 : ℤ) • (sigmaHUnit ^ (k + 4)).val + (2 : ℤ) • (sigmaHUnit ^ (k + 3)).val -
      (2 : ℤ) • (sigmaHUnit ^ (k + 2)).val - (2 : ℤ) • (sigmaHUnit ^ (k + 1)).val +
      (sigmaHUnit ^ k).val := by
  have hmul := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℤ ↦ (sigmaHUnit ^ k).val * X)
    sigmaHMat_recurrence
  have hpow (m : ℕ) : (sigmaHUnit ^ k).val * sigmaHMat ^ m = (sigmaHUnit ^ (k + (m : ℤ))).val := by
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, sigmaHUnit_val]
  have hpow1 : (sigmaHUnit ^ k).val * sigmaHMat = (sigmaHUnit ^ (k + 1)).val := by
    simpa only [pow_one, Nat.cast_one] using hpow 1
  rw [mul_add, mul_sub, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, mul_one, hpow 5, hpow 4, hpow 3, hpow 2, hpow1] at hmul
  exact hmul

/-! ### Characteristic polynomial, eigenvalues, and Lucas/trigonometric basis -/

/-- Quadratic-factor splitting of the hyperbolic characteristic polynomial over `ℝ` (Eq. (352)):
`X^5 - 2 X^4 - 2 X^3 + 2 X^2 + 2 X - 1 = (X - 1)(X^2 - p₁ X + 1)(X^2 - p₂ X + 1)` with
`p₁ = (1 + √21)/2`, `p₂ = (1 - √21)/2`. -/
theorem sigmaHCharPoly_factor :
    (Polynomial.X ^ 5 - Polynomial.C (2 : ℝ) * Polynomial.X ^ 4 -
      Polynomial.C (2 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (2 : ℝ) * Polynomial.X - 1 : Polynomial ℝ) =
      (Polynomial.X - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((1 + Real.sqrt 21) / 2) * Polynomial.X + 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((1 - Real.sqrt 21) / 2) * Polynomial.X + 1) := by
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hc : Polynomial.C ((1 + Real.sqrt 21) / 2) * Polynomial.C ((1 - Real.sqrt 21) / 2) =
      Polynomial.C (-5 : ℝ) := by
    rw [← Polynomial.C_mul]
    congr 1
    linear_combination -hsq / 4
  have hsum : Polynomial.C ((1 + Real.sqrt 21) / 2) + Polynomial.C ((1 - Real.sqrt 21) / 2) =
      (1 : Polynomial ℝ) := by
    rw [← Polynomial.C_add, show (1 + Real.sqrt 21) / 2 + (1 - Real.sqrt 21) / 2 = 1 by ring,
      Polynomial.C_1]
  have hq :
      (Polynomial.X ^ 2 - Polynomial.C ((1 + Real.sqrt 21) / 2) * Polynomial.X + 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((1 - Real.sqrt 21) / 2) * Polynomial.X + 1) =
        Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 -
          Polynomial.X + 1 := by
    calc
      (Polynomial.X ^ 2 - Polynomial.C ((1 + Real.sqrt 21) / 2) * Polynomial.X + 1) *
          (Polynomial.X ^ 2 - Polynomial.C ((1 - Real.sqrt 21) / 2) * Polynomial.X + 1)
        = Polynomial.X ^ 4 -
            (Polynomial.C ((1 + Real.sqrt 21) / 2) + Polynomial.C ((1 - Real.sqrt 21) / 2)) *
              Polynomial.X ^ 3 +
            (2 + Polynomial.C ((1 + Real.sqrt 21) / 2) * Polynomial.C ((1 - Real.sqrt 21) / 2)) *
              Polynomial.X ^ 2 -
            (Polynomial.C ((1 + Real.sqrt 21) / 2) + Polynomial.C ((1 - Real.sqrt 21) / 2)) *
              Polynomial.X + 1 := by ring
      _ = Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C (3 : ℝ) * Polynomial.X ^ 2 -
            Polynomial.X + 1 := by
          rw [hsum, hc]
          rw [show (2 + Polynomial.C (-5 : ℝ) : Polynomial ℝ) = -Polynomial.C (3 : ℝ) by
            rw [← Polynomial.C_ofNat 2, ← Polynomial.C_add, ← Polynomial.C_neg]; norm_num]
          ring
  have hc2 : Polynomial.C (2 : ℝ) = 2 := by rw [← Polynomial.C_ofNat 2]
  have hc3 : Polynomial.C (3 : ℝ) = 3 := by rw [← Polynomial.C_ofNat 3]
  rw [mul_assoc, hq, hc2, hc3]
  ring

/-- The five complex roots `λ₁, …, λ₅` from Eq. (356). -/
noncomputable def hypEig (j : Fin 5) : ℂ :=
  match j with
  | 0 => 1
  | 1 => ((1 + Real.sqrt 21 + Real.sqrt (2 * Real.sqrt 21 + 6)) / 4 : ℝ)
  | 2 => ((1 + Real.sqrt 21 - Real.sqrt (2 * Real.sqrt 21 + 6)) / 4 : ℝ)
  | 3 => ((1 - Real.sqrt 21 : ℝ) / 4 : ℂ) +
      Complex.I * ((Real.sqrt (2 * Real.sqrt 21 - 6) : ℝ) / 4 : ℂ)
  | 4 => ((1 - Real.sqrt 21 : ℝ) / 4 : ℂ) -
      Complex.I * ((Real.sqrt (2 * Real.sqrt 21 - 6) : ℝ) / 4 : ℂ)

/-- Auxiliary constant `μ_+ = √((√21 + 3) / 2)` (Eq. (425)). -/
noncomputable def hypMuPlus : ℝ := Real.sqrt ((Real.sqrt 21 + 3) / 2)
/-- Auxiliary constant `μ_- = √((√21 - 3) / 2)` (Eq. (425)). -/
noncomputable def hypMuMinus : ℝ := Real.sqrt ((Real.sqrt 21 - 3) / 2)
/-- Auxiliary constant `φ_+ = √(2 √21 + 3)` (Eq. (426), printed `\mu_+` typo). -/
noncomputable def hypVarphiPlus : ℝ := Real.sqrt (2 * Real.sqrt 21 + 3)
/-- Auxiliary constant `φ_- = √(2 √21 - 3)` (Eq. (426), printed `\mu_-` typo). -/
noncomputable def hypVarphiMinus : ℝ := Real.sqrt (2 * Real.sqrt 21 - 3)
/-- Auxiliary constant `θ_+ = √((21 + √21) / 2)` (Eq. (427)). -/
noncomputable def hypThetaPlus : ℝ := Real.sqrt ((21 + Real.sqrt 21) / 2)
/-- Auxiliary constant `θ_- = √((21 - √21) / 2)` (Eq. (427)). -/
noncomputable def hypThetaMinus : ℝ := Real.sqrt ((21 - Real.sqrt 21) / 2)
/-- Auxiliary constant `τ_+ = √(25 + 4 √21)` (Eq. (428)). -/
noncomputable def hypTauPlus : ℝ := Real.sqrt (25 + 4 * Real.sqrt 21)
/-- Auxiliary constant `τ_- = √(25 - 4 √21)` (Eq. (428)). -/
noncomputable def hypTauMinus : ℝ := Real.sqrt (25 - 4 * Real.sqrt 21)

private lemma sqrt21_bounds : (4 : ℝ) < Real.sqrt 21 ∧ Real.sqrt 21 < 5 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma hypEig_vieta :
    (hypEig 1 + hypEig 2 = (((1 + Real.sqrt 21) / 2 : ℝ) : ℂ) ∧ hypEig 1 * hypEig 2 = 1) ∧
    (hypEig 3 + hypEig 4 = (((1 - Real.sqrt 21) / 2 : ℝ) : ℂ) ∧ hypEig 3 * hypEig 4 = 1) := by
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hgt4 := sqrt21_bounds.1
  have hsq_p : Real.sqrt (2 * Real.sqrt 21 + 6) ^ 2 = 2 * Real.sqrt 21 + 6 :=
    Real.sq_sqrt (by linarith)
  have hsq_m : Real.sqrt (2 * Real.sqrt 21 - 6) ^ 2 = 2 * Real.sqrt 21 - 6 :=
    Real.sq_sqrt (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [hypEig]; push_cast; ring
  · dsimp [hypEig]
    norm_cast
    linear_combination ((1 : ℝ) / 16) * hs21 - ((1 : ℝ) / 16) * hsq_p
  · dsimp [hypEig]; push_cast; ring
  · dsimp [hypEig]
    have hsq_pC : (Real.sqrt 21 : ℂ) ^ 2 = 21 := by exact_mod_cast hs21
    have hsq_mC : (Real.sqrt (2 * Real.sqrt 21 - 6) : ℂ) ^ 2 =
        2 * (Real.sqrt 21 : ℂ) - 6 := by
      exact_mod_cast hsq_m
    calc
      (((1 - Real.sqrt 21 : ℝ) / 4 : ℂ) +
          Complex.I * ((Real.sqrt (2 * Real.sqrt 21 - 6) : ℝ) / 4 : ℂ)) *
        (((1 - Real.sqrt 21 : ℝ) / 4 : ℂ) -
          Complex.I * ((Real.sqrt (2 * Real.sqrt 21 - 6) : ℝ) / 4 : ℂ))
        = (1 - 2 * (Real.sqrt 21 : ℂ) + (Real.sqrt 21 : ℂ) ^ 2 -
            Complex.I ^ 2 * (Real.sqrt (2 * Real.sqrt 21 - 6) : ℂ) ^ 2) / 16 := by
            push_cast; ring
      _ = (1 - 2 * (Real.sqrt 21 : ℂ) + 21 + (2 * (Real.sqrt 21 : ℂ) - 6)) / 16 := by
            rw [Complex.I_sq, hsq_pC, hsq_mC]; ring
      _ = 1 := by ring

/-- All five complex roots `hypEig j` (`j : Fin 5`) satisfy Eq. (352). -/
theorem sigmaHCharPoly_roots (j : Fin 5) :
    hypEig j ^ 5 - 2 * hypEig j ^ 4 - 2 * hypEig j ^ 3 +
      2 * hypEig j ^ 2 + 2 * hypEig j - 1 = 0 := by
  have hfac := congrArg (Polynomial.eval (hypEig j) ∘ Polynomial.map (algebraMap ℝ ℂ))
    sigmaHCharPoly_factor
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap] at hfac
  have hv1 := hypEig_vieta.1
  have hv2 := hypEig_vieta.2
  push_cast at hfac hv1 hv2
  rw [hfac]
  fin_cases j
  · dsimp [hypEig]; ring
  · have hq : hypEig 1 ^ 2 - (1 + (Real.sqrt 21 : ℂ)) / 2 * hypEig 1 + 1 = 0 := by
      rw [← hv1.1, ← hv1.2]; ring
    dsimp only; rw [show (⟨1, by omega⟩ : Fin 5) = 1 by rfl, hq]; ring
  · have hq : hypEig 2 ^ 2 - (1 + (Real.sqrt 21 : ℂ)) / 2 * hypEig 2 + 1 = 0 := by
      rw [← hv1.1, ← hv1.2]; ring
    dsimp only; rw [show (⟨2, by omega⟩ : Fin 5) = 2 by rfl, hq]; ring
  · have hq : hypEig 3 ^ 2 - (1 - (Real.sqrt 21 : ℂ)) / 2 * hypEig 3 + 1 = 0 := by
      rw [← hv2.1, ← hv2.2]; ring
    dsimp only; rw [show (⟨3, by omega⟩ : Fin 5) = 3 by rfl, hq]; ring
  · have hq : hypEig 4 ^ 2 - (1 - (Real.sqrt 21 : ℂ)) / 2 * hypEig 4 + 1 = 0 := by
      rw [← hv2.1, ← hv2.2]; ring
    dsimp only; rw [show (⟨4, by omega⟩ : Fin 5) = 4 by rfl, hq]; ring

/-- Real hyperbolic basis sequence `Λ₂^k` expressed on `LinearRecurrence.lucasUZ`. -/
noncomputable def hypLambda2 (k : ℤ) : ℝ :=
  (hypMuPlus / Real.sqrt 21) * LinearRecurrence.lucasUZ ((1 + Real.sqrt 21) / 2) 1 k

/-- Real hyperbolic basis sequence `Λ₃^k` expressed on `LinearRecurrence.lucasVZ`. -/
noncomputable def hypLambda3 (k : ℤ) : ℝ :=
  (1 / Real.sqrt 21) * LinearRecurrence.lucasVZ ((1 + Real.sqrt 21) / 2) 1 k

/-- Real hyperbolic basis sequence `Λ₄^k` expressed on `LinearRecurrence.lucasUZ`. -/
noncomputable def hypLambda4 (k : ℤ) : ℝ :=
  (hypMuMinus / (2 * Real.sqrt 21)) * LinearRecurrence.lucasUZ ((1 - Real.sqrt 21) / 2) 1 k

/-- Real hyperbolic basis sequence `Λ₅^k` expressed on `LinearRecurrence.lucasVZ`. -/
noncomputable def hypLambda5 (k : ℤ) : ℝ :=
  (1 / (2 * Real.sqrt 21)) * LinearRecurrence.lucasVZ ((1 - Real.sqrt 21) / 2) 1 k

private lemma lucasUZ_ofReal_one (p : ℝ) (k : ℤ) :
    ((LinearRecurrence.lucasUZ p 1 k : ℝ) : ℂ) = LinearRecurrence.lucasUZ (p : ℂ) 1 k := by
  have hnat (n : ℕ) : ((LinearRecurrence.lucasU p 1 n : ℝ) : ℂ) =
      LinearRecurrence.lucasU (p : ℂ) 1 n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_add_two]
        push_cast
        rw [ih (n + 1) (by omega), ih n (by omega)]
  cases k with
  | ofNat n =>
    change ((LinearRecurrence.lucasUZ p 1 (n : ℤ) : ℝ) : ℂ) =
      LinearRecurrence.lucasUZ (p : ℂ) 1 (n : ℤ)
    rw [LinearRecurrence.lucasUZ_natCast, LinearRecurrence.lucasUZ_natCast, hnat]
  | negSucc n =>
    rw [LinearRecurrence.lucasUZ_def, LinearRecurrence.lucasUZ_def]
    simp only [one_pow, div_one, Complex.ofReal_neg, hnat]

private lemma lucasVZ_ofReal_one (p : ℝ) (k : ℤ) :
    ((LinearRecurrence.lucasVZ p 1 k : ℝ) : ℂ) = LinearRecurrence.lucasVZ (p : ℂ) 1 k := by
  have hnat (n : ℕ) : ((LinearRecurrence.lucasV p 1 n : ℝ) : ℂ) =
      LinearRecurrence.lucasV (p : ℂ) 1 n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two]
        push_cast
        rw [ih (n + 1) (by omega), ih n (by omega)]
  cases k with
  | ofNat n =>
    change ((LinearRecurrence.lucasVZ p 1 (n : ℤ) : ℝ) : ℂ) =
      LinearRecurrence.lucasVZ (p : ℂ) 1 (n : ℤ)
    rw [LinearRecurrence.lucasVZ_natCast, LinearRecurrence.lucasVZ_natCast, hnat]
  | negSucc n =>
    rw [LinearRecurrence.lucasVZ_def, LinearRecurrence.lucasVZ_def]
    simp only [one_pow, div_one, hnat]

/-- Complex eigenvalue-power identities for `Λ₂^k, …, Λ₅^k` matching Eqs. (369–371) for all
`k : ℤ`. -/
theorem hypLambda_eq_complex (k : ℤ) :
    (hypLambda2 k : ℂ) = (hypEig 1 ^ k - hypEig 2 ^ k) / (Real.sqrt 21 : ℂ) ∧
    (hypLambda3 k : ℂ) = (hypEig 1 ^ k + hypEig 2 ^ k) / (Real.sqrt 21 : ℂ) ∧
    (hypLambda4 k : ℂ) =
      Complex.I * (hypEig 4 ^ k - hypEig 3 ^ k) / (2 * (Real.sqrt 21 : ℂ)) ∧
    (hypLambda5 k : ℂ) = (hypEig 4 ^ k + hypEig 3 ^ k) / (2 * (Real.sqrt 21 : ℂ)) := by
  have hgt4 := sqrt21_bounds.1
  have hs21 : (Real.sqrt 21 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 21 ≠ 0)
  have hne1 : hypEig 1 ≠ 0 := by
    dsimp [hypEig]
    exact_mod_cast (by positivity :
      (1 + Real.sqrt 21 + Real.sqrt (2 * Real.sqrt 21 + 6)) / 4 ≠ 0)
  have hne2 : hypEig 2 ≠ 0 := by
    intro hz
    have hprod := hypEig_vieta.1.2
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  have hne3 : hypEig 3 ≠ 0 := by
    intro hz
    have hprod := hypEig_vieta.2.2
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  have hne4 : hypEig 4 ≠ 0 := by
    intro hz
    have hprod := hypEig_vieta.2.2
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  have hdiff12 : hypEig 1 - hypEig 2 = (hypMuPlus : ℂ) := by
    dsimp [hypEig, hypMuPlus]
    have hpos : 0 ≤ Real.sqrt (2 * Real.sqrt 21 + 6) / 2 := by positivity
    have hlhs : (Real.sqrt (2 * Real.sqrt 21 + 6) / 2 : ℝ) =
        Real.sqrt ((Real.sqrt 21 + 3) / 2) := by
      rw [← Real.sqrt_sq hpos, div_pow, Real.sq_sqrt (by linarith)]
      congr 1; ring
    have h12 : ((1 + Real.sqrt 21 + Real.sqrt (2 * Real.sqrt 21 + 6)) / 4 -
        (1 + Real.sqrt 21 - Real.sqrt (2 * Real.sqrt 21 + 6)) / 4 : ℝ) =
        Real.sqrt (2 * Real.sqrt 21 + 6) / 2 := by ring
    exact_mod_cast h12.trans hlhs
  have hdiff34 : hypEig 3 - hypEig 4 = Complex.I * (hypMuMinus : ℂ) := by
    dsimp [hypEig, hypMuMinus]
    have hpos : 0 ≤ Real.sqrt (2 * Real.sqrt 21 - 6) / 2 := by positivity
    have hr : Real.sqrt (2 * Real.sqrt 21 - 6) / 2 = Real.sqrt ((Real.sqrt 21 - 3) / 2) := by
      rw [← Real.sqrt_sq hpos, div_pow, Real.sq_sqrt (by linarith)]
      congr 1; ring
    rw [← hr]
    push_cast
    ring
  have hmu_p_ne : (hypMuPlus : ℂ) ≠ 0 := by
    dsimp [hypMuPlus]
    exact_mod_cast (by positivity : Real.sqrt ((Real.sqrt 21 + 3) / 2) ≠ 0)
  have hmu_m_ne : (hypMuMinus : ℂ) ≠ 0 := by
    dsimp [hypMuMinus]
    have hm_pos : 0 < (Real.sqrt 21 - 3) / 2 := by linarith
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hm_pos))
  have h12_ne : hypEig 1 ≠ hypEig 2 := by
    intro heq
    rw [heq, sub_self] at hdiff12
    exact hmu_p_ne hdiff12.symm
  have h34_ne : hypEig 3 ≠ hypEig 4 := by
    intro heq
    rw [heq, sub_self] at hdiff34
    exact mul_ne_zero Complex.I_ne_zero hmu_m_ne hdiff34.symm
  have hu1 := LinearRecurrence.lucasUZ_eq_div_zpow hne1 hne2 h12_ne k
  have hv1 := LinearRecurrence.lucasVZ_eq_add_zpow hne1 hne2 k
  have hu2 := LinearRecurrence.lucasUZ_eq_div_zpow hne3 hne4 h34_ne k
  have hv2 := LinearRecurrence.lucasVZ_eq_add_zpow hne3 hne4 k
  rw [hypEig_vieta.1.1, hypEig_vieta.1.2] at hu1 hv1
  rw [hypEig_vieta.2.1, hypEig_vieta.2.2] at hu2 hv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [hypLambda2]
    rw [Complex.ofReal_mul, lucasUZ_ofReal_one, hu1, hdiff12]
    push_cast
    field_simp [hs21, hmu_p_ne]
  · dsimp [hypLambda3]
    rw [Complex.ofReal_mul, lucasVZ_ofReal_one, hv1]
    push_cast
    ring
  · dsimp [hypLambda4]
    rw [Complex.ofReal_mul, lucasUZ_ofReal_one, hu2, hdiff34]
    push_cast
    field_simp [hs21, hmu_m_ne]
    rw [show hypEig 3 ^ k - hypEig 4 ^ k =
        Complex.I * (Complex.I * (hypEig 4 ^ k - hypEig 3 ^ k)) by
      linear_combination -(hypEig 4 ^ k - hypEig 3 ^ k) * Complex.I_sq]
    ring
  · dsimp [hypLambda5]
    rw [Complex.ofReal_mul, lucasVZ_ofReal_one, hv2]
    push_cast
    ring

/-! ### Algebraic square-root reductions and closed-form hyperbolic orbit `σ_h^k(α)` -/

private lemma hyp_sqrt_identities :
    hypMuPlus ^ 2 = (Real.sqrt 21 + 3) / 2 ∧
    hypMuMinus ^ 2 = (Real.sqrt 21 - 3) / 2 ∧
    hypMuPlus * hypMuMinus = Real.sqrt 3 ∧
    hypVarphiPlus * hypMuPlus = (9 + Real.sqrt 21) / 2 ∧
    hypVarphiMinus * hypMuMinus = (9 - Real.sqrt 21) / 2 ∧
    Real.sqrt 3 * hypVarphiMinus * hypMuPlus ^ 3 = 18 + 3 * Real.sqrt 21 ∧
    Real.sqrt 3 * hypVarphiPlus * hypMuMinus ^ 3 = 18 - 3 * Real.sqrt 21 ∧
    hypTauMinus * hypMuPlus ^ 4 = (33 + 9 * Real.sqrt 21) / 2 ∧
    hypTauPlus * hypMuMinus ^ 4 = (9 * Real.sqrt 21 - 33) / 2 ∧
    hypThetaPlus ^ 2 = (21 + Real.sqrt 21) / 2 ∧
    hypThetaMinus ^ 2 = (21 - Real.sqrt 21) / 2 := by
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt4 := sqrt21_bounds.1
  have hlt5 := sqrt21_bounds.2
  have hmp2 : hypMuPlus ^ 2 = (Real.sqrt 21 + 3) / 2 :=
    Real.sq_sqrt (by linarith)
  have hmm2 : hypMuMinus ^ 2 = (Real.sqrt 21 - 3) / 2 :=
    Real.sq_sqrt (by linarith)
  have hvp2 : hypVarphiPlus ^ 2 = 2 * Real.sqrt 21 + 3 :=
    Real.sq_sqrt (by linarith)
  have hvm2 : hypVarphiMinus ^ 2 = 2 * Real.sqrt 21 - 3 :=
    Real.sq_sqrt (by linarith)
  have htp2 : hypThetaPlus ^ 2 = (21 + Real.sqrt 21) / 2 :=
    Real.sq_sqrt (by linarith)
  have htm2 : hypThetaMinus ^ 2 = (21 - Real.sqrt 21) / 2 :=
    Real.sq_sqrt (by linarith)
  have htaup2 : hypTauPlus ^ 2 = 25 + 4 * Real.sqrt 21 :=
    Real.sq_sqrt (by linarith)
  have htaum2 : hypTauMinus ^ 2 = 25 - 4 * Real.sqrt 21 :=
    Real.sq_sqrt (by linarith)
  have hmp_nonneg : 0 ≤ hypMuPlus := Real.sqrt_nonneg _
  have hmm_nonneg : 0 ≤ hypMuMinus := Real.sqrt_nonneg _
  have hvp_nonneg : 0 ≤ hypVarphiPlus := Real.sqrt_nonneg _
  have hvm_nonneg : 0 ≤ hypVarphiMinus := Real.sqrt_nonneg _
  have htp_nonneg : 0 ≤ hypTauPlus := Real.sqrt_nonneg _
  have htm_nonneg : 0 ≤ hypTauMinus := Real.sqrt_nonneg _
  have hs3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h_mm : hypMuPlus * hypMuMinus = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (mul_nonneg hmp_nonneg hmm_nonneg),
      ← Real.sqrt_sq hs3_nonneg, mul_pow, hmp2, hmm2, hs3]
    congr 1; linear_combination hs21 / 4
  have h_vp : hypVarphiPlus * hypMuPlus = (9 + Real.sqrt 21) / 2 := by
    rw [← Real.sqrt_sq (mul_nonneg hvp_nonneg hmp_nonneg),
      ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (9 + Real.sqrt 21) / 2), mul_pow, hvp2, hmp2]
    congr 1; linear_combination (3 : ℝ) / 4 * hs21
  have h_vm : hypVarphiMinus * hypMuMinus = (9 - Real.sqrt 21) / 2 := by
    rw [← Real.sqrt_sq (mul_nonneg hvm_nonneg hmm_nonneg),
      ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (9 - Real.sqrt 21) / 2), mul_pow, hvm2, hmm2]
    congr 1; linear_combination (3 : ℝ) / 4 * hs21
  have h_3vp : Real.sqrt 3 * hypVarphiMinus * hypMuPlus ^ 3 = 18 + 3 * Real.sqrt 21 := by
    have hpos : 0 ≤ Real.sqrt 3 * hypVarphiMinus * hypMuPlus ^ 3 :=
      mul_nonneg (mul_nonneg hs3_nonneg hvm_nonneg) (pow_nonneg hmp_nonneg 3)
    rw [← Real.sqrt_sq hpos, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 18 + 3 * Real.sqrt 21),
      mul_pow, mul_pow, hs3, hvm2, show (hypMuPlus ^ 3) ^ 2 = (hypMuPlus ^ 2) ^ 3 by ring, hmp2]
    congr 1
    linear_combination
      ((3 : ℝ) / 4 * Real.sqrt 21 ^ 2 + 45 / 8 * Real.sqrt 21 + 135 / 8) * hs21
  have h_3vm : Real.sqrt 3 * hypVarphiPlus * hypMuMinus ^ 3 = 18 - 3 * Real.sqrt 21 := by
    have hpos : 0 ≤ Real.sqrt 3 * hypVarphiPlus * hypMuMinus ^ 3 :=
      mul_nonneg (mul_nonneg hs3_nonneg hvp_nonneg) (pow_nonneg hmm_nonneg 3)
    rw [← Real.sqrt_sq hpos, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 18 - 3 * Real.sqrt 21),
      mul_pow, mul_pow, hs3, hvp2, show (hypMuMinus ^ 3) ^ 2 = (hypMuMinus ^ 2) ^ 3 by ring, hmm2]
    congr 1
    linear_combination
      ((3 : ℝ) / 4 * Real.sqrt 21 ^ 2 - 45 / 8 * Real.sqrt 21 + 135 / 8) * hs21
  have h_tm : hypTauMinus * hypMuPlus ^ 4 = (33 + 9 * Real.sqrt 21) / 2 := by
    have hpos : 0 ≤ hypTauMinus * hypMuPlus ^ 4 :=
      mul_nonneg htm_nonneg (pow_nonneg hmp_nonneg 4)
    rw [← Real.sqrt_sq hpos, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (33 + 9 * Real.sqrt 21) / 2),
      mul_pow, htaum2, show (hypMuPlus ^ 4) ^ 2 = (hypMuPlus ^ 2) ^ 4 by ring, hmp2]
    congr 1
    linear_combination
      (-(1 : ℝ) / 4 * Real.sqrt 21 ^ 3 - 23 / 16 * Real.sqrt 21 ^ 2 + 111 / 16) * hs21
  refine ⟨hmp2, hmm2, h_mm, h_vp, h_vm, h_3vp, h_3vm, h_tm, ?_, htp2, htm2⟩
  · have hpos : 0 ≤ hypTauPlus * hypMuMinus ^ 4 :=
      mul_nonneg htp_nonneg (pow_nonneg hmm_nonneg 4)
    rw [← Real.sqrt_sq hpos,
      ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (9 * Real.sqrt 21 - 33) / 2),
      mul_pow, htaup2, show (hypMuMinus ^ 4) ^ 2 = (hypMuMinus ^ 2) ^ 4 by ring, hmm2]
    congr 1
    linear_combination
      ((1 : ℝ) / 4 * Real.sqrt 21 ^ 3 - 23 / 16 * Real.sqrt 21 ^ 2 + 111 / 16) * hs21

/-- Repaired closed-form hyperbolic coefficients `b_ν^μ(k)` (`k : ℤ`) from Eqs. (375–423),
removing the spurious `1/√21` factors in `b_1^n`, `b_2^q`, `b_2^m`, and `b_2^n`. -/
noncomputable def sigmaHClosedCoeffs (k : ℤ) (p q l m n : ℤ) : Fin 5 → ℝ :=
  let L2 := hypLambda2 k
  let L3 := hypLambda3 k
  let L4 := hypLambda4 k
  let L5 := hypLambda5 k
  let bm1 : ℝ :=
    (L3 - 2 * L5) * (p : ℝ) +
    ((hypMuMinus * (hypMuMinus * L3 + 2 * L4) + hypMuPlus * (L2 + 2 * hypMuPlus * L5)) / 2) *
      (q : ℝ) +
    ((hypVarphiPlus * L2 + 3 * L3 - 2 * hypVarphiMinus * L4 - 6 * L5) / 2) * (l : ℝ) +
    ((Real.sqrt 3 * hypMuMinus ^ 3 * L2 + 3 * L3 +
        2 * Real.sqrt 3 * hypMuPlus ^ 3 * L4 - 6 * L5) / 6) * (m : ℝ) +
    (-hypMuPlus * L2 - L3 - 2 * hypMuMinus * L4 + 2 * L5) * (n : ℝ)
  let b0 : ℝ :=
    (-1 - hypMuPlus * L2 / 2 + hypMuPlus ^ 4 * L3 / 6 - hypMuMinus * L4 -
        hypMuMinus ^ 4 * L5 / 3) * (p : ℝ) +
    (hypMuPlus * L2 + 2 * hypMuMinus * L4) * (q : ℝ) +
    ((hypMuPlus ^ 2 * (Real.sqrt 3 * hypVarphiMinus * L2 + 3 * L3) -
        2 * hypMuMinus ^ 2 * (Real.sqrt 3 * hypVarphiPlus * L4 - 3 * L5)) / 6) * (l : ℝ) +
    (L3 - 2 * L5) * (m : ℝ) +
    (-hypMuPlus ^ 3 * L2 / 2 - L3 / 2 + hypMuMinus ^ 3 * L4 + L5) * (n : ℝ)
  let b1 : ℝ :=
    (-1 + (-Real.sqrt 21 * hypMuPlus * L2 + hypMuPlus ^ 4 * L3 +
        2 * Real.sqrt 21 * hypMuMinus * L4 - 2 * hypMuMinus ^ 4 * L5) / 6) * (p : ℝ) +
    (hypVarphiPlus * L2 / 2 - L3 / 2 - hypVarphiMinus * L4 + L5) * (q : ℝ) +
    (hypMuPlus * L2 + L3 + 2 * hypMuMinus * L4 - 2 * L5) * (l : ℝ) +
    (-(hypMuMinus * L2 - 2 * hypMuPlus * L4) / (2 * Real.sqrt 3) +
        (hypThetaMinus ^ 2 * L3 + 2 * hypThetaPlus ^ 2 * L5) / (2 * Real.sqrt 21)) * (m : ℝ) +
    (-hypTauMinus * hypMuPlus ^ 3 * L2 / 6 + L3 / 2 -
        hypTauPlus * hypMuMinus ^ 3 / 3 * L4 - L5) * (n : ℝ)
  let b2 : ℝ :=
    (-1 + (-hypMuPlus ^ 2 * (hypVarphiPlus * L2 - Real.sqrt 21 * L3) -
        2 * hypMuMinus ^ 2 * (hypVarphiMinus * L4 + Real.sqrt 21 * L5)) / 6) * (p : ℝ) +
    (hypMuPlus * L2 - L3 + 2 * L5 + 2 * hypMuMinus * L4) * (q : ℝ) +
    (hypVarphiPlus * L2 / 2 + L3 / 2 - hypVarphiMinus * L4 - L5) * (l : ℝ) +
    (-hypMuMinus / Real.sqrt 3 * L2 + L3 + 2 * hypMuPlus / Real.sqrt 3 * L4 - 2 * L5) *
      (m : ℝ) +
    (-(hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * L2 - 3 * L3) +
        2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * L4 - 3 * L5)) / (6 * Real.sqrt 21)) * (n : ℝ)
  ![(p : ℝ), bm1, b0, b1, b2]

/-- Closed-form hyperbolic root vector in `Fin 7 → ℝ` for `σ_h^k(α)` (`k : ℤ`). -/
noncomputable def sigmaHClosedRootVec (k : ℤ) (p q l m n : ℤ) : Fin 7 → ℝ :=
  ∑ i : Fin 5, sigmaHClosedCoeffs k p q l m n i • a2ExtSimpleRoot i

private lemma twoSided_orderFive_unique {R : Type*} [CommRing R] (u v : ℤ → R)
    (hu : ∀ k : ℤ, u (k + 5) =
      2 * u (k + 4) + 2 * u (k + 3) - 2 * u (k + 2) - 2 * u (k + 1) + u k)
    (hv : ∀ k : ℤ, v (k + 5) =
      2 * v (k + 4) + 2 * v (k + 3) - 2 * v (k + 2) - 2 * v (k + 1) + v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    ∀ k : ℤ, u k = v k := by
  let d : ℤ → R := fun k ↦ u k - v k
  have hd (k : ℤ) : d (k + 5) =
      2 * d (k + 4) + 2 * d (k + 3) - 2 * d (k + 2) - 2 * d (k + 1) + d k := by
    simp only [d, hu k, hv k]; ring
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hd1 : d 1 = 0 := sub_eq_zero.mpr h1
  have hd2 : d 2 = 0 := sub_eq_zero.mpr h2
  have hd3 : d 3 = 0 := sub_eq_zero.mpr h3
  have hd4 : d 4 = 0 := sub_eq_zero.mpr h4
  have hfwd : ∀ n : ℕ, d n = 0 ∧ d (n + 1) = 0 ∧ d (n + 2) = 0 ∧
      d (n + 3) = 0 ∧ d (n + 4) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨hd0, hd1, hd2, hd3, hd4⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := ih
      refine ⟨by push_cast; exact hn1, by push_cast; rw [add_assoc]; exact hn2,
        by push_cast; rw [add_assoc]; exact hn3, by push_cast; rw [add_assoc]; exact hn4, ?_⟩
      have hstep := hd n
      rw [show ((n + 1 : ℕ) : ℤ) + 4 = (n : ℤ) + 5 by push_cast; ring,
        hstep, hn0, hn1, hn2, hn3, hn4]
      ring
  have hbwd : ∀ n : ℕ, d (-n) = 0 ∧ d (-n + 1) = 0 ∧ d (-n + 2) = 0 ∧
      d (-n + 3) = 0 ∧ d (-n + 4) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨hd0, hd1, hd2, hd3, hd4⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := ih
      have h1' : -(n + 1 : ℕ) + 1 = -(n : ℤ) := by push_cast; ring
      have h2' : -(n + 1 : ℕ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
      have h3' : -(n + 1 : ℕ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
      have h4' : -(n + 1 : ℕ) + 4 = -(n : ℤ) + 3 := by push_cast; ring
      have h5' : -(n + 1 : ℕ) + 5 = -(n : ℤ) + 4 := by push_cast; ring
      have hstep := hd (-(n + 1 : ℕ))
      rw [h5', h4', h3', h2', h1', hn4, hn3, hn2, hn1, hn0] at hstep
      refine ⟨?_, h1' ▸ hn0, h2' ▸ hn1, h3' ▸ hn2, h4' ▸ hn3⟩
      linear_combination -hstep
  intro k
  refine sub_eq_zero.mp ?_
  cases k with
  | ofNat n => exact (hfwd n).1
  | negSucc n => exact (hbwd (n + 1)).1

private lemma lucas_shift_orderFive (a0 a1 a2 a3 a4 : ℝ) (k : ℤ) :
    let p1 := (1 + Real.sqrt 21) / 2
    let p2 := (1 - Real.sqrt 21) / 2
    let f : ℤ → ℝ := fun j ↦
      a0 + a1 * lucasUZ p1 1 j + a2 * lucasVZ p1 1 j +
        a3 * lucasUZ p2 1 j + a4 * lucasVZ p2 1 j
    f (k + 5) = 2 * f (k + 4) + 2 * f (k + 3) - 2 * f (k + 2) - 2 * f (k + 1) + f k := by
  intro p1 p2 f
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h1s : p1 + p2 = 1 := by dsimp [p1, p2]; ring
  have h1p : p1 * p2 = -5 := by dsimp [p1, p2]; linear_combination -hs21 / 4
  have hrec (p : ℝ) (g : ℤ → ℝ) (hg : ∀ j : ℤ, g (j + 2) = p * g (j + 1) - g j)
      (q : ℝ) (hpq : p + q = 1) (hpqm : p * q = -5) :
      g (k + 5) - 2 * g (k + 4) - 2 * g (k + 3) + 2 * g (k + 2) + 2 * g (k + 1) - g k = 0 := by
    have h2 := hg k
    have h3 : g (k + 3) = p * g (k + 2) - g (k + 1) := by
      rw [show k + 3 = (k + 1) + 2 by ring, show k + 2 = (k + 1) + 1 by ring]
      exact hg (k + 1)
    have h4 : g (k + 4) = p * g (k + 3) - g (k + 2) := by
      rw [show k + 4 = (k + 2) + 2 by ring, show k + 3 = (k + 2) + 1 by ring]
      exact hg (k + 2)
    have h5 : g (k + 5) = p * g (k + 4) - g (k + 3) := by
      rw [show k + 5 = (k + 3) + 2 by ring, show k + 4 = (k + 3) + 1 by ring]
      exact hg (k + 3)
    have hq' : p ^ 2 = p + 5 := by linear_combination p * hpq - hpqm
    linear_combination h5 + (p - 2) * h4 + (p ^ 2 - 2 * p - 3) * h3 +
      (p ^ 3 - 2 * p ^ 2 - 4 * p + 4) * h2 +
      ((p ^ 2 - p - 1) * g (k + 1) - (p - 1) * g k) * hq'
  have hu1 := hrec p1 (lucasUZ p1 1)
    (fun j ↦ by simpa only [one_mul] using lucasUZ_add_two (p := p1) one_ne_zero j) p2 h1s h1p
  have hv1 := hrec p1 (lucasVZ p1 1)
    (fun j ↦ by simpa only [one_mul] using lucasVZ_add_two (p := p1) one_ne_zero j) p2 h1s h1p
  have hu2 := hrec p2 (lucasUZ p2 1)
    (fun j ↦ by simpa only [one_mul] using lucasUZ_add_two (p := p2) one_ne_zero j)
    p1 (by linarith) (by linarith)
  have hv2 := hrec p2 (lucasVZ p2 1)
    (fun j ↦ by simpa only [one_mul] using lucasVZ_add_two (p := p2) one_ne_zero j)
    p1 (by linarith) (by linarith)
  dsimp [f]
  linear_combination a1 * hu1 + a2 * hv1 + a3 * hu2 + a4 * hv2

private lemma sigmaHClosedCoeffs_eq_reduced (k : ℤ) (p q l m n : ℤ) :
    let U1 := lucasUZ ((1 + Real.sqrt 21) / 2) 1 k
    let V1 := lucasVZ ((1 + Real.sqrt 21) / 2) 1 k
    let U2 := lucasUZ ((1 - Real.sqrt 21) / 2) 1 k
    let V2 := lucasVZ ((1 - Real.sqrt 21) / 2) 1 k
    let s21 := Real.sqrt 21
    let bm1' :=
      (s21 / 21 * V1 - s21 / 21 * V2) * (p : ℝ) +
      ((s21 / 28 + 1 / 4) * U1 + (1 / 4 - s21 / 28) * V1 +
        (1 / 4 - s21 / 28) * U2 + (s21 / 28 + 1 / 4) * V2) * (q : ℝ) +
      ((1 / 4 + 3 * s21 / 28) * U1 + s21 / 14 * V1 +
        (1 / 4 - 3 * s21 / 28) * U2 - s21 / 14 * V2) * (l : ℝ) +
      ((1 / 4 - s21 / 28) * U1 + s21 / 42 * V1 +
        (s21 / 28 + 1 / 4) * U2 - s21 / 42 * V2) * (m : ℝ) +
      ((-1 / 2 - s21 / 14) * U1 - s21 / 21 * V1 +
        (-1 / 2 + s21 / 14) * U2 + s21 / 21 * V2) * (n : ℝ)
    let b0' :=
      (-1 + (-1 / 4 - s21 / 28) * U1 + (1 / 4 + 5 * s21 / 84) * V1 +
        (-1 / 4 + s21 / 28) * U2 + (1 / 4 - 5 * s21 / 84) * V2) * (p : ℝ) +
      ((s21 / 14 + 1 / 2) * U1 + (1 / 2 - s21 / 14) * U2) * (q : ℝ) +
      ((1 / 2 + s21 / 7) * U1 + (s21 / 28 + 1 / 4) * V1 +
        (1 / 2 - s21 / 7) * U2 + (1 / 4 - s21 / 28) * V2) * (l : ℝ) +
      (s21 / 21 * V1 - s21 / 21 * V2) * (m : ℝ) +
      ((-5 * s21 / 28 - 3 / 4) * U1 - s21 / 42 * V1 +
        (-3 / 4 + 5 * s21 / 28) * U2 + s21 / 42 * V2) * (n : ℝ)
    let b1' :=
      (-1 + (-s21 / 12 - 1 / 4) * U1 + (1 / 4 + 5 * s21 / 84) * V1 +
        (-1 / 4 + s21 / 12) * U2 + (1 / 4 - 5 * s21 / 84) * V2) * (p : ℝ) +
      ((1 / 4 + 3 * s21 / 28) * U1 - s21 / 42 * V1 +
        (1 / 4 - 3 * s21 / 28) * U2 + s21 / 42 * V2) * (q : ℝ) +
      ((s21 / 14 + 1 / 2) * U1 + s21 / 21 * V1 +
        (1 / 2 - s21 / 14) * U2 - s21 / 21 * V2) * (l : ℝ) +
      ((-s21 / 42) * U1 + (1 / 4 - s21 / 84) * V1 +
        (s21 / 42) * U2 + (s21 / 84 + 1 / 4) * V2) * (m : ℝ) +
      ((-3 / 4 - 11 * s21 / 84) * U1 + s21 / 42 * V1 +
        (-3 / 4 + 11 * s21 / 84) * U2 - s21 / 42 * V2) * (n : ℝ)
    let b2' :=
      (-1 + (-1 / 2 - 2 * s21 / 21) * U1 + (1 / 4 + s21 / 12) * V1 +
        (-1 / 2 + 2 * s21 / 21) * U2 + (1 / 4 - s21 / 12) * V2) * (p : ℝ) +
      ((s21 / 14 + 1 / 2) * U1 - s21 / 21 * V1 +
        (1 / 2 - s21 / 14) * U2 + s21 / 21 * V2) * (q : ℝ) +
      ((1 / 4 + 3 * s21 / 28) * U1 + s21 / 42 * V1 +
        (1 / 4 - 3 * s21 / 28) * U2 - s21 / 42 * V2) * (l : ℝ) +
      ((-s21 / 21) * U1 + s21 / 21 * V1 +
        (s21 / 21) * U2 - s21 / 21 * V2) * (m : ℝ) +
      ((-3 / 4 - 13 * s21 / 84) * U1 + (s21 / 84 + 1 / 4) * V1 +
        (-3 / 4 + 13 * s21 / 84) * U2 + (1 / 4 - s21 / 84) * V2) * (n : ℝ)
    sigmaHClosedCoeffs k p q l m n 0 = (p : ℝ) ∧
      sigmaHClosedCoeffs k p q l m n 1 = bm1' ∧
      sigmaHClosedCoeffs k p q l m n 2 = b0' ∧
      sigmaHClosedCoeffs k p q l m n 3 = b1' ∧
      sigmaHClosedCoeffs k p q l m n 4 = b2' := by
  intro U1 V1 U2 V2 s21 bm1' b0' b1' b2'
  have hsq : s21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs21_ne : s21 ≠ 0 := by dsimp [s21]; positivity
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  obtain ⟨hmp2, hmm2, h_mm, h_vp, h_vm, h_3vp, h_3vm, h_tm, h_tp, htp2, htm2⟩ :=
    hyp_sqrt_identities
  have hmp4 : hypMuPlus ^ 4 = (15 + 3 * s21) / 2 := by
    calc hypMuPlus ^ 4 = (hypMuPlus ^ 2) ^ 2 := by ring
      _ = ((s21 + 3) / 2) ^ 2 := by rw [hmp2]
      _ = (15 + 3 * s21) / 2 := by linear_combination hsq / 4
  have hmm4 : hypMuMinus ^ 4 = (15 - 3 * s21) / 2 := by
    calc hypMuMinus ^ 4 = (hypMuMinus ^ 2) ^ 2 := by ring
      _ = ((s21 - 3) / 2) ^ 2 := by rw [hmm2]
      _ = (15 - 3 * s21) / 2 := by linear_combination hsq / 4
  have hvp_mp3 : hypVarphiPlus * hypMuPlus ^ 3 = (9 + s21) * (s21 + 3) / 4 := by
    calc hypVarphiPlus * hypMuPlus ^ 3 = (hypVarphiPlus * hypMuPlus) * hypMuPlus ^ 2 := by ring
      _ = (9 + s21) * (s21 + 3) / 4 := by rw [h_vp, hmp2]; ring
  have hvm_mm3 : hypVarphiMinus * hypMuMinus ^ 3 = (9 - s21) * (s21 - 3) / 4 := by
    calc hypVarphiMinus * hypMuMinus ^ 3 = (hypVarphiMinus * hypMuMinus) * hypMuMinus ^ 2 := by ring
      _ = (9 - s21) * (s21 - 3) / 4 := by rw [h_vm, hmm2]; ring
  dsimp only [sigmaHClosedCoeffs, hypLambda2, hypLambda3, hypLambda4, hypLambda5]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [bm1']
    have cp : 1 / s21 * V1 - 2 * (1 / (2 * s21) * V2) = s21 / 21 * V1 - s21 / 21 * V2 := by
      dsimp only [s21] at *; field_simp [hs21_ne]; linear_combination (V2 - V1) * hsq
    have cq : (hypMuMinus * (hypMuMinus * (1 / s21 * V1) +
        2 * (hypMuMinus / (2 * s21) * U2)) +
        hypMuPlus * (hypMuPlus / s21 * U1 + 2 * hypMuPlus * (1 / (2 * s21) * V2))) / 2 =
        (s21 / 28 + 1 / 4) * U1 + (1 / 4 - s21 / 28) * V1 +
          (1 / 4 - s21 / 28) * U2 + (s21 / 28 + 1 / 4) * V2 := by
      have lhs_eq :
          (hypMuMinus * (hypMuMinus * (1 / s21 * V1) + 2 * (hypMuMinus / (2 * s21) * U2)) +
            hypMuPlus * (hypMuPlus / s21 * U1 + 2 * hypMuPlus * (1 / (2 * s21) * V2))) / 2 =
            (hypMuMinus ^ 2 * (V1 + U2) + hypMuPlus ^ 2 * (U1 + V2)) / (2 * s21) := by ring
      rw [lhs_eq, hmm2, hmp2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cl : (hypVarphiPlus * (hypMuPlus / s21 * U1) + 3 * (1 / s21 * V1) -
        2 * hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) -
        6 * (1 / (2 * s21) * V2)) / 2 =
        (1 / 4 + 3 * s21 / 28) * U1 + s21 / 14 * V1 +
          (1 / 4 - 3 * s21 / 28) * U2 - s21 / 14 * V2 := by
      have lhs_eq :
          (hypVarphiPlus * (hypMuPlus / s21 * U1) + 3 * (1 / s21 * V1) -
            2 * hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) -
            6 * (1 / (2 * s21) * V2)) / 2 =
            ((hypVarphiPlus * hypMuPlus) * U1 + 3 * V1 -
              (hypVarphiMinus * hypMuMinus) * U2 - 3 * V2) / (2 * s21) := by ring
      rw [lhs_eq, h_vp, h_vm]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cm : (Real.sqrt 3 * hypMuMinus ^ 3 * (hypMuPlus / s21 * U1) + 3 * (1 / s21 * V1) +
        2 * Real.sqrt 3 * hypMuPlus ^ 3 * (hypMuMinus / (2 * s21) * U2) -
        6 * (1 / (2 * s21) * V2)) / 6 =
        (1 / 4 - s21 / 28) * U1 + s21 / 42 * V1 +
          (s21 / 28 + 1 / 4) * U2 - s21 / 42 * V2 := by
      have lhs_eq :
          (Real.sqrt 3 * hypMuMinus ^ 3 * (hypMuPlus / s21 * U1) + 3 * (1 / s21 * V1) +
            2 * Real.sqrt 3 * hypMuPlus ^ 3 * (hypMuMinus / (2 * s21) * U2) -
            6 * (1 / (2 * s21) * V2)) / 6 =
            (Real.sqrt 3 * (hypMuPlus * hypMuMinus) *
              (hypMuMinus ^ 2 * U1 + hypMuPlus ^ 2 * U2) + 3 * V1 - 3 * V2) / (6 * s21) := by
        ring
      rw [lhs_eq, h_mm, hmm2, hmp2, show Real.sqrt 3 * Real.sqrt 3 = Real.sqrt 3 ^ 2 by ring, hs3]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cn : -hypMuPlus * (hypMuPlus / s21 * U1) - 1 / s21 * V1 -
        2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) + 2 * (1 / (2 * s21) * V2) =
        (-1 / 2 - s21 / 14) * U1 - s21 / 21 * V1 +
          (-1 / 2 + s21 / 14) * U2 + s21 / 21 * V2 := by
      have lhs_eq :
          -hypMuPlus * (hypMuPlus / s21 * U1) - 1 / s21 * V1 -
            2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) + 2 * (1 / (2 * s21) * V2) =
            (-(hypMuPlus ^ 2) * U1 - V1 - hypMuMinus ^ 2 * U2 + V2) / s21 := by ring
      rw [lhs_eq, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    rw [cp, cq, cl, cm, cn]; rfl
  · dsimp only [b0']
    have cp : -1 - hypMuPlus * (hypMuPlus / s21 * U1) / 2 +
        hypMuPlus ^ 4 * (1 / s21 * V1) / 6 -
        hypMuMinus * (hypMuMinus / (2 * s21) * U2) -
        hypMuMinus ^ 4 * (1 / (2 * s21) * V2) / 3 =
        -1 + (-1 / 4 - s21 / 28) * U1 + (1 / 4 + 5 * s21 / 84) * V1 +
          (-1 / 4 + s21 / 28) * U2 + (1 / 4 - 5 * s21 / 84) * V2 := by
      have lhs_eq :
          -1 - hypMuPlus * (hypMuPlus / s21 * U1) / 2 +
            hypMuPlus ^ 4 * (1 / s21 * V1) / 6 -
            hypMuMinus * (hypMuMinus / (2 * s21) * U2) -
            hypMuMinus ^ 4 * (1 / (2 * s21) * V2) / 3 =
            -1 + (-3 * hypMuPlus ^ 2 * U1 + hypMuPlus ^ 4 * V1 -
              3 * hypMuMinus ^ 2 * U2 - hypMuMinus ^ 4 * V2) / (6 * s21) := by ring
      rw [lhs_eq, hmp2, hmm2, hmp4, hmm4]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cq : hypMuPlus * (hypMuPlus / s21 * U1) +
        2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) =
        (s21 / 14 + 1 / 2) * U1 + (1 / 2 - s21 / 14) * U2 := by
      have lhs_eq :
          hypMuPlus * (hypMuPlus / s21 * U1) +
            2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) =
            (hypMuPlus ^ 2 * U1 + hypMuMinus ^ 2 * U2) / s21 := by ring
      rw [lhs_eq, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cl : (hypMuPlus ^ 2 * (Real.sqrt 3 * hypVarphiMinus * (hypMuPlus / s21 * U1) +
          3 * (1 / s21 * V1)) -
        2 * hypMuMinus ^ 2 * (Real.sqrt 3 * hypVarphiPlus * (hypMuMinus / (2 * s21) * U2) -
          3 * (1 / (2 * s21) * V2))) / 6 =
        (1 / 2 + s21 / 7) * U1 + (s21 / 28 + 1 / 4) * V1 +
          (1 / 2 - s21 / 7) * U2 + (1 / 4 - s21 / 28) * V2 := by
      have lhs_eq :
          (hypMuPlus ^ 2 * (Real.sqrt 3 * hypVarphiMinus * (hypMuPlus / s21 * U1) +
                3 * (1 / s21 * V1)) -
              2 * hypMuMinus ^ 2 * (Real.sqrt 3 * hypVarphiPlus * (hypMuMinus / (2 * s21) * U2) -
                3 * (1 / (2 * s21) * V2))) / 6 =
            ((Real.sqrt 3 * hypVarphiMinus * hypMuPlus ^ 3) * U1 + 3 * hypMuPlus ^ 2 * V1 -
              (Real.sqrt 3 * hypVarphiPlus * hypMuMinus ^ 3) * U2 +
              3 * hypMuMinus ^ 2 * V2) / (6 * s21) := by ring
      rw [lhs_eq, h_3vp, h_3vm, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cm : 1 / s21 * V1 - 2 * (1 / (2 * s21) * V2) = s21 / 21 * V1 - s21 / 21 * V2 := by
      dsimp only [s21] at *; field_simp [hs21_ne]; linear_combination (V2 - V1) * hsq
    have cn : -hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) / 2 - 1 / s21 * V1 / 2 +
        hypMuMinus ^ 3 * (hypMuMinus / (2 * s21) * U2) + 1 / (2 * s21) * V2 =
        (-5 * s21 / 28 - 3 / 4) * U1 - s21 / 42 * V1 +
          (-3 / 4 + 5 * s21 / 28) * U2 + s21 / 42 * V2 := by
      have lhs_eq :
          -hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) / 2 - 1 / s21 * V1 / 2 +
            hypMuMinus ^ 3 * (hypMuMinus / (2 * s21) * U2) + 1 / (2 * s21) * V2 =
            (-(hypMuPlus ^ 4) * U1 - V1 + hypMuMinus ^ 4 * U2 + V2) / (2 * s21) := by ring
      rw [lhs_eq, hmp4, hmm4]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    rw [cp, cq, cl, cm, cn]; rfl
  · dsimp only [b1']
    have cp : -1 + (-s21 * hypMuPlus * (hypMuPlus / s21 * U1) +
        hypMuPlus ^ 4 * (1 / s21 * V1) +
        2 * s21 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) -
        2 * hypMuMinus ^ 4 * (1 / (2 * s21) * V2)) / 6 =
        -1 + (-s21 / 12 - 1 / 4) * U1 + (1 / 4 + 5 * s21 / 84) * V1 +
          (-1 / 4 + s21 / 12) * U2 + (1 / 4 - 5 * s21 / 84) * V2 := by
      have lhs_eq :
          -1 + (-s21 * hypMuPlus * (hypMuPlus / s21 * U1) +
              hypMuPlus ^ 4 * (1 / s21 * V1) +
              2 * s21 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) -
              2 * hypMuMinus ^ 4 * (1 / (2 * s21) * V2)) / 6 =
            -1 + (-(hypMuPlus ^ 2) * s21 * U1 + hypMuPlus ^ 4 * V1 +
              hypMuMinus ^ 2 * s21 * U2 - hypMuMinus ^ 4 * V2) / (6 * s21) := by ring
      rw [lhs_eq, hmp2, hmm2, hmp4, hmm4]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cq : hypVarphiPlus * (hypMuPlus / s21 * U1) / 2 - 1 / s21 * V1 / 2 -
        hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) + 1 / (2 * s21) * V2 =
        (1 / 4 + 3 * s21 / 28) * U1 - s21 / 42 * V1 +
          (1 / 4 - 3 * s21 / 28) * U2 + s21 / 42 * V2 := by
      have lhs_eq :
          hypVarphiPlus * (hypMuPlus / s21 * U1) / 2 - 1 / s21 * V1 / 2 -
            hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) + 1 / (2 * s21) * V2 =
            ((hypVarphiPlus * hypMuPlus) * U1 - V1 -
              (hypVarphiMinus * hypMuMinus) * U2 + V2) / (2 * s21) := by ring
      rw [lhs_eq, h_vp, h_vm]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cl : hypMuPlus * (hypMuPlus / s21 * U1) + 1 / s21 * V1 +
        2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) - 2 * (1 / (2 * s21) * V2) =
        (s21 / 14 + 1 / 2) * U1 + s21 / 21 * V1 +
          (1 / 2 - s21 / 14) * U2 - s21 / 21 * V2 := by
      have lhs_eq :
          hypMuPlus * (hypMuPlus / s21 * U1) + 1 / s21 * V1 +
            2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) - 2 * (1 / (2 * s21) * V2) =
            (hypMuPlus ^ 2 * U1 + V1 + hypMuMinus ^ 2 * U2 - V2) / s21 := by ring
      rw [lhs_eq, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cm : -(hypMuMinus * (hypMuPlus / s21 * U1) -
          2 * hypMuPlus * (hypMuMinus / (2 * s21) * U2)) / (2 * Real.sqrt 3) +
        (hypThetaMinus ^ 2 * (1 / s21 * V1) +
          2 * hypThetaPlus ^ 2 * (1 / (2 * s21) * V2)) / (2 * s21) =
        (-s21 / 42) * U1 + (1 / 4 - s21 / 84) * V1 +
          (s21 / 42) * U2 + (s21 / 84 + 1 / 4) * V2 := by
      have lhs_eq :
          -(hypMuMinus * (hypMuPlus / s21 * U1) -
              2 * hypMuPlus * (hypMuMinus / (2 * s21) * U2)) / (2 * Real.sqrt 3) +
            (hypThetaMinus ^ 2 * (1 / s21 * V1) +
              2 * hypThetaPlus ^ 2 * (1 / (2 * s21) * V2)) / (2 * s21) =
            (hypMuPlus * hypMuMinus) * (U2 - U1) / (2 * Real.sqrt 3 * s21) +
              (hypThetaMinus ^ 2 * V1 + hypThetaPlus ^ 2 * V2) / (2 * s21 ^ 2) := by ring
      rw [lhs_eq, h_mm, htm2, htp2]
      dsimp only [s21] at *; field_simp [hs21_ne, hs3_ne]
      have hsq3 : Real.sqrt 21 ^ 3 = 21 * Real.sqrt 21 := by linear_combination Real.sqrt 21 * hsq
      ring_nf; rw [hsq3, hsq]; ring
    have cn : -hypTauMinus * hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) / 6 + 1 / s21 * V1 / 2 -
        hypTauPlus * hypMuMinus ^ 3 / 3 * (hypMuMinus / (2 * s21) * U2) -
        1 / (2 * s21) * V2 =
        (-3 / 4 - 11 * s21 / 84) * U1 + s21 / 42 * V1 +
          (-3 / 4 + 11 * s21 / 84) * U2 - s21 / 42 * V2 := by
      have lhs_eq :
          -hypTauMinus * hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) / 6 + 1 / s21 * V1 / 2 -
            hypTauPlus * hypMuMinus ^ 3 / 3 * (hypMuMinus / (2 * s21) * U2) -
            1 / (2 * s21) * V2 =
            (-(hypTauMinus * hypMuPlus ^ 4) * U1 + 3 * V1 -
              (hypTauPlus * hypMuMinus ^ 4) * U2 - 3 * V2) / (6 * s21) := by ring
      rw [lhs_eq, h_tm, h_tp]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    rw [cp, cq, cl, cm, cn]; rfl
  · dsimp only [b2']
    have cp : -1 + (-hypMuPlus ^ 2 * (hypVarphiPlus * (hypMuPlus / s21 * U1) -
          s21 * (1 / s21 * V1)) -
        2 * hypMuMinus ^ 2 * (hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) +
          s21 * (1 / (2 * s21) * V2))) / 6 =
        -1 + (-1 / 2 - 2 * s21 / 21) * U1 + (1 / 4 + s21 / 12) * V1 +
          (-1 / 2 + 2 * s21 / 21) * U2 + (1 / 4 - s21 / 12) * V2 := by
      have lhs_eq :
          -1 + (-hypMuPlus ^ 2 * (hypVarphiPlus * (hypMuPlus / s21 * U1) -
                s21 * (1 / s21 * V1)) -
              2 * hypMuMinus ^ 2 * (hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) +
                s21 * (1 / (2 * s21) * V2))) / 6 =
            -1 + (-(hypVarphiPlus * hypMuPlus ^ 3) * U1 + hypMuPlus ^ 2 * s21 * V1 -
              (hypVarphiMinus * hypMuMinus ^ 3) * U2 -
              hypMuMinus ^ 2 * s21 * V2) / (6 * s21) := by ring
      rw [lhs_eq, hvp_mp3, hvm_mm3, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cq : hypMuPlus * (hypMuPlus / s21 * U1) - 1 / s21 * V1 +
        2 * (1 / (2 * s21) * V2) + 2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) =
        (s21 / 14 + 1 / 2) * U1 - s21 / 21 * V1 +
          (1 / 2 - s21 / 14) * U2 + s21 / 21 * V2 := by
      have lhs_eq :
          hypMuPlus * (hypMuPlus / s21 * U1) - 1 / s21 * V1 +
            2 * (1 / (2 * s21) * V2) + 2 * hypMuMinus * (hypMuMinus / (2 * s21) * U2) =
            (hypMuPlus ^ 2 * U1 - V1 + V2 + hypMuMinus ^ 2 * U2) / s21 := by ring
      rw [lhs_eq, hmp2, hmm2]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cl : hypVarphiPlus * (hypMuPlus / s21 * U1) / 2 + 1 / s21 * V1 / 2 -
        hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) - 1 / (2 * s21) * V2 =
        (1 / 4 + 3 * s21 / 28) * U1 + s21 / 42 * V1 +
          (1 / 4 - 3 * s21 / 28) * U2 - s21 / 42 * V2 := by
      have lhs_eq :
          hypVarphiPlus * (hypMuPlus / s21 * U1) / 2 + 1 / s21 * V1 / 2 -
            hypVarphiMinus * (hypMuMinus / (2 * s21) * U2) - 1 / (2 * s21) * V2 =
            ((hypVarphiPlus * hypMuPlus) * U1 + V1 -
              (hypVarphiMinus * hypMuMinus) * U2 - V2) / (2 * s21) := by ring
      rw [lhs_eq, h_vp, h_vm]
      dsimp only [s21] at *; field_simp [hs21_ne]; ring_nf; rw [hsq]; ring
    have cm : -hypMuMinus / Real.sqrt 3 * (hypMuPlus / s21 * U1) + 1 / s21 * V1 +
        2 * hypMuPlus / Real.sqrt 3 * (hypMuMinus / (2 * s21) * U2) - 2 * (1 / (2 * s21) * V2) =
        (-s21 / 21) * U1 + s21 / 21 * V1 + (s21 / 21) * U2 - s21 / 21 * V2 := by
      have lhs_eq :
          -hypMuMinus / Real.sqrt 3 * (hypMuPlus / s21 * U1) + 1 / s21 * V1 +
            2 * hypMuPlus / Real.sqrt 3 * (hypMuMinus / (2 * s21) * U2) -
            2 * (1 / (2 * s21) * V2) =
            ((hypMuPlus * hypMuMinus) * (U2 - U1) / Real.sqrt 3 + (V1 - V2)) / s21 := by ring
      rw [lhs_eq, h_mm]
      dsimp only [s21] at *; field_simp [hs21_ne, hs3_ne]; ring_nf; rw [hsq]
    have cn : -(hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) - 3 * (1 / s21 * V1)) +
        2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * (hypMuMinus / (2 * s21) * U2) -
          3 * (1 / (2 * s21) * V2))) / (6 * s21) =
        (-3 / 4 - 13 * s21 / 84) * U1 + (s21 / 84 + 1 / 4) * V1 +
          (-3 / 4 + 13 * s21 / 84) * U2 + (1 / 4 - s21 / 84) * V2 := by
      have lhs_eq :
          -(hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * (hypMuPlus / s21 * U1) - 3 * (1 / s21 * V1)) +
              2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * (hypMuMinus / (2 * s21) * U2) -
                3 * (1 / (2 * s21) * V2))) / (6 * s21) =
            (-(hypThetaPlus ^ 2 * hypMuPlus ^ 4) * U1 + 3 * hypThetaPlus ^ 2 * V1 -
              (hypThetaMinus ^ 2 * hypMuMinus ^ 4) * U2 + 3 * hypThetaMinus ^ 2 * V2) /
              (6 * s21 ^ 2) := by ring
      rw [lhs_eq, htp2, htm2, hmp4, hmm4, hsq]
      dsimp only [s21]; ring_nf; rw [hsq]; ring
    rw [cp, cq, cl, cm, cn]; rfl

/-- Closed-form orbit formula for `σ_h^k(α)` (`k : ℤ`) matching repaired Eqs. (375–423). -/
theorem sigmaH_zpow_eq_closed (k : ℤ) (p q l m n : ℤ) :
    a2ExtWeylRep (sigmaH ^ k) (a2ExtRootVec ![p, q, l, m, n]) =
      sigmaHClosedRootVec k p q l m n := by
  rw [a2ExtWeylRep_sigmaH_zpow, a2ExtRootVec_def]
  dsimp [sigmaHClosedRootVec]
  let u : ℤ → Fin 5 → ℝ := fun j i ↦ (((sigmaHUnit ^ j).val *ᵥ ![p, q, l, m, n]) i : ℝ)
  let v : ℤ → Fin 5 → ℝ := fun j i ↦ sigmaHClosedCoeffs j p q l m n i
  refine congrArg (fun c : Fin 5 → ℝ ↦ ∑ i : Fin 5, c i • a2ExtSimpleRoot i) (funext fun idx ↦ ?_)
  have hv0 (j : ℤ) : v j 0 = (p : ℝ) := (sigmaHClosedCoeffs_eq_reduced j p q l m n).1
  have hv1 (j : ℤ) := (sigmaHClosedCoeffs_eq_reduced j p q l m n).2.1
  have hv2 (j : ℤ) := (sigmaHClosedCoeffs_eq_reduced j p q l m n).2.2.1
  have hv3 (j : ℤ) := (sigmaHClosedCoeffs_eq_reduced j p q l m n).2.2.2.1
  have hv4 (j : ℤ) := (sigmaHClosedCoeffs_eq_reduced j p q l m n).2.2.2.2
  change u k idx = v k idx
  have hu : ∀ j : ℤ, u (j + 5) =
      2 * u (j + 4) + 2 * u (j + 3) - 2 * u (j + 2) - 2 * u (j + 1) + u j := by
    intro j
    ext i
    have hr := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ ↦ ((M *ᵥ ![p, q, l, m, n]) i : ℝ))
      (sigmaHUnit_recurrence j)
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hr
    simp only [u, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.ofNat_apply,
      smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hr ⊢
    exact hr
  have hv : ∀ j : ℤ, v (j + 5) =
      2 * v (j + 4) + 2 * v (j + 3) - 2 * v (j + 2) - 2 * v (j + 1) + v j := by
    intro j
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      rw [hv0, hv0, hv0, hv0, hv0, hv0]; ring
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      dsimp only [v]
      rw [hv1 (j + 5), hv1 (j + 4), hv1 (j + 3), hv1 (j + 2), hv1 (j + 1), hv1 j]
      have hsub := lucas_shift_orderFive 0
        ((Real.sqrt 21 / 28 + 1 / 4) * q + (1 / 4 + 3 * Real.sqrt 21 / 28) * l +
          (1 / 4 - Real.sqrt 21 / 28) * m + (-1 / 2 - Real.sqrt 21 / 14) * n)
        (Real.sqrt 21 / 21 * p + (1 / 4 - Real.sqrt 21 / 28) * q + Real.sqrt 21 / 14 * l +
          Real.sqrt 21 / 42 * m - Real.sqrt 21 / 21 * n)
        ((1 / 4 - Real.sqrt 21 / 28) * q + (1 / 4 - 3 * Real.sqrt 21 / 28) * l +
          (Real.sqrt 21 / 28 + 1 / 4) * m + (-1 / 2 + Real.sqrt 21 / 14) * n)
        (-Real.sqrt 21 / 21 * p + (Real.sqrt 21 / 28 + 1 / 4) * q - Real.sqrt 21 / 14 * l -
          Real.sqrt 21 / 42 * m + Real.sqrt 21 / 21 * n) j
      linear_combination hsub
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      dsimp only [v]
      rw [hv2 (j + 5), hv2 (j + 4), hv2 (j + 3), hv2 (j + 2), hv2 (j + 1), hv2 j]
      have hsub := lucas_shift_orderFive (-p : ℝ)
        ((-1 / 4 - Real.sqrt 21 / 28) * p + (Real.sqrt 21 / 14 + 1 / 2) * q +
          (1 / 2 + Real.sqrt 21 / 7) * l + (-5 * Real.sqrt 21 / 28 - 3 / 4) * n)
        ((1 / 4 + 5 * Real.sqrt 21 / 84) * p + (Real.sqrt 21 / 28 + 1 / 4) * l +
          Real.sqrt 21 / 21 * m - Real.sqrt 21 / 42 * n)
        ((-1 / 4 + Real.sqrt 21 / 28) * p + (1 / 2 - Real.sqrt 21 / 14) * q +
          (1 / 2 - Real.sqrt 21 / 7) * l + (-3 / 4 + 5 * Real.sqrt 21 / 28) * n)
        ((1 / 4 - 5 * Real.sqrt 21 / 84) * p + (1 / 4 - Real.sqrt 21 / 28) * l -
          Real.sqrt 21 / 21 * m + Real.sqrt 21 / 42 * n) j
      linear_combination hsub
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      dsimp only [v]
      rw [hv3 (j + 5), hv3 (j + 4), hv3 (j + 3), hv3 (j + 2), hv3 (j + 1), hv3 j]
      have hsub := lucas_shift_orderFive (-p : ℝ)
        ((-Real.sqrt 21 / 12 - 1 / 4) * p + (1 / 4 + 3 * Real.sqrt 21 / 28) * q +
          (Real.sqrt 21 / 14 + 1 / 2) * l - Real.sqrt 21 / 42 * m +
          (-3 / 4 - 11 * Real.sqrt 21 / 84) * n)
        ((1 / 4 + 5 * Real.sqrt 21 / 84) * p - Real.sqrt 21 / 42 * q +
          Real.sqrt 21 / 21 * l + (1 / 4 - Real.sqrt 21 / 84) * m + Real.sqrt 21 / 42 * n)
        ((-1 / 4 + Real.sqrt 21 / 12) * p + (1 / 4 - 3 * Real.sqrt 21 / 28) * q +
          (1 / 2 - Real.sqrt 21 / 14) * l + Real.sqrt 21 / 42 * m +
          (-3 / 4 + 11 * Real.sqrt 21 / 84) * n)
        ((1 / 4 - 5 * Real.sqrt 21 / 84) * p + Real.sqrt 21 / 42 * q -
          Real.sqrt 21 / 21 * l + (Real.sqrt 21 / 84 + 1 / 4) * m - Real.sqrt 21 / 42 * n) j
      linear_combination hsub
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      dsimp only [v]
      rw [hv4 (j + 5), hv4 (j + 4), hv4 (j + 3), hv4 (j + 2), hv4 (j + 1), hv4 j]
      have hsub := lucas_shift_orderFive (-p : ℝ)
        ((-1 / 2 - 2 * Real.sqrt 21 / 21) * p + (Real.sqrt 21 / 14 + 1 / 2) * q +
          (1 / 4 + 3 * Real.sqrt 21 / 28) * l - Real.sqrt 21 / 21 * m +
          (-3 / 4 - 13 * Real.sqrt 21 / 84) * n)
        ((1 / 4 + Real.sqrt 21 / 12) * p - Real.sqrt 21 / 21 * q +
          Real.sqrt 21 / 42 * l + Real.sqrt 21 / 21 * m + (Real.sqrt 21 / 84 + 1 / 4) * n)
        ((-1 / 2 + 2 * Real.sqrt 21 / 21) * p + (1 / 2 - Real.sqrt 21 / 14) * q +
          (1 / 4 - 3 * Real.sqrt 21 / 28) * l + Real.sqrt 21 / 21 * m +
          (-3 / 4 + 13 * Real.sqrt 21 / 84) * n)
        ((1 / 4 - Real.sqrt 21 / 12) * p + Real.sqrt 21 / 21 * q -
          Real.sqrt 21 / 42 * l - Real.sqrt 21 / 21 * m + (1 / 4 - Real.sqrt 21 / 84) * n) j
      linear_combination hsub
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hp1_sq : ((1 + Real.sqrt 21) / 2) ^ 2 = (1 + Real.sqrt 21) / 2 + 5 := by
    linear_combination hs21 / 4
  have hp2_sq : ((1 - Real.sqrt 21) / 2) ^ 2 = (1 - Real.sqrt 21) / 2 + 5 := by
    linear_combination hs21 / 4
  have hUV (p₀ : ℝ) (hp0 : p₀ ^ 2 = p₀ + 5) :
      lucasUZ p₀ 1 0 = 0 ∧ lucasUZ p₀ 1 1 = 1 ∧ lucasUZ p₀ 1 2 = p₀ ∧
      lucasUZ p₀ 1 3 = p₀ + 4 ∧ lucasUZ p₀ 1 4 = 4 * p₀ + 5 ∧
      lucasVZ p₀ 1 0 = 2 ∧ lucasVZ p₀ 1 1 = p₀ ∧ lucasVZ p₀ 1 2 = p₀ + 3 ∧
      lucasVZ p₀ 1 3 = 3 * p₀ + 5 ∧ lucasVZ p₀ 1 4 = 7 * p₀ + 12 := by
    have hu2 : lucasUZ p₀ 1 2 = p₀ := by
      rw [show (2 : ℤ) = 0 + 2 by rfl, lucasUZ_add_two one_ne_zero]; simp
    have hu3 : lucasUZ p₀ 1 3 = p₀ + 4 := by
      rw [show (3 : ℤ) = 1 + 2 by rfl, lucasUZ_add_two one_ne_zero,
        show (1 : ℤ) + 1 = 2 by rfl, hu2, lucasUZ_one]
      linear_combination hp0
    have hu4 : lucasUZ p₀ 1 4 = 4 * p₀ + 5 := by
      rw [show (4 : ℤ) = 2 + 2 by rfl, lucasUZ_add_two one_ne_zero,
        show (2 : ℤ) + 1 = 3 by rfl, hu2, hu3]
      linear_combination hp0
    have hv2 : lucasVZ p₀ 1 2 = p₀ + 3 := by
      rw [show (2 : ℤ) = 0 + 2 by rfl, lucasVZ_add_two one_ne_zero,
        show (0 : ℤ) + 1 = 1 by rfl, lucasVZ_zero, lucasVZ_one]
      linear_combination hp0
    have hv3 : lucasVZ p₀ 1 3 = 3 * p₀ + 5 := by
      rw [show (3 : ℤ) = 1 + 2 by rfl, lucasVZ_add_two one_ne_zero,
        show (1 : ℤ) + 1 = 2 by rfl, lucasVZ_one, hv2]
      linear_combination hp0
    have hv4 : lucasVZ p₀ 1 4 = 7 * p₀ + 12 := by
      rw [show (4 : ℤ) = 2 + 2 by rfl, lucasVZ_add_two one_ne_zero,
        show (2 : ℤ) + 1 = 3 by rfl, hv2, hv3]
      linear_combination 3 * hp0
    exact ⟨lucasUZ_zero p₀ 1, lucasUZ_one p₀ 1, hu2, hu3, hu4,
      lucasVZ_zero p₀ 1, lucasVZ_one p₀ 1, hv2, hv3, hv4⟩
  obtain ⟨hu10, hu11, hu12, hu13, hu14, hv10, hv11, hv12, hv13, hv14⟩ := hUV _ hp1_sq
  obtain ⟨hu20, hu21, hu22, hu23, hu24, hv20, hv21, hv22, hv23, hv24⟩ := hUV _ hp2_sq
  have hM1 : ∀ p' q' l' m' n' : ℤ, sigmaHMat *ᵥ ![p', q', l', m', n'] =
      ![p', p' + 2 * l' + m' - 2 * n', q' + 2 * l' + m' - 2 * n', 2 * l' - n', l' + m' - n'] := by
    intro p' q' l' m' n'
    ext i
    rw [sigmaHMat_eq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  have hM2 : sigmaHMat ^ 2 *ᵥ ![p, q, l, m, n] =
      ![p, p + 2 * q + 4 * l - 3 * n, p + 2 * q + 6 * l + m - 5 * n,
        2 * q + 3 * l + m - 3 * n, q + 3 * l - 2 * n] := by
    rw [sq, ← Matrix.mulVec_mulVec, hM1, hM1]
    apply hvec5_ext <;> ring
  have hM3 : sigmaHMat ^ 3 *ᵥ ![p, q, l, m, n] =
      ![p, 3 * p + 4 * q + 9 * l + 3 * m - 9 * n, 3 * p + 6 * q + 13 * l + 3 * m - 12 * n,
        2 * p + 3 * q + 9 * l + 2 * m - 8 * n, p + 3 * q + 6 * l + 2 * m - 6 * n] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hM2, hM1]
    apply hvec5_ext <;> ring
  have hM4 : sigmaHMat ^ 4 *ᵥ ![p, q, l, m, n] =
      ![p, 7 * p + 9 * q + 23 * l + 4 * m - 20 * n,
        9 * p + 13 * q + 32 * l + 7 * m - 29 * n,
        5 * p + 9 * q + 20 * l + 4 * m - 18 * n,
        4 * p + 6 * q + 16 * l + 3 * m - 14 * n] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hM3, hM1]
    apply hvec5_ext <;> ring
  have hpowZ (m : ℕ) : (sigmaHUnit ^ (m : ℤ)).val = sigmaHMat ^ m := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, sigmaHUnit_val]
  have h0 : u 0 = v 0 := by
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · simp only [u, zpow_zero, Units.val_one, Matrix.one_mulVec]; rw [hv0]; rfl
    · dsimp only [u, v]; rw [zpow_zero, Units.val_one, Matrix.one_mulVec, hv1, hu10, hv10, hu20,
        hv20]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · dsimp only [u, v]; rw [zpow_zero, Units.val_one, Matrix.one_mulVec, hv2, hu10, hv10, hu20,
        hv20]
      simp only [Matrix.cons_val]; ring
    · dsimp only [u, v]; rw [zpow_zero, Units.val_one, Matrix.one_mulVec, hv3, hu10, hv10, hu20,
        hv20]
      simp only [Matrix.cons_val]; ring
    · dsimp only [u, v]; rw [zpow_zero, Units.val_one, Matrix.one_mulVec, hv4, hu10, hv10, hu20,
        hv20]
      simp only [Matrix.cons_val]; ring
  have h1 : u 1 = v 1 := by
    have hp1 := hpowZ 1
    rw [pow_one, Nat.cast_one] at hp1
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [u]; rw [hp1, hM1, hv0]; rfl
    · dsimp only [u, v]; rw [hp1, hM1, hv1, hu11, hv11, hu21, hv21]
      change ((p + 2 * l + m - 2 * n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp1, hM1, hv2, hu11, hv11, hu21, hv21]
      change ((q + 2 * l + m - 2 * n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp1, hM1, hv3, hu11, hv11, hu21, hv21]
      change ((2 * l - n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp1, hM1, hv4, hu11, hv11, hu21, hv21]
      change ((l + m - n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
  have h2 : u 2 = v 2 := by
    have hp2 : (sigmaHUnit ^ (2 : ℤ)).val = sigmaHMat ^ 2 := hpowZ 2
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [u]; rw [hp2, hM2, hv0]; rfl
    · dsimp only [u, v]; rw [hp2, hM2, hv1, hu12, hv12, hu22, hv22]
      change ((p + 2 * q + 4 * l - 3 * n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp2, hM2, hv2, hu12, hv12, hu22, hv22]
      change ((p + 2 * q + 6 * l + m - 5 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp2, hM2, hv3, hu12, hv12, hu22, hv22]
      change ((2 * q + 3 * l + m - 3 * n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp2, hM2, hv4, hu12, hv12, hu22, hv22]
      change ((q + 3 * l - 2 * n : ℤ) : ℝ) = _; push_cast; ring_nf; rw [hs21]; ring
  have h3 : u 3 = v 3 := by
    have hp3 : (sigmaHUnit ^ (3 : ℤ)).val = sigmaHMat ^ 3 := hpowZ 3
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [u]; rw [hp3, hM3, hv0]; rfl
    · dsimp only [u, v]; rw [hp3, hM3, hv1, hu13, hv13, hu23, hv23]
      change ((3 * p + 4 * q + 9 * l + 3 * m - 9 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp3, hM3, hv2, hu13, hv13, hu23, hv23]
      change ((3 * p + 6 * q + 13 * l + 3 * m - 12 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp3, hM3, hv3, hu13, hv13, hu23, hv23]
      change ((2 * p + 3 * q + 9 * l + 2 * m - 8 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp3, hM3, hv4, hu13, hv13, hu23, hv23]
      change ((p + 3 * q + 6 * l + 2 * m - 6 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
  have h4 : u 4 = v 4 := by
    have hp4 : (sigmaHUnit ^ (4 : ℤ)).val = sigmaHMat ^ 4 := hpowZ 4
    refine hfin5_fun_ext ?_ ?_ ?_ ?_ ?_
    · dsimp only [u]; rw [hp4, hM4, hv0]; rfl
    · dsimp only [u, v]; rw [hp4, hM4, hv1, hu14, hv14, hu24, hv24]
      change ((7 * p + 9 * q + 23 * l + 4 * m - 20 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp4, hM4, hv2, hu14, hv14, hu24, hv24]
      change ((9 * p + 13 * q + 32 * l + 7 * m - 29 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp4, hM4, hv3, hu14, hv14, hu24, hv24]
      change ((5 * p + 9 * q + 20 * l + 4 * m - 18 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
    · dsimp only [u, v]; rw [hp4, hM4, hv4, hu14, hv14, hu24, hv24]
      change ((4 * p + 6 * q + 16 * l + 3 * m - 14 * n : ℤ) : ℝ) = _
      push_cast; ring_nf; rw [hs21]; ring
  exact congrFun (twoSided_orderFive_unique u v hu hv h0 h1 h2 h3 h4 k) idx

/-- The hyperbolic Coxeter element `σ_h = σ_{-1} σ_0 σ_1 σ_2` has infinite order in
`W((A₂)_{-2})`. -/
theorem sigmaH_infinite_order : ¬IsOfFinOrder sigmaH := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨k, hk_pos, hpow⟩ := hfin
  have hact := congrArg (fun w ↦ a2ExtWeylRep w (a2ExtRootVec ![1, 0, 0, 0, 0])) hpow
  rw [map_one, FunLike.coe_one_eq_id, id_eq, ← zpow_natCast sigmaH k,
    a2ExtWeylRep_sigmaH_zpow, zpow_natCast, Units.val_pow_eq_pow_val, sigmaHUnit_val] at hact
  let P : (Fin 5 → ℤ) → Prop :=
    fun v ↦ 1 ≤ v 0 ∧ v 4 ≤ v 3 ∧ v 3 ≤ v 2 ∧ 0 ≤ v 4 ∧ v 4 ≤ v 1
  have hMstep : ∀ v : Fin 5 → ℤ, P v → P (sigmaHMat *ᵥ v) ∧ 1 ≤ (sigmaHMat *ᵥ v) 1 := by
    intro v ⟨hv0, hv43, hv32, hv40, hv41⟩
    have hmul0 : (sigmaHMat *ᵥ v) 0 = v 0 := by
      rw [sigmaHMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hmul1 : (sigmaHMat *ᵥ v) 1 = v 0 + 2 * v 2 + v 3 - 2 * v 4 := by
      rw [sigmaHMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have hmul2 : (sigmaHMat *ᵥ v) 2 = v 1 + 2 * v 2 + v 3 - 2 * v 4 := by
      rw [sigmaHMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have hmul3 : (sigmaHMat *ᵥ v) 3 = 2 * v 2 - v 4 := by
      rw [sigmaHMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have hmul4 : (sigmaHMat *ᵥ v) 4 = v 2 + v 3 - v 4 := by
      rw [sigmaHMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega
  have hP : ∀ n : ℕ, P (sigmaHMat ^ n *ᵥ ![1, 0, 0, 0, 0]) := by
    intro n
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hMstep _ ih).1
  rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨m, rfl⟩
  have hge1 : 1 ≤ (sigmaHMat ^ (m + 1) *ᵥ ![1, 0, 0, 0, 0]) 1 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (hMstep _ (hP m)).2
  have hc4 := congrFun hact 4
  rw [a2ExtRootVec_apply_coords, a2ExtRootVec_apply_coords] at hc4
  simp only [Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one] at hc4
  have hge1R : (1 : ℝ) ≤ ((sigmaHMat ^ (m + 1) *ᵥ ![1, 0, 0, 0, 0]) 1 : ℝ) := by
    exact_mod_cast hge1
  linarith

/-! ### Case-1 counterexamples for spurious `1/√21` factors in Eqs. (409), (415), (418), (420) -/

private lemma hypLambda_pos_at_one :
    0 < hypLambda2 1 ∧ 0 < hypLambda4 1 := by
  have hgt4 := sqrt21_bounds.1
  constructor
  · dsimp [hypLambda2, hypMuPlus]
    positivity
  · dsimp [hypLambda4, hypMuMinus]
    have hpos : 0 < (Real.sqrt 21 - 3) / 2 := by linarith
    positivity

private lemma sigmaHClosedCoeffs_at_one (p q l m n : ℤ) (v : Fin 5 → ℤ)
    (hv : sigmaHMat *ᵥ ![p, q, l, m, n] = v) :
    sigmaHClosedCoeffs 1 p q l m n 3 = (v 3 : ℝ) ∧
      sigmaHClosedCoeffs 1 p q l m n 4 = (v 4 : ℝ) := by
  have hM : a2ExtWeylRep (sigmaH ^ (1 : ℤ)) (a2ExtRootVec ![p, q, l, m, n]) =
      a2ExtRootVec v := by
    rw [a2ExtWeylRep_sigmaH_zpow, zpow_one, sigmaHUnit_val, hv]
  have hcl := hM.symm.trans (sigmaH_zpow_eq_closed 1 p q l m n)
  have hr0 := congrFun hcl 0
  have hr1 := congrFun hcl 1
  have hr3 := congrFun hcl 3
  have hr4 := congrFun hcl 4
  have hr6 := congrFun hcl 6
  rw [a2ExtRootVec_apply_coords] at hr0 hr1 hr3 hr4 hr6
  dsimp [sigmaHClosedRootVec] at hr0 hr1 hr3 hr4 hr6
  simp only [Finset.sum_apply, Fin.sum_univ_five, Fin.isValue, Pi.smul_apply, smul_eq_mul,
    a2ExtSimpleRoot_zero, a2ExtSimpleRoot_one, a2ExtSimpleRoot_two, a2ExtSimpleRoot_three,
    a2ExtSimpleRoot_four] at hr0 hr1 hr3 hr4 hr6
  norm_num at hr0 hr1 hr3 hr4 hr6
  constructor <;> linarith

/-- Case-1 counterexample to Eq. (409): at `k = 1`, `n = 1`, `(p, q, l, m) = (0, 0, 0, 0)`,
the true coordinate `b_1^n(1)` equals `-1`, whereas Eq. (409) as printed has `-τ_+ μ_-^3 / (3 √21)`
in place of `-τ_+ μ_-^3 / 3`. -/
theorem eq409_printed_counterexample :
    -(1 / 6 : ℝ) * hypTauMinus * hypMuPlus ^ 3 * hypLambda2 1 + 1 / 2 * hypLambda3 1 -
      hypTauPlus * hypMuMinus ^ 3 / (3 * Real.sqrt 21) * hypLambda4 1 - hypLambda5 1 ≠ -1 := by
  have hv : sigmaHMat *ᵥ ![0, 0, 0, 0, 1] = ![(0 : ℤ), -2, -2, -1, -1] := by
    ext i; rw [sigmaHMat_eq]; fin_cases i <;> decide
  have hex : sigmaHClosedCoeffs 1 0 0 0 0 1 3 = -1 := by
    simpa using (sigmaHClosedCoeffs_at_one 0 0 0 0 1 _ hv).1
  have hex' : sigmaHClosedCoeffs 1 0 0 0 0 1 3 =
      -hypTauMinus * hypMuPlus ^ 3 * hypLambda2 1 / 6 + hypLambda3 1 / 2 -
        hypTauPlus * hypMuMinus ^ 3 / 3 * hypLambda4 1 - hypLambda5 1 := by
    dsimp [sigmaHClosedCoeffs]; ring
  rw [hex'] at hex
  have hl4 : 0 < hypLambda4 1 := hypLambda_pos_at_one.2
  have hs21 : 1 < Real.sqrt 21 := by linarith [sqrt21_bounds.1]
  have htau : 0 < hypTauPlus := by dsimp [hypTauPlus]; positivity
  have hmum : 0 < hypMuMinus := by
    dsimp [hypMuMinus]
    exact Real.sqrt_pos.mpr (by linarith [sqrt21_bounds.1])
  have hdiff : 0 < hypTauPlus * hypMuMinus ^ 3 * (1 - 1 / Real.sqrt 21) / 3 * hypLambda4 1 := by
    have h1 : 0 < 1 - 1 / Real.sqrt 21 := sub_pos.mpr (div_lt_one (by positivity) |>.mpr hs21)
    positivity
  have hsplit : -(1 / 6 : ℝ) * hypTauMinus * hypMuPlus ^ 3 * hypLambda2 1 + 1 / 2 * hypLambda3 1 -
      hypTauPlus * hypMuMinus ^ 3 / (3 * Real.sqrt 21) * hypLambda4 1 - hypLambda5 1 =
      (-hypTauMinus * hypMuPlus ^ 3 * hypLambda2 1 / 6 + hypLambda3 1 / 2 -
        hypTauPlus * hypMuMinus ^ 3 / 3 * hypLambda4 1 - hypLambda5 1) +
        hypTauPlus * hypMuMinus ^ 3 * (1 - 1 / Real.sqrt 21) / 3 * hypLambda4 1 := by
    ring
  rw [hsplit, hex]
  linarith

/-- Case-1 counterexample to Eq. (415): at `k = 1`, `q = 1`, `(p, l, m, n) = (0, 0, 0, 0)`,
the true coordinate `b_2^q(1)` equals `0`, whereas Eq. (415) as printed has `2 μ_- / √21 Λ_4^k`
instead of `2 μ_- Λ_4^k`. -/
theorem eq415_printed_counterexample :
    hypMuPlus * hypLambda2 1 - hypLambda3 1 + 2 * hypLambda5 1 +
      2 * hypMuMinus / Real.sqrt 21 * hypLambda4 1 ≠ 0 := by
  have hv : sigmaHMat *ᵥ ![0, 1, 0, 0, 0] = ![(0 : ℤ), 0, 1, 0, 0] := by
    ext i; rw [sigmaHMat_eq]; fin_cases i <;> decide
  have h4 : sigmaHClosedCoeffs 1 0 1 0 0 0 4 = 0 := by
    simpa using (sigmaHClosedCoeffs_at_one 0 1 0 0 0 _ hv).2
  have hex : hypMuPlus * hypLambda2 1 - hypLambda3 1 + 2 * hypLambda5 1 +
      2 * hypMuMinus * hypLambda4 1 = 0 := by
    have hc4 : sigmaHClosedCoeffs 1 0 1 0 0 0 4 =
        hypMuPlus * hypLambda2 1 - hypLambda3 1 + 2 * hypLambda5 1 +
          2 * hypMuMinus * hypLambda4 1 := by
      dsimp [sigmaHClosedCoeffs]; ring
    linarith
  have hl4 : 0 < hypLambda4 1 := hypLambda_pos_at_one.2
  have hs21 : 1 < Real.sqrt 21 := by linarith [sqrt21_bounds.1]
  have hmum : 0 < hypMuMinus := by
    dsimp [hypMuMinus]
    exact Real.sqrt_pos.mpr (by linarith [sqrt21_bounds.1])
  have hneg : 2 * hypMuMinus / Real.sqrt 21 * hypLambda4 1 < 2 * hypMuMinus * hypLambda4 1 := by
    have h1 : 1 / Real.sqrt 21 < 1 := (div_lt_one (by positivity)).mpr hs21
    have hpos : 0 < 2 * hypMuMinus * hypLambda4 1 := by positivity
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_lt_mul_of_pos_right h1 hpos
  linarith

/-- Case-1 counterexample to Eq. (418): at `k = 1`, `m = 1`, `(p, q, l, n) = (0, 0, 0, 0)`,
the true coordinate `b_2^m(1)` equals `1`, whereas Eq. (418) as printed has `-μ_- / (3 √7) Λ_2^k`
instead of `-μ_- / √3 Λ_2^k`. -/
theorem eq418_printed_counterexample :
    -hypMuMinus / (3 * Real.sqrt 7) * hypLambda2 1 + hypLambda3 1 +
      2 * hypMuPlus / Real.sqrt 3 * hypLambda4 1 - 2 * hypLambda5 1 ≠ 1 := by
  have hv : sigmaHMat *ᵥ ![0, 0, 0, 1, 0] = ![(0 : ℤ), 1, 1, 0, 1] := by
    ext i; rw [sigmaHMat_eq]; fin_cases i <;> decide
  have h4 : sigmaHClosedCoeffs 1 0 0 0 1 0 4 = 1 := by
    simpa using (sigmaHClosedCoeffs_at_one 0 0 0 1 0 _ hv).2
  have hc4 : sigmaHClosedCoeffs 1 0 0 0 1 0 4 =
      -hypMuMinus / Real.sqrt 3 * hypLambda2 1 + hypLambda3 1 +
        2 * hypMuPlus / Real.sqrt 3 * hypLambda4 1 - 2 * hypLambda5 1 := by
    dsimp [sigmaHClosedCoeffs]; ring
  have hex1 : -hypMuMinus / Real.sqrt 3 * hypLambda2 1 + hypLambda3 1 +
      2 * hypMuPlus / Real.sqrt 3 * hypLambda4 1 - 2 * hypLambda5 1 = 1 := by linarith
  have hl2 : 0 < hypLambda2 1 := hypLambda_pos_at_one.1
  have hmum : 0 < hypMuMinus := by
    dsimp [hypMuMinus]
    exact Real.sqrt_pos.mpr (by linarith [sqrt21_bounds.1])
  have hlt : Real.sqrt 3 < 3 * Real.sqrt 7 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 3),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 7)]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv : 1 / (3 * Real.sqrt 7) < 1 / Real.sqrt 3 :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  have hdiff : -hypMuMinus / Real.sqrt 3 * hypLambda2 1 <
      -hypMuMinus / (3 * Real.sqrt 7) * hypLambda2 1 := by
    have hpos : 0 < hypMuMinus * hypLambda2 1 := mul_pos hmum hl2
    have hm := mul_lt_mul_of_pos_right hinv hpos
    have hm1 : 1 / (3 * Real.sqrt 7) * (hypMuMinus * hypLambda2 1) =
        -(-hypMuMinus / (3 * Real.sqrt 7) * hypLambda2 1) := by ring
    have hm2 : 1 / Real.sqrt 3 * (hypMuMinus * hypLambda2 1) =
        -(-hypMuMinus / Real.sqrt 3 * hypLambda2 1) := by ring
    rw [hm1, hm2] at hm
    linarith
  linarith

/-- Case-1 counterexample to Eq. (420): at `k = 1`, `n = 1`, `(p, q, l, m) = (0, 0, 0, 0)`,
the true coordinate `b_2^n(1)` equals `-1`, whereas Eq. (420) as printed gives `-1 / √21`. -/
theorem eq420_printed_counterexample :
    -(1 / 126 : ℝ) * (hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * hypLambda2 1 - 3 * hypLambda3 1) +
        2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * hypLambda4 1 - 3 * hypLambda5 1)) ≠ -1 := by
  have hv : sigmaHMat *ᵥ ![0, 0, 0, 0, 1] = ![(0 : ℤ), -2, -2, -1, -1] := by
    ext i; rw [sigmaHMat_eq]; fin_cases i <;> decide
  have hex : sigmaHClosedCoeffs 1 0 0 0 0 1 4 = -1 := by
    simpa using (sigmaHClosedCoeffs_at_one 0 0 0 0 1 _ hv).2
  have hc4 : sigmaHClosedCoeffs 1 0 0 0 0 1 4 =
      -(hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * hypLambda2 1 - 3 * hypLambda3 1) +
          2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * hypLambda4 1 - 3 * hypLambda5 1)) /
        (6 * Real.sqrt 21) := by
    dsimp [sigmaHClosedCoeffs]; ring
  have hex' : -(hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * hypLambda2 1 - 3 * hypLambda3 1) +
      2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * hypLambda4 1 - 3 * hypLambda5 1)) /
      (6 * Real.sqrt 21) = -1 := by linarith
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hrel : -(1 / 126 : ℝ) *
      (hypThetaPlus ^ 2 * (hypMuPlus ^ 3 * hypLambda2 1 - 3 * hypLambda3 1) +
        2 * hypThetaMinus ^ 2 * (hypMuMinus ^ 3 * hypLambda4 1 - 3 * hypLambda5 1)) =
      (-1 : ℝ) / Real.sqrt 21 := by
    rw [← hex']
    have hsne : Real.sqrt 21 ≠ 0 := by positivity
    field_simp [hsne]
    ring_nf; rw [hs21]; ring
  rw [hrel]
  intro hbad
  have hs1 : Real.sqrt 21 = 1 := by
    have hne : Real.sqrt 21 ≠ 0 := by positivity
    field_simp [hne] at hbad
    linarith
  linarith [sqrt21_bounds.1]

end Papers.arxiv_2307_02613

