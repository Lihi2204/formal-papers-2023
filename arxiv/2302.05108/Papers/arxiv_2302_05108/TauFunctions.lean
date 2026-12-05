module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.DeterminantIdentities
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Determinant.CauchyInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tau-Functions and First-Order Differential Rules

Defines the `N`-phase parameter configuration `(2.1)`–`(2.5)` and tau-function matrices `F` and `G`
for the focusing nonlocal nonlinear Schr\"odinger equation, proves basic positivity and
nonvanishing properties of the parameters under `(2.4)`, and establishes the entry derivatives and
first-order differential rules `(2.8a)`–`(2.8b)` of Lemma 2.1.

## Main declarations

- `Papers.arxiv_2302_05108.NPhaseParams`, `IsAdmissibleNPhaseParams`: `N`-phase parameters and
  ordering condition `(2.4)`.
- `Papers.arxiv_2302_05108.matrixF`, `matrixG`, `tauF`, `tauG`, `nPhaseSol`: determinantal
  tau-functions and `N`-phase solution `u = g / f` `(2.1)`–`(2.3)`.
- `Papers.arxiv_2302_05108.hasDerivAt_tauF_t`, `hasDerivAt_tauF_x`:
  first-order differential rules `(2.8a)`–`(2.8b)` of Lemma 2.1.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 2 (`(2.1)`–`(2.5)`), Lemma 2.1 (`(2.8a)`–`(2.8b)`), and Appendix B (`(B.1)`–`(B.2)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex

public section

noncomputable section

/-! ### `N`-phase parameters and admissibility `(2.1)`–`(2.5)` -/

/-- Parameter data `(p_j, q_j, ρ, x_{j0}, χ)` for an `N`-phase solution `(2.1)`–`(2.4)`. -/
structure NPhaseParams (N : ℕ) where
  /-- Spectral parameters `p_j` (`p_0 = 0` in 0-based indexing). -/
  p : Fin N → ℝ
  /-- Spectral parameters `q_j`. -/
  q : Fin N → ℝ
  /-- Positive soliton width/amplitude parameter `ρ > 0`. -/
  ρ : ℝ
  /-- Spatial phase offsets `x_{j0}`. -/
  x0 : Fin N → ℝ
  /-- Overall phase angle `χ`. -/
  χ : ℝ

/-- Ordering and positivity conditions `(2.4)` ensuring nondegeneracy in `Im x ≥ 0`:
`p_1 = 0`, `q_1 < 0 < q_2 < p_2 < ... < q_N < p_N`, and `ρ > 0`. -/
def IsAdmissibleNPhaseParams {N : ℕ} [NeZero N] (P : NPhaseParams N) : Prop :=
  P.p 0 = 0 ∧
  P.q 0 < 0 ∧
  0 < P.ρ ∧
  (∀ j : Fin N, j ≠ 0 → 0 < P.q j ∧ P.q j < P.p j) ∧
  (∀ j k : Fin N, j ≠ 0 → j < k → P.p j < P.q k)

theorem IsAdmissibleNPhaseParams_def {N : ℕ} [NeZero N] (P : NPhaseParams N) :
    IsAdmissibleNPhaseParams P ↔
      P.p 0 = 0 ∧
      P.q 0 < 0 ∧
      0 < P.ρ ∧
      (∀ j : Fin N, j ≠ 0 → 0 < P.q j ∧ P.q j < P.p j) ∧
      (∀ j k : Fin N, j ≠ 0 → j < k → P.p j < P.q k) :=
  Iff.rfl

theorem IsAdmissibleNPhaseParams.p_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : P.p 0 = 0 := hP.1

theorem IsAdmissibleNPhaseParams.q_zero_neg {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : P.q 0 < 0 := hP.2.1

theorem IsAdmissibleNPhaseParams.rho_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : 0 < P.ρ := hP.2.2.1

theorem IsAdmissibleNPhaseParams.q_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {j : Fin N} (hj : j ≠ 0) : 0 < P.q j :=
  (hP.2.2.2.1 j hj).1

theorem IsAdmissibleNPhaseParams.p_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {j : Fin N} (hj : j ≠ 0) : 0 < P.p j :=
  lt_trans (hP.q_pos hj) (hP.2.2.2.1 j hj).2

theorem IsAdmissibleNPhaseParams.q_lt_p {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) : P.q j < P.p j := by
  by_cases hj : j = 0
  · subst hj; rw [hP.1]; exact hP.2.1
  · exact (hP.2.2.2.1 j hj).2

theorem IsAdmissibleNPhaseParams.p_lt_q {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {j k : Fin N} (hj : j ≠ 0) (hjk : j < k) :
    P.p j < P.q k :=
  hP.2.2.2.2 j k hj hjk

theorem IsAdmissibleNPhaseParams.p_sub_q_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) : 0 < P.p j - P.q j :=
  sub_pos.mpr (hP.q_lt_p j)

theorem IsAdmissibleNPhaseParams.p_sub_q_ne_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j k : Fin N) : P.p j - P.q k ≠ 0 := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · apply ne_of_lt
    by_cases hj : j = 0
    · subst hj
      have hk0 : k ≠ 0 := ne_of_gt hjk
      rw [hP.1]
      linarith [(hP.2.2.2.1 k hk0).1]
    · exact sub_neg.mpr (hP.2.2.2.2 j k hj hjk)
  · exact ne_of_gt (hP.p_sub_q_pos j)
  · apply ne_of_gt
    by_cases hk : k = 0
    · subst hk
      have hj0 : j ≠ 0 := ne_of_gt hkj
      have hpj : 0 < P.p j := lt_trans (hP.2.2.2.1 j hj0).1 (hP.2.2.2.1 j hj0).2
      linarith [hP.2.1]
    · exact sub_pos.mpr (lt_trans (lt_trans (hP.q_lt_p k) (hP.2.2.2.2 k j hk hkj)) (hP.q_lt_p j))

theorem IsAdmissibleNPhaseParams.p_injective {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : Function.Injective P.p := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : P.p j < P.q k := by
      by_cases hj : j = 0
      · subst hj; rw [hP.1]; exact (hP.2.2.2.1 k (ne_of_gt hlt)).1
      · exact hP.2.2.2.2 j k hj hlt
    linarith [hP.q_lt_p k]
  · have h1 : P.p k < P.q j := by
      by_cases hk : k = 0
      · subst hk; rw [hP.1]; exact (hP.2.2.2.1 j (ne_of_gt hgt)).1
      · exact hP.2.2.2.2 k j hk hgt
    linarith [hP.q_lt_p j]

theorem IsAdmissibleNPhaseParams.q_injective {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : Function.Injective P.q := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : P.p j < P.q k := by
      by_cases hj : j = 0
      · subst hj; rw [hP.1]; exact (hP.2.2.2.1 k (ne_of_gt hlt)).1
      · exact hP.2.2.2.2 j k hj hlt
    linarith [hP.q_lt_p j]
  · have h1 : P.p k < P.q j := by
      by_cases hk : k = 0
      · subst hk; rw [hP.1]; exact (hP.2.2.2.1 j (ne_of_gt hgt)).1
      · exact hP.2.2.2.2 k j hk hgt
    linarith [hP.q_lt_p k]

theorem IsAdmissibleNPhaseParams.phaseShiftExp_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j k : Fin N) :
    0 < (if j = k then (1 : ℝ) else
      ((P.p j - P.p k) * (P.q j - P.q k)) / ((P.p j - P.q k) * (P.q j - P.p k))) := by
  split_ifs with hjk
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hp : P.p j < P.p k := by
        by_cases hj : j = 0
        · subst hj; rw [hP.1]
          have hk0 : k ≠ 0 := ne_of_gt hlt
          exact lt_trans (hP.2.2.2.1 k hk0).1 (hP.2.2.2.1 k hk0).2
        · exact lt_trans (hP.2.2.2.2 j k hj hlt) (hP.q_lt_p k)
      have hq : P.q j < P.q k := by
        by_cases hj : j = 0
        · subst hj; exact lt_trans hP.2.1 (hP.2.2.2.1 k (ne_of_gt hlt)).1
        · exact lt_trans (hP.q_lt_p j) (hP.2.2.2.2 j k hj hlt)
      have hpq : P.p j < P.q k := by
        by_cases hj : j = 0
        · subst hj; rw [hP.1]; exact (hP.2.2.2.1 k (ne_of_gt hlt)).1
        · exact hP.2.2.2.2 j k hj hlt
      have hqp : P.q j < P.p k := lt_trans (hP.q_lt_p j) hp
      exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr hq))
        (mul_pos_of_neg_of_neg (sub_neg.mpr hpq) (sub_neg.mpr hqp))
    · have hp : P.p k < P.p j := by
        by_cases hk : k = 0
        · subst hk; rw [hP.1]
          have hj0 : j ≠ 0 := ne_of_gt hgt
          exact lt_trans (hP.2.2.2.1 j hj0).1 (hP.2.2.2.1 j hj0).2
        · exact lt_trans (hP.2.2.2.2 k j hk hgt) (hP.q_lt_p j)
      have hq : P.q k < P.q j := by
        by_cases hk : k = 0
        · subst hk; exact lt_trans hP.2.1 (hP.2.2.2.1 j (ne_of_gt hgt)).1
        · exact lt_trans (hP.q_lt_p k) (hP.2.2.2.2 k j hk hgt)
      have hpq : P.q k < P.p j := lt_trans (hP.q_lt_p k) hp
      have hqp : P.p k < P.q j := by
        by_cases hk : k = 0
        · subst hk; rw [hP.1]; exact (hP.2.2.2.1 j (ne_of_gt hgt)).1
        · exact hP.2.2.2.2 k j hk hgt
      exact div_pos (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq))
        (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqp))

/-! ### `N`-phase tau-functions and solution definitions `(2.1)`–`(2.5)` -/

/-- Phase shift exponential `e^{A_{jk}}` `(2.3d)` (defined as `1` on the diagonal `j = k`). -/
@[expose] def phaseShiftExp {N : ℕ} (P : NPhaseParams N) (j k : Fin N) : ℝ :=
  if j = k then 1 else
    ((P.p j - P.p k) * (P.q j - P.q k)) / ((P.p j - P.q k) * (P.q j - P.p k))

theorem phaseShiftExp_def {N : ℕ} (P : NPhaseParams N) (j k : Fin N) :
    phaseShiftExp P j k =
      if j = k then 1 else
        ((P.p j - P.p k) * (P.q j - P.q k)) / ((P.p j - P.q k) * (P.q j - P.p k)) := rfl

/-- Phase shift `A_{jk} = log(e^{A_{jk}})` `(2.3d)`. -/
@[expose] def phaseShiftA {N : ℕ} (P : NPhaseParams N) (j k : Fin N) : ℝ :=
  Real.log (phaseShiftExp P j k)

theorem phaseShiftA_def {N : ℕ} (P : NPhaseParams N) (j k : Fin N) :
    phaseShiftA P j k = Real.log (phaseShiftExp P j k) := rfl

theorem exp_phaseShiftA {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j k : Fin N) :
    Real.exp (phaseShiftA P j k) = phaseShiftExp P j k :=
  Real.exp_log (hP.phaseShiftExp_pos j k)

theorem phaseShiftExp_symm {N : ℕ} (P : NPhaseParams N) (j k : Fin N) :
    phaseShiftExp P j k = phaseShiftExp P k j := by
  simp only [phaseShiftExp]
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte]
    ring

theorem phaseShiftA_symm {N : ℕ} (P : NPhaseParams N) (j k : Fin N) :
    phaseShiftA P j k = phaseShiftA P k j := by
  rw [phaseShiftA, phaseShiftExp_symm, ← phaseShiftA]

/-- Phase shift offset `φ_j = -q_1 ρ δ_{j1}` `(2.3c)`. -/
@[expose] def phiParam {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) : ℝ :=
  if j = 0 then -P.q 0 * P.ρ else 0

theorem phiParam_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) :
    phiParam P j = if j = 0 then -P.q 0 * P.ρ else 0 := rfl

/-- Total phase shift `δ_j = φ_j + (1/2) ∑_{k ≠ j} A_{jk}` `(2.3c)`. -/
@[expose] def deltaParam {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) : ℝ :=
  phiParam P j + (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase j, phaseShiftA P j k

theorem deltaParam_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) :
    deltaParam P j =
      phiParam P j + (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase j, phaseShiftA P j k := rfl

/-- Phase variable `θ_j(x, t) = (p_j - q_j)(x - (p_j + q_j)t - x_{j0})` `(2.3b)`. -/
@[expose] def phaseTheta {N : ℕ} (P : NPhaseParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  ((P.p j - P.q j : ℝ) : ℂ) * (x - ((P.p j + P.q j : ℝ) : ℂ) * t - (P.x0 j : ℂ))

theorem phaseTheta_def {N : ℕ} (P : NPhaseParams N) (j : Fin N) (x t : ℂ) :
    phaseTheta P j x t =
      ((P.p j - P.q j : ℝ) : ℂ) * (x - ((P.p j + P.q j : ℝ) : ℂ) * t - (P.x0 j : ℂ)) := rfl

/-- Diagonal exponential entry `ζ_j(x, t) = exp(-i θ_j + δ_j) / (p_j - q_j)` `(2.3b)`. -/
@[expose] def zetaEntry {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  Complex.exp (-Complex.I * phaseTheta P j x t + (deltaParam P j : ℂ)) /
    ((P.p j - P.q j : ℝ) : ℂ)

theorem zetaEntry_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (x t : ℂ) :
    zetaEntry P j x t =
      Complex.exp (-Complex.I * phaseTheta P j x t + (deltaParam P j : ℂ)) /
        ((P.p j - P.q j : ℝ) : ℂ) := rfl

/-- Tau-function matrix `F(x, t)` with entries `f_{jk} = ζ_j δ_{jk} + 1 / (p_j - q_k)` `(2.2a)`. -/
@[expose] def matrixF {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    (if j = k then zetaEntry P j x t else 0) + 1 / ((P.p j - P.q k : ℝ) : ℂ)

theorem matrixF_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    matrixF P x t =
      Matrix.of fun j k ↦
        (if j = k then zetaEntry P j x t else 0) + 1 / ((P.p j - P.q k : ℝ) : ℂ) := rfl

/-- Numerator matrix `G(x, t)` obtained from `F(x, t)` by replacing row `0` by `1` `(2.2b)`. -/
@[expose] def matrixG {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (matrixF P x t).updateRow 0 (fun _ ↦ 1)

theorem matrixG_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    matrixG P x t = (matrixF P x t).updateRow 0 (fun _ ↦ 1) := rfl

/-- Denominator tau-function `f(x, t) = det F(x, t)` `(2.1)`. -/
@[expose] def tauF {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) : ℂ :=
  (matrixF P x t).det

theorem tauF_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    tauF P x t = (matrixF P x t).det := rfl

/-- Squared amplitude factor
`|g_0|^2 = (1 / q_1)(1 - e^{-2 q_1 ρ}) ∏_{j=2}^N (p_j / q_j)` `(2.3a)`. -/
@[expose] def g0NormSq {N : ℕ} [NeZero N] (P : NPhaseParams N) : ℝ :=
  (1 / P.q 0) * (1 - Real.exp (-2 * P.q 0 * P.ρ)) *
    ∏ j ∈ Finset.univ.erase 0, (P.p j / P.q j)

theorem g0NormSq_def {N : ℕ} [NeZero N] (P : NPhaseParams N) :
    g0NormSq P =
      (1 / P.q 0) * (1 - Real.exp (-2 * P.q 0 * P.ρ)) *
        ∏ j ∈ Finset.univ.erase 0, (P.p j / P.q j) := rfl

theorem IsAdmissibleNPhaseParams.g0NormSq_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) : 0 < g0NormSq P := by
  unfold g0NormSq
  have h1 : 0 < (1 / P.q 0) * (1 - Real.exp (-2 * P.q 0 * P.ρ)) := by
    have hq0 : P.q 0 < 0 := hP.2.1
    have hexp : 1 < Real.exp (-2 * P.q 0 * P.ρ) := Real.one_lt_exp_iff.mpr (by nlinarith [hP.2.2.1])
    exact mul_pos_of_neg_of_neg (one_div_neg.mpr hq0) (sub_neg.mpr hexp)
  refine mul_pos h1 (Finset.prod_pos fun j hj ↦ ?_)
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  have hqj : 0 < P.q j := (hP.2.2.2.1 j hj0).1
  have hpj : 0 < P.p j := lt_trans hqj (hP.2.2.2.1 j hj0).2
  exact div_pos hpj hqj

/-- Complex amplitude prefactor `g_0 = |g_0| e^{i χ}` `(2.3a)`. -/
@[expose] def g0Coeff {N : ℕ} [NeZero N] (P : NPhaseParams N) : ℂ :=
  (Real.sqrt (g0NormSq P) : ℂ) * Complex.exp (Complex.I * (P.χ : ℂ))

theorem g0Coeff_def {N : ℕ} [NeZero N] (P : NPhaseParams N) :
    g0Coeff P = (Real.sqrt (g0NormSq P) : ℂ) * Complex.exp (Complex.I * (P.χ : ℂ)) := rfl

theorem normSq_g0Coeff {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) :
    Complex.normSq (g0Coeff P) = g0NormSq P := by
  rw [g0Coeff_def, map_mul, Complex.normSq_ofReal, mul_comm Complex.I,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    Real.mul_self_sqrt (le_of_lt hP.g0NormSq_pos)]

/-- Numerator tau-function `g(x, t) = g_0 det G(x, t)` `(2.1)`. -/
@[expose] def tauG {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) : ℂ :=
  g0Coeff P * (matrixG P x t).det

theorem tauG_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    tauG P x t = g0Coeff P * (matrixG P x t).det := rfl

/-- `N`-phase solution `u(x, t) = g(x, t) / f(x, t)` `(2.1)`. -/
@[expose] def nPhaseSol {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) : ℂ :=
  tauG P x t / tauF P x t

theorem nPhaseSol_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    nPhaseSol P x t = tauG P x t / tauF P x t := rfl

/-- Background wavenumber sum `μ = ∑_{j=1}^N (p_j - q_j)` `(2.5)`. -/
@[expose] def muTotal {N : ℕ} (P : NPhaseParams N) : ℝ :=
  ∑ j : Fin N, (P.p j - P.q j)

theorem muTotal_def {N : ℕ} (P : NPhaseParams N) :
    muTotal P = ∑ j : Fin N, (P.p j - P.q j) := rfl

/-! ### Entry derivatives and Lemma 2.1 (`(2.8)`–`(2.9)`) -/

theorem hasDerivAt_zetaEntry_x {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zetaEntry P j s t)
      (-Complex.I * ((P.p j - P.q j : ℝ) : ℂ) * zetaEntry P j x t) x := by
  have hθ : HasDerivAt (fun s : ℝ ↦ -Complex.I * phaseTheta P j s t + (deltaParam P j : ℂ))
      (-Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) x := by
    unfold phaseTheta
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x :=
      HasDerivAt.ofReal_comp (hasDerivAt_id x)
    have h2 : HasDerivAt (fun s : ℝ ↦
        -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          ((s : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ))) +
          (deltaParam P j : ℂ))
        (-Complex.I * (((P.p j - P.q j : ℝ) : ℂ) * 1)) x :=
      (((h1.sub_const _).sub_const _).const_mul _).const_mul (-Complex.I) |>.add_const _
    simpa [mul_assoc] using h2
  have hexp := hθ.cexp
  have hdiv := hexp.div_const ((P.p j - P.q j : ℝ) : ℂ)
  unfold zetaEntry
  convert hdiv using 1
  rw [mul_div_assoc]; ring

theorem hasDerivAt_zetaEntry_t {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zetaEntry P j x s)
      (Complex.I * ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ) * zetaEntry P j x t) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ -Complex.I * phaseTheta P j x s + (deltaParam P j : ℂ))
      (Complex.I * ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ)) t := by
    unfold phaseTheta
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      HasDerivAt.ofReal_comp (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦
        -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          ((x : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * (s : ℂ) - (P.x0 j : ℂ))) +
          (deltaParam P j : ℂ))
        (-Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          (-(((P.p j + P.q j : ℝ) : ℂ) * 1)))) t :=
      ((((h1.const_mul _).const_sub _).sub_const _).const_mul _).const_mul (-Complex.I)
        |>.add_const _
    convert h2 using 1
    push_cast
    ring
  have hexp := hθ.cexp
  have hdiv := hexp.div_const ((P.p j - P.q j : ℝ) : ℂ)
  unfold zetaEntry
  convert hdiv using 1
  rw [mul_div_assoc]; ring

theorem hasDerivAt_matrixF_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j k : Fin N) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ matrixF P s t j k)
      (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) x := by
  unfold matrixF
  simp only [Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have h1 := (hasDerivAt_zetaEntry_x P j x t).add_const (1 / ((P.p j - P.q j : ℝ) : ℂ))
    convert h1 using 1
    have hne : ((P.p j - P.q j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_sub_q_pos j))
    push_cast at hne ⊢
    field_simp [hne]
    ring
  · simp only [hjk, ↓reduceIte, zero_add]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 / ((P.p j - P.q k : ℝ) : ℂ))) 0 x := hasDerivAt_const x _
    convert h0 using 1
    have hne : ((P.p j - P.q k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j k)
    push_cast at hne ⊢
    field_simp [hne]
    ring

theorem hasDerivAt_matrixF_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j k : Fin N) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ matrixF P x s j k)
      (Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
        Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) t := by
  unfold matrixF
  simp only [Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have h1 := (hasDerivAt_zetaEntry_t P j x t).add_const (1 / ((P.p j - P.q j : ℝ) : ℂ))
    convert h1 using 1
    have hne : ((P.p j - P.q j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_sub_q_pos j))
    push_cast at hne ⊢
    field_simp [hne]
    ring
  · simp only [hjk, ↓reduceIte, zero_add]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 / ((P.p j - P.q k : ℝ) : ℂ))) 0 t := hasDerivAt_const t _
    convert h0 using 1
    have hne : ((P.p j - P.q k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j k)
    push_cast at hne ⊢
    field_simp [hne]
    ring

/-- First spatial derivative of `|F|` (`(2.8b)` in Lemma 2.1):
`|F|_x = -i μ |F| - i |F(1; 1)|`. -/
theorem hasDerivAt_tauF_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tauF P s t)
      (-Complex.I * (muTotal P : ℂ) * tauF P x t -
        Complex.I * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det) x := by
  unfold tauF
  have hdet := hasDerivAt_det (fun j k ↦ hasDerivAt_matrixF_x hP j k x t)
  convert hdet using 1
  set F := matrixF P x t
  calc
    -Complex.I * (muTotal P : ℂ) * F.det -
        Complex.I * (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det
      = -Complex.I * ∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) * F.det +
          Complex.I * ∑ j : Fin N, ∑ k : Fin N, F.adjugate k j * 1 * 1 := by
        rw [det_borderedMatrix]
        unfold muTotal
        push_cast
        rw [mul_assoc (-Complex.I), Finset.sum_mul]
        ring
    _ = -Complex.I * ∑ j : Fin N, ∑ k : Fin N,
          ((P.p j - P.q k : ℝ) : ℂ) * F j k * F.adjugate k j +
          Complex.I * ∑ j : Fin N, ∑ k : Fin N, F.adjugate k j := by
        congr 1
        · congr 1
          have h1 : ∑ j : Fin N, ((P.p j : ℝ) : ℂ) * F.det =
              ∑ j : Fin N, ∑ k : Fin N, ((P.p j : ℝ) : ℂ) * F j k * F.adjugate k j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hl := sum_mul_adjugate_apply F j j
            simp only [↓reduceIte] at hl
            rw [← hl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          have h2 : ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * F.det =
              ∑ j : Fin N, ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * F j k * F.adjugate k j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hl := sum_adjugate_mul_apply F k k
            simp only [↓reduceIte] at hl
            rw [← hl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          calc
            ∑ j : Fin N, ((P.p j - P.q j : ℝ) : ℂ) * F.det
              = (∑ j : Fin N, ((P.p j : ℝ) : ℂ) * F.det) -
                  (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * F.det) := by
                push_cast
                simp_rw [sub_mul, Finset.sum_sub_distrib]
            _ = ∑ j : Fin N, ∑ k : Fin N,
                  ((P.p j - P.q k : ℝ) : ℂ) * F j k * F.adjugate k j := by
                rw [h1, h2, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                push_cast; ring
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin N, ∑ k : Fin N,
          (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k + Complex.I) * F.adjugate k j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Temporal derivative of `|F|` (`(2.8a)` in Lemma 2.1):
`|F|_t = i ∑ (p_j^2 - q_j^2) |F| + i (|F(1; p)| + |F(q; 1)|)`. -/
theorem hasDerivAt_tauF_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tauF P x s)
      (Complex.I * (∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ)) * tauF P x t +
        Complex.I *
          ((borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det +
            (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det)) t := by
  unfold tauF
  have hdet := hasDerivAt_det (fun j k ↦ hasDerivAt_matrixF_t hP j k x t)
  convert hdet using 1
  set F := matrixF P x t
  calc
    Complex.I * (∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ)) * F.det +
        Complex.I *
          ((borderedMatrix F (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det +
            (borderedMatrix F (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det)
      = Complex.I * ∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ) * F.det -
          Complex.I * ∑ j : Fin N, ∑ k : Fin N,
            ((P.p j + P.q k : ℝ) : ℂ) * F.adjugate k j := by
        rw [det_borderedMatrix, det_borderedMatrix]
        push_cast
        rw [mul_assoc Complex.I, Finset.sum_mul]
        have hsum :
            (∑ j : Fin N, ∑ k : Fin N, F.adjugate k j * (P.p j : ℂ) * 1) +
            (∑ j : Fin N, ∑ k : Fin N, F.adjugate k j * 1 * (P.q k : ℂ)) =
            ∑ j : Fin N, ∑ k : Fin N, ((P.p j : ℂ) + (P.q k : ℂ)) * F.adjugate k j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [← hsum]
        ring
    _ = Complex.I * ∑ j : Fin N, ∑ k : Fin N,
          ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * F j k * F.adjugate k j -
          Complex.I * ∑ j : Fin N, ∑ k : Fin N,
            ((P.p j + P.q k : ℝ) : ℂ) * F.adjugate k j := by
        congr 2
        have h1 : ∑ j : Fin N, ((P.p j ^ 2 : ℝ) : ℂ) * F.det =
            ∑ j : Fin N, ∑ k : Fin N, ((P.p j ^ 2 : ℝ) : ℂ) * F j k * F.adjugate k j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hl := sum_mul_adjugate_apply F j j
          simp only [↓reduceIte] at hl
          rw [← hl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have h2 : ∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * F.det =
            ∑ j : Fin N, ∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * F j k * F.adjugate k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hl := sum_adjugate_mul_apply F k k
          simp only [↓reduceIte] at hl
          rw [← hl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        calc
          ∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ) * F.det
            = (∑ j : Fin N, ((P.p j ^ 2 : ℝ) : ℂ) * F.det) -
                (∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * F.det) := by
              push_cast
              simp_rw [sub_mul, Finset.sum_sub_distrib]
          _ = ∑ j : Fin N, ∑ k : Fin N,
                ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * F j k * F.adjugate k j := by
              rw [h1, h2, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast; ring
    _ = ∑ j : Fin N, ∑ k : Fin N,
          (Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * F j k -
            Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * F.adjugate k j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

end

end

end Papers.arxiv_2302_05108
