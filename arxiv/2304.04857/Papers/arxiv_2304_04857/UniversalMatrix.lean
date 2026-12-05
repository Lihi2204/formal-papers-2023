module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.GaugeKinematics
public import Papers.arxiv_2304_04857.UniversalSeries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Universal Matrix Functions, Invertibility, and Termwise Differentiation

This module constructs the convergent matrix-valued functions $\gamma(A) = G(\hat{A})$,
$\rho(A)$, and $\rho^{-1}(A) = \gamma(A) - \mathrm{i}\hat{A}$ for the universal Lie-Poisson
gauge model of Section 1 (Eqs. (1.15), (1.13)) of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics*
(`arXiv:2304.04857v2`), proves their commutative limits and mutual invertibility on
$\|\mathrm{i}\hat{A}\|_\infty < 2\pi$, and establishes termwise Fréchet and partial
differentiation.

## Main declarations

* `Papers.«arxiv-2304.04857».universalDomain`: The open convex convergence domain
  $\{A \mid \|\mathrm{i}\hat{A}\|_\infty < 2\pi\}$.
* `Papers.«arxiv-2304.04857».universalGamma` and
  `Papers.«arxiv-2304.04857».universalRho`: The matrix series
  $\gamma(A) = \sum_{n=0}^{\infty} \frac{B_n^+}{n!} (\mathrm{i}\hat{A})^n$ and
  $\rho(A) = \sum_{n=0}^{\infty} \frac{1}{(n+1)!} (\mathrm{i}\hat{A})^n$ (Eq. (1.15)),
  together with `universalGammaPrinted` using `bernoulli n`.
* `Papers.«arxiv-2304.04857».universalRhoInv`: The relation $\rho^{-1}(A) = \gamma(A) -
  \mathrm{i}\hat{A}$ (Eq. (1.15)), with `universalRhoInv_mul_universalRho` and
  `universalRho_mul_universalRhoInv` on `universalDomain sc`.
* `Papers.«arxiv-2304.04857».universalGamma_commutativeMatrixLimit` and
  `Papers.«arxiv-2304.04857».universalRho_commutativeMatrixLimit`: Classical limits
  $\lim_{\lambda \to 0} \gamma_\lambda(A) = \mathbb{1}$ and
  $\lim_{\lambda \to 0} \rho_\lambda(A) = \mathbb{1}$ (Eq. (1.13)).
* `Papers.«arxiv-2304.04857».partialDeriv_universalGamma` and
  `Papers.«arxiv-2304.04857».partialDeriv_universalRho`: Termwise partial differentiation of
  `universalGamma` on `universalDomain sc` and `universalRho` globally.

## Source correspondence

* Section 1, Eq. (1.13) (line 214): `universalGamma_commutativeMatrixLimit`,
  `universalRho_commutativeMatrixLimit`
* Section 1, Eq. (1.15) (lines 241–245): `universalGamma`, `universalRho`,
  `universalRhoInv`, `universalRhoInv_mul_universalRho`, `universalRho_mul_universalRhoInv`

## Formalization notes

In Eq. (1.16) (lines 251–253), the literal printed coefficient `bernoulli n / n!` defines
`universalGammaPrinted`; we prove convergence of the `bernoulli' n / n!` series `universalGamma`
alongside `universalGammaPrinted` for testing the literal `bernoulli n` convention (see
`Papers/arxiv-2304.04857/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix Nat

section UniversalDomainAndSeries

variable {d : ℕ}

/-- The open convergence domain $\{A \in \mathbb{R}^d \mid \|\mathrm{i}\hat{A}\|_\infty < 2\pi\}$
for the universal Bernoulli matrix series `universalGamma`. -/
def universalDomain (sc : LieStructureConstants d) : Set (Fin d → ℝ) :=
  {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < 2 * Real.pi}

lemma universalDomain_def (sc : LieStructureConstants d) :
    universalDomain sc = {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < 2 * Real.pi} := by
  rw [universalDomain]

@[simp]
lemma mem_universalDomain_iff (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    A ∈ universalDomain sc ↔ matInfNorm (adjMatrix sc A) < 2 * Real.pi := by
  rw [universalDomain_def, Set.mem_ofPred_eq]

@[simp]
lemma adjMatrix_zero (sc : LieStructureConstants d) : adjMatrix sc 0 = 0 := by
  ext a b
  simp

lemma zero_mem_universalDomain (sc : LieStructureConstants d) :
    (0 : Fin d → ℝ) ∈ universalDomain sc := by
  rw [mem_universalDomain_iff, adjMatrix_zero, matInfNorm_zero]
  positivity

lemma isOpen_universalDomain_set (sc : LieStructureConstants d) :
    IsOpen (universalDomain sc) := by
  rw [universalDomain_def]
  exact isOpen_universalDomain sc

lemma adjMatrix_smul_add (sc : LieStructureConstants d) (a b : ℝ) (x y : Fin d → ℝ) :
    adjMatrix sc (a • x + b • y) = a • adjMatrix sc x + b • adjMatrix sc y := by
  ext i j
  simp only [adjMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  calc
    ∑ t : Fin d, sc.f t i j * (a * x t + b * y t)
      = ∑ t : Fin d, (a * (sc.f t i j * x t) + b * (sc.f t i j * y t)) := by
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = a * ∑ t : Fin d, sc.f t i j * x t + b * ∑ t : Fin d, sc.f t i j * y t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma convex_adjMatrix_ball (sc : LieStructureConstants d) (R : ℝ) :
    Convex ℝ {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < R} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [adjMatrix_smul_add]
  have h1 : matInfNorm (a • adjMatrix sc x + b • adjMatrix sc y) ≤
      matInfNorm (a • adjMatrix sc x) + matInfNorm (b • adjMatrix sc y) :=
    matInfNorm_add_le _ _
  have h2 : matInfNorm (a • adjMatrix sc x) = a * matInfNorm (adjMatrix sc x) := by
    rw [matInfNorm_smul, abs_of_nonneg ha]
  have h3 : matInfNorm (b • adjMatrix sc y) = b * matInfNorm (adjMatrix sc y) := by
    rw [matInfNorm_smul, abs_of_nonneg hb]
  rw [h2, h3] at h1
  have hlt : a * matInfNorm (adjMatrix sc x) + b * matInfNorm (adjMatrix sc y) < R := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc
        a * matInfNorm (adjMatrix sc x) + b * matInfNorm (adjMatrix sc y)
          < a * R + b * matInfNorm (adjMatrix sc y) := by
            gcongr
        _ ≤ a * R + b * R := by
            gcongr
        _ = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
  exact h1.trans_lt hlt

lemma isPreconnected_adjMatrix_ball (sc : LieStructureConstants d) (R : ℝ) :
    IsPreconnected {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < R} :=
  (convex_adjMatrix_ball sc R).isPreconnected

lemma isOpen_adjMatrix_ball (sc : LieStructureConstants d) (R : ℝ) :
    IsOpen {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < R} :=
  isOpen_lt (continuous_matInfNorm_comp (continuous_adjMatrix_entry sc)) continuous_const

/-- The $n$-th matrix term $\frac{B_n^+}{n!} (\mathrm{i}\hat{A})^n$ of `universalGamma`. -/
noncomputable def universalGammaTerm (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  universalSeriesCoeff n • (adjMatrix sc A) ^ n

lemma universalGammaTerm_def (sc : LieStructureConstants d) (n : ℕ) (A : Fin d → ℝ) :
    universalGammaTerm sc n A = universalSeriesCoeff n • (adjMatrix sc A) ^ n := by
  rw [universalGammaTerm]

@[simp]
lemma universalGammaTerm_apply (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (i j : Fin d) :
    universalGammaTerm sc n A i j = universalSeriesCoeff n * ((adjMatrix sc A) ^ n) i j := by
  rw [universalGammaTerm_def, Matrix.smul_apply, smul_eq_mul]

/-- The convergent universal matrix function $\gamma(A) = G(\hat{A}) =
\sum_{n=0}^{\infty} \frac{B_n^+}{n!} (\mathrm{i}\hat{A})^n$ (Eqs. (1.15) and
(1.16)). -/
noncomputable def universalGamma (sc : LieStructureConstants d)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑' n : ℕ, universalGammaTerm sc n A i j

lemma universalGamma_def (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    universalGamma sc A = Matrix.of fun i j ↦ ∑' n : ℕ, universalGammaTerm sc n A i j := by
  rw [universalGamma]

@[simp]
lemma universalGamma_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) (i j : Fin d) :
    universalGamma sc A i j = ∑' n : ℕ, universalGammaTerm sc n A i j := by
  rw [universalGamma_def, Matrix.of_apply]

/-- The $n$-th Taylor coefficient $\frac{1}{(n+1)!}$ of the entire series
$\frac{e^z - 1}{z} = \sum_{n=0}^{\infty} \frac{z^n}{(n+1)!}$ defining the universal matrix
$\rho(A)$. -/
noncomputable def universalRhoCoeff (n : ℕ) : ℝ :=
  1 / ((n + 1)! : ℝ)

lemma universalRhoCoeff_def (n : ℕ) :
    universalRhoCoeff n = 1 / ((n + 1)! : ℝ) := by
  rw [universalRhoCoeff]

@[simp]
lemma universalRhoCoeff_zero : universalRhoCoeff 0 = 1 := by
  simp [universalRhoCoeff_def]

lemma universalRhoCoeff_nonneg (n : ℕ) : 0 ≤ universalRhoCoeff n := by
  rw [universalRhoCoeff_def]
  positivity

lemma universalRhoCoeff_le_inv_factorial (n : ℕ) :
    universalRhoCoeff n ≤ 1 / (n ! : ℝ) := by
  rw [universalRhoCoeff_def]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

/-- The $n$-th matrix term $\frac{1}{(n+1)!} (\mathrm{i}\hat{A})^n$ of `universalRho`. -/
noncomputable def universalRhoTerm (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  universalRhoCoeff n • (adjMatrix sc A) ^ n

lemma universalRhoTerm_def (sc : LieStructureConstants d) (n : ℕ) (A : Fin d → ℝ) :
    universalRhoTerm sc n A = universalRhoCoeff n • (adjMatrix sc A) ^ n := by
  rw [universalRhoTerm]

@[simp]
lemma universalRhoTerm_apply (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (i j : Fin d) :
    universalRhoTerm sc n A i j = universalRhoCoeff n * ((adjMatrix sc A) ^ n) i j := by
  rw [universalRhoTerm_def, Matrix.smul_apply, smul_eq_mul]

/-- The convergent universal matrix function $\rho(A) = (\gamma(A) - \mathrm{i}\hat{A})^{-1} =
\sum_{n=0}^{\infty} \frac{1}{(n+1)!} (\mathrm{i}\hat{A})^n$ (Eq. (1.15)). -/
noncomputable def universalRho (sc : LieStructureConstants d)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑' n : ℕ, universalRhoTerm sc n A i j

lemma universalRho_def (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    universalRho sc A = Matrix.of fun i j ↦ ∑' n : ℕ, universalRhoTerm sc n A i j := by
  rw [universalRho]

@[simp]
lemma universalRho_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) (i j : Fin d) :
    universalRho sc A i j = ∑' n : ℕ, universalRhoTerm sc n A i j := by
  rw [universalRho_def, Matrix.of_apply]

/-- The universal relation $\rho^{-1}(A) = \gamma(A) - \mathrm{i}\hat{A}$
(Eq. (1.15), line 244, and Eq. (A.4), line 805:
$(\rho^{-1})^e_q = \gamma^e_q - f^{te}_q A_t$). -/
def universalRhoInv (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  γ A - adjMatrix sc A

lemma universalRhoInv_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ) :
    universalRhoInv sc γ A = γ A - adjMatrix sc A := by
  rw [universalRhoInv]

@[simp]
lemma universalRhoInv_apply (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (e q : Fin d) :
    universalRhoInv sc γ A e q = γ A e q - ∑ t : Fin d, sc.f t e q * A t := by
  rw [universalRhoInv_def, Matrix.sub_apply, adjMatrix_apply]

/-- If $\rho^{-1}(A) = \gamma(A) - \mathrm{i}\hat{A}$ and $\rho^{-1}(A)\rho(A) = \mathbb{1}$, then
$\gamma(A)\rho(A) = \mathbb{1} + \mathrm{i}\hat{A}\rho(A)$ (used in Appendix B, lines 932 and
939). -/
theorem universal_gamma_mul_rho (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (hinv : universalRhoInv sc γ A * ρ A = 1) :
    γ A * ρ A = 1 + adjMatrix sc A * ρ A := by
  have hsub : γ A * ρ A - adjMatrix sc A * ρ A = 1 := by
    rw [← sub_mul, ← universalRhoInv_def]
    exact hinv
  calc
    γ A * ρ A = (γ A * ρ A - adjMatrix sc A * ρ A) + adjMatrix sc A * ρ A := by abel
    _ = 1 + adjMatrix sc A * ρ A := by rw [hsub]

/-- The $n$-th matrix term of the literal printed universal series Eq. (1.16) using
`bernoulli n`. -/
noncomputable def universalGammaPrintedTerm (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  universalSeriesCoeffPrinted n • (adjMatrix sc A) ^ n

lemma universalGammaPrintedTerm_def (sc : LieStructureConstants d) (n : ℕ) (A : Fin d → ℝ) :
    universalGammaPrintedTerm sc n A = universalSeriesCoeffPrinted n • (adjMatrix sc A) ^ n := by
  rw [universalGammaPrintedTerm]

@[simp]
lemma universalGammaPrintedTerm_apply (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (i j : Fin d) :
    universalGammaPrintedTerm sc n A i j =
      universalSeriesCoeffPrinted n * ((adjMatrix sc A) ^ n) i j := by
  rw [universalGammaPrintedTerm_def, Matrix.smul_apply, smul_eq_mul]

/-- The literal printed matrix series $\sum_{n=0}^{\infty} \frac{B_n^-}{n!}
(\mathrm{i}\hat{A})^n$ from Eq. (1.16) (with $B_1^- = -1/2$). -/
noncomputable def universalGammaPrinted (sc : LieStructureConstants d)
    (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑' n : ℕ, universalGammaPrintedTerm sc n A i j

lemma universalGammaPrinted_def (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    universalGammaPrinted sc A =
      Matrix.of fun i j ↦ ∑' n : ℕ, universalGammaPrintedTerm sc n A i j := by
  rw [universalGammaPrinted]

@[simp]
lemma universalGammaPrinted_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) (i j : Fin d) :
    universalGammaPrinted sc A i j = ∑' n : ℕ, universalGammaPrintedTerm sc n A i j := by
  rw [universalGammaPrinted_def, Matrix.of_apply]

end UniversalDomainAndSeries

section SummabilityAndLimits

variable {d : ℕ}

lemma summable_norm_universalGammaTerm {sc : LieStructureConstants d} {A : Fin d → ℝ}
    (hA : A ∈ universalDomain sc) (i j : Fin d) :
    Summable fun n : ℕ ↦ ‖universalGammaTerm sc n A i j‖ := by
  rw [mem_universalDomain_iff] at hA
  have hpi : 0 < 2 * Real.pi := by positivity
  have hr_nn : 0 ≤ matInfNorm (adjMatrix sc A) / (2 * Real.pi) :=
    div_nonneg (matInfNorm_nonneg _) hpi.le
  have hr_lt : matInfNorm (adjMatrix sc A) / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hA
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left 4)
  rw [universalGammaTerm_apply, Real.norm_eq_abs, abs_mul, div_pow]
  calc
    |universalSeriesCoeff n| * |((adjMatrix sc A) ^ n) i j|
      ≤ (4 / (2 * Real.pi) ^ n) * (matInfNorm (adjMatrix sc A)) ^ n :=
        mul_le_mul (abs_universalSeriesCoeff_le n)
          (abs_pow_apply_le_matInfNorm (adjMatrix sc A) n i j) (abs_nonneg _) (by positivity)
    _ = 4 * ((matInfNorm (adjMatrix sc A)) ^ n / (2 * Real.pi) ^ n) := by ring

lemma summable_universalGammaTerm {sc : LieStructureConstants d} {A : Fin d → ℝ}
    (hA : A ∈ universalDomain sc) (i j : Fin d) :
    Summable fun n : ℕ ↦ universalGammaTerm sc n A i j :=
  (summable_norm_universalGammaTerm hA i j).of_norm

lemma summable_norm_universalGammaPrintedTerm {sc : LieStructureConstants d} {A : Fin d → ℝ}
    (hA : A ∈ universalDomain sc) (i j : Fin d) :
    Summable fun n : ℕ ↦ ‖universalGammaPrintedTerm sc n A i j‖ := by
  rw [mem_universalDomain_iff] at hA
  have hpi : 0 < 2 * Real.pi := by positivity
  have hr_nn : 0 ≤ matInfNorm (adjMatrix sc A) / (2 * Real.pi) :=
    div_nonneg (matInfNorm_nonneg _) hpi.le
  have hr_lt : matInfNorm (adjMatrix sc A) / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hA
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left 4)
  rw [universalGammaPrintedTerm_apply, Real.norm_eq_abs, abs_mul, div_pow]
  calc
    |universalSeriesCoeffPrinted n| * |((adjMatrix sc A) ^ n) i j|
      ≤ (4 / (2 * Real.pi) ^ n) * (matInfNorm (adjMatrix sc A)) ^ n :=
        mul_le_mul (abs_universalSeriesCoeffPrinted_le n)
          (abs_pow_apply_le_matInfNorm (adjMatrix sc A) n i j) (abs_nonneg _) (by positivity)
    _ = 4 * ((matInfNorm (adjMatrix sc A)) ^ n / (2 * Real.pi) ^ n) := by ring

lemma summable_universalGammaPrintedTerm {sc : LieStructureConstants d} {A : Fin d → ℝ}
    (hA : A ∈ universalDomain sc) (i j : Fin d) :
    Summable fun n : ℕ ↦ universalGammaPrintedTerm sc n A i j :=
  (summable_norm_universalGammaPrintedTerm hA i j).of_norm

lemma summable_norm_universalRhoTerm (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (i j : Fin d) :
    Summable fun n : ℕ ↦ ‖universalRhoTerm sc n A i j‖ := by
  have hexp : Summable fun n : ℕ ↦ (matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (x := matInfNorm (adjMatrix sc A))).summable
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp
  rw [universalRhoTerm_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (universalRhoCoeff_nonneg n)]
  calc
    universalRhoCoeff n * |((adjMatrix sc A) ^ n) i j|
      ≤ (1 / (n ! : ℝ)) * (matInfNorm (adjMatrix sc A)) ^ n :=
        mul_le_mul (universalRhoCoeff_le_inv_factorial n)
          (abs_pow_apply_le_matInfNorm (adjMatrix sc A) n i j) (abs_nonneg _) (by positivity)
    _ = (matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ) := by ring

lemma summable_universalRhoTerm (sc : LieStructureConstants d) (A : Fin d → ℝ) (i j : Fin d) :
    Summable fun n : ℕ ↦ universalRhoTerm sc n A i j :=
  (summable_norm_universalRhoTerm sc A i j).of_norm

@[simp]
lemma universalGamma_zero (sc : LieStructureConstants d) :
    universalGamma sc 0 = 1 := by
  ext i j
  rw [universalGamma_apply]
  have hterm : (fun n : ℕ ↦ universalGammaTerm sc n 0 i j) =
      fun n ↦ if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
    ext n
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · simp [adjMatrix_zero]
  rw [hterm, tsum_ite_eq]

@[simp]
lemma universalRho_zero (sc : LieStructureConstants d) :
    universalRho sc 0 = 1 := by
  ext i j
  rw [universalRho_apply]
  have hterm : (fun n : ℕ ↦ universalRhoTerm sc n 0 i j) =
      fun n ↦ if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
    ext n
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · simp [adjMatrix_zero]
  rw [hterm, tsum_ite_eq]

@[simp]
lemma universalGamma_zero_sc (A : Fin d → ℝ) :
    universalGamma (LieStructureConstants.zero d) A = 1 := by
  ext i j
  rw [universalGamma_apply]
  have hterm : (fun n : ℕ ↦ universalGammaTerm (LieStructureConstants.zero d) n A i j) =
      fun n ↦ if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
    ext n
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · have hadj : adjMatrix (LieStructureConstants.zero d) A = 0 := by ext a b; simp
      simp [hadj]
  rw [hterm, tsum_ite_eq]

@[simp]
lemma universalRho_zero_sc (A : Fin d → ℝ) :
    universalRho (LieStructureConstants.zero d) A = 1 := by
  ext i j
  rw [universalRho_apply]
  have hterm : (fun n : ℕ ↦ universalRhoTerm (LieStructureConstants.zero d) n A i j) =
      fun n ↦ if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
    ext n
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · have hadj : adjMatrix (LieStructureConstants.zero d) A = 0 := by ext a b; simp
      simp [hadj]
  rw [hterm, tsum_ite_eq]

@[simp]
lemma universalGammaPrinted_zero (sc : LieStructureConstants d) :
    universalGammaPrinted sc 0 = 1 := by
  ext i j
  rw [universalGammaPrinted_apply]
  have hterm : (fun n : ℕ ↦ universalGammaPrintedTerm sc n 0 i j) =
      fun n ↦ if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0 := by
    ext n
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · simp [adjMatrix_zero]
  rw [hterm, tsum_ite_eq]

private lemma adjMatrix_smul_sc (lam : ℝ) (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    adjMatrix (sc.smul lam) A = lam • adjMatrix sc A := by
  ext i j
  simp only [adjMatrix_apply, LieStructureConstants.smul_f, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Classical/commutative limit of the universal $\gamma_\lambda(A)$ matrix:
$\lim_{\lambda \to 0} \gamma_\lambda(A) = \mathbb{1}$ (Eq. (1.13)). -/
theorem universalGamma_commutativeMatrixLimit (sc : LieStructureConstants d) :
    CommutativeMatrixLimit (fun lam ↦ universalGamma (sc.smul lam)) := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  let ε₀ : ℝ := Real.pi / (matInfNorm (adjMatrix sc A) + 1)
  have hε₀ : 0 < ε₀ := div_pos Real.pi_pos (by linarith [matInfNorm_nonneg (adjMatrix sc A)])
  let bound : ℕ → ℝ := fun n ↦ 4 * ((1 / 2 : ℝ) ^ n)
  have hbound : Summable bound := (summable_geometric_two).mul_left 4
  have htend :
      ∀ n : ℕ,
        Filter.Tendsto (fun lam : ℝ ↦ universalGammaTerm (sc.smul lam) n A i j) (nhds 0)
          (nhds (if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0)) := by
    intro n
    have hfun :
        (fun lam : ℝ ↦ universalGammaTerm (sc.smul lam) n A i j) =
          fun lam ↦ universalSeriesCoeff n * ((adjMatrix sc A) ^ n) i j * lam ^ n := by
      ext lam
      rw [universalGammaTerm_apply, adjMatrix_smul_sc, smul_pow, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h0 : (0 : ℝ) = universalSeriesCoeff (n + 1) *
          ((adjMatrix sc A) ^ (n + 1)) i j * (0 : ℝ) ^ (n + 1) := by simp
      conv_rhs => rw [h0]
      exact tendsto_const_nhds.mul (Filter.Tendsto.pow Filter.tendsto_id (n + 1))
  have hdom :
      ∀ᶠ lam : ℝ in nhds 0, ∀ n : ℕ,
        ‖universalGammaTerm (sc.smul lam) n A i j‖ ≤ bound n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with lam hlam n
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
    have hle : |lam| * matInfNorm (adjMatrix sc A) ≤ Real.pi := by
      have h1 : |lam| * matInfNorm (adjMatrix sc A) ≤
          (Real.pi / (matInfNorm (adjMatrix sc A) + 1)) * matInfNorm (adjMatrix sc A) :=
        mul_le_mul_of_nonneg_right hlam.le (matInfNorm_nonneg _)
      have h2 : matInfNorm (adjMatrix sc A) ≤ matInfNorm (adjMatrix sc A) + 1 := by linarith
      have hden : 0 < matInfNorm (adjMatrix sc A) + 1 := by
        linarith [matInfNorm_nonneg (adjMatrix sc A)]
      calc
        |lam| * matInfNorm (adjMatrix sc A)
          ≤ Real.pi * (matInfNorm (adjMatrix sc A) / (matInfNorm (adjMatrix sc A) + 1)) := by
            linarith [show Real.pi / (matInfNorm (adjMatrix sc A) + 1) *
                matInfNorm (adjMatrix sc A) =
              Real.pi * (matInfNorm (adjMatrix sc A) / (matInfNorm (adjMatrix sc A) + 1)) by ring]
        _ ≤ Real.pi * 1 := by
            gcongr
            exact (div_le_one hden).mpr h2
        _ = Real.pi := mul_one Real.pi
    rw [universalGammaTerm_apply, Real.norm_eq_abs, abs_mul]
    calc
      |universalSeriesCoeff n| * |((adjMatrix (sc.smul lam) A) ^ n) i j|
        ≤ (4 / (2 * Real.pi) ^ n) * (matInfNorm (adjMatrix (sc.smul lam) A)) ^ n :=
          mul_le_mul (abs_universalSeriesCoeff_le n)
            (abs_pow_apply_le_matInfNorm _ n i j) (abs_nonneg _) (by positivity)
      _ = 4 * ((|lam| * matInfNorm (adjMatrix sc A)) / (2 * Real.pi)) ^ n := by
          rw [adjMatrix_smul_sc, matInfNorm_smul, div_pow]
          ring
      _ ≤ 4 * (Real.pi / (2 * Real.pi)) ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ n) (by norm_num)
          · exact div_nonneg (mul_nonneg (abs_nonneg _) (matInfNorm_nonneg _)) (by positivity)
          · exact div_le_div_of_nonneg_right hle (by positivity)
      _ = bound n := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          have hhalf : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [hpi_ne]
          rw [hhalf]
  have htsum := tendsto_tsum_of_dominated_convergence hbound htend hdom
  simpa only [universalGamma_apply, tsum_ite_eq] using htsum

/-- Classical/commutative limit of the universal $\rho_\lambda(A)$ matrix:
$\lim_{\lambda \to 0} \rho_\lambda(A) = \mathbb{1}$ (Eq. (1.13)). -/
theorem universalRho_commutativeMatrixLimit (sc : LieStructureConstants d) :
    CommutativeMatrixLimit (fun lam ↦ universalRho (sc.smul lam)) := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  let bound : ℕ → ℝ := fun n ↦ (matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ)
  have hbound : Summable bound := by
    simpa only [bound, div_eq_mul_inv, mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (x := matInfNorm (adjMatrix sc A))).summable
  have htend :
      ∀ n : ℕ,
        Filter.Tendsto (fun lam : ℝ ↦ universalRhoTerm (sc.smul lam) n A i j) (nhds 0)
          (nhds (if n = 0 then (1 : Matrix (Fin d) (Fin d) ℝ) i j else 0)) := by
    intro n
    have hfun :
        (fun lam : ℝ ↦ universalRhoTerm (sc.smul lam) n A i j) =
          fun lam ↦ universalRhoCoeff n * ((adjMatrix sc A) ^ n) i j * lam ^ n := by
      ext lam
      rw [universalRhoTerm_apply, adjMatrix_smul_sc, smul_pow, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    rcases n with _ | n
    · simp [Matrix.one_apply]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h0 : (0 : ℝ) = universalRhoCoeff (n + 1) *
          ((adjMatrix sc A) ^ (n + 1)) i j * (0 : ℝ) ^ (n + 1) := by simp
      conv_rhs => rw [h0]
      exact tendsto_const_nhds.mul (Filter.Tendsto.pow Filter.tendsto_id (n + 1))
  have hdom :
      ∀ᶠ lam : ℝ in nhds 0, ∀ n : ℕ,
        ‖universalRhoTerm (sc.smul lam) n A i j‖ ≤ bound n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with lam hlam n
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam
    rw [universalRhoTerm_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (universalRhoCoeff_nonneg n)]
    calc
      universalRhoCoeff n * |((adjMatrix (sc.smul lam) A) ^ n) i j|
        ≤ (1 / (n ! : ℝ)) * (|lam| * matInfNorm (adjMatrix sc A)) ^ n := by
          rw [adjMatrix_smul_sc, ← matInfNorm_smul lam (adjMatrix sc A)]
          exact mul_le_mul (universalRhoCoeff_le_inv_factorial n)
            (abs_pow_apply_le_matInfNorm _ n i j) (abs_nonneg _) (by positivity)
      _ ≤ (1 / (n ! : ℝ)) * (1 * matInfNorm (adjMatrix sc A)) ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ n) (by positivity)
          · exact mul_nonneg (abs_nonneg _) (matInfNorm_nonneg _)
          · exact mul_le_mul_of_nonneg_right hlam.le (matInfNorm_nonneg _)
      _ = bound n := by
          simp only [bound, one_mul]
          ring
  have htsum := tendsto_tsum_of_dominated_convergence hbound htend hdom
  simpa only [universalRho_apply, tsum_ite_eq] using htsum

end SummabilityAndLimits

section PowerSeriesAndInverse

variable {d : ℕ}

private noncomputable def dividedExp (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1)! : ℚ))

private lemma coeff_dividedExp (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (dividedExp R) = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) :=
  PowerSeries.coeff_mk n _

private lemma X_mul_dividedExp_eq_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * dividedExp R = PowerSeries.exp R - 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_dividedExp, PowerSeries.coeff_exp]

private lemma bernoulli'PowerSeries_mul_dividedExp (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulli'PowerSeries R * dividedExp R = PowerSeries.exp R :=
  PowerSeries.mul_X_cancel <| by
    have h1 := bernoulli'PowerSeries_mul_exp_sub_one R
    have h2 := X_mul_dividedExp_eq_exp_sub_one R
    linear_combination bernoulli'PowerSeries R * h2 + h1

private lemma bernoulli'PowerSeries_sub_X_mul_dividedExp
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (bernoulli'PowerSeries R - PowerSeries.X) * dividedExp R = 1 := by
  rw [sub_mul, bernoulli'PowerSeries_mul_dividedExp, X_mul_dividedExp_eq_exp_sub_one]
  ring

private lemma universalRhoInv_universalGamma_apply (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (i k : Fin d) :
    universalRhoInv sc (universalGamma sc) A i k =
      ∑' n : ℕ, universalGammaPrintedTerm sc n A i k := by
  rw [universalRhoInv_def, Matrix.sub_apply, universalGamma_apply]
  have hdiff : HasSum (fun n : ℕ ↦ if n = 1 then adjMatrix sc A i k else 0)
      (adjMatrix sc A i k) :=
    hasSum_ite_eq 1 (adjMatrix sc A i k)
  have hsub := ((summable_universalGammaTerm hA i k).hasSum).sub hdiff
  have hfun :
      (fun n : ℕ ↦ universalGammaTerm sc n A i k -
          (if n = 1 then adjMatrix sc A i k else 0)) =
        fun n : ℕ ↦ universalGammaPrintedTerm sc n A i k := by
    ext n
    by_cases hn : n = 1
    · subst hn
      simp [universalGammaTerm_apply, universalGammaPrintedTerm_apply, universalSeriesCoeff_one,
        universalSeriesCoeffPrinted_one]
      ring
    · have hc := universalSeriesCoeff_sub_printed n
      simp only [hn, ↓reduceIte] at hc
      have hce : universalSeriesCoeffPrinted n = universalSeriesCoeff n := by linarith
      simp [universalGammaTerm_apply, universalGammaPrintedTerm_apply, hn, hce]
  rw [hfun] at hsub
  exact hsub.tsum_eq.symm

/-- On the convergence domain `universalDomain sc`, $\rho^{-1}(A) \rho(A) = \mathbb{1}$
(Eq. (1.15)). -/
theorem universalRhoInv_mul_universalRho (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) :
    universalRhoInv sc (universalGamma sc) A * universalRho sc A = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow :
      ∀ k : Fin d,
        universalRhoInv sc (universalGamma sc) A i k * universalRho sc A k j =
          ∑' N : ℕ, ∑ kl ∈ Finset.antidiagonal N,
            (universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) *
              (((adjMatrix sc A) ^ kl.1) i k * ((adjMatrix sc A) ^ kl.2) k j) := by
    intro k
    rw [universalRhoInv_universalGamma_apply sc hA i k, universalRho_apply]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_universalGammaPrintedTerm hA i k)
      (summable_norm_universalRhoTerm sc A k j)]
    refine tsum_congr fun N ↦ Finset.sum_congr rfl fun kl _ ↦ ?_
    simp only [universalGammaPrintedTerm_apply, universalRhoTerm_apply]
    ring
  simp_rw [hrow]
  have hs_anti :
      ∀ k : Fin d,
        Summable fun N : ℕ ↦ ∑ kl ∈ Finset.antidiagonal N,
          (universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) *
            (((adjMatrix sc A) ^ kl.1) i k * ((adjMatrix sc A) ^ kl.2) k j) := by
    intro k
    have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (summable_norm_universalGammaPrintedTerm hA i k)
      (summable_norm_universalRhoTerm sc A k j)
    refine Summable.of_norm_bounded hs fun N ↦ ?_
    refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun kl _ ↦ ?_))
    simp only [universalGammaPrintedTerm_apply, universalRhoTerm_apply]
    ring
  rw [← Summable.tsum_finsetSum (fun k _ ↦ hs_anti k)]
  have hinner :
      (fun N : ℕ ↦ ∑ k : Fin d, ∑ kl ∈ Finset.antidiagonal N,
          (universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) *
            (((adjMatrix sc A) ^ kl.1) i k * ((adjMatrix sc A) ^ kl.2) k j)) =
        fun N : ℕ ↦ if N = 0 then (if i = j then (1 : ℝ) else 0) else 0 := by
    ext N
    rw [Finset.sum_comm]
    have hkl_sum :
        (∑ kl ∈ Finset.antidiagonal N, ∑ k : Fin d,
          (universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) *
            (((adjMatrix sc A) ^ kl.1) i k * ((adjMatrix sc A) ^ kl.2) k j)) =
        (∑ kl ∈ Finset.antidiagonal N,
          universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) *
            (((adjMatrix sc A) ^ N) i j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = N := Finset.mem_antidiagonal.mp hkl
      rw [← Finset.mul_sum, ← Matrix.mul_apply, ← pow_add, hadd]
    have hps := congrArg (PowerSeries.coeff N)
      (bernoulli'PowerSeries_sub_X_mul_dividedExp ℚ)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hps
    have hpsℝ := congrArg (algebraMap ℚ ℝ) hps
    rw [map_sum] at hpsℝ
    have hcoeff :
        (∑ kl ∈ Finset.antidiagonal N,
          universalSeriesCoeffPrinted kl.1 * universalRhoCoeff kl.2) =
        ∑ kl ∈ Finset.antidiagonal N,
          algebraMap ℚ ℝ
            (PowerSeries.coeff kl.1 (bernoulli'PowerSeries ℚ - PowerSeries.X) *
              PowerSeries.coeff kl.2 (dividedExp ℚ)) := by
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      rw [map_mul, map_sub (PowerSeries.coeff kl.1), TauCeti.coeff_bernoulli'PowerSeries,
        PowerSeries.coeff_X, coeff_dividedExp]
      have hc1 :
          universalSeriesCoeffPrinted kl.1 =
            algebraMap ℚ ℝ
              (algebraMap ℚ ℚ (bernoulli' kl.1 / (kl.1 ! : ℚ)) -
                if kl.1 = 1 then 1 else 0) := by
        by_cases h1 : kl.1 = 1
        · rw [h1]
          norm_num [universalSeriesCoeffPrinted_one, bernoulli'_one]
        · rw [universalSeriesCoeffPrinted_def, bernoulli_eq_bernoulli'_of_ne_one h1]
          simp [h1, eq_ratCast]
      have hc2 :
          universalRhoCoeff kl.2 =
            algebraMap ℚ ℝ (algebraMap ℚ ℚ (1 / ((kl.2 + 1)! : ℚ))) := by
        rw [universalRhoCoeff_def]
        simp
      rw [hc1, hc2]
    rw [hkl_sum, hcoeff, hpsℝ]
    rcases eq_or_ne N 0 with rfl | hN
    · simp [Matrix.one_apply]
    · simp [hN]
  rw [hinner, tsum_ite_eq]

/-- On the convergence domain `universalDomain sc`, $\rho(A) \rho^{-1}(A) = \mathbb{1}$
(Eq. (1.15)). -/
theorem universalRho_mul_universalRhoInv (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) :
    universalRho sc A * universalRhoInv sc (universalGamma sc) A = 1 :=
  mul_eq_one_comm.mp (universalRhoInv_mul_universalRho sc hA)

end PowerSeriesAndInverse

section TermwiseDifferentiation

variable {d : ℕ}

/-- The constant $k$-th directional derivative matrix $F_k = \partial_A^k (\mathrm{i}\hat{A})$
with $(F_k)^a_b = f^{ka}_b$. -/
def adjBasisMatrix (sc : LieStructureConstants d) (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ sc.f k a b

lemma adjBasisMatrix_def (sc : LieStructureConstants d) (k : Fin d) :
    adjBasisMatrix sc k = Matrix.of fun a b ↦ sc.f k a b := by
  rw [adjBasisMatrix]

@[simp]
lemma adjBasisMatrix_apply (sc : LieStructureConstants d) (k a b : Fin d) :
    adjBasisMatrix sc k a b = sc.f k a b := by
  rw [adjBasisMatrix_def, Matrix.of_apply]

lemma adjMatrix_eq_sum_adjBasisMatrix (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    adjMatrix sc A = ∑ k : Fin d, A k • adjBasisMatrix sc k := by
  ext a b
  simp [adjMatrix_apply, Matrix.sum_apply, mul_comm]

/-- The Fréchet derivative of $A \mapsto ((\mathrm{i}\hat{A})^n)_{ij}$ at $A$, given explicitly
by $\sum_k \left(\sum_{p+q=n-1} M^p F_k M^q\right)_{ij} \mathrm{d}A_k$. -/
noncomputable def adjPowDerivEntry (sc : LieStructureConstants d) :
    ℕ → (Fin d → ℝ) → Fin d → Fin d → (Fin d → ℝ) →L[ℝ] ℝ
  | 0, _, _, _ => 0
  | n + 1, A, i, j =>
    ∑ k : Fin d,
      (∑ p ∈ Finset.range (n + 1),
        ((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (n - p)) i j) •
          (ContinuousLinearMap.proj (R := ℝ) k : (Fin d → ℝ) →L[ℝ] ℝ)

lemma hasFDerivAt_adjMatrix_pow_entry (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (i j : Fin d) :
    HasFDerivAt (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j)
      (adjPowDerivEntry sc n A i j) A := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, adjPowDerivEntry]
    exact hasFDerivAt_const _ _
  | succ n ih =>
    have hpow :
        (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ (n + 1)) i j) =
          fun A' ↦ ∑ r : Fin d, ((adjMatrix sc A') ^ n) i r * adjMatrix sc A' r j := by
      ext A'
      rw [pow_succ, Matrix.mul_apply]
    have hlin :
        ∀ r s : Fin d,
          HasFDerivAt (fun A' : Fin d → ℝ ↦ adjMatrix sc A' r s)
            (∑ k : Fin d, sc.f k r s •
              (ContinuousLinearMap.proj (R := ℝ) k : (Fin d → ℝ) →L[ℝ] ℝ)) A := by
      intro r s
      have hfun : (fun A' : Fin d → ℝ ↦ adjMatrix sc A' r s) =
          fun A' ↦ ∑ k : Fin d, sc.f k r s * A' k := by
        ext A'; exact adjMatrix_apply sc A' r s
      rw [hfun]
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      simpa only [smul_eq_mul] using
        (hasFDerivAt_apply (𝕜 := ℝ) k A).const_mul (sc.f k r s)
    rw [hpow]
    have hsum :
        HasFDerivAt (fun A' : Fin d → ℝ ↦ ∑ r : Fin d, ((adjMatrix sc A') ^ n) i r *
            adjMatrix sc A' r j)
          (∑ r : Fin d,
            (((adjMatrix sc A) ^ n) i r •
                (∑ k : Fin d, sc.f k r j •
                  (ContinuousLinearMap.proj (R := ℝ) k : (Fin d → ℝ) →L[ℝ] ℝ)) +
              adjMatrix sc A r j • adjPowDerivEntry sc n A i r)) A := by
      refine HasFDerivAt.fun_sum fun r _ ↦ ?_
      exact (ih i r).mul (hlin r j)
    refine hsum.congr_fderiv ?_
    ext h
    rcases n with _ | m
    · simp only [pow_zero, adjPowDerivEntry, smul_zero, add_zero, zero_add,
        sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.range_one, Finset.sum_singleton, tsub_self, Matrix.mul_one,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, adjBasisMatrix_apply]
      simp
    · simp only [adjPowDerivEntry, sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h_split_1 :
          (∑ r : Fin d, ((adjMatrix sc A) ^ (m + 1)) i r * ∑ k : Fin d, sc.f k r j * h k) =
            ∑ k : Fin d, (((adjMatrix sc A) ^ (m + 1) * adjBasisMatrix sc k) i j) * h k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by
          rw [adjBasisMatrix_apply]
          ring
      have h_split_2 :
          (∑ r : Fin d, adjMatrix sc A r j *
            ∑ k : Fin d,
              (∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                  (adjMatrix sc A) ^ (m - p)) i r) * h k) =
          ∑ k : Fin d,
            (∑ p ∈ Finset.range (m + 1),
              ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ ((m + 1) - p)) i j) * h k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub : (m + 1) - p = (m - p) + 1 := by omega
        rw [hsub, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      have h_range :
          ∀ k : Fin d,
            (∑ p ∈ Finset.range (m + 2),
              ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ ((m + 1) - p)) i j) =
            (∑ p ∈ Finset.range (m + 1),
              ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ ((m + 1) - p)) i j) +
              ((adjMatrix sc A) ^ (m + 1) * adjBasisMatrix sc k) i j := by
        intro k
        rw [Finset.sum_range_succ, tsub_self, pow_zero, Matrix.mul_one]
      rw [Finset.sum_add_distrib, h_split_1, h_split_2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_range k]
      ring

private lemma partialDeriv_adjMatrix_pow_entry (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (k i j : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A =
      adjPowDerivEntry sc n A i j (Pi.single k 1) := by
  rw [Dynamics.partialDeriv_apply, (hasFDerivAt_adjMatrix_pow_entry sc n A i j).fderiv]

private lemma matInfNorm_one_le (d : ℕ) :
    matInfNorm (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
  rw [matInfNorm_def]
  norm_cast
  refine Finset.sup_le fun x _ ↦ le_of_eq ?_
  calc
    ∑ y : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℝ) x y‖₊
      = ‖(1 : Matrix (Fin d) (Fin d) ℝ) x x‖₊ :=
        Finset.sum_eq_single x (fun y _ hy ↦ by simp [Matrix.one_apply_ne (Ne.symm hy)])
          (fun hx ↦ (hx (Finset.mem_univ x)).elim)
    _ = 1 := by simp

private lemma matInfNorm_pow_le_all (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    matInfNorm (M ^ n) ≤ (matInfNorm M) ^ n := by
  rcases n with _ | n
  · simp only [pow_zero]
    exact matInfNorm_one_le d
  · exact matInfNorm_pow_le M (by omega)

private lemma norm_adjPowDerivEntry_le (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (i j : Fin d) :
    ‖adjPowDerivEntry sc n A i j‖ ≤
      (∑ k : Fin d, matInfNorm (adjBasisMatrix sc k)) *
        (n : ℝ) * (matInfNorm (adjMatrix sc A)) ^ (n - 1) := by
  rcases n with _ | n
  · simp only [adjPowDerivEntry, norm_zero, Nat.cast_zero, mul_zero, zero_mul, le_refl]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by
      exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _)
        (Nat.cast_nonneg _)) (pow_nonneg (matInfNorm_nonneg _) _)) fun h ↦ ?_
    simp only [adjPowDerivEntry, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs, Nat.add_sub_cancel]
    have hnorm_h : ∀ k : Fin d, |h k| ≤ ‖h‖ := fun k ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm h k
    calc
      |∑ k : Fin d,
          (∑ p ∈ Finset.range (n + 1),
            ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
              (adjMatrix sc A) ^ (n - p)) i j) * h k|
        ≤ ∑ k : Fin d,
            |(∑ p ∈ Finset.range (n + 1),
              ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ (n - p)) i j) * h k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d,
            (∑ p ∈ Finset.range (n + 1),
              |((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ (n - p)) i j|) * ‖h‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (Finset.abs_sum_le_sum_abs _ _) (hnorm_h k) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ ∑ k : Fin d,
            (∑ p ∈ Finset.range (n + 1),
              matInfNorm (adjBasisMatrix sc k) * (matInfNorm (adjMatrix sc A)) ^ n) * ‖h‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) (norm_nonneg h)
          have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have h1 :
              |((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ (n - p)) i j| ≤
              matInfNorm ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ (n - p)) := abs_apply_le_matInfNorm _ i j
          have h2 :
              matInfNorm ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                (adjMatrix sc A) ^ (n - p)) ≤
              matInfNorm ((adjMatrix sc A) ^ p) * matInfNorm (adjBasisMatrix sc k) *
                matInfNorm ((adjMatrix sc A) ^ (n - p)) := by
            calc
              matInfNorm ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                  (adjMatrix sc A) ^ (n - p))
                ≤ matInfNorm ((adjMatrix sc A) ^ p * adjBasisMatrix sc k) *
                    matInfNorm ((adjMatrix sc A) ^ (n - p)) := matInfNorm_mul_le _ _
              _ ≤ (matInfNorm ((adjMatrix sc A) ^ p) * matInfNorm (adjBasisMatrix sc k)) *
                    matInfNorm ((adjMatrix sc A) ^ (n - p)) :=
                  mul_le_mul_of_nonneg_right (matInfNorm_mul_le _ _) (matInfNorm_nonneg _)
          have hpow1 := matInfNorm_pow_le_all (adjMatrix sc A) p
          have hpow2 := matInfNorm_pow_le_all (adjMatrix sc A) (n - p)
          calc
            |((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (n - p)) i j|
              ≤ matInfNorm ((adjMatrix sc A) ^ p) * matInfNorm (adjBasisMatrix sc k) *
                  matInfNorm ((adjMatrix sc A) ^ (n - p)) := h1.trans h2
            _ ≤ (matInfNorm (adjMatrix sc A)) ^ p * matInfNorm (adjBasisMatrix sc k) *
                  (matInfNorm (adjMatrix sc A)) ^ (n - p) := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_right hpow1 (matInfNorm_nonneg _))
                  hpow2 (matInfNorm_nonneg _)
                  (mul_nonneg (pow_nonneg (matInfNorm_nonneg _) _) (matInfNorm_nonneg _))
            _ = matInfNorm (adjBasisMatrix sc k) *
                  ((matInfNorm (adjMatrix sc A)) ^ p *
                    (matInfNorm (adjMatrix sc A)) ^ (n - p)) := by ring
            _ = matInfNorm (adjBasisMatrix sc k) * (matInfNorm (adjMatrix sc A)) ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hp_le]
      _ = (∑ k : Fin d, matInfNorm (adjBasisMatrix sc k)) *
            ((n + 1 : ℕ) : ℝ) * (matInfNorm (adjMatrix sc A)) ^ n * ‖h‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul]
          ring

private lemma hasFDerivAt_matrixPowerSeries_entry (sc : LieStructureConstants d) (c : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (i j : Fin d)
    (hu : Summable fun n : ℕ ↦
      |c n| * ((∑ k : Fin d, matInfNorm (adjBasisMatrix sc k)) * (n : ℝ) * R ^ (n - 1)))
    (hc0 : Summable fun n : ℕ ↦ c n * (((adjMatrix sc 0) ^ n) i j))
    {A : Fin d → ℝ} (hA : matInfNorm (adjMatrix sc A) < R) :
    HasFDerivAt (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j)
      (∑' n : ℕ, c n • adjPowDerivEntry sc n A i j) A := by
  let s : Set (Fin d → ℝ) := {B : Fin d → ℝ | matInfNorm (adjMatrix sc B) < R}
  have h0s : (0 : Fin d → ℝ) ∈ s := by
    simp only [s, Set.mem_ofPred_eq, adjMatrix_zero, matInfNorm_zero]
    exact hR
  have hAs : A ∈ s := hA
  refine hasFDerivAt_tsum_of_isPreconnected
    (f := fun n (A' : Fin d → ℝ) ↦ c n * ((adjMatrix sc A') ^ n) i j)
    (f' := fun n A' ↦ c n • adjPowDerivEntry sc n A' i j)
    hu (isOpen_adjMatrix_ball sc R) (isPreconnected_adjMatrix_ball sc R)
    (fun n B _ ↦ ?_) (fun n B hB ↦ ?_) h0s hc0 hAs
  · exact (hasFDerivAt_adjMatrix_pow_entry sc n B i j).const_mul (c n)
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (c n))
    refine (norm_adjPowDerivEntry_le sc n B i j).trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _) (Nat.cast_nonneg _))
    rcases n with _ | n
    · simp
    · exact pow_le_pow_left₀ (matInfNorm_nonneg _) (le_of_lt hB) _

private lemma partialDeriv_matrixPowerSeries_entry (sc : LieStructureConstants d) (c : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (i j : Fin d)
    (hu : Summable fun n : ℕ ↦
      |c n| * ((∑ k : Fin d, matInfNorm (adjBasisMatrix sc k)) * (n : ℝ) * R ^ (n - 1)))
    (hc0 : Summable fun n : ℕ ↦ c n * (((adjMatrix sc 0) ^ n) i j))
    {A : Fin d → ℝ} (hA : matInfNorm (adjMatrix sc A) < R) (k : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j) A =
      ∑' n : ℕ, c n * partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A := by
  have hfd := hasFDerivAt_matrixPowerSeries_entry sc c R hR i j hu hc0 hA
  rw [Dynamics.partialDeriv_apply, hfd.fderiv]
  have hs_op : Summable fun n : ℕ ↦ c n • adjPowDerivEntry sc n A i j := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (c n))
    refine (norm_adjPowDerivEntry_le sc n A i j).trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _) (Nat.cast_nonneg _))
    rcases n with _ | n
    · simp
    · exact pow_le_pow_left₀ (matInfNorm_nonneg _) (le_of_lt hA) _
  rw [← ContinuousLinearMap.apply_apply (Pi.single k (1 : ℝ))
    (∑' n : ℕ, c n • adjPowDerivEntry sc n A i j)]
  rw [(ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).map_tsum hs_op]
  refine tsum_congr fun n ↦ ?_
  rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
    partialDeriv_adjMatrix_pow_entry]

private lemma summable_universalCoeff_deriv_bound (C_df R : ℝ) (hC : 0 ≤ C_df) (hR0 : 0 ≤ R)
    (hR : R < 2 * Real.pi) {c : ℕ → ℝ} (hc : ∀ n : ℕ, |c n| ≤ 4 / (2 * Real.pi) ^ n) :
    Summable fun n : ℕ ↦ |c n| * (C_df * (n : ℝ) * R ^ (n - 1)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hr_lt : ‖R / (2 * Real.pi)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hR0 hpi.le)]
    exact (div_lt_one hpi).mpr hR
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * (R / (2 * Real.pi)) ^ n :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr_lt).congr fun n ↦ by simp
  have hs_shift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (R / (2 * Real.pi)) ^ n := by
    have hadd := hs1.add
      (summable_geometric_of_lt_one (div_nonneg hR0 hpi.le) ((div_lt_one hpi).mpr hR))
    refine hadd.congr fun n ↦ ?_
    push_cast
    ring
  have hs_bound :
      Summable fun n : ℕ ↦
        (C_df * (4 / (2 * Real.pi))) * (((n + 1 : ℕ) : ℝ) * (R / (2 * Real.pi)) ^ n) :=
    hs_shift.mul_left (C_df * (4 / (2 * Real.pi)))
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs_bound
  · exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hR0 _))
  · simp only [Nat.add_sub_cancel]
    calc
      |c (n + 1)| * (C_df * ((n + 1 : ℕ) : ℝ) * R ^ n)
        ≤ (4 / (2 * Real.pi) ^ (n + 1)) * (C_df * ((n + 1 : ℕ) : ℝ) * R ^ n) :=
          mul_le_mul_of_nonneg_right (hc (n + 1)) (by positivity)
      _ = (C_df * (4 / (2 * Real.pi))) * (((n + 1 : ℕ) : ℝ) * (R / (2 * Real.pi)) ^ n) := by
          rw [pow_succ, div_pow]
          ring

private lemma summable_universalRhoCoeff_deriv_bound (C_df R : ℝ) (hC : 0 ≤ C_df) (hR0 : 0 ≤ R) :
    Summable fun n : ℕ ↦ |universalRhoCoeff n| * (C_df * (n : ℝ) * R ^ (n - 1)) := by
  have hexp : Summable fun n : ℕ ↦ C_df * (R ^ n / (n ! : ℝ)) := by
    have hs : Summable fun n : ℕ ↦ R ^ n / (n ! : ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using
        (NormedSpace.expSeries_div_hasSum_exp (x := R)).summable
    exact hs.mul_left C_df
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hexp
  · exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hR0 _))
  · rw [Nat.add_sub_cancel, universalRhoCoeff_def, abs_of_nonneg (by positivity)]
    have hfac : (((n + 1 + 1)! : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hle : ((n + 1 : ℕ) : ℝ) / (((n + 1 + 1)! : ℕ) : ℝ) ≤ 1 / (n ! : ℝ) := by
      rw [hfac]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn2_ge : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
      have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hfac_pos]
      nlinarith
    calc
      1 / (((n + 1 + 1)! : ℕ) : ℝ) * (C_df * ((n + 1 : ℕ) : ℝ) * R ^ n)
        = C_df * (R ^ n * (((n + 1 : ℕ) : ℝ) / (((n + 1 + 1)! : ℕ) : ℝ))) := by ring
      _ ≤ C_df * (R ^ n * (1 / (n ! : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (pow_nonneg hR0 n)) hC
      _ = C_df * (R ^ n / (n ! : ℝ)) := by ring

private lemma hasFDerivAt_universalCoeffSeries_entry (sc : LieStructureConstants d)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ 4 / (2 * Real.pi) ^ n) (i j : Fin d)
    (hc0 : Summable fun n : ℕ ↦ c n * (((adjMatrix sc 0) ^ n) i j))
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) :
    HasFDerivAt (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j)
      (∑' n : ℕ, c n • adjPowDerivEntry sc n A i j) A := by
  rw [mem_universalDomain_iff] at hA
  let R : ℝ := (matInfNorm (adjMatrix sc A) + 2 * Real.pi) / 2
  have hR_lt : R < 2 * Real.pi := by dsimp only [R]; linarith
  have hA_lt : matInfNorm (adjMatrix sc A) < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (matInfNorm_nonneg _) hA_lt
  have hC : 0 ≤ ∑ k : Fin d, matInfNorm (adjBasisMatrix sc k) :=
    Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _
  have hu := summable_universalCoeff_deriv_bound _ R hC hR_pos.le hR_lt hc
  exact hasFDerivAt_matrixPowerSeries_entry sc c R hR_pos i j hu hc0 hA_lt

private lemma partialDeriv_universalCoeffSeries_entry (sc : LieStructureConstants d)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ 4 / (2 * Real.pi) ^ n) (i j : Fin d)
    (hc0 : Summable fun n : ℕ ↦ c n * (((adjMatrix sc 0) ^ n) i j))
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (k : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ ∑' n : ℕ, c n * ((adjMatrix sc A') ^ n) i j) A =
      ∑' n : ℕ, c n * partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A := by
  rw [mem_universalDomain_iff] at hA
  let R : ℝ := (matInfNorm (adjMatrix sc A) + 2 * Real.pi) / 2
  have hR_lt : R < 2 * Real.pi := by dsimp only [R]; linarith
  have hA_lt : matInfNorm (adjMatrix sc A) < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (matInfNorm_nonneg _) hA_lt
  have hC : 0 ≤ ∑ k : Fin d, matInfNorm (adjBasisMatrix sc k) :=
    Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _
  have hu := summable_universalCoeff_deriv_bound _ R hC hR_pos.le hR_lt hc
  exact partialDeriv_matrixPowerSeries_entry sc c R hR_pos i j hu hc0 hA_lt k

private lemma hasFDerivAt_universalGamma_entry (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (i j : Fin d) :
    HasFDerivAt (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j)
      (∑' n : ℕ, universalSeriesCoeff n • adjPowDerivEntry sc n A i j) A := by
  have hc0 : Summable fun n : ℕ ↦ universalSeriesCoeff n * ((adjMatrix sc 0) ^ n) i j := by
    simpa only [universalGammaTerm_apply] using
      summable_universalGammaTerm (zero_mem_universalDomain sc) i j
  have hfun : (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) =
      fun A' ↦ ∑' n : ℕ, universalSeriesCoeff n * ((adjMatrix sc A') ^ n) i j := by
    ext A'; simp [universalGamma_apply]
  rw [hfun]
  exact hasFDerivAt_universalCoeffSeries_entry sc universalSeriesCoeff
    abs_universalSeriesCoeff_le i j hc0 hA

theorem differentiableAt_universalGamma (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (i j : Fin d) :
    DifferentiableAt ℝ (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) A :=
  (hasFDerivAt_universalGamma_entry sc hA i j).differentiableAt

theorem partialDeriv_universalGamma (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (k i j : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) A =
      ∑' n : ℕ, universalSeriesCoeff n *
        partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A := by
  have hc0 : Summable fun n : ℕ ↦ universalSeriesCoeff n * ((adjMatrix sc 0) ^ n) i j := by
    simpa only [universalGammaTerm_apply] using
      summable_universalGammaTerm (zero_mem_universalDomain sc) i j
  have hfun : (fun A' : Fin d → ℝ ↦ universalGamma sc A' i j) =
      fun A' ↦ ∑' n : ℕ, universalSeriesCoeff n * ((adjMatrix sc A') ^ n) i j := by
    ext A'; simp [universalGamma_apply]
  rw [hfun]
  exact partialDeriv_universalCoeffSeries_entry sc universalSeriesCoeff
    abs_universalSeriesCoeff_le i j hc0 hA k

private lemma hasFDerivAt_universalRho_entry (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (i j : Fin d) :
    HasFDerivAt (fun A' : Fin d → ℝ ↦ universalRho sc A' i j)
      (∑' n : ℕ, universalRhoCoeff n • adjPowDerivEntry sc n A i j) A := by
  let R : ℝ := matInfNorm (adjMatrix sc A) + 1
  have hA_lt : matInfNorm (adjMatrix sc A) < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (matInfNorm_nonneg _) hA_lt
  have hC : 0 ≤ ∑ k : Fin d, matInfNorm (adjBasisMatrix sc k) :=
    Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _
  have hu := summable_universalRhoCoeff_deriv_bound _ R hC hR_pos.le
  have hc0 : Summable fun n : ℕ ↦ universalRhoCoeff n * ((adjMatrix sc 0) ^ n) i j := by
    simpa only [universalRhoTerm_apply] using summable_universalRhoTerm sc 0 i j
  have hfun : (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) =
      fun A' ↦ ∑' n : ℕ, universalRhoCoeff n * ((adjMatrix sc A') ^ n) i j := by
    ext A'; simp [universalRho_apply]
  rw [hfun]
  exact hasFDerivAt_matrixPowerSeries_entry sc universalRhoCoeff R hR_pos i j hu hc0 hA_lt

theorem differentiableAt_universalRho (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (i j : Fin d) :
    DifferentiableAt ℝ (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) A :=
  (hasFDerivAt_universalRho_entry sc A i j).differentiableAt

theorem partialDeriv_universalRho (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (k i j : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) A =
      ∑' n : ℕ, universalRhoCoeff n *
        partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A := by
  let R : ℝ := matInfNorm (adjMatrix sc A) + 1
  have hA_lt : matInfNorm (adjMatrix sc A) < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (matInfNorm_nonneg _) hA_lt
  have hC : 0 ≤ ∑ k : Fin d, matInfNorm (adjBasisMatrix sc k) :=
    Finset.sum_nonneg fun _ _ ↦ matInfNorm_nonneg _
  have hu := summable_universalRhoCoeff_deriv_bound _ R hC hR_pos.le
  have hc0 : Summable fun n : ℕ ↦ universalRhoCoeff n * ((adjMatrix sc 0) ^ n) i j := by
    simpa only [universalRhoTerm_apply] using summable_universalRhoTerm sc 0 i j
  have hfun : (fun A' : Fin d → ℝ ↦ universalRho sc A' i j) =
      fun A' ↦ ∑' n : ℕ, universalRhoCoeff n * ((adjMatrix sc A') ^ n) i j := by
    ext A'; simp [universalRho_apply]
  rw [hfun]
  exact partialDeriv_matrixPowerSeries_entry sc universalRhoCoeff R hR_pos i j hu hc0 hA_lt k

theorem partialDeriv_universalGammaPrinted (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (k i j : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ universalGammaPrinted sc A' i j) A =
      ∑' n : ℕ, universalSeriesCoeffPrinted n *
        partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A := by
  have hc0 : Summable fun n : ℕ ↦ universalSeriesCoeffPrinted n * ((adjMatrix sc 0) ^ n) i j := by
    simpa only [universalGammaPrintedTerm_apply] using
      summable_universalGammaPrintedTerm (zero_mem_universalDomain sc) i j
  have hfun : (fun A' : Fin d → ℝ ↦ universalGammaPrinted sc A' i j) =
      fun A' ↦ ∑' n : ℕ, universalSeriesCoeffPrinted n * ((adjMatrix sc A') ^ n) i j := by
    ext A'; simp [universalGammaPrinted_apply]
  rw [hfun]
  exact partialDeriv_universalCoeffSeries_entry sc universalSeriesCoeffPrinted
    abs_universalSeriesCoeffPrinted_le i j hc0 hA k

end TermwiseDifferentiation

end Papers.arxiv_2304_04857
