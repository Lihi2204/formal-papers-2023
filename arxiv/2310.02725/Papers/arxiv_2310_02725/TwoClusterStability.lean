module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_02725.TwoClusterJacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Two-Cluster Linear Stability, Phase-Only Reduction, and Errata Counterexamples

Rotational zero eigenvalue of the $4 \times 4$ intercluster matrix $\mathcal{J}_M$, cubic
factorization of its characteristic polynomial, Routh–Hurwitz linear stability criterion, exact
phase-only reduction ($H_2 = H_3 = H_4 = H_5 = H_6 = 0$, $\Psi_A = \Psi_B = 0$), and genuine
two-cluster equilibrium counterexamples ($N_A = 2, N_B = 4$) for Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`).

## Main declarations

- `Papers.«arxiv-2310.02725».twoClusterJM_col_sum_eq_zero`, `twoClusterJM_mulVec_rotational`,
  `det_twoClusterJM_eq_zero`: opposite phase columns of $\mathcal{J}_M$, rotational kernel vector
  $(1, 0, 1, 0)^T$, and singularity $\det \mathcal{J}_M = 0$.
- `Papers.«arxiv-2310.02725».twoClusterCubicQ1` .. `twoClusterCubicQ3`,
  `charpoly_twoClusterJM_eq_X_mul_cubic`, `twoCluster_stability_iff`: cubic coefficients
  $q_1, q_2, q_3$, factorization $\det(\mu I_4 - \mathcal{J}_M) = \mu(\mu^3 + q_1 \mu^2 + q_2 \mu
  + q_3)$, and full Hurwitz + Routh–Hurwitz stability equivalence.
- `Papers.«arxiv-2310.02725».twoClusterSA_phaseOnly`, `twoClusterSB_phaseOnly`,
  `charpoly_twoClusterJM_phaseOnly`, `twoClusterCubic_phaseOnly`,
  `twoCluster_phaseOnly_stability_iff`: exact phase-only diagonal/block reduction recovering the
  isostable modes $\kappa$ and intercluster phase-difference mode
  $-\varepsilon ((N_A / N) H_1'(-\chi) + (N_B / N) H_1'(\chi))$.
- `Papers.«arxiv-2310.02725».biharmonicInteraction`, `counterexample_twoCluster_SA_SB_swap`,
  `counterexample_twoCluster_JM_eq34_swap`, `counterexample_twoCluster_JM_cols_neg`:
  counterexamples on a genuine unbalanced two-cluster state ($N_A = 2, N_B = 4, \omega = 1,
  \kappa = -1, \varepsilon = 1, \Omega = 8 / 3, \chi = \pi / 2, \Psi_A = 1 / 3, \Psi_B = 2 / 3$).

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`),
`\label{sec:twoclusters}` (lines 539–544) and `\label{sec:AppendixB}` (`\label{eq:intercluter}`,
lines 998–1011).

## Formalization notes

- **Swapped entries $s^A_3$ and $s^B_1$ in $\mathcal{S}^A, \mathcal{S}^B$**
  (`\label{sec:AppendixB}`, lines 979–980 of `arXiv:2310.02725v1`): swapping $s^A_3$ and $s^B_1$
  flips the sign of $\det \mathcal{S}^A$ ($11 / 3 > 0$ vs. $-7 / 3 < 0$) at $N_A = 2, N_B = 4$
  (`counterexample_twoCluster_SA_SB_swap`).
- **Off-diagonal block weights in `\label{eq:Jtwoclust}`** (`\label{sec:twoclusters}`, line 541
  vs. `\label{eq:intercluter}`, line 1003 of `arXiv:2310.02725v1`): replacing $N_B \mathcal{B},
  N_A \mathcal{C}$ by $N_A \mathcal{B}, N_B \mathcal{C}$ breaks $(1, 0, 1, 0)^T \in \ker
  \mathcal{J}_M$ and yields $\det \ne 0$ (`counterexample_twoCluster_JM_eq34_swap`).
- **Sign of columns $1$ and $3$ of $\mathcal{J}_M$** (`\label{sec:AppendixB}`, line 1007 of
  `arXiv:2310.02725v1`): the prose states that columns $1$ and $3$ of $\mathcal{J}_M$ are
  identical, whereas column $1$ is the negative of column $3$ (`twoClusterJM_col_sum_eq_zero`,
  `counterexample_twoCluster_JM_cols_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open scoped BigOperators Matrix

section TwoClusterStability

/-- Columns `Sum.inl 0` and `Sum.inr 0` of $\mathcal{J}_M$ sum to zero. -/
theorem twoClusterJM_col_sum_eq_zero (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) (i : Fin 2 ⊕ Fin 2) :
    twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i (Sum.inl 0) +
      twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i (Sum.inr 0) = 0 := by
  rcases i with i | i <;> fin_cases i <;>
    simp [twoClusterJM_def, Matrix.fromBlocks, twoClusterSA_apply, twoClusterSB_apply,
      twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply] <;> ring

/-- Uniform phase-shift vector $(1, 0, 1, 0)^T$ lies in the kernel of $\mathcal{J}_M$. -/
theorem twoClusterJM_mulVec_rotational (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B *ᵥ
      Sum.elim (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, ↓reduceIte, mul_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    mul_zero, add_zero, Pi.zero_apply]
  exact twoClusterJM_col_sum_eq_zero N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B i

/-- The $4 \times 4$ intercluster stability matrix $\mathcal{J}_M$ is singular. -/
theorem det_twoClusterJM_eq_zero (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B).det = 0 := by
  let M := twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  let v : Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have hv : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inl 0); simp [v] at h
  have hMv : M *ᵥ v = 0 := twoClusterJM_mulVec_rotational N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  by_contra hdet
  have hinv := congrArg (M⁻¹ *ᵥ ·) hMv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hv hinv

/-- Quadratic coefficient $q_1 = -\mathrm{tr}(\mathcal{J}_M)$ of the intercluster cubic. -/
noncomputable def twoClusterCubicQ1 (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) : ℝ :=
  -(twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B).trace

/-- Linear coefficient $q_2$ (sum of order-$2$ principal minors of $\mathcal{J}_M$). -/
noncomputable def twoClusterCubicQ2 (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) : ℝ :=
  (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)).principalMinorSum 2

/-- Constant coefficient $q_3$ (negative sum of order-$3$ principal minors of $\mathcal{J}_M$). -/
noncomputable def twoClusterCubicQ3 (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) : ℝ :=
  -(Matrix.reindex finSumFinEquiv finSumFinEquiv
    (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)).principalMinorSum 3

theorem twoClusterCubicQ1_def (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterCubicQ1 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B =
      -(twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B).trace := rfl

theorem twoClusterCubicQ2_def (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterCubicQ2 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)).principalMinorSum 2 := rfl

theorem twoClusterCubicQ3_def (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    twoClusterCubicQ3 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B =
      -(Matrix.reindex finSumFinEquiv finSumFinEquiv
        (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)).principalMinorSum 3 := rfl

/-- Cubic factorization of the intercluster characteristic polynomial:
`JM.charpoly = X * (X ^ 3 + C q₁ * X ^ 2 + C q₂ * X + C q₃)`. -/
theorem charpoly_twoClusterJM_eq_X_mul_cubic (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    (twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 3 +
          Polynomial.C (twoClusterCubicQ1 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B) *
            Polynomial.X ^ 2 +
          Polynomial.C (twoClusterCubicQ2 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B) *
            Polynomial.X +
          Polynomial.C (twoClusterCubicQ3 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B)) := by
  let JM := twoClusterJM N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex finSumFinEquiv finSumFinEquiv JM
  have hchar : JM.charpoly = N.charpoly := (Matrix.charpoly_reindex finSumFinEquiv JM).symm
  have hdeg : N.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc4 : N.charpoly.coeff 4 = 1 := by
    have hlc := N.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have hc3 : N.charpoly.coeff 3 = -N.trace := by
    simpa using N.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 1) (by simp)
  have hc2 : N.charpoly.coeff 2 = N.principalMinorSum 2 := by
    simpa using N.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 2) (by simp)
  have hc1 : N.charpoly.coeff 1 = -N.principalMinorSum 3 := by
    have hc := N.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 3) (by simp)
    rw [Fintype.card_fin] at hc; norm_num at hc; exact hc
  have hc0 : N.charpoly.coeff 0 = 0 := by
    have hc := N.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
      (k := Fintype.card (Fin 4)) (le_refl _)
    have hdetN : N.det = 0 := by
      rw [Matrix.det_reindex_self]
      exact det_twoClusterJM_eq_zero N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    rw [Nat.sub_self, Matrix.principalMinorSum_card, hdetN, mul_zero] at hc; exact hc
  have htr : N.trace = JM.trace := by
    rw [← Matrix.principalMinorSum_one, ← Matrix.principalMinorSum_one]
    exact Matrix.principalMinorSum_reindex finSumFinEquiv JM 1
  rw [hchar]; ext k
  rcases k with _ | _ | _ | _ | _ | k'
  · rw [hc0]; simp
  · rw [hc1]; simp [twoClusterCubicQ3_def, N, JM, Polynomial.coeff_X_mul]
  · rw [hc2]; simp [twoClusterCubicQ2_def, N, JM, Polynomial.coeff_X_mul]
  · rw [hc3, htr]; simp [twoClusterCubicQ1_def, JM, Polynomial.coeff_X_mul]
  · rw [hc4]; simp [Polynomial.coeff_X_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | contradiction | omega | ring

/-- Linear stability equivalence for unbalanced two-cluster states via $2 \times 2$ trace-det
conditions on $\mathcal{S}^A, \mathcal{S}^B$ and cubic Routh–Hurwitz inequalities on
$q_1, q_2, q_3$. -/
theorem twoCluster_stability_iff (N_A N_B : ℕ) (κ ε : ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ Ψ_A Ψ_B : ℝ) :
    let SA := twoClusterSA N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    let SB := twoClusterSB N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    let q₁ := twoClusterCubicQ1 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    let q₂ := twoClusterCubicQ2 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    let q₃ := twoClusterCubicQ3 N_A N_B κ ε H₁ H₂ H₃ H₄ H₅ H₆ χ Ψ_A Ψ_B
    (SA.IsHurwitzStable ∧ SB.IsHurwitzStable ∧
      ∀ z : ℂ, z ^ 3 + (q₁ : ℂ) * z ^ 2 + (q₂ : ℂ) * z + (q₃ : ℂ) = 0 → z.re < 0) ↔
      SA.trace < 0 ∧ 0 < SA.det ∧ SB.trace < 0 ∧ 0 < SB.det ∧
      0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃ ∧ q₃ < q₁ * q₂ := by
  intro SA SB q₁ q₂ q₃
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.isHurwitzStable_fin_two_iff,
    Polynomial.forall_re_neg_of_cubic_iff]
  tauto

end TwoClusterStability

section PhaseOnlyReduction

/-- Phase-only reduction of $\mathcal{S}^A$ ($H_2 = H_3 = H_4 = H_5 = H_6 = 0$, $\Psi_A = \Psi_B =
0$): diagonal matrix with intracluster phase mode and isostable mode $\kappa$. -/
theorem twoClusterSA_phaseOnly (N_A N_B : ℕ) (κ ε : ℝ) (H₁ : ℝ → ℝ) (χ : ℝ) :
    twoClusterSA N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0 =
      Matrix.diagonal
        ![-(ε / ((N_A + N_B : ℕ) : ℝ)) *
          ((N_A : ℝ) * deriv H₁ 0 + (N_B : ℝ) * deriv H₁ χ), κ] := by
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (0 : ℝ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoClusterSA_apply, twoClusterA_apply, twoClusterB_apply, hd0]; ring

/-- Phase-only reduction of $\mathcal{S}^B$ ($H_2 = H_3 = H_4 = H_5 = H_6 = 0$, $\Psi_A = \Psi_B =
0$): diagonal matrix with intracluster phase mode and isostable mode $\kappa$. -/
theorem twoClusterSB_phaseOnly (N_A N_B : ℕ) (κ ε : ℝ) (H₁ : ℝ → ℝ) (χ : ℝ) :
    twoClusterSB N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0 =
      Matrix.diagonal
        ![-(ε / ((N_A + N_B : ℕ) : ℝ)) *
          ((N_A : ℝ) * deriv H₁ (-χ) + (N_B : ℝ) * deriv H₁ 0), κ] := by
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (0 : ℝ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoClusterSB_apply, twoClusterC_apply, twoClusterD_apply, hd0]; ring

/-- Exact characteristic polynomial of $\mathcal{J}_M$ in the phase-only reduction, factoring into
the rotational zero eigenvalue, the intercluster phase-difference mode
$\mu_\chi = -\varepsilon ((N_A / N) H_1'(-\chi) + (N_B / N) H_1'(\chi))$, and the repeated
isostable mode $\kappa$ of multiplicity $2$. -/
theorem charpoly_twoClusterJM_phaseOnly (N_A N_B : ℕ) (κ ε : ℝ) (H₁ : ℝ → ℝ) (χ : ℝ) :
    let N : ℝ := (N_A + N_B : ℕ)
    let μχ : ℝ := -ε * (((N_A : ℝ) / N) * deriv H₁ (-χ) + ((N_B : ℝ) / N) * deriv H₁ χ)
    (twoClusterJM N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0).charpoly =
      Polynomial.X *
        ((Polynomial.X - Polynomial.C μχ) * (Polynomial.X - Polynomial.C κ) ^ 2) := by
  intro N μχ
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (0 : ℝ)
  let b : ℝ := ε * (((N_B : ℝ) / N) * deriv H₁ χ)
  let c : ℝ := ε * (((N_A : ℝ) / N) * deriv H₁ (-χ))
  let Pph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -b | 0, 1 => b | 1, 0 => c | 1, 1 => -c
  let eSwap : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun s ↦ match s with
        | Sum.inl 0 => Sum.inl 0 | Sum.inr 0 => Sum.inl 1
        | Sum.inl 1 => Sum.inr 0 | Sum.inr 1 => Sum.inr 1
      invFun := fun s ↦ match s with
        | Sum.inl 0 => Sum.inl 0 | Sum.inl 1 => Sum.inr 0
        | Sum.inr 0 => Sum.inl 1 | Sum.inr 1 => Sum.inr 1
      left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
  have hre : Matrix.reindex eSwap eSwap (twoClusterJM N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0) =
      Matrix.fromBlocks Pph 0 0 (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [eSwap, Pph, b, c, N, twoClusterJM_def, twoClusterSA_apply, twoClusterSB_apply,
        twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply, hd0] <;> ring
  rw [← Matrix.charpoly_reindex eSwap, hre]
  have hcm : (Matrix.fromBlocks Pph 0 0 (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).charmatrix =
      Matrix.fromBlocks Pph.charmatrix 0 0 (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charmatrix := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  have hp1 : Pph.charmatrix.det =
      Polynomial.X * (Polynomial.X + Polynomial.C b + Polynomial.C c) := by
    rw [Matrix.det_fin_two]; simp [Matrix.charmatrix, Pph]; ring
  have hp2 : (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charmatrix.det =
      (Polynomial.X - Polynomial.C κ) ^ 2 := by
    rw [Matrix.det_fin_two]; simp [Matrix.charmatrix]; ring
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_zero₂₁, hp1, hp2,
    show Polynomial.C μχ = -(Polynomial.C b + Polynomial.C c) by
      rw [← map_add, ← map_neg]; congr 1; dsimp [μχ, b, c]; ring]
  ring

/-- Exact closed-form reduction of the intercluster cubic coefficients $q_1, q_2, q_3$ in the
phase-only regime ($H_2 = H_3 = H_4 = H_5 = H_6 = 0$, $\Psi_A = \Psi_B = 0$). -/
theorem twoClusterCubic_phaseOnly (N_A N_B : ℕ) (κ ε : ℝ) (H₁ : ℝ → ℝ) (χ : ℝ) :
    let N : ℝ := (N_A + N_B : ℕ)
    let μχ : ℝ := -ε * (((N_A : ℝ) / N) * deriv H₁ (-χ) + ((N_B : ℝ) / N) * deriv H₁ χ)
    twoClusterCubicQ1 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0 = -2 * κ - μχ ∧
    twoClusterCubicQ2 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0 = κ ^ 2 + 2 * κ * μχ ∧
    twoClusterCubicQ3 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0 = -κ ^ 2 * μχ := by
  intro N μχ
  have heq : Polynomial.X *
      (Polynomial.X ^ 3 +
        Polynomial.C (twoClusterCubicQ1 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0) * Polynomial.X ^ 2 +
        Polynomial.C (twoClusterCubicQ2 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0) * Polynomial.X +
        Polynomial.C (twoClusterCubicQ3 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0)) =
      Polynomial.X *
        (Polynomial.X ^ 3 + Polynomial.C (-2 * κ - μχ) * Polynomial.X ^ 2 +
          Polynomial.C (κ ^ 2 + 2 * κ * μχ) * Polynomial.X + Polynomial.C (-κ ^ 2 * μχ)) := by
    rw [← charpoly_twoClusterJM_eq_X_mul_cubic, charpoly_twoClusterJM_phaseOnly]
    change Polynomial.X *
      ((Polynomial.X - Polynomial.C μχ) * (Polynomial.X - Polynomial.C κ) ^ 2) = _
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]; ring
  have hc3 := congrArg (fun p ↦ p.coeff 3) heq
  have hc2 := congrArg (fun p ↦ p.coeff 2) heq
  have hc1 := congrArg (fun p ↦ p.coeff 1) heq
  simp only [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc3 hc2 hc1
  norm_num at hc3 hc2 hc1
  exact ⟨by linarith, hc2, by linarith⟩

/-- Phase-only two-cluster linear stability reduction: for damped isostables ($\kappa < 0$),
Hurwitz stability of $\mathcal{S}^A, \mathcal{S}^B$ and negativity of all intercluster cubic root
real parts reduce to negativity of the two intracluster phase modes and the intercluster
phase-difference mode $\mu_\chi < 0$. -/
theorem twoCluster_phaseOnly_stability_iff (N_A N_B : ℕ) {κ : ℝ} (hκ : κ < 0) (ε : ℝ)
    (H₁ : ℝ → ℝ) (χ : ℝ) :
    let N : ℝ := (N_A + N_B : ℕ)
    let SA := twoClusterSA N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0
    let SB := twoClusterSB N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0
    let q₁ := twoClusterCubicQ1 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0
    let q₂ := twoClusterCubicQ2 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0
    let q₃ := twoClusterCubicQ3 N_A N_B κ ε H₁ 0 0 0 0 0 χ 0 0
    (SA.IsHurwitzStable ∧ SB.IsHurwitzStable ∧
      ∀ z : ℂ, z ^ 3 + (q₁ : ℂ) * z ^ 2 + (q₂ : ℂ) * z + (q₃ : ℂ) = 0 → z.re < 0) ↔
      -(ε / N) * ((N_A : ℝ) * deriv H₁ 0 + (N_B : ℝ) * deriv H₁ χ) < 0 ∧
      -(ε / N) * ((N_A : ℝ) * deriv H₁ (-χ) + (N_B : ℝ) * deriv H₁ 0) < 0 ∧
      -ε * (((N_A : ℝ) / N) * deriv H₁ (-χ) + ((N_B : ℝ) / N) * deriv H₁ χ) < 0 := by
  intro N SA SB q₁ q₂ q₃
  let μA := -(ε / N) * ((N_A : ℝ) * deriv H₁ 0 + (N_B : ℝ) * deriv H₁ χ)
  let μB := -(ε / N) * ((N_A : ℝ) * deriv H₁ (-χ) + (N_B : ℝ) * deriv H₁ 0)
  let μχ := -ε * (((N_A : ℝ) / N) * deriv H₁ (-χ) + ((N_B : ℝ) / N) * deriv H₁ χ)
  obtain ⟨hq1, hq2, hq3⟩ := twoClusterCubic_phaseOnly N_A N_B κ ε H₁ χ
  have hSA : SA.IsHurwitzStable ↔ μA < 0 := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    have htr : SA.trace = μA + κ := by
      rw [show SA = _ from twoClusterSA_phaseOnly N_A N_B κ ε H₁ χ, Matrix.trace_fin_two]; rfl
    have hdet : SA.det = μA * κ := by
      rw [show SA = Matrix.diagonal ![μA, κ] from twoClusterSA_phaseOnly N_A N_B κ ε H₁ χ,
        Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdet]
    exact ⟨fun ⟨_, hd⟩ ↦ by nlinarith, fun hμ ↦ ⟨by linarith, by nlinarith⟩⟩
  have hSB : SB.IsHurwitzStable ↔ μB < 0 := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    have htr : SB.trace = μB + κ := by
      rw [show SB = _ from twoClusterSB_phaseOnly N_A N_B κ ε H₁ χ, Matrix.trace_fin_two]; rfl
    have hdet : SB.det = μB * κ := by
      rw [show SB = Matrix.diagonal ![μB, κ] from twoClusterSB_phaseOnly N_A N_B κ ε H₁ χ,
        Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdet]
    exact ⟨fun ⟨_, hd⟩ ↦ by nlinarith, fun hμ ↦ ⟨by linarith, by nlinarith⟩⟩
  have hcub : (∀ z : ℂ, z ^ 3 + (q₁ : ℂ) * z ^ 2 + (q₂ : ℂ) * z + (q₃ : ℂ) = 0 → z.re < 0) ↔
      μχ < 0 := by
    have hfac (z : ℂ) : z ^ 3 + (q₁ : ℂ) * z ^ 2 + (q₂ : ℂ) * z + (q₃ : ℂ) =
        (z - (μχ : ℂ)) * (z - (κ : ℂ)) ^ 2 := by
      dsimp only [q₁, q₂, q₃, μχ, N]; rw [hq1, hq2, hq3]; push_cast; ring
    simp_rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ by simpa using h (μχ : ℂ) (Or.inl rfl),
      fun hμ z hz ↦ hz.elim (fun h1 ↦ by subst h1; simpa using hμ)
        (fun h2 ↦ by subst h2; simpa using hκ)⟩
  exact and_congr hSA (and_congr hSB hcub)

end PhaseOnlyReduction

section ErrataCounterexamples

/-- Smooth $2\pi$-periodic biharmonic interaction function $t \mapsto \sin t + \sin(2 t)$. -/
noncomputable def biharmonicInteraction (t : ℝ) : ℝ := Real.sin t + Real.sin (2 * t)

theorem biharmonicInteraction_def (t : ℝ) :
    biharmonicInteraction t = Real.sin t + Real.sin (2 * t) := rfl

private lemma periodic_biharmonicInteraction :
    Function.Periodic biharmonicInteraction (2 * Real.pi) := fun t ↦ by
  simp only [biharmonicInteraction, Real.sin_periodic t]
  rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_periodic.nat_mul 2]

private lemma deriv_biharmonicInteraction (t : ℝ) :
    deriv biharmonicInteraction t = Real.cos t + 2 * Real.cos (2 * t) := by
  have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t hlin
  have hfun : biharmonicInteraction = fun x ↦ Real.sin x + Real.sin (2 * x) := rfl
  rw [hfun]; simpa [mul_comm] using (h1.fun_add h2).deriv

private lemma biharmonic_twoClusterExistence :
    IsTwoClusterExistence 2 4 1 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (8 / 3) (Real.pi / 2) (1 / 3) (2 / 3) := by
  rw [isTwoClusterExistence_def]
  simp only [biharmonicInteraction, Pi.zero_apply, Real.sin_zero, mul_zero, add_zero,
    Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg,
    show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi,
    show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]
  norm_num

/-- Counterexample to the swapped $s^A_3, s^B_1$ entries in $\mathcal{S}^A, \mathcal{S}^B$ on an
unbalanced two-cluster equilibrium with $N_A = 2 \ge 2$, $N_B = 4 \ge 2$, $\omega = 1 > 0$,
$\kappa = -1 < 0$, $\varepsilon = 1 > 0$, $\Omega = 8 / 3 > 0$, $\chi = \pi / 2$,
$\Psi_A = 1 / 3$, and $\Psi_B = 2 / 3$: swapping $s^A_3$ and $s^B_1$ alters both entries and flips
the sign of $\det \mathcal{S}^A$ ($11 / 3 > 0$ vs. $-7 / 3 < 0$). -/
theorem counterexample_twoCluster_SA_SB_swap :
    let A := twoClusterA 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0 (1 / 3)
    let B := twoClusterB 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let C := twoClusterC 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let D := twoClusterD 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0 (2 / 3)
    let SA_printed : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(2 : ℝ) * A 0 0 - (4 : ℝ) * B 0 0 | 0, 1 => 3
      | 1, 0 => -(2 : ℝ) * C 0 0 - (4 : ℝ) * D 0 0 | 1, 1 => -1
    let SB_printed : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(2 : ℝ) * A 1 0 - (4 : ℝ) * B 1 0 | 0, 1 => 3
      | 1, 0 => -(2 : ℝ) * C 1 0 - (4 : ℝ) * D 1 0 | 1, 1 => -1
    Function.Periodic biharmonicInteraction (2 * Real.pi) ∧
      Function.Periodic Real.cos (2 * Real.pi) ∧
      IsTwoClusterExistence 2 4 1 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (8 / 3) (Real.pi / 2) (1 / 3) (2 / 3) ∧
      SA_printed 1 0 ≠ twoClusterSA 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (Real.pi / 2) (1 / 3) (2 / 3) 1 0 ∧
      SB_printed 0 0 ≠ twoClusterSB 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (Real.pi / 2) (1 / 3) (2 / 3) 0 0 ∧
      0 < SA_printed.det ∧
      (twoClusterSA 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (Real.pi / 2) (1 / 3) (2 / 3)).det < 0 := by
  refine ⟨periodic_biharmonicInteraction, Real.cos_periodic, biharmonic_twoClusterExistence,
    ?_, ?_, ?_, ?_⟩
  · simp [twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply,
      twoClusterSA_apply, deriv_biharmonicInteraction, Real.deriv_cos, Real.cos_pi_div_two,
      Real.sin_pi_div_two, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]; norm_num
  · simp [twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply,
      twoClusterSB_apply, deriv_biharmonicInteraction, Real.deriv_cos, Real.cos_pi_div_two,
      Real.sin_pi_div_two, show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]; norm_num
  · rw [Matrix.det_fin_two]
    simp [twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply,
      deriv_biharmonicInteraction, Real.cos_pi_div_two,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]; norm_num
  · rw [Matrix.det_fin_two]
    simp [twoClusterSA_apply, twoClusterA_apply, twoClusterB_apply, deriv_biharmonicInteraction,
      Real.deriv_cos, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]; norm_num

/-- Counterexample to the off-diagonal block weights $N_A \mathcal{B}, N_B \mathcal{C}$ in
$\mathcal{J}_M$ on the unbalanced two-cluster equilibrium ($N_A = 2, N_B = 4, \omega = 1,
\kappa = -1, \varepsilon = 1, \Omega = 8 / 3, \chi = \pi / 2, \Psi_A = 1 / 3, \Psi_B = 2 / 3$):
swapping $N_B \mathcal{B}, N_A \mathcal{C}$ to $N_A \mathcal{B}, N_B \mathcal{C}$ disagrees with
`twoClusterJM`, fails to annihilate $(1, 0, 1, 0)^T$, and paired with the printed $\mathcal{S}^A,
\mathcal{S}^B$ yields a nonsingular $4 \times 4$ matrix ($\det = -10 / 3 \ne 0$). -/
theorem counterexample_twoCluster_JM_eq34_swap :
    let A := twoClusterA 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0 (1 / 3)
    let B := twoClusterB 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let C := twoClusterC 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let D := twoClusterD 2 4 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0 (2 / 3)
    let SA := twoClusterSA 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let SB := twoClusterSB 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    let JM_swapped : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks (SA + (2 : ℝ) • A) ((2 : ℝ) • B) ((4 : ℝ) • C) (SB + (4 : ℝ) • D)
    let SA_printed : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(2 : ℝ) * A 0 0 - (4 : ℝ) * B 0 0 | 0, 1 => 3
      | 1, 0 => -(2 : ℝ) * C 0 0 - (4 : ℝ) * D 0 0 | 1, 1 => -1
    let SB_printed : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(2 : ℝ) * A 1 0 - (4 : ℝ) * B 1 0 | 0, 1 => 3
      | 1, 0 => -(2 : ℝ) * C 1 0 - (4 : ℝ) * D 1 0 | 1, 1 => -1
    let JM_literal : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks (SA_printed + (2 : ℝ) • A) ((2 : ℝ) • B)
        ((4 : ℝ) • C) (SB_printed + (4 : ℝ) • D)
    let vRot : Fin 2 ⊕ Fin 2 → ℝ :=
      Sum.elim (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    IsTwoClusterExistence 2 4 1 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (8 / 3) (Real.pi / 2) (1 / 3) (2 / 3) ∧
      JM_swapped ≠ twoClusterJM 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (Real.pi / 2) (1 / 3) (2 / 3) ∧
      JM_swapped *ᵥ vRot ≠ 0 ∧ JM_literal.det ≠ 0 := by
  intro A B C D SA SB JM_swapped SA_printed SB_printed JM_literal vRot
  refine ⟨biharmonic_twoClusterExistence, ?_, ?_, ?_⟩
  · intro heq
    have h02 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
    simp [JM_swapped, SA, B, twoClusterJM_def, Matrix.fromBlocks, twoClusterB_apply,
      deriv_biharmonicInteraction, Real.cos_pi_div_two,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at h02
  · intro h0
    have h := congrFun h0 (Sum.inl 0)
    simp [JM_swapped, vRot, SA, A, B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, twoClusterSA_apply, twoClusterA_apply, twoClusterB_apply,
      deriv_biharmonicInteraction, Real.cos_pi_div_two,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at h
    norm_num at h
  · rw [← Matrix.det_reindex_self (@finSumFinEquiv 2 2)]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 / 3 | 0, 1 => 3 | 0, 2 => -2 / 3 | 0, 3 => 0
      | 1, 0 => -4 / 3 | 1, 1 => -1 | 1, 2 => -1 / 3 | 1, 3 => 0
      | 2, 0 => -4 / 3 | 2, 1 => 0 | 2, 2 => 8 / 3 | 2, 3 => 3
      | 3, 0 => 2 / 3 | 3, 1 => 0 | 3, 2 => -1 / 3 | 3, 3 => -1
    have hre : Matrix.reindex (@finSumFinEquiv 2 2) (@finSumFinEquiv 2 2) JM_literal = M4 := by
      ext i j
      obtain ⟨i | i, rfl⟩ := (@finSumFinEquiv 2 2).surjective i <;>
        obtain ⟨j | j, rfl⟩ := (@finSumFinEquiv 2 2).surjective j <;>
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply] <;>
        fin_cases i <;> fin_cases j <;>
        dsimp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.castAdd,
          Fin.castLE, Fin.natAdd, M4] <;>
        simp [JM_literal, SA_printed, SB_printed, A, B, C, D, Matrix.fromBlocks,
          twoClusterA_apply, twoClusterB_apply, twoClusterC_apply, twoClusterD_apply,
          deriv_biharmonicInteraction, Real.deriv_cos, Real.cos_pi_div_two, Real.sin_pi_div_two,
          show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
          show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring] <;> norm_num
    rw [hre, Matrix.det_fin_four]
    simp [M4]; norm_num

/-- Counterexample to the claim that columns $1$ and $3$ of $\mathcal{J}_M$ are identical on the
unbalanced two-cluster equilibrium ($N_A = 2, N_B = 4, \omega = 1, \kappa = -1, \varepsilon = 1,
\Omega = 8 / 3, \chi = \pi / 2, \Psi_A = 1 / 3, \Psi_B = 2 / 3$): columns `Sum.inl 0` and
`Sum.inr 0` are nonzero negatives of each other ($4 / 3$ vs. $-4 / 3$), hence distinct. -/
theorem counterexample_twoCluster_JM_cols_neg :
    let JM := twoClusterJM 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
      (Real.pi / 2) (1 / 3) (2 / 3)
    Function.Periodic biharmonicInteraction (2 * Real.pi) ∧
      Function.Periodic Real.cos (2 * Real.pi) ∧
      IsTwoClusterExistence 2 4 1 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0 Real.cos 0 0
        (8 / 3) (Real.pi / 2) (1 / 3) (2 / 3) ∧
      JM (Sum.inl 0) (Sum.inl 0) ≠ JM (Sum.inl 0) (Sum.inr 0) ∧
      ∀ i : Fin 2 ⊕ Fin 2, JM i (Sum.inl 0) = -JM i (Sum.inr 0) := by
  refine ⟨periodic_biharmonicInteraction, Real.cos_periodic, biharmonic_twoClusterExistence,
    ?_, fun i ↦ ?_⟩
  · simp [twoClusterJM_def, Matrix.fromBlocks, twoClusterSA_apply, twoClusterA_apply,
      twoClusterB_apply, deriv_biharmonicInteraction, Real.cos_pi_div_two,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]; norm_num
  · linarith [twoClusterJM_col_sum_eq_zero 2 4 (-1) 1 biharmonicInteraction (fun _ ↦ 3) 0
      Real.cos 0 0 (Real.pi / 2) (1 / 3) (2 / 3) i]

end ErrataCounterexamples

end Papers.arxiv_2310_02725
