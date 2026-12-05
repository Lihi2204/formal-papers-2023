module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MatrixCompletion.SingularValueProx
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2310_04954.Framework
public import Papers.arxiv_2310_04954.InstancesHOC
public import Papers.arxiv_2310_04954.InstancesHOG
public import Papers.arxiv_2310_04954.InstancesHOW
public import Papers.arxiv_2310_04954.LRMCFormulations
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# ADMM Variable Splitting, Subproblem Optimality, and Algorithm 1

Formalization under standard Lean axioms of the variable-splitting equivalence, augmented
Lagrangian, closed-form Generalized Singular Value Thresholding (GSVT) `M`-update, closed-form
unobserved-entry `E`-update, and Algorithm 1 (`ADMM`) iteration and stopping state from Section 3.2
of Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing regularizers for
enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`).

## Main declarations

- **Split formulation & augmented Lagrangian**: `IsSplitLRMCMinimizer`,
  `isPhiLRMCMinimizer_iff_isSplitLRMCMinimizer`, `augLagrangian'`, `augLagrangian`,
  `augLagrangian_eq_inv_mul`.
- **`M`-subproblem & GSVT optimality**: `mSubproblemObj`, `augLagrangian_eq_mSubproblemObj`,
  `gsvtUpdate`, `isMinOn_mSubproblem_of_gsvt`, `isMinOn_mSubproblem_of_phiLoss`,
  `isMinOn_augLagrangian_M_of_gsvt`, `isMinOn_augLagrangian_M_of_phiLoss`,
  `isMinOn_augLagrangian_M_how`, `isMinOn_augLagrangian_M_hoc`, `isMinOn_augLagrangian_M_hog`.
- **`E`-subproblem & closed-form update**: `eSubproblemObj`, `eUpdate`, `maskProj_eUpdate_mem`,
  `isMinOn_eSubproblem_of_maskProj_compl_zero`, `augLagrangian_eq_eSubproblemObj`,
  `isMinOn_augLagrangian_E`.
- **Algorithm 1**: `AdmmIterState`, `admmStep`, `runAdmm`, `mcHowRun`, `mcHocRun`, `mcHogRun`,
  `relError`, `admmStopCond`, `admmStopIndex`, `admmStopIndex_le`, `admmStopCond_admmStopIndex`,
  `not_admmStopCond_lt_admmStopIndex`, `admmOutput`.

## Source correspondence

Corresponds to Section 3.2 of `ICASSP2024_2.tex`:
- Eq. (10) (`\label{RMC-formulation}`): `IsSplitLRMCMinimizer`,
  `isPhiLRMCMinimizer_iff_isSplitLRMCMinimizer`.
- Eqs. (11)–(12) (`\label{Aug_L}`): `augLagrangian'`, `augLagrangian`, `augLagrangian_eq_inv_mul`.
- Eqs. (13)–(14) (`\label{update_M}`, `\label{M_solution}`): `mSubproblemObj`,
  `augLagrangian_eq_mSubproblemObj`, `gsvtUpdate`, `isMinOn_mSubproblem_of_gsvt`,
  `isMinOn_mSubproblem_of_phiLoss`, `isMinOn_augLagrangian_M_of_gsvt`,
  `isMinOn_augLagrangian_M_of_phiLoss`, `isMinOn_augLagrangian_M_how`,
  `isMinOn_augLagrangian_M_hoc`, `isMinOn_augLagrangian_M_hog`.
- Eqs. (15)–(16) (`\label{S_COmega}`, `\label{S_solution_Om_S}`): `eSubproblemObj`, `eUpdate`,
  `maskProj_eUpdate_mem`, `isMinOn_eSubproblem_of_maskProj_compl_zero`,
  `augLagrangian_eq_eSubproblemObj`, `isMinOn_augLagrangian_E`.
- Algorithm 1 (`\label{Algo:NNSR}`) and relative error `rel_E^k`: `AdmmIterState`, `admmStep`,
  `runAdmm`, `mcHowRun`, `mcHocRun`, `mcHogRun`, `relError`, `admmStopCond`, `admmStopIndex`,
  `admmOutput`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04954

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Equivalent Split Formulation and Augmented Lagrangian -/

section SplitAndLagrangian

/-- Split low-rank matrix completion formulation: `(M, E)` minimizes `Matrix.spectralSum φ M`
subject to `X = M + E`, `maskProj Ωᶜ X = 0`, and `maskProj Ω E = 0`. -/
def IsSplitLRMCMinimizer {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M E : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X = M + E ∧ maskProj Ωᶜ X = 0 ∧ maskProj Ω E = 0 ∧
    ∀ M' E' : Matrix (Fin m) (Fin n) ℝ,
      X = M' + E' → maskProj Ω E' = 0 →
        Matrix.spectralSum φ M ≤ Matrix.spectralSum φ M'

/-- Definitional expansion of `IsSplitLRMCMinimizer`. -/
theorem isSplitLRMCMinimizer_def {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M E : Matrix (Fin m) (Fin n) ℝ) :
    IsSplitLRMCMinimizer φ Ω X M E ↔
      X = M + E ∧ maskProj Ωᶜ X = 0 ∧ maskProj Ω E = 0 ∧
        ∀ M' E' : Matrix (Fin m) (Fin n) ℝ,
          X = M' + E' → maskProj Ω E' = 0 →
            Matrix.spectralSum φ M ≤ Matrix.spectralSum φ M' :=
  Iff.rfl

@[simp, grind =]
theorem isSplitLRMCMinimizer_iff {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M E : Matrix (Fin m) (Fin n) ℝ) :
    IsSplitLRMCMinimizer φ Ω X M E ↔
      X = M + E ∧ maskProj Ωᶜ X = 0 ∧ maskProj Ω E = 0 ∧
        ∀ M' E' : Matrix (Fin m) (Fin n) ℝ,
          X = M' + E' → maskProj Ω E' = 0 →
            Matrix.spectralSum φ M ≤ Matrix.spectralSum φ M' :=
  Iff.rfl

/-- Equivalence between the constrained LRMC problem `IsPhiLRMCMinimizer` and the split
formulation `IsSplitLRMCMinimizer` whenever `maskProj Ωᶜ X = 0`. -/
theorem isPhiLRMCMinimizer_iff_isSplitLRMCMinimizer {m n : ℕ} (φ : ℝ → ℝ)
    (Ω : Set (Fin m × Fin n)) {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPhiLRMCMinimizer φ Ω X M ↔ IsSplitLRMCMinimizer φ Ω X M (X - M) := by
  rw [isPhiLRMCMinimizer_def, isSplitLRMCMinimizer_def]
  refine ⟨fun ⟨hM, hmin⟩ ↦ ?_, fun ⟨_, _, hE, hmin⟩ ↦ ?_⟩
  · refine ⟨(add_sub_cancel M X).symm, hXc, ?_, fun M' E' hsum hE' ↦ ?_⟩
    · rw [maskProj_sub, hM, sub_self]
    · apply hmin M'
      have hM' : M' = X - E' := eq_sub_of_add_eq hsum.symm
      rw [hM', maskProj_sub, hE', sub_zero]
  · refine ⟨?_, fun Y hY ↦ ?_⟩
    · rw [maskProj_sub, sub_eq_zero] at hE
      exact hE.symm
    · refine hmin Y (X - Y) (add_sub_cancel Y X).symm ?_
      rw [maskProj_sub, hY, sub_self]

/-- Unscaled augmented Lagrangian `L'_ρ(M, E, Λ)`:
`Matrix.spectralSum φ M + ⟪Λ, X - M - E⟫_ℝ + (ρ / 2) * ‖X - M - E‖_F ^ 2`. -/
noncomputable def augLagrangian' {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.spectralSum φ M + ⟪Λ, X - M - E⟫_ℝ + (ρ / 2) * ‖X - M - E‖ ^ 2

/-- Definitional expansion of `augLagrangian'`. -/
theorem augLagrangian'_def {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian' φ ρ X M E Λ =
      Matrix.spectralSum φ M + ⟪Λ, X - M - E⟫_ℝ + (ρ / 2) * ‖X - M - E‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem augLagrangian'_apply {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian' φ ρ X M E Λ =
      Matrix.spectralSum φ M + ⟪Λ, X - M - E⟫_ℝ + (ρ / 2) * ‖X - M - E‖ ^ 2 :=
  rfl

/-- Scaled augmented Lagrangian `L_ρ(M, E, Λ)`:
`(1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖X - M - E‖_F ^ 2 + (1 / ρ) * ⟪Λ, X - M - E⟫_ℝ`.
-/
noncomputable def augLagrangian {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖X - M - E‖ ^ 2 +
    (1 / ρ) * ⟪Λ, X - M - E⟫_ℝ

/-- Definitional expansion of `augLagrangian`. -/
theorem augLagrangian_def {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian φ ρ X M E Λ =
      (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖X - M - E‖ ^ 2 +
        (1 / ρ) * ⟪Λ, X - M - E⟫_ℝ :=
  rfl

@[simp, grind =]
theorem augLagrangian_apply {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian φ ρ X M E Λ =
      (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖X - M - E‖ ^ 2 +
        (1 / ρ) * ⟪Λ, X - M - E⟫_ℝ :=
  rfl

/-- For `ρ ≠ 0`, `augLagrangian φ ρ X M E Λ = (1 / ρ) * augLagrangian' φ ρ X M E Λ`. -/
theorem augLagrangian_eq_inv_mul {m n : ℕ} (φ : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian φ ρ X M E Λ = (1 / ρ) * augLagrangian' φ ρ X M E Λ := by
  rw [augLagrangian_apply, augLagrangian'_apply]
  field_simp [hρ]
  ring

end SplitAndLagrangian

/-! ### 2. `M`-Subproblem and GSVT Optimality -/

section MSubproblem

/-- Objective function of the `M`-subproblem:
`(1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖D - M‖_F ^ 2`. -/
noncomputable def mSubproblemObj {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (D M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖D - M‖ ^ 2

/-- Definitional expansion of `mSubproblemObj`. -/
theorem mSubproblemObj_def {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (D M : Matrix (Fin m) (Fin n) ℝ) :
    mSubproblemObj φ ρ D M =
      (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖D - M‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem mSubproblemObj_apply {m n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ)
    (D M : Matrix (Fin m) (Fin n) ℝ) :
    mSubproblemObj φ ρ D M = (1 / ρ) * Matrix.spectralSum φ M + (1 / 2) * ‖D - M‖ ^ 2 :=
  rfl

/-- Exact completion-of-squares identity linking `augLagrangian φ ρ X M E Λ` and
`mSubproblemObj φ ρ (X - E + (1 / ρ) • Λ) M` for `ρ ≠ 0`. -/
theorem augLagrangian_eq_mSubproblemObj {m n : ℕ} (φ : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (X M E Λ : Matrix (Fin m) (Fin n) ℝ) :
    augLagrangian φ ρ X M E Λ =
      mSubproblemObj φ ρ (X - E + (1 / ρ) • Λ) M - (1 / (2 * ρ ^ 2)) * ‖Λ‖ ^ 2 := by
  rw [augLagrangian_apply, mSubproblemObj_apply]
  have hsplit : (X - E + (1 / ρ) • Λ) - M = (X - M - E) + (1 / ρ) • Λ := by abel
  have hinner_smul : ⟪X - M - E, (1 / ρ) • Λ⟫_ℝ = (1 / ρ) * ⟪Λ, X - M - E⟫_ℝ := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, norm_add_sq_real, hinner_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hρ]
  ring

/-- Generalized singular value thresholding (GSVT) matrix update: applies scalar operator
`P : ℝ → ℝ` to the ordered singular values of `D` via `Matrix.canonicalThinSVD D`. -/
noncomputable def gsvtUpdate {m n : ℕ} (P : ℝ → ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.spectralThreshold (Matrix.canonicalThinSVD D)
    (fun i ↦ P ((Matrix.canonicalThinSVD D).s i))

/-- Definitional expansion of `gsvtUpdate`. -/
theorem gsvtUpdate_def {m n : ℕ} (P : ℝ → ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    gsvtUpdate P D =
      Matrix.spectralThreshold (Matrix.canonicalThinSVD D)
        (fun i ↦ P ((Matrix.canonicalThinSVD D).s i)) :=
  rfl

@[simp, grind =]
theorem gsvtUpdate_apply {m n : ℕ} (P : ℝ → ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    gsvtUpdate P D i j =
      ∑ k : Fin (min m n),
        (Matrix.canonicalThinSVD D).U i k *
          P ((Matrix.canonicalThinSVD D).s k) *
          (Matrix.canonicalThinSVD D).V j k :=
  Matrix.spectralThreshold_apply (Matrix.canonicalThinSVD D)
    (fun k ↦ P ((Matrix.canonicalThinSVD D).s k)) i j

/-- Global optimality of `gsvtUpdate P D` for `mSubproblemObj φ ρ D` when `P` is monotone with
`P 0 = 0` and `P s` is a real proximal minimizer of `φ` at parameter `1 / ρ` for all `s ≥ 0`. -/
theorem isMinOn_mSubproblem_of_gsvt {m n : ℕ} {φ : ℝ → ℝ} (ρ : ℝ)
    {P : ℝ → ℝ} (hP_mono : Monotone P) (hP_zero : P 0 = 0)
    (hP_prox : ∀ s ≥ 0, IsProxMinimizerReal φ (1 / ρ) s (P s))
    (D : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (mSubproblemObj φ ρ D) Set.univ (gsvtUpdate P D) := by
  have hobj :
      mSubproblemObj φ ρ D =
        fun M : Matrix (Fin m) (Fin n) ℝ ↦
          (1 / ρ) * Matrix.spectralSum φ M + ‖D - M‖ ^ 2 / 2 := by
    ext M
    rw [mSubproblemObj_apply]
    ring
  rw [hobj, gsvtUpdate_def]
  refine Matrix.isMinOn_spectralSum_add_half_frobenius_sq_of_monotone φ (1 / ρ)
    (Matrix.isOrderedThinSVD_canonicalThinSVD D) P hP_mono hP_zero fun s hs y _ ↦ ?_
  have hmin := (isProxMinimizerReal_iff_forall φ (1 / ρ) s (P s)).mp (hP_prox s hs) y
  simp only [moreauObjReal_apply] at hmin
  linarith

/-- Specialization of `isMinOn_mSubproblem_of_gsvt` to the framework-generated regularizer
`phiRegReal h (1 / ρ) a b` and its closed-form proximity operator
`deriv (phiGen h (1 / ρ) a b)`. -/
theorem isMinOn_mSubproblem_of_phiLoss {m n : ℕ} {h : ℝ → ℝ} {ρ a b : ℝ} (hρ : 0 < ρ)
    (hdiff : Differentiable ℝ (phiLoss h (1 / ρ) a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h (1 / ρ) a b))
    (hbdd : ∀ y, BddAbove (Set.range fun x ↦ phiLoss h (1 / ρ) a b x - (x - y) ^ 2 / 2))
    (D : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (mSubproblemObj (phiRegReal h (1 / ρ) a b) ρ D) Set.univ
      (gsvtUpdate (deriv (phiGen h (1 / ρ) a b)) D) := by
  have hlam : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hmono : Monotone (deriv (phiGen h (1 / ρ) a b)) :=
    proposition1_ii_monotone_prox hdiff hconv
  have hzero : deriv (phiGen h (1 / ρ) a b) 0 = 0 :=
    theorem1_threshold_zero hlam hdiff 0 (by simpa only [abs_zero] using hlam.le)
  have hprox : ∀ s ≥ 0,
      IsProxMinimizerReal (phiRegReal h (1 / ρ) a b) (1 / ρ) s
        (deriv (phiGen h (1 / ρ) a b) s) := by
    intro s _
    rw [isProxMinimizerReal_def]
    exact (theorem1_moreau_duality_real hlam hdiff hconv hbdd s
      (deriv (phiGen h (1 / ρ) a b) s)).2.mpr rfl
  exact isMinOn_mSubproblem_of_gsvt ρ hmono hzero hprox D

/-- Global optimality of `gsvtUpdate P (X - E + (1 / ρ) • Λ)` for `M ↦ augLagrangian φ ρ X M E Λ`
when `0 < ρ`, `P` is monotone with `P 0 = 0`, and `P s` minimizes the proximal objective at
parameter `1 / ρ` for all `s ≥ 0`. -/
theorem isMinOn_augLagrangian_M_of_gsvt {m n : ℕ} {φ : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {P : ℝ → ℝ} (hP_mono : Monotone P) (hP_zero : P 0 = 0)
    (hP_prox : ∀ s ≥ 0, IsProxMinimizerReal φ (1 / ρ) s (P s))
    (X E Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun M ↦ augLagrangian φ ρ X M E Λ) Set.univ
      (gsvtUpdate P (X - E + (1 / ρ) • Λ)) := by
  rw [isMinOn_univ_iff]
  intro M
  rw [augLagrangian_eq_mSubproblemObj φ hρ.ne', augLagrangian_eq_mSubproblemObj φ hρ.ne']
  exact sub_le_sub_right
    (isMinOn_univ_iff.mp (isMinOn_mSubproblem_of_gsvt ρ hP_mono hP_zero hP_prox
      (X - E + (1 / ρ) • Λ)) M) _

/-- Global optimality of `gsvtUpdate (deriv (phiGen h (1 / ρ) a b)) (X - E + (1 / ρ) • Λ)` for
`M ↦ augLagrangian (phiRegReal h (1 / ρ) a b) ρ X M E Λ`. -/
theorem isMinOn_augLagrangian_M_of_phiLoss {m n : ℕ} {h : ℝ → ℝ} {ρ a b : ℝ} (hρ : 0 < ρ)
    (hdiff : Differentiable ℝ (phiLoss h (1 / ρ) a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h (1 / ρ) a b))
    (hbdd : ∀ y, BddAbove (Set.range fun x ↦ phiLoss h (1 / ρ) a b x - (x - y) ^ 2 / 2))
    (X E Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun M ↦ augLagrangian (phiRegReal h (1 / ρ) a b) ρ X M E Λ) Set.univ
      (gsvtUpdate (deriv (phiGen h (1 / ρ) a b)) (X - E + (1 / ρ) • Λ)) := by
  rw [isMinOn_univ_iff]
  intro M
  rw [augLagrangian_eq_mSubproblemObj _ hρ.ne', augLagrangian_eq_mSubproblemObj _ hρ.ne']
  exact sub_le_sub_right
    (isMinOn_univ_iff.mp (isMinOn_mSubproblem_of_phiLoss hρ hdiff hconv hbdd
      (X - E + (1 / ρ) • Λ)) M) _

/-- Global optimality of `gsvtUpdate (howProx σ (1 / ρ)) (X - E + (1 / ρ) • Λ)` for the HOW
augmented Lagrangian `M`-subproblem. -/
theorem isMinOn_augLagrangian_M_how {m n : ℕ} {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (X E Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun M ↦ augLagrangian (howReg σ (1 / ρ)) ρ X M E Λ) Set.univ
      (gsvtUpdate (howProx σ (1 / ρ)) (X - E + (1 / ρ) • Λ)) := by
  have hlam : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hmono : Monotone (howProx σ (1 / ρ)) := by
    rw [← funext (deriv_howGen hσ hlam)]
    exact Optimization.monotone_deriv_halfQuadResidual (convexOn_howGen hσ hlam)
      ((contDiff_one_howLoss hσ hlam).differentiable one_ne_zero)
  have hzero : howProx σ (1 / ρ) 0 = 0 := by rw [howProx_apply, Real.sign_zero, mul_zero]
  exact isMinOn_augLagrangian_M_of_gsvt hρ hmono hzero
    (fun s _ ↦ (how_moreau_duality hσ hlam s _).2.mpr rfl) X E Λ

/-- Global optimality of `gsvtUpdate (hocProx γ (1 / ρ)) (X - E + (1 / ρ) • Λ)` for the HOC
augmented Lagrangian `M`-subproblem. -/
theorem isMinOn_augLagrangian_M_hoc {m n : ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (X E Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun M ↦ augLagrangian (hocReg γ (1 / ρ)) ρ X M E Λ) Set.univ
      (gsvtUpdate (hocProx γ (1 / ρ)) (X - E + (1 / ρ) • Λ)) := by
  have hlam : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hmono : Monotone (hocProx γ (1 / ρ)) := by
    rw [← funext (deriv_hocGen hγ hlam)]
    exact Optimization.monotone_deriv_halfQuadResidual (convexOn_hocGen hγ hlam)
      ((contDiff_one_hocLoss hγ hlam).differentiable one_ne_zero)
  have hzero : hocProx γ (1 / ρ) 0 = 0 := by rw [hocProx_apply, Real.sign_zero, mul_zero]
  exact isMinOn_augLagrangian_M_of_gsvt hρ hmono hzero
    (fun s _ ↦ (hoc_moreau_duality hγ hlam s _).2.mpr rfl) X E Λ

/-- Global optimality of `gsvtUpdate (hogProx τ (1 / ρ)) (X - E + (1 / ρ) • Λ)` for the HOG
augmented Lagrangian `M`-subproblem. -/
theorem isMinOn_augLagrangian_M_hog {m n : ℕ} {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (X E Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun M ↦ augLagrangian (hogReg τ (1 / ρ)) ρ X M E Λ) Set.univ
      (gsvtUpdate (hogProx τ (1 / ρ)) (X - E + (1 / ρ) • Λ)) := by
  have hlam : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hmono : Monotone (hogProx τ (1 / ρ)) := by
    rw [← funext (deriv_hogGen hτ hlam)]
    exact Optimization.monotone_deriv_halfQuadResidual (convexOn_hogGen hτ hlam)
      ((contDiff_one_hogLoss hτ hlam).differentiable one_ne_zero)
  have hzero : hogProx τ (1 / ρ) 0 = 0 := by rw [hogProx_apply, Real.sign_zero, mul_zero]
  exact isMinOn_augLagrangian_M_of_gsvt hρ hmono hzero
    (fun s _ ↦ (hog_moreau_duality hτ hlam s _).2.mpr rfl) X E Λ

end MSubproblem

/-! ### 3. `E`-Subproblem and Closed-Form Update -/

section ESubproblem

/-- Objective function of the `E`-subproblem:
`(1 / 2) * ‖maskProj Ωᶜ X - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ E‖_F ^ 2`. -/
noncomputable def eSubproblemObj {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (X M Λ E : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / 2) * ‖maskProj Ωᶜ X - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ E‖ ^ 2

/-- Definitional expansion of `eSubproblemObj`. -/
theorem eSubproblemObj_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (X M Λ E : Matrix (Fin m) (Fin n) ℝ) :
    eSubproblemObj Ω ρ X M Λ E =
      (1 / 2) * ‖maskProj Ωᶜ X - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ E‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem eSubproblemObj_apply {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (X M Λ E : Matrix (Fin m) (Fin n) ℝ) :
    eSubproblemObj Ω ρ X M Λ E =
      (1 / 2) * ‖maskProj Ωᶜ X - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ E‖ ^ 2 :=
  rfl

/-- Closed-form update for `E` on `Ωᶜ`, vanishing on `Ω`: `maskProj Ωᶜ ((1 / ρ) • Λ - M)`. -/
noncomputable def eUpdate {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  maskProj Ωᶜ ((1 / ρ) • Λ - M)

/-- Definitional expansion of `eUpdate`. -/
theorem eUpdate_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) :
    eUpdate Ω ρ M Λ = maskProj Ωᶜ ((1 / ρ) • Λ - M) :=
  rfl

@[simp, grind =]
theorem eUpdate_apply_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} (ρ : ℝ)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∈ Ω) :
    eUpdate Ω ρ M Λ i j = 0 := by
  have hijc : (i, j) ∉ Ωᶜ := fun h ↦ h hij
  exact maskProj_apply_notMem _ hijc

@[simp, grind =]
theorem eUpdate_apply_notMem {m n : ℕ} {Ω : Set (Fin m × Fin n)} (ρ : ℝ)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∉ Ω) :
    eUpdate Ω ρ M Λ i j = (1 / ρ) * Λ i j - M i j := by
  have hijc : (i, j) ∈ Ωᶜ := hij
  rw [eUpdate_def, maskProj_apply_mem _ hijc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- The closed-form `E`-update `eUpdate Ω ρ M Λ` vanishes on the observed mask `Ω`. -/
@[simp]
theorem maskProj_eUpdate_mem {m n : ℕ} (Ω : Set (Fin m × Fin n)) (ρ : ℝ)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (eUpdate Ω ρ M Λ) = 0 :=
  maskProj_compl_self Ω ((1 / ρ) • Λ - M)

/-- When `maskProj Ωᶜ X = 0`, `eUpdate Ω ρ M Λ` globally minimizes `eSubproblemObj Ω ρ X M Λ` over
the constraint set `{E | maskProj Ω E = 0}`. -/
theorem isMinOn_eSubproblem_of_maskProj_compl_zero {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (ρ : ℝ) {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (eSubproblemObj Ω ρ X M Λ) {E | maskProj Ω E = 0} (eUpdate Ω ρ M Λ) := by
  intro E _
  have hval : eSubproblemObj Ω ρ X M Λ (eUpdate Ω ρ M Λ) = 0 := by
    rw [eSubproblemObj_apply, hXc, eUpdate_def, maskProj_idem, maskProj_sub, maskProj_smul]
    have hzero :
        0 - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ -
          ((1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ M) = 0 := by
      abel
    rw [hzero, norm_zero]
    norm_num
  change eSubproblemObj Ω ρ X M Λ (eUpdate Ω ρ M Λ) ≤ eSubproblemObj Ω ρ X M Λ E
  rw [hval, eSubproblemObj_apply]
  positivity

private lemma frobenius_inner_eq_maskProj_add_compl {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = ⟪maskProj Ω A, maskProj Ω B⟫_ℝ + ⟪maskProj Ωᶜ A, maskProj Ωᶜ B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i, j) ∈ Ω
  · have hijc : (i, j) ∉ Ωᶜ := fun h ↦ h hij
    rw [maskProj_apply_mem A hij, maskProj_apply_mem B hij,
      maskProj_apply_notMem A hijc, maskProj_apply_notMem B hijc, mul_zero, add_zero]
  · have hijc : (i, j) ∈ Ωᶜ := hij
    rw [maskProj_apply_notMem A hij, maskProj_apply_notMem B hij,
      maskProj_apply_mem A hijc, maskProj_apply_mem B hijc, mul_zero, zero_add]

/-- Decomposition of `augLagrangian φ ρ X M E Λ` along `Ω` and `Ωᶜ` for feasible `E`
(`maskProj Ω E = 0`): on `Ωᶜ`, the `E`-dependent terms reduce to `eSubproblemObj Ω ρ X M Λ E`
up to a constant independent of `E`. -/
theorem augLagrangian_eq_eSubproblemObj {m n : ℕ} (Ω : Set (Fin m × Fin n)) (φ : ℝ → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (X M Λ : Matrix (Fin m) (Fin n) ℝ)
    {E : Matrix (Fin m) (Fin n) ℝ} (hE : maskProj Ω E = 0) :
    augLagrangian φ ρ X M E Λ =
      eSubproblemObj Ω ρ X M Λ E +
        ((1 / ρ) * Matrix.spectralSum φ M +
          (1 / 2) * ‖maskProj Ω (X - M)‖ ^ 2 +
          (1 / ρ) * ⟪maskProj Ω Λ, maskProj Ω (X - M)⟫_ℝ -
          (1 / (2 * ρ ^ 2)) * ‖maskProj Ωᶜ Λ‖ ^ 2) := by
  have hmem : maskProj Ω (X - M - E) = maskProj Ω (X - M) := by
    rw [maskProj_sub, hE, sub_zero]
  have hcomp : maskProj Ωᶜ (X - M - E) =
      maskProj Ωᶜ X - maskProj Ωᶜ M - maskProj Ωᶜ E := by
    rw [maskProj_sub, maskProj_sub]
  have hnorm_sq : ‖X - M - E‖ ^ 2 =
      ‖maskProj Ω (X - M)‖ ^ 2 + ‖maskProj Ωᶜ X - maskProj Ωᶜ M - maskProj Ωᶜ E‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_maskProj_add_compl Ω (X - M - E), hmem, hcomp]
  have hinner : ⟪Λ, X - M - E⟫_ℝ =
      ⟪maskProj Ω Λ, maskProj Ω (X - M)⟫_ℝ +
        ⟪maskProj Ωᶜ Λ, maskProj Ωᶜ X - maskProj Ωᶜ M - maskProj Ωᶜ E⟫_ℝ := by
    rw [frobenius_inner_eq_maskProj_add_compl Ω Λ (X - M - E), hmem, hcomp]
  let Rc : Matrix (Fin m) (Fin n) ℝ := maskProj Ωᶜ X - maskProj Ωᶜ M - maskProj Ωᶜ E
  have hsum : (maskProj Ωᶜ X - maskProj Ωᶜ M + (1 / ρ) • maskProj Ωᶜ Λ - maskProj Ωᶜ E) =
      Rc + (1 / ρ) • maskProj Ωᶜ Λ := by
    dsimp only [Rc]
    abel
  have hsq_c : ‖Rc + (1 / ρ) • maskProj Ωᶜ Λ‖ ^ 2 =
      ‖Rc‖ ^ 2 + (2 / ρ) * ⟪maskProj Ωᶜ Λ, Rc⟫_ℝ +
        (1 / ρ ^ 2) * ‖maskProj Ωᶜ Λ‖ ^ 2 := by
    have hinner_smul : ⟪Rc, (1 / ρ) • maskProj Ωᶜ Λ⟫_ℝ =
        (1 / ρ) * ⟪maskProj Ωᶜ Λ, Rc⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [norm_add_sq_real, hinner_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hρ]
  rw [augLagrangian_apply, eSubproblemObj_apply, hnorm_sq, hinner, hsum]
  change (1 / ρ) * Matrix.spectralSum φ M +
      (1 / 2) * (‖maskProj Ω (X - M)‖ ^ 2 + ‖Rc‖ ^ 2) +
      (1 / ρ) * (⟪maskProj Ω Λ, maskProj Ω (X - M)⟫_ℝ + ⟪maskProj Ωᶜ Λ, Rc⟫_ℝ) =
    (1 / 2) * ‖Rc + (1 / ρ) • maskProj Ωᶜ Λ‖ ^ 2 +
      ((1 / ρ) * Matrix.spectralSum φ M +
        (1 / 2) * ‖maskProj Ω (X - M)‖ ^ 2 +
        (1 / ρ) * ⟪maskProj Ω Λ, maskProj Ω (X - M)⟫_ℝ -
        (1 / (2 * ρ ^ 2)) * ‖maskProj Ωᶜ Λ‖ ^ 2)
  rw [hsq_c]
  field_simp [hρ]
  ring

/-- Global optimality of `eUpdate Ω ρ M Λ` for the augmented Lagrangian `E`-subproblem over
`{E | maskProj Ω E = 0}` when `ρ ≠ 0` and `maskProj Ωᶜ X = 0`. -/
theorem isMinOn_augLagrangian_E {m n : ℕ} (Ω : Set (Fin m × Fin n)) (φ : ℝ → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    (M Λ : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun E ↦ augLagrangian φ ρ X M E Λ) {E | maskProj Ω E = 0}
      (eUpdate Ω ρ M Λ) := by
  intro E hE
  change augLagrangian φ ρ X M (eUpdate Ω ρ M Λ) Λ ≤ augLagrangian φ ρ X M E Λ
  rw [augLagrangian_eq_eSubproblemObj Ω φ hρ X M Λ (maskProj_eUpdate_mem Ω ρ M Λ),
    augLagrangian_eq_eSubproblemObj Ω φ hρ X M Λ hE]
  exact add_le_add_left (isMinOn_eSubproblem_of_maskProj_compl_zero Ω ρ hXc M Λ hE) _

end ESubproblem

/-! ### 4. Algorithm 1 (`ADMM`) -/

section Algorithm1

/-- Iteration state `(M, E, Λ, ρ)` for the ADMM solver. -/
@[ext]
structure AdmmIterState (m n : ℕ) where
  /-- Current low-rank matrix iterate `M^k`. -/
  M : Matrix (Fin m) (Fin n) ℝ
  /-- Current unobserved-entry compensation matrix `E^k`. -/
  E : Matrix (Fin m) (Fin n) ℝ
  /-- Current Lagrange multiplier matrix `Λ^k`. -/
  Λ : Matrix (Fin m) (Fin n) ℝ
  /-- Current penalty parameter `ρ^k`. -/
  ρ : ℝ

/-- Single ADMM iteration step: updates `M^{k+1}`, `E^{k+1}`, `Λ^{k+1}`, and `ρ^{k+1} = μ * ρ^k`.
-/
noncomputable def admmStep {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) : AdmmIterState m n :=
  let D : Matrix (Fin m) (Fin n) ℝ := X - st.E + (1 / st.ρ) • st.Λ
  let M_next : Matrix (Fin m) (Fin n) ℝ := gsvtUpdate (P (1 / st.ρ)) D
  let E_next : Matrix (Fin m) (Fin n) ℝ := eUpdate Ω st.ρ M_next st.Λ
  let Λ_next : Matrix (Fin m) (Fin n) ℝ := st.Λ + st.ρ • (X - M_next - E_next)
  { M := M_next
    E := E_next
    Λ := Λ_next
    ρ := μ * st.ρ }

/-- Definitional expansion of `admmStep`. -/
theorem admmStep_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) :
    admmStep Ω X μ P st =
      let D : Matrix (Fin m) (Fin n) ℝ := X - st.E + (1 / st.ρ) • st.Λ
      let M_next : Matrix (Fin m) (Fin n) ℝ := gsvtUpdate (P (1 / st.ρ)) D
      let E_next : Matrix (Fin m) (Fin n) ℝ := eUpdate Ω st.ρ M_next st.Λ
      let Λ_next : Matrix (Fin m) (Fin n) ℝ := st.Λ + st.ρ • (X - M_next - E_next)
      { M := M_next, E := E_next, Λ := Λ_next, ρ := μ * st.ρ } :=
  rfl

@[simp, grind =]
theorem admmStep_M {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) :
    (admmStep Ω X μ P st).M =
      gsvtUpdate (P (1 / st.ρ)) (X - st.E + (1 / st.ρ) • st.Λ) :=
  rfl

@[simp, grind =]
theorem admmStep_E {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) :
    (admmStep Ω X μ P st).E =
      eUpdate Ω st.ρ (admmStep Ω X μ P st).M st.Λ :=
  rfl

@[simp, grind =]
theorem admmStep_Λ {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) :
    (admmStep Ω X μ P st).Λ =
      st.Λ + st.ρ • (X - (admmStep Ω X μ P st).M - (admmStep Ω X μ P st).E) :=
  rfl

@[simp, grind =]
theorem admmStep_ρ {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (P : ℝ → ℝ → ℝ)
    (st : AdmmIterState m n) :
    (admmStep Ω X μ P st).ρ = μ * st.ρ :=
  rfl

/-- Infinite ADMM iterate sequence starting from `M^0 = 0`, `E^0 = 0`, `Λ^0 = 0`, and
`ρ^0 = ρ₀`. -/
noncomputable def runAdmm {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) :
    ℕ → AdmmIterState m n
  | 0 => { M := 0, E := 0, Λ := 0, ρ := ρ₀ }
  | k + 1 => admmStep Ω X μ P (runAdmm Ω X ρ₀ μ P k)

/-- Definitional expansion of `runAdmm` at `0`. -/
@[simp, grind =]
theorem runAdmm_zero {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) :
    runAdmm Ω X ρ₀ μ P 0 = { M := 0, E := 0, Λ := 0, ρ := ρ₀ } :=
  rfl

/-- Definitional expansion of `runAdmm` at `k + 1`. -/
@[simp, grind =]
theorem runAdmm_succ {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) (k : ℕ) :
    runAdmm Ω X ρ₀ μ P (k + 1) = admmStep Ω X μ P (runAdmm Ω X ρ₀ μ P k) :=
  rfl

/-- Closed-form geometric formula `(runAdmm Ω X ρ₀ μ P k).ρ = ρ₀ * μ ^ k`. -/
@[simp]
theorem runAdmm_ρ {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) (k : ℕ) :
    (runAdmm Ω X ρ₀ μ P k).ρ = ρ₀ * μ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runAdmm_succ, admmStep_ρ, ih, pow_succ]
    ring

/-- Algorithm 1 instantiated with the Hybrid Ordinary–Welsch (HOW) proximity operator
`howProx (σSched lam) lam` (`MC-HOW`). -/
noncomputable def mcHowRun {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (σSched : ℝ → ℝ) :
    ℕ → AdmmIterState m n :=
  runAdmm Ω X ρ₀ μ (fun lam ↦ howProx (σSched lam) lam)

/-- Definitional expansion of `mcHowRun`. -/
theorem mcHowRun_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (σSched : ℝ → ℝ) :
    mcHowRun Ω X ρ₀ μ σSched = runAdmm Ω X ρ₀ μ (fun lam ↦ howProx (σSched lam) lam) :=
  rfl

/-- Algorithm 1 instantiated with the Hybrid Ordinary–Cauchy (HOC) proximity operator
`hocProx (γSched lam) lam` (`MC-HOC`). -/
noncomputable def mcHocRun {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (γSched : ℝ → ℝ) :
    ℕ → AdmmIterState m n :=
  runAdmm Ω X ρ₀ μ (fun lam ↦ hocProx (γSched lam) lam)

/-- Definitional expansion of `mcHocRun`. -/
theorem mcHocRun_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (γSched : ℝ → ℝ) :
    mcHocRun Ω X ρ₀ μ γSched = runAdmm Ω X ρ₀ μ (fun lam ↦ hocProx (γSched lam) lam) :=
  rfl

/-- Algorithm 1 instantiated with the Hybrid Ordinary–GMC (HOG) proximity operator
`hogProx (τSched lam) lam` (`MC-HOG`). -/
noncomputable def mcHogRun {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (τSched : ℝ → ℝ) :
    ℕ → AdmmIterState m n :=
  runAdmm Ω X ρ₀ μ (fun lam ↦ hogProx (τSched lam) lam)

/-- Definitional expansion of `mcHogRun`. -/
theorem mcHogRun_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (τSched : ℝ → ℝ) :
    mcHogRun Ω X ρ₀ μ τSched = runAdmm Ω X ρ₀ μ (fun lam ↦ hogProx (τSched lam) lam) :=
  rfl

section RelError

/-- Relative primal residual `relError X M E = ‖X - M - E‖_F / ‖X‖_F`. -/
noncomputable def relError {m n : ℕ} (X M E : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖X - M - E‖ / ‖X‖

/-- Definitional expansion of `relError`. -/
theorem relError_def {m n : ℕ} (X M E : Matrix (Fin m) (Fin n) ℝ) :
    relError X M E = ‖X - M - E‖ / ‖X‖ :=
  rfl

@[simp, grind =]
theorem relError_apply {m n : ℕ} (X M E : Matrix (Fin m) (Fin n) ℝ) :
    relError X M E = ‖X - M - E‖ / ‖X‖ :=
  rfl

/-- ADMM termination predicate `relError X st.M st.E ≤ ξ ∨ I_m < k`. -/
def admmStopCond {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (st : AdmmIterState m n)
    (ξ : ℝ) (I_m k : ℕ) : Prop :=
  relError X st.M st.E ≤ ξ ∨ I_m < k

/-- Definitional expansion of `admmStopCond`. -/
theorem admmStopCond_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (st : AdmmIterState m n)
    (ξ : ℝ) (I_m k : ℕ) :
    admmStopCond X st ξ I_m k ↔ relError X st.M st.E ≤ ξ ∨ I_m < k :=
  Iff.rfl

@[simp, grind =]
theorem admmStopCond_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (st : AdmmIterState m n)
    (ξ : ℝ) (I_m k : ℕ) :
    admmStopCond X st ξ I_m k ↔ relError X st.M st.E ≤ ξ ∨ I_m < k :=
  Iff.rfl

/-- Termination witness showing `admmStopCond` always holds by step `I_m + 1`. -/
theorem exists_admmStopCond {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) (ξ : ℝ) (I_m : ℕ) :
    ∃ k : ℕ, admmStopCond X (runAdmm Ω X ρ₀ μ P k) ξ I_m k :=
  ⟨I_m + 1, Or.inr (Nat.lt_succ_self I_m)⟩

/-- First iteration index `k` at which the ADMM termination condition fires
(`relError ≤ ξ` or `I_m < k`). -/
noncomputable def admmStopIndex {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_admmStopCond Ω X ρ₀ μ P ξ I_m)

/-- The termination index `admmStopIndex` never exceeds `I_m + 1`. -/
theorem admmStopIndex_le {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) :
    admmStopIndex Ω X ρ₀ μ P ξ I_m ≤ I_m + 1 := by
  classical
  exact Nat.find_le (p := fun k ↦ admmStopCond X (runAdmm Ω X ρ₀ μ P k) ξ I_m k)
    (Or.inr (Nat.lt_succ_self I_m))

/-- At `admmStopIndex`, the ADMM stopping condition `admmStopCond` holds. -/
theorem admmStopCond_admmStopIndex {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) :
    admmStopCond X
      (runAdmm Ω X ρ₀ μ P (admmStopIndex Ω X ρ₀ μ P ξ I_m))
      ξ I_m (admmStopIndex Ω X ρ₀ μ P ξ I_m) := by
  classical
  exact Nat.find_spec (exists_admmStopCond Ω X ρ₀ μ P ξ I_m)

/-- For every iteration `k < admmStopIndex`, the stopping condition has not yet fired
(`relError > ξ` and `k ≤ I_m`). -/
theorem not_admmStopCond_lt_admmStopIndex {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) {k : ℕ} (hk : k < admmStopIndex Ω X ρ₀ μ P ξ I_m) :
    ¬ admmStopCond X (runAdmm Ω X ρ₀ μ P k) ξ I_m k := by
  classical
  exact Nat.find_min (exists_admmStopCond Ω X ρ₀ μ P ξ I_m) hk

/-- Output matrix `M^{k}` returned by `runAdmm` at `admmStopIndex`. -/
noncomputable def admmOutput {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (runAdmm Ω X ρ₀ μ P (admmStopIndex Ω X ρ₀ μ P ξ I_m)).M

/-- Definitional expansion of `admmOutput`. -/
theorem admmOutput_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ)
    (ξ : ℝ) (I_m : ℕ) :
    admmOutput Ω X ρ₀ μ P ξ I_m =
      (runAdmm Ω X ρ₀ μ P (admmStopIndex Ω X ρ₀ μ P ξ I_m)).M :=
  rfl

end RelError

end Algorithm1

end Papers.arxiv_2310_04954
