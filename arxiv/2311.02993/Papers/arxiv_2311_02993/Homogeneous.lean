module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Sabirov, "The nonlinear stationary
   differential equations with fractional order $1<\alpha<2$ on metric star graphs",
   arXiv:2311.02993, https://arxiv.org/abs/2311.02993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02993.StarGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Fractional Stationary Equations on Metric Star Graphs (Theorem 1)

Formalizes the homogeneous nonlinear stationary fractional BVP on finite-bond metric star graphs
with $1 < \alpha < 2$, weighted continuity, generalized Kirchhoff flux, and end-of-bond zero
conditions, together with its exact power-law solutions, transcendental compatibility system,
arbitrary-$N$-bond extension, symmetric parameter specialization, and concrete non-vacuity witness.

## Main declarations

- `Papers.arxiv_2311_02993.gammaStar`, `Papers.arxiv_2311_02993.gammaExp`: characteristic power
  exponents $\gamma_j^* = \frac{\beta_j + m_j \alpha}{1 - m_j}$ and
  $\gamma_j = \frac{\beta_j + \alpha}{1 - m_j} + 1$.
- `Papers.arxiv_2311_02993.IsAdmissibleHomogParams`: admissibility predicate for $(\alpha, \beta,
  m, L, \lambda)$.
- `Papers.arxiv_2311_02993.homogPowerCoeff`,
  `Papers.arxiv_2311_02993.homogPowerCoeff_mul_gamma_ratio`,
  `Papers.arxiv_2311_02993.homogExactSol`: exact
  power-law bond profiles $y_j(x) = A_j x^{\frac{\beta_j + \alpha}{1 - m_j}}$.
- `Papers.arxiv_2311_02993.HomogLengthCompat`,
  `Papers.arxiv_2311_02993.HomogKirchhoffCompat`: vertex compatibility equations.
- `Papers.arxiv_2311_02993.IsHomogeneousStarSolution`,
  `Papers.arxiv_2311_02993.IsHomogeneousStarSolutionThree`: BVP solution predicates.
- `Papers.arxiv_2311_02993.homogExactSol_isSolution`,
  `Papers.arxiv_2311_02993.theorem_1`,
  `Papers.arxiv_2311_02993.symmetric_homog_exists_solution`,
  `Papers.arxiv_2311_02993.witness_homog_three_bond`: existence, three-bond theorem,
  symmetric specialization, and concrete non-vacuity witness.

## Source correspondence

- `main.tex` (arXiv:2311.02993):
  - Section 3 (Eq. (7), Theorem 1):
    `IsHomogeneousStarSolutionThree`, `theorem_1`.
  - Section 4: `homogPowerCoeff`, `homogExactSol`, `HomogLengthCompat`,
    `HomogKirchhoffCompat`, `symmetric_homog_exists_solution`.
  - Section 6: `homogExactSol_isSolution` for arbitrary finite `ι`.

## Formalization Notes

See `README.md#formalization-notes` regarding the unsubscripted $\lambda$ in Eq. (12),
the missing $-\alpha$ in the $L_j$ exponent of Eq. (14), and the implicit compatibility
hypotheses in Theorem 1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_02993

section Exponents

/-- Characteristic derivative exponent $\gamma^*(\alpha, \beta, m) =
\frac{\beta + m \alpha}{1 - m}$. -/
@[expose] noncomputable def gammaStar (α β m : ℝ) : ℝ := (β + m * α) / (1 - m)

lemma gammaStar_def (α β m : ℝ) : gammaStar α β m = (β + m * α) / (1 - m) := rfl

/-- Solution power exponent $\gamma(\alpha, \beta, m) = \frac{\beta + \alpha}{1 - m} + 1$. -/
@[expose] noncomputable def gammaExp (α β m : ℝ) : ℝ := (β + α) / (1 - m) + 1

lemma gammaExp_def (α β m : ℝ) : gammaExp α β m = (β + α) / (1 - m) + 1 := rfl

/-- Algebraic identity $(\gamma_j(\alpha, \beta, m) - 1) = \frac{\beta + \alpha}{1 - m}$. -/
theorem gammaExp_sub_one_eq (α β m : ℝ) : gammaExp α β m - 1 = (β + α) / (1 - m) := by
  rw [gammaExp_def]; ring

/-- Relation between $\gamma$ and $\gamma^*$: $\gamma - \alpha = \gamma^* + 1$ for $m \neq 1$. -/
theorem gammaExp_sub_alpha_eq {α β m : ℝ} (hm : m ≠ 1) :
    gammaExp α β m - α = gammaStar α β m + 1 := by
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  rw [gammaExp_def, gammaStar_def]
  field_simp [h1m]
  ring

/-- Shifted exponent identity $\gamma - 1 - \alpha = \gamma^*$ for $m \neq 1$. -/
theorem gammaExp_sub_one_sub_alpha_eq {α β m : ℝ} (hm : m ≠ 1) :
    gammaExp α β m - 1 - α = gammaStar α β m := by
  linarith [gammaExp_sub_alpha_eq (α := α) (β := β) hm]

/-- Decomposition $\gamma = \gamma^* + \alpha + 1$ for $m \neq 1$. -/
theorem gammaExp_eq_gammaStar_add_alpha_add_one {α β m : ℝ} (hm : m ≠ 1) :
    gammaExp α β m = gammaStar α β m + α + 1 := by
  linarith [gammaExp_sub_alpha_eq (α := α) (β := β) hm]

/-- Nonlinear exponent balancing identity $\beta + m(\gamma - 1) = \gamma^*$ for $m \neq 1$. -/
theorem beta_add_mul_gammaExp_sub_one {α β m : ℝ} (hm : m ≠ 1) :
    β + m * (gammaExp α β m - 1) = gammaStar α β m := by
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  rw [gammaExp_sub_one_eq, gammaStar_def]
  field_simp [h1m]
  ring

end Exponents

section HomogeneousProblem

variable {ι : Type*}

/-- Admissibility conditions for parameters of the homogeneous nonlinear stationary fractional
star-graph problem: $1 < \alpha < 2$, and on every bond $j$, $m_j \neq 1$,
$0 < \gamma_j^* - \alpha < 1$, $L_j > 0$, and $\lambda_j > 0$. -/
@[expose] def IsAdmissibleHomogParams (α : ℝ) (β m L lam : ι → ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ ∀ j : ι, m j ≠ 1 ∧ 0 < gammaStar α (β j) (m j) - α ∧
    gammaStar α (β j) (m j) - α < 1 ∧ 0 < L j ∧ 0 < lam j

@[simp, grind =] theorem isAdmissibleHomogParams_iff (α : ℝ) (β m L lam : ι → ℝ) :
    IsAdmissibleHomogParams α β m L lam ↔
      1 < α ∧ α < 2 ∧ ∀ j : ι, m j ≠ 1 ∧ 0 < gammaStar α (β j) (m j) - α ∧
        gammaStar α (β j) (m j) - α < 1 ∧ 0 < L j ∧ 0 < lam j := Iff.rfl

/-- Exact power-law coefficient
$A(\alpha, \beta, m, \lambda) =
\left[\frac{\Gamma(\gamma)}{\lambda \Gamma(\gamma^* + 1)}\right]^{\frac{1}{m - 1}}$. -/
@[expose] noncomputable def homogPowerCoeff (α β m lam : ℝ) : ℝ :=
  (Real.Gamma (gammaExp α β m) / (lam * Real.Gamma (gammaStar α β m + 1))) ^ (1 / (m - 1))

lemma homogPowerCoeff_def (α β m lam : ℝ) :
    homogPowerCoeff α β m lam =
      (Real.Gamma (gammaExp α β m) /
        (lam * Real.Gamma (gammaStar α β m + 1))) ^ (1 / (m - 1)) := rfl

/-- Exact power-law bond profile $y_j(x) = A_j x^{\frac{\beta_j + \alpha}{1 - m_j}}$. -/
@[expose] noncomputable def homogExactSol (α : ℝ) (β m lam : ι → ℝ) (j : ι) (x : ℝ) : ℝ :=
  homogPowerCoeff α (β j) (m j) (lam j) * x ^ (gammaExp α (β j) (m j) - 1)

lemma homogExactSol_def (α : ℝ) (β m lam : ι → ℝ) (j : ι) (x : ℝ) :
    homogExactSol α β m lam j x =
      homogPowerCoeff α (β j) (m j) (lam j) * x ^ (gammaExp α (β j) (m j) - 1) := rfl

/-- Curried function form of `homogExactSol` on bond `j`. -/
lemma homogExactSol_eq_fun (α : ℝ) (β m lam : ι → ℝ) (j : ι) :
    homogExactSol α β m lam j =
      fun x : ℝ ↦ homogPowerCoeff α (β j) (m j) (lam j) * x ^ (gammaExp α (β j) (m j) - 1) := rfl

private lemma gamma_pos_of_admissible {α β m : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) :
    1 < gammaStar α β m ∧ 0 < gammaExp α β m ∧
      0 < Real.Gamma (gammaExp α β m) ∧ 0 < Real.Gamma (gammaStar α β m + 1) := by
  have hγs : 1 < gammaStar α β m := by linarith
  have hγ_eq := gammaExp_eq_gammaStar_add_alpha_add_one (α := α) (β := β) hm
  have hγ : 0 < gammaExp α β m := by linarith
  exact ⟨hγs, hγ, Real.Gamma_pos_of_pos hγ, Real.Gamma_pos_of_pos (by linarith)⟩

/-- Strict positivity of `homogPowerCoeff` under admissibility hypotheses. -/
theorem homogPowerCoeff_pos {α β m lam : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam) :
    0 < homogPowerCoeff α β m lam := by
  obtain ⟨_, _, hG₁, hG₂⟩ := gamma_pos_of_admissible hα₁ hm hμ₀
  exact Real.rpow_pos_of_pos (div_pos hG₁ (mul_pos hlam hG₂)) _

/-- Factored coefficient balancing identity
$A \frac{\Gamma(\gamma)}{\Gamma(\gamma^* + 1)} = \lambda A^m$ for `A = homogPowerCoeff`. -/
theorem homogPowerCoeff_mul_gamma_ratio {α β m lam : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam) :
    homogPowerCoeff α β m lam *
        (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) =
      lam * (homogPowerCoeff α β m lam) ^ m := by
  obtain ⟨_, _, hG₁, hG₂⟩ := gamma_pos_of_admissible hα₁ hm hμ₀
  set A := homogPowerCoeff α β m lam
  have hA_pos : 0 < A := homogPowerCoeff_pos hα₁ hm hμ₀ hlam
  have hA_rpow : A ^ (m - 1) =
      Real.Gamma (gammaExp α β m) / (lam * Real.Gamma (gammaStar α β m + 1)) := by
    rw [show A = homogPowerCoeff α β m lam from rfl, homogPowerCoeff_def,
      ← Real.rpow_mul (div_pos hG₁ (mul_pos hlam hG₂)).le,
      one_div_mul_cancel (sub_ne_zero.mpr hm), Real.rpow_one]
  have hAm : A ^ m = A * A ^ (m - 1) := by
    have h1 : A * A ^ (m - 1) = A ^ (1 + (m - 1)) := by
      rw [Real.rpow_add hA_pos, Real.rpow_one]
    rw [h1]
    congr 1
    ring
  rw [hAm, hA_rpow]
  field_simp [hlam.ne', hG₂.ne']

/-- Strict positivity of `homogExactSol` on $(0, \infty)$ under parameter admissibility. -/
theorem homogExactSol_pos {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam) (j : ι) {x : ℝ} (hx : 0 < x) :
    0 < homogExactSol α β m lam j x := by
  obtain ⟨hα₁, _, hj⟩ := hadm
  obtain ⟨hm, hμ₀, _, _, hlam⟩ := hj j
  exact mul_pos (homogPowerCoeff_pos hα₁ hm hμ₀ hlam) (Real.rpow_pos_of_pos hx _)

/-- Weight-continuity compatibility condition across all bonds:
$\left[\frac{\Gamma(\gamma_j)}{\Gamma(\gamma_j^* + 1)}\right]^{\frac{1}{m_j - 1}}
L_j^{\gamma_j - 1} =
\left[\frac{\Gamma(\gamma_k)}{\Gamma(\gamma_k^* + 1)}\right]^{\frac{1}{m_k - 1}}
L_k^{\gamma_k - 1}$. -/
@[expose] def HomogLengthCompat (α : ℝ) (β m L : ι → ℝ) : Prop :=
  ∀ j k : ι,
    (Real.Gamma (gammaExp α (β j) (m j)) /
        Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1)) *
      (L j) ^ (gammaExp α (β j) (m j) - 1) =
    (Real.Gamma (gammaExp α (β k) (m k)) /
        Real.Gamma (gammaStar α (β k) (m k) + 1)) ^ (1 / (m k - 1)) *
      (L k) ^ (gammaExp α (β k) (m k) - 1)

@[simp, grind =] theorem homogLengthCompat_iff (α : ℝ) (β m L : ι → ℝ) :
    HomogLengthCompat α β m L ↔
      ∀ j k : ι,
        (Real.Gamma (gammaExp α (β j) (m j)) /
            Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1)) *
          (L j) ^ (gammaExp α (β j) (m j) - 1) =
        (Real.Gamma (gammaExp α (β k) (m k)) /
            Real.Gamma (gammaStar α (β k) (m k) + 1)) ^ (1 / (m k - 1)) *
          (L k) ^ (gammaExp α (β k) (m k) - 1) := Iff.rfl

/-- Repaired generalized Kirchhoff compatibility condition with incoming bond `j₀` (using the
true derivative order $\alpha - 1$ exponent $\gamma_j^* + 1 = \gamma_j - \alpha$). -/
@[expose] def HomogKirchhoffCompat [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam : ι → ℝ) : Prop :=
  (lam j₀ / (gammaStar α (β j₀) (m j₀) + 1)) *
      (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
        Real.Gamma (gammaStar α (β j₀) (m j₀) + 1)) ^ (1 / (m j₀ - 1) + 1) *
      (L j₀) ^ (gammaStar α (β j₀) (m j₀) + 1) =
    ∑ j ∈ Finset.univ.erase j₀,
      (lam j / (gammaStar α (β j) (m j) + 1)) *
        (Real.Gamma (gammaExp α (β j) (m j)) /
          Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1) + 1) *
        (L j) ^ (gammaStar α (β j) (m j) + 1)

@[simp, grind =] theorem homogKirchhoffCompat_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam : ι → ℝ) :
    HomogKirchhoffCompat j₀ α β m L lam ↔
      (lam j₀ / (gammaStar α (β j₀) (m j₀) + 1)) *
          (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
            Real.Gamma (gammaStar α (β j₀) (m j₀) + 1)) ^ (1 / (m j₀ - 1) + 1) *
          (L j₀) ^ (gammaStar α (β j₀) (m j₀) + 1) =
        ∑ j ∈ Finset.univ.erase j₀,
          (lam j / (gammaStar α (β j) (m j) + 1)) *
            (Real.Gamma (gammaExp α (β j) (m j)) /
              Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1) + 1) *
            (L j) ^ (gammaStar α (β j) (m j) + 1) := Iff.rfl

/-- Solution predicate for the homogeneous nonlinear fractional star-graph BVP on `ι` with
incoming bond `j₀`, including interior Riemann–Liouville integrability, $C^2$ regularity of
$I_{0,x}^{2 - \alpha} y_j$, and real-power domain positivity $y_j(x) > 0$ on $(0, L_j)$. -/
@[expose] def IsHomogeneousStarSolution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam : ι → ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
  (∀ j : ι, ∀ x ∈ Ioo 0 (L j),
    0 < y j x ∧
    RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
    riemannLiouvilleDerivOrder 2 α 0 (y j) x = lam j * x ^ (β j) * (y j x) ^ (m j)) ∧
  HasWeightContinuity m L lam y ∧
  HasGeneralizedKirchhoffFlux j₀ α m L lam y ∧
  HasEndOfBondZero α y

@[simp, grind =] theorem isHomogeneousStarSolution_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam : ι → ℝ) (y : ι → ℝ → ℝ) :
    IsHomogeneousStarSolution j₀ α β m L lam y ↔
      (∀ j : ι, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
      (∀ j : ι, ∀ x ∈ Ioo 0 (L j),
        0 < y j x ∧
        RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
        ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
        riemannLiouvilleDerivOrder 2 α 0 (y j) x = lam j * x ^ (β j) * (y j x) ^ (m j)) ∧
      HasWeightContinuity m L lam y ∧
      HasGeneralizedKirchhoffFlux j₀ α m L lam y ∧
      HasEndOfBondZero α y := Iff.rfl

/-- Weight continuity projection from `IsHomogeneousStarSolution`. -/
theorem IsHomogeneousStarSolution.hasWeightContinuity [Fintype ι] [DecidableEq ι] {j₀ : ι}
    {α : ℝ} {β m L lam : ι → ℝ} {y : ι → ℝ → ℝ}
    (h : IsHomogeneousStarSolution j₀ α β m L lam y) :
    HasWeightContinuity m L lam y :=
  h.2.2.1

/-- Generalized Kirchhoff flux projection from `IsHomogeneousStarSolution`. -/
theorem IsHomogeneousStarSolution.hasGeneralizedKirchhoffFlux [Fintype ι] [DecidableEq ι]
    {j₀ : ι} {α : ℝ} {β m L lam : ι → ℝ} {y : ι → ℝ → ℝ}
    (h : IsHomogeneousStarSolution j₀ α β m L lam y) :
    HasGeneralizedKirchhoffFlux j₀ α m L lam y :=
  h.2.2.2.1

/-- Three-bond specialization (`Fin 3`, incoming bond `0`) of `IsHomogeneousStarSolution`. -/
@[expose] def IsHomogeneousStarSolutionThree
    (α : ℝ) (β m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 3, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
  (∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j),
    0 < y j x ∧
    RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
    riemannLiouvilleDerivOrder 2 α 0 (y j) x = lam j * x ^ (β j) * (y j x) ^ (m j)) ∧
  HasWeightContinuity m L lam y ∧
  HasGeneralizedKirchhoffFluxThree α m L lam y ∧
  HasEndOfBondZero α y

@[simp, grind =] theorem isHomogeneousStarSolutionThree_iff
    (α : ℝ) (β m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    IsHomogeneousStarSolutionThree α β m L lam y ↔
      (∀ j : Fin 3, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
      (∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j),
        0 < y j x ∧
        RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
        ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
        riemannLiouvilleDerivOrder 2 α 0 (y j) x = lam j * x ^ (β j) * (y j x) ^ (m j)) ∧
      HasWeightContinuity m L lam y ∧
      HasGeneralizedKirchhoffFluxThree α m L lam y ∧
      HasEndOfBondZero α y := Iff.rfl

/-- Weight continuity projection from `IsHomogeneousStarSolutionThree`. -/
theorem IsHomogeneousStarSolutionThree.hasWeightContinuity
    {α : ℝ} {β m L lam : Fin 3 → ℝ} {y : Fin 3 → ℝ → ℝ}
    (h : IsHomogeneousStarSolutionThree α β m L lam y) :
    HasWeightContinuity m L lam y :=
  h.2.2.1

/-- Generalized Kirchhoff flux projection from `IsHomogeneousStarSolutionThree`. -/
theorem IsHomogeneousStarSolutionThree.hasGeneralizedKirchhoffFluxThree
    {α : ℝ} {β m L lam : Fin 3 → ℝ} {y : Fin 3 → ℝ → ℝ}
    (h : IsHomogeneousStarSolutionThree α β m L lam y) :
    HasGeneralizedKirchhoffFluxThree α m L lam y :=
  h.2.2.2.1

/-- Equivalence between `IsHomogeneousStarSolution 0` on `Fin 3` and
`IsHomogeneousStarSolutionThree`. -/
theorem isHomogeneousStarSolution_fin3_iff
    (α : ℝ) (β m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    IsHomogeneousStarSolution (0 : Fin 3) α β m L lam y ↔
      IsHomogeneousStarSolutionThree α β m L lam y := by
  simp only [isHomogeneousStarSolution_iff, isHomogeneousStarSolutionThree_iff,
    hasGeneralizedKirchhoffFlux_fin3_iff]

/-- `homogExactSol` belongs to the weighted space $C_{\gamma_j^* - \alpha}[0, L_j]$. -/
theorem homogExactSol_memWeighted {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam) (j : ι) :
    MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j)
      (homogExactSol α β m lam j) := by
  obtain ⟨hα₁, _, hj⟩ := hadm
  obtain ⟨hm, hμ₀, _, _, _⟩ := hj j
  exact memWeightedContinuousOn_rpow_of_gammaStar hα₁ hμ₀
    (gammaExp_eq_gammaStar_add_alpha_add_one hm)

/-- `homogExactSol` satisfies the fractional ODE $(D_{0,x}^\alpha y_j)(x) =
\lambda_j x^{\beta_j} [y_j(x)]^{m_j}$ on $(0, L_j)$. -/
theorem homogExactSol_satisfies_ode {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam) (j : ι) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDerivOrder 2 α 0 (homogExactSol α β m lam j) x =
      lam j * x ^ (β j) * (homogExactSol α β m lam j x) ^ (m j) := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  obtain ⟨hm, hμ₀, _, _, hlam⟩ := hj j
  set γ := gammaExp α (β j) (m j)
  set γs := gammaStar α (β j) (m j)
  set A := homogPowerCoeff α (β j) (m j) (lam j)
  have hγα : 0 < γ - α := by
    rw [show γ - α = γs + 1 from gammaExp_sub_alpha_eq hm]; linarith
  have hA_pos : 0 < A := homogPowerCoeff_pos hα₁ hm hμ₀ hlam
  have hA_rel : A * (Real.Gamma γ / Real.Gamma (γs + 1)) = lam j * A ^ (m j) :=
    homogPowerCoeff_mul_gamma_ratio hα₁ hm hμ₀ hlam
  have hexp_eq : β j + (γ - 1) * m j = γs := by
    dsimp only [γ, γs]
    rw [mul_comm]
    exact beta_add_mul_gammaExp_sub_one hm
  have hrhs_pow : x ^ (β j) * (A * x ^ (γ - 1)) ^ (m j) =
      A ^ (m j) * x ^ γs := by
    rw [Real.mul_rpow hA_pos.le (Real.rpow_pos_of_pos hx _).le,
      ← Real.rpow_mul hx.le, mul_left_comm, ← Real.rpow_add hx, hexp_eq]
  rw [homogExactSol_eq_fun, riemannLiouvilleDerivOrder_two_rpow hα₁ hα₂ hγα hx,
    gammaExp_sub_alpha_eq hm, gammaExp_sub_one_sub_alpha_eq hm]
  dsimp only
  rw [mul_assoc (lam j), hrhs_pow, ← mul_assoc, hA_rel]

/-- `homogExactSol` satisfies the end-of-bond conditions $(I_{0,x}^{2-\alpha} y_j)(+0) = 0$ and
$(D_{0,x}^{\alpha-1} y_j)(+0) = 0$ together with Riemann–Liouville integrability and smoothness near
$+0$. -/
theorem homogExactSol_endOfBond {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam) :
    HasEndOfBondZero α (homogExactSol α β m lam) ∧
      HasEndOfBondDerivZero α (homogExactSol α β m lam) := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · obtain ⟨hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [homogExactSol_eq_fun]
    exact riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα
  · obtain ⟨hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    exact tendsto_riemannLiouvilleIntegral_two_sub_rpow_zero hα₁ hα₂ hγα
  · obtain ⟨hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [homogExactSol_eq_fun, show 1 - (α - 1) = 2 - α by ring]
    exact ⟨riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα,
      (contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx).differentiableAt
        (by norm_num)⟩
  · obtain ⟨hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    exact tendsto_riemannLiouvilleDeriv_sub_one_rpow_zero hα₁ hα₂ hγα

private lemma lam_rpow_mul_homogPowerCoeff {α β m lam : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam) :
    lam ^ (1 / (m - 1)) * homogPowerCoeff α β m lam =
      (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) ^ (1 / (m - 1)) := by
  obtain ⟨_, _, hG₁, hG₂⟩ := gamma_pos_of_admissible hα₁ hm hμ₀
  rw [homogPowerCoeff_def, ← Real.mul_rpow hlam.le (div_pos hG₁ (mul_pos hlam hG₂)).le]
  congr 1
  field_simp [hlam.ne']

private lemma lam_flux_rpow_mul_homogPowerCoeff {α β m lam : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam) :
    lam ^ (m / (m - 1)) * homogPowerCoeff α β m lam *
        (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 2)) =
      (lam / (gammaStar α β m + 1)) *
        (Real.Gamma (gammaExp α β m) /
          Real.Gamma (gammaStar α β m + 1)) ^ (1 / (m - 1) + 1) := by
  obtain ⟨hγs, _, hG₁, hG₂⟩ := gamma_pos_of_admissible hα₁ hm hμ₀
  have hG_rec : Real.Gamma (gammaStar α β m + 2) =
      (gammaStar α β m + 1) * Real.Gamma (gammaStar α β m + 1) := by
    rw [show gammaStar α β m + 2 = (gammaStar α β m + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  have hm_split : lam ^ (m / (m - 1)) = lam * lam ^ (1 / (m - 1)) := by
    have h1 : lam * lam ^ (1 / (m - 1)) = lam ^ (1 + 1 / (m - 1)) := by
      rw [Real.rpow_add hlam, Real.rpow_one]
    rw [h1]
    congr 1
    field_simp [sub_ne_zero.mpr hm]
    ring
  set R := Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)
  have hR_pos : 0 < R := div_pos hG₁ hG₂
  have hR_split : R ^ (1 / (m - 1) + 1) = R ^ (1 / (m - 1)) * R := by
    rw [Real.rpow_add hR_pos, Real.rpow_one]
  rw [hm_split, mul_assoc lam (lam ^ (1 / (m - 1))),
    lam_rpow_mul_homogPowerCoeff hα₁ hm hμ₀ hlam, hG_rec, hR_split]
  dsimp only [R]
  field_simp [hG₂.ne', (by linarith : gammaStar α β m + 1 ≠ 0)]

/-- `homogExactSol` satisfies weight continuity at the central branched vertex iff
`HomogLengthCompat` holds. -/
theorem homogExactSol_hasWeightContinuity_iff {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam) :
    HasWeightContinuity m L lam (homogExactSol α β m lam) ↔ HomogLengthCompat α β m L := by
  obtain ⟨hα₁, _, hj⟩ := hadm
  refine forall₂_congr fun j k ↦ ?_
  obtain ⟨hmj, hμj, _, _, hlj⟩ := hj j
  obtain ⟨hmk, hμk, _, _, hlk⟩ := hj k
  simp only [homogExactSol_def, ← mul_assoc, lam_rpow_mul_homogPowerCoeff hα₁ hmj hμj hlj,
    lam_rpow_mul_homogPowerCoeff hα₁ hmk hμk hlk]

/-- `homogExactSol` satisfies the generalized Kirchhoff flux rule iff `HomogKirchhoffCompat`
holds. -/
theorem homogExactSol_hasGeneralizedKirchhoffFlux_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α : ℝ} {β m L lam : ι → ℝ} (hadm : IsAdmissibleHomogParams α β m L lam) :
    HasGeneralizedKirchhoffFlux j₀ α m L lam (homogExactSol α β m lam) ↔
      HomogKirchhoffCompat j₀ α β m L lam := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  have hreg : ∀ j : ι, ∀ᶠ x in 𝓝[<] (L j),
      RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (homogExactSol α β m lam j) x ∧
      DifferentiableAt ℝ
        (riemannLiouvilleIntegral (1 - (α - 1)) 0 (homogExactSol α β m lam j)) x := by
    intro j
    obtain ⟨hm, hμ₀, _, hL, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hL)) self_mem_nhdsWithin] with
      x ⟨hx0, _⟩
    rw [homogExactSol_eq_fun, show 1 - (α - 1) = 2 - α by ring]
    exact ⟨riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα,
      (contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx0).differentiableAt
        (by norm_num)⟩
  have hlim : ∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (homogExactSol α β m lam j))
      (𝓝[<] (L j))
      (𝓝 (homogPowerCoeff α (β j) (m j) (lam j) *
        (Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 2)) *
        (L j) ^ (gammaStar α (β j) (m j) + 1))) := by
    intro j
    obtain ⟨hm, hμ₀, _, hL, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    have h1 := tendsto_riemannLiouvilleDeriv_sub_one_rpow
      (A := homogPowerCoeff α (β j) (m j) (lam j)) hα₁ hα₂ hγα hL
    have h2 : gammaExp α (β j) (m j) - α + 1 = gammaStar α (β j) (m j) + 2 := by
      rw [gammaExp_sub_alpha_eq hm]; ring
    have h3 : gammaExp α (β j) (m j) - α = gammaStar α (β j) (m j) + 1 :=
      gammaExp_sub_alpha_eq hm
    rw [h2, h3] at h1
    rw [homogExactSol_eq_fun]
    exact h1
  have hterm : ∀ j : ι,
      (lam j) ^ (m j / (m j - 1)) *
          (homogPowerCoeff α (β j) (m j) (lam j) *
            (Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 2)) *
            (L j) ^ (gammaStar α (β j) (m j) + 1)) =
        (lam j / (gammaStar α (β j) (m j) + 1)) *
          (Real.Gamma (gammaExp α (β j) (m j)) /
            Real.Gamma (gammaStar α (β j) (m j) + 1)) ^ (1 / (m j - 1) + 1) *
          (L j) ^ (gammaStar α (β j) (m j) + 1) := by
    intro j
    obtain ⟨hm, hμ₀, _, _, hlam⟩ := hj j
    rw [← mul_assoc, ← mul_assoc, lam_flux_rpow_mul_homogPowerCoeff hα₁ hm hμ₀ hlam]
  constructor
  · rintro ⟨_, flux, hflux, heq⟩
    have hfeq : ∀ j : ι, flux j =
        homogPowerCoeff α (β j) (m j) (lam j) *
          (Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 2)) *
          (L j) ^ (gammaStar α (β j) (m j) + 1) :=
      fun j ↦ tendsto_nhds_unique (hflux j) (hlim j)
    rw [homogKirchhoffCompat_iff, ← hterm j₀, ← hfeq j₀, heq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hterm j, ← hfeq j]
  · intro hcompat
    refine ⟨hreg, _, hlim, ?_⟩
    rw [hterm j₀, hcompat]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm j]

/-- **General $N$-bond theorem**: under parameter admissibility and the vertex compatibility
conditions `HomogLengthCompat` and `HomogKirchhoffCompat`, `homogExactSol` is an exact
positive solution of the homogeneous fractional star-graph BVP and also satisfies
`HasEndOfBondDerivZero`. -/
theorem homogExactSol_isSolution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α : ℝ} {β m L lam : ι → ℝ} (hadm : IsAdmissibleHomogParams α β m L lam)
    (hlen : HomogLengthCompat α β m L) (hkir : HomogKirchhoffCompat j₀ α β m L lam) :
    IsHomogeneousStarSolution j₀ α β m L lam (homogExactSol α β m lam) ∧
      HasEndOfBondDerivZero α (homogExactSol α β m lam) := by
  refine ⟨⟨fun j ↦ homogExactSol_memWeighted hadm j, fun j x hx ↦ ?_,
    (homogExactSol_hasWeightContinuity_iff hadm).mpr hlen,
    (homogExactSol_hasGeneralizedKirchhoffFlux_iff j₀ hadm).mpr hkir,
    (homogExactSol_endOfBond hadm).1⟩,
    (homogExactSol_endOfBond hadm).2⟩
  have hα₁ : 1 < α := hadm.1
  have hα₂ : α < 2 := hadm.2.1
  obtain ⟨hm, hμ₀, _, _, _⟩ := hadm.2.2 j
  have hγα : 0 < gammaExp α (β j) (m j) - α := by
    rw [gammaExp_sub_alpha_eq hm]; linarith
  refine ⟨homogExactSol_pos hadm j hx.1, ?_, ?_, homogExactSol_satisfies_ode hadm j hx.1⟩
  · rw [homogExactSol_eq_fun]
    exact riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα
  · rw [homogExactSol_eq_fun]
    exact contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx.1

/-- **Theorem 1** (three-bond metric star graph): under admissibility and the compatibility
equations on `Fin 3`, `homogExactSol` solves the homogeneous nonlinear stationary fractional
problem on the three-bond star graph and glues along `starMetricGraph`. -/
theorem theorem_1 {α : ℝ} {β m L lam : Fin 3 → ℝ}
    (hadm : IsAdmissibleHomogParams α β m L lam)
    (hlen : HomogLengthCompat α β m L)
    (hkir : HomogKirchhoffCompat (0 : Fin 3) α β m L lam) :
    IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) ∧
      HasEndOfBondDerivZero α (homogExactSol α β m lam) ∧
      ∃ v₀ : ℝ, ∀ j : Fin 3, ∀ x ∈ Icc 0 (L j),
        gluedWeightedField L (fun j ↦ (hadm.2.2 j).2.2.2.1) m lam
          (homogExactSol α β m lam) v₀
          ((starMetricGraph L (fun j ↦ (hadm.2.2 j).2.2.2.1)).edgeMap j x) =
        (lam j) ^ (1 / (m j - 1)) * homogExactSol α β m lam j x := by
  obtain ⟨hsol, hder⟩ := homogExactSol_isSolution (0 : Fin 3) hadm hlen hkir
  refine ⟨(isHomogeneousStarSolution_fin3_iff α β m L lam _).mp hsol, hder, ?_⟩
  refine ⟨(lam 0) ^ (1 / (m 0 - 1)) * homogExactSol α β m lam 0 (L 0), fun j x hx ↦ ?_⟩
  exact gluedWeightedField_edgeMap (fun j ↦ (hadm.2.2 j).2.2.2.1)
    (fun k ↦ hsol.hasWeightContinuity k 0) j hx

/-- **Symmetric specialization**: when $m_j = m_0$, $\beta_j = \beta_0$, $L_j = L_0$, and
$\lambda_{j_0} = \sum_{j \neq j_0} \lambda_j$, all vertex compatibility conditions hold
automatically and `homogExactSol` solves the homogeneous star-graph BVP. -/
theorem symmetric_homog_exists_solution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α β₀ m₀ L₀ : ℝ} {lam : ι → ℝ}
    (hadm : IsAdmissibleHomogParams α (fun _ ↦ β₀) (fun _ ↦ m₀) (fun _ ↦ L₀) lam)
    (hlam_sum : lam j₀ = ∑ j ∈ Finset.univ.erase j₀, lam j) :
    IsHomogeneousStarSolution j₀ α (fun _ ↦ β₀) (fun _ ↦ m₀) (fun _ ↦ L₀) lam
        (homogExactSol α (fun _ ↦ β₀) (fun _ ↦ m₀) lam) ∧
      HasEndOfBondDerivZero α (homogExactSol α (fun _ ↦ β₀) (fun _ ↦ m₀) lam) := by
  refine homogExactSol_isSolution j₀ hadm (fun _ _ ↦ rfl) ?_
  rw [homogKirchhoffCompat_iff]
  set C : ℝ := (1 / (gammaStar α β₀ m₀ + 1)) *
      (Real.Gamma (gammaExp α β₀ m₀) /
        Real.Gamma (gammaStar α β₀ m₀ + 1)) ^ (1 / (m₀ - 1) + 1) *
      L₀ ^ (gammaStar α β₀ m₀ + 1)
  have hrew : ∀ j : ι,
      (lam j / (gammaStar α β₀ m₀ + 1)) *
          (Real.Gamma (gammaExp α β₀ m₀) /
            Real.Gamma (gammaStar α β₀ m₀ + 1)) ^ (1 / (m₀ - 1) + 1) *
          L₀ ^ (gammaStar α β₀ m₀ + 1) =
        lam j * C := fun j ↦ by dsimp only [C]; ring
  simp_rw [hrew, ← Finset.sum_mul, hlam_sum]

/-- Concrete non-degenerate intended-domain witness for `theorem_1` on `Fin 3` with
$\alpha = 3/2$, $m_j = 2$, $\beta_j = -5$, $L_j = 1$, and $\lambda = (3, 1, 2)$. -/
theorem witness_homog_three_bond :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := ![3, 1, 2]
    IsAdmissibleHomogParams α β m L lam ∧
      IsHomogeneousStarSolutionThree α β m L lam (homogExactSol α β m lam) ∧
      HasEndOfBondDerivZero α (homogExactSol α β m lam) ∧
      ∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j), 0 < homogExactSol α β m lam j x := by
  intro α β m L lam
  have hadm : IsAdmissibleHomogParams α β m L lam := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hlam : 0 < lam j := by fin_cases j <;> norm_num [lam]
    exact ⟨by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num, by norm_num [L], hlam⟩
  have hsum : lam 0 = ∑ j ∈ Finset.univ.erase (0 : Fin 3), lam j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
    norm_num [lam]
  obtain ⟨hsol, hder⟩ := symmetric_homog_exists_solution (0 : Fin 3) hadm hsum
  exact ⟨hadm, (isHomogeneousStarSolution_fin3_iff α β m L lam _).mp hsol, hder,
    fun j x hx ↦ homogExactSol_pos hadm j hx.1⟩

end HomogeneousProblem

end Papers.arxiv_2311_02993
