module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.DiffusionCovariance
public import Papers.arxiv_2311_06069.FactoredMatrixTransfer
public import Papers.arxiv_2311_06069.GridHartley1D
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Coupled Input Covariance, Cost Model, and 1D Spectral Variance (Section 4.2)

Formalization of Section 4.2 of Briant et al. (`arXiv:2311.06069`):
- Two-level coupling covariance matrix `mlmcCouplingCov`, congruence factorization
  $\tilde{\mathbf{W}}_\ell = \mathbf{M} \mathbf{W}_\ell \mathbf{M}^\top$, positive
  semidefiniteness, and coupled restriction covariance via `composedRestrictionMat` and
  `composedProlongationMat`.
- Asymptotic and exact computational cost model `simEvalCost`, `transferCost`, `levelCost`,
  `costModelGamma`, `normalizedCostFormula`, $\gamma \to 0^+$ ratio limit
  `tendsto_normalizedCostFormula_ratio_zero`, and exact rational verification of Tables 1 and 2.
- 1D spectral variance `spectralVariance1D`, cumulative variance `cumulativeSpectralVariance1D`,
  1D Parseval identity in `Matrix.cellHartleyMatrix` (`sum_spectralVariance1D_eq_weightedVariance`),
  and frequency-reordering permutation `hartleyReorderMatrix` preserving Hartley orthogonality.

## Source correspondence

- `body-final.tex`, Section 4.2:
  - `\label{eq:mlmc_coupling}`: `mlmcCouplingCov`, `mlmcCouplingCov_eq_mul_mul_transpose`,
    `posSemidef_mlmcCouplingCov`, `composedRestrictionMat_eq_transpose_composedProlongationMat`,
    `integral_coupled_restriction_eq_mlmcCouplingCov`,
    `integral_composedRestrictionMat_coupled_eq_mlmcCouplingCov`.
  - `\label{eq:cost_model}`, `\label{tab:cost_model_2d}`:
    `simEvalCost`, `transferCost`, `levelCost`, `costModelGamma`, `normalizedCostFormula`,
    `transferCost_eq_geom`, `levelCost_eq_normalizedCostFormula`,
    `tendsto_normalizedCostFormula_ratio_zero`, `costModel_table1_exact`, `costModel_table2_exact`.
  - `\label{eq:mse_hartley_decomposition}` & reordering: `spectralVariance1D`,
    `spectralVariance1D_eq_variance`, `cumulativeSpectralVariance1D`,
    `sum_spectralVariance1D_eq_weightedVariance`, `sum_spectralVariance1D_cellHartley_eq`,
    `hartleyReorderPerm`, `hartleyReorderMatrix`, `hartleyReorderMatrix_even_odd`,
    `hartleyReorderMatrix_orthog`, `reorderedHartleyMatrix_mul_transpose`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open scoped Matrix BigOperators ENNReal NNReal ProbabilityTheory Topology
open Matrix MeasureTheory Finset

/-! ### Coupled input covariance across levels -/

section CouplingCovariance

/-- Two-level coupling covariance matrix
$\tilde{\mathbf{W}}_\ell = \begin{bmatrix} \mathbf{W}_\ell & \mathbf{W}_\ell \mathbf{P} \\
\mathbf{R} \mathbf{W}_\ell & \mathbf{W}_{\ell-1} \end{bmatrix}$. -/
def mlmcCouplingCov {n₀ n₁ : ℕ} (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (P : Matrix (Fin n₁) (Fin n₀) ℝ)
    (R : Matrix (Fin n₀) (Fin n₁) ℝ) : Matrix (Fin n₁ ⊕ Fin n₀) (Fin n₁ ⊕ Fin n₀) ℝ :=
  Matrix.fromBlocks W₁ (W₁ * P) (R * W₁) W₀

theorem mlmcCouplingCov_def {n₀ n₁ : ℕ} (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (P : Matrix (Fin n₁) (Fin n₀) ℝ)
    (R : Matrix (Fin n₀) (Fin n₁) ℝ) :
    mlmcCouplingCov W₁ W₀ P R = Matrix.fromBlocks W₁ (W₁ * P) (R * W₁) W₀ := rfl

/-- Congruence factorization $\tilde{\mathbf{W}}_\ell = \mathbf{M}\mathbf{W}_\ell\mathbf{M}^\top$
for $\mathbf{M} = [\mathbf{I}; \mathbf{R}]$ when $\mathbf{R} = \mathbf{P}^\top$ and
$\mathbf{P}^\top \mathbf{W}_\ell \mathbf{P} = \mathbf{W}_{\ell-1}$. -/
theorem mlmcCouplingCov_eq_mul_mul_transpose {n₀ n₁ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (W₀ : Matrix (Fin n₀) (Fin n₀) ℝ)
    (P : Matrix (Fin n₁) (Fin n₀) ℝ) (R : Matrix (Fin n₀) (Fin n₁) ℝ)
    (hR : R = Pᵀ) (hP : Pᵀ * W₁ * P = W₀) :
    mlmcCouplingCov W₁ W₀ P R =
      (Matrix.fromRows (1 : Matrix (Fin n₁) (Fin n₁) ℝ) R) * W₁ *
        (Matrix.fromRows (1 : Matrix (Fin n₁) (Fin n₁) ℝ) R)ᵀ := by
  ext (i | i) (j | j) <;> simp [mlmcCouplingCov_def, Matrix.mul_apply, Matrix.one_apply, hR, ← hP]

/-- Positive semidefiniteness of `mlmcCouplingCov` whenever $\mathbf{W}_\ell \succeq 0$,
$\mathbf{R} = \mathbf{P}^\top$, and $\mathbf{P}^\top \mathbf{W}_\ell \mathbf{P} =
\mathbf{W}_{\ell-1}$. -/
theorem posSemidef_mlmcCouplingCov {n₀ n₁ : ℕ} {W₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {W₀ : Matrix (Fin n₀) (Fin n₀) ℝ} {P : Matrix (Fin n₁) (Fin n₀) ℝ}
    {R : Matrix (Fin n₀) (Fin n₁) ℝ} (hW₁ : W₁.PosSemidef) (hR : R = Pᵀ)
    (hP : Pᵀ * W₁ * P = W₀) : (mlmcCouplingCov W₁ W₀ P R).PosSemidef := by
  rw [mlmcCouplingCov_eq_mul_mul_transpose W₁ W₀ P R hR hP]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hW₁.mul_mul_conjTranspose_same (Matrix.fromRows (1 : Matrix (Fin n₁) (Fin n₁) ℝ) R)

/-- Step-wise adjoint relation $\mathbf{R}_m = \mathbf{P}_m^\top$ lifts to composed transfer
matrices across arbitrary spans $\ell \le \ell' \le L$. -/
theorem composedRestrictionMat_eq_transpose_composedProlongationMat {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {L : ℕ}
    (hstep : ∀ m < L, R_mat m = (P_mat m)ᵀ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (hL : ℓ' ≤ L) :
    composedRestrictionMat R_mat ℓ ℓ' h = (composedProlongationMat P_mat ℓ ℓ' h)ᵀ := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedRestrictionMat_step_right R_mat hk (Nat.le_succ_of_le hk),
      composedProlongationMat_step_right P_mat hk (Nat.le_succ_of_le hk),
      Matrix.transpose_mul, ih (by omega), hstep k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hL)]

/-- Joint second-moment / covariance identity for coupled restrictions
$[(\mathbf{R}_L^\ell \mathbf{X}_L)^\top, (\mathbf{R}_L^{\ell-1} \mathbf{X}_L)^\top]^\top$. -/
theorem integral_coupled_restriction_eq_mlmcCouplingCov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n₀ n₁ nL : ℕ}
    (W_L : Matrix (Fin nL) (Fin nL) ℝ) (W₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (W₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (P_ℓL : Matrix (Fin nL) (Fin n₁) ℝ)
    (R_Lℓ : Matrix (Fin n₁) (Fin nL) ℝ) (P : Matrix (Fin n₁) (Fin n₀) ℝ)
    (R : Matrix (Fin n₀) (Fin n₁) ℝ) (R_Lℓ₁ : Matrix (Fin n₀) (Fin nL) ℝ)
    (hR_Lℓ : R_Lℓ = P_ℓLᵀ) (hP_ℓL : P_ℓLᵀ * W_L * P_ℓL = W₁)
    (hcomp : R_Lℓ₁ = R * R_Lℓ) (hR : R = Pᵀ) (hP : Pᵀ * W₁ * P = W₀)
    (X_L : Ω → Fin nL → ℝ) (hInt : ∀ i j : Fin nL, Integrable (fun ω ↦ X_L ω i * X_L ω j) μ)
    (hcov : ∀ i j : Fin nL, ∫ ω, X_L ω i * X_L ω j ∂μ = W_L i j) :
    let Z : Ω → Fin n₁ ⊕ Fin n₀ → ℝ := fun ω ↦ Sum.elim (R_Lℓ *ᵥ X_L ω) (R_Lℓ₁ *ᵥ X_L ω)
    ∀ a b : Fin n₁ ⊕ Fin n₀, ∫ ω, Z ω a * Z ω b ∂μ = mlmcCouplingCov W₁ W₀ P R a b := by
  intro Z
  let M : Matrix (Fin n₁ ⊕ Fin n₀) (Fin n₁) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin n₁) (Fin n₁) ℝ) R
  have hr := integral_vecHadamard_mulVec_eq_diag R_Lℓ W_L X_L hInt hcov
  have hW₁_eq : R_Lℓ * W_L * R_Lℓᵀ = W₁ := by rwa [hR_Lℓ, Matrix.transpose_transpose]
  have hZ_eq (ω : Ω) : Z ω = M *ᵥ (R_Lℓ *ᵥ X_L ω) := by
    ext (i | i) <;> simp [Z, M, hcomp, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
  intro a b
  have hprod (ω : Ω) : Z ω a * Z ω b = ∑ i : Fin n₁, ∑ j : Fin n₁,
      (M a i * M b j) * ((R_Lℓ *ᵥ X_L ω) i * (R_Lℓ *ᵥ X_L ω) j) := by
    rw [hZ_eq, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hprod]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hr.1 i j).const_mul _,
    mlmcCouplingCov_eq_mul_mul_transpose W₁ W₀ P R hR hP]
  calc ∑ i : Fin n₁, ∫ ω, ∑ j : Fin n₁,
        (M a i * M b j) * ((R_Lℓ *ᵥ X_L ω) i * (R_Lℓ *ᵥ X_L ω) j) ∂μ
      = ∑ i : Fin n₁, ∑ j : Fin n₁, (M a i * M b j) * W₁ i j := Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_finsetSum _ fun j _ ↦ (hr.1 i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hr.2.1 i j, hW₁_eq]
    _ = (M * W₁ * Mᵀ) a b := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Specialization of `integral_coupled_restriction_eq_mlmcCouplingCov` directly to
`composedProlongationMat` and `composedRestrictionMat` from `FactoredMatrixTransfer`. -/
theorem integral_composedRestrictionMat_coupled_eq_mlmcCouplingCov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {L m : ℕ}
    (hm : m + 1 ≤ L) (hRstep : ∀ k < L, R_mat k = (P_mat k)ᵀ)
    (hWstep : ∀ k < L, (P_mat k)ᵀ * W (k + 1) * P_mat k = W k)
    (X_L : Ω → Fin (n L) → ℝ)
    (hInt : ∀ i j : Fin (n L), Integrable (fun ω ↦ X_L ω i * X_L ω j) μ)
    (hcov : ∀ i j : Fin (n L), ∫ ω, X_L ω i * X_L ω j ∂μ = W L i j) :
    let R_1 := composedRestrictionMat R_mat (m + 1) L hm
    let R_0 := composedRestrictionMat R_mat m L (Nat.le_of_succ_le hm)
    let Z : Ω → Fin (n (m + 1)) ⊕ Fin (n m) → ℝ :=
      fun ω ↦ Sum.elim (R_1 *ᵥ X_L ω) (R_0 *ᵥ X_L ω)
    ∀ a b : Fin (n (m + 1)) ⊕ Fin (n m),
      ∫ ω, Z ω a * Z ω b ∂μ =
        mlmcCouplingCov (W (m + 1)) (W m) (P_mat m) (R_mat m) a b := by
  intro R_1 R_0 Z
  let P_1 := composedProlongationMat P_mat (m + 1) L hm
  have hcomp : R_0 = R_mat m * R_1 :=
    composedRestrictionMat_step_left R_mat hm (Nat.le_of_succ_le hm)
  have hR_L1 : R_1 = P_1ᵀ :=
    composedRestrictionMat_eq_transpose_composedProlongationMat P_mat R_mat hRstep hm le_rfl
  have hP_1L : P_1ᵀ * W L * P_1 = W (m + 1) :=
    composedProlongationMat_transpose_mul_self P_mat hWstep hm le_rfl
  exact integral_coupled_restriction_eq_mlmcCouplingCov (W L) (W (m + 1)) (W m) P_1 R_1
    (P_mat m) (R_mat m) R_0 hR_L1 hP_1L hcomp (hRstep m hm) (hWstep m hm) X_L hInt hcov

end CouplingCovariance

/-! ### Cost Model and Tables 1–2 -/

section CostModel

/-- Simulator evaluation cost $\tilde{\mathcal{C}}_\ell = \alpha n_\ell$. -/
def simEvalCost (α n_l : ℝ) : ℝ := α * n_l

lemma simEvalCost_def (α n_l : ℝ) : simEvalCost α n_l = α * n_l := rfl

@[simp, grind =] theorem simEvalCost_apply (α n_l : ℝ) : simEvalCost α n_l = α * n_l := rfl

/-- Grid transfer cost $\mathcal{C}_\ell^{\mathrm{transf}} = \beta \sum_{k=\ell+1}^L n_k$. -/
def transferCost (β : ℝ) (n : ℕ → ℝ) (l L : ℕ) : ℝ := β * ∑ k ∈ Finset.Icc (l + 1) L, n k

theorem transferCost_def (β : ℝ) (n : ℕ → ℝ) (l L : ℕ) :
    transferCost β n l L = β * ∑ k ∈ Finset.Icc (l + 1) L, n k := rfl

/-- Total level cost $\mathcal{C}_\ell = \tilde{\mathcal{C}}_\ell +
\mathcal{C}_\ell^{\mathrm{transf}}$. -/
def levelCost (α β : ℝ) (n : ℕ → ℝ) (l L : ℕ) : ℝ :=
  simEvalCost α (n l) + transferCost β n l L

theorem levelCost_def (α β : ℝ) (n : ℕ → ℝ) (l L : ℕ) :
    levelCost α β n l L = simEvalCost α (n l) + transferCost β n l L := rfl

/-- Dimensionless overhead parameter $\gamma = \frac{s}{s - 1} \frac{\beta}{\alpha}$. -/
noncomputable def costModelGamma (s α β : ℝ) : ℝ := (s / (s - 1)) * (β / α)

lemma costModelGamma_def (s α β : ℝ) : costModelGamma s α β = (s / (s - 1)) * (β / α) := rfl

@[simp, grind =] theorem costModelGamma_apply (s α β : ℝ) :
    costModelGamma s α β = (s / (s - 1)) * (β / α) := rfl

/-- Normalized level cost formula $s^{\ell - L}[1 + \gamma (s^{L - \ell} - 1)]$. -/
noncomputable def normalizedCostFormula (s γ : ℝ) (l L : ℕ) : ℝ :=
  s ^ ((l : ℤ) - (L : ℤ)) * (1 + γ * (s ^ (L - l) - 1))

lemma normalizedCostFormula_def (s γ : ℝ) (l L : ℕ) :
    normalizedCostFormula s γ l L = s ^ ((l : ℤ) - (L : ℤ)) * (1 + γ * (s ^ (L - l) - 1)) := rfl

@[simp, grind =] theorem normalizedCostFormula_apply (s γ : ℝ) (l L : ℕ) :
    normalizedCostFormula s γ l L = s ^ ((l : ℤ) - (L : ℤ)) * (1 + γ * (s ^ (L - l) - 1)) := rfl

/-- Geometric reduction of the grid transfer cost for constant refinement factor $s \ne 0, 1$. -/
theorem transferCost_eq_geom {s β : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (n : ℕ → ℝ) {l L : ℕ}
    (hlL : l ≤ L) (hn : ∀ k ≤ L, n k = s ^ ((k : ℤ) - (L : ℤ)) * n L) :
    transferCost β n l L = (s / (s - 1)) * β * (s ^ (L - l) - 1) * n l := by
  rw [transferCost_def,
    show ∑ k ∈ Finset.Icc (l + 1) L, n k = n l * ∑ j ∈ Finset.range (L - l), s ^ (j + 1) by
      rw [show ∑ k ∈ Finset.Icc (l + 1) L, n k = ∑ j ∈ Finset.range (L - l), n (l + 1 + j) from
        Finset.sum_bij (fun k _ ↦ k - (l + 1))
          (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
          (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun j hj ↦ ⟨l + 1 + j, Finset.mem_Icc.mpr ⟨by omega,
            by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [hn (l + 1 + j) (by omega), hn l hlL,
        show ((l + 1 + j : ℕ) : ℤ) - (L : ℤ) = ((l : ℤ) - (L : ℤ)) + ((j + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ hs0, zpow_natCast]; ring,
    show ∑ j ∈ Finset.range (L - l), s ^ (j + 1) = s * ((s ^ (L - l) - 1) / (s - 1)) by
      simp_rw [pow_succ']; rw [← Finset.mul_sum, geom_sum_eq hs1]]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1; field_simp [hs1']

/-- Closed-form normalized cost identity:
$\mathcal{C}_\ell = s^{\ell - L}[1 + \gamma (s^{L - \ell} - 1)] \mathcal{C}_L$. -/
theorem levelCost_eq_normalizedCostFormula {s α β : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hα : α ≠ 0)
    (n : ℕ → ℝ) {l L : ℕ} (hlL : l ≤ L)
    (hn : ∀ k ≤ L, n k = s ^ ((k : ℤ) - (L : ℤ)) * n L) :
    levelCost α β n l L = normalizedCostFormula s (costModelGamma s α β) l L *
      levelCost α β n L L := by
  rw [levelCost_def, simEvalCost_apply, transferCost_eq_geom hs0 hs1 n hlL hn, hn l hlL,
    show levelCost α β n L L = α * n L by simp [levelCost_def, transferCost_def],
    normalizedCostFormula_apply, costModelGamma_apply]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1; field_simp [hs1', hα]

/-- As $\gamma \to 0$ (and hence $\gamma \to 0^+$), $\mathcal{C}_\ell / \mathcal{C}_{\ell-1}
\to s$. -/
theorem tendsto_normalizedCostFormula_ratio_zero {s : ℝ} (hs0 : s ≠ 0) {l L : ℕ} (hl : 1 ≤ l) :
    Filter.Tendsto
      (fun γ : ℝ ↦ normalizedCostFormula s γ l L / normalizedCostFormula s γ (l - 1) L)
      (𝓝 0) (𝓝 s) := by
  have hcont : ContinuousAt
      (fun γ : ℝ ↦ normalizedCostFormula s γ l L / normalizedCostFormula s γ (l - 1) L) 0 :=
    ContinuousAt.div (by unfold normalizedCostFormula; fun_prop)
      (by unfold normalizedCostFormula; fun_prop) (by
        simp only [normalizedCostFormula_apply, zero_mul, add_zero, mul_one]
        exact zpow_ne_zero _ hs0)
  have hlim : s ^ ((l : ℤ) - (L : ℤ)) / s ^ (((l - 1 : ℕ) : ℤ) - (L : ℤ)) = s := by
    rw [← zpow_sub₀ hs0, show ((l : ℤ) - (L : ℤ)) - (((l - 1 : ℕ) : ℤ) - (L : ℤ)) = 1 by omega,
      zpow_one]
  simpa [normalizedCostFormula_apply, hlim] using hcont.tendsto

/-- Exact rational entries and ratios of Table 1 (1D MLMC & F-MLMC, $L=5, s=2, \alpha=300$). -/
theorem costModel_table1_exact :
    let γM := costModelGamma 2 300 1; let γF := costModelGamma 2 300 4
    (γM = 1 / 150 ∧
      normalizedCostFormula 2 γM 5 5 = 1 ∧ normalizedCostFormula 2 γM 4 5 = 151 / 300 ∧
      normalizedCostFormula 2 γM 3 5 = 51 / 200 ∧ normalizedCostFormula 2 γM 2 5 = 157 / 1200 ∧
      normalizedCostFormula 2 γM 1 5 = 11 / 160 ∧ normalizedCostFormula 2 γM 0 5 = 181 / 4800 ∧
      normalizedCostFormula 2 γM 5 5 / normalizedCostFormula 2 γM 4 5 = 300 / 151 ∧
      normalizedCostFormula 2 γM 4 5 / normalizedCostFormula 2 γM 3 5 = 302 / 153 ∧
      normalizedCostFormula 2 γM 3 5 / normalizedCostFormula 2 γM 2 5 = 306 / 157 ∧
      normalizedCostFormula 2 γM 2 5 / normalizedCostFormula 2 γM 1 5 = 314 / 165 ∧
      normalizedCostFormula 2 γM 1 5 / normalizedCostFormula 2 γM 0 5 = 330 / 181) ∧
    (γF = 4 / 150 ∧
      normalizedCostFormula 2 γF 5 5 = 1 ∧ normalizedCostFormula 2 γF 4 5 = 77 / 150 ∧
      normalizedCostFormula 2 γF 3 5 = 27 / 100 ∧ normalizedCostFormula 2 γF 2 5 = 89 / 600 ∧
      normalizedCostFormula 2 γF 1 5 = 7 / 80 ∧ normalizedCostFormula 2 γF 0 5 = 137 / 2400 ∧
      normalizedCostFormula 2 γF 5 5 / normalizedCostFormula 2 γF 4 5 = 150 / 77 ∧
      normalizedCostFormula 2 γF 4 5 / normalizedCostFormula 2 γF 3 5 = 154 / 81 ∧
      normalizedCostFormula 2 γF 3 5 / normalizedCostFormula 2 γF 2 5 = 162 / 89 ∧
      normalizedCostFormula 2 γF 2 5 / normalizedCostFormula 2 γF 1 5 = 178 / 105 ∧
      normalizedCostFormula 2 γF 1 5 / normalizedCostFormula 2 γF 0 5 = 210 / 137) := by
  dsimp only; simp only [costModelGamma_apply, normalizedCostFormula_apply]; norm_num

/-- Exact rational entries and ratios of Table 2 (2D MLMC & F-MLMC, $L=3, s=4, \alpha=500$). -/
theorem costModel_table2_exact :
    let γM := costModelGamma 4 500 1; let γF := costModelGamma 4 500 7
    (γM = 1 / 375 ∧
      normalizedCostFormula 4 γM 3 3 = 1 ∧ normalizedCostFormula 4 γM 2 3 = 63 / 250 ∧
      normalizedCostFormula 4 γM 1 3 = 13 / 200 ∧ normalizedCostFormula 4 γM 0 3 = 73 / 4000 ∧
      normalizedCostFormula 4 γM 3 3 / normalizedCostFormula 4 γM 2 3 = 250 / 63 ∧
      normalizedCostFormula 4 γM 2 3 / normalizedCostFormula 4 γM 1 3 = 252 / 65 ∧
      normalizedCostFormula 4 γM 1 3 / normalizedCostFormula 4 γM 0 3 = 260 / 73) ∧
    (γF = 7 / 375 ∧
      normalizedCostFormula 4 γF 3 3 = 1 ∧ normalizedCostFormula 4 γF 2 3 = 33 / 125 ∧
      normalizedCostFormula 4 γF 1 3 = 2 / 25 ∧ normalizedCostFormula 4 γF 0 3 = 17 / 500 ∧
      normalizedCostFormula 4 γF 3 3 / normalizedCostFormula 4 γF 2 3 = 125 / 33 ∧
      normalizedCostFormula 4 γF 2 3 / normalizedCostFormula 4 γF 1 3 = 33 / 10 ∧
      normalizedCostFormula 4 γF 1 3 / normalizedCostFormula 4 γF 0 3 = 40 / 17) := by
  dsimp only; simp only [costModelGamma_apply, normalizedCostFormula_apply]; norm_num

end CostModel

/-! ### 1D Spectral Variance, Parseval Decomposition, and Hartley Reordering -/

section SpectralVariance1D

private lemma integral_pi_apply' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {f : Ω → ι → ℝ} (hf : ∀ k : ι, Integrable (fun ω ↦ f ω k) μ) (k : ι) :
    (∫ ω, f ω ∂μ) k = ∫ ω, f ω k ∂μ := by
  classical
  rw [show f = fun ω ↦ ∑ j : ι, f ω j • Pi.single j (1 : ℝ) from by
    ext ω i; simp [Finset.sum_apply, Pi.single_apply],
    integral_finsetSum _ fun j _ ↦ (hf j).smul_const _]
  simp [integral_smul_const, Finset.sum_apply, Pi.single_apply]

/-- 1D spectral variance $\nu_k = n_L^{-2} \mathbb{E}[((\mathbf{h}_k^L)^\top
(\hat{\boldsymbol{\mu}}_L - \mathbb{E}[\hat{\boldsymbol{\mu}}_L]))^2]$. -/
noncomputable def spectralVariance1D {Ω : Type*} [MeasurableSpace Ω] {n_L : ℕ}
    (H_L : Matrix (Fin n_L) (Fin n_L) ℝ) (μHat : Ω → Fin n_L → ℝ) (μ : Measure Ω)
    (k : Fin n_L) : ℝ :=
  (n_L : ℝ)⁻¹ ^ 2 * ∫ ω, (H_L.col k ⬝ᵥ (μHat ω - ∫ ω', μHat ω' ∂μ)) ^ 2 ∂μ

lemma spectralVariance1D_def {Ω : Type*} [MeasurableSpace Ω] {n_L : ℕ}
    (H_L : Matrix (Fin n_L) (Fin n_L) ℝ) (μHat : Ω → Fin n_L → ℝ) (μ : Measure Ω)
    (k : Fin n_L) :
    spectralVariance1D H_L μHat μ k =
      (n_L : ℝ)⁻¹ ^ 2 * ∫ ω, (H_L.col k ⬝ᵥ (μHat ω - ∫ ω', μHat ω' ∂μ)) ^ 2 ∂μ := rfl

@[simp, grind =] theorem spectralVariance1D_apply {Ω : Type*} [MeasurableSpace Ω] {n_L : ℕ}
    (H_L : Matrix (Fin n_L) (Fin n_L) ℝ) (μHat : Ω → Fin n_L → ℝ) (μ : Measure Ω)
    (k : Fin n_L) :
    spectralVariance1D H_L μHat μ k =
      (n_L : ℝ)⁻¹ ^ 2 * ∫ ω, (H_L.col k ⬝ᵥ (μHat ω - ∫ ω', μHat ω' ∂μ)) ^ 2 ∂μ := rfl

/-- When the estimator is integrable, `spectralVariance1D` equals
$n_L^{-2}\mathbb{V}[(\mathbf{h}_k^L)^\top \hat{\boldsymbol{\mu}}_L]$. -/
theorem spectralVariance1D_eq_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n_L : ℕ} (H_L : Matrix (Fin n_L) (Fin n_L) ℝ) (μHat : Ω → Fin n_L → ℝ)
    (hInt : ∀ i : Fin n_L, Integrable (fun ω ↦ μHat ω i) μ) (k : Fin n_L) :
    spectralVariance1D H_L μHat μ k =
      (n_L : ℝ)⁻¹ ^ 2 * ProbabilityTheory.variance (fun ω ↦ H_L.col k ⬝ᵥ μHat ω) μ := by
  have hcol_int : Integrable (fun ω ↦ H_L.col k ⬝ᵥ μHat ω) μ := by
    simp only [dotProduct]; exact integrable_finsetSum _ fun i _ ↦ (hInt i).const_mul _
  have hcol_mean : ∫ ω', H_L.col k ⬝ᵥ μHat ω' ∂μ = H_L.col k ⬝ᵥ ∫ ω', μHat ω' ∂μ := by
    simp only [dotProduct]; rw [integral_finsetSum _ fun i _ ↦ (hInt i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_pi_apply' hInt i]
  rw [spectralVariance1D_apply, ProbabilityTheory.variance_eq_integral hcol_int.aemeasurable,
    hcol_mean]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [dotProduct_sub])

/-- Cumulative 1D spectral variance $\nu_k^{\mathrm{cml}} = \sum_{k'=0}^k \nu_{k'}$. -/
def cumulativeSpectralVariance1D {n_L : ℕ} (ν : Fin n_L → ℝ) (k : Fin n_L) : ℝ :=
  ∑ k' ∈ Finset.Iic k, ν k'

lemma cumulativeSpectralVariance1D_def {n_L : ℕ} (ν : Fin n_L → ℝ) (k : Fin n_L) :
    cumulativeSpectralVariance1D ν k = ∑ k' ∈ Finset.Iic k, ν k' := rfl

@[simp, grind =] theorem cumulativeSpectralVariance1D_apply {n_L : ℕ} (ν : Fin n_L → ℝ)
    (k : Fin n_L) : cumulativeSpectralVariance1D ν k = ∑ k' ∈ Finset.Iic k, ν k' := rfl

/-- Parseval identity for 1D spectral variance: for `W_L = uniformGramMatrix n_L` and
`H_L * H_Lᵀ = n_L • 1`, total weighted variance equals
$\mathbb{E}[\|\mathbf{H}_L^\top \mathbf{V}_L^\top (\hat{\boldsymbol{\mu}}_L -
\boldsymbol{\mu}_L)\|_{\mathbf{W}_L}^2] = \sum_{k=0}^{n_L-1} \nu_k = \nu_{n_L-1}^{\mathrm{cml}}$. -/
theorem sum_spectralVariance1D_eq_weightedVariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n_L : ℕ} (hn : 0 < n_L) (H_L : Matrix (Fin n_L) (Fin n_L) ℝ)
    (hH : H_L * H_Lᵀ = (n_L : ℝ) • (1 : Matrix (Fin n_L) (Fin n_L) ℝ))
    (μHat : Ω → Fin n_L → ℝ) (hInt : ∀ i : Fin n_L, Integrable (fun ω ↦ μHat ω i) μ)
    (hSq : ∀ i : Fin n_L, Integrable (fun ω ↦ (μHat ω i - (∫ ω', μHat ω' ∂μ) i) ^ 2) μ) :
    let W_L := uniformGramMatrix n_L
    let V_L := uniformGramFactor n_L
    weightedVecVariance W_L μHat μ =
      (∫ ω, weightedVecNormSq W_L (H_Lᵀ *ᵥ (V_Lᵀ *ᵥ centeredRV μHat μ ω)) ∂μ) ∧
      weightedVecVariance W_L μHat μ = ∑ k : Fin n_L, spectralVariance1D H_L μHat μ k ∧
      cumulativeSpectralVariance1D (spectralVariance1D H_L μHat μ)
        ⟨n_L - 1, Nat.sub_lt hn Nat.one_pos⟩ = weightedVecVariance W_L μHat μ := by
  intro W_L V_L
  have hn0 : (n_L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hHT : H_Lᵀ * H_L = (n_L : ℝ) • (1 : Matrix (Fin n_L) (Fin n_L) ℝ) := by
    have hL : ((n_L : ℝ)⁻¹ • H_Lᵀ) * H_L = 1 := _root_.mul_eq_one_comm.mp (by
      rw [Matrix.mul_smul, hH, smul_smul, inv_mul_cancel₀ hn0, one_smul])
    simpa [Matrix.smul_mul, smul_smul, hn0] using congrArg ((n_L : ℝ) • ·) hL
  have hQ₁ : H_L * W_L * H_Lᵀ = 1 := by
    rw [show W_L = uniformGramMatrix n_L from rfl, uniformGramMatrix_def, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hH, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hQ₂ : H_Lᵀ * W_L * H_L = 1 := by
    rw [show W_L = uniformGramMatrix n_L from rfl, uniformGramMatrix_def, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hHT, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hV : V_L * V_Lᵀ = W_L := uniformGramFactor_mul_transpose n_L
  have hsum_sq (u : Fin n_L → ℝ) :
      ∑ k : Fin n_L, (H_L.col k ⬝ᵥ u) ^ 2 = (n_L : ℝ) * (u ⬝ᵥ u) := by
    simp_rw [show ∀ k : Fin n_L, H_L.col k ⬝ᵥ u = (H_Lᵀ *ᵥ u) k from
        fun k ↦ by simp [dotProduct, Matrix.mulVec], pow_two]
    change (H_Lᵀ *ᵥ u) ⬝ᵥ (H_Lᵀ *ᵥ u) = (n_L : ℝ) * (u ⬝ᵥ u)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hH,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  have hpt (u : Fin n_L → ℝ) :
      weightedVecNormSq W_L u = (n_L : ℝ)⁻¹ ^ 2 * ∑ k : Fin n_L, (H_L.col k ⬝ᵥ u) ^ 2 := by
    simp only [hsum_sq, weightedVecNormSq_apply, W_L, uniformGramMatrix_def, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; field_simp [hn0]
  have hcol_sq_int (k : Fin n_L) :
      Integrable (fun ω ↦ (H_L.col k ⬝ᵥ (μHat ω - ∫ ω', μHat ω' ∂μ)) ^ 2) μ := by
    have hmeas_sq : AEStronglyMeasurable
        (fun ω ↦ (∑ i : Fin n_L, H_L i k * (μHat ω i - (∫ ω', μHat ω' ∂μ) i)) ^ 2) μ :=
      (aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (((hInt i).aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul _)).pow 2
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ (H_L.col k ⬝ᵥ (μHat ω - ∫ ω', μHat ω' ∂μ)) ^ 2) μ := by
      simpa only [dotProduct, Matrix.col_apply, Pi.sub_apply] using hmeas_sq
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hSq i).const_mul
        (∑ i : Fin n_L, (H_L i k) ^ 2)) hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [dotProduct, Matrix.col_apply, Pi.sub_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ H_L i k) (fun i ↦ μHat ω i - (∫ ω', μHat ω' ∂μ) i)
  have heq2 : weightedVecVariance W_L μHat μ = ∑ k : Fin n_L, spectralVariance1D H_L μHat μ k := by
    simp_rw [weightedVecVariance_apply, centeredRV_def, hpt, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ hcol_sq_int k, Finset.mul_sum, spectralVariance1D_apply]
  have hlast : Finset.Iic (⟨n_L - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n_L) = Finset.univ := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
  refine ⟨by
    simp_rw [weightedVecVariance_apply, (weightedVecNormSq_orthog_proj hV hQ₁ hQ₂ _).1], heq2,
    by rw [cumulativeSpectralVariance1D_apply, hlast, heq2]⟩

/-- Frequency-reordering permutation on `Fin (2 * m)` sending `2k` to `k` and `2k+1` to
`2m - k - 1`. -/
def hartleyReorderPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun c :=
    if h : c.val % 2 = 0 then ⟨c.val / 2, by have := c.isLt; omega⟩
    else ⟨2 * m - c.val / 2 - 1, by have := c.isLt; omega⟩
  invFun j :=
    if h : j.val < m then ⟨2 * j.val, by have := j.isLt; omega⟩
    else ⟨2 * (2 * m - 1 - j.val) + 1, by have := j.isLt; omega⟩
  left_inv c := by
    have := c.isLt; ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> omega
  right_inv j := by
    have := j.isLt; ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> omega

/-- Frequency-reordering permutation matrix $\mathbf{\Pi} \in \mathbb{R}^{2m \times 2m}$. -/
def hartleyReorderMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  ((hartleyReorderPerm m)⁻¹).permMatrix ℝ

theorem hartleyReorderMatrix_def (m : ℕ) :
    hartleyReorderMatrix m = ((hartleyReorderPerm m)⁻¹).permMatrix ℝ := rfl

/-- Entrywise evaluation of `hartleyReorderMatrix` on even and odd columns:
$\Pi_{j, 2k} = \delta_{j, k}$ and $\Pi_{j, 2k+1} = \delta_{j, 2m-k-1}$. -/
theorem hartleyReorderMatrix_even_odd (m : ℕ) (j : Fin (2 * m)) {k : ℕ} (hk : k < m) :
    hartleyReorderMatrix m j ⟨2 * k, by omega⟩ = (if j.val = k then 1 else 0) ∧
      hartleyReorderMatrix m j ⟨2 * k + 1, by omega⟩ =
        (if j.val = 2 * m - k - 1 then 1 else 0) := by
  have hcol (c : Fin (2 * m)) :
      hartleyReorderMatrix m j c = if (hartleyReorderPerm m)⁻¹ j = c then 1 else 0 := by
    have h := congrFun (PEquiv.toMatrix_toPEquiv_apply (α := ℝ) ((hartleyReorderPerm m)⁻¹) j) c
    simp only [hartleyReorderMatrix_def, Pi.single_apply, eq_comm] at h ⊢; exact h
  simp only [hcol, show ∀ x : Fin (2 * m),
      ((hartleyReorderPerm m)⁻¹ j = x) ↔ (j = hartleyReorderPerm m x) from
      fun x ↦ by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm],
    show hartleyReorderPerm m ⟨2 * k, by omega⟩ = ⟨k, by omega⟩ by ext; simp [hartleyReorderPerm],
    show hartleyReorderPerm m ⟨2 * k + 1, by omega⟩ = ⟨2 * m - k - 1, by omega⟩ by
      ext; simp [hartleyReorderPerm]; omega, Fin.ext_iff, true_and]

/-- Orthogonality $\mathbf{\Pi}\mathbf{\Pi}^\top = \mathbf{I}$ and
$\mathbf{\Pi}^\top\mathbf{\Pi} = \mathbf{I}$. -/
theorem hartleyReorderMatrix_orthog (m : ℕ) :
    hartleyReorderMatrix m * (hartleyReorderMatrix m)ᵀ = 1 ∧
      (hartleyReorderMatrix m)ᵀ * hartleyReorderMatrix m = 1 := by
  rw [hartleyReorderMatrix_def, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul]; simp

/-- Reordering columns of `Matrix.cellHartleyMatrix (2 * m)` by `hartleyReorderMatrix m` preserves
Hartley orthogonality $\mathbf{H} \mathbf{H}^\top = \mathbf{H}^\top \mathbf{H} = 2m \mathbf{I}$. -/
theorem reorderedHartleyMatrix_mul_transpose (m : ℕ) :
    (Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m) *
        (Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m)ᵀ =
      ((2 * m : ℕ) : ℝ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) ∧
      (Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m)ᵀ *
          (Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m) =
        ((2 * m : ℕ) : ℝ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
  have hPerm := hartleyReorderMatrix_orthog m
  exact ⟨by rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Matrix.cellHartleyMatrix (2 * m)), hPerm.1, Matrix.mul_one,
      Matrix.cellHartleyMatrix_mul_transpose],
    by rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (hartleyReorderMatrix m)ᵀ,
      Matrix.cellHartleyMatrix_transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hPerm.2]⟩

/-- Specialization of `sum_spectralVariance1D_eq_weightedVariance` to the reordered cell-centered
Hartley matrix `Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m`. -/
theorem sum_spectralVariance1D_cellHartley_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (μHat : Ω → Fin (2 * m) → ℝ)
    (hInt : ∀ i : Fin (2 * m), Integrable (fun ω ↦ μHat ω i) μ)
    (hSq : ∀ i : Fin (2 * m), Integrable (fun ω ↦ (μHat ω i - (∫ ω', μHat ω' ∂μ) i) ^ 2) μ) :
    let H_L := Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m
    weightedVecVariance (uniformGramMatrix (2 * m)) μHat μ =
        ∑ k : Fin (2 * m), spectralVariance1D H_L μHat μ k ∧
      cumulativeSpectralVariance1D (spectralVariance1D H_L μHat μ)
        ⟨2 * m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ =
          weightedVecVariance (uniformGramMatrix (2 * m)) μHat μ :=
  (sum_spectralVariance1D_eq_weightedVariance (by omega)
    (Matrix.cellHartleyMatrix (2 * m) * hartleyReorderMatrix m)
    (reorderedHartleyMatrix_mul_transpose m).1 μHat hInt hSq).2

end SpectralVariance1D

end Papers.arxiv_2311_06069
