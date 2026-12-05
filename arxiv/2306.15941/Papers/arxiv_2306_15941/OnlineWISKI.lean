module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raashid Altaf, Pravesh Biyani, "Stochastic
   Trip Planning in High Dimensional Public Transit Network", arXiv:2306.15941v1,
   https://arxiv.org/abs/2306.15941v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.Probability.CDF

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Cdf

/-!
# Online WISKI Gaussian Processes, Kolmogorov–Smirnov Statistic, and Gaussian Standardization

Formalization of Section 4.7 (Online Learning via WISKI) and the Appendix (Kolmogorov–Smirnov
test statistic and Gaussian standardization for relative KL divergence comparison) of Raashid Altaf
and Pravesh Biyani, *Stochastic Trip Planning in High Dimensional Public Transit Network*
(`arXiv:2306.15941`), proved under standard Lean axioms.

## Main declarations

* **Section 4.7 — WISKI GP operators, Woodbury identities & witness**:
  `skiGramMatrix`, `wiskiCapacitance`, `wiskiA`, `wiskiB`, `wiskiBPrime`, `skiGramMatrix_posDef`,
  `wiskiCapacitance_posDef`, `skiGramMatrix_inv_eq`, `wiski_quadForm_eq`, `wiski_det_eq`,
  `wiski_log_det_eq`, `wiski_mll_eq`, `wiski_predictiveMean_eq`, `wiski_predictiveCov_eq`, and
  the concrete non-degenerate $(n=3, m=2, r=2)$ witness `exists_wiski_witness`.
* **Note 3 counterexamples**:
  `exists_wiski_literal_mll_ne`, `exists_wiski_literal_predVar_ne`,
  `exists_wiski_literal_predCov_ne`.
* **Appendix — KS statistic & relative KL standardization**:
  `ksStatistic`, `inv_two_mul_le_ksStatistic`, `ksStatistic_nonneg`, `ksStatistic_pos`,
  `abs_empiricalCdf_sub_le_ksStatistic`, `ksStatistic_eq_sup_empiricalCdf`,
  `ksStatistic_gaussianReal_eq_sup_empiricalCdf`, `hasLaw_standardized_gaussianReal`,
  `klDiv_standardized_gaussianReal_eq_zero`, `klDiv_affine_standardNormal`,
  `klDiv_affine_standardNormal_eq_zero_iff`, `exists_appendix_ks_and_kl_witness`.

## Source correspondence

* `main.tex`, Subsection `Online Learning` (Section 4.7):
  `skiGramMatrix` through `wiski_predictiveCov_eq` and `exists_wiski_witness`.
* `main.tex`, Appendix (`\label{gaussian-exp}`, Statistical Tests):
  `ksStatistic` through `exists_appendix_ks_and_kl_witness`.

## Formalization notes

In Section 4.7 (`Online Learning`) of `main.tex`
(`arXiv:2306.15941`), the printed WISKI equations have algebraic/typographical discrepancies
relative to GP inference with $C = \sigma^2 I_n + W K_{UU} W^\top$:
1. The root decomposition is written $L L^\top \approx W W^\top$ instead of $W^\top W = L L^\top$,
   and $\mathbf{a}, \mathbf{b}'$ omit the transpose on $L^\top$.
2. The MLL formula flips the quadratic sign, omits $\sigma^{-2}$ on
   $\mathbf{y}^\top W K_{UU} W^\top \mathbf{y}$, negates $\log |Q|$, uses $(n - m)\log\sigma^2$
   instead of $n\log\sigma^2$, and omits $-\frac{n}{2}\log(2\pi)$ (`exists_wiski_literal_mll_ne`).
3. The predictive covariance formula adds a spurious $\sigma^2$ factor and uses
   $\mathbf{w}_{x_j^*}^\top$ on both sides (`exists_wiski_literal_predVar_ne`,
   `exists_wiski_literal_predCov_ne`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_15941

/-! ### Section 4.7: Repaired WISKI GP Definitions and Woodbury Identities -/

section WISKI

/-- The SKI noisy Gram matrix $C = \sigma^2 I_n + W K_{UU} W^\top$. -/
noncomputable def skiGramMatrix {n m : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σ ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + W * K_UU * Wᵀ

/-- Definitional unfolding of `skiGramMatrix`. -/
theorem skiGramMatrix_def {n m : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) :
    skiGramMatrix σ W K_UU =
      (σ ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + W * K_UU * Wᵀ := rfl

/-- When `0 < σ` and `K_UU` is positive semidefinite, `skiGramMatrix σ W K_UU` is positive
definite. -/
theorem skiGramMatrix_posDef {n m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (W : Matrix (Fin n) (Fin m) ℝ) {K_UU : Matrix (Fin m) (Fin m) ℝ} (hK : K_UU.PosSemidef) :
    (skiGramMatrix σ W K_UU).PosDef := by
  have hP : ((σ ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  simpa [skiGramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.add_mul_posSemidef_mul_conjTranspose hK W

/-- The WISKI capacitance matrix $Q = I_r + \sigma^{-2} L^\top K_{UU} L$. -/
noncomputable def wiskiCapacitance {m r : ℕ} (σ : ℝ) (K_UU : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 : Matrix (Fin r) (Fin r) ℝ) + (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L)

/-- Definitional unfolding of `wiskiCapacitance`. -/
theorem wiskiCapacitance_def {m r : ℕ} (σ : ℝ) (K_UU : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ) :
    wiskiCapacitance σ K_UU L =
      (1 : Matrix (Fin r) (Fin r) ℝ) + (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L) := rfl

/-- When `0 < σ` and `K_UU` is positive semidefinite, `wiskiCapacitance σ K_UU L` is positive
definite. -/
theorem wiskiCapacitance_posDef {m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {K_UU : Matrix (Fin m) (Fin m) ℝ} (hK : K_UU.PosSemidef) (L : Matrix (Fin m) (Fin r) ℝ) :
    (wiskiCapacitance σ K_UU L).PosDef := by
  have hnonneg : 0 ≤ (σ ^ 2)⁻¹ := (inv_pos.mpr (sq_pos_of_pos hσ)).le
  simpa [wiskiCapacitance_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_conjTranspose] using
    hK.posDef_smul_one_add_smul_mul_conjTranspose zero_lt_one hnonneg Lᵀ

/-- Repaired WISKI vector $\mathbf{a} = \sigma^{-2} L^\top K_{UU} W^\top \mathbf{y}$. -/
noncomputable def wiskiA {n m r : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) (Fin r) ℝ)
    (y : Fin n → ℝ) : Fin r → ℝ :=
  (σ ^ 2)⁻¹ • (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y)))

/-- Definitional unfolding of `wiskiA`. -/
theorem wiskiA_def {n m r : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) (Fin r) ℝ) (y : Fin n → ℝ) :
    wiskiA σ W K_UU L y = (σ ^ 2)⁻¹ • (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) := rfl

/-- Repaired WISKI cache vector $\mathbf{b} = Q^{-1} \mathbf{a}$. -/
noncomputable def wiskiB {n m r : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) (Fin r) ℝ)
    (y : Fin n → ℝ) : Fin r → ℝ :=
  (wiskiCapacitance σ K_UU L)⁻¹ *ᵥ wiskiA σ W K_UU L y

/-- Definitional unfolding of `wiskiB`. -/
theorem wiskiB_def {n m r : ℕ} (σ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (K_UU : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) (Fin r) ℝ) (y : Fin n → ℝ) :
    wiskiB σ W K_UU L y = (wiskiCapacitance σ K_UU L)⁻¹ *ᵥ wiskiA σ W K_UU L y := rfl

/-- Repaired WISKI predictive cache
$\mathbf{b}' = Q^{-1}(\sigma^{-2} L^\top K_{UU}\mathbf{w}_*)$. -/
noncomputable def wiskiBPrime {m r : ℕ} (σ : ℝ) (K_UU : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ) (w_star : Fin m → ℝ) : Fin r → ℝ :=
  (wiskiCapacitance σ K_UU L)⁻¹ *ᵥ ((σ ^ 2)⁻¹ • (Lᵀ *ᵥ (K_UU *ᵥ w_star)))

/-- Definitional unfolding of `wiskiBPrime`. -/
theorem wiskiBPrime_def {m r : ℕ} (σ : ℝ) (K_UU : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin r) ℝ) (w_star : Fin m → ℝ) :
    wiskiBPrime σ K_UU L w_star =
      (wiskiCapacitance σ K_UU L)⁻¹ *ᵥ ((σ ^ 2)⁻¹ • (Lᵀ *ᵥ (K_UU *ᵥ w_star))) := rfl

private theorem smul_one_inv {k : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

open scoped MatrixOrder in
/-- **Exact Woodbury matrix inverse of the SKI Gram matrix** for $\sigma > 0$, positive
semidefinite $K_{UU}$, and $W^\top W = L L^\top$, derived from
`Matrix.PosDef.woodbury_inv_add_div_smul_self_mul_conjTranspose` and
`Matrix.woodbury_inv_add_mul`. -/
theorem skiGramMatrix_inv_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ) :
    (skiGramMatrix σ W K_UU)⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ((σ ^ 2) ^ 2)⁻¹ • (W * K_UU * Wᵀ) +
        ((σ ^ 2) ^ 3)⁻¹ •
          (W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) := by
  set c : ℝ := σ ^ 2
  have hc : 0 < c := sq_pos_of_pos hσ
  set S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt K_UU
  have hS : S * Sᵀ = K_UU := hK.sqrt_mul_transpose_sqrt
  set U : Matrix (Fin n) (Fin m) ℝ := W * S
  have hUU : U * Uᵀ = W * K_UU * Wᵀ := by
    calc U * Uᵀ = W * (S * Sᵀ) * Wᵀ := by simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W * K_UU * Wᵀ := by rw [hS]
  have hP : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hPinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    smul_one_inv hc.ne'
  have hW1 := hP.woodbury_inv_add_div_smul_self_mul_conjTranspose zero_lt_one zero_le_one U
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one, one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hUU] at hW1
  rw [← skiGramMatrix_def, hPinv] at hW1
  have hUtU : Uᵀ * U = (Sᵀ * L) * (Lᵀ * S) := by
    calc Uᵀ * U = Sᵀ * (Wᵀ * W) * S := by simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Sᵀ * (L * Lᵀ) * S := by rw [hL]
      _ = (Sᵀ * L) * (Lᵀ * S) := by simp only [Matrix.mul_assoc]
  have hInner : (1 : Matrix (Fin m) (Fin m) ℝ) + Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * U =
      (1 : Matrix (Fin m) (Fin m) ℝ) + (c⁻¹ • (Sᵀ * L)) * (Lᵀ * S) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUtU, Matrix.smul_mul]
  have hCap_eq : (1 : Matrix (Fin r) (Fin r) ℝ) + (Lᵀ * S) * (c⁻¹ • (Sᵀ * L)) =
      wiskiCapacitance σ K_UU L := by
    rw [Matrix.mul_smul, wiskiCapacitance_def]
    congr 2
    calc (Lᵀ * S) * (Sᵀ * L) = Lᵀ * (S * Sᵀ) * L := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * K_UU * L := by rw [hS]
  have hCap_unit : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) +
      (Lᵀ * S) * (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (c⁻¹ • (Sᵀ * L))) := by
    rw [inv_one, Matrix.mul_one, hCap_eq]
    exact (wiskiCapacitance_posDef hσ hK L).isUnit
  have hPush : ((1 : Matrix (Fin m) (Fin m) ℝ) + (c⁻¹ • (Sᵀ * L)) * (Lᵀ * S))⁻¹ =
      (1 : Matrix (Fin m) (Fin m) ℝ) -
        c⁻¹ • (Sᵀ * L) * (wiskiCapacitance σ K_UU L)⁻¹ * (Lᵀ * S) := by
    have h := Matrix.woodbury_inv_add_mul (A₁ := (1 : Matrix (Fin m) (Fin m) ℝ))
      (A₂ := c⁻¹ • (Sᵀ * L)) (A₄ := Lᵀ * S) isUnit_one hCap_unit
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one, hCap_eq] using h
  have hMid : U * ((1 : Matrix (Fin m) (Fin m) ℝ) +
      Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * U)⁻¹ * Uᵀ =
      W * K_UU * Wᵀ -
        c⁻¹ • (W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) := by
    rw [hInner, hPush, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    congr 1
    simp only [U, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    congr 1
    calc W * (S * (Sᵀ * (L * ((wiskiCapacitance σ K_UU L)⁻¹ * (Lᵀ * (S * (Sᵀ * Wᵀ)))))))
        = W * ((S * Sᵀ) * (L * ((wiskiCapacitance σ K_UU L)⁻¹ * (Lᵀ * ((S * Sᵀ) * Wᵀ))))) := by
          simp only [Matrix.mul_assoc]
      _ = W * (K_UU * (L * ((wiskiCapacitance σ K_UU L)⁻¹ * (Lᵀ * (K_UU * Wᵀ))))) := by
          rw [hS]
  have hOuter : c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) * U *
      ((1 : Matrix (Fin m) (Fin m) ℝ) +
        Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * U)⁻¹ *
      Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (c ^ 2)⁻¹ • (W * K_UU * Wᵀ) -
        (c ^ 3)⁻¹ • (W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) := by
    calc c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) * U *
          ((1 : Matrix (Fin m) (Fin m) ℝ) +
            Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * U)⁻¹ *
          Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
        = (c⁻¹ * c⁻¹) • (U * ((1 : Matrix (Fin m) (Fin m) ℝ) +
            Uᵀ * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * U)⁻¹ * Uᵀ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
            Matrix.mul_assoc]
      _ = (c ^ 2)⁻¹ • (W * K_UU * Wᵀ -
            c⁻¹ • (W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ)) := by
          rw [hMid, sq, mul_inv]
      _ = (c ^ 2)⁻¹ • (W * K_UU * Wᵀ) -
            (c ^ 3)⁻¹ • (W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) := by
          rw [smul_sub, smul_smul, show (c ^ 2)⁻¹ * c⁻¹ = (c ^ 3)⁻¹ by ring]
  rw [hW1, hOuter]
  abel

private theorem wiski_quad_symm_aux {n m r : ℕ} {σ : ℝ}
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (y : Fin n → ℝ) :
    y ⬝ᵥ ((W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) *ᵥ y) =
      (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) ⬝ᵥ
        ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y)))) := by
  have hKsym : K_UUᵀ = K_UU := hK.isHermitian.eq
  calc y ⬝ᵥ ((W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) *ᵥ y)
      = y ⬝ᵥ (W *ᵥ (K_UU *ᵥ (L *ᵥ ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ
          (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))))))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (Wᵀ *ᵥ y) ⬝ᵥ (K_UU *ᵥ (L *ᵥ ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ
          (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y)))))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (K_UU *ᵥ (Wᵀ *ᵥ y)) ⬝ᵥ (L *ᵥ ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ
          (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKsym]
    _ = (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) ⬝ᵥ
          ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y)))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Repaired WISKI quadratic form identity**:
$\mathbf{y}^\top C^{-1} \mathbf{y} = \sigma^{-2}\mathbf{y}^\top\mathbf{y}
 - \sigma^{-4}(W^\top\mathbf{y})^\top K_{UU}(W^\top\mathbf{y})
 + \sigma^{-2}\mathbf{a}^\top \mathbf{b}$. -/
theorem wiski_quadForm_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ)
    (y : Fin n → ℝ) :
    y ⬝ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ y) =
      (σ ^ 2)⁻¹ * (y ⬝ᵥ y) -
        ((σ ^ 2) ^ 2)⁻¹ * ((Wᵀ *ᵥ y) ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) +
        (σ ^ 2)⁻¹ * (wiskiA σ W K_UU L y ⬝ᵥ wiskiB σ W K_UU L y) := by
  rw [skiGramMatrix_inv_eq hσ hK hL, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hmid : y ⬝ᵥ ((W * K_UU * Wᵀ) *ᵥ y) = (Wᵀ *ᵥ y) ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hlast : (σ ^ 2)⁻¹ * (wiskiA σ W K_UU L y ⬝ᵥ wiskiB σ W K_UU L y) =
      ((σ ^ 2) ^ 3)⁻¹ *
        (y ⬝ᵥ ((W * K_UU * L * (wiskiCapacitance σ K_UU L)⁻¹ * Lᵀ * K_UU * Wᵀ) *ᵥ y)) := by
    rw [wiski_quad_symm_aux hK y, wiskiB_def, wiskiA_def, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hmid, ← hlast]

/-- **Repaired WISKI determinant identity**: $|C| = (\sigma^2)^n |Q|$. -/
theorem wiski_det_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} (K_UU : Matrix (Fin m) (Fin m) ℝ)
    {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ) :
    (skiGramMatrix σ W K_UU).det = (σ ^ 2) ^ n * (wiskiCapacitance σ K_UU L).det := by
  have hc : (σ ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hfac : skiGramMatrix σ W K_UU =
      (σ ^ 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + W * ((σ ^ 2)⁻¹ • (K_UU * Wᵀ))) := by
    rw [skiGramMatrix_def, smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul, Matrix.mul_assoc]
  rw [hfac, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [Matrix.det_one_add_mul_comm W ((σ ^ 2)⁻¹ • (K_UU * Wᵀ)),
    Matrix.smul_mul, Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul,
    Matrix.det_one_add_mul_comm ((σ ^ 2)⁻¹ • (K_UU * L)) Lᵀ,
    Matrix.mul_smul, ← Matrix.mul_assoc, wiskiCapacitance_def]

/-- **Repaired WISKI log-determinant identity**: $\log |C| = n \log(\sigma^2) + \log |Q|$. -/
theorem wiski_log_det_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ) :
    Real.log (skiGramMatrix σ W K_UU).det =
      (n : ℝ) * Real.log (σ ^ 2) + Real.log (wiskiCapacitance σ K_UU L).det := by
  have hc_pos : 0 < (σ ^ 2) ^ n := pow_pos (sq_pos_of_pos hσ) n
  have hQ_pos : 0 < (wiskiCapacitance σ K_UU L).det := (wiskiCapacitance_posDef hσ hK L).det_pos
  rw [wiski_det_eq hσ K_UU hL, Real.log_mul hc_pos.ne' hQ_pos.ne', Real.log_pow]

/-- **Repaired WISKI marginal log-likelihood identity**:
$-\frac{1}{2}(\mathbf{y}^\top C^{-1} \mathbf{y} + \log |C| + n\log(2\pi))$ expressed via
`wiskiA`, `wiskiB`, and `wiskiCapacitance`. -/
theorem wiski_mll_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ)
    (y : Fin n → ℝ) :
    -(1 / 2 : ℝ) *
        (y ⬝ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ y) +
          Real.log (skiGramMatrix σ W K_UU).det +
          (n : ℝ) * Real.log (2 * Real.pi)) =
      -(1 / 2 : ℝ) *
        ((σ ^ 2)⁻¹ * (y ⬝ᵥ y) -
          ((σ ^ 2) ^ 2)⁻¹ * ((Wᵀ *ᵥ y) ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) +
          (σ ^ 2)⁻¹ * (wiskiA σ W K_UU L y ⬝ᵥ wiskiB σ W K_UU L y) +
          ((n : ℝ) * Real.log (σ ^ 2) + Real.log (wiskiCapacitance σ K_UU L).det) +
          (n : ℝ) * Real.log (2 * Real.pi)) := by
  rw [wiski_quadForm_eq hσ hK hL y, wiski_log_det_eq hσ hK hL]

private theorem wiski_cap_sub_mulVec {m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {K_UU : Matrix (Fin m) (Fin m) ℝ} (hK : K_UU.PosSemidef)
    (L : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) :
    ((σ ^ 2)⁻¹ • (Lᵀ * K_UU * L)) *ᵥ ((wiskiCapacitance σ K_UU L)⁻¹ *ᵥ v) =
      v - (wiskiCapacitance σ K_UU L)⁻¹ *ᵥ v := by
  set Q := wiskiCapacitance σ K_UU L
  have hQ_pos : Q.PosDef := wiskiCapacitance_posDef hσ hK L
  have hQ_mul : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_pos.isUnit)
  have h1 : (Q - 1) * Q⁻¹ = 1 - Q⁻¹ := by rw [Matrix.sub_mul, hQ_mul, Matrix.one_mul]
  have hQ1 : Q - 1 = (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L) := by
    change (1 : Matrix (Fin r) (Fin r) ℝ) + (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L) - 1 = _
    rw [add_sub_cancel_left]
  rw [← hQ1, Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.one_mulVec]

private theorem wiski_transpose_mulVec_inv {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ)
    (y : Fin n → ℝ) :
    Wᵀ *ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ y) =
      (σ ^ 2)⁻¹ • (Wᵀ *ᵥ y - L *ᵥ wiskiB σ W K_UU L y) := by
  set Q := wiskiCapacitance σ K_UU L
  rw [skiGramMatrix_inv_eq hσ hK hL, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub]
  have h1 : Wᵀ *ᵥ (((σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y) = (σ ^ 2)⁻¹ • (Wᵀ *ᵥ y) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  have h2 : Wᵀ *ᵥ ((((σ ^ 2) ^ 2)⁻¹ • (W * K_UU * Wᵀ)) *ᵥ y) =
      (σ ^ 2)⁻¹ • (L *ᵥ wiskiA σ W K_UU L y) := by
    have hmat : Wᵀ * (W * K_UU * Wᵀ) = L * (Lᵀ * K_UU * Wᵀ) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᵀ W, hL, Matrix.mul_assoc]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmat]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [wiskiA_def, Matrix.mulVec_smul, smul_smul, sq, mul_inv]
  have h3 : Wᵀ *ᵥ ((((σ ^ 2) ^ 3)⁻¹ • (W * K_UU * L * Q⁻¹ * Lᵀ * K_UU * Wᵀ)) *ᵥ y) =
      (σ ^ 2)⁻¹ • (L *ᵥ (wiskiA σ W K_UU L y - wiskiB σ W K_UU L y)) := by
    have hmat : Wᵀ * (W * K_UU * L * Q⁻¹ * Lᵀ * K_UU * Wᵀ) =
        L * (Lᵀ * K_UU * L * Q⁻¹ * Lᵀ * K_UU * Wᵀ) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᵀ W, hL, Matrix.mul_assoc]
    have hpow : ((σ ^ 2) ^ 3)⁻¹ = (σ ^ 2)⁻¹ * ((σ ^ 2)⁻¹ * (σ ^ 2)⁻¹) := by ring
    have hLKL : ∀ u, Lᵀ *ᵥ (K_UU *ᵥ (L *ᵥ u)) = (Lᵀ * K_UU * L) *ᵥ u := fun u ↦ by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmat, hpow,
      ← smul_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hLKL, ← smul_smul, ← Matrix.mulVec_smul (Lᵀ * K_UU * L),
      ← Matrix.mulVec_smul Q⁻¹, ← Matrix.smul_mulVec]
    have hA : (σ ^ 2)⁻¹ • (Lᵀ *ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) = wiskiA σ W K_UU L y := rfl
    rw [hA, wiski_cap_sub_mulVec hσ hK L, wiskiB_def]
  rw [h1, h2, h3, Matrix.mulVec_sub, smul_sub, smul_sub]
  abel

/-- **Repaired WISKI predictive mean identity**:
$\mathbf{w}_*^\top K_{UU} W^\top C^{-1} \mathbf{y} =
 \mathbf{w}_*^\top (\sigma^{-2} K_{UU} (W^\top \mathbf{y} - L \mathbf{b}))$. -/
theorem wiski_predictiveMean_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ)
    (y : Fin n → ℝ) (w_star : Fin m → ℝ) :
    w_star ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ y))) =
      w_star ⬝ᵥ ((σ ^ 2)⁻¹ • (K_UU *ᵥ (Wᵀ *ᵥ y - L *ᵥ wiskiB σ W K_UU L y))) := by
  rw [wiski_transpose_mulVec_inv hσ hK hL y, Matrix.mulVec_smul]

/-- **Repaired WISKI predictive covariance identity** (without any spurious leading $\sigma^2$
factor and with distinct test vectors $\mathbf{w}_i, \mathbf{w}_j$):
$\mathbf{w}_i^\top K_{UU} \mathbf{w}_j -
 \mathbf{w}_i^\top K_{UU} W^\top C^{-1} W K_{UU} \mathbf{w}_j =
 \mathbf{w}_i^\top K_{UU} (\mathbf{w}_j - L \mathbf{b}'(\mathbf{w}_j))$. -/
theorem wiski_predictiveCov_eq {n m r : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {W : Matrix (Fin n) (Fin m) ℝ} {K_UU : Matrix (Fin m) (Fin m) ℝ}
    (hK : K_UU.PosSemidef) {L : Matrix (Fin m) (Fin r) ℝ} (hL : Wᵀ * W = L * Lᵀ)
    (w_i w_j : Fin m → ℝ) :
    w_i ⬝ᵥ (K_UU *ᵥ w_j) -
        w_i ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ (W *ᵥ (K_UU *ᵥ w_j))))) =
      w_i ⬝ᵥ (K_UU *ᵥ (w_j - L *ᵥ wiskiBPrime σ K_UU L w_j)) := by
  set z : Fin m → ℝ := K_UU *ᵥ w_j
  set Q := wiskiCapacitance σ K_UU L
  have hQ_pos : Q.PosDef := wiskiCapacitance_posDef hσ hK L
  have hQ_mul : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_pos.isUnit)
  have hQ_sub : Q⁻¹ *ᵥ (((σ ^ 2)⁻¹ • (Lᵀ * K_UU * L)) *ᵥ (Lᵀ *ᵥ z)) =
      Lᵀ *ᵥ z - Q⁻¹ *ᵥ (Lᵀ *ᵥ z) := by
    have h1 : Q⁻¹ * (Q - 1) = 1 - Q⁻¹ := by rw [Matrix.mul_sub, hQ_mul, Matrix.mul_one]
    have hQ1 : Q - 1 = (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L) := by
      change (1 : Matrix (Fin r) (Fin r) ℝ) + (σ ^ 2)⁻¹ • (Lᵀ * K_UU * L) - 1 = _
      rw [add_sub_cancel_left]
    rw [← hQ1, Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hinner : Wᵀ *ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ (W *ᵥ z)) =
      L *ᵥ wiskiBPrime σ K_UU L w_j := by
    rw [wiski_transpose_mulVec_inv hσ hK hL (W *ᵥ z)]
    have hWtWz : Wᵀ *ᵥ (W *ᵥ z) = L *ᵥ (Lᵀ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec]
    have hbWz : wiskiB σ W K_UU L (W *ᵥ z) = Lᵀ *ᵥ z - Q⁻¹ *ᵥ (Lᵀ *ᵥ z) := by
      rw [wiskiB_def, wiskiA_def, hWtWz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.smul_mulVec]
      exact hQ_sub
    rw [hWtWz, hbWz, Matrix.mulVec_sub, sub_sub_cancel, ← Matrix.mulVec_smul L,
      ← Matrix.mulVec_smul Q⁻¹, wiskiBPrime_def]
  rw [hinner, Matrix.mulVec_sub, dotProduct_sub]

end WISKI

/-! ### Non-degenerate (3 × 2 × 2) WISKI Witness and Erratum 3 Counterexamples -/

section WitnessesAndErrata

/-- **Concrete non-degenerate `(n=3, m=2, r=2)` WISKI witness** instantiating all hypotheses
($0 < \sigma$, $K_{UU} \succ 0$, $W^\top W = L L^\top$) and verifying the Woodbury identities and
exact determinant evaluation $|C| = 2924 = 4^3 \cdot (731 / 16) = (\sigma^2)^3 |Q|$. -/
theorem exists_wiski_witness :
    ∃ (σ : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) (K_UU : Matrix (Fin 2) (Fin 2) ℝ)
      (L : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 3 → ℝ) (w_i w_j : Fin 2 → ℝ),
      0 < σ ∧ K_UU.PosDef ∧ Wᵀ * W = L * Lᵀ ∧
        (skiGramMatrix σ W K_UU).PosDef ∧
        (wiskiCapacitance σ K_UU L).PosDef ∧
        (wiskiCapacitance σ K_UU L).det = 731 / 16 ∧
        (skiGramMatrix σ W K_UU).det = 2924 ∧
        y ⬝ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ y) =
          (σ ^ 2)⁻¹ * (y ⬝ᵥ y) -
            ((σ ^ 2) ^ 2)⁻¹ * ((Wᵀ *ᵥ y) ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ y))) +
            (σ ^ 2)⁻¹ * (wiskiA σ W K_UU L y ⬝ᵥ wiskiB σ W K_UU L y) ∧
        w_i ⬝ᵥ (K_UU *ᵥ w_j) -
            w_i ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ ((skiGramMatrix σ W K_UU)⁻¹ *ᵥ (W *ᵥ (K_UU *ᵥ w_j))))) =
          w_i ⬝ᵥ (K_UU *ᵥ (w_j - L *ᵥ wiskiBPrime σ K_UU L w_j)) := by
  let σ : ℝ := 2
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![4, 6], ![1, 2]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 3], ![5, 4]]
  let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let K_UU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let y : Fin 3 → ℝ := ![1, 0, -1]; let w_i : Fin 2 → ℝ := ![1, 0]; let w_j : Fin 2 → ℝ := ![0, 1]
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hK : K_UU.PosDef := by
    rw [show K_UU = (1 : Matrix (Fin 2) (Fin 2) ℝ) + Vᵀ * V from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K_UU, V, Matrix.mul_apply] <;> norm_num]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self V)
  have hL : Wᵀ * W = L * Lᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, L, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hQ_det : (wiskiCapacitance σ K_UU L).det = 731 / 16 := by
    have hQ : wiskiCapacitance σ K_UU L = Matrix.of ![![51 / 2, 85 / 4], ![85 / 4, 39 / 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [wiskiCapacitance_def, σ, K_UU, L, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hQ, Matrix.det_fin_two]; norm_num
  have hC_det : (skiGramMatrix σ W K_UU).det = 2924 := by
    rw [wiski_det_eq hσ K_UU hL, hQ_det]; norm_num [σ]
  exact ⟨σ, W, K_UU, L, y, w_i, w_j, hσ, hK, hL,
    skiGramMatrix_posDef hσ W hK.posSemidef, wiskiCapacitance_posDef hσ hK.posSemidef L,
    hQ_det, hC_det, wiski_quadForm_eq hσ hK.posSemidef hL y,
    wiski_predictiveCov_eq hσ hK.posSemidef hL w_i w_j⟩

private noncomputable def erratumW : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private noncomputable def erratumI : Matrix (Fin 1) (Fin 1) ℝ := 1

private theorem erratum3_setup {σ : ℝ} (hσ : 0 < σ) :
    erratumI.PosDef ∧ erratumWᵀ * erratumW = erratumI * erratumIᵀ ∧
      (wiskiCapacitance σ erratumI erratumI)⁻¹ = (1 + (σ ^ 2)⁻¹)⁻¹ • erratumI ∧
      (wiskiCapacitance σ erratumI erratumI).det = 1 + (σ ^ 2)⁻¹ ∧
      (skiGramMatrix σ erratumW erratumI)⁻¹ =
        Matrix.of ![![(σ ^ 2 + 1)⁻¹, 0], ![0, (σ ^ 2)⁻¹]] ∧
      (skiGramMatrix σ erratumW erratumI).det = (σ ^ 2 + 1) * σ ^ 2 := by
  have hQ_pos : 1 + (σ ^ 2)⁻¹ ≠ 0 := by positivity
  have hC0_pos : σ ^ 2 + 1 ≠ 0 := by positivity
  have hC1_pos : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hQ : wiskiCapacitance σ erratumI erratumI = (1 + (σ ^ 2)⁻¹) • erratumI := by
    ext i j; fin_cases i; fin_cases j; simp [wiskiCapacitance_def, erratumI]
  have hC : skiGramMatrix σ erratumW erratumI = Matrix.of ![![σ ^ 2 + 1, 0], ![0, σ ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [skiGramMatrix_def, erratumW, erratumI, Matrix.vecHead, Function.swap]
  refine ⟨Matrix.PosDef.one, ?_, by rw [hQ]; exact smul_one_inv hQ_pos, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [erratumW, erratumI, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  · rw [hQ, Matrix.det_smul, Fintype.card_fin, erratumI, Matrix.det_one, pow_one, mul_one]
  · rw [hC]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hC0_pos, hC1_pos]
  · rw [hC, Matrix.det_fin_two]; simp

/-- **WISKI marginal log-likelihood discrepancy counterexample**: concrete $(n=2, m=1, r=1)$
positive-definite instance showing that the unscaled alternative MLL expression `literalMLL`
(with flipped quadratic sign, omitted $\sigma^{-2}$ scaling on $W K_{UU} W^\top$, negated
$\log |Q|$, and $(n - m)\log(\sigma^2)$) differs strictly from the exact Gaussian MLL (both with
and without the $-\frac{n}{2}\log(2\pi)$ normalization). -/
theorem exists_wiski_literal_mll_ne :
    ∃ (σ : ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ) (K_UU : Matrix (Fin 1) (Fin 1) ℝ)
      (L : Matrix (Fin 1) (Fin 1) ℝ) (y : Fin 2 → ℝ),
      0 < σ ∧ K_UU.PosDef ∧ Wᵀ * W = L * Lᵀ ∧
        let C := skiGramMatrix σ W K_UU
        let Q := wiskiCapacitance σ K_UU L
        let a := L *ᵥ ((σ ^ 2)⁻¹ • (K_UU *ᵥ (Wᵀ *ᵥ y)))
        let literalMLL :=
          (1 / (2 * σ ^ 2)) *
              (y ⬝ᵥ y - y ⬝ᵥ ((W * K_UU * Wᵀ) *ᵥ y) + a ⬝ᵥ (Q⁻¹ *ᵥ a)) -
            (1 / 2) * (-Real.log Q.det + ((2 : ℝ) - (1 : ℝ)) * Real.log (σ ^ 2))
        let exactMLL :=
          -(1 / 2 : ℝ) *
            (y ⬝ᵥ (C⁻¹ *ᵥ y) + Real.log C.det + (2 : ℝ) * Real.log (2 * Real.pi))
        let exactMLLUnnorm := -(1 / 2 : ℝ) * (y ⬝ᵥ (C⁻¹ *ᵥ y) + Real.log C.det)
        literalMLL ≠ exactMLL ∧ literalMLL ≠ exactMLLUnnorm := by
  let σ : ℝ := 2; let y : Fin 2 → ℝ := ![1, 0]
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  obtain ⟨hK, hL, hQinv, hQdet, hCinv, hCdet⟩ := erratum3_setup hσ
  have hquad : y ⬝ᵥ ((skiGramMatrix σ erratumW erratumI)⁻¹ *ᵥ y) = 1 / 5 := by
    rw [hCinv]; simp [σ, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hyy : y ⬝ᵥ y = 1 := by simp [y, dotProduct, Fin.sum_univ_two]
  have hyW : y ⬝ᵥ ((erratumW * erratumI * erratumWᵀ) *ᵥ y) = 1 := by
    simp [y, erratumW, erratumI, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  let a0 := erratumI *ᵥ ((σ ^ 2)⁻¹ • (erratumI *ᵥ (erratumWᵀ *ᵥ y)))
  have ha : a0 = ![1 / 4] := by
    ext i; fin_cases i
    simp [a0, σ, erratumW, erratumI, y, Matrix.one_mulVec]; norm_num
  have haQa : a0 ⬝ᵥ ((wiskiCapacitance σ erratumI erratumI)⁻¹ *ᵥ a0) = 1 / 20 := by
    rw [ha, hQinv]; simp [σ, erratumI, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
  have hQdet' : (wiskiCapacitance σ erratumI erratumI).det = 5 / 4 := by rw [hQdet]; norm_num [σ]
  have hCdet' : (skiGramMatrix σ erratumW erratumI).det = 20 := by rw [hCdet]; norm_num [σ]
  have hlog254 : (0 : ℝ) < Real.log (25 / 4) := Real.log_pos (by norm_num)
  have hlog2pi : (0 : ℝ) < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  have hlog_rel : Real.log 20 + Real.log (5 / 4) - Real.log 4 = Real.log (25 / 4) := by
    rw [show (20 : ℝ) = 4 * 5 by norm_num, show (25 / 4 : ℝ) = 5 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]; ring
  refine ⟨σ, erratumW, erratumI, erratumI, y, hσ, hK, hL, ?_, ?_⟩
  · rw [hyy, hyW, show erratumI *ᵥ ((σ ^ 2)⁻¹ •
      (erratumI *ᵥ (erratumWᵀ *ᵥ y))) = a0 from rfl, haQa, hQdet', hquad, hCdet']
    intro heq; rw [show σ ^ 2 = 4 by norm_num [σ]] at heq; linarith [hlog_rel]
  · rw [hyy, hyW, show erratumI *ᵥ ((σ ^ 2)⁻¹ •
      (erratumI *ᵥ (erratumWᵀ *ᵥ y))) = a0 from rfl, haQa, hQdet', hquad, hCdet']
    intro heq; rw [show σ ^ 2 = 4 by norm_num [σ]] at heq; linarith [hlog_rel]

/-- **WISKI diagonal predictive covariance counterexample**: concrete $(n=2, m=1, r=1)$
positive-definite instance (witnessed by $\sigma = 2$, $\mathbf{w}_i = \mathbf{w}_j = (1)$)
showing that the $\sigma^2$-scaled expression `literalPredCov` (evaluating to $16/5$) differs
from the exact GP predictive variance `exactPredCov` (evaluating to $4/5$). -/
theorem exists_wiski_literal_predVar_ne :
    ∃ (σ : ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ) (K_UU : Matrix (Fin 1) (Fin 1) ℝ)
      (L : Matrix (Fin 1) (Fin 1) ℝ) (w_i w_j : Fin 1 → ℝ),
      0 < σ ∧ K_UU.PosDef ∧ Wᵀ * W = L * Lᵀ ∧
        let C := skiGramMatrix σ W K_UU
        let Q := wiskiCapacitance σ K_UU L
        let b' := Q⁻¹ *ᵥ (L *ᵥ ((σ ^ 2)⁻¹ • (K_UU *ᵥ w_j)))
        let literalPredCov := σ ^ 2 * (w_j ⬝ᵥ (K_UU *ᵥ (w_j - L *ᵥ b')))
        let exactPredCov :=
          w_i ⬝ᵥ (K_UU *ᵥ w_j) -
            w_i ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ (C⁻¹ *ᵥ (W *ᵥ (K_UU *ᵥ w_j)))))
        literalPredCov ≠ exactPredCov := by
  let σ : ℝ := 2; have hσ : (0 : ℝ) < σ := by norm_num [σ]
  obtain ⟨hK, hL, hQinv, _, hCinv, _⟩ := erratum3_setup hσ
  refine ⟨σ, erratumW, erratumI, erratumI, ![1], ![1], hσ, hK, hL, ?_⟩
  dsimp only; rw [hQinv, hCinv]
  simp [σ, erratumW, erratumI, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]; norm_num

/-- **WISKI off-diagonal predictive covariance counterexample**: concrete $(n=2, m=1, r=1)$
positive-definite instance (witnessed even at $\sigma = 1$ with $\mathbf{w}_i = (2)$ and
$\mathbf{w}_j = (1)$) showing that repeating $\mathbf{w}_j$ on both sides in `literalPredCov`
yields $1/2 \neq 1$ relative to the exact GP predictive covariance `exactPredCov`. -/
theorem exists_wiski_literal_predCov_ne :
    ∃ (σ : ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ) (K_UU : Matrix (Fin 1) (Fin 1) ℝ)
      (L : Matrix (Fin 1) (Fin 1) ℝ) (w_i w_j : Fin 1 → ℝ),
      0 < σ ∧ K_UU.PosDef ∧ Wᵀ * W = L * Lᵀ ∧
        let C := skiGramMatrix σ W K_UU
        let Q := wiskiCapacitance σ K_UU L
        let b' := Q⁻¹ *ᵥ (L *ᵥ ((σ ^ 2)⁻¹ • (K_UU *ᵥ w_j)))
        let literalPredCov := σ ^ 2 * (w_j ⬝ᵥ (K_UU *ᵥ (w_j - L *ᵥ b')))
        let exactPredCov :=
          w_i ⬝ᵥ (K_UU *ᵥ w_j) -
            w_i ⬝ᵥ (K_UU *ᵥ (Wᵀ *ᵥ (C⁻¹ *ᵥ (W *ᵥ (K_UU *ᵥ w_j)))))
        literalPredCov ≠ exactPredCov := by
  let σ : ℝ := 1; have hσ : (0 : ℝ) < σ := by norm_num [σ]
  obtain ⟨hK, hL, hQinv, _, hCinv, _⟩ := erratum3_setup hσ
  refine ⟨σ, erratumW, erratumI, erratumI, ![2], ![1], hσ, hK, hL, ?_⟩
  dsimp only; rw [hQinv, hCinv]
  simp [σ, erratumW, erratumI, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]; norm_num

end WitnessesAndErrata

/-! ### Appendix: Kolmogorov–Smirnov Statistic and Standardized Gaussian KL Divergence -/

section AppendixKS

/-- The one-sample Kolmogorov–Smirnov test statistic against a reference CDF $F$ for an ordered
sample vector $Y : \mathrm{Fin}\,N \to \mathbb{R}$, returning `0` when $N = 0$. -/
noncomputable def ksStatistic {N : ℕ} (F : ℝ → ℝ) (Y : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
      max (F (Y i) - (i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ) - F (Y i))
  else 0

/-- Definitional unfolding of `ksStatistic`. -/
theorem ksStatistic_def {N : ℕ} (F : ℝ → ℝ) (Y : Fin N → ℝ) :
    ksStatistic F Y =
      if h : 0 < N then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
          max (F (Y i) - (i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ) - F (Y i))
      else 0 := rfl

/-- On an empty sample ($N = 0$), `ksStatistic` vanishes. -/
@[simp, grind =]
theorem ksStatistic_zero (F : ℝ → ℝ) (Y : Fin 0 → ℝ) : ksStatistic F Y = 0 := by
  simp [ksStatistic_def]

/-- Lower bound from each left-tail term $F(Y_i) - i / N \le \mathrm{ksStatistic}\,F\,Y$. -/
theorem le_ksStatistic_left {N : ℕ} (F : ℝ → ℝ) (Y : Fin N → ℝ) (i : Fin N) :
    F (Y i) - (i : ℝ) / (N : ℝ) ≤ ksStatistic F Y := by
  have hN : 0 < N := i.pos; rw [ksStatistic_def]; split_ifs
  exact le_trans (le_max_left _ _) (Finset.le_sup' (fun j : Fin N ↦
    max (F (Y j) - (j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ) - F (Y j))) (Finset.mem_univ i))

/-- Lower bound from each right-tail term $(i + 1) / N - F(Y_i) \le \mathrm{ksStatistic}\,F\,Y$. -/
theorem le_ksStatistic_right {N : ℕ} (F : ℝ → ℝ) (Y : Fin N → ℝ) (i : Fin N) :
    ((i : ℝ) + 1) / (N : ℝ) - F (Y i) ≤ ksStatistic F Y := by
  have hN : 0 < N := i.pos; rw [ksStatistic_def]; split_ifs
  exact le_trans (le_max_right _ _) (Finset.le_sup' (fun j : Fin N ↦
    max (F (Y j) - (j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ) - F (Y j))) (Finset.mem_univ i))

/-- Universal lower bound $1 / (2N) \le \mathrm{ksStatistic}\,F\,Y$ for $0 < N$. -/
theorem inv_two_mul_le_ksStatistic {N : ℕ} (hN : 0 < N) (F : ℝ → ℝ) (Y : Fin N → ℝ) :
    1 / (2 * (N : ℝ)) ≤ ksStatistic F Y := by
  let i₀ : Fin N := ⟨0, hN⟩
  have h1 := le_ksStatistic_left F Y i₀; have h2 := le_ksStatistic_right F Y i₀
  simp only [Nat.cast_zero, zero_div, sub_zero, zero_add, i₀] at h1 h2
  linarith [show (1 / (2 * (N : ℝ)) : ℝ) = (1 / (N : ℝ)) / 2 by ring]

/-- Unconditional nonnegativity of `ksStatistic` for all $N : \mathbb{N}$. -/
theorem ksStatistic_nonneg {N : ℕ} (F : ℝ → ℝ) (Y : Fin N → ℝ) : 0 ≤ ksStatistic F Y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact le_trans (by positivity) (inv_two_mul_le_ksStatistic hN F Y)

/-- Strict positivity of `ksStatistic` whenever $0 < N$. -/
theorem ksStatistic_pos {N : ℕ} (hN : 0 < N) (F : ℝ → ℝ) (Y : Fin N → ℝ) : 0 < ksStatistic F Y :=
  lt_of_lt_of_le (by positivity) (inv_two_mul_le_ksStatistic hN F Y)

private theorem empiricalCdf_strictMono_eq_div {N : ℕ} {Y : Fin N → ℝ} (hY : StrictMono Y)
    (i : Fin N) {t : ℝ} (hit : Y i ≤ t) (hti : ∀ j : Fin N, i < j → t < Y j) :
    Statistics.empiricalCdf Finset.univ Y t = ((i : ℝ) + 1) / (N : ℝ) := by
  rw [Statistics.empiricalCdf_def, Finset.card_univ, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun j : Fin N ↦ Y j ≤ t) = Finset.Iic i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact ⟨fun hj ↦ not_lt.mp fun hlt ↦ absurd hj (not_le_of_gt (hti j hlt)),
      fun hji ↦ (hY.monotone hji).trans hit⟩
  rw [hfilt, Fin.card_Iic, Nat.cast_add, Nat.cast_one]

/-- Pointwise bound $|\hat{F}_N(t) - F(t)| \le \mathrm{ksStatistic}\,F\,Y$ for $0 < N$, every
monotone $F : \mathbb{R} \to [0, 1]$, and strictly increasing sample $Y$. -/
theorem abs_empiricalCdf_sub_le_ksStatistic {N : ℕ} (hN : 0 < N) (F : ℝ → ℝ)
    (hF_mono : Monotone F) (hF_nonneg : ∀ t, 0 ≤ F t) (hF_le_one : ∀ t, F t ≤ 1)
    {Y : Fin N → ℝ} (hY : StrictMono Y) (t : ℝ) :
    |Statistics.empiricalCdf Finset.univ Y t - F t| ≤ ksStatistic F Y := by
  set S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ Y j ≤ t
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hlt : ∀ j : Fin N, t < Y j := fun j ↦ by
      by_contra hle
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hle⟩
      simp [hS] at hmem
    rw [Statistics.empiricalCdf_eq_zero_of_lt fun j _ ↦ hlt j, zero_sub, abs_neg,
      abs_of_nonneg (hF_nonneg t)]
    let i₀ : Fin N := ⟨0, hN⟩
    have h0 := le_ksStatistic_left F Y i₀
    simp only [Nat.cast_zero, zero_div, sub_zero, i₀] at h0
    exact (hF_mono (hlt i₀).le).trans h0
  · let i : Fin N := S.max' hS
    have hit : Y i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hti : ∀ j : Fin N, i < j → t < Y j := fun j hij ↦ by
      by_contra hle
      exact absurd (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hle⟩))
        (not_le_of_gt hij)
    rw [empiricalCdf_strictMono_eq_div hY i hit hti, abs_sub_le_iff]
    refine ⟨le_trans (sub_le_sub_left (hF_mono hit) _) (le_ksStatistic_right F Y i), ?_⟩
    by_cases hi_last : (i : ℕ) + 1 = N
    · have hcast : ((i : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hi_last
      rw [hcast, div_self (Nat.cast_ne_zero.mpr hN.ne')]
      exact le_trans (sub_nonpos.mpr (hF_le_one t)) (ksStatistic_nonneg F Y)
    · let i' : Fin N := ⟨(i : ℕ) + 1, Nat.lt_of_le_of_ne i.isLt hi_last⟩
      have hleft := le_ksStatistic_left F Y i'
      rw [show (i' : ℝ) = (i : ℝ) + 1 by simp [i']] at hleft
      exact le_trans (sub_le_sub_right (hF_mono (hti i' (Nat.lt_succ_self (i : ℕ))).le) _) hleft

/-- **Exact supremum equivalence for the Kolmogorov–Smirnov statistic**: for $0 < N$, strictly
increasing $Y$, and continuous CDF $F : \mathbb{R} \to [0, 1]$, `ksStatistic F Y` equals
$\sup_{t \in \mathbb{R}} |\hat{F}_N(t) - F(t)|$ against `Statistics.empiricalCdf Finset.univ Y`. -/
theorem ksStatistic_eq_sup_empiricalCdf {N : ℕ} (hN : 0 < N) (F : ℝ → ℝ)
    (hF_mono : Monotone F) (hF_cont : Continuous F)
    (hF_nonneg : ∀ t, 0 ≤ F t) (hF_le_one : ∀ t, F t ≤ 1)
    {Y : Fin N → ℝ} (hY : StrictMono Y) :
    ksStatistic F Y =
      sSup (Set.range fun t : ℝ ↦ |Statistics.empiricalCdf Finset.univ Y t - F t|) := by
  let S : Set ℝ := Set.range fun t : ℝ ↦ |Statistics.empiricalCdf Finset.univ Y t - F t|
  have hBdd : BddAbove S := ⟨ksStatistic F Y, fun _ ⟨t, ht⟩ ↦
    ht ▸ abs_empiricalCdf_sub_le_ksStatistic hN F hF_mono hF_nonneg hF_le_one hY t⟩
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
    ht ▸ abs_empiricalCdf_sub_le_ksStatistic hN F hF_mono hF_nonneg hF_le_one hY t)
  rw [ksStatistic_def]; split_ifs
  refine Finset.sup'_le _ _ fun i _ ↦ max_le ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := Y i)) ε hε
    have hexists : ∃ t : ℝ, t < Y i ∧ |t - Y i| < δ ∧
        Statistics.empiricalCdf Finset.univ Y t = (i : ℝ) / (N : ℝ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · refine ⟨Y i - δ / 2, by linarith, by rw [abs_of_neg (by linarith)]; linarith, ?_⟩
        have hlt_all : ∀ j ∈ (Finset.univ : Finset (Fin N)), Y i - δ / 2 < Y j := fun j _ ↦
          lt_of_lt_of_le (by linarith) (hY.monotone (show i ≤ j by change (i : ℕ) ≤ j; omega))
        rw [hi0, Nat.cast_zero, zero_div, Statistics.empiricalCdf_eq_zero_of_lt hlt_all]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        let k' : Fin N := ⟨k, by omega⟩
        have hki : k' < i := by change k < (i : ℕ); omega
        let t : ℝ := max (Y k') (Y i - δ / 2)
        have ht_lt : t < Y i := max_lt (hY hki) (by linarith)
        have ht_dist : |t - Y i| < δ := by
          rw [abs_of_neg (sub_neg.mpr ht_lt)]; linarith [le_max_right (Y k') (Y i - δ / 2)]
        have hti : ∀ j : Fin N, k' < j → t < Y j := fun j hkj ↦
          lt_of_lt_of_le ht_lt (hY.monotone (show i ≤ j by
            have hk_lt : k < (j : ℕ) := hkj; change (i : ℕ) ≤ j; omega))
        refine ⟨t, ht_lt, ht_dist, ?_⟩
        rw [empiricalCdf_strictMono_eq_div hY k' (le_max_left _ _) hti]
        congr 1; simp [k', hk]
    obtain ⟨t, _, ht_dist, hedf⟩ := hexists
    have hFt_gt : F (Y i) - ε < F t := by linarith [(abs_lt.mp (hδ ht_dist)).1]
    have hdiff_le : F t - Statistics.empiricalCdf Finset.univ Y t ≤ sSup S :=
      le_trans (le_trans (le_abs_self _) (by rw [abs_sub_comm])) (le_csSup hBdd ⟨t, rfl⟩)
    linarith
  · have hedf : Statistics.empiricalCdf Finset.univ Y (Y i) = ((i : ℝ) + 1) / (N : ℝ) :=
      empiricalCdf_strictMono_eq_div hY i le_rfl fun _ hij ↦ hY hij
    have hM_ge : |Statistics.empiricalCdf Finset.univ Y (Y i) - F (Y i)| ≤ sSup S :=
      le_csSup hBdd ⟨Y i, rfl⟩
    rw [hedf] at hM_ge; exact le_trans (le_abs_self _) hM_ge

/-- Specialization of `ksStatistic_eq_sup_empiricalCdf` to the cumulative distribution function of
any nondegenerate Gaussian law `gaussianReal μ v` (`v ≠ 0`). -/
theorem ksStatistic_gaussianReal_eq_sup_empiricalCdf {N : ℕ} (hN : 0 < N) (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {Y : Fin N → ℝ} (hY : StrictMono Y) :
    ksStatistic (ProbabilityTheory.cdf (gaussianReal μ v)) Y =
      sSup (Set.range fun t : ℝ ↦
        |Statistics.empiricalCdf Finset.univ Y t -
          ProbabilityTheory.cdf (gaussianReal μ v) t|) := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := μ) hv
  exact ksStatistic_eq_sup_empiricalCdf hN (ProbabilityTheory.cdf (gaussianReal μ v))
    (ProbabilityTheory.cdf (gaussianReal μ v)).mono
    (MeasureTheory.Measure.continuous_cdf_of_noAtoms (gaussianReal μ v))
    (fun t ↦ ProbabilityTheory.cdf_nonneg _ t)
    (fun t ↦ ProbabilityTheory.cdf_le_one _ t) hY

end AppendixKS

section AppendixKL

/-- **Gaussian standardization theorem**: if $X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$,
then $(X - \mu) / \sigma$ has standard normal law $\mathcal{N}(0, 1)$. -/
theorem hasLaw_standardized_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (X ω - μ) / σ) (gaussianReal 0 1) P := by
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_val : (v₀ : ℝ) = σ ^ 2 := rfl
  have h2 := gaussianReal_div_const
    (gaussianReal_sub_const (hX : HasLaw X (gaussianReal μ v₀) P) μ) σ
  have hveq : v₀ / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 :=
    NNReal.eq (by rw [NNReal.coe_div, hv_val, NNReal.coe_mk,
      div_self (sq_pos_of_pos hσ).ne', NNReal.coe_one])
  rwa [sub_self, zero_div, hveq] at h2

/-- **Standardized Gaussian relative KL divergence**: if $X \sim \mathcal{N}(\mu, \sigma^2)$ with
$\sigma > 0$, then the KL divergence between the law of $(X - \mu) / \sigma$ and $\mathcal{N}(0, 1)$
is zero. -/
theorem klDiv_standardized_gaussianReal_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    InformationTheory.klDiv (P.map fun ω ↦ (X ω - μ) / σ) (gaussianReal 0 1) = 0 := by
  rw [(hasLaw_standardized_gaussianReal hσ hX).map_eq, InformationTheory.klDiv_self]

private theorem hasLaw_affine_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ μ₀ σ₀ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (X ω - μ₀) / σ₀)
      (gaussianReal ((μ - μ₀) / σ₀) (NNReal.mk ((σ / σ₀) ^ 2) (sq_nonneg (σ / σ₀)))) P := by
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_val : (v₀ : ℝ) = σ ^ 2 := rfl
  have h := gaussianReal_div_const
    (gaussianReal_sub_const (hX : HasLaw X (gaussianReal μ v₀) P) μ₀) σ₀
  have hveq : v₀ / NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀) =
      NNReal.mk ((σ / σ₀) ^ 2) (sq_nonneg (σ / σ₀)) :=
    NNReal.eq (by rw [NNReal.coe_div, hv_val, NNReal.coe_mk, NNReal.coe_mk, div_pow])
  rwa [hveq] at h

/-- **Closed-form relative KL divergence under affine scaling**: when
$X \sim \mathcal{N}(\mu, \sigma^2)$ ($0 < \sigma$) is shifted and scaled by $(\mu_0, \sigma_0)$
($0 < \sigma_0$), `InformationTheory.klDiv` against $\mathcal{N}(0, 1)$ is given explicitly by
`InformationTheory.klDiv_gaussianReal`. -/
theorem klDiv_affine_standardNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ μ₀ σ₀ : ℝ} (hσ : 0 < σ) (hσ₀ : 0 < σ₀)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    InformationTheory.klDiv (P.map fun ω ↦ (X ω - μ₀) / σ₀) (gaussianReal 0 1) =
      ENNReal.ofReal
        (2⁻¹ * (Real.log ((σ₀ / σ) ^ 2) + ((σ / σ₀) ^ 2 + ((μ - μ₀) / σ₀) ^ 2) - 1)) := by
  let v : ℝ≥0 := NNReal.mk ((σ / σ₀) ^ 2) (sq_nonneg (σ / σ₀))
  have hv_coe : (v : ℝ) = (σ / σ₀) ^ 2 := NNReal.coe_mk _ _
  have hv1 : v ≠ 0 := by rw [ne_eq, ← NNReal.coe_eq_zero, hv_coe]; positivity
  rw [(hasLaw_affine_gaussianReal hX).map_eq,
    InformationTheory.klDiv_gaussianReal ((μ - μ₀) / σ₀) 0 hv1 one_ne_zero,
    hv_coe, NNReal.coe_one, sub_zero, div_one, one_div, ← inv_pow, inv_div]

/-- Exact zero characterization of relative KL divergence against $\mathcal{N}(0, 1)$:
$(X - \mu_0) / \sigma_0$ has zero KL divergence to $\mathcal{N}(0, 1)$ if and only if
$\mu_0 = \mu$ and $\sigma_0 = \sigma$. -/
theorem klDiv_affine_standardNormal_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ μ₀ σ₀ : ℝ} (hσ : 0 < σ) (hσ₀ : 0 < σ₀)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    InformationTheory.klDiv (P.map fun ω ↦ (X ω - μ₀) / σ₀) (gaussianReal 0 1) = 0 ↔
      μ₀ = μ ∧ σ₀ = σ := by
  let v : ℝ≥0 := NNReal.mk ((σ / σ₀) ^ 2) (sq_nonneg (σ / σ₀))
  have hv_coe : (v : ℝ) = (σ / σ₀) ^ 2 := NNReal.coe_mk _ _
  rw [(hasLaw_affine_gaussianReal hX).map_eq, InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro heq
    have hm : (μ - μ₀) / σ₀ = 0 := by
      have hi := congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) heq
      rwa [integral_id_gaussianReal, integral_id_gaussianReal] at hi
    have hv : ((σ / σ₀) ^ 2 : ℝ) = 1 := by
      have hvar := congrArg (fun m : Measure ℝ ↦ Var[id; m]) heq
      rwa [variance_id_gaussianReal, variance_id_gaussianReal, hv_coe] at hvar
    have hmu : μ₀ = μ := by linarith [(div_eq_zero_iff.mp hm).resolve_right hσ₀.ne']
    have hsig : σ₀ = σ := by
      have hq : σ / σ₀ = 1 := (sq_eq_one_iff.mp hv).resolve_right (by linarith [div_pos hσ hσ₀])
      exact ((div_eq_one_iff_eq hσ₀.ne').mp hq).symm
    exact ⟨hmu, hsig⟩
  · rintro ⟨rfl, rfl⟩
    have hv1 : v = 1 := NNReal.eq (by rw [hv_coe, div_self hσ.ne', one_pow, NNReal.coe_one])
    rw [sub_self, zero_div, show NNReal.mk ((σ₀ / σ₀) ^ 2) _ = 1 from hv1]

/-- **KS and KL standardization non-vacuity witness**: there exist a strictly increasing sample
$Y : \mathrm{Fin}\,3 \to \mathbb{R}$ (witnessed by `Y = ![-1, 0, 1]`) and a probability measure
$P$ with $X = \mathrm{id} \sim \mathcal{N}(3, 4)$ such that `ksStatistic` against
`cdf (gaussianReal 0 1)` is positive and equals the supremum discrepancy against
`Statistics.empiricalCdf`, the unstandardized law has positive KL divergence to
$\mathcal{N}(0, 1)$, and standardization $(X - 3) / 2$ reduces the KL divergence to `0`. -/
theorem exists_appendix_ks_and_kl_witness :
    ∃ (Y : Fin 3 → ℝ) (P : Measure ℝ),
      StrictMono Y ∧ IsProbabilityMeasure P ∧
        0 < ksStatistic (ProbabilityTheory.cdf (gaussianReal 0 1)) Y ∧
        ksStatistic (ProbabilityTheory.cdf (gaussianReal 0 1)) Y =
          sSup (Set.range fun t : ℝ ↦
            |Statistics.empiricalCdf Finset.univ Y t -
              ProbabilityTheory.cdf (gaussianReal 0 1) t|) ∧
        HasLaw (id : ℝ → ℝ) (gaussianReal 3 ⟨2 ^ 2, sq_nonneg 2⟩) P ∧
        0 < InformationTheory.klDiv (P.map id) (gaussianReal 0 1) ∧
        InformationTheory.klDiv (P.map fun ω ↦ (ω - 3) / 2) (gaussianReal 0 1) = 0 := by
  let Y : Fin 3 → ℝ := ![-1, 0, 1]
  let P : Measure ℝ := gaussianReal 3 ⟨2 ^ 2, sq_nonneg 2⟩
  have hY : StrictMono Y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Y]
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 3 ⟨2 ^ 2, sq_nonneg 2⟩) P := HasLaw.id
  have hkl_pos : 0 < InformationTheory.klDiv (P.map id) (gaussianReal 0 1) := by
    rw [pos_iff_ne_zero, ne_eq, show (id : ℝ → ℝ) = fun ω ↦ (id ω - 0) / 1 from by ext; simp,
      klDiv_affine_standardNormal_eq_zero_iff (X := id) (μ := 3) (σ := 2) (μ₀ := 0) (σ₀ := 1)
        (by norm_num) (by norm_num) hlaw]
    norm_num
  exact ⟨Y, P, hY, ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _,
    ksStatistic_pos (by norm_num) (ProbabilityTheory.cdf (gaussianReal 0 1)) Y,
    ksStatistic_gaussianReal_eq_sup_empiricalCdf (by norm_num) 0 one_ne_zero hY,
    hlaw, hkl_pos, klDiv_standardized_gaussianReal_eq_zero (by norm_num) hlaw⟩

end AppendixKL

end Papers.arxiv_2306_15941
