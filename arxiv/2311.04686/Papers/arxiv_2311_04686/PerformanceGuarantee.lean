module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04686.Defs
public import Papers.arxiv_2311_04686.LinearAlgebra
public import Papers.arxiv_2311_04686.MatrixBernstein
public import Papers.arxiv_2311_04686.RtcaOptimality
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Performance Guarantees of RF-TCA (`arXiv:2311.04686`)

This module formalizes the main statistical performance guarantees of RF-TCA in `arXiv:2311.04686`:

* **Repaired Corollary 1 (`coro_rf_tca_concentration_repaired`, `coro:RF_TCA_concentration`)**:
  Expected relative spectral-norm concentration of `schurTcaKernel (rffGramMatrix Ω X) ℓ γ` around
  `schurTcaKernel K ℓ γ` with the sharp conditioning factor `(2 + κ)²`,
  `κ = ‖ℓ‖₂² ‖K‖₂ / γ`, plus the Remark 3 regularization specialization
  (`coro_rf_tca_concentration_of_reg_lower_bound`).
* **Repaired Theorem 1 (`theo:perf_RF_TCA`)**:
  Both the selection-free top-`m` eigenspace `sin Θ` guarantee
  (`theo_perf_rf_tca_subspace_lintegral_repaired`) and the sign-aligned Frobenius eigenvector
  guarantee (`theo_perf_rf_tca_eigenvectors_repaired`), each with the scale-invariant relative
  eigen-gap `Δ_rel = γ δ / ‖K‖₂`, conditioning factor `(2 + κ)²`, and Lemma 2 vanilla-TCA loss
  bracketing via `exists_optimal_rtca_solution` from `RtcaOptimality.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2311_04686

/-! ### 1. Matrix Norm Helpers and Repaired Corollary 1 (`coro:RF_TCA_concentration`) -/

section RepairedCorollary1

/-- Frobenius norm `‖M‖_F = √(∑_{i, j} M_{i,j}²)` for real matrices, kept separate from the
scoped `Matrix.Norms.L2Operator` norm `‖·‖` so spectral and Frobenius norms coexist cleanly in
joint theorem statements. -/
def frobNorm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin m, (M i j) ^ 2)

/-- `frobNorm` agrees identically with Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem frobNorm_eq_frobenius_norm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    open scoped Matrix.Norms.Frobenius in frobNorm M = ‖M‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- `frobNorm M` is nonnegative. -/
theorem frobNorm_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

/-- Column-Euclidean expression for `frobNorm M`. -/
theorem frobNorm_eq_sqrt_sum_col_sq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobNorm M = Real.sqrt (∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ M i j)‖ ^ 2) := by
  rw [frobNorm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Any matrix entry coordinate map `M ↦ M i j` is continuous. -/
private lemma continuous_matrix_entry {α β : Type*} (i : α) (j : β) :
    Continuous fun M : Matrix α β ℝ ↦ M i j :=
  (continuous_apply j).comp (continuous_apply i)

/-- `frobNorm` is continuous. -/
theorem continuous_frobNorm {n m : ℕ} : Continuous (frobNorm (n := n) (m := m)) := by
  unfold frobNorm
  have hent : ∀ (i : Fin n) (j : Fin m),
      Continuous fun M : Matrix (Fin n) (Fin m) ℝ ↦ (M i j) ^ 2 :=
    fun i j ↦ (continuous_matrix_entry i j).pow 2
  fun_prop

/-- Any matrix-valued map with continuous entries is continuous under the `ℓ²` operator norm. -/
private lemma continuous_matrix_of_entries {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i j : Fin n, Continuous fun x ↦ f x i j) :
    Continuous f := by
  have heq : f = fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (f x i j) • Matrix.single i j (1 : ℝ) := by
    ext x a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [heq]
  have hterm : ∀ i j : Fin n, Continuous fun x ↦ (f x i j) • Matrix.single i j (1 : ℝ) :=
    fun i j ↦ (hf i j).smul continuous_const
  fun_prop

/-- Spectral perturbation bound relating `A_RF - A_R` to `f_γ(K̂) - f_γ(K)`:
`‖A_RF - A_R‖₂ ≤ γ⁻¹ ‖f_γ(K̂) - f_γ(K)‖₂` for `γ > 0`. -/
theorem norm_rfTcaOperator_sub_rTcaOperator_le {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ‖rfTcaOperator (rffMatrix Ω X) ℓ γ - rTcaOperator K ℓ γ‖ ≤
      γ⁻¹ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ := by
  have heq : rfTcaOperator (rffMatrix Ω X) ℓ γ - rTcaOperator K ℓ γ =
      γ⁻¹ • (centeringMatrix n *
        (schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ) * centeringMatrix n) := by
    rw [rfTcaOperator_eq_rTcaOperator, ← rffGramMatrix_eq_mul, rTcaOperator_eq_smul,
      rTcaOperator_eq_smul, ← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hγ).le
  have h1 := norm_mul_le (centeringMatrix n *
    (schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ)) (centeringMatrix n)
  have h2 := norm_mul_le (centeringMatrix n)
    (schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ)
  have hH : ‖centeringMatrix n‖ ≤ 1 := norm_centeringMatrix_le_one n
  calc
    ‖centeringMatrix n * (schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ) *
        centeringMatrix n‖
      ≤ ‖centeringMatrix n * (schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ)‖ *
          ‖centeringMatrix n‖ := h1
    _ ≤ (‖centeringMatrix n‖ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖) *
          ‖centeringMatrix n‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (1 * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖) * 1 := by
        gcongr
    _ = ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ := by ring

/-- Entrywise continuity of `Ω ↦ rffGramMatrix Ω X i j`. -/
private lemma continuous_rffGramMatrix_entry {N p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (i j : Fin n) :
    Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffGramMatrix Ω X i j := by
  have heq : (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffGramMatrix Ω X i j) =
      fun Ω ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, Real.cos (∑ k : Fin p, Ω r k * (X k i - X k j)) := by
    ext Ω
    rw [rffGramMatrix_eq_avg_atoms]
    simp [Matrix.sum_apply, rffAtomMatrix_apply]
  rw [heq]
  have hent : ∀ (r : Fin N) (k : Fin p), Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ Ω r k :=
    fun r k ↦ continuous_matrix_entry r k
  fun_prop

/-- Continuity of `Ω ↦ rffGramMatrix Ω X`. -/
theorem continuous_rffGramMatrix {N p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffGramMatrix Ω X :=
  continuous_matrix_of_entries fun i j ↦ continuous_rffGramMatrix_entry X i j

/-- Continuity of `Ω ↦ schurTcaKernel (rffGramMatrix Ω X) ℓ γ` for `γ > 0`. -/
theorem continuous_schurTcaKernel_rffGram {N p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ schurTcaKernel (rffGramMatrix Ω X) ℓ γ := by
  have hG_ent : ∀ a b : Fin n, Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
      rffGramMatrix Ω X a b := fun a b ↦ continuous_rffGramMatrix_entry X a b
  have hmv : ∀ a : Fin n, Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
      (rffGramMatrix Ω X *ᵥ ℓ) a := fun a ↦ by
    simp_rw [Matrix.mulVec, dotProduct]
    fun_prop
  have hden : Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
      γ + ℓ ⬝ᵥ (rffGramMatrix Ω X *ᵥ ℓ) := by
    simp_rw [dotProduct]
    fun_prop
  have hden_ne : ∀ Ω : Matrix (Fin N) (Fin p) ℝ, γ + ℓ ⬝ᵥ (rffGramMatrix Ω X *ᵥ ℓ) ≠ 0 := fun Ω ↦ by
    have hnn : 0 ≤ ℓ ⬝ᵥ (rffGramMatrix Ω X *ᵥ ℓ) := by
      simpa only [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (rffGramMatrix_posSemidef Ω X)).2 ℓ
    linarith
  apply continuous_matrix_of_entries
  intro i j
  have heq : (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ schurTcaKernel (rffGramMatrix Ω X) ℓ γ i j) =
      fun Ω ↦ rffGramMatrix Ω X i j -
        (γ + ℓ ⬝ᵥ (rffGramMatrix Ω X *ᵥ ℓ))⁻¹ *
          ((rffGramMatrix Ω X *ᵥ ℓ) i * (rffGramMatrix Ω X *ᵥ ℓ) j) := by
    ext Ω
    rw [schurTcaKernel_eq_sub]
    simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact (hG_ent i j).sub ((hden.inv₀ hden_ne).mul ((hmv i).mul (hmv j)))

/-- Uniform spectral-norm bound `‖rffGramMatrix Ω X‖₂ ≤ n` for `N ≥ 1`. -/
theorem norm_rffGramMatrix_le {N p n : ℕ} (hN : 1 ≤ N)
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    ‖rffGramMatrix Ω X‖ ≤ (n : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rffGramMatrix_eq_avg_atoms, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  have hsum : ‖∑ r : Fin N, rffAtomMatrix (Ω r) X‖ ≤ ∑ r : Fin N, ‖rffAtomMatrix (Ω r) X‖ :=
    norm_sum_le _ _
  have hle : ∑ r : Fin N, ‖rffAtomMatrix (Ω r) X‖ ≤ ∑ _r : Fin N, (n : ℝ) :=
    Finset.sum_le_sum fun r _ ↦ norm_rffAtomMatrix_le (Ω r) X
  have hcard : ∑ _r : Fin N, (n : ℝ) = (N : ℝ) * (n : ℝ) := by simp
  calc
    (N : ℝ)⁻¹ * ‖∑ r : Fin N, rffAtomMatrix (Ω r) X‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hsum (by linarith [hle, hcard])) (inv_pos.mpr hNpos).le
    _ = (n : ℝ) := by field_simp [hNpos.ne']

/-- Integrability of `Ω ↦ ‖rffGramMatrix Ω X - K‖₂` under `rffMeasure N p σ`. -/
theorem integrable_norm_rffGramMatrix_sub {N p n : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ ‖rffGramMatrix Ω X - K‖)
      (rffMeasure N p σ) := by
  have hcont : Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ ‖rffGramMatrix Ω X - K‖ :=
    ((continuous_rffGramMatrix X).sub continuous_const).norm
  refine Integrable.of_bound hcont.aestronglyMeasurable ((n : ℝ) + ‖K‖) ?_
  filter_upwards with Ω
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖rffGramMatrix Ω X‖ ≤ (n : ℝ) := norm_rffGramMatrix_le hN Ω X
  linarith [norm_sub_le (rffGramMatrix Ω X) K]

/-- Integrability of `Ω ↦ ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖₂`
under `rffMeasure N p σ` for `N ≥ 1`, `K.PosSemidef`, `γ > 0`. -/
theorem integrable_norm_schurTcaKernel_sub {N p n : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
      ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖) (rffMeasure N p σ) := by
  have hcont : Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
      ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ :=
    ((continuous_schurTcaKernel_rffGram X ℓ hγ).sub continuous_const).norm
  have hℓ2_nn : 0 ≤ ℓ ⬝ᵥ ℓ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ℓ i)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ((n : ℝ) + ‖K‖)) ?_
  filter_upwards with Ω
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖rffGramMatrix Ω X - K‖ ≤ (n : ℝ) + ‖K‖ := by
    linarith [norm_sub_le (rffGramMatrix Ω X) K, norm_rffGramMatrix_le hN Ω X]
  exact le_trans (norm_schurTcaKernel_sub_le hK (rffGramMatrix_posSemidef Ω X) ℓ hγ)
    (mul_le_mul_of_nonneg_left hle (by positivity))

/-- **Repaired Corollary 1 (`coro:RF_TCA_concentration`)**:
For any `N ≥ 1`, `n ≥ 1`, `σ ≠ 0`, `X ∈ ℝ^{p × n}`, `ℓ ∈ ℝ^n`, `γ > 0`, and `ε ∈ (0, 1]`,
with `K = gaussianKernelMatrix σ X` and conditioning parameter `κ = (ℓᵀ ℓ) ‖K‖₂ / γ`,
there is a universal constant `C > 0` (`C = 16`) such that whenever
`N ≥ C (2 + κ)² dim(K) log(n) / ε²`,
`E ‖f_γ(Σᵀ Σ) - f_γ(K)‖₂ / ‖K‖₂ ≤ ε`. -/
theorem coro_rf_tca_concentration_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {N p n : ℕ} (_hN : 1 ≤ N) (_hn : 1 ≤ n) {σ : ℝ} (_hσ : σ ≠ 0)
      (X : Matrix (Fin p) (Fin n) ℝ) (ℓ : Fin n → ℝ) {γ ε : ℝ} (_hγ : 0 < γ)
      (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
      let K := gaussianKernelMatrix σ X
      let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
      C * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 ≤ (N : ℝ) →
      (∫ Ω : Matrix (Fin N) (Fin p) ℝ,
        ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖
        ∂(rffMeasure N p σ)) / ‖K‖ ≤ ε := by
  obtain ⟨C', hC'pos, hrel⟩ := rff_approx_relative_spectral
  refine ⟨C', hC'pos, fun {N p n} hN hn {σ} hσ X ℓ {γ ε} hγ hε0 hε1 hNsuff ↦ ?_⟩
  let K := gaussianKernelMatrix σ X
  let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
  have hKpsd : K.PosSemidef := gaussianKernelMatrix_posSemidef_of_ne_zero hσ X
  have hKpos : 0 < ‖K‖ := norm_gaussianKernelMatrix_pos hn σ X
  have hℓ2_nn : 0 ≤ ℓ ⬝ᵥ ℓ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ℓ i)
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  have hc_pos : 0 < 2 + κ := by linarith
  have hc_ge1 : 1 ≤ 2 + κ := by linarith
  let ε' : ℝ := ε / (2 + κ)
  have hε'0 : 0 < ε' := div_pos hε0 hc_pos
  have hε'1 : ε' ≤ 1 := (div_le_one hc_pos).mpr (le_trans hε1 hc_ge1)
  have hNsuff' : C' * intrinsicDim K * Real.log (n : ℝ) / ε' ^ 2 ≤ (N : ℝ) := by
    have heq : C' * intrinsicDim K * Real.log (n : ℝ) / ε' ^ 2 =
        C' * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 := by
      dsimp only [ε']
      field_simp [hε0.ne', hc_pos.ne']
    rw [heq]
    exact hNsuff
  have hbase := hrel hN hn hσ X hε'0 hε'1 hNsuff'
  have hint_lhs := integrable_norm_schurTcaKernel_sub hN σ X hKpsd ℓ hγ
  have hint_rhs := (integrable_norm_rffGramMatrix_sub hN σ X K).const_mul (2 + κ)
  have hmono : ∫ Ω : Matrix (Fin N) (Fin p) ℝ,
      ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ ∂(rffMeasure N p σ) ≤
      (2 + κ) * ∫ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hint_lhs hint_rhs fun Ω ↦
      norm_schurTcaKernel_sub_le hKpsd (rffGramMatrix_posSemidef Ω X) ℓ hγ
  calc
    (∫ Ω : Matrix (Fin N) (Fin p) ℝ,
        ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ ∂(rffMeasure N p σ)) /
        ‖K‖
      ≤ ((2 + κ) * ∫ Ω : Matrix (Fin N) (Fin p) ℝ,
          ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ)) / ‖K‖ :=
        div_le_div_of_nonneg_right hmono hKpos.le
    _ = (2 + κ) * ((∫ Ω : Matrix (Fin N) (Fin p) ℝ,
          ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ)) / ‖K‖) := by ring
    _ ≤ (2 + κ) * ε' := mul_le_mul_of_nonneg_left hbase hc_pos.le
    _ = ε := by dsimp only [ε']; field_simp [hc_pos.ne']

/-- **Remark 3 specialization of Repaired Corollary 1**:
When the regularization satisfies `γ ≥ c₀ (ℓᵀ ℓ) ‖K‖₂` for a constant `c₀ > 0` (in particular,
for balanced datasets `γ = Ω(‖K‖₂ / n)`), `κ ≤ c₀⁻¹`, so `N ≥ C (2 + c₀⁻¹)² dim(K) log(n) / ε²`
suffices for `E ‖f_γ(Σᵀ Σ) - f_γ(K)‖₂ / ‖K‖₂ ≤ ε`. -/
theorem coro_rf_tca_concentration_of_reg_lower_bound {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N p n : ℕ} (_hN : 1 ≤ N) (_hn : 1 ≤ n) {σ : ℝ} (_hσ : σ ≠ 0)
      (X : Matrix (Fin p) (Fin n) ℝ) (ℓ : Fin n → ℝ) {γ ε : ℝ} (_hγ : 0 < γ)
      (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
      let K := gaussianKernelMatrix σ X
      c₀ * (ℓ ⬝ᵥ ℓ) * ‖K‖ ≤ γ →
      C * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 ≤ (N : ℝ) →
      (∫ Ω : Matrix (Fin N) (Fin p) ℝ,
        ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖
        ∂(rffMeasure N p σ)) / ‖K‖ ≤ ε := by
  obtain ⟨C0, hC0pos, hcoro⟩ := coro_rf_tca_concentration_repaired
  refine ⟨C0 * (2 + c₀⁻¹) ^ 2, by positivity,
    fun {N p n} hN hn {σ} hσ X ℓ {γ ε} hγ hε0 hε1 hγlb hNsuff ↦ ?_⟩
  let K := gaussianKernelMatrix σ X
  let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
  have hℓ2_nn : 0 ≤ ℓ ⬝ᵥ ℓ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ℓ i)
  have hκ_le : κ ≤ c₀⁻¹ := by
    dsimp only [κ]
    rw [div_le_iff₀ hγ]
    have hmul := mul_le_mul_of_nonneg_left hγlb (inv_pos.mpr hc₀).le
    have hlhs : c₀⁻¹ * (c₀ * (ℓ ⬝ᵥ ℓ) * ‖K‖) = (ℓ ⬝ᵥ ℓ) * ‖K‖ := by field_simp [hc₀.ne']
    rw [hlhs] at hmul
    linarith
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  have hsq_le : (2 + κ) ^ 2 ≤ (2 + c₀⁻¹) ^ 2 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hdim_nn : 0 ≤ intrinsicDim K := by
    have := one_le_intrinsicDim_gaussianKernelMatrix hn σ X
    linarith
  have hNsuff' : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 ≤ (N : ℝ) := by
    refine le_trans ?_ hNsuff
    have h1 : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) ≤
        C0 * (2 + c₀⁻¹) ^ 2 * intrinsicDim K * Real.log (n : ℝ) := by
      gcongr
    exact div_le_div_of_nonneg_right h1 (sq_nonneg ε)
  exact hcoro hN hn hσ X ℓ hγ hε0 hε1 hNsuff'

end RepairedCorollary1

/-! ### 2. Repaired Theorem 1 (`theo:perf_RF_TCA`, Subspace and Eigenvector Forms) -/

section RepairedTheorem1

/-- Pointwise deterministic top-`m` subspace Davis–Kahan bound between `A_RF` and `A_R`:
`sinThetaFrobDist (top_m(A_RF)) (top_m(A_R)) ≤ (2 √m / Δ_sub) (‖f_γ(K̂) - f_γ(K)‖₂ / ‖K‖₂)`
where `Δ_sub = γ δ / ‖K‖₂` and `0 < δ ≤ λ_{m-1}(A_R) - λ_m(A_R)`. -/
theorem rf_tca_subspace_sinTheta_pointwise {N p n m : ℕ} (hm0 : 1 ≤ m) (hmn : m < n)
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (hKpos : 0 < ‖K‖)
    (ℓ : Fin n → ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hgap : δ ≤ Matrix.OrderedSVD.hermitianEigVal (rTcaOperator_isHermitian hK ℓ γ)
      ⟨m - 1, by omega⟩ -
      Matrix.OrderedSVD.hermitianEigVal (rTcaOperator_isHermitian hK ℓ γ) ⟨m, hmn⟩) :
    let hAR := rTcaOperator_isHermitian hK ℓ γ
    let hARF := rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ
    let Δsub := γ * δ / ‖K‖
    Matrix.OrderedSVD.sinThetaFrobDist
        (Matrix.OrderedSVD.hermitianEigenSpan hARF {j : Fin n | (j : ℕ) < m})
        (Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m}) ≤
      (2 * Real.sqrt (m : ℝ) / Δsub) *
        (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖) := by
  dsimp only
  let AR := rTcaOperator K ℓ γ
  let ARF := rfTcaOperator (rffMatrix Ω X) ℓ γ
  let hAR := rTcaOperator_isHermitian hK ℓ γ
  let hARF := rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ
  let E := ARF - AR
  have hE : E.IsHermitian := hARF.sub hAR
  have hAE : AR + E = ARF := by dsimp only [E]; abel
  have hdk := Matrix.OrderedSVD.davis_kahan_yu_wang_samworth_top hAR hE (k := m) (by omega) hmn
    hδ hgap
  have hspan_eq : Matrix.OrderedSVD.hermitianEigenSpan (hAR.add hE) {j : Fin n | (j : ℕ) < m} =
      Matrix.OrderedSVD.hermitianEigenSpan hARF {j : Fin n | (j : ℕ) < m} := by
    congr 1
  rw [hspan_eq] at hdk
  have hfin :
      Module.finrank ℝ (Matrix.OrderedSVD.hermitianEigenSpan hARF {j : Fin n | (j : ℕ) < m}) =
      Module.finrank ℝ (Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m}) := by
    simp [Matrix.OrderedSVD.finrank_hermitianEigenSpan]
  rw [Matrix.OrderedSVD.sinThetaFrobDist_comm_of_finrank_eq hfin]
  have hdk1 : Matrix.OrderedSVD.sinThetaFrobDist
      (Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m})
      (Matrix.OrderedSVD.hermitianEigenSpan hARF {j : Fin n | (j : ℕ) < m}) ≤
      2 * (Real.sqrt (m : ℝ) * ‖E‖) / δ := by
    refine le_trans hdk ?_
    rw [Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hδ.le
  have hE_le : ‖E‖ ≤ γ⁻¹ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ :=
    norm_rfTcaOperator_sub_rTcaOperator_le Ω X K ℓ hγ
  have hΔpos : 0 < γ * δ / ‖K‖ := by positivity
  calc
    Matrix.OrderedSVD.sinThetaFrobDist
        (Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m})
        (Matrix.OrderedSVD.hermitianEigenSpan hARF {j : Fin n | (j : ℕ) < m})
      ≤ 2 * (Real.sqrt (m : ℝ) * ‖E‖) / δ := hdk1
    _ ≤ 2 * (Real.sqrt (m : ℝ) *
          (γ⁻¹ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖)) / δ := by
        gcongr
    _ = (2 * Real.sqrt (m : ℝ) / (γ * δ / ‖K‖)) *
          (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖) := by
        field_simp [hγ.ne', hδ.ne', hKpos.ne']

/-- **Repaired Theorem 1 (Subspace `sin Θ` form, selection-free, `theo:perf_RF_TCA`)**:
Under the positive-definite Gaussian kernel matrix `K = gaussianKernelMatrix σ X`, regularization
`γ > 0`, target rank `1 ≤ m < n`, accuracy `ε ∈ (0, 1]`, and top-`m` spectral gap
`0 < δ ≤ λ_{m-1}(A_R) - λ_m(A_R)`, let `κ = (ℓᵀ ℓ) ‖K‖₂ / γ` and `Δ_sub = γ δ / ‖K‖₂`.
There exists a universal constant `C > 0` (`C = 64`) such that whenever
`N ≥ C m (2 + κ)² dim(K) log(n) / (Δ_sub² ε²)`,
there exists a globally optimal TCA-feasible R-TCA solution `W_R ∈ ℝ^{n × m}` whose loss is
bracketed by vanilla TCA at `γ λ_min(K)` and `γ λ_max(K)` (Lemma 2) and whose centered feature
subspace `range(H K W_R)` approximates the top-`m` eigenspace of `A_RF` in expected Frobenius
`sin Θ` distance by at most `ε`. -/
theorem theo_perf_rf_tca_subspace_lintegral_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {N p n m : ℕ} (_hN : 1 ≤ N) (_hm0 : 1 ≤ m) (hmn : m < n)
      {σ : ℝ} (_hσ : σ ≠ 0) (X : Matrix (Fin p) (Fin n) ℝ)
      (_hKpd : (gaussianKernelMatrix σ X).PosDef)
      (ℓ : Fin n → ℝ) {γ ε δ : ℝ} (_hγ : 0 < γ) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      (_hδ : 0 < δ),
      let K := gaussianKernelMatrix σ X
      let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian σ X) ℓ γ
      let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
      let Δsub := γ * δ / ‖K‖
      δ ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ -
          Matrix.OrderedSVD.hermitianEigVal hAR ⟨m, hmn⟩ →
      C * (m : ℝ) * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) /
          (Δsub ^ 2 * ε ^ 2) ≤ (N : ℝ) →
      ∃ WR : Matrix (Fin n) (Fin m) ℝ,
        IsTcaFeasible K WR ∧
        (∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
          regularizedTcaLoss K ℓ γ WR ≤ regularizedTcaLoss K ℓ γ W) ∧
        (∀ {lamMin lamMax : ℝ} {Wmin Wmax : Matrix (Fin n) (Fin m) ℝ},
          (∀ i : Fin n, lamMin ≤ (gaussianKernelMatrix_isHermitian σ X).eigenvalues i) →
          (∀ i : Fin n, (gaussianKernelMatrix_isHermitian σ X).eigenvalues i ≤ lamMax) →
          IsTcaFeasible K Wmax →
          (∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
            vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ vanillaTcaLoss K ℓ (γ * lamMin) W) →
          vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ regularizedTcaLoss K ℓ γ WR ∧
            regularizedTcaLoss K ℓ γ WR ≤ vanillaTcaLoss K ℓ (γ * lamMax) Wmax) ∧
        ∫⁻ Ω : Matrix (Fin N) (Fin p) ℝ,
          ENNReal.ofReal
            (Matrix.OrderedSVD.sinThetaFrobDist
              (Matrix.OrderedSVD.hermitianEigenSpan
                (rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ) {j : Fin n | (j : ℕ) < m})
              (LinearMap.range (Matrix.toEuclideanLin (centeringMatrix n * K * WR))))
          ∂(rffMeasure N p σ) ≤ ENNReal.ofReal ε := by
  obtain ⟨C0, hC0pos, hcoro⟩ := coro_rf_tca_concentration_repaired
  refine ⟨4 * C0, by positivity,
    fun {N p n m} hN hm0 hmn {σ} hσ X hKpd ℓ {γ ε δ} hγ hε0 hε1 hδ hgap hNsuff ↦ ?_⟩
  let K := gaussianKernelMatrix σ X
  let hK := gaussianKernelMatrix_isHermitian σ X
  let hAR := rTcaOperator_isHermitian hK ℓ γ
  let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
  let Δsub := γ * δ / ‖K‖
  have hn : 1 ≤ n := by omega
  have hKpos : 0 < ‖K‖ := norm_gaussianKernelMatrix_pos hn σ X
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_m_nn : 0 ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨m, hmn⟩ :=
    (hermitianEigVal_rTcaOperator_bounds hKpd.posSemidef ℓ hγ ⟨m, hmn⟩).1
  have hlam_top_le : Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ ≤ γ⁻¹ * ‖K‖ :=
    (hermitianEigVal_rTcaOperator_bounds hKpd.posSemidef ℓ hγ ⟨m - 1, by omega⟩).2
  have hlam_pos : 0 < Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ := by linarith
  have hΔpos : 0 < Δsub := by dsimp only [Δsub]; positivity
  have hΔle1 : Δsub ≤ 1 := by
    dsimp only [Δsub]
    rw [div_le_one hKpos]
    have hδle : δ ≤ γ⁻¹ * ‖K‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hδle hγ.le
    rwa [mul_inv_cancel_left₀ hγ.ne'] at hmul
  obtain ⟨WR, hWR_feas, hWR_opt, _, hWR_range, _⟩ :=
    exists_optimal_rtca_solution hKpd ℓ hγ hm0 hmn hlam_pos
  refine ⟨WR, hWR_feas, hWR_opt, fun hmin hmax hWmax_feas hWmin_opt ↦
      rtca_optimal_loss_bracket hK hmin hmax ℓ hγ.le hWR_feas hWmax_feas hWmin_opt hWR_opt, ?_⟩
  let ε₁ : ℝ := ε * Δsub / (2 * Real.sqrt (m : ℝ))
  have hsqrtm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm0)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₁_le1 : ε₁ ≤ 1 := by
    dsimp only [ε₁]
    rw [div_le_one (by positivity)]
    nlinarith
  have hNsuff₁ : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε₁ ^ 2 ≤ (N : ℝ) := by
    have heq : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε₁ ^ 2 =
        4 * C0 * (m : ℝ) * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) /
          (Δsub ^ 2 * ε ^ 2) := by
      dsimp only [ε₁]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hmpos.le]
      field_simp [hε0.ne', hΔpos.ne']
      ring
    rw [heq]
    exact hNsuff
  have hcoro_bd := hcoro hN hn hσ X ℓ hγ hε₁_pos hε₁_le1 hNsuff₁
  rw [hWR_range]
  let g : Matrix (Fin N) (Fin p) ℝ → ℝ := fun Ω ↦
    (2 * Real.sqrt (m : ℝ) / Δsub) *
      (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖)
  have hg_nn : ∀ Ω, 0 ≤ g Ω := fun Ω ↦ by dsimp only [g]; positivity
  have hg_int : Integrable g (rffMeasure N p σ) := by
    have h1 := (integrable_norm_schurTcaKernel_sub hN σ X hKpd.posSemidef ℓ hγ).div_const ‖K‖
    exact h1.const_mul (2 * Real.sqrt (m : ℝ) / Δsub)
  have hmono :
      ∫⁻ Ω : Matrix (Fin N) (Fin p) ℝ,
        ENNReal.ofReal
          (Matrix.OrderedSVD.sinThetaFrobDist
            (Matrix.OrderedSVD.hermitianEigenSpan
              (rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ) {j : Fin n | (j : ℕ) < m})
            (Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m}))
        ∂(rffMeasure N p σ) ≤
      ∫⁻ Ω : Matrix (Fin N) (Fin p) ℝ, ENNReal.ofReal (g Ω) ∂(rffMeasure N p σ) :=
    MeasureTheory.lintegral_mono fun Ω ↦ ENNReal.ofReal_le_ofReal
      (rf_tca_subspace_sinTheta_pointwise hm0 hmn Ω X hK hKpos ℓ hγ hδ hgap)
  have hlint_eq : ∫⁻ Ω : Matrix (Fin N) (Fin p) ℝ, ENNReal.ofReal (g Ω) ∂(rffMeasure N p σ) =
      ENNReal.ofReal (∫ Ω : Matrix (Fin N) (Fin p) ℝ, g Ω ∂(rffMeasure N p σ)) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall hg_nn)).symm
  have hint_le : ∫ Ω : Matrix (Fin N) (Fin p) ℝ, g Ω ∂(rffMeasure N p σ) ≤ ε := by
    dsimp only [g]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
    calc
      (2 * Real.sqrt (m : ℝ) / Δsub) *
          ((∫ Ω : Matrix (Fin N) (Fin p) ℝ,
              ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖
              ∂(rffMeasure N p σ)) / ‖K‖)
        ≤ (2 * Real.sqrt (m : ℝ) / Δsub) * ε₁ :=
          mul_le_mul_of_nonneg_left hcoro_bd (by positivity)
      _ = ε := by dsimp only [ε₁]; field_simp [hΔpos.ne', (Real.sqrt_pos.mpr hmpos).ne']
  exact le_trans hmono (by rw [hlint_eq]; exact ENNReal.ofReal_le_ofReal hint_le)

/-- Canonical column-wise sign alignment matrix `D ∈ ℝ^{m × m}` (`D_{jj} = ±1`) aligning the
columns of `U` to have nonnegative inner product with the corresponding columns of `V`. -/
def colSignAlign {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j : Fin m ↦
    if 0 ≤ (fun i : Fin n ↦ U i j) ⬝ᵥ (fun i : Fin n ↦ V i j) then (1 : ℝ) else -1

/-- `colSignAlign U V` is diagonal with `±1` entries, hence orthogonal (`Dᵀ D = 1`). -/
theorem colSignAlign_transpose_mul_self {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) :
    (colSignAlign U V)ᵀ * colSignAlign U V = 1 := by
  ext a b
  simp only [colSignAlign, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    split_ifs <;> norm_num
  · simp [hab]

/-- Right-multiplying an RF-TCA feasible matrix `W_RF` by `colSignAlign` preserves
`IsRfTcaFeasible`. -/
theorem isRfTcaFeasible_mul_colSignAlign {N n m : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (WRF : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) (V : Matrix (Fin n) (Fin m) ℝ)
    (hfeas : IsRfTcaFeasible Φ WRF) :
    IsRfTcaFeasible Φ (WRF * colSignAlign (centeringMatrix n * Φᵀ * WRF) V) := by
  rw [isRfTcaFeasible_iff_orthonormalCols] at hfeas ⊢
  let D := colSignAlign (centeringMatrix n * Φᵀ * WRF) V
  calc
    (centeringMatrix n * Φᵀ * (WRF * D))ᵀ * (centeringMatrix n * Φᵀ * (WRF * D))
      = Dᵀ * ((centeringMatrix n * Φᵀ * WRF)ᵀ * (centeringMatrix n * Φᵀ * WRF)) * D := by
        rw [← Matrix.mul_assoc, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = Dᵀ * D := by rw [hfeas, Matrix.mul_one]
    _ = 1 := colSignAlign_transpose_mul_self _ _

/-- **Repaired Theorem 1 (Sign-aligned Frobenius eigenvector form, `theo:perf_RF_TCA` L517–523)**:
Let `K = gaussianKernelMatrix σ X` be positive definite (`σ ≠ 0`), `γ > 0`, `1 ≤ m < n`,
`ε ∈ (0, 1]`, and let `δ > 0` lower-bound all `m` consecutive eigen-gaps
`δ ≤ λ_j(A_R) - λ_{j+1}(A_R)` (`0 ≤ j < m`), with scale-invariant relative eigen-gap
`Δ_rel = γ δ / ‖K‖₂` and conditioning factor `κ = (ℓᵀ ℓ) ‖K‖₂ / γ`.
For any measurable RF-TCA top-`m` eigenvector solver `W_RF(Ω) ∈ ℝ^{2N × m}` (columns of
`H Σ(Ω)ᵀ W_RF(Ω)` orthonormal and lying in the `j`-th ordered eigenspace of `A_RF(Ω)`),
whenever `N ≥ C m (2 + κ)² dim(K) log(n) / (Δ_rel² ε²)` (`C = 128`), there exists a globally
optimal TCA-feasible R-TCA solution `W_R ∈ ℝ^{n × m}` (satisfying the Lemma 2 vanilla-TCA loss
bracket) such that, with canonical column sign alignment
`W_RF_aligned(Ω) = W_RF(Ω) * colSignAlign (H Σ(Ω)ᵀ W_RF(Ω)) (H K W_R)`:
`E ‖H Σ(Ω)ᵀ W_RF_aligned(Ω) - H K W_R‖_F ≤ ε`. -/
theorem theo_perf_rf_tca_eigenvectors_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {N p n m : ℕ} (_hN : 1 ≤ N) (_hm0 : 1 ≤ m) (_hmn : m < n)
      {σ : ℝ} (_hσ : σ ≠ 0) (X : Matrix (Fin p) (Fin n) ℝ)
      (_hKpd : (gaussianKernelMatrix σ X).PosDef)
      (ℓ : Fin n → ℝ) {γ ε δ : ℝ} (_hγ : 0 < γ) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      (_hδ : 0 < δ)
      (WRF : Matrix (Fin N) (Fin p) ℝ → Matrix (Fin N ⊕ Fin N) (Fin m) ℝ)
      (_hWRF_meas : AEStronglyMeasurable WRF (rffMeasure N p σ))
      (_hWRF_feas : ∀ᵐ Ω ∂(rffMeasure N p σ), IsRfTcaFeasible (rffMatrix Ω X) (WRF Ω))
      (_hWRF_eig : ∀ᵐ Ω ∂(rffMeasure N p σ), ∀ j : Fin m,
        WithLp.toLp 2 (fun i : Fin n ↦ (centeringMatrix n * (rffMatrix Ω X)ᵀ * WRF Ω) i j) ∈
          Matrix.OrderedSVD.hermitianEigenSpan
            (rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ) {⟨(j : ℕ), by omega⟩}),
      let K := gaussianKernelMatrix σ X
      let hAR := rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian σ X) ℓ γ
      let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
      let Δrel := γ * δ / ‖K‖
      (∀ j : Fin m,
        δ ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ), by omega⟩ -
            Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ) + 1, by omega⟩) →
      C * (m : ℝ) * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) /
          (Δrel ^ 2 * ε ^ 2) ≤ (N : ℝ) →
      ∃ WR : Matrix (Fin n) (Fin m) ℝ,
        IsTcaFeasible K WR ∧
        (∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
          regularizedTcaLoss K ℓ γ WR ≤ regularizedTcaLoss K ℓ γ W) ∧
        (∀ {lamMin lamMax : ℝ} {Wmin Wmax : Matrix (Fin n) (Fin m) ℝ},
          (∀ i : Fin n, lamMin ≤ (gaussianKernelMatrix_isHermitian σ X).eigenvalues i) →
          (∀ i : Fin n, (gaussianKernelMatrix_isHermitian σ X).eigenvalues i ≤ lamMax) →
          IsTcaFeasible K Wmax →
          (∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
            vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ vanillaTcaLoss K ℓ (γ * lamMin) W) →
          vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ regularizedTcaLoss K ℓ γ WR ∧
            regularizedTcaLoss K ℓ γ WR ≤ vanillaTcaLoss K ℓ (γ * lamMax) Wmax) ∧
        ∫ Ω : Matrix (Fin N) (Fin p) ℝ,
          frobNorm (centeringMatrix n * (rffMatrix Ω X)ᵀ *
            (WRF Ω * colSignAlign (centeringMatrix n * (rffMatrix Ω X)ᵀ * WRF Ω)
              (centeringMatrix n * K * WR)) -
            centeringMatrix n * K * WR)
          ∂(rffMeasure N p σ) ≤ ε := by
  obtain ⟨C0, hC0pos, hcoro⟩ := coro_rf_tca_concentration_repaired
  refine ⟨8 * C0, by positivity,
    fun {N p n m} hN hm0 hmn {σ} hσ X hKpd ℓ {γ ε δ} hγ hε0 hε1 hδ
      WRF hWRF_meas hWRF_feas hWRF_eig hgap hNsuff ↦ ?_⟩
  let K := gaussianKernelMatrix σ X
  let hK := gaussianKernelMatrix_isHermitian σ X
  let hAR := rTcaOperator_isHermitian hK ℓ γ
  let κ := (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ
  let Δrel := γ * δ / ‖K‖
  have hn : 1 ≤ n := by omega
  have hKpos : 0 < ‖K‖ := norm_gaussianKernelMatrix_pos hn σ X
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_last : δ ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ -
      Matrix.OrderedSVD.hermitianEigVal hAR ⟨m, hmn⟩ := by
    have h := hgap ⟨m - 1, by omega⟩
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext (by dsimp; omega)
    simpa only [hidx] using h
  have hlam_m_nn : 0 ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨m, hmn⟩ :=
    (hermitianEigVal_rTcaOperator_bounds hKpd.posSemidef ℓ hγ ⟨m, hmn⟩).1
  have hlam_top_le : Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ ≤ γ⁻¹ * ‖K‖ :=
    (hermitianEigVal_rTcaOperator_bounds hKpd.posSemidef ℓ hγ ⟨m - 1, by omega⟩).2
  have hlam_pos : 0 < Matrix.OrderedSVD.hermitianEigVal hAR ⟨m - 1, by omega⟩ := by linarith
  have hΔpos : 0 < Δrel := by dsimp only [Δrel]; positivity
  have hΔle1 : Δrel ≤ 1 := by
    dsimp only [Δrel]
    rw [div_le_one hKpos]
    have hδle : δ ≤ γ⁻¹ * ‖K‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hδle hγ.le
    rwa [mul_inv_cancel_left₀ hγ.ne'] at hmul
  obtain ⟨WR, hWR_feas, hWR_opt, hWR_cols, _, _⟩ :=
    exists_optimal_rtca_solution hKpd ℓ hγ hm0 hmn hlam_pos
  refine ⟨WR, hWR_feas, hWR_opt, fun hmin hmax hWmax_feas hWmin_opt ↦
      rtca_optimal_loss_bracket hK hmin hmax ℓ hγ.le hWR_feas hWmax_feas hWmin_opt hWR_opt, ?_⟩
  let V : Matrix (Fin n) (Fin m) ℝ := centeringMatrix n * K * WR
  let U : Matrix (Fin N) (Fin p) ℝ → Matrix (Fin n) (Fin m) ℝ :=
    fun Ω ↦ centeringMatrix n * (rffMatrix Ω X)ᵀ * WRF Ω
  let Ual : Matrix (Fin N) (Fin p) ℝ → Matrix (Fin n) (Fin m) ℝ :=
    fun Ω ↦ centeringMatrix n * (rffMatrix Ω X)ᵀ * (WRF Ω * colSignAlign (U Ω) V)
  have hpt : ∀ᵐ Ω ∂(rffMeasure N p σ),
      frobNorm (Ual Ω - V) ≤
        (2 * Real.sqrt (2 * (m : ℝ)) / Δrel) *
          (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖) := by
    filter_upwards [hWRF_feas, hWRF_eig] with Ω hfeasΩ heigΩ
    let hARF := rfTcaOperator_isHermitian (rffMatrix Ω X) ℓ γ
    let E := rfTcaOperator (rffMatrix Ω X) ℓ γ - rTcaOperator K ℓ γ
    have hE : E.IsHermitian := hARF.sub hAR
    have hAE : rTcaOperator K ℓ γ + E = rfTcaOperator (rffMatrix Ω X) ℓ γ := by
      dsimp only [E]; abel
    have hUorth : (U Ω)ᵀ * U Ω = 1 :=
      (isRfTcaFeasible_iff_orthonormalCols (rffMatrix Ω X) (WRF Ω)).mp hfeasΩ
    have hVorth : Vᵀ * V = 1 :=
      (isTcaFeasible_iff_orthonormalCols hK.isSymm WR).mp hWR_feas
    have hcol_bound : ∀ j : Fin m,
        ‖WithLp.toLp 2 (fun i : Fin n ↦ (Ual Ω - V) i j)‖ ≤ 2 * Real.sqrt 2 * ‖E‖ / δ := by
      intro j
      let s : ℝ := if 0 ≤ (fun i : Fin n ↦ U Ω i j) ⬝ᵥ (fun i : Fin n ↦ V i j) then 1 else -1
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      let u0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ U Ω i j)
      let ual : EuclideanSpace ℝ (Fin n) := s • u0
      let vj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ V i j)
      have hcol_eq : WithLp.toLp 2 (fun i : Fin n ↦ (Ual Ω - V) i j) = ual - vj := by
        apply WithLp.ofLp_injective 2
        ext i
        have hmul : (centeringMatrix n * (rffMatrix Ω X)ᵀ * (WRF Ω * colSignAlign (U Ω) V)) i j =
            (U Ω * colSignAlign (U Ω) V) i j := by
          simp only [U, Matrix.mul_assoc]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.sub_apply, Ual, ual, u0, vj]
        rw [hmul, colSignAlign, Matrix.mul_diagonal]
        dsimp only [s]
        ring
      rw [hcol_eq]
      have hu0_norm : ‖u0‖ = 1 := by
        have h1 : ‖u0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h := congrFun (congrFun hUorth j) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq, u0] using h
        nlinarith [norm_nonneg u0]
      have hual_norm : ‖ual‖ = 1 := by
        dsimp only [ual]; rw [norm_smul, Real.norm_eq_abs, hs_abs, hu0_norm, mul_one]
      have hvj_norm : ‖vj‖ = 1 := by
        have h1 : ‖vj‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h := congrFun (congrFun hVorth j) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq, vj] using h
        nlinarith [norm_nonneg vj]
      have hinner_nn : 0 ≤ ⟪ual, vj⟫_ℝ := by
        have hdot : ⟪u0, vj⟫_ℝ = (fun i : Fin n ↦ U Ω i j) ⬝ᵥ (fun i : Fin n ↦ V i j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, u0, vj, mul_comm]
        dsimp only [ual]
        rw [inner_smul_left, conj_trivial, hdot]
        dsimp only [s]
        split_ifs with h
        · linarith
        · linarith
      have hvj_mem : vj ∈ Matrix.OrderedSVD.hermitianEigenSpan hAR {⟨(j : ℕ), by omega⟩} := by
        have hcol := hWR_cols j
        have hvj_eq : vj = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR).eigenvectorBasis
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨(j : ℕ), by omega⟩ := by
          apply WithLp.ofLp_injective 2
          simpa [vj, V] using hcol
        rw [hvj_eq, Matrix.OrderedSVD.hermitianEigenSpan_def]
        have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR
        exact (hsym.eigenvectorBasis_mem_eigenvectorSpan_iff
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨(j : ℕ), by omega⟩).mpr rfl
      have hual_mem : ual ∈
          Matrix.OrderedSVD.hermitianEigenSpan (hAR.add hE) {⟨(j : ℕ), by omega⟩} := by
        have hsp : Matrix.OrderedSVD.hermitianEigenSpan (hAR.add hE) {⟨(j : ℕ), by omega⟩} =
            Matrix.OrderedSVD.hermitianEigenSpan hARF {⟨(j : ℕ), by omega⟩} := by
          congr 1
        rw [hsp]
        exact Submodule.smul_mem _ s (heigΩ j)
      have hleft : ∀ h0 : 0 < (j : ℕ),
          δ ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ) - 1, by omega⟩ -
              Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ), by omega⟩ := by
        intro h0
        have h := hgap ⟨(j : ℕ) - 1, by omega⟩
        have hidx : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin n) = ⟨(j : ℕ), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa only [hidx] using h
      have hright : ∀ hlt : (j : ℕ) + 1 < n,
          δ ≤ Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ), by omega⟩ -
              Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ) + 1, hlt⟩ :=
        fun _ ↦ hgap j
      have hsin := davis_kahan_eigenvector_sinTheta hAR hE ⟨(j : ℕ), by omega⟩ hδ hleft hright
        hvj_norm hual_norm hvj_mem hual_mem
      have hsub := norm_sub_le_sqrt_two_mul_sinThetaVec hual_norm hvj_norm hinner_nn
      calc
        ‖ual - vj‖ ≤ Real.sqrt 2 * sinThetaVec ual vj := hsub
        _ ≤ Real.sqrt 2 * (2 * ‖E‖ / δ) := mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg 2)
        _ = 2 * Real.sqrt 2 * ‖E‖ / δ := by ring
    rw [frobNorm_eq_sqrt_sum_col_sq]
    have hsum_le : ∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ (Ual Ω - V) i j)‖ ^ 2 ≤
        (m : ℝ) * (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2 := by
      calc
        ∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ (Ual Ω - V) i j)‖ ^ 2
          ≤ ∑ _j : Fin m, (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hcol_bound j) 2
        _ = (m : ℝ) * (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2 := by simp
    have hsq : Real.sqrt ((m : ℝ) * (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2) =
        2 * Real.sqrt (2 * (m : ℝ)) * ‖E‖ / δ := by
      have h1 : (m : ℝ) * (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2 =
          (2 * Real.sqrt (2 * (m : ℝ)) * ‖E‖ / δ) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
        ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hE_le : ‖E‖ ≤ γ⁻¹ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ :=
      norm_rfTcaOperator_sub_rTcaOperator_le Ω X K ℓ hγ
    calc
      Real.sqrt (∑ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin n ↦ (Ual Ω - V) i j)‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * (2 * Real.sqrt 2 * ‖E‖ / δ) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = 2 * Real.sqrt (2 * (m : ℝ)) * ‖E‖ / δ := hsq
      _ ≤ 2 * Real.sqrt (2 * (m : ℝ)) *
            (γ⁻¹ * ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖) / δ := by
          gcongr
      _ = (2 * Real.sqrt (2 * (m : ℝ)) / Δrel) *
            (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖) := by
          dsimp only [Δrel]
          field_simp [hγ.ne', hδ.ne', hKpos.ne']
  have hWRF_ent : ∀ (r : Fin N ⊕ Fin N) (j : Fin m),
      AEStronglyMeasurable (fun Ω ↦ WRF Ω r j) (rffMeasure N p σ) := fun r j ↦
    (continuous_matrix_entry r j).comp_aestronglyMeasurable hWRF_meas
  have hrff_ent : ∀ (r : Fin N ⊕ Fin N) (i : Fin n),
      Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffMatrix Ω X r i := fun r i ↦ by
    have hΩ : ∀ (k : Fin N) (a : Fin p), Continuous fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ Ω k a :=
      fun k a ↦ continuous_matrix_entry k a
    cases r with
    | inl k =>
      simp_rw [rffMatrix_inl_apply, Matrix.mul_apply]
      fun_prop
    | inr k =>
      simp_rw [rffMatrix_inr_apply, Matrix.mul_apply]
      fun_prop
  have hU_ent : ∀ (i : Fin n) (j : Fin m),
      AEStronglyMeasurable (fun Ω ↦ U Ω i j) (rffMeasure N p σ) := fun i j ↦ by
    simp_rw [U, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun Ω ↦ ∑ k : Fin n, centeringMatrix n i k * rffMatrix Ω X r k)
        (rffMeasure N p σ) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      exact (continuous_const.mul (hrff_ent r k)).aestronglyMeasurable
    exact h1.mul (hWRF_ent r j)
  have hs_meas : ∀ j : Fin m,
      AEStronglyMeasurable (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦
        if 0 ≤ (fun i : Fin n ↦ U Ω i j) ⬝ᵥ (fun i : Fin n ↦ V i j) then (1 : ℝ) else -1)
        (rffMeasure N p σ) := fun j ↦ by
    have hdot : AEStronglyMeasurable
        (fun Ω ↦ (fun i : Fin n ↦ U Ω i j) ⬝ᵥ (fun i : Fin n ↦ V i j)) (rffMeasure N p σ) := by
      simp_rw [dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hU_ent i j).mul aestronglyMeasurable_const
    have hpiece : Measurable fun t : ℝ ↦ if (0 : ℝ) ≤ t then (1 : ℝ) else -1 :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact (hpiece.comp_aemeasurable hdot.aemeasurable).aestronglyMeasurable
  have hUal_meas : AEStronglyMeasurable (fun Ω ↦ frobNorm (Ual Ω - V)) (rffMeasure N p σ) := by
    have heq : (fun Ω ↦ frobNorm (Ual Ω - V)) = fun Ω ↦
        Real.sqrt (∑ i : Fin n, ∑ j : Fin m,
          (U Ω i j * (if 0 ≤ (fun a : Fin n ↦ U Ω a j) ⬝ᵥ (fun a : Fin n ↦ V a j)
            then (1 : ℝ) else -1) - V i j) ^ 2) := by
      ext Ω
      rw [frobNorm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : Ual Ω i j = (U Ω * colSignAlign (U Ω) V) i j := by
        simp only [Ual, U, Matrix.mul_assoc]
      simp only [Matrix.sub_apply, hmul, colSignAlign, Matrix.mul_diagonal]
    rw [heq]
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    exact (((hU_ent i j).mul (hs_meas j)).sub aestronglyMeasurable_const).pow 2
  let g : Matrix (Fin N) (Fin p) ℝ → ℝ := fun Ω ↦
    (2 * Real.sqrt (2 * (m : ℝ)) / Δrel) *
      (‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖)
  have hg_int : Integrable g (rffMeasure N p σ) :=
    ((integrable_norm_schurTcaKernel_sub hN σ X hKpd.posSemidef ℓ hγ).div_const ‖K‖).const_mul _
  have hUal_int : Integrable (fun Ω ↦ frobNorm (Ual Ω - V)) (rffMeasure N p σ) :=
    Integrable.mono' hg_int hUal_meas (by
      filter_upwards [hpt] with Ω hΩ
      rw [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _)]
      exact hΩ)
  let ε₁ : ℝ := ε * Δrel / (2 * Real.sqrt (2 * (m : ℝ)))
  have hsqrt2m_ge1 : 1 ≤ Real.sqrt (2 * (m : ℝ)) := by
    rw [← Real.sqrt_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm0
    exact Real.sqrt_le_sqrt (by linarith)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₁_le1 : ε₁ ≤ 1 := by
    dsimp only [ε₁]
    rw [div_le_one (by positivity)]
    nlinarith
  have hNsuff₁ : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε₁ ^ 2 ≤ (N : ℝ) := by
    have heq : C0 * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) / ε₁ ^ 2 =
        8 * C0 * (m : ℝ) * (2 + κ) ^ 2 * intrinsicDim K * Real.log (n : ℝ) /
          (Δrel ^ 2 * ε ^ 2) := by
      dsimp only [ε₁]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hε0.ne', hΔpos.ne']
      ring
    rw [heq]
    exact hNsuff
  have hcoro_bd := hcoro hN hn hσ X ℓ hγ hε₁_pos hε₁_le1 hNsuff₁
  calc
    ∫ Ω : Matrix (Fin N) (Fin p) ℝ, frobNorm (Ual Ω - V) ∂(rffMeasure N p σ)
      ≤ ∫ Ω : Matrix (Fin N) (Fin p) ℝ, g Ω ∂(rffMeasure N p σ) :=
        MeasureTheory.integral_mono_ae hUal_int hg_int hpt
    _ = (2 * Real.sqrt (2 * (m : ℝ)) / Δrel) *
          ((∫ Ω : Matrix (Fin N) (Fin p) ℝ,
              ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖
              ∂(rffMeasure N p σ)) / ‖K‖) := by
        dsimp only [g]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
    _ ≤ (2 * Real.sqrt (2 * (m : ℝ)) / Δrel) * ε₁ :=
        mul_le_mul_of_nonneg_left hcoro_bd (by positivity)
    _ = ε := by dsimp only [ε₁]; field_simp [hΔpos.ne', (Real.sqrt_pos.mpr (by positivity)).ne']

end RepairedTheorem1

end Papers.arxiv_2311_04686
