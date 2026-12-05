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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2311_04686.Defs
public import Papers.arxiv_2311_04686.GoldenThompson
public import Papers.arxiv_2311_04686.LinearAlgebra

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Ahlswede–Winter i.i.d. Matrix Bernstein and Theorem 2 (`arXiv:2311.04686`)

Using the Golden–Thompson inequality from `GoldenThompson.lean`, this module proves:

* **Ahlswede–Winter i.i.d. Matrix Bernstein expectation bound**
  (`matrix_bernstein_iid_expectation`):
  `E ‖∑_{r < N} Z_r‖₂ ≤ √(2 N V log(2 n)) + (L / 3) log(2 n)` for bounded centered symmetric
  i.i.d. random matrices.
* **Theorem 2 (`theo_rff_approx_spectral`, `theo:RFF_approx_spectral`)**:
  `E ‖Σᵀ Σ - K‖₂ ≤ C (√((n log n / N) ‖K‖₂) + n log n / N)` with explicit universal constant
  `C = 2` for all `N ≥ 1`, `n ≥ 1`, `σ ≠ 0`.
* **Relative-error corollary (`rff_approx_relative_spectral`, `eq` L583)**:
  `E ‖Σᵀ Σ - K‖₂ / ‖K‖₂ ≤ ε` whenever `N ≥ C' dim(K) log n / ε²` (`C' = 16`, `0 < ε ≤ 1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2311_04686

/-! ### 1. Matrix Continuity and Continuous Linear Functionals -/

section Helpers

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

/-- Entrywise evaluation of `NormedSpace.exp` on `Fin n → ℝ`. -/
private lemma exp_pi_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    NormedSpace.exp v i = Real.exp (v i) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) v).map
    (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℝ) i) (continuous_apply i)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (v i)
  rw [Real.exp_eq_exp_ℝ]
  exact h1.unique (by simpa [Function.comp_def] using h2)

/-- Continuous linear map `M ↦ (A * M).trace` on `Matrix (Fin n) (Fin n) ℝ`. -/
private def traceMulCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (A * M).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by simp }
    ((n : ℝ) * ‖A‖)
    fun M ↦ by
      have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (A * M)
      rw [Fintype.card_fin] at h1
      calc
        ‖(A * M).trace‖ ≤ (n : ℝ) * ‖A * M‖ := h1
        _ ≤ (n : ℝ) * (‖A‖ * ‖M‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le A M) (Nat.cast_nonneg n)
        _ = (n : ℝ) * ‖A‖ * ‖M‖ := by ring

/-- Continuous linear map `M ↦ M i j` on `Matrix (Fin n) (Fin n) ℝ`. -/
private def entryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

/-- Continuous linear map `M ↦ v ⬝ᵥ (M *ᵥ v)` on `Matrix (Fin n) (Fin n) ℝ`. -/
private def quadFormCLM {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; simp }
    (v ⬝ᵥ v)
    fun M ↦ by
      change ‖v ⬝ᵥ (M *ᵥ v)‖ ≤ (v ⬝ᵥ v) * ‖M‖
      simpa [Real.norm_eq_abs, mul_comm] using abs_dotProduct_mulVec_le_norm M v

/-- Continuity of `NormedSpace.exp` on `Matrix (Fin n) (Fin n) ℝ` under `L2Operator`. -/
private lemma continuous_matrix_exp (n : ℕ) :
    Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous

end Helpers

/-! ### 2. Scalar & Matrix Bernstein MGF Bounds and Ahlswede–Winter Inequality -/

section MatrixBernstein

/-- Bernstein cumulant factor `ψ(L, θ) = (θ² / 2) / (1 - θ L / 3)`. -/
private def bernsteinPsi (L θ : ℝ) : ℝ :=
  (θ ^ 2 / 2) / (1 - θ * L / 3)

/-- Elementary factorial lower bound `(k + 2)! ≥ 2 * 3 ^ k` for all `k : ℕ`. -/
private lemma two_mul_three_pow_le_factorial (k : ℕ) :
    2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]
    nlinarith

/-- Scalar Bernstein MGF inequality:
for `L > 0`, `0 < θ`, `θ * L < 3`, and `|x| ≤ L`,
`exp(θ x) ≤ 1 + θ x + ψ(L, θ) x²`. -/
private lemma exp_le_one_add_add_bernstein {L θ x : ℝ} (hL : 0 < L) (hθ : 0 < θ)
    (hθL : θ * L < 3) (hx : |x| ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + bernsteinPsi L θ * x ^ 2 := by
  have hsum : Summable (fun k : ℕ ↦ (θ * x) ^ k / (k.factorial : ℝ)) := by
    simpa [div_eq_inv_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (θ * x))
  have hexp : Real.exp (θ * x) = ∑' k : ℕ, (θ * x) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, (θ * x) ^ i / (i.factorial : ℝ) = 1 + θ * x := by
    simp [Finset.sum_range_succ]
  rw [h01] at hsplit
  rw [hexp, ← hsplit]
  have hr_nn : 0 ≤ θ * L / 3 := by positivity
  have hr_lt1 : θ * L / 3 < 1 := by linarith
  have hgeo : HasSum (fun k : ℕ ↦ (θ ^ 2 * x ^ 2 / 2) * (θ * L / 3) ^ k)
      ((θ ^ 2 * x ^ 2 / 2) * (1 - θ * L / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nn hr_lt1).mul_left (θ ^ 2 * x ^ 2 / 2)
  have htail_le : ∑' k : ℕ, (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
      (θ ^ 2 * x ^ 2 / 2) * (1 - θ * L / 3)⁻¹ := by
    have hsum_tail : Summable (fun k : ℕ ↦ (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
      (summable_nat_add_iff 2).mpr hsum
    rw [← hgeo.tsum_eq]
    refine hsum_tail.tsum_le_tsum (fun k ↦ ?_) hgeo.summable
    have hfact : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial k
    have habs : (θ * x) ^ (k + 2) ≤ (θ * |x|) ^ (k + 2) := by
      calc
        (θ * x) ^ (k + 2) ≤ |(θ * x) ^ (k + 2)| := le_abs_self _
        _ = |θ * x| ^ (k + 2) := abs_pow _ _
        _ = (θ * |x|) ^ (k + 2) := by rw [abs_mul, abs_of_pos hθ]
    have hpowL : (θ * |x|) ^ k ≤ (θ * L) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx hθ.le) k
    have hnum : (θ * x) ^ (k + 2) ≤ θ ^ 2 * x ^ 2 * (θ * L) ^ k := by
      calc
        (θ * x) ^ (k + 2) ≤ (θ * |x|) ^ (k + 2) := habs
        _ = θ ^ 2 * |x| ^ 2 * (θ * |x|) ^ k := by rw [pow_add]; ring
        _ = θ ^ 2 * x ^ 2 * (θ * |x|) ^ k := by rw [sq_abs]
        _ ≤ θ ^ 2 * x ^ 2 * (θ * L) ^ k := mul_le_mul_of_nonneg_left hpowL (by positivity)
    calc
      (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ (θ ^ 2 * x ^ 2 * (θ * L) ^ k) / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (θ ^ 2 * x ^ 2 * (θ * L) ^ k) / (2 * 3 ^ k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
      _ = (θ ^ 2 * x ^ 2 / 2) * (θ * L / 3) ^ k := by rw [div_pow]; ring
  have hpsi : (θ ^ 2 * x ^ 2 / 2) * (1 - θ * L / 3)⁻¹ = bernsteinPsi L θ * x ^ 2 := by
    dsimp only [bernsteinPsi]; ring
  linarith

/-- Matrix Bernstein MGF inequality in the Loewner order:
if `Z ∈ ℝ^{n × n}` is symmetric with `‖Z‖ ≤ L` (`L > 0`), `0 < θ`, and `θ * L < 3`, then
`exp(θ • Z) ≤ 1 + θ • Z + ψ(L, θ) • (Z * Z)`. -/
private lemma exp_smul_le_of_norm_le {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) {L θ : ℝ} (hL : 0 < L) (hZL : ‖Z‖ ≤ L) (hθ : 0 < θ) (hθL : θ * L < 3) :
    NormedSpace.exp (θ • Z) ≤
      (1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z + bernsteinPsi L θ • (Z * Z) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hZ.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  have hUunit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU1
  have hZeq : Z = U * Matrix.diagonal hZ.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hZ.spectral_theorem
  have hsm : θ • Z = U * Matrix.diagonal (fun i ↦ θ * hZ.eigenvalues i) * star U := by
    conv_lhs => rw [hZeq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  have hexpZ : NormedSpace.exp (θ • Z) =
      U * Matrix.diagonal (fun i ↦ Real.exp (θ * hZ.eigenvalues i)) * star U := by
    have hsm' : θ • Z = U * Matrix.diagonal (fun i ↦ θ * hZ.eigenvalues i) * U⁻¹ := by
      rwa [hUinv]
    rw [hsm', Matrix.exp_conj U _ hUunit, hUinv, Matrix.exp_diagonal]
    have hdiag : Matrix.diagonal (NormedSpace.exp fun i ↦ θ * hZ.eigenvalues i) =
        Matrix.diagonal (fun i ↦ Real.exp (θ * hZ.eigenvalues i)) :=
      congrArg Matrix.diagonal (funext fun i ↦ exp_pi_apply _ i)
    rw [hdiag]
  have hZ2 : Z * Z = U * Matrix.diagonal (fun i ↦ hZ.eigenvalues i ^ 2) * star U := by
    conv_lhs => rw [hZeq]
    calc
      U * Matrix.diagonal hZ.eigenvalues * star U * (U * Matrix.diagonal hZ.eigenvalues * star U)
        = U * (Matrix.diagonal hZ.eigenvalues * (star U * U) *
            Matrix.diagonal hZ.eigenvalues) * star U := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hZ.eigenvalues i ^ 2) * star U := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd : Matrix.diagonal (fun i ↦ hZ.eigenvalues i * hZ.eigenvalues i) =
              Matrix.diagonal (fun i ↦ hZ.eigenvalues i ^ 2) :=
            congrArg Matrix.diagonal (funext fun i ↦ (sq _).symm)
          rw [hd]
  have hrhs : (1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z + bernsteinPsi L θ • (Z * Z) =
      U * Matrix.diagonal (fun i ↦
        1 + θ * hZ.eigenvalues i + bernsteinPsi L θ * hZ.eigenvalues i ^ 2) * star U := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * star U := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
    have h3 : bernsteinPsi L θ • (Z * Z) =
        U * Matrix.diagonal (fun i ↦ bernsteinPsi L θ * hZ.eigenvalues i ^ 2) * star U := by
      conv_lhs => rw [hZ2]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
    rw [h1, hsm, h3]
    simp only [← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.diagonal_add]
  rw [Matrix.le_iff, hrhs, hexpZ]
  have hsub : U * Matrix.diagonal (fun i ↦
        1 + θ * hZ.eigenvalues i + bernsteinPsi L θ * hZ.eigenvalues i ^ 2) * star U -
      U * Matrix.diagonal (fun i ↦ Real.exp (θ * hZ.eigenvalues i)) * star U =
      U * Matrix.diagonal (fun i ↦
        1 + θ * hZ.eigenvalues i + bernsteinPsi L θ * hZ.eigenvalues i ^ 2 -
          Real.exp (θ * hZ.eigenvalues i)) * Uᴴ := by
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
    rfl
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hle : |hZ.eigenvalues i| ≤ L := by
    have h1 : ‖hZ.eigenvalues i‖ ≤ ‖hZ.eigenvalues‖ := norm_le_pi_norm hZ.eigenvalues i
    rw [← hZ.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
    exact le_trans h1 hZL
  exact sub_nonneg.mpr (exp_le_one_add_add_bernstein hL hθ hθL hle)

/-- Exponential spectral-norm domination by the two-sided matrix exponential trace:
for symmetric `Y ∈ ℝ^{n × n}` (`n ≥ 1`) and `θ ≥ 0`,
`exp(θ ‖Y‖) ≤ tr(exp(θ • Y)) + tr(exp(-(θ • Y)))`. -/
private lemma exp_smul_norm_le_trace_exp_add_neg {n : ℕ} (hn : 1 ≤ n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian) (θ : ℝ) :
    Real.exp (θ * ‖Y‖) ≤
      (NormedSpace.exp (θ • Y)).trace + (NormedSpace.exp (-(θ • Y))).trace := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let U : Matrix (Fin n) (Fin n) ℝ := (hY.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hUunit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hU1, Matrix.det_one])
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU1
  have hYeq : Y = U * Matrix.diagonal hY.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hY.spectral_theorem
  have htr : ∀ c : ℝ, (NormedSpace.exp (c • Y)).trace =
      ∑ i : Fin n, Real.exp (c * hY.eigenvalues i) := fun c ↦ by
    have hsm : c • Y = U * Matrix.diagonal (fun i ↦ c * hY.eigenvalues i) * U⁻¹ := by
      rw [hUinv]
      conv_lhs => rw [hYeq]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
    rw [hsm, Matrix.exp_conj U _ hUunit, hUinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul, Matrix.exp_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ exp_pi_apply _ i
  rw [show -(θ • Y) = (-θ) • Y by rw [neg_smul], htr θ, htr (-θ)]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ ‖hY.eigenvalues j‖₊)
  have hnormY : ‖Y‖ = |hY.eigenvalues i₀| := by
    rw [hY.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def,
      ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀]
    simp [Real.norm_eq_abs]
  rw [hnormY]
  rcases le_or_gt 0 (hY.eigenvalues i₀) with hge | hlt
  · rw [abs_of_nonneg hge]
    have h1 : Real.exp (θ * hY.eigenvalues i₀) ≤ ∑ i : Fin n, Real.exp (θ * hY.eigenvalues i) :=
      Finset.single_le_sum (f := fun i ↦ Real.exp (θ * hY.eigenvalues i))
        (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have h2 : 0 ≤ ∑ i : Fin n, Real.exp (-θ * hY.eigenvalues i) :=
      Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    linarith
  · rw [abs_of_neg hlt]
    have h1 : Real.exp (θ * -hY.eigenvalues i₀) ≤
        ∑ i : Fin n, Real.exp (-θ * hY.eigenvalues i) := by
      rw [show θ * -hY.eigenvalues i₀ = -θ * hY.eigenvalues i₀ by ring]
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (-θ * hY.eigenvalues i))
        (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have h2 : 0 ≤ ∑ i : Fin n, Real.exp (θ * hY.eigenvalues i) :=
      Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    linarith

/-- Single-step Golden–Thompson MGF recursion for one bounded centered symmetric random matrix. -/
private lemma integral_trace_exp_add_smul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_sym : ∀ ω, (Z ω).IsHermitian)
    {L V θ : ℝ} (hL : 0 < L) (hZL : ∀ ω, ‖Z ω‖ ≤ L)
    (hmean : ∫ ω, Z ω ∂μ = 0)
    (hvar : ∫ ω, Z ω * Z ω ∂μ ≤ V • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hθ : 0 < θ) (hθL : θ * L < 3)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∫ ω, (NormedSpace.exp (A + θ • Z ω)).trace ∂μ ≤
      Real.exp (bernsteinPsi L θ * V) * (NormedSpace.exp A).trace := by
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ_meas L (Eventually.of_forall hZL)
  have hZ2_meas : AEStronglyMeasurable (fun ω ↦ Z ω * Z ω) μ := hZ_meas.mul hZ_meas
  have hZ2_int : Integrable (fun ω ↦ Z ω * Z ω) μ :=
    Integrable.of_bound hZ2_meas (L ^ 2) (Eventually.of_forall fun ω ↦ by
      calc ‖Z ω * Z ω‖ ≤ ‖Z ω‖ * ‖Z ω‖ := norm_mul_le _ _
        _ ≤ L * L := mul_le_mul (hZL ω) (hZL ω) (norm_nonneg _) hL.le
        _ = L ^ 2 := by ring)
  have hlhs_int : Integrable (fun ω ↦ (NormedSpace.exp (A + θ • Z ω)).trace) μ := by
    let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (NormedSpace.exp (A + θ • M)).trace) :=
      ((traceMulCLM (1 : Matrix (Fin n) (Fin n) ℝ)).continuous.comp
        ((continuous_matrix_exp n).comp
          ((continuous_const (y := A)).add ((continuous_const (y := θ)).smul continuous_id)))).congr
        fun M ↦ by simp [traceMulCLM]
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hZ_meas)
      ((n : ℝ) * Real.exp (‖A‖ + θ * L)) (Eventually.of_forall fun ω ↦ ?_)
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (NormedSpace.exp (A + θ • Z ω))
    rw [Fintype.card_fin] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have h2 := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
      (A + θ • Z ω)
    refine le_trans h2 (Real.exp_le_exp.mpr ?_)
    calc
      ‖A + θ • Z ω‖ ≤ ‖A‖ + ‖θ • Z ω‖ := norm_add_le _ _
      _ = ‖A‖ + θ * ‖Z ω‖ := by rw [norm_smul, Real.norm_of_nonneg hθ.le]
      _ ≤ ‖A‖ + θ * L := by gcongr; exact hZL ω
  have h1_int : Integrable (fun ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
      bernsteinPsi L θ • (Z ω * Z ω)) μ :=
    ((integrable_const _).add (hZ_int.smul θ)).add (hZ2_int.smul (bernsteinPsi L θ))
  have hrhs_int : Integrable (fun ω ↦
      (NormedSpace.exp A * ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
        bernsteinPsi L θ • (Z ω * Z ω))).trace) μ :=
    (traceMulCLM (NormedSpace.exp A)).integrable_comp h1_int
  have hpoint : ∀ ω, (NormedSpace.exp (A + θ • Z ω)).trace ≤
      (NormedSpace.exp A * ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
        bernsteinPsi L θ • (Z ω * Z ω))).trace := fun ω ↦ by
    have hgt := golden_thompson hA ((hZ_sym ω).smul (IsSelfAdjoint.all θ))
    have hmgf := exp_smul_le_of_norm_le (hZ_sym ω) hL (hZL ω) hθ hθL
    have hdiff_nn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
        bernsteinPsi L θ • (Z ω * Z ω) - NormedSpace.exp (θ • Z ω) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.le_iff.mp hmgf
    have htr_nn := hA.trace_exp_mul_nonneg hdiff_nn
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at htr_nn
    exact le_trans hgt htr_nn
  have hint_le : ∫ ω, (NormedSpace.exp (A + θ • Z ω)).trace ∂μ ≤
      ∫ ω, (NormedSpace.exp A * ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
        bernsteinPsi L θ • (Z ω * Z ω))).trace ∂μ :=
    integral_mono hlhs_int hrhs_int hpoint
  have hcomm := (traceMulCLM (NormedSpace.exp A)).integral_comp_comm h1_int
  have hlin : ∫ ω, ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
      bernsteinPsi L θ • (Z ω * Z ω)) ∂μ =
      (1 : Matrix (Fin n) (Fin n) ℝ) + bernsteinPsi L θ • ∫ ω, Z ω * Z ω ∂μ := by
    have hadd1 := integral_add
      (f := fun ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω)
      (g := fun ω ↦ bernsteinPsi L θ • (Z ω * Z ω))
      ((integrable_const _).add (hZ_int.smul θ)) (hZ2_int.smul (bernsteinPsi L θ))
    have hadd2 := integral_add
      (f := fun _ : Ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      (g := fun ω ↦ θ • Z ω) (integrable_const _) (hZ_int.smul θ)
    rw [hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_smul, integral_smul,
      hmean, smul_zero, add_zero]
  have hrhs_eval : ∫ ω, (NormedSpace.exp A * ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • Z ω +
      bernsteinPsi L θ • (Z ω * Z ω))).trace ∂μ =
      (NormedSpace.exp A).trace +
        bernsteinPsi L θ * (NormedSpace.exp A * ∫ ω, Z ω * Z ω ∂μ).trace := by
    change ∫ ω, traceMulCLM (NormedSpace.exp A) _ ∂μ = _
    rw [hcomm, hlin]
    simp [traceMulCLM, Matrix.mul_add]
  have hpsi_nn : 0 ≤ bernsteinPsi L θ := by
    dsimp only [bernsteinPsi]
    have hden : 0 < 1 - θ * L / 3 := by linarith
    positivity
  have hvar_tr : (NormedSpace.exp A * ∫ ω, Z ω * Z ω ∂μ).trace ≤
      V * (NormedSpace.exp A).trace := by
    have hnn : 0 ≤ V • (1 : Matrix (Fin n) (Fin n) ℝ) - ∫ ω, Z ω * Z ω ∂μ := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.le_iff.mp hvar
    have htr := hA.trace_exp_mul_nonneg hnn
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at htr
    exact htr
  have hexp_tr_nn : 0 ≤ (NormedSpace.exp A).trace := by
    simpa [Matrix.mul_one] using
      hA.trace_exp_mul_nonneg (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
  have hstep1 : ∫ ω, (NormedSpace.exp (A + θ • Z ω)).trace ∂μ ≤
      (1 + bernsteinPsi L θ * V) * (NormedSpace.exp A).trace := by
    rw [hrhs_eval] at hint_le
    nlinarith [mul_le_mul_of_nonneg_left hvar_tr hpsi_nn]
  exact le_trans hstep1 (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (bernsteinPsi L θ * V)]) hexp_tr_nn)

/-- Coordinate projection `y ↦ y r` is quasi-measure-preserving from `Measure.pi (fun _ ↦ μ)` to
`μ` for any probability measure `μ`. -/
private lemma qmp_pi_eval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (r : Fin N) :
    QuasiMeasurePreserving (fun y : Fin N → Ω ↦ y r) (Measure.pi fun _ : Fin N ↦ μ) μ := by
  refine ⟨(measurable_pi_apply r).aemeasurable, ?_⟩
  have hmap := Measure.pi_map_eval (μ := fun _ : Fin N ↦ μ) r
  change Measure.map (Function.eval r) (Measure.pi fun _ : Fin N ↦ μ) ≪ μ
  rw [hmap]
  simp only [measure_univ, Finset.prod_const_one, one_smul]
  exact Measure.AbsolutelyContinuous.refl μ

/-- Inductive `N`-step Ahlswede–Winter MGF bound for `N` i.i.d. bounded centered symmetric random
matrices under `Measure.pi (fun _ : Fin N ↦ μ)`. -/
private lemma integral_trace_exp_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_sym : ∀ ω, (Z ω).IsHermitian)
    {L V θ : ℝ} (hL : 0 < L) (hZL : ∀ ω, ‖Z ω‖ ≤ L)
    (hmean : ∫ ω, Z ω ∂μ = 0)
    (hvar : ∫ ω, Z ω * Z ω ∂μ ≤ V • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hθ : 0 < θ) (hθL : θ * L < 3) :
    ∀ N : ℕ,
      ∫ ω : Fin N → Ω, (NormedSpace.exp (θ • ∑ r : Fin N, Z (ω r))).trace
          ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        (n : ℝ) * Real.exp ((N : ℝ) * bernsteinPsi L θ * V) := by
  intro N
  induction N with
  | zero =>
    simp [NormedSpace.exp_zero, Matrix.trace_one, probReal_univ]
  | succ N ih =>
    let μN : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
    have hsucc := TauCeti.integral_pi_succ (fun _ : Fin (N + 1) ↦ μ)
      (fun ω : Fin (N + 1) → Ω ↦ (NormedSpace.exp (θ • ∑ r : Fin (N + 1), Z (ω r))).trace)
    rw [hsucc]
    have hfn : ∀ p : Ω × (Fin N → Ω),
        (NormedSpace.exp (θ • ∑ r : Fin (N + 1),
          Z (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Ω) 0).symm p) r))).trace =
        (NormedSpace.exp ((θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1)).trace := fun p ↦ by
      congr 2
      rw [Fin.sum_univ_succ, smul_add, add_comm]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hfn]
    have hprod_meas : AEStronglyMeasurable
        (fun p : Ω × (Fin N → Ω) ↦
          (NormedSpace.exp ((θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1)).trace)
        (μ.prod μN) := by
      have hm1 : AEStronglyMeasurable (fun p : Ω × (Fin N → Ω) ↦ Z p.1) (μ.prod μN) :=
        hZ_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst
      have hm_r : ∀ r : Fin N,
          AEStronglyMeasurable (fun p : Ω × (Fin N → Ω) ↦ Z (p.2 r)) (μ.prod μN) := fun r ↦
        hZ_meas.comp_quasiMeasurePreserving
          ((qmp_pi_eval r).comp MeasureTheory.Measure.quasiMeasurePreserving_snd)
      have hmsum : AEStronglyMeasurable
          (fun p : Ω × (Fin N → Ω) ↦ (θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1)
          (μ.prod μN) :=
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦ hm_r r).const_smul θ).add
          (hm1.const_smul θ)
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (NormedSpace.exp M).trace) :=
        ((traceMulCLM (1 : Matrix (Fin n) (Fin n) ℝ)).continuous.comp
          (continuous_matrix_exp n)).congr fun M ↦ by simp [traceMulCLM]
      exact hcont.comp_aestronglyMeasurable hmsum
    have hprod_int : Integrable
        (fun p : Ω × (Fin N → Ω) ↦
          (NormedSpace.exp ((θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1)).trace)
        (μ.prod μN) := by
      let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
      let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
      refine Integrable.of_bound hprod_meas ((n : ℝ) * Real.exp (θ * ((N + 1 : ℕ) : ℝ) * L))
        (Eventually.of_forall fun p ↦ ?_)
      have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
        (NormedSpace.exp ((θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1))
      rw [Fintype.card_fin] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      have h2 := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
        ((θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1)
      refine le_trans h2 (Real.exp_le_exp.mpr ?_)
      have hsum_le : ‖∑ r : Fin N, Z (p.2 r)‖ ≤ (N : ℝ) * L := by
        calc
          ‖∑ r : Fin N, Z (p.2 r)‖ ≤ ∑ r : Fin N, ‖Z (p.2 r)‖ := norm_sum_le _ _
          _ ≤ ∑ _r : Fin N, L := Finset.sum_le_sum fun r _ ↦ hZL (p.2 r)
          _ = (N : ℝ) * L := by simp
      calc
        ‖(θ • ∑ r : Fin N, Z (p.2 r)) + θ • Z p.1‖
          ≤ ‖θ • ∑ r : Fin N, Z (p.2 r)‖ + ‖θ • Z p.1‖ := norm_add_le _ _
        _ = θ * ‖∑ r : Fin N, Z (p.2 r)‖ + θ * ‖Z p.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.le]
        _ ≤ θ * ((N : ℝ) * L) + θ * L := by gcongr; exact hZL p.1
        _ = θ * ((N + 1 : ℕ) : ℝ) * L := by push_cast; ring
    rw [MeasureTheory.integral_prod_symm _ hprod_int]
    have hinner : ∀ y : Fin N → Ω,
        ∫ x : Ω, (NormedSpace.exp ((θ • ∑ r : Fin N, Z (y r)) + θ • Z x)).trace ∂μ ≤
          Real.exp (bernsteinPsi L θ * V) *
            (NormedSpace.exp (θ • ∑ r : Fin N, Z (y r))).trace := fun y ↦ by
      have hAsym : (θ • ∑ r : Fin N, Z (y r)).IsHermitian := by
        refine (Matrix.isHermitian_iff_isSymm.mpr ?_).smul (IsSelfAdjoint.all θ)
        rw [Matrix.IsSymm, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (hZ_sym (y r)).isSymm
      exact integral_trace_exp_add_smul_le hZ_meas hZ_sym hL hZL hmean hvar hθ hθL hAsym
    have htail_int : Integrable
        (fun y : Fin N → Ω ↦ (NormedSpace.exp (θ • ∑ r : Fin N, Z (y r))).trace) μN := by
      let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
      let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
      have hm_r : ∀ r : Fin N, AEStronglyMeasurable (fun y : Fin N → Ω ↦ Z (y r)) μN := fun r ↦
        hZ_meas.comp_quasiMeasurePreserving (qmp_pi_eval r)
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (NormedSpace.exp M).trace) :=
        ((traceMulCLM (1 : Matrix (Fin n) (Fin n) ℝ)).continuous.comp
          (continuous_matrix_exp n)).congr fun M ↦ by simp [traceMulCLM]
      refine Integrable.of_bound
        (hcont.comp_aestronglyMeasurable
          ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦ hm_r r).const_smul θ))
        ((n : ℝ) * Real.exp (θ * (N : ℝ) * L)) (Eventually.of_forall fun y ↦ ?_)
      have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
        (NormedSpace.exp (θ • ∑ r : Fin N, Z (y r)))
      rw [Fintype.card_fin] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      have h2 := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
        (θ • ∑ r : Fin N, Z (y r))
      refine le_trans h2 (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_of_nonneg hθ.le]
      calc
        θ * ‖∑ r : Fin N, Z (y r)‖ ≤ θ * ∑ r : Fin N, ‖Z (y r)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hθ.le
        _ ≤ θ * ∑ _r : Fin N, L :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hZL (y r)) hθ.le
        _ = θ * (N : ℝ) * L := by simp [mul_assoc]
    calc
      ∫ y : Fin N → Ω,
          (∫ x : Ω, (NormedSpace.exp ((θ • ∑ r : Fin N, Z (y r)) + θ • Z x)).trace ∂μ) ∂μN
        ≤ ∫ y : Fin N → Ω,
            (Real.exp (bernsteinPsi L θ * V) *
              (NormedSpace.exp (θ • ∑ r : Fin N, Z (y r))).trace) ∂μN :=
          integral_mono hprod_int.integral_prod_right (htail_int.const_mul _) hinner
      _ = Real.exp (bernsteinPsi L θ * V) *
            ∫ y : Fin N → Ω, (NormedSpace.exp (θ • ∑ r : Fin N, Z (y r))).trace ∂μN :=
          integral_const_mul _ _
      _ ≤ Real.exp (bernsteinPsi L θ * V) *
            ((n : ℝ) * Real.exp ((N : ℝ) * bernsteinPsi L θ * V)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = (n : ℝ) * Real.exp (((N + 1 : ℕ) : ℝ) * bernsteinPsi L θ * V) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; push_cast; ring

/-- **Ahlswede–Winter i.i.d. Matrix Bernstein Expectation Inequality**:
for `N ≥ 1` i.i.d. bounded centered real symmetric `n × n` random matrices (`n ≥ 1`, `‖Z‖ ≤ L`,
`E[Z] = 0`, `E[Z²] ≤ V I_n` with `L, V > 0`),
`E ‖∑_{r < N} Z_r‖₂ ≤ √(2 N V log(2 n)) + (L / 3) log(2 n)`. -/
theorem matrix_bernstein_iid_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_sym : ∀ ω, (Z ω).IsHermitian)
    {L V : ℝ} (hL : 0 < L) (hV : 0 < V) (hZL : ∀ ω, ‖Z ω‖ ≤ L)
    (hmean : ∫ ω, Z ω ∂μ = 0)
    (hvar : ∫ ω, Z ω * Z ω ∂μ ≤ V • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∫ ω : Fin N → Ω, ‖∑ r : Fin N, Z (ω r)‖ ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      Real.sqrt (2 * (N : ℝ) * V * Real.log (2 * (n : ℝ))) +
        (L / 3) * Real.log (2 * (n : ℝ)) := by
  let μN : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ μ
  let u : ℝ := Real.log (2 * (n : ℝ))
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  let v : ℝ := (N : ℝ) * V
  have hv_pos : 0 < v := mul_pos (Nat.cast_pos.mpr (by omega)) hV
  let θ : ℝ := Real.sqrt (2 * u) / (Real.sqrt v + (L / 3) * Real.sqrt (2 * u))
  have hden_pos : 0 < Real.sqrt v + (L / 3) * Real.sqrt (2 * u) := by positivity
  have hθ_pos : 0 < θ := div_pos (Real.sqrt_pos.mpr (by positivity)) hden_pos
  have hθL_lt3 : θ * L < 3 := by
    dsimp only [θ]
    have h1 : Real.sqrt (2 * u) * L / (Real.sqrt v + (L / 3) * Real.sqrt (2 * u)) =
        3 * ((L / 3) * Real.sqrt (2 * u)) / (Real.sqrt v + (L / 3) * Real.sqrt (2 * u)) := by ring
    rw [div_mul_eq_mul_div, h1, div_lt_iff₀ hden_pos]
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    linarith
  have hY_meas : AEStronglyMeasurable (fun ω : Fin N → Ω ↦ ∑ r : Fin N, Z (ω r)) μN :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦
      hZ_meas.comp_quasiMeasurePreserving (qmp_pi_eval r)
  have hY_bound : ∀ ω : Fin N → Ω, ‖∑ r : Fin N, Z (ω r)‖ ≤ (N : ℝ) * L := fun ω ↦ by
    calc
      ‖∑ r : Fin N, Z (ω r)‖ ≤ ∑ r : Fin N, ‖Z (ω r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin N, L := Finset.sum_le_sum fun r _ ↦ hZL (ω r)
      _ = (N : ℝ) * L := by simp
  have hf_int : Integrable (fun ω : Fin N → Ω ↦ θ * ‖∑ r : Fin N, Z (ω r)‖) μN :=
    Integrable.of_bound (hY_meas.norm.const_mul θ) (θ * ((N : ℝ) * L))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hθ_pos.le (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hY_bound ω) hθ_pos.le)
  have hexpf_int : Integrable (fun ω : Fin N → Ω ↦ Real.exp (θ * ‖∑ r : Fin N, Z (ω r)‖)) μN :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.norm.const_mul θ))
      (Real.exp (θ * ((N : ℝ) * L))) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_bound ω) hθ_pos.le))
  have hmgf_pos := integral_trace_exp_sum_le hZ_meas hZ_sym hL hZL hmean hvar hθ_pos hθL_lt3 N
  have hmgf_neg : ∫ ω : Fin N → Ω, (NormedSpace.exp (-(θ • ∑ r : Fin N, Z (ω r)))).trace ∂μN ≤
      (n : ℝ) * Real.exp ((N : ℝ) * bernsteinPsi L θ * V) := by
    have hneg_mean : ∫ ω, (-Z ω) ∂μ = 0 := by rw [integral_neg, hmean, neg_zero]
    have hneg_var : ∫ ω, (-Z ω) * (-Z ω) ∂μ ≤ V • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa using hvar
    have h := integral_trace_exp_sum_le hZ_meas.neg (fun ω ↦ (hZ_sym ω).neg) hL
      (fun ω ↦ by simpa using hZL ω) hneg_mean hneg_var hθ_pos hθL_lt3 N
    simpa [Finset.sum_neg_distrib, smul_neg] using h
  have htr_pos_int : Integrable
      (fun ω : Fin N → Ω ↦ (NormedSpace.exp (θ • ∑ r : Fin N, Z (ω r))).trace) μN := by
    let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (NormedSpace.exp M).trace) :=
      ((traceMulCLM (1 : Matrix (Fin n) (Fin n) ℝ)).continuous.comp
        (continuous_matrix_exp n)).congr fun M ↦ by simp [traceMulCLM]
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable (hY_meas.const_smul θ))
      ((n : ℝ) * Real.exp (θ * ((N : ℝ) * L))) (Eventually.of_forall fun ω ↦ ?_)
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (NormedSpace.exp (θ • ∑ r : Fin N, Z (ω r)))
    rw [Fintype.card_fin] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    refine le_trans (TauCeti.norm_exp_le_exp_norm
      (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)) _) (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
    exact mul_le_mul_of_nonneg_left (hY_bound ω) hθ_pos.le
  have htr_neg_int : Integrable
      (fun ω : Fin N → Ω ↦ (NormedSpace.exp (-(θ • ∑ r : Fin N, Z (ω r)))).trace) μN := by
    let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (NormedSpace.exp (-M)).trace) :=
      ((traceMulCLM (1 : Matrix (Fin n) (Fin n) ℝ)).continuous.comp
        ((continuous_matrix_exp n).comp continuous_neg)).congr fun M ↦ by simp [traceMulCLM]
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable (hY_meas.const_smul θ))
      ((n : ℝ) * Real.exp (θ * ((N : ℝ) * L))) (Eventually.of_forall fun ω ↦ ?_)
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
      (NormedSpace.exp (-(θ • ∑ r : Fin N, Z (ω r))))
    rw [Fintype.card_fin] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    refine le_trans (TauCeti.norm_exp_le_exp_norm
      (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)) _) (Real.exp_le_exp.mpr ?_)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    exact mul_le_mul_of_nonneg_left (hY_bound ω) hθ_pos.le
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexpf_int
  have hdom : ∫ ω : Fin N → Ω, Real.exp (θ * ‖∑ r : Fin N, Z (ω r)‖) ∂μN ≤
      2 * (n : ℝ) * Real.exp ((N : ℝ) * bernsteinPsi L θ * V) := by
    have hle := integral_mono hexpf_int (htr_pos_int.add htr_neg_int) fun ω ↦ by
      have hYsym : (∑ r : Fin N, Z (ω r)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (hZ_sym (ω r)).isSymm
      exact exp_smul_norm_le_trace_exp_add_neg hn hYsym θ
    simp only [Pi.add_apply] at hle
    rw [integral_add htr_pos_int htr_neg_int] at hle
    linarith
  have hlog : θ * ∫ ω : Fin N → Ω, ‖∑ r : Fin N, Z (ω r)‖ ∂μN ≤
      u + (N : ℝ) * bernsteinPsi L θ * V := by
    have hcomb : Real.exp (θ * ∫ ω : Fin N → Ω, ‖∑ r : Fin N, Z (ω r)‖ ∂μN) ≤
        Real.exp (u + (N : ℝ) * bernsteinPsi L θ * V) := by
      rw [Real.exp_add, Real.exp_log (by linarith), ← integral_const_mul]
      exact le_trans hjensen hdom
    exact Real.exp_le_exp.mp hcomb
  have hdiv : ∫ ω : Fin N → Ω, ‖∑ r : Fin N, Z (ω r)‖ ∂μN ≤
      u / θ + v * (θ / 2) / (1 - θ * L / 3) := by
    rw [← le_div_iff₀' hθ_pos] at hlog
    have hrhs_eq : (u + (N : ℝ) * bernsteinPsi L θ * V) / θ =
        u / θ + v * (θ / 2) / (1 - θ * L / 3) := by
      dsimp only [v, bernsteinPsi]
      have h1 : 1 - θ * L / 3 ≠ 0 := by linarith
      field_simp [hθ_pos.ne', h1]
    rwa [hrhs_eq] at hlog
  have hopt : u / θ + v * (θ / 2) / (1 - θ * L / 3) =
      Real.sqrt (2 * v * u) + (L / 3) * u := by
    have hsq2u : Real.sqrt (2 * u) * Real.sqrt (2 * u) = 2 * u :=
      Real.mul_self_sqrt (by positivity)
    have hsqv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
    have hsq_pos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by positivity)
    have hsqv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have h1sub : 1 - θ * L / 3 =
        Real.sqrt v / (Real.sqrt v + (L / 3) * Real.sqrt (2 * u)) := by
      dsimp only [θ]
      field_simp [hden_pos.ne']
      ring
    have hterm1 : u / θ = Real.sqrt (2 * u) * Real.sqrt v / 2 + (L / 3) * u := by
      dsimp only [θ]
      have hsq2u' : Real.sqrt (u * 2) * Real.sqrt (u * 2) = u * 2 := by
        rw [mul_comm u 2]; exact hsq2u
      field_simp [hden_pos.ne', hsq_pos.ne']
      nlinarith [hsq2u, hsq2u']
    have hterm2 : v * (θ / 2) / (1 - θ * L / 3) = Real.sqrt (2 * u) * Real.sqrt v / 2 := by
      rw [h1sub]
      dsimp only [θ]
      field_simp [hden_pos.ne', hsqv_pos.ne']
      nlinarith [hsqv]
    have hprod_sqrt : Real.sqrt (2 * u) * Real.sqrt v = Real.sqrt (2 * v * u) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hterm1, hterm2, ← hprod_sqrt]
    ring
  rw [hopt] at hdiv
  simpa [v, u, mul_assoc] using hdiv

end MatrixBernstein

/-! ### 3. Theorem 2 (`theo:RFF_approx_spectral`) and Relative Error Corollary -/

section Theorem2RFF

/-- For any real symmetric PSD matrix `A` with `‖A‖ ≤ M`, `A * A ≤ M • A`. -/
private lemma mul_self_le_smul_of_posSemidef_of_norm_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {M : ℝ} (hM : ‖A‖ ≤ M) :
    A * A ≤ M • A := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hAeq : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
  have hA2 : A * A = U * Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ 2) * star U := by
    conv_lhs => rw [hAeq]
    calc
      U * Matrix.diagonal hA.isHermitian.eigenvalues * star U *
          (U * Matrix.diagonal hA.isHermitian.eigenvalues * star U)
        = U * (Matrix.diagonal hA.isHermitian.eigenvalues * (star U * U) *
            Matrix.diagonal hA.isHermitian.eigenvalues) * star U := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ 2) * star U := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd : Matrix.diagonal (fun i ↦
              hA.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues i) =
              Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ 2) :=
            congrArg Matrix.diagonal (funext fun i ↦ (sq _).symm)
          rw [hd]
  have hMA : M • A = U * Matrix.diagonal (fun i ↦ M * hA.isHermitian.eigenvalues i) * star U := by
    conv_lhs => rw [hAeq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  rw [Matrix.le_iff]
  have hsub : M • A - A * A =
      U * Matrix.diagonal (fun i ↦
        M * hA.isHermitian.eigenvalues i - hA.isHermitian.eigenvalues i ^ 2) * Uᴴ := by
    rw [hMA, hA2]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
    rfl
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hnn : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hle : hA.isHermitian.eigenvalues i ≤ M := by
    have h1 : ‖hA.isHermitian.eigenvalues i‖ ≤ ‖hA.isHermitian.eigenvalues‖ :=
      norm_le_pi_norm _ i
    rw [← hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs, abs_of_nonneg hnn] at h1
    exact le_trans h1 hM
  nlinarith

/-- For every `ω : Fin p → ℝ` and `X : Matrix (Fin p) (Fin n) ℝ`, `rffAtomMatrix ω X ≤ n • 1`. -/
theorem rffAtomMatrix_le_card_smul_one {p n : ℕ} (ω : Fin p → ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    rffAtomMatrix ω X ≤ (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all (n : ℝ))).sub
      (rffAtomMatrix_posSemidef ω X).isHermitian, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  let c : Fin n → ℝ := fun i ↦ Real.cos (∑ k : Fin p, ω k * X k i)
  let s : Fin n → ℝ := fun i ↦ Real.sin (∑ k : Fin p, ω k * X k i)
  have hquad : v ⬝ᵥ (rffAtomMatrix ω X *ᵥ v) = (c ⬝ᵥ v) ^ 2 + (s ⬝ᵥ v) ^ 2 := by
    rw [rffAtomMatrix_eq_vecMulVec_add, Matrix.add_mulVec, dotProduct_add,
      Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      op_smul_eq_mul, op_smul_eq_mul, dotProduct_comm v c, dotProduct_comm v s, sq, sq]
  have hcs_c : (c ⬝ᵥ v) ^ 2 ≤ (c ⬝ᵥ c) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c v
  have hcs_s : (s ⬝ᵥ v) ^ 2 ≤ (s ⬝ᵥ s) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s v
  have htrig : c ⬝ᵥ c + s ⬝ᵥ s = (n : ℝ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib, ← sq, c, s, Real.cos_sq_add_sin_sq]
    simp
  rw [hquad]
  calc
    (c ⬝ᵥ v) ^ 2 + (s ⬝ᵥ v) ^ 2
      ≤ (c ⬝ᵥ c) * (v ⬝ᵥ v) + (s ⬝ᵥ s) * (v ⬝ᵥ v) := add_le_add hcs_c hcs_s
    _ = (c ⬝ᵥ c + s ⬝ᵥ s) * (v ⬝ᵥ v) := by ring
    _ = (n : ℝ) * (v ⬝ᵥ v) := by rw [htrig]

/-- Operator norm bound `‖rffAtomMatrix ω X‖ ≤ n`. -/
theorem norm_rffAtomMatrix_le {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    ‖rffAtomMatrix ω X‖ ≤ (n : ℝ) := by
  have hpsd := rffAtomMatrix_posSemidef ω X
  have hle := rffAtomMatrix_le_card_smul_one ω X
  apply norm_le_of_abs_dotProduct_mulVec_le hpsd.isHermitian (Nat.cast_nonneg n)
  intro u
  have h1 : 0 ≤ u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
  have h2 : u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) ≤ (n : ℝ) * (u ⬝ᵥ u) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hle)).2 u
    simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using h
  rw [abs_of_nonneg h1]
  exact h2

/-- Centered RFF atom norm bound `‖rffAtomMatrix ω X - gaussianKernelMatrix σ X‖ ≤ n`. -/
theorem norm_rffAtomMatrix_sub_gaussianKernel_le {p n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    ‖rffAtomMatrix ω X - gaussianKernelMatrix σ X‖ ≤ (n : ℝ) := by
  have hS := rffAtomMatrix_posSemidef ω X
  have hK := gaussianKernelMatrix_posSemidef_of_ne_zero hσ X
  have hK_norm : ‖gaussianKernelMatrix σ X‖ ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim (gaussianKernelMatrix σ X) 0, norm_zero]; simp
    · have hdim := one_le_intrinsicDim_gaussianKernelMatrix hn σ X
      rw [intrinsicDim_gaussianKernelMatrix, one_le_div (norm_gaussianKernelMatrix_pos hn σ X)]
        at hdim
      exact hdim
  apply norm_le_of_abs_dotProduct_mulVec_le (hS.isHermitian.sub hK.isHermitian)
    (Nat.cast_nonneg n)
  intro u
  have hS_nn : 0 ≤ u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 u
  have hK_nn : 0 ≤ u ⬝ᵥ (gaussianKernelMatrix σ X *ᵥ u) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK).2 u
  have hS_hi : u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) ≤ (n : ℝ) * (u ⬝ᵥ u) :=
    le_trans (le_abs_self _) (le_trans (abs_dotProduct_mulVec_le_norm _ u)
      (mul_le_mul_of_nonneg_right (norm_rffAtomMatrix_le ω X)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
  have hK_hi : u ⬝ᵥ (gaussianKernelMatrix σ X *ᵥ u) ≤ (n : ℝ) * (u ⬝ᵥ u) :=
    le_trans (le_abs_self _) (le_trans (abs_dotProduct_mulVec_le_norm _ u)
      (mul_le_mul_of_nonneg_right hK_norm
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
  rw [Matrix.sub_mulVec, dotProduct_sub, abs_le]
  constructor <;> linarith

/-- Exact matrix expectation `E[rffAtomMatrix ω X] = gaussianKernelMatrix σ X`. -/
theorem integral_rffAtomMatrix_eq_gaussianKernel {p n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    ∫ ω : Fin p → ℝ, rffAtomMatrix ω X ∂(rffRowMeasure p σ) = gaussianKernelMatrix σ X := by
  have hcont : Continuous (fun ω : Fin p → ℝ ↦ rffAtomMatrix ω X) :=
    continuous_matrix_of_entries fun i j ↦ by
      simp_rw [rffAtomMatrix_apply]
      fun_prop
  have hint : Integrable (fun ω : Fin p → ℝ ↦ rffAtomMatrix ω X) (rffRowMeasure p σ) :=
    Integrable.of_bound hcont.aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun ω ↦ norm_rffAtomMatrix_le ω X)
  ext i j
  have hcomm := (entryCLM i j).integral_comp_comm hint
  change entryCLM i j (∫ ω, rffAtomMatrix ω X ∂rffRowMeasure p σ) = _
  rw [← hcomm]
  have hpt : (fun ω : Fin p → ℝ ↦ entryCLM i j (rffAtomMatrix ω X)) =
      fun ω ↦ Real.cos (∑ k : Fin p, ω k * (X k i - X k j)) := by
    ext ω; exact rffAtomMatrix_apply ω X i j
  rw [hpt, gaussianKernelMatrix_apply]
  exact integral_cos_rffRowMeasure hσ (fun k ↦ X k i - X k j)

/-- Sharp **Theorem 2 (`theo:RFF_approx_spectral`)** expectation bound with explicit `log(2 n)`
constants:
`E ‖Σᵀ Σ - K‖₂ ≤ √(2 n ‖K‖₂ log(2 n) / N) + n log(2 n) / (3 N)` for all `n ≥ 1`, `N ≥ 1`,
`σ ≠ 0`. -/
theorem theo_rff_approx_spectral_sharp {N p n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Matrix (Fin p) (Fin n) ℝ) :
    let K := gaussianKernelMatrix σ X
    ∫ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ) ≤
      Real.sqrt (2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ)) +
        (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) := by
  dsimp only
  let K := gaussianKernelMatrix σ X
  let Z : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ rffAtomMatrix ω X - K
  have hK_psd : K.PosSemidef := gaussianKernelMatrix_posSemidef_of_ne_zero hσ X
  have hK_norm_pos : 0 < ‖K‖ := norm_gaussianKernelMatrix_pos hn σ X
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_cont : Continuous (fun ω : Fin p → ℝ ↦ rffAtomMatrix ω X) :=
    continuous_matrix_of_entries fun i j ↦ by
      simp_rw [rffAtomMatrix_apply]
      fun_prop
  have hZ_cont : Continuous Z := hS_cont.sub continuous_const
  have hZ_meas : AEStronglyMeasurable Z (rffRowMeasure p σ) := hZ_cont.aestronglyMeasurable
  have hZ_sym : ∀ ω, (Z ω).IsHermitian := fun ω ↦
    (rffAtomMatrix_posSemidef ω X).isHermitian.sub hK_psd.isHermitian
  have hZL : ∀ ω, ‖Z ω‖ ≤ (n : ℝ) := fun ω ↦ norm_rffAtomMatrix_sub_gaussianKernel_le hσ ω X
  have hS_int : Integrable (fun ω ↦ rffAtomMatrix ω X) (rffRowMeasure p σ) :=
    Integrable.of_bound hS_cont.aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun ω ↦ norm_rffAtomMatrix_le ω X)
  have hmean : ∫ ω, Z ω ∂(rffRowMeasure p σ) = 0 := by
    dsimp only [Z]
    rw [integral_sub hS_int (integrable_const K), integral_rffAtomMatrix_eq_gaussianKernel hσ X,
      integral_const, probReal_univ, one_smul, sub_self]
  have hvar : ∫ ω, Z ω * Z ω ∂(rffRowMeasure p σ) ≤
      ((n : ℝ) * ‖K‖) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hZ2_int : Integrable (fun ω ↦ Z ω * Z ω) (rffRowMeasure p σ) :=
      Integrable.of_bound (hZ_meas.mul hZ_meas) ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
        calc ‖Z ω * Z ω‖ ≤ ‖Z ω‖ * ‖Z ω‖ := norm_mul_le _ _
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul (hZL ω) (hZL ω) (norm_nonneg _) hn_pos.le
          _ = (n : ℝ) ^ 2 := by ring)
    have hS2_int : Integrable (fun ω ↦ rffAtomMatrix ω X * rffAtomMatrix ω X)
        (rffRowMeasure p σ) :=
      Integrable.of_bound (hS_cont.mul hS_cont).aestronglyMeasurable ((n : ℝ) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          calc ‖rffAtomMatrix ω X * rffAtomMatrix ω X‖
              ≤ ‖rffAtomMatrix ω X‖ * ‖rffAtomMatrix ω X‖ := norm_mul_le _ _
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul (norm_rffAtomMatrix_le ω X)
                (norm_rffAtomMatrix_le ω X) (norm_nonneg _) hn_pos.le
            _ = (n : ℝ) ^ 2 := by ring)
    have hSK_int : Integrable (fun ω ↦ rffAtomMatrix ω X * K) (rffRowMeasure p σ) :=
      Integrable.of_bound (hS_int.aestronglyMeasurable.mul aestronglyMeasurable_const)
        ((n : ℝ) * ‖K‖) (Eventually.of_forall fun ω ↦
          le_trans (norm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (norm_rffAtomMatrix_le ω X) (norm_nonneg K)))
    have hKS_int : Integrable (fun ω ↦ K * rffAtomMatrix ω X) (rffRowMeasure p σ) :=
      Integrable.of_bound (aestronglyMeasurable_const.mul hS_int.aestronglyMeasurable)
        (‖K‖ * (n : ℝ)) (Eventually.of_forall fun ω ↦
          le_trans (norm_mul_le _ _)
            (mul_le_mul_of_nonneg_left (norm_rffAtomMatrix_le ω X) (norm_nonneg K)))
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hE_sym : (∫ ω, Z ω * Z ω ∂(rffRowMeasure p σ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      rw [Matrix.transpose_apply]
      have h1 := (entryCLM j i).integral_comp_comm hZ2_int
      have h2 := (entryCLM i j).integral_comp_comm hZ2_int
      change entryCLM j i _ = entryCLM i j _
      rw [← h1, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hsq : (Z ω * Z ω).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, (hZ_sym ω).isSymm]
      exact congrFun (congrFun hsq i) j
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hE_sym, fun u ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hcomm := (quadFormCLM u).integral_comp_comm hZ2_int
    change quadFormCLM u (∫ ω, Z ω * Z ω ∂rffRowMeasure p σ) ≤ _
    rw [← hcomm]
    have hZ2_eq : ∀ ω, Z ω * Z ω = rffAtomMatrix ω X * rffAtomMatrix ω X -
        rffAtomMatrix ω X * K - K * rffAtomMatrix ω X + K * K := fun ω ↦ by
      dsimp only [Z]; noncomm_ring
    have hS2_le : ∀ ω, quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X) ≤
        (n : ℝ) * quadFormCLM u (rffAtomMatrix ω X) := fun ω ↦ by
      have hle := mul_self_le_smul_of_posSemidef_of_norm_le
        (rffAtomMatrix_posSemidef ω X) (norm_rffAtomMatrix_le ω X)
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hle)).2 u
      simpa [quadFormCLM, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using h
    have hq_exp : ∫ ω, quadFormCLM u (Z ω * Z ω) ∂(rffRowMeasure p σ) =
        ∫ ω, quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X) ∂(rffRowMeasure p σ) -
          quadFormCLM u (K * K) := by
      have hstep : ∀ ω, quadFormCLM u (Z ω * Z ω) =
          quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X) -
            quadFormCLM u (rffAtomMatrix ω X * K) -
            quadFormCLM u (K * rffAtomMatrix ω X) +
            quadFormCLM u (K * K) := fun ω ↦ by
        rw [hZ2_eq ω, map_add, map_sub, map_sub]
      simp_rw [hstep]
      have hi1 := (quadFormCLM u).integrable_comp hS2_int
      have hi2 := (quadFormCLM u).integrable_comp hSK_int
      have hi3 := (quadFormCLM u).integrable_comp hKS_int
      have hadd := integral_add
        (f := fun ω ↦ quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X) -
          quadFormCLM u (rffAtomMatrix ω X * K) - quadFormCLM u (K * rffAtomMatrix ω X))
        (g := fun _ ↦ quadFormCLM u (K * K)) ((hi1.sub hi2).sub hi3) (integrable_const _)
      have hsub2 := integral_sub
        (f := fun ω ↦ quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X) -
          quadFormCLM u (rffAtomMatrix ω X * K))
        (g := fun ω ↦ quadFormCLM u (K * rffAtomMatrix ω X)) (hi1.sub hi2) hi3
      have hsub1 := integral_sub
        (f := fun ω ↦ quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X))
        (g := fun ω ↦ quadFormCLM u (rffAtomMatrix ω X * K)) hi1 hi2
      rw [hadd, hsub2, hsub1, integral_const, probReal_univ, one_smul]
      let hmulR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ M * K
            map_add' := fun _ _ ↦ Matrix.add_mul ..
            map_smul' := fun _ _ ↦ Matrix.smul_mul .. }
          ‖K‖ (fun M ↦ by simpa [mul_comm] using norm_mul_le M K)
      let hmulL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ K * M
            map_add' := fun _ _ ↦ Matrix.mul_add ..
            map_smul' := fun _ _ ↦ Matrix.mul_smul .. }
          ‖K‖ (fun M ↦ norm_mul_le K M)
      have hSK_eq : ∫ ω, quadFormCLM u (rffAtomMatrix ω X * K) ∂(rffRowMeasure p σ) =
          quadFormCLM u (K * K) := by
        have h := ((quadFormCLM u).comp hmulR).integral_comp_comm hS_int
        simpa [hmulR, integral_rffAtomMatrix_eq_gaussianKernel hσ X] using h
      have hKS_eq : ∫ ω, quadFormCLM u (K * rffAtomMatrix ω X) ∂(rffRowMeasure p σ) =
          quadFormCLM u (K * K) := by
        have h := ((quadFormCLM u).comp hmulL).integral_comp_comm hS_int
        simpa [hmulL, integral_rffAtomMatrix_eq_gaussianKernel hσ X] using h
      rw [hSK_eq, hKS_eq]
      ring
    rw [hq_exp]
    have hK2_nn : 0 ≤ quadFormCLM u (K * K) := by
      have hpsd : (K * K).PosSemidef := by
        have h : K * K = Kᴴ * K := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK_psd.isHermitian.isSymm]
        rw [h]
        exact Matrix.posSemidef_conjTranspose_mul_self K
      simpa [quadFormCLM, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
    have hS2_bound : ∫ ω, quadFormCLM u (rffAtomMatrix ω X * rffAtomMatrix ω X)
        ∂(rffRowMeasure p σ) ≤ (n : ℝ) * quadFormCLM u K := by
      have hle := integral_mono ((quadFormCLM u).integrable_comp hS2_int)
        (((quadFormCLM u).integrable_comp hS_int).const_mul (n : ℝ)) hS2_le
      rw [integral_const_mul, (quadFormCLM u).integral_comp_comm hS_int,
        integral_rffAtomMatrix_eq_gaussianKernel hσ X] at hle
      exact hle
    have hK_le : quadFormCLM u K ≤ ‖K‖ * (u ⬝ᵥ u) :=
      le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm K u)
    nlinarith [mul_le_mul_of_nonneg_left hK_le hn_pos.le]
  have hmb := matrix_bernstein_iid_expectation hn hN hZ_meas hZ_sym hn_pos
    (mul_pos hn_pos hK_norm_pos) hZL hmean hvar
  have hmeas_norm : AEStronglyMeasurable
      (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ ‖rffGramMatrix Ω X - K‖) (rffMeasure N p σ) := by
    have hcont_gram : Continuous (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffGramMatrix Ω X) :=
      continuous_matrix_of_entries fun i j ↦ by
        have : (fun Ω : Matrix (Fin N) (Fin p) ℝ ↦ rffGramMatrix Ω X i j) =
            fun Ω ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, Real.cos (∑ k : Fin p, Ω r k * (X k i - X k j)) := by
          ext Ω
          rw [rffGramMatrix_eq_avg_atoms]
          simp [Matrix.smul_apply, Matrix.sum_apply, rffAtomMatrix_apply]
        rw [this]
        fun_prop
    exact (hcont_gram.sub continuous_const).norm.aestronglyMeasurable
  rw [integral_rffMeasure N p σ hmeas_norm]
  have hrew : ∀ Ω : Fin N → Fin p → ℝ,
      ‖rffGramMatrix (Matrix.of Ω) X - K‖ = (N : ℝ)⁻¹ * ‖∑ r : Fin N, Z (Ω r)‖ := fun Ω ↦ by
    have hdiff : rffGramMatrix (Matrix.of Ω) X - K = ((N : ℝ)⁻¹) • ∑ r : Fin N, Z (Ω r) := by
      rw [rffGramMatrix_eq_avg_atoms]
      dsimp only [Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
      rfl
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  simp_rw [hrew]
  rw [integral_const_mul]
  calc
    (N : ℝ)⁻¹ * ∫ Ω : Fin N → Fin p → ℝ, ‖∑ r : Fin N, Z (Ω r)‖
        ∂(Measure.pi fun _ : Fin N ↦ rffRowMeasure p σ)
      ≤ (N : ℝ)⁻¹ * (Real.sqrt (2 * (N : ℝ) * ((n : ℝ) * ‖K‖) * Real.log (2 * (n : ℝ))) +
          ((n : ℝ) / 3) * Real.log (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hmb (inv_nonneg.mpr hN_pos.le)
    _ = Real.sqrt (2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ)) +
          (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) := by
        rw [mul_add]
        congr 1
        · rw [show (N : ℝ)⁻¹ = Real.sqrt ((N : ℝ)⁻¹ ^ 2) by
            rw [Real.sqrt_sq (inv_nonneg.mpr hN_pos.le)], ← Real.sqrt_mul (sq_nonneg _)]
          congr 1
          field_simp [hN_pos.ne']
        · ring

/-- **Theorem 2 (`theo:RFF_approx_spectral`)**:
there exists a universal constant `C > 0` (explicitly `C = 2`) independent of `N, n, p, σ, X`
such that for all `N ≥ 1`, `n ≥ 1`, `σ ≠ 0`, and `X ∈ ℝ^{p × n}`,
`E ‖Σᵀ Σ - K‖₂ ≤ C ( √((n log n / N) ‖K‖₂) + n log n / N )`. -/
theorem theo_rff_approx_spectral :
    ∃ C : ℝ, 0 < C ∧ ∀ {N p n : ℕ} (_hN : 1 ≤ N) (_hn : 1 ≤ n) {σ : ℝ} (_hσ : σ ≠ 0)
      (X : Matrix (Fin p) (Fin n) ℝ),
      let K := gaussianKernelMatrix σ X
      ∫ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ) ≤
        C * (Real.sqrt (((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) * ‖K‖) +
          (n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) := by
  refine ⟨2, by norm_num, fun {N p n} hN hn {σ} hσ X ↦ ?_⟩
  dsimp only
  let K := gaussianKernelMatrix σ X
  by_cases hn1 : n = 1
  · subst hn1
    have hzero : ∀ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ = 0 := fun Ω ↦ by
      have heq : rffGramMatrix Ω X = K := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi hj
        dsimp only [K]
        rw [rffGramMatrix_diag hN, gaussianKernelMatrix_diag]
      rw [heq, sub_self, norm_zero]
    dsimp only [K] at hzero
    simp_rw [hzero]
    rw [integral_zero]
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, zero_mul, Real.sqrt_zero,
      add_zero, le_refl]
  · have hn2 : 2 ≤ n := by omega
    have hsharp := theo_rff_approx_spectral_sharp hN hn hσ X
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2r
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have h1 : Real.sqrt (2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ)) ≤
        2 * Real.sqrt (((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) * ‖K‖) := by
      have h2eq : (2 : ℝ) * Real.sqrt (((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) * ‖K‖) =
          Real.sqrt (4 * (((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) * ‖K‖)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2eq]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) ≤
          2 * (n : ℝ) * ‖K‖ * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      calc
        2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ)
          ≤ 2 * (n : ℝ) * ‖K‖ * (2 * Real.log (n : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hmul hN_pos.le
        _ = 4 * (((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) * ‖K‖) := by ring
    have h2 : (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) ≤
        2 * ((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) := by
      have hmul : (n : ℝ) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have hdiv : (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) ≤
          (2 / 3) * ((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) := by
        calc
          (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ))
            ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) / (3 * (N : ℝ)) :=
              div_le_div_of_nonneg_right hmul (by positivity)
          _ = (2 / 3) * ((n : ℝ) * Real.log (n : ℝ) / (N : ℝ)) := by ring
      have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) / (N : ℝ) := by positivity
      linarith
    linarith

/-- **Relative-error corollary of Theorem 2 (`eq` L583)**:
there exists a universal constant `C' > 0` (explicitly `C' = 16`) such that for all `N ≥ 1`,
`n ≥ 1`, `σ ≠ 0`, `X ∈ ℝ^{p × n}`, and `ε ∈ (0, 1]`, whenever
`N ≥ C' * dim(K) * log n / ε²`, we have `E ‖Σᵀ Σ - K‖₂ / ‖K‖₂ ≤ ε`. -/
theorem rff_approx_relative_spectral :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {N p n : ℕ} (_hN : 1 ≤ N) (_hn : 1 ≤ n) {σ : ℝ} (_hσ : σ ≠ 0)
      (X : Matrix (Fin p) (Fin n) ℝ) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
      let K := gaussianKernelMatrix σ X
      C' * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 ≤ (N : ℝ) →
      (∫ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ ∂(rffMeasure N p σ)) / ‖K‖ ≤ ε := by
  refine ⟨16, by norm_num, fun {N p n} hN hn {σ} hσ X {ε} hε0 hε1 hNsuff ↦ ?_⟩
  let K := gaussianKernelMatrix σ X
  have hK_pos : 0 < ‖K‖ := norm_gaussianKernelMatrix_pos hn σ X
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hn1 : n = 1
  · subst hn1
    have hzero : ∀ Ω : Matrix (Fin N) (Fin p) ℝ, ‖rffGramMatrix Ω X - K‖ = 0 := fun Ω ↦ by
      have heq : rffGramMatrix Ω X = K := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi hj
        dsimp only [K]
        rw [rffGramMatrix_diag hN, gaussianKernelMatrix_diag]
      rw [heq, sub_self, norm_zero]
    dsimp only [K] at hzero
    simp_rw [hzero]
    rw [integral_zero, zero_div]
    exact hε0.le
  · have hn2 : 2 ≤ n := by omega
    have hsharp := theo_rff_approx_spectral_sharp hN hn hσ X
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) hn2r]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hlog2_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    let r : ℝ := (n : ℝ) * Real.log (n : ℝ) / ((N : ℝ) * ‖K‖)
    have hr_nn : 0 ≤ r := by positivity
    have hr_le : r ≤ ε ^ 2 / 16 := by
      change 16 * intrinsicDim K * Real.log (n : ℝ) / ε ^ 2 ≤ (N : ℝ) at hNsuff
      rw [intrinsicDim_gaussianKernelMatrix] at hNsuff
      dsimp only [r]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hNsuff
      have h2 : 16 * ((n : ℝ) / ‖K‖) * Real.log (n : ℝ) =
          16 * ((n : ℝ) * Real.log (n : ℝ)) / ‖K‖ := by ring
      rw [h2, div_le_iff₀ hK_pos] at h1
      linarith
    have hsqrt_r : Real.sqrt r ≤ ε / 4 := by
      have h4 : ε / 4 = Real.sqrt (ε ^ 2 / 16) := by
        rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε0.le,
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt hr_le
    have h1 : Real.sqrt (2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ)) / ‖K‖ ≤
        2 * Real.sqrt r := by
      have h2eq : (2 : ℝ) * Real.sqrt r = Real.sqrt (4 * r) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2eq]
      conv_lhs => rhs; rw [show ‖K‖ = Real.sqrt (‖K‖ ^ 2) by rw [Real.sqrt_sq hK_pos.le]]
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) ≤
          2 * (n : ℝ) * ‖K‖ * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      calc
        2 * (n : ℝ) * ‖K‖ * Real.log (2 * (n : ℝ)) / (N : ℝ) / ‖K‖ ^ 2
          ≤ 2 * (n : ℝ) * ‖K‖ * (2 * Real.log (n : ℝ)) / (N : ℝ) / ‖K‖ ^ 2 := by gcongr
        _ = 4 * r := by dsimp only [r]; field_simp [hN_pos.ne', hK_pos.ne']; ring
    have h2 : (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) / ‖K‖ ≤ (2 / 3) * r := by
      have hmul : (n : ℝ) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      calc
        (n : ℝ) * Real.log (2 * (n : ℝ)) / (3 * (N : ℝ)) / ‖K‖
          ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) / (3 * (N : ℝ)) / ‖K‖ := by gcongr
        _ = (2 / 3) * r := by dsimp only [r]; field_simp [hN_pos.ne', hK_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hsharp hK_pos.le
    rw [add_div] at hdiv
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    linarith

end Theorem2RFF

end Papers.arxiv_2311_04686
