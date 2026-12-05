module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732,
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03732.Defs
public import Papers.arxiv_2305_03732.DeflationAndTensor
public import Papers.arxiv_2305_03732.GMRFPrecision
public import Papers.arxiv_2305_03732.KernelWeights
public import Papers.arxiv_2305_03732.WeightedBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Fidelity High-Stress Prediction, Error Decomposition, and Compression Ratios

Formalization of Section 4.1.2 (step-$p$ risk identity, expectation identity, and unweighted PCA
step optimality), Section 4.4, Section 5
(`\label{sec: Prediction of the maximum}`, equation (11)), the
theoretical compression error ratio $r_{\mathrm{comp}}$ and contained information $i_c$, and an
end-to-end intended-domain non-vacuity construction on a connected 3-vertex path finite-element
graph for `arXiv:2305.03732v1`.

## Main declarations

- `Papers.arxiv_2305_03732.trace_diagonal_mul_stepResidualCov_eq`,
  `Papers.arxiv_2305_03732.stepResidualCov_const_weights`,
  `Papers.arxiv_2305_03732.sum_weighted_expected_sq_error_step`,
  `Papers.arxiv_2305_03732.deflatedCov_mulVec_of_orth_of_comm`, and
  `Papers.arxiv_2305_03732.unweighted_pca_step_optimal`: sequential step-$p$ weighted risk trace
  simplification, distribution-free second-order expectation identity (equation (9)), invariant
  subspace action of $\bm{\Sigma}_p$, and equal-weights PCA step optimality.
- `Papers.arxiv_2305_03732.theoreticalErrorRatio_nonneg`,
  `Papers.arxiv_2305_03732.theoreticalErrorRatio_of_isEmpty`,
  `Papers.arxiv_2305_03732.theoreticalErrorRatio_of_mul_transpose_eq_one`,
  `Papers.arxiv_2305_03732.theoreticalErrorRatio_le_one_const_weights`,
  `Papers.arxiv_2305_03732.theoreticalErrorRatio_appendBasisCol_le`,
  `Papers.arxiv_2305_03732.containedInformation_le_appendBasisCol`, and
  `Papers.arxiv_2305_03732.theoreticalErrorRatio_le_of_step_improvement`: bounds, boundary
  values, and step-wise monotonicity under `appendBasisCol` for $r_{\mathrm{comp}}$ and $i_c$.
- `Papers.arxiv_2305_03732.sub_orthProject_dotProduct_mulVec`,
  `Papers.arxiv_2305_03732.sum_sq_mulVec_of_isOrthonormalCols`, and
  `Papers.arxiv_2305_03732.sq_l2_prediction_error_decomp`: orthogonal projection and Pythagorean
  squared multi-fidelity prediction error decomposition using canonical `Matrix.IsOrthonormalCols`.
- `Papers.arxiv_2305_03732.empiricalExceedanceMSE_nonneg`,
  `Papers.arxiv_2305_03732.empiricalExceedanceMSE_eq_zero_of_eq_on_exceedance`, and
  `Papers.arxiv_2305_03732.empiricalPredictionError_eq_empiricalCompressionError_of_exact_latent`:
  empirical high-stress exceedance mean squared error properties.
- `Papers.arxiv_2305_03732.path3Graph` and
  `Papers.arxiv_2305_03732.intendedDomain_path3_nonvacuity`: joint inhabitation of connectivity,
  kernel weights, regularized GMRF, weighted risk, compression ratio, and `Matrix.IsOrthonormalCols`
  on a 3-vertex path graph.

## Source correspondence

- `paper_arxiv.tex`: Section 4.1.2 (equations (9)–(10)), Section 4.4, and Section 5
  (`\label{sec: Prediction of the maximum}`,
  Figure `\label{fig: tikz:pipeline}`, equation (11)).
- `simulation_study.tex`: `Theoretical Error Rate` and contained information $i_c$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix MeasureTheory SimpleGraph

section StepResidualCovariance

/-- Step-`p` weighted risk trace identity: for every symmetric `S`,
`tr(diagonal w * Σ̃_p(b)) = weightedRiskObj w (deflatedCov S B) b`. -/
theorem trace_diagonal_mul_stepResidualCov_eq {V P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) (B : Matrix V P ℝ)
    (b : V → ℝ) :
    (Matrix.diagonal w * stepResidualCov S B b).trace =
      weightedRiskObj w (deflatedCov S B) b := by
  rw [stepResidualCov_eq_residualCov_deflatedCov,
    trace_diagonal_mul_residualCov_eq w (deflatedCov_isSymm hS B) b]

/-- Under uniform weights `w = fun _ ↦ c` and unit norm `b ⬝ᵥ b = 1`,
`tr(diagonal (fun _ ↦ c) * Σ̃_p(b)) = c * (tr(S_p) - bᵀ S_p b)`. -/
theorem stepResidualCov_const_weights {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (c : ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) (B : Matrix V P ℝ) {b : V → ℝ}
    (hb : b ⬝ᵥ b = 1) :
    (Matrix.diagonal (fun _ ↦ c) * stepResidualCov S B b).trace =
      c * ((deflatedCov S B).trace - b ⬝ᵥ (deflatedCov S B *ᵥ b)) := by
  rw [trace_diagonal_mul_stepResidualCov_eq (fun _ ↦ c) hS B b,
    weightedRiskObj_const_weights c (deflatedCov S B) hb]

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ p ∈ s, Integrable (f p) μ) :
    Integrable (fun ω ↦ ∑ p ∈ s, f p ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} {μ : Measure Ω} (hf : ∀ p ∈ s, Integrable (f p) μ) :
    ∫ ω, ∑ p ∈ s, f p ω ∂μ = ∑ p ∈ s, ∫ ω, f p ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ p ∈ s, Integrable (f p) μ := fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int (integrable_finset_sum_fun s hs_int), ih hs_int]

/-- Sequential step-`p` second-order expectation identity (`paper_arxiv.tex`, equation (9)):
for any second-order random vector `Y` with second-moment matrix `S`,
`∑ j, w j * E[((Y_j - (B Bᵀ Y)_j) - (b bᵀ (Y - B Bᵀ Y))_j)^2] = tr(diagonal w * Σ̃_p(b))`. -/
theorem sum_weighted_expected_sq_error_step {Ω V P : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [Fintype P] {μ : Measure Ω} {Y : Ω → V → ℝ} {S : Matrix V V ℝ}
    (hInt : ∀ p q : V, Integrable (fun ω ↦ Y ω p * Y ω q) μ)
    (hCov : ∀ p q : V, ∫ ω, Y ω p * Y ω q ∂μ = S p q)
    (B : Matrix V P ℝ) (w b : V → ℝ) :
    ∑ j : V, w j * ∫ ω, ((Y ω j - orthProject B (Y ω) j) -
      (rankOneProj b *ᵥ (Y ω - orthProject B (Y ω))) j) ^ 2 ∂μ =
      (Matrix.diagonal w * stepResidualCov S B b).trace := by
  let A : Matrix V V ℝ := 1 - B * Bᵀ
  let Z : Ω → V → ℝ := fun ω ↦ A *ᵥ Y ω
  have hZ : ∀ ω : Ω, Y ω - orthProject B (Y ω) = Z ω := by
    intro ω
    simp [Z, A, orthProject_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hAsymm : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hZ_prod : ∀ p q : V, ∀ ω : Ω,
      Z ω p * Z ω q = ∑ r : V, ∑ s : V, (A p r * A q s) * (Y ω r * Y ω s) := by
    intro p q ω
    simp only [Z, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hIntZ : ∀ p q : V, Integrable (fun ω ↦ Z ω p * Z ω q) μ := by
    intro p q
    simp_rw [hZ_prod p q]
    refine integrable_finset_sum_fun Finset.univ fun r _ ↦
      integrable_finset_sum_fun Finset.univ fun s _ ↦ (hInt r s).const_mul _
  have hCovZ : ∀ p q : V, ∫ ω, Z ω p * Z ω q ∂μ = deflatedCov S B p q := by
    intro p q
    simp_rw [hZ_prod p q]
    rw [integral_finset_sum_fun Finset.univ fun r _ ↦
      integrable_finset_sum_fun Finset.univ fun s _ ↦ (hInt r s).const_mul _]
    have hinner : ∀ r : V,
        (∫ ω, ∑ s : V, (A p r * A q s) * (Y ω r * Y ω s) ∂μ) =
          ∑ s : V, (A p r * A q s) * S r s := by
      intro r
      rw [integral_finset_sum_fun Finset.univ fun s _ ↦ (hInt r s).const_mul _]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul, hCov r s]
    simp_rw [hinner]
    rw [deflatedCov_def]
    calc ∑ r : V, ∑ s : V, A p r * A q s * S r s
      _ = ∑ s : V, ∑ r : V, A p r * A s q * S r s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hAsymm.apply q s]
      _ = (A * S * A) p q := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hsub : ∀ (ω : Ω) (j : V),
      (Y ω j - orthProject B (Y ω) j) - (rankOneProj b *ᵥ (Y ω - orthProject B (Y ω))) j =
        Z ω j - (rankOneProj b *ᵥ Z ω) j := by
    intro ω j
    rw [← hZ ω]
    rfl
  simp_rw [hsub]
  rw [sum_weighted_expected_sq_error hIntZ hCovZ w b,
    ← stepResidualCov_eq_residualCov_deflatedCov]

/-- On vectors `v` orthogonal to `B` whose image `S *ᵥ v` also lies in the kernel of `B * Bᵀ`
(e.g., when `B * Bᵀ` commutes with `S`), the deflated covariance `S_p` acts identically to `S`. -/
theorem deflatedCov_mulVec_of_orth_of_comm {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    {S : Matrix V V ℝ} {B : Matrix V P ℝ} {v : V → ℝ}
    (horth : Bᵀ *ᵥ v = 0) (hSv : (B * Bᵀ) *ᵥ (S *ᵥ v) = 0) :
    deflatedCov S B *ᵥ v = S *ᵥ v := by
  have h1 : (1 - B * Bᵀ) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, horth,
      Matrix.mulVec_zero, sub_zero]
  rw [deflatedCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
    Matrix.sub_mulVec, Matrix.one_mulVec, hSv, sub_zero]

/-- Equal-weights PCA step optimality (`paper_arxiv.tex`, line 558): if unit vector `u` with
`Bᵀ *ᵥ u = 0` maximizes the Rayleigh quotient `v ⬝ᵥ (S *ᵥ v)` among all unit vectors orthogonal
to `B`, then `u` minimizes `tr(Σ̃_p(b))` over all unit vectors `b` orthogonal to `B`. -/
theorem unweighted_pca_step_optimal {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    {S : Matrix V V ℝ} (hS : S.IsSymm) (B : Matrix V P ℝ)
    {u : V → ℝ} (hu : u ⬝ᵥ u = 1) (hu_orth : Bᵀ *ᵥ u = 0)
    (hmax : ∀ v : V → ℝ, v ⬝ᵥ v = 1 → Bᵀ *ᵥ v = 0 → v ⬝ᵥ (S *ᵥ v) ≤ u ⬝ᵥ (S *ᵥ u))
    {b : V → ℝ} (hb : b ⬝ᵥ b = 1) (hb_orth : Bᵀ *ᵥ b = 0) :
    (stepResidualCov S B u).trace ≤ (stepResidualCov S B b).trace := by
  have hquad : ∀ v : V → ℝ, Bᵀ *ᵥ v = 0 →
      v ⬝ᵥ (deflatedCov S B *ᵥ v) = v ⬝ᵥ (S *ᵥ v) := by
    intro v hv
    have hPv : (1 - B * Bᵀ) *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, sub_zero]
    have hPsymm : (1 - B * Bᵀ : Matrix V V ℝ)ᵀ = 1 - B * Bᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [deflatedCov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm, hPv]
  have h1 : (stepResidualCov S B u).trace =
      (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * stepResidualCov S B u).trace := by
    simp [Matrix.diagonal_one]
  have h2 : (stepResidualCov S B b).trace =
      (Matrix.diagonal (fun _ : V ↦ (1 : ℝ)) * stepResidualCov S B b).trace := by
    simp [Matrix.diagonal_one]
  rw [h1, h2, stepResidualCov_const_weights 1 hS B hu, stepResidualCov_const_weights 1 hS B hb,
    hquad u hu_orth, hquad b hb_orth]
  have hle := hmax b hb hb_orth
  linarith

end StepResidualCovariance

section TheoreticalErrorRatio

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

private lemma trace_diagonal_mul_posSemidef_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix V V ℝ} (hA : A.PosSemidef) :
    0 ≤ (Matrix.diagonal w * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) hA.diag_nonneg

/-- For non-negative weights `w` and positive semidefinite `S`, `r_comp ≥ 0`. -/
theorem theoreticalErrorRatio_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (B : Matrix V P ℝ) :
    0 ≤ theoreticalErrorRatio w S B := by
  rw [theoreticalErrorRatio_def]
  exact div_nonneg (trace_diagonal_mul_posSemidef_nonneg hw (deflatedCov_posSemidef hS B))
    (trace_diagonal_mul_posSemidef_nonneg hw hS)

/-- For an empty basis (`IsEmpty P`, `p = 0`), `r_comp = 1` whenever `tr(W * S) ≠ 0`. -/
theorem theoreticalErrorRatio_of_isEmpty [IsEmpty P] (w : V → ℝ) (S : Matrix V V ℝ)
    (B : Matrix V P ℝ) (htr : (Matrix.diagonal w * S).trace ≠ 0) :
    theoreticalErrorRatio w S B = 1 := by
  have hB : B * Bᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  rw [theoreticalErrorRatio_def, deflatedCov_def, hB, sub_zero, one_mul, mul_one, div_self htr]

/-- For a complete orthonormal basis satisfying `B * Bᵀ = 1`, `r_comp = 0` and `i_c = 1`. -/
theorem theoreticalErrorRatio_of_mul_transpose_eq_one (w : V → ℝ) (S : Matrix V V ℝ)
    {B : Matrix V P ℝ} (hB : B * Bᵀ = 1) :
    theoreticalErrorRatio w S B = 0 := by
  simp [theoreticalErrorRatio_def, deflatedCov_def, hB]

/-- Under uniform weights `w = fun _ ↦ c` with `0 < c`, `S.PosSemidef`, `0 < S.trace`, and
orthonormal columns `B.IsOrthonormalCols`, the compression error ratio lies in `[0, 1]`. -/
theorem theoreticalErrorRatio_le_one_const_weights [DecidableEq P] {c : ℝ} (hc : 0 < c)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace)
    {B : Matrix V P ℝ} (hB : B.IsOrthonormalCols) :
    theoreticalErrorRatio (fun _ ↦ c) S B ≤ 1 := by
  have hBB : Bᵀ * B = 1 := Matrix.isOrthonormalCols_iff.mp hB
  have hdiag : Matrix.diagonal (fun _ : V ↦ c) = c • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hden : 0 < (Matrix.diagonal (fun _ : V ↦ c) * S).trace := by
    rw [hdiag, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_pos hc htr
  rw [theoreticalErrorRatio_def, div_le_one hden, hdiag, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hQidem : (B * Bᵀ) * (B * Bᵀ) = B * Bᵀ := by
    calc (B * Bᵀ) * (B * Bᵀ)
      _ = B * (Bᵀ * B) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hBB, Matrix.mul_one]
  have htr_exp : (deflatedCov S B).trace = S.trace - (B * Bᵀ * S).trace := by
    have h1 : (deflatedCov S B).trace = ((1 - B * Bᵀ) * (1 - B * Bᵀ) * S).trace := by
      rw [deflatedCov_def, Matrix.trace_mul_comm ((1 - B * Bᵀ) * S) (1 - B * Bᵀ),
        ← Matrix.mul_assoc]
    have h2 : (1 - B * Bᵀ) * (1 - B * Bᵀ) = 1 - B * Bᵀ := by
      calc (1 - B * Bᵀ) * (1 - B * Bᵀ)
        _ = 1 - B * Bᵀ - B * Bᵀ + (B * Bᵀ) * (B * Bᵀ) := by noncomm_ring
        _ = 1 - B * Bᵀ := by rw [hQidem]; abel
    rw [h1, h2, sub_mul, one_mul, Matrix.trace_sub]
  have hpos_term : 0 ≤ (B * Bᵀ * S).trace := by
    have hcyc : (B * Bᵀ * S).trace = (Bᵀ * S * B).trace := by
      rw [Matrix.mul_assoc B Bᵀ S, Matrix.trace_mul_comm B (Bᵀ * S)]
    rw [hcyc]
    have hpsd : (Bᵀ * S * B).PosSemidef := by
      have hBt : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
      simpa [hBt] using hS.conjTranspose_mul_mul_same B
    exact hpsd.trace_nonneg
  linarith

/-- Appending an orthogonal vector `b` (`Bᵀ *ᵥ b = 0`) that achieves weighted risk at most
the zero-vector baseline `tr(W * S_p)` does not increase `theoreticalErrorRatio`. -/
theorem theoreticalErrorRatio_appendBasisCol_le (w : V → ℝ)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (htr : 0 < (Matrix.diagonal w * S).trace)
    {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0)
    (hstep : weightedRiskObj w (deflatedCov S B) b ≤
      (Matrix.diagonal w * deflatedCov S B).trace) :
    theoreticalErrorRatio w S (appendBasisCol B b) ≤ theoreticalErrorRatio w S B := by
  rw [theoreticalErrorRatio_def, theoreticalErrorRatio_def, deflatedCov_appendBasisCol S horth]
  refine div_le_div_of_nonneg_right ?_ htr.le
  exact (trace_diagonal_mul_stepResidualCov_eq w hS.isHermitian B b).trans_le hstep

/-- Appending an orthogonal vector `b` (`Bᵀ *ᵥ b = 0`) that achieves weighted risk at most
the zero-vector baseline `tr(W * S_p)` does not decrease `containedInformation`. -/
theorem containedInformation_le_appendBasisCol (w : V → ℝ)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (htr : 0 < (Matrix.diagonal w * S).trace)
    {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0)
    (hstep : weightedRiskObj w (deflatedCov S B) b ≤
      (Matrix.diagonal w * deflatedCov S B).trace) :
    containedInformation w S B ≤ containedInformation w S (appendBasisCol B b) := by
  rw [containedInformation_def, containedInformation_def]
  exact sub_le_sub_left (theoreticalErrorRatio_appendBasisCol_le w hS htr horth hstep) 1

/-- Explicit outer-product form of step-wise compression ratio monotonicity under orthogonal
augmentation `B Bᵀ + b bᵀ`. -/
theorem theoreticalErrorRatio_le_of_step_improvement (w : V → ℝ)
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (htr : 0 < (Matrix.diagonal w * S).trace)
    {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0)
    (hstep : weightedRiskObj w (deflatedCov S B) b ≤
      (Matrix.diagonal w * deflatedCov S B).trace) :
    (Matrix.diagonal w * ((1 - (B * Bᵀ + rankOneProj b)) * S *
      (1 - (B * Bᵀ + rankOneProj b)))).trace / (Matrix.diagonal w * S).trace ≤
      theoreticalErrorRatio w S B := by
  have hcov : (1 - (B * Bᵀ + rankOneProj b)) * S * (1 - (B * Bᵀ + rankOneProj b)) =
      deflatedCov S (appendBasisCol B b) := by
    rw [deflatedCov_def, appendBasisCol_mul_transpose]
  rw [hcov, ← theoreticalErrorRatio_def]
  exact theoreticalErrorRatio_appendBasisCol_le w hS htr horth hstep

end TheoreticalErrorRatio

section MultifidelityPipeline

private lemma dotProduct_mulVec_eq_transpose_mulVec_dotProduct {Vy Py : Type*}
    [Fintype Vy] [Fintype Py] (By : Matrix Vy Py ℝ) (y : Vy → ℝ) (z : Py → ℝ) :
    y ⬝ᵥ (By *ᵥ z) = (Byᵀ *ᵥ y) ⬝ᵥ z := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a matrix `B_y` with orthonormal columns, the projection residual `y - B_y B_yᵀ y`
is orthogonal to every vector `B_y *ᵥ z` in the column span of `B_y`. -/
theorem sub_orthProject_dotProduct_mulVec {Vy Py : Type*} [Fintype Vy] [Fintype Py]
    [DecidableEq Py] {By : Matrix Vy Py ℝ}
    (hBy : By.IsOrthonormalCols) (y : Vy → ℝ) (z : Py → ℝ) :
    (y - orthProject By y) ⬝ᵥ (By *ᵥ z) = 0 := by
  have hBB : Byᵀ * By = 1 := Matrix.isOrthonormalCols_iff.mp hBy
  have h1 : (By *ᵥ (Byᵀ *ᵥ y)) ⬝ᵥ (By *ᵥ z) = (Byᵀ *ᵥ y) ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec_dotProduct, dotProduct_comm,
      Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  have h2 : y ⬝ᵥ (By *ᵥ z) = (Byᵀ *ᵥ y) ⬝ᵥ z :=
    dotProduct_mulVec_eq_transpose_mulVec_dotProduct By y z
  rw [orthProject_def, sub_dotProduct, h2, h1, sub_self]

/-- Euclidean norm-squared preservation under a matrix with orthonormal columns:
`∑ j, (By *ᵥ z) j ^ 2 = ∑ g, z g ^ 2`. -/
theorem sum_sq_mulVec_of_isOrthonormalCols {Vy Py : Type*} [Fintype Vy] [Fintype Py]
    [DecidableEq Py] {By : Matrix Vy Py ℝ}
    (hBy : By.IsOrthonormalCols) (z : Py → ℝ) :
    ∑ j : Vy, (By *ᵥ z) j ^ 2 = ∑ g : Py, z g ^ 2 := by
  have hBB : Byᵀ * By = 1 := Matrix.isOrthonormalCols_iff.mp hBy
  have hdot : (By *ᵥ z) ⬝ᵥ (By *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec_dotProduct, dotProduct_comm,
      Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Pythagorean multi-fidelity squared prediction error decomposition:
when `By.IsOrthonormalCols`, the squared Euclidean error `‖y - ỹ‖₂²` splits orthogonally into
high-fidelity basis compression error `‖y - B_y B_yᵀ y‖₂²` plus latent regression error
`‖B_yᵀ y - reg(B_xᵀ x)‖₂²`. -/
theorem sq_l2_prediction_error_decomp {Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Vy]
    [Fintype Py] [DecidableEq Py] (Bx : Matrix Vx Px ℝ) {By : Matrix Vy Py ℝ}
    (hBy : By.IsOrthonormalCols) (reg : (Px → ℝ) → (Py → ℝ))
    (x : Vx → ℝ) (y : Vy → ℝ) :
    ∑ j : Vy, (y j - multifidelityPredict Bx By reg x j) ^ 2 =
      (∑ j : Vy, (y j - orthProject By y j) ^ 2) +
        (∑ g : Py, ((Byᵀ *ᵥ y) g - reg (lowFidEncode Bx x) g) ^ 2) := by
  set z : Py → ℝ := (Byᵀ *ᵥ y) - reg (lowFidEncode Bx x)
  have hsplit : ∀ j : Vy, y j - multifidelityPredict Bx By reg x j =
      (y j - orthProject By y j) + (By *ᵥ z) j := by
    intro j
    have hlin : (By *ᵥ z) j = orthProject By y j - multifidelityPredict Bx By reg x j := by
      simp [z, Matrix.mulVec_sub, orthProject_def, multifidelityPredict_def, highFidDecode_def]
    linarith
  have horth := sub_orthProject_dotProduct_mulVec hBy y z
  have hcross : ∑ j : Vy, 2 * (y j - orthProject By y j) * (By *ᵥ z) j = 0 := by
    have hfac : ∑ j : Vy, 2 * (y j - orthProject By y j) * (By *ᵥ z) j =
        2 * ((y - orthProject By y) ⬝ᵥ (By *ᵥ z)) := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, horth, mul_zero]
  simp_rw [hsplit, add_sq, Finset.sum_add_distrib]
  rw [hcross, add_zero, sum_sq_mulVec_of_isOrthonormalCols hBy z]
  simp only [z, Pi.sub_apply]

end MultifidelityPipeline

section EmpiricalExceedanceErrors

/-- Empirical exceedance MSE is always non-negative. -/
theorem empiricalExceedanceMSE_nonneg {ι Vy : Type*} (S_test : Finset ι)
    (Y Yhat : ι → Vy → ℝ) (q : ℝ) (j : Vy) :
    0 ≤ empiricalExceedanceMSE S_test Y Yhat q j := by
  rw [empiricalExceedanceMSE_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- If `Yhat` agrees with `Y` on all exceedance cases at `j`, then `e(s_j) = 0`. -/
theorem empiricalExceedanceMSE_eq_zero_of_eq_on_exceedance {ι Vy : Type*} (S_test : Finset ι)
    (Y Yhat : ι → Vy → ℝ) (q : ℝ) (j : Vy)
    (h : ∀ k ∈ exceedanceSet S_test Y q j, Yhat k j = Y k j) :
    empiricalExceedanceMSE S_test Y Yhat q j = 0 := by
  rw [empiricalExceedanceMSE_def]
  have hsum : ∑ k ∈ exceedanceSet S_test Y q j, (Y k j - Yhat k j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [h k hk, sub_self, sq, zero_mul]
  rw [hsum, zero_div]

/-- If latent regression recovers the exact high-fidelity coordinates `reg(B_xᵀ X_k) = B_yᵀ Y_k`
on all exceedance cases at vertex `j`, then `e_pred(s_j) = e_comp(s_j)`. -/
theorem empiricalPredictionError_eq_empiricalCompressionError_of_exact_latent
    {ι Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Vy] [Fintype Py]
    (S_test : Finset ι) (X : ι → Vx → ℝ) (Y : ι → Vy → ℝ)
    (Bx : Matrix Vx Px ℝ) (By : Matrix Vy Py ℝ) (reg : (Px → ℝ) → (Py → ℝ))
    (q : ℝ) (j : Vy)
    (hexact : ∀ k ∈ exceedanceSet S_test Y q j,
      reg (lowFidEncode Bx (X k)) = Byᵀ *ᵥ Y k) :
    empiricalPredictionError S_test X Y Bx By reg q j =
      empiricalCompressionError S_test Y By q j := by
  rw [empiricalPredictionError_def, empiricalCompressionError_def, empiricalExceedanceMSE_def,
    empiricalExceedanceMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [multifidelityPredict_def, highFidDecode_def, hexact k hk, orthProject_def]

end EmpiricalExceedanceErrors

section IntendedDomainWitness

/-- Concrete connected 3-vertex path finite-element grid graph `0 ~ 1 ~ 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩

instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Joint intended-domain non-vacuity theorem: on the connected 3-vertex path finite-element
graph `P_3` with localized high-stress training realizations, Gaussian kernel bandwidth `σ = 1`,
and GMRF regularization `ε = 10⁻⁴`, all core hypotheses of the weighted basis pipeline hold
jointly:
(1) `path3Graph` is connected,
(2) `w` lies on the probability simplex (`w ≥ 0`, `∑ j, w j = 1`),
(3) the unregularized GMRF precision `Q` is singular while `Q̃ = Q + ε I` and `S = Q̃⁻¹` are
    strictly positive definite,
(4) `0 < tr(diagonal w * S)`, and
(5) `0 ≤ R(e₀)`, `0 ≤ r_comp`, and `B₀.IsOrthonormalCols` for the localized basis `e₀`. -/
theorem intendedDomain_path3_nonvacuity :
    let Y_train : Fin 2 → Fin 3 → ℝ := ![![10, 2, 1], ![9, 3, 1]]
    let f := exceedanceFrequency (Finset.univ : Finset (Fin 2)) Y_train 5
    let w := normalizedWeights (smoothedWeights path3Graph 1 f)
    let Q := gmrfPrecisionMatrix path3Graph
    let Qtilde := regPrecisionMatrix path3Graph (1 / 10000 : ℝ)
    let S := gmrfCovarianceMatrix path3Graph (1 / 10000 : ℝ)
    let e₀ : Fin 3 → ℝ := Pi.single 0 1
    let B₀ : Matrix (Fin 3) (Fin 1) ℝ := fun i _ ↦ e₀ i
    path3Graph.Connected ∧
      (∀ j : Fin 3, 0 ≤ w j) ∧
      (∑ j : Fin 3, w j = 1) ∧
      ¬IsUnit Q ∧
      Qtilde.PosDef ∧
      S.PosDef ∧
      0 < (Matrix.diagonal w * S).trace ∧
      0 ≤ weightedRiskObj w S e₀ ∧
      0 ≤ theoreticalErrorRatio w S B₀ ∧
      B₀.IsOrthonormalCols := by
  intro Y_train f w Q Qtilde S e₀ B₀
  have hconn : path3Graph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, fun j ↦ ?_⟩
    fin_cases j
    · exact SimpleGraph.Adj.reachable (by simp [path3Graph])
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by simp [path3Graph])
  have hf_nonneg : ∀ j : Fin 3, 0 ≤ f j := fun j ↦ exceedanceFrequency_nonneg _ _ _ j
  have hf0 : f 0 = 1 := by
    apply exceedanceFrequency_eq_one_of_forall_gt Finset.univ_nonempty
    intro k _
    fin_cases k <;> norm_num [Y_train]
  have hw_raw_nonneg : ∀ j : Fin 3, 0 ≤ smoothedWeights path3Graph 1 f j :=
    fun j ↦ smoothedWeights_nonneg path3Graph 1 hf_nonneg j
  have hw_raw_pos : 0 < ∑ j : Fin 3, smoothedWeights path3Graph 1 f j := by
    have h0_pos : 0 < smoothedWeights path3Graph 1 f 0 := by
      rw [smoothedWeights_apply, Fin.sum_univ_three, hf0]
      have h1 : 0 < kernelSmoothingMatrix path3Graph 1 0 0 := by
        rw [kernelSmoothingMatrix_apply]
        exact div_pos (gaussianGraphKernel_pos _ _ _ _) (kernelRowSum_pos _ _ _)
      have h2 : 0 ≤ kernelSmoothingMatrix path3Graph 1 0 1 * f 1 :=
        mul_nonneg (kernelSmoothingMatrix_nonneg _ _ _ _) (hf_nonneg 1)
      have h3 : 0 ≤ kernelSmoothingMatrix path3Graph 1 0 2 * f 2 :=
        mul_nonneg (kernelSmoothingMatrix_nonneg _ _ _ _) (hf_nonneg 2)
      linarith
    rw [Fin.sum_univ_three]
    have h1 := hw_raw_nonneg 1
    have h2 := hw_raw_nonneg 2
    linarith
  have hw_nonneg : ∀ j : Fin 3, 0 ≤ w j :=
    fun j ↦ normalizedWeights_nonneg hw_raw_nonneg j
  have hw_sum : ∑ j : Fin 3, w j = 1 :=
    sum_normalizedWeights_eq_one hw_raw_pos.ne'
  have hQ_not_unit : ¬IsUnit Q := gmrfPrecisionMatrix_not_isUnit path3Graph
  have hε : (0 : ℝ) < 1 / 10000 := by norm_num
  have hQtilde_pd : Qtilde.PosDef := regPrecisionMatrix_posDef path3Graph hε
  have hS_pd : S.PosDef := gmrfCovarianceMatrix_posDef path3Graph hε
  have htr_pos : 0 < (Matrix.diagonal w * S).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
    have hd0 : 0 < S 0 0 := hS_pd.diag_pos
    have hd1 : 0 < S 1 1 := hS_pd.diag_pos
    have hd2 : 0 < S 2 2 := hS_pd.diag_pos
    have hw0 := hw_nonneg 0
    have hw1 := hw_nonneg 1
    have hw2 := hw_nonneg 2
    have hsum1 : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
    have hp0 : 0 ≤ w 0 * S 0 0 := mul_nonneg hw0 hd0.le
    have hp1 : 0 ≤ w 1 * S 1 1 := mul_nonneg hw1 hd1.le
    have hp2 : 0 ≤ w 2 * S 2 2 := mul_nonneg hw2 hd2.le
    by_contra! hle
    have hz0 : w 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd0.ne'
    have hz1 : w 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd1.ne'
    have hz2 : w 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd2.ne'
    linarith
  have hR_nonneg : 0 ≤ weightedRiskObj w S e₀ :=
    weightedRiskObj_nonneg hw_nonneg hS_pd.posSemidef e₀
  have hratio_nonneg : 0 ≤ theoreticalErrorRatio w S B₀ :=
    theoreticalErrorRatio_nonneg hw_nonneg hS_pd.posSemidef B₀
  have hB₀_on : B₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simp [B₀, e₀]
  exact ⟨hconn, hw_nonneg, hw_sum, hQ_not_unit, hQtilde_pd, hS_pd, htr_pos, hR_nonneg,
    hratio_nonneg, hB₀_on⟩

end IntendedDomainWitness

end Papers.arxiv_2305_03732
