module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v3), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.RandomizedGrover
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Diagonal Oracle Model and Two-Block Expectation Reduction

Formalization of Section 4.2, Eqs. (16)–(18), the heuristic group-solution estimator, Jensen's
inequality, and the exact `K = 1` variance gap from `arXiv:2310.05013v3` under standard Lean
axioms.

## Main declarations
- **Distributions & PMFs**: `entrySignDist`, `expectedEntrySign`, `stepSignDist`,
  `jointOracleDist`, `entrySignPMF`, `stepSignPMF`, `jointOraclePMF`, `toProbDist_jointOraclePMF`.
- **Matrix chain & `QubitSpace n` bridge**: `diagOracleEntry`, `diagOracleMat`,
  `groverDiffusionMat`, `groverStepMat`, `uniformVec`, `matChain`, `randGroverState`,
  `liftRealVec`, `sampleOracleSet`, `randomizedGroverProd_uniformState_eq_randGroverState`.
- **Expectations, two-block reduction & nominal objective**: `expectedGroverStepMat_eq`,
  `expected_groverStepMat`, `expected_matChain_eq`, `expected_randGroverState_eq`, `psi2Init`,
  `o2x2`, `w2x2`, `g2x2`, `expected_randGroverState_eq_liftTwoBlockVec`, `nominalSuccessProb`,
  `multiShotSuccessProb_nominalSuccessProb_gt_iff`, `heuristicGroupSolutions`.
- **Jensen inequality & `K = 1` variance**: `expected_amplitude_sq_le_expected_prob`,
  `expected_twoBlock_sq_le_expected_prob`, `expected_twoBlock_totalProb_le_expected_prob`,
  `variance_randGroverState_one_step`, `strict_jensen_gap_one_step`,
  `exists_strict_jensen_gap_witness`.

## Source correspondence
From `main.tex` (`arXiv:2310.05013v3`, Section 4.2 & Section 5.2):
- `\label{eq:diagO}`, `\label{eq:pi}`, `\label{eq:expectedGi}`, `\label{eq:independentGi}`:
  `diagOracleMat`, `groverStepMat`, `randGroverState`, `jointOracleDist`, `jointOraclePMF`,
  `expectedGroverStepMat_eq`, `expected_groverStepMat`, `expected_matChain_eq`,
  `expected_randGroverState_eq`, `randomizedGroverProd_uniformState_eq_randGroverState`.
- `\label{eq:minimize-cost-evaluated}` & `\widetilde{M} = M \cdot 2^{n-r}` (`main.tex:1513-1568`):
  `psi2Init`, `o2x2`, `w2x2`, `g2x2`, `expected_randGroverState_eq_liftTwoBlockVec`,
  `nominalSuccessProb`, `multiShotSuccessProb_nominalSuccessProb_gt_iff`, `heuristicGroupSolutions`.
- Jensen gap & variance (`main.tex:1542-1551`, `1785-1796`):
  `expected_amplitude_sq_le_expected_prob`, `expected_twoBlock_totalProb_le_expected_prob`,
  `variance_randGroverState_one_step`, `strict_jensen_gap_one_step`,
  `exists_strict_jensen_gap_witness`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix

/-! ### Genuine i.i.d. Probabilistic Diagonal Oracle Model -/

/-- Bernoulli sign distribution on `Bool`: `false ↦ (N - Mtilde) / (N - M)`,
`true ↦ (Mtilde - M) / (N - M)`. -/
noncomputable def entrySignDist (N M Mtilde : ℕ) (b : Bool) : ℝ :=
  if b then ((Mtilde - M : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)
  else ((N - Mtilde : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)
theorem entrySignDist_def (N M Mtilde : ℕ) :
    entrySignDist N M Mtilde = fun b : Bool ↦
      if b then ((Mtilde - M : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)
      else ((N - Mtilde : ℕ) : ℝ) / ((N - M : ℕ) : ℝ) := by rfl
@[simp, grind =] theorem entrySignDist_apply (N M Mtilde : ℕ) (b : Bool) :
    entrySignDist N M Mtilde b =
      if b then ((Mtilde - M : ℕ) : ℝ) / ((N - M : ℕ) : ℝ)
      else ((N - Mtilde : ℕ) : ℝ) / ((N - M : ℕ) : ℝ) := by rw [entrySignDist_def]

/-- `entrySignDist N M Mtilde` is a probability distribution when `M < N` and `M ≤ Mtilde ≤ N`. -/
theorem isProbDist_entrySignDist {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) : IsProbDist (entrySignDist N M Mtilde) := by
  rw [isProbDist_iff]
  refine ⟨fun b ↦ by cases b <;> simp only [entrySignDist_apply, Bool.false_eq_true, ↓reduceIte]
    <;> positivity, ?_⟩
  rw [Fintype.sum_bool]; simp only [entrySignDist_apply, Bool.false_eq_true, ↓reduceIte]
  have hden : (N : ℝ) - (M : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hMN).ne'
  rw [← add_div, Nat.cast_sub hMMt, Nat.cast_sub hMtN, Nat.cast_sub hMN.le]
  field_simp [hden]; ring

/-- Expected phase sign `(N + M - 2 * Mtilde) / (N - M)` of a non-solution diagonal oracle entry. -/
noncomputable def expectedEntrySign (N M Mtilde : ℕ) : ℝ :=
  ((N : ℝ) + (M : ℝ) - 2 * (Mtilde : ℝ)) / ((N - M : ℕ) : ℝ)
theorem expectedEntrySign_def (N M Mtilde : ℕ) :
    expectedEntrySign N M Mtilde =
      ((N : ℝ) + (M : ℝ) - 2 * (Mtilde : ℝ)) / ((N - M : ℕ) : ℝ) := by rfl

private lemma one_sub_expectedEntrySign_sq {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    1 - expectedEntrySign N M Mtilde ^ 2 =
      4 * ((Mtilde - M : ℕ) : ℝ) * ((N - Mtilde : ℕ) : ℝ) / ((N - M : ℕ) : ℝ) ^ 2 := by
  rw [expectedEntrySign_def, Nat.cast_sub hMMt, Nat.cast_sub hMtN, Nat.cast_sub hMN.le]
  have hden : (N : ℝ) - (M : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hMN).ne'
  field_simp [hden]; ring

/-- Exact single-entry expectation `∑ b, entrySignDist N M Mtilde b * bitSpin b`. -/
theorem sum_entrySignDist_mul_bitSpin {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ b : Bool, entrySignDist N M Mtilde b * bitSpin b) = expectedEntrySign N M Mtilde := by
  rw [Fintype.sum_bool]
  simp only [entrySignDist_apply, bitSpin_true, bitSpin_false, Bool.false_eq_true, ↓reduceIte,
    mul_one, mul_neg]
  rw [expectedEntrySign_def, Nat.cast_sub hMMt, Nat.cast_sub hMtN, Nat.cast_sub hMN.le]
  have hden : (N : ℝ) - (M : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hMN).ne'
  field_simp [hden]; ring

/-- Single-iteration i.i.d. product distribution over `Fin (N - M) → Bool`. -/
noncomputable def stepSignDist (N M Mtilde : ℕ) : (Fin (N - M) → Bool) → ℝ :=
  prodTypeDist (fun _ : Fin (N - M) ↦ entrySignDist N M Mtilde)
theorem stepSignDist_def (N M Mtilde : ℕ) :
    stepSignDist N M Mtilde =
      prodTypeDist (fun _ : Fin (N - M) ↦ entrySignDist N M Mtilde) := by rfl
@[simp, grind =] theorem stepSignDist_apply (N M Mtilde : ℕ) (v : Fin (N - M) → Bool) :
    stepSignDist N M Mtilde v = ∏ j : Fin (N - M), entrySignDist N M Mtilde (v j) := by
  rw [stepSignDist_def, prodTypeDist_apply]

/-- `stepSignDist N M Mtilde` is a probability distribution on `Fin (N - M) → Bool`. -/
theorem isProbDist_stepSignDist {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) : IsProbDist (stepSignDist N M Mtilde) :=
  isProbDist_prodTypeDist fun _ ↦ isProbDist_entrySignDist hMN hMMt hMtN

/-- Joint `K`-step i.i.d. product probability distribution over `Fin K → Fin (N - M) → Bool`. -/
noncomputable def jointOracleDist (N M Mtilde K : ℕ) : (Fin K → Fin (N - M) → Bool) → ℝ :=
  prodTypeDist (fun _ : Fin K ↦ stepSignDist N M Mtilde)
theorem jointOracleDist_def (N M Mtilde K : ℕ) :
    jointOracleDist N M Mtilde K = prodTypeDist (fun _ : Fin K ↦ stepSignDist N M Mtilde) := by rfl
@[simp, grind =] theorem jointOracleDist_apply (N M Mtilde K : ℕ)
    (ω : Fin K → Fin (N - M) → Bool) :
    jointOracleDist N M Mtilde K ω = ∏ i : Fin K, stepSignDist N M Mtilde (ω i) := by
  rw [jointOracleDist_def, prodTypeDist_apply]

/-- `jointOracleDist N M Mtilde K` is a probability distribution on `Fin K → Fin (N - M) → Bool`. -/
theorem isProbDist_jointOracleDist {N M Mtilde : ℕ} (K : ℕ) (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) : IsProbDist (jointOracleDist N M Mtilde K) :=
  isProbDist_prodTypeDist fun _ ↦ isProbDist_stepSignDist hMN hMMt hMtN

/-- Single-entry Bernoulli `PMF` on `Bool` associated with `entrySignDist`. -/
noncomputable def entrySignPMF {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) : PMF Bool := (isProbDist_entrySignDist hMN hMMt hMtN).toPMF
theorem entrySignPMF_def {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    entrySignPMF hMN hMMt hMtN = (isProbDist_entrySignDist hMN hMMt hMtN).toPMF := by rfl
/-- Single-step i.i.d. product `PMF` over `Fin (N - M) → Bool`. -/
noncomputable def stepSignPMF {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) : PMF (Fin (N - M) → Bool) :=
  prodPMF (fun _ : Fin (N - M) ↦ entrySignPMF hMN hMMt hMtN)
theorem stepSignPMF_def {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    stepSignPMF hMN hMMt hMtN =
      prodPMF (fun _ : Fin (N - M) ↦ entrySignPMF hMN hMMt hMtN) := by rfl
/-- Full `K`-step i.i.d. product `PMF` over `Fin K → Fin (N - M) → Bool`. -/
noncomputable def jointOraclePMF {N M Mtilde : ℕ} (K : ℕ) (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) : PMF (Fin K → Fin (N - M) → Bool) :=
  prodPMF (fun _ : Fin K ↦ stepSignPMF hMN hMMt hMtN)
theorem jointOraclePMF_def {N M Mtilde : ℕ} (K : ℕ) (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    jointOraclePMF K hMN hMMt hMtN = prodPMF (fun _ : Fin K ↦ stepSignPMF hMN hMMt hMtN) := by rfl

/-- `jointOraclePMF` coincides with `jointOracleDist` via `PMF.toProbDist`. -/
theorem toProbDist_jointOraclePMF {N M Mtilde : ℕ} (K : ℕ) (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    (jointOraclePMF K hMN hMMt hMtN).toProbDist = jointOracleDist N M Mtilde K := by
  rw [jointOraclePMF_def, toProbDist_prodPMF, jointOracleDist_def]; congr 1; funext _
  rw [stepSignPMF_def, toProbDist_prodPMF, stepSignDist_def]; congr 1; funext _
  rw [entrySignPMF_def]; exact IsProbDist.toProbDist_toPMF _

/-! ### Real Matrix Grover Chain and `QubitSpace n` Bridge -/

/-- Diagonal entry of the random phase oracle: `-1` on `i < M` and `bitSpin` on `i ≥ M`. -/
def diagOracleEntry (N M : ℕ) (v : Fin (N - M) → Bool) (i : Fin N) : ℝ :=
  if h : (i : ℕ) < M then -1 else bitSpin (v ⟨(i : ℕ) - M, by omega⟩)
theorem diagOracleEntry_def (N M : ℕ) (v : Fin (N - M) → Bool) :
    diagOracleEntry N M v =
      fun i : Fin N ↦ if h : (i : ℕ) < M then -1 else bitSpin (v ⟨(i : ℕ) - M, by omega⟩) := by rfl
@[simp] theorem diagOracleEntry_lt {N M : ℕ} (v : Fin (N - M) → Bool) {i : Fin N}
    (hi : (i : ℕ) < M) : diagOracleEntry N M v i = -1 := by rw [diagOracleEntry_def]; simp [hi]
@[simp] theorem diagOracleEntry_ge {N M : ℕ} (v : Fin (N - M) → Bool) {i : Fin N}
    (hi : M ≤ (i : ℕ)) : diagOracleEntry N M v i = bitSpin (v ⟨(i : ℕ) - M, by omega⟩) := by
  rw [diagOracleEntry_def]; simp [Nat.not_lt.mpr hi]

/-- Real `N × N` diagonal oracle matrix `diag(-1, ..., -1, V_1, ..., V_{N - M})`. -/
noncomputable def diagOracleMat (N M : ℕ) (v : Fin (N - M) → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (diagOracleEntry N M v)
theorem diagOracleMat_def (N M : ℕ) (v : Fin (N - M) → Bool) :
    diagOracleMat N M v = Matrix.diagonal (diagOracleEntry N M v) := by rfl
@[simp] theorem diagOracleMat_apply (N M : ℕ) (v : Fin (N - M) → Bool) (i j : Fin N) :
    diagOracleMat N M v i j = if i = j then diagOracleEntry N M v i else 0 := by
  rw [diagOracleMat_def, Matrix.diagonal_apply]

/-- Grover Householder diffusion matrix `(2 / N) 1 1^T - I` on `Fin N → ℝ`. -/
noncomputable def groverDiffusionMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  ((2 : ℝ) / (N : ℝ)) • Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ)) - 1
theorem groverDiffusionMat_def (N : ℕ) :
    groverDiffusionMat N =
      ((2 : ℝ) / (N : ℝ)) • Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ)) - 1 := by rfl
@[simp] theorem groverDiffusionMat_apply (N : ℕ) (i j : Fin N) :
    groverDiffusionMat N i j = (2 : ℝ) / (N : ℝ) - if i = j then 1 else 0 := by
  rw [groverDiffusionMat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    mul_one, Matrix.one_apply]
private lemma groverDiffusionMat_mulVec_apply (N : ℕ) (w : Fin N → ℝ) (i : Fin N) :
    (groverDiffusionMat N *ᵥ w) i = ((2 : ℝ) / (N : ℝ)) * (∑ j : Fin N, w j) - w i := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [groverDiffusionMat_apply, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]

/-- Single randomized Grover step matrix `groverDiffusionMat N * diagOracleMat N M v`. -/
noncomputable def groverStepMat (N M : ℕ) (v : Fin (N - M) → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  groverDiffusionMat N * diagOracleMat N M v
theorem groverStepMat_def (N M : ℕ) (v : Fin (N - M) → Bool) :
    groverStepMat N M v = groverDiffusionMat N * diagOracleMat N M v := by rfl
/-- Uniform initial real vector `(1 / √N, ..., 1 / √N)^T` in `Fin N → ℝ`. -/
noncomputable def uniformVec (N : ℕ) : Fin N → ℝ := fun _ ↦ 1 / Real.sqrt (N : ℝ)
theorem uniformVec_def (N : ℕ) : uniformVec N = fun _ ↦ 1 / Real.sqrt (N : ℝ) := by rfl
@[simp] theorem uniformVec_apply (N : ℕ) (i : Fin N) : uniformVec N i = 1 / Real.sqrt (N : ℝ) := by
  rw [uniformVec_def]

/-- Non-commutative `K`-step matrix product `G_K ⋯ G_1` along sample path `ω`. -/
noncomputable def matChain (N M : ℕ) :
    {K : ℕ} → (Fin K → Fin (N - M) → Bool) → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | K + 1, ω => groverStepMat N M (ω (Fin.last K)) * matChain N M (fun i : Fin K ↦ ω i.castSucc)
@[simp] theorem matChain_zero (N M : ℕ) (ω : Fin 0 → Fin (N - M) → Bool) :
    matChain N M ω = 1 := by rfl
theorem matChain_succ (N M K : ℕ) (ω : Fin (K + 1) → Fin (N - M) → Bool) :
    matChain N M ω =
      groverStepMat N M (ω (Fin.last K)) * matChain N M (fun i : Fin K ↦ ω i.castSucc) := by rfl
/-- Quantum state vector `matChain N M ω *ᵥ uniformVec N` in `Fin N → ℝ` for sample path `ω`. -/
noncomputable def randGroverState (N M : ℕ) {K : ℕ} (ω : Fin K → Fin (N - M) → Bool) : Fin N → ℝ :=
  matChain N M ω *ᵥ uniformVec N
theorem randGroverState_def (N M : ℕ) {K : ℕ} (ω : Fin K → Fin (N - M) → Bool) :
    randGroverState N M ω = matChain N M ω *ᵥ uniformVec N := by rfl

/-- Embedding of `u : Fin (2 ^ n) → ℝ` into `QubitSpace n` along `e`. -/
noncomputable def liftRealVec {n : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (u : Fin (2 ^ n) → ℝ) : QubitSpace n := WithLp.toLp 2 fun x ↦ (u (e x) : ℂ)
theorem liftRealVec_def {n : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (u : Fin (2 ^ n) → ℝ) :
    liftRealVec e u = WithLp.toLp 2 fun x ↦ (u (e x) : ℂ) := by rfl
@[simp] theorem liftRealVec_apply {n : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (u : Fin (2 ^ n) → ℝ) (x : Fin n → Bool) : (liftRealVec e u).ofLp x = (u (e x) : ℂ) := by
  rw [liftRealVec_def]
/-- Lifting `uniformVec (2 ^ n)` along `e : (Fin n → Bool) ≃ Fin (2 ^ n)` gives `uniformState n`. -/
theorem liftRealVec_uniformVec {n : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n)) :
    liftRealVec e (uniformVec (2 ^ n)) = uniformState n := by ext x; simp [uniformState_apply]
/-- Marked subset on `Fin n → Bool` corresponding to `v : Fin (2 ^ n - M) → Bool` under `e`. -/
noncomputable def sampleOracleSet {n M : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (v : Fin (2 ^ n - M) → Bool) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x ↦ diagOracleEntry (2 ^ n) M v (e x) = -1)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
theorem sampleOracleSet_def {n M : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (v : Fin (2 ^ n - M) → Bool) :
    sampleOracleSet e v = @Finset.filter (Fin n → Bool)
      (fun x ↦ diagOracleEntry (2 ^ n) M v (e x) = -1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl
@[simp, grind =] theorem mem_sampleOracleSet_iff {n M : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (v : Fin (2 ^ n - M) → Bool) (x : Fin n → Bool) :
    x ∈ sampleOracleSet e v ↔ diagOracleEntry (2 ^ n) M v (e x) = -1 := by
  rw [sampleOracleSet_def, @Finset.mem_filter]; simp

/-- Single-step bridge between `groverOperator (sampleOracleSet e v)` and `groverStepMat`. -/
theorem groverOperator_liftRealVec {n M : ℕ} (e : (Fin n → Bool) ≃ Fin (2 ^ n))
    (v : Fin (2 ^ n - M) → Bool) (u : Fin (2 ^ n) → ℝ) :
    groverOperator (sampleOracleSet e v) (liftRealVec e u) =
      liftRealVec e (groverStepMat (2 ^ n) M v *ᵥ u) := by
  ext x
  have hO : ∀ y : Fin n → Bool,
      (oraclePhaseFlip (sampleOracleSet e v) (liftRealVec e u)).ofLp y =
        ((diagOracleMat (2 ^ n) M v *ᵥ u) (e y) : ℂ) := fun y ↦ by
    rw [oraclePhaseFlip_apply, liftRealVec_apply, diagOracleMat_def, Matrix.mulVec_diagonal,
      Complex.ofReal_mul]
    have hpm : diagOracleEntry (2 ^ n) M v (e y) = -1 ∨ diagOracleEntry (2 ^ n) M v (e y) = 1 := by
      by_cases hy : (e y : ℕ) < M
      · exact Or.inl (diagOracleEntry_lt v hy)
      · rw [diagOracleEntry_ge v (Nat.le_of_not_lt hy)]; cases v ⟨(e y : ℕ) - M, by omega⟩ <;> simp
    rcases hpm with h1 | h1
    · simp only [mem_sampleOracleSet_iff, h1, ↓reduceIte]; push_cast; ring
    · have hne : (1 : ℝ) ≠ -1 := by norm_num
      simp only [mem_sampleOracleSet_iff, h1, hne, ↓reduceIte]; push_cast; ring
  rw [groverOperator_def, LinearIsometryEquiv.trans_apply, diffusionOp_apply, liftRealVec_apply,
    hO x, groverStepMat_def, ← Matrix.mulVec_mulVec, groverDiffusionMat_mulVec_apply]
  have hsum : (∑ y : Fin n → Bool,
      (oraclePhaseFlip (sampleOracleSet e v) (liftRealVec e u)).ofLp y) =
      ((∑ j : Fin (2 ^ n), (diagOracleMat (2 ^ n) M v *ᵥ u) j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hO (e.symm j), e.apply_symm_apply]
  rw [hsum]; push_cast; ring

/-- Multi-step bridge identifying `randomizedGroverProd` on `uniformState n` with
`randGroverState (2 ^ n) M ω`. -/
theorem randomizedGroverProd_uniformState_eq_randGroverState {n M K : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (ω : Fin K → Fin (2 ^ n - M) → Bool) :
    randomizedGroverProd (fun i : Fin K ↦ sampleOracleSet e (ω i)) (uniformState n) =
      liftRealVec e (randGroverState (2 ^ n) M ω) := by
  induction K with
  | zero =>
    rw [randomizedGroverProd_zero, randGroverState_def, matChain_zero, Matrix.one_mulVec,
      ← liftRealVec_uniformVec e]; rfl
  | succ K ih =>
    rw [randomizedGroverProd_succ, LinearIsometryEquiv.trans_apply]
    have hprev : (fun i : Fin K ↦ sampleOracleSet e (ω i.castSucc)) =
        (fun i : Fin K ↦ sampleOracleSet e ((fun j : Fin K ↦ ω j.castSucc) i)) := rfl
    rw [hprev, ih (fun j : Fin K ↦ ω j.castSucc), groverOperator_liftRealVec, randGroverState_def,
      randGroverState_def, matChain_succ, Matrix.mulVec_mulVec]

/-! ### Expected Grover Operator and Expected State Vector -/

/-- Diagonal entries of the expected oracle matrix (`-1` on `i < M`, `expectedEntrySign` else). -/
noncomputable def expectedDiagOracleEntry (N M Mtilde : ℕ) (i : Fin N) : ℝ :=
  if (i : ℕ) < M then -1 else expectedEntrySign N M Mtilde
theorem expectedDiagOracleEntry_def (N M Mtilde : ℕ) :
    expectedDiagOracleEntry N M Mtilde =
      fun i : Fin N ↦ if (i : ℕ) < M then -1 else expectedEntrySign N M Mtilde := by rfl
@[simp] theorem expectedDiagOracleEntry_lt {N M Mtilde : ℕ} {i : Fin N} (hi : (i : ℕ) < M) :
    expectedDiagOracleEntry N M Mtilde i = -1 := by rw [expectedDiagOracleEntry_def]; simp [hi]
@[simp] theorem expectedDiagOracleEntry_ge {N M Mtilde : ℕ} {i : Fin N} (hi : M ≤ (i : ℕ)) :
    expectedDiagOracleEntry N M Mtilde i = expectedEntrySign N M Mtilde := by
  rw [expectedDiagOracleEntry_def]; simp [Nat.not_lt.mpr hi]

/-- Expected diagonal oracle matrix `Matrix.diagonal (expectedDiagOracleEntry N M Mtilde)`. -/
noncomputable def expectedDiagOracleMat (N M Mtilde : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (expectedDiagOracleEntry N M Mtilde)
theorem expectedDiagOracleMat_def (N M Mtilde : ℕ) :
    expectedDiagOracleMat N M Mtilde =
      Matrix.diagonal (expectedDiagOracleEntry N M Mtilde) := by rfl

/-- Expected single-step Grover matrix `groverDiffusionMat N * expectedDiagOracleMat N M Mtilde`. -/
noncomputable def expectedGroverStepMat (N M Mtilde : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  groverDiffusionMat N * expectedDiagOracleMat N M Mtilde
theorem expectedGroverStepMat_def (N M Mtilde : ℕ) :
    expectedGroverStepMat N M Mtilde =
      groverDiffusionMat N * expectedDiagOracleMat N M Mtilde := by rfl

/-- Explicit rank-one outer-product minus diagonal decomposition of `expectedGroverStepMat`. -/
theorem expectedGroverStepMat_eq (N M Mtilde : ℕ) :
    expectedGroverStepMat N M Mtilde =
      ((2 : ℝ) / (N : ℝ)) • Matrix.of (fun _ j : Fin N ↦ expectedDiagOracleEntry N M Mtilde j) -
        expectedDiagOracleMat N M Mtilde := by
  ext i j
  rw [expectedGroverStepMat_def, Matrix.mul_apply, expectedDiagOracleMat_def, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.diagonal_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply, ↓reduceIte, groverDiffusionMat_apply]
    split_ifs with hij
    · subst hij; ring
    · ring
  · intro k _ hkj; simp [hkj]
  · intro hnj; exact absurd (Finset.mem_univ _) hnj

private lemma sum_stepSignDist_coord {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) (idx : Fin (N - M)) (g : Bool → ℝ) :
    (∑ v : Fin (N - M) → Bool, stepSignDist N M Mtilde v * g (v idx)) =
      ∑ b : Bool, entrySignDist N M Mtilde b * g b := by
  have hP := isProbDist_entrySignDist hMN hMMt hMtN
  rw [sum_typeProfile_eq_sum_otherTypes idx]
  simp_rw [stepSignDist_def, prodTypeDist_extendProfile, extendProfile_self]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hm : ∀ vo : OtherTypes (fun _ : Fin (N - M) ↦ Bool) idx,
      entrySignDist N M Mtilde b *
        otherTypeDist (fun _ : Fin (N - M) ↦ entrySignDist N M Mtilde) idx vo * g b =
        (entrySignDist N M Mtilde b * g b) *
          otherTypeDist (fun _ : Fin (N - M) ↦ entrySignDist N M Mtilde) idx vo := fun _ ↦ by ring
  simp_rw [hm, ← Finset.mul_sum, sum_otherTypeDist (fun _ ↦ hP) idx, mul_one]

private lemma sum_stepSignDist_mul_bitSpin {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) (idx : Fin (N - M)) :
    (∑ v : Fin (N - M) → Bool, stepSignDist N M Mtilde v * bitSpin (v idx)) =
      expectedEntrySign N M Mtilde :=
  (sum_stepSignDist_coord hMN hMMt hMtN idx bitSpin).trans
    (sum_entrySignDist_mul_bitSpin hMN hMMt hMtN)

/-- Exact expectation of `diagOracleMat` under `stepSignDist`. -/
theorem expected_diagOracleMat {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ v : Fin (N - M) → Bool, stepSignDist N M Mtilde v • diagOracleMat N M v) =
      expectedDiagOracleMat N M Mtilde := by
  ext i j
  rw [Matrix.sum_apply]; simp_rw [Matrix.smul_apply, smul_eq_mul, diagOracleMat_apply]
  rw [expectedDiagOracleMat_def, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi : (i : ℕ) < M
    · simp only [diagOracleEntry_lt _ hi, expectedDiagOracleEntry_lt hi, mul_neg, mul_one,
        Finset.sum_neg_distrib, (isProbDist_stepSignDist hMN hMMt hMtN).sum_eq_one]
    · have hge : M ≤ (i : ℕ) := Nat.le_of_not_lt hi
      simp_rw [diagOracleEntry_ge _ hge]; rw [expectedDiagOracleEntry_ge hge]
      exact sum_stepSignDist_mul_bitSpin hMN hMMt hMtN ⟨(i : ℕ) - M, by omega⟩
  · simp [hij]

/-- Expectation of a single randomized Grover step matrix `groverStepMat` under `stepSignDist`. -/
theorem expected_groverStepMat {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ v : Fin (N - M) → Bool, stepSignDist N M Mtilde v • groverStepMat N M v) =
      expectedGroverStepMat N M Mtilde := by
  simp_rw [groverStepMat_def, ← Matrix.mul_smul, ← Finset.mul_sum,
    expected_diagOracleMat hMN hMMt hMtN, expectedGroverStepMat_def]

private def splitLastEquiv (K : ℕ) (α : Type*) : (α × (Fin K → α)) ≃ (Fin (K + 1) → α) where
  toFun p j := if h : j.1 < K then p.2 ⟨j.1, h⟩ else p.1
  invFun ω := (ω (Fin.last K), fun i ↦ ω i.castSucc)
  left_inv _ := Prod.ext (by simp) (by ext i; simp [i.isLt])
  right_inv ω := by
    ext j; by_cases hj : j.1 < K
    · simp [hj]
    · have hj_eq : j = Fin.last K := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
      rw [hj_eq]; simp

/-- Exact matrix-chain expectation `E[G_K ⋯ G_1] = (expectedGroverStepMat N M Mtilde) ^ K` under
`jointOracleDist`. -/
theorem expected_matChain_eq {N M Mtilde K : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ ω : Fin K → Fin (N - M) → Bool, jointOracleDist N M Mtilde K ω • matChain N M ω) =
      expectedGroverStepMat N M Mtilde ^ K := by
  induction K with
  | zero =>
    have huniq : ∀ ω : Fin 0 → Fin (N - M) → Bool, jointOracleDist N M Mtilde 0 ω = 1 := fun ω ↦ by
      rw [jointOracleDist_apply, Finset.prod_eq_one]; intro i; exact Fin.elim0 i
    simp_rw [huniq, matChain_zero, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul, pow_zero]
  | succ K ih =>
    let e := splitLastEquiv K (Fin (N - M) → Bool)
    have hfactor : ∀ p : (Fin (N - M) → Bool) × (Fin K → Fin (N - M) → Bool),
        jointOracleDist N M Mtilde (K + 1) (e p) • matChain N M (e p) =
          (stepSignDist N M Mtilde p.1 • groverStepMat N M p.1) *
            (jointOracleDist N M Mtilde K p.2 • matChain N M p.2) := fun ⟨v, ωo⟩ ↦ by
      have hlast : e (v, ωo) (Fin.last K) = v := by simp [e, splitLastEquiv]
      have hinit : (fun i : Fin K ↦ e (v, ωo) i.castSucc) = ωo := by
        ext i; simp [e, splitLastEquiv, i.isLt]
      have hdist : jointOracleDist N M Mtilde (K + 1) (e (v, ωo)) =
          stepSignDist N M Mtilde v * jointOracleDist N M Mtilde K ωo := by
        rw [jointOracleDist_apply, Fin.prod_univ_castSucc, hlast, mul_comm]; congr 1
        rw [jointOracleDist_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [e, splitLastEquiv, i.isLt]
      rw [hdist, matChain_succ, hlast, hinit, ← smul_mul_smul_comm]
    rw [← Fintype.sum_equiv e _ _ (fun p ↦ (hfactor p).symm), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [expected_groverStepMat hMN hMMt hMtN, ih, pow_succ']

/-- Expected quantum state vector under `jointOracleDist` equals
`(expectedGroverStepMat N M Mtilde ^ K) *ᵥ uniformVec N`. -/
theorem expected_randGroverState_eq {N M Mtilde K : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ ω : Fin K → Fin (N - M) → Bool,
      jointOracleDist N M Mtilde K ω • randGroverState N M ω) =
      (expectedGroverStepMat N M Mtilde ^ K) *ᵥ uniformVec N := by
  simp_rw [randGroverState_def, ← Matrix.smul_mulVec]
  rw [← Matrix.sum_mulVec, expected_matChain_eq hMN hMMt hMtN]

/-! ### Exact `2 × 2` Block Reduction, Nominal Objective, and Heuristic Estimator -/

/-- Initial 2-dimensional block state `(1 / √N, 1 / √N)^T`. -/
noncomputable def psi2Init (N : ℕ) : Fin 2 → ℝ := ![1 / Real.sqrt (N : ℝ), 1 / Real.sqrt (N : ℝ)]
theorem psi2Init_def (N : ℕ) :
    psi2Init N = ![1 / Real.sqrt (N : ℝ), 1 / Real.sqrt (N : ℝ)] := by rfl
@[simp] theorem psi2Init_zero (N : ℕ) : psi2Init N 0 = 1 / Real.sqrt (N : ℝ) := by
  rw [psi2Init_def]; rfl
@[simp] theorem psi2Init_one (N : ℕ) : psi2Init N 1 = 1 / Real.sqrt (N : ℝ) := by
  rw [psi2Init_def]; rfl
/-- Compressed `2 × 2` expected oracle matrix `diag(-1, expectedEntrySign N M Mtilde)`. -/
noncomputable def o2x2 (N M Mtilde : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => expectedEntrySign N M Mtilde
theorem o2x2_def (N M Mtilde : ℕ) :
    o2x2 N M Mtilde = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => expectedEntrySign N M Mtilde := by rfl
@[simp] theorem o2x2_zero_zero (N M Mtilde : ℕ) : o2x2 N M Mtilde 0 0 = -1 := by rw [o2x2_def]; rfl
@[simp] theorem o2x2_zero_one (N M Mtilde : ℕ) : o2x2 N M Mtilde 0 1 = 0 := by rw [o2x2_def]; rfl
@[simp] theorem o2x2_one_zero (N M Mtilde : ℕ) : o2x2 N M Mtilde 1 0 = 0 := by rw [o2x2_def]; rfl
@[simp] theorem o2x2_one_one (N M Mtilde : ℕ) :
    o2x2 N M Mtilde 1 1 = expectedEntrySign N M Mtilde := by rw [o2x2_def]; rfl
private lemma o2x2_mulVec_zero (N M Mtilde : ℕ) (v : Fin 2 → ℝ) :
    (o2x2 N M Mtilde *ᵥ v) 0 = -v 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma o2x2_mulVec_one (N M Mtilde : ℕ) (v : Fin 2 → ℝ) :
    (o2x2 N M Mtilde *ᵥ v) 1 = expectedEntrySign N M Mtilde * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Compressed `2 × 2` Grover diffusion matrix `(2 / N) (1, 1)^T (M, N - M) - I`. -/
noncomputable def w2x2 (N M : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 : ℝ) * M / N - 1 | 0, 1 => (2 : ℝ) * ((N - M : ℕ) : ℝ) / N
    | 1, 0 => (2 : ℝ) * M / N | 1, 1 => (2 : ℝ) * ((N - M : ℕ) : ℝ) / N - 1
theorem w2x2_def (N M : ℕ) :
    w2x2 N M = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (2 : ℝ) * M / N - 1 | 0, 1 => (2 : ℝ) * ((N - M : ℕ) : ℝ) / N
      | 1, 0 => (2 : ℝ) * M / N | 1, 1 => (2 : ℝ) * ((N - M : ℕ) : ℝ) / N - 1 := by rfl
@[simp] theorem w2x2_zero_zero (N M : ℕ) : w2x2 N M 0 0 = (2 : ℝ) * M / N - 1 := by
  rw [w2x2_def]; rfl
@[simp] theorem w2x2_zero_one (N M : ℕ) :
    w2x2 N M 0 1 = (2 : ℝ) * ((N - M : ℕ) : ℝ) / N := by rw [w2x2_def]; rfl
@[simp] theorem w2x2_one_zero (N M : ℕ) : w2x2 N M 1 0 = (2 : ℝ) * M / N := by rw [w2x2_def]; rfl
@[simp] theorem w2x2_one_one (N M : ℕ) :
    w2x2 N M 1 1 = (2 : ℝ) * ((N - M : ℕ) : ℝ) / N - 1 := by rw [w2x2_def]; rfl
private lemma w2x2_mulVec_zero (N M : ℕ) (u : Fin 2 → ℝ) :
    (w2x2 N M *ᵥ u) 0 =
      ((2 : ℝ) * M / N - 1) * u 0 + ((2 : ℝ) * ((N - M : ℕ) : ℝ) / N) * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma w2x2_mulVec_one (N M : ℕ) (u : Fin 2 → ℝ) :
    (w2x2 N M *ᵥ u) 1 =
      ((2 : ℝ) * M / N) * u 0 + ((2 : ℝ) * ((N - M : ℕ) : ℝ) / N - 1) * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Compressed `2 × 2` expected Grover iteration matrix `w2x2 N M * o2x2 N M Mtilde`. -/
noncomputable def g2x2 (N M Mtilde : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := w2x2 N M * o2x2 N M Mtilde
theorem g2x2_def (N M Mtilde : ℕ) : g2x2 N M Mtilde = w2x2 N M * o2x2 N M Mtilde := by rfl
/-- Lift a 2-block vector `v : Fin 2 → ℝ` to `Fin N → ℝ` (`v 0` on `i < M`, `v 1` on `i ≥ M`). -/
def liftTwoBlockVec (N M : ℕ) (v : Fin 2 → ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) < M then v 0 else v 1
theorem liftTwoBlockVec_def (N M : ℕ) (v : Fin 2 → ℝ) :
    liftTwoBlockVec N M v = fun i : Fin N ↦ if (i : ℕ) < M then v 0 else v 1 := by rfl
@[simp] theorem liftTwoBlockVec_apply (N M : ℕ) (v : Fin 2 → ℝ) (i : Fin N) :
    liftTwoBlockVec N M v i = if (i : ℕ) < M then v 0 else v 1 := by rw [liftTwoBlockVec_def]
/-- Lifting `psi2Init N` reproduces `uniformVec N`. -/
theorem liftTwoBlockVec_psi2Init (N M : ℕ) :
    liftTwoBlockVec N M (psi2Init N) = uniformVec N := by
  ext i; simp only [liftTwoBlockVec_apply, psi2Init_zero, psi2Init_one, uniformVec_apply, ite_self]

private lemma card_fin_lt_eq {N M : ℕ} (hMN : M ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < M).card = M := by
  let emb : Fin M ↪ Fin N := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.isLt hMN⟩,
    fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have heq : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < M) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]
private lemma sum_fin_lt_ge {N M : ℕ} (hMN : M ≤ N) (a : ℝ) (g : Fin (N - M) → ℝ) :
    (∑ i : Fin N, if h : (i : ℕ) < M then a else g ⟨(i : ℕ) - M, by omega⟩) =
      (M : ℝ) * a + ∑ j : Fin (N - M), g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < M)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
      if h : (i : ℕ) < M then a else g ⟨(i : ℕ) - M, by omega⟩) = (M : ℝ) * a := by
    have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
        (if h : (i : ℕ) < M then a else g ⟨(i : ℕ) - M, by omega⟩) = a := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_fin_lt_eq hMN]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (i : ℕ) < M),
      if h : (i : ℕ) < M then a else g ⟨(i : ℕ) - M, by omega⟩) = ∑ j : Fin (N - M), g j := by
    symm; refine Finset.sum_bij (fun j _ ↦ ⟨M + j.1, by omega⟩) (fun _ _ ↦ by simp)
      (fun a b _ _ hab ↦ by ext; simpa using congrArg Fin.val hab)
      (fun i hi ↦ ⟨⟨i.1 - M, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
        by ext; have := (Finset.mem_filter.mp hi).2; simp; omega⟩)
      (fun j _ ↦ by
        split_ifs with hlt
        · simp at hlt
        · congr 1; ext; simp)
  rw [h1, h2]
private lemma sum_liftTwoBlockVec {N M : ℕ} (hMN : M ≤ N) (v : Fin 2 → ℝ) :
    (∑ i : Fin N, liftTwoBlockVec N M v i) = (M : ℝ) * v 0 + ((N - M : ℕ) : ℝ) * v 1 := by
  simpa [liftTwoBlockVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    sum_fin_lt_ge hMN (v 0) (fun _ ↦ v 1)

/-- Intertwining of `expectedGroverStepMat` and `g2x2` via `liftTwoBlockVec`. -/
theorem expectedGroverStepMat_mulVec_liftTwoBlockVec {N M Mtilde : ℕ} (hMN : M ≤ N)
    (v : Fin 2 → ℝ) :
    expectedGroverStepMat N M Mtilde *ᵥ liftTwoBlockVec N M v =
      liftTwoBlockVec N M (g2x2 N M Mtilde *ᵥ v) := by
  have hO : expectedDiagOracleMat N M Mtilde *ᵥ liftTwoBlockVec N M v =
      liftTwoBlockVec N M (o2x2 N M Mtilde *ᵥ v) := by
    ext i
    rw [expectedDiagOracleMat_def, Matrix.mulVec_diagonal, liftTwoBlockVec_apply,
      liftTwoBlockVec_apply]
    by_cases hi : (i : ℕ) < M
    · simp only [hi, ↓reduceIte, expectedDiagOracleEntry_lt hi, o2x2_mulVec_zero]; ring
    · simp only [hi, ↓reduceIte, expectedDiagOracleEntry_ge (Nat.le_of_not_lt hi), o2x2_mulVec_one]
  have hW : ∀ u : Fin 2 → ℝ,
      groverDiffusionMat N *ᵥ liftTwoBlockVec N M u = liftTwoBlockVec N M (w2x2 N M *ᵥ u) := by
    intro u; ext i; rw [groverDiffusionMat_mulVec_apply, sum_liftTwoBlockVec hMN]
    by_cases hi : (i : ℕ) < M
    · simp only [liftTwoBlockVec_apply, hi, ↓reduceIte, w2x2_mulVec_zero]; ring
    · simp only [liftTwoBlockVec_apply, hi, ↓reduceIte, w2x2_mulVec_one]; ring
  rw [expectedGroverStepMat_def, ← Matrix.mulVec_mulVec, hO, hW, g2x2_def, Matrix.mulVec_mulVec]
/-- Exact `2 × 2` block reduction of the expected `N`-dimensional state after `K` steps. -/
theorem expected_randGroverState_eq_liftTwoBlockVec {N M Mtilde K : ℕ} (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    (∑ ω : Fin K → Fin (N - M) → Bool,
      jointOracleDist N M Mtilde K ω • randGroverState N M ω) =
      liftTwoBlockVec N M ((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) := by
  rw [expected_randGroverState_eq hMN hMMt hMtN]
  induction K with
  | zero => simp [liftTwoBlockVec_psi2Init]
  | succ K ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, expectedGroverStepMat_mulVec_liftTwoBlockVec hMN.le,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Nominal single-shot success probability `M * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2`. -/
noncomputable def nominalSuccessProb (N M Mtilde K : ℕ) : ℝ :=
  (M : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2
theorem nominalSuccessProb_def :
    nominalSuccessProb =
      fun N M Mtilde K : ℕ ↦ (M : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 := by rfl
@[simp, grind =] theorem nominalSuccessProb_apply (N M Mtilde K : ℕ) :
    nominalSuccessProb N M Mtilde K =
      (M : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 := by rw [nominalSuccessProb_def]
private def twoBlockWeightedNormSq (N M : ℕ) (v : Fin 2 → ℝ) : ℝ :=
  (M : ℝ) * (v 0) ^ 2 + ((N - M : ℕ) : ℝ) * (v 1) ^ 2
private lemma twoBlockWeightedNormSq_g2x2_le {N M Mtilde : ℕ} (hN : 0 < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) (v : Fin 2 → ℝ) :
    twoBlockWeightedNormSq N M (g2x2 N M Mtilde *ᵥ v) ≤ twoBlockWeightedNormSq N M v := by
  have hMN : M ≤ N := le_trans hMMt hMtN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hw_eq : ∀ u : Fin 2 → ℝ,
      twoBlockWeightedNormSq N M (w2x2 N M *ᵥ u) = twoBlockWeightedNormSq N M u := fun u ↦ by
    simp only [twoBlockWeightedNormSq, w2x2_mulVec_zero, w2x2_mulVec_one, Nat.cast_sub hMN]
    field_simp [hN_ne]; ring
  have hq : expectedEntrySign N M Mtilde ^ 2 ≤ 1 := by
    by_cases hlt : M < N
    · have h0 : 0 ≤ 1 - expectedEntrySign N M Mtilde ^ 2 := by
        rw [one_sub_expectedEntrySign_sq hlt hMMt hMtN]; positivity
      linarith
    · rw [expectedEntrySign_def, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt), Nat.cast_zero,
        div_zero]; norm_num
  rw [g2x2_def, ← Matrix.mulVec_mulVec, hw_eq]
  simp only [twoBlockWeightedNormSq, o2x2_mulVec_zero, o2x2_mulVec_one, neg_sq, mul_pow]
  have hle := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg (v 1)) hq)
    (Nat.cast_nonneg (N - M))
  linarith
/-- Whenever `M ≤ Mtilde ≤ N`, `nominalSuccessProb N M Mtilde K` lies in `[0, 1]`. -/
theorem nominalSuccessProb_mem_Icc {N M Mtilde : ℕ} (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N)
    (K : ℕ) : nominalSuccessProb N M Mtilde K ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc]; refine ⟨by rw [nominalSuccessProb_apply]; positivity, ?_⟩
  by_cases hN : 0 < N
  · have hMN : M ≤ N := le_trans hMMt hMtN
    have hpow : ∀ k : ℕ, twoBlockWeightedNormSq N M ((g2x2 N M Mtilde ^ k) *ᵥ psi2Init N) ≤
        twoBlockWeightedNormSq N M (psi2Init N) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact (twoBlockWeightedNormSq_g2x2_le hN hMMt hMtN _).trans ih
    have hinit : twoBlockWeightedNormSq N M (psi2Init N) = 1 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [twoBlockWeightedNormSq, psi2Init_zero, psi2Init_one, one_div_pow,
        Real.sq_sqrt hN_pos.le, Nat.cast_sub hMN]; field_simp [hN_pos.ne']; ring
    have hbound := (hpow K).trans_eq hinit
    have hterm : 0 ≤ ((N - M : ℕ) : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 1) ^ 2 := by
      positivity
    rw [nominalSuccessProb_apply]; simp only [twoBlockWeightedNormSq] at hbound; linarith
  · simp [nominalSuccessProb_apply, show M = 0 by omega]
/-- Nominal optimization constraint equivalence: for `M ≤ Mtilde ≤ N`, `1 ≤ J`, and `0 < ε`,
`multiShotSuccessProb (nominalSuccessProb N M Mtilde K) J > 1 - ε` iff
`nominalSuccessProb N M Mtilde K > 1 - ε ^ (1 / J)`. -/
theorem multiShotSuccessProb_nominalSuccessProb_gt_iff {N M Mtilde K J : ℕ} {ε : ℝ}
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) (hJ : 1 ≤ J) (hε0 : 0 < ε) :
    multiShotSuccessProb (nominalSuccessProb N M Mtilde K) J > 1 - ε ↔
      nominalSuccessProb N M Mtilde K > 1 - ε ^ ((1 : ℝ) / (J : ℝ)) :=
  multiShotSuccessProb_gt_iff (nominalSuccessProb_mem_Icc hMMt hMtN K).2 hJ hε0

/-- Heuristic estimator `M * 2 ^ (n - r)` for the solution count of an `r`-equation group. -/
def heuristicGroupSolutions (M n r : ℕ) : ℕ := M * 2 ^ (n - r)
theorem heuristicGroupSolutions_def :
    heuristicGroupSolutions = fun M n r : ℕ ↦ M * 2 ^ (n - r) := by rfl
@[simp, grind =] theorem heuristicGroupSolutions_apply (M n r : ℕ) :
    heuristicGroupSolutions M n r = M * 2 ^ (n - r) := by rw [heuristicGroupSolutions_def]
/-- `heuristicGroupSolutions M n r` is always at least `M`. -/
theorem le_heuristicGroupSolutions (M n r : ℕ) : M ≤ heuristicGroupSolutions M n r := by
  rw [heuristicGroupSolutions_apply]
  exact Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (by positivity))
/-- When `0 < M` and `r < n`, `heuristicGroupSolutions M n r` strictly exceeds `M`. -/
theorem lt_heuristicGroupSolutions {M n r : ℕ} (hM : 0 < M) (hrn : r < n) :
    M < heuristicGroupSolutions M n r := by
  rw [heuristicGroupSolutions_apply]
  exact (Nat.lt_mul_iff_one_lt_right hM).mpr (Nat.one_lt_two_pow (by omega))
/-- Whenever `r ≤ n` and `M ≤ 2 ^ r`, `heuristicGroupSolutions M n r` is at most `2 ^ n`. -/
theorem heuristicGroupSolutions_le_two_pow {M n r : ℕ} (hrn : r ≤ n) (hM : M ≤ 2 ^ r) :
    heuristicGroupSolutions M n r ≤ 2 ^ n := by
  calc
    heuristicGroupSolutions M n r = M * 2 ^ (n - r) := heuristicGroupSolutions_apply M n r
    _ ≤ 2 ^ r * 2 ^ (n - r) := Nat.mul_le_mul_right _ hM
    _ = 2 ^ (r + (n - r)) := (Nat.pow_add 2 r (n - r)).symm
    _ = 2 ^ n := by rw [Nat.add_sub_of_le hrn]

/-! ### Jensen Gap and Exact `K = 1` Variance -/

/-- Jensen's inequality on `jointOracleDist`: the squared expected coordinate amplitude is at most
the expected Born measurement probability. -/
theorem expected_amplitude_sq_le_expected_prob {N M Mtilde K : ℕ} (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) (i : Fin N) :
    ((∑ ω : Fin K → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde K ω • randGroverState N M ω) i) ^ 2 ≤
      ∑ ω : Fin K → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde K ω * (randGroverState N M ω i) ^ 2 := by
  have hP := isProbDist_jointOracleDist K hMN hMMt hMtN
  rw [Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul]
  exact Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ
    (jointOracleDist N M Mtilde K) (fun ω ↦ randGroverState N M ω i)
    (fun ω _ ↦ hP.nonneg ω) hP.sum_eq_one even_two

/-- Combining the `2 × 2` block reduction with Jensen's inequality gives
`(((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 ≤ E[p_0]` when `0 < M < N` and `M ≤ Mtilde ≤ N`. -/
theorem expected_twoBlock_sq_le_expected_prob {N M Mtilde K : ℕ} (hM : 0 < M) (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 ≤
      ∑ ω : Fin K → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde K ω *
          (randGroverState N M ω ⟨0, lt_trans hM hMN⟩) ^ 2 := by
  have h2 := congrFun (expected_randGroverState_eq_liftTwoBlockVec (K := K) hMN hMMt hMtN)
    ⟨0, lt_trans hM hMN⟩
  simp only [liftTwoBlockVec_apply, hM, ↓reduceIte] at h2
  rw [← h2]; exact expected_amplitude_sq_le_expected_prob hMN hMMt hMtN ⟨0, lt_trans hM hMN⟩

/-- Total expected solution probability lower bound over all `M` true solutions. -/
theorem expected_twoBlock_totalProb_le_expected_prob {N M Mtilde K : ℕ} (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    (M : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 ≤
      ∑ ω : Fin K → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde K ω *
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
            (randGroverState N M ω i) ^ 2 := by
  have hsum_term : (∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
      (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2) =
      (M : ℝ) * (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, card_fin_lt_eq hMN.le]
  have hle : (∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
      (((g2x2 N M Mtilde ^ K) *ᵥ psi2Init N) 0) ^ 2) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < M),
        ∑ ω : Fin K → Fin (N - M) → Bool,
          jointOracleDist N M Mtilde K ω * (randGroverState N M ω i) ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h2 := congrFun (expected_randGroverState_eq_liftTwoBlockVec (K := K) hMN hMMt hMtN) i
    simp only [liftTwoBlockVec_apply, (Finset.mem_filter.mp hi).2, ↓reduceIte] at h2
    rw [← h2]; exact expected_amplitude_sq_le_expected_prob hMN hMMt hMtN i
  rw [← hsum_term]; refine hle.trans_eq ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_stepSignDist_mul_prod {L : ℕ} (P : Bool → ℝ) (f : Fin L → Bool → ℝ) :
    (∑ v : Fin L → Bool, prodTypeDist (fun _ : Fin L ↦ P) v * ∏ j : Fin L, f j (v j)) =
      ∏ j : Fin L, ∑ b : Bool, P b * f j b := by
  simp_rw [prodTypeDist_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j b ↦ P b * f j b).symm

private lemma variance_sum_centered_bitSpin {N M Mtilde : ℕ} (hMN : M < N) (hMMt : M ≤ Mtilde)
    (hMtN : Mtilde ≤ N) :
    (∑ v : Fin (N - M) → Bool,
      stepSignDist N M Mtilde v *
        (∑ j : Fin (N - M), (bitSpin (v j) - expectedEntrySign N M Mtilde)) ^ 2) =
      ((N - M : ℕ) : ℝ) * (1 - expectedEntrySign N M Mtilde ^ 2) := by
  let q := expectedEntrySign N M Mtilde
  have hP := isProbDist_entrySignDist hMN hMMt hMtN
  have hmean0 : (∑ b : Bool, entrySignDist N M Mtilde b * (bitSpin b - q)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul,
      sum_entrySignDist_mul_bitSpin hMN hMMt hMtN]; exact sub_self q
  have hvar1 : (∑ b : Bool, entrySignDist N M Mtilde b * (bitSpin b - q) ^ 2) = 1 - q ^ 2 := by
    have hsub : ∀ b : Bool, entrySignDist N M Mtilde b * (bitSpin b - q) ^ 2 =
        entrySignDist N M Mtilde b * (1 + q ^ 2) -
          2 * q * (entrySignDist N M Mtilde b * bitSpin b) := fun b ↦ by cases b <;> simp <;> ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hP.sum_eq_one,
      sum_entrySignDist_mul_bitSpin hMN hMMt hMtN]
    change 1 * (1 + q ^ 2) - 2 * q * q = 1 - q ^ 2; ring
  have hexpand : ∀ v : Fin (N - M) → Bool,
      stepSignDist N M Mtilde v * (∑ j : Fin (N - M), (bitSpin (v j) - q)) ^ 2 =
        ∑ j : Fin (N - M), ∑ k : Fin (N - M),
          stepSignDist N M Mtilde v * ((bitSpin (v j) - q) * (bitSpin (v k) - q)) := fun v ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  change (∑ v : Fin (N - M) → Bool,
      stepSignDist N M Mtilde v * (∑ j : Fin (N - M), (bitSpin (v j) - q)) ^ 2) =
    ((N - M : ℕ) : ℝ) * (1 - q ^ 2)
  simp_rw [hexpand]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  have hterm : ∀ j k : Fin (N - M),
      (∑ v : Fin (N - M) → Bool,
        stepSignDist N M Mtilde v * ((bitSpin (v j) - q) * (bitSpin (v k) - q))) =
        if j = k then 1 - q ^ 2 else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← sq]
      exact (sum_stepSignDist_coord hMN hMMt hMtN j _).trans hvar1
    · simp only [hjk, ↓reduceIte]
      let f : Fin (N - M) → Bool → ℝ := fun i b ↦ if i = j ∨ i = k then bitSpin b - q else 1
      have hprod : ∀ v : Fin (N - M) → Bool,
          (bitSpin (v j) - q) * (bitSpin (v k) - q) = ∏ i : Fin (N - M), f i (v i) := fun v ↦ by
        rw [← Finset.prod_subset (Finset.subset_univ ({j, k} : Finset (Fin (N - M))))
          (fun i _ hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [f, hi.1, hi.2]), Finset.prod_pair hjk]; simp [f]
      simp_rw [hprod, stepSignDist_def, sum_stepSignDist_mul_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp only [f, true_or, ↓reduceIte]; exact hmean0)
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

private lemma affine_variance_eq {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P)
    (Y : α → ℝ) (c a μ : ℝ) (hμ : (∑ v : α, P v * Y v) = μ) :
    (∑ v : α, P v * (c + a * Y v) ^ 2) - (∑ v : α, P v * (c + a * Y v)) ^ 2 =
      a ^ 2 * ∑ v : α, P v * (Y v - μ) ^ 2 := by
  have hexp : (∑ v : α, P v * (c + a * Y v)) = c + a * μ := by
    have h1 : ∀ v : α, P v * (c + a * Y v) = c * P v + a * (P v * Y v) := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hP.sum_eq_one, hμ, mul_one]
  have hsq1 : ∀ v : α, P v * (c + a * Y v) ^ 2 =
      c ^ 2 * P v + 2 * c * a * (P v * Y v) + a ^ 2 * (P v * Y v ^ 2) := fun _ ↦ by ring
  have hsq2 : ∀ v : α, P v * (Y v - μ) ^ 2 =
      P v * Y v ^ 2 - 2 * μ * (P v * Y v) + μ ^ 2 * P v := fun _ ↦ by ring
  simp_rw [hsq1, hsq2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hP.sum_eq_one, hμ, hexp]; ring

/-- Exact single-step (`K = 1`) Jensen variance gap for the first solution coordinate:
`E[p_0] - |E[ψ_0]|² = 16 (Mtilde - M) (N - Mtilde) / (N^3 (N - M))`. -/
theorem variance_randGroverState_one_step {N M Mtilde : ℕ} (hM : 0 < M) (hMN : M < N)
    (hMMt : M ≤ Mtilde) (hMtN : Mtilde ≤ N) :
    (∑ ω : Fin 1 → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde 1 ω * (randGroverState N M ω ⟨0, lt_trans hM hMN⟩) ^ 2) -
      ((∑ ω : Fin 1 → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde 1 ω • randGroverState N M ω) ⟨0, lt_trans hM hMN⟩) ^ 2 =
      16 * ((Mtilde - M : ℕ) : ℝ) * ((N - Mtilde : ℕ) : ℝ) /
        ((N : ℝ) ^ 3 * ((N - M : ℕ) : ℝ)) := by
  let idx0 : Fin N := ⟨0, lt_trans hM hMN⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hM hMN)
  have hNM_pos : (0 : ℝ) < (N - M : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
  let e1 : (Fin (N - M) → Bool) ≃ (Fin 1 → Fin (N - M) → Bool) :=
    (Equiv.funUnique (Fin 1) (Fin (N - M) → Bool)).symm
  have hstate_v : ∀ v : Fin (N - M) → Bool,
      randGroverState N M (e1 v) idx0 =
        (1 - 2 * (M : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ) +
          (2 / ((N : ℝ) * Real.sqrt (N : ℝ))) * ∑ j : Fin (N - M), bitSpin (v j) := fun v ↦ by
    rw [randGroverState_def, matChain_succ, matChain_zero, mul_one]
    change (groverStepMat N M v *ᵥ uniformVec N) idx0 = _
    rw [groverStepMat_def, ← Matrix.mulVec_mulVec, groverDiffusionMat_mulVec_apply]
    have hO : ∀ i : Fin N, (diagOracleMat N M v *ᵥ uniformVec N) i =
        if h : (i : ℕ) < M then -(1 / Real.sqrt (N : ℝ))
        else bitSpin (v ⟨(i : ℕ) - M, by omega⟩) / Real.sqrt (N : ℝ) := fun i ↦ by
      rw [diagOracleMat_def, Matrix.mulVec_diagonal, uniformVec_apply]
      by_cases hi : (i : ℕ) < M
      · simp only [hi, ↓reduceDIte, diagOracleEntry_lt v hi]; ring
      · simp only [hi, ↓reduceDIte, diagOracleEntry_ge v (Nat.le_of_not_lt hi)]; ring
    have hsumO : (∑ i : Fin N, (diagOracleMat N M v *ᵥ uniformVec N) i) =
        (-(M : ℝ) + ∑ j : Fin (N - M), bitSpin (v j)) / Real.sqrt (N : ℝ) := by
      simp_rw [hO]
      rw [sum_fin_lt_ge hMN.le (-(1 / Real.sqrt (N : ℝ)))
        (fun j ↦ bitSpin (v j) / Real.sqrt (N : ℝ)), ← Finset.sum_div]; ring
    have hidx0 : (idx0 : ℕ) < M := hM
    rw [hsumO, hO idx0]; simp only [hidx0, ↓reduceDIte]; ring
  have hdist1 : ∀ v : Fin (N - M) → Bool,
      jointOracleDist N M Mtilde 1 (e1 v) = stepSignDist N M Mtilde v := fun v ↦ by
    rw [jointOracleDist_apply, Fin.prod_univ_one]; rfl
  rw [Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv e1 _ _ (fun v ↦ by rw [hdist1 v, hstate_v v]),
    ← Fintype.sum_equiv e1 _ _ (fun v ↦ by rw [hdist1 v, hstate_v v])]
  have hmeanY : (∑ v : Fin (N - M) → Bool, stepSignDist N M Mtilde v *
      ∑ j : Fin (N - M), bitSpin (v j)) =
      ((N - M : ℕ) : ℝ) * expectedEntrySign N M Mtilde := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [fun j ↦ sum_stepSignDist_mul_bitSpin hMN hMMt hMtN j, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  rw [affine_variance_eq (isProbDist_stepSignDist hMN hMMt hMtN)
    (fun v ↦ ∑ j : Fin (N - M), bitSpin (v j))
    ((1 - 2 * (M : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ)) (2 / ((N : ℝ) * Real.sqrt (N : ℝ)))
    (((N - M : ℕ) : ℝ) * expectedEntrySign N M Mtilde) hmeanY]
  have hsub_sum : ∀ v : Fin (N - M) → Bool,
      (∑ j : Fin (N - M), bitSpin (v j)) - ((N - M : ℕ) : ℝ) * expectedEntrySign N M Mtilde =
        ∑ j : Fin (N - M), (bitSpin (v j) - expectedEntrySign N M Mtilde) := fun _ ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp_rw [hsub_sum, variance_sum_centered_bitSpin hMN hMMt hMtN]
  have hsq_a : (2 / ((N : ℝ) * Real.sqrt (N : ℝ))) ^ 2 = 4 / (N : ℝ) ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
  rw [hsq_a, one_sub_expectedEntrySign_sq hMN hMMt hMtN]
  field_simp [hN_pos.ne', hNM_pos.ne']; ring

/-- Strict single-step Jensen inequality whenever `0 < M < Mtilde < N`. -/
theorem strict_jensen_gap_one_step {N M Mtilde : ℕ} (hM : 0 < M) (hMMt : M < Mtilde)
    (hMtN : Mtilde < N) :
    (((g2x2 N M Mtilde ^ 1) *ᵥ psi2Init N) 0) ^ 2 <
      ∑ ω : Fin 1 → Fin (N - M) → Bool,
        jointOracleDist N M Mtilde 1 ω *
          (randGroverState N M ω ⟨0, lt_trans hM (lt_trans hMMt hMtN)⟩) ^ 2 := by
  have hMN : M < N := lt_trans hMMt hMtN
  have hvar := variance_randGroverState_one_step hM hMN hMMt.le hMtN.le
  have h2 := congrFun (expected_randGroverState_eq_liftTwoBlockVec (K := 1) hMN hMMt.le hMtN.le)
    ⟨0, lt_trans hM hMN⟩
  simp only [liftTwoBlockVec_apply, hM, ↓reduceIte] at h2
  have hpos : 0 < 16 * ((Mtilde - M : ℕ) : ℝ) * ((N - Mtilde : ℕ) : ℝ) /
      ((N : ℝ) ^ 3 * ((N - M : ℕ) : ℝ)) := by
    have : (0 : ℝ) < ((Mtilde - M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMMt)
    have : (0 : ℝ) < ((N - Mtilde : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMtN)
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hM hMN)
    have : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
    positivity
  rw [← h2]; linarith

/-- Concrete finite witness (`N = 4, M = 1, Mtilde = 2, K = 1`) for the strict Jensen gap. -/
theorem exists_strict_jensen_gap_witness :
    ∃ (N M Mtilde : ℕ) (hM : 0 < M) (hMN : M < N),
      M ≤ Mtilde ∧ Mtilde ≤ N ∧
      (((g2x2 N M Mtilde ^ 1) *ᵥ psi2Init N) 0) ^ 2 <
        ∑ ω : Fin 1 → Fin (N - M) → Bool,
          jointOracleDist N M Mtilde 1 ω * (randGroverState N M ω ⟨0, lt_trans hM hMN⟩) ^ 2 :=
  ⟨4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    strict_jensen_gap_one_step (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2310_05013
