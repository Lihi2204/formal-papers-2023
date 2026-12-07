module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhu, Yifeng Xiong, Junsheng Mu, Ronghui
   Zhang, Xiaojun Jing, "Efficient Spectrum Sharing Between Coexisting OFDM Radar and Downlink
   Multiuser Communication Systems", arXiv:2308.02298 (v2), https://arxiv.org/abs/2308.02298.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2308_02298.MatrixFormulation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Quadratic Transform, Joint Design Algorithm, and Radar-Constrained Power Saturation

This module formalizes the multi-ratio fractional programming quadratic transform (Problem (21),
Equations (22)–(23)) and Algorithm 1 (Joint Design Algorithm) from Section III-B of the paper,
together with the radar-SINR-induced communication power ceiling, interference trade-offs, and
sum-rate saturation properties analyzed in Sections IV and V.

## Main declarations

- `Papers.arxiv_2308_02298.matrixSignalTerm` and
  `Papers.arxiv_2308_02298.matrixInterfNoiseTerm`: numerator $A_{n,k}(\bm{P})$ and denominator
  $B_{n,k}(\bm{P})$ of the $(n,k)$ fractional ratio in Equation (18).
- `Papers.arxiv_2308_02298.quadTransformInner`: scalar quadratic-transform expression
  $1 + 2 y \sqrt{A} - y^2 B$.
- `Papers.arxiv_2308_02298.quadTransformObj`: quadratic-transform objective $Q(\bm{P}, \bm{Y})$.
- `Papers.arxiv_2308_02298.optimalAuxY`: closed-form optimal auxiliary variable
  $y_{n,k}^*(\bm{P})$.
- `Papers.arxiv_2308_02298.quadTransformObj_le_matrixSumRate` and
  `Papers.arxiv_2308_02298.quadTransformObj_optimalAuxY_eq_matrixSumRate`: equivalence between
  the quadratic-transform problem (21) and the matrix fractional program (20).
- `Papers.arxiv_2308_02298.matrixAlignedInterfNoiseTerm`,
  `Papers.arxiv_2308_02298.quadTransformAlignedObj`,
  `Papers.arxiv_2308_02298.quadTransformAlignedObj_optimalAuxY_eq_matrixAlignedSumRate`, and
  `Papers.arxiv_2308_02298.quadTransformAlignedObj_le_matrixAlignedSumRate`: aligned quadratic
  transform for heterogeneous channel-to-noise ratios.
- `Papers.arxiv_2308_02298.algorithm1_monotone_improvement`,
  `Papers.arxiv_2308_02298.matrixSumRate_le_upperBound`, and
  `Papers.arxiv_2308_02298.algorithm1_tendsto`: monotone non-decreasing objective ascent and
  convergence of Algorithm 1 objective iterates.
- `Papers.arxiv_2308_02298.convex_setOf_isMatrixFeasible`,
  `Papers.arxiv_2308_02298.convex_setOf_isMatrixSubcarrierSumFeasible`,
  `Papers.arxiv_2308_02298.quadTransformInner_concave`,
  `Papers.arxiv_2308_02298.concaveOn_quadTransformObj`, and
  `Papers.arxiv_2308_02298.concaveOn_quadTransformObj_subcarrierSum`: convexity of the feasible
  set and full fixed-$\bm{Y}$ concavity of $Q(\bm{P}, \bm{Y})$ in $\bm{P}$ for $Y_{n,k} \ge 0$.
- `Papers.arxiv_2308_02298.origSumRate_le_zero_radarInterf`,
  `Papers.arxiv_2308_02298.isOrigFeasible_mono_mu`,
  `Papers.arxiv_2308_02298.radarSINRPowerThreshold`,
  `Papers.arxiv_2308_02298.radarSINRPowerThreshold_anti_mu`,
  `Papers.arxiv_2308_02298.total_commPower_le_radarSINRPowerThreshold`, and
  `Papers.arxiv_2308_02298.isOrigFeasible_iff_of_pcMax_ge_threshold`: radar interference bound,
  monotone SINR trade-offs, communication power ceiling, and sum-rate saturation beyond the
  threshold.
- `Papers.arxiv_2308_02298.exists_nondegenerate_matrixFeasible_and_threshold`: non-vacuity
  witness on a two-subcarrier, two-user system.

## Source correspondence

- `quadTransformObj`: `\label{OP2}` (Problem (21) and Equation (22)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v2`).
- `optimalAuxY`: `\label{y}` (Equation (23)) in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v2`).
- `algorithm1_monotone_improvement`, `algorithm1_tendsto`, `convex_setOf_isMatrixFeasible`,
  `convex_setOf_isMatrixSubcarrierSumFeasible`, `quadTransformInner_concave`,
  `concaveOn_quadTransformObj`, and `concaveOn_quadTransformObj_subcarrierSum`: Algorithm 1
  (Joint Design Algorithm, lines 300–329) in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v2`).
- `origSumRate_le_zero_radarInterf`, `isOrigFeasible_mono_mu`,
  `radarSINRPowerThreshold_anti_mu`, `total_commPower_le_radarSINRPowerThreshold`, and
  `isOrigFeasible_iff_of_pcMax_ge_threshold`: Section IV (lines 372–384) and Section V
  (lines 405–406) in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v2`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02298

open Finset Matrix

section QuadraticTransform

variable {N K : ℕ}

/-- Signal numerator $A_{n,k}(\bm{P}) = \bm{\alpha}_{n,k}^T \bm{P} \bm{v}_n$ of the $(n,k)$ ratio
in Equation (18). -/
noncomputable def matrixSignalTerm (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  vecMatrixCol (alphaVec h σc n k) P n

theorem matrixSignalTerm_def (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    matrixSignalTerm h σc P n k = vecMatrixCol (alphaVec h σc n k) P n :=
  rfl

/-- Interference-plus-noise denominator
$B_{n,k}(\bm{P}) = \bm{\beta}_{n,k}^T \bm{P} \bm{v}_n +
  \eta \sum_{i \ne k} \bm{\alpha}_{n,i}^T \bm{P} \bm{v}_n + 1$ of the $(n,k)$ ratio in
Equation (18). -/
noncomputable def matrixInterfNoiseTerm (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  vecMatrixCol (betaVec s σc n k) P n +
    η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1

theorem matrixInterfNoiseTerm_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    matrixInterfNoiseTerm h s σc η P n k =
      vecMatrixCol (betaVec s σc n k) P n +
        η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1 :=
  rfl

theorem matrixSignalTerm_nonneg (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K)
    (hP : 0 ≤ P k.castSucc n) :
    0 ≤ matrixSignalTerm h σc P n k := by
  rw [matrixSignalTerm_def, vecMatrixCol_alphaVec]
  positivity

theorem matrixInterfNoiseTerm_pos (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K)
    (hη : 0 ≤ η) (hP : ∀ i, 0 ≤ P i n) :
    0 < matrixInterfNoiseTerm h s σc η P n k := by
  rw [matrixInterfNoiseTerm_def, vecMatrixCol_betaVec]
  have h1 : 0 ≤ ((s n k) ^ 2 / (σc k) ^ 2) * P (Fin.last K) n :=
    mul_nonneg (by positivity) (hP (Fin.last K))
  have h2 : 0 ≤ η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) := by
    refine mul_nonneg hη (sum_nonneg fun i _ ↦ ?_)
    rw [vecMatrixCol_alphaVec]
    exact mul_nonneg (by positivity) (hP i.castSucc)
  linarith

/-- Scalar quadratic-transform inner expression $1 + 2 y \sqrt{A} - y^2 B$. -/
noncomputable def quadTransformInner (A B y : ℝ) : ℝ :=
  1 + 2 * y * √A - y ^ 2 * B

theorem quadTransformInner_def (A B y : ℝ) :
    quadTransformInner A B y = 1 + 2 * y * √A - y ^ 2 * B :=
  rfl

/-- Quadratic-transform objective $Q(\bm{P}, \bm{Y})$ (Equation (22)):
$Q(\bm{P}, \bm{Y}) = \sum_{k=1}^K \sum_{n=1}^N \log_2(1 + 2 y_{n,k}\sqrt{A_{n,k}(\bm{P})} -
  y_{n,k}^2 B_{n,k}(\bm{P}))$. -/
noncomputable def quadTransformObj (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N,
    Real.logb 2 (quadTransformInner
      (matrixSignalTerm h σc P n k)
      (matrixInterfNoiseTerm h s σc η P n k)
      (Y n k))

theorem quadTransformObj_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ) :
    quadTransformObj h s σc η P Y =
      ∑ k : Fin K, ∑ n : Fin N,
        Real.logb 2 (quadTransformInner
          (matrixSignalTerm h σc P n k)
          (matrixInterfNoiseTerm h s σc η P n k)
          (Y n k)) :=
  rfl

/-- Closed-form optimal auxiliary variable update $y_{n,k}^*(\bm{P})$ (Equation (23),
`\label{y}`):
$y_{n,k}^* = \frac{\sqrt{\bm{\alpha}_{n,k}^T \bm{P} \bm{v}_n}}{\bm{\beta}_{n,k}^T \bm{P} \bm{v}_n +
  \eta \sum_{i \ne k}^K \bm{\alpha}_{n,i}^T \bm{P} \bm{v}_n + 1}$. -/
noncomputable def optimalAuxY (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun n k ↦
    √(matrixSignalTerm h σc P n k) / matrixInterfNoiseTerm h s σc η P n k

@[simp]
theorem optimalAuxY_apply (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    optimalAuxY h s σc η P n k =
      √(matrixSignalTerm h σc P n k) / matrixInterfNoiseTerm h s σc η P n k :=
  rfl

/-- Completion-of-squares identity for the quadratic transform: for $A \ge 0$ and $B \ne 0$,
$1 + 2 y \sqrt{A} - y^2 B = 1 + \frac{A}{B} - B (y - \frac{\sqrt{A}}{B})^2$. -/
theorem quadTransformInner_eq_sub_sq {A B y : ℝ} (hA : 0 ≤ A) (hB : B ≠ 0) :
    quadTransformInner A B y = 1 + A / B - B * (y - √A / B) ^ 2 := by
  rw [quadTransformInner_def]
  have hsq : √A * √A = A := Real.mul_self_sqrt hA
  have h1 : B * (y - √A / B) ^ 2 = y ^ 2 * B - 2 * y * √A + (√A * √A) / B := by
    field_simp [hB]
    ring
  rw [h1, hsq]
  ring

/-- For any $A \ge 0$, $B > 0$, and $y \in \mathbb{R}$, the quadratic-transform inner term
satisfies $1 + 2 y \sqrt{A} - y^2 B \le 1 + A / B$. -/
theorem quadTransformInner_le {A B y : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    quadTransformInner A B y ≤ 1 + A / B := by
  rw [quadTransformInner_eq_sub_sq hA hB.ne']
  have hsq : 0 ≤ B * (y - √A / B) ^ 2 := by positivity
  linarith

/-- The quadratic-transform inner term attains its maximum $1 + A / B$ if and only if
$y = \sqrt{A} / B$. -/
theorem quadTransformInner_eq_iff {A B y : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    quadTransformInner A B y = 1 + A / B ↔ y = √A / B := by
  rw [quadTransformInner_eq_sub_sq hA hB.ne']
  constructor
  · intro heq
    have hmul : B * (y - √A / B) ^ 2 = 0 := by linarith
    have hsq0 : (y - √A / B) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hB.ne'
    have hsub0 : y - √A / B = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · rintro rfl
    simp

@[simp]
theorem quadTransformInner_self {A B : ℝ} (hA : 0 ≤ A) (hB : B ≠ 0) :
    quadTransformInner A B (√A / B) = 1 + A / B := by
  rw [quadTransformInner_eq_sub_sq hA hB]
  simp

/-- Plugging the optimal auxiliary matrix $\bm{Y}^*(\bm{P})$ (Equation (23)) into the
quadratic-transform objective $Q(\bm{P}, \bm{Y})$ (Equation (22)) recovers the matrix sum-rate
objective $\sum_{k=1}^K R_k(\bm{P})$ of Problem (20). -/
theorem quadTransformObj_optimalAuxY_eq_matrixSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ)
    (hη : 0 ≤ η) (hP : ∀ i n, 0 ≤ P i n) :
    quadTransformObj h s σc η P (optimalAuxY h s σc η P) =
      matrixSumRate h s σc η P := by
  rw [quadTransformObj_def, matrixSumRate_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [matrixUserRate_def]
  refine sum_congr rfl fun n _ ↦ ?_
  have hA : 0 ≤ matrixSignalTerm h σc P n k :=
    matrixSignalTerm_nonneg h σc P n k (hP k.castSucc n)
  have hB : 0 < matrixInterfNoiseTerm h s σc η P n k :=
    matrixInterfNoiseTerm_pos h s σc η P n k hη (fun i ↦ hP i n)
  rw [optimalAuxY_apply, quadTransformInner_self hA hB.ne', matrixSubcarrierRate_def,
    matrixSignalTerm_def, matrixInterfNoiseTerm_def]

/-- For any auxiliary matrix $\bm{Y}$ with positive quadratic-transform arguments,
$Q(\bm{P}, \bm{Y}) \le \sum_{k=1}^K R_k(\bm{P})$. Together with
`quadTransformObj_optimalAuxY_eq_matrixSumRate`, this establishes the equivalence of Problem (21)
(`\label{OP2}`) and Problem (20) (`\label{OP1}`). -/
theorem quadTransformObj_le_matrixSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ)
    (hη : 0 ≤ η) (hP : ∀ i n, 0 ≤ P i n)
    (hYpos : ∀ n k, 0 < quadTransformInner
      (matrixSignalTerm h σc P n k) (matrixInterfNoiseTerm h s σc η P n k) (Y n k)) :
    quadTransformObj h s σc η P Y ≤ matrixSumRate h s σc η P := by
  rw [← quadTransformObj_optimalAuxY_eq_matrixSumRate h s σc η P hη hP,
    quadTransformObj_def, quadTransformObj_def]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun n _ ↦ ?_
  have hA : 0 ≤ matrixSignalTerm h σc P n k :=
    matrixSignalTerm_nonneg h σc P n k (hP k.castSucc n)
  have hB : 0 < matrixInterfNoiseTerm h s σc η P n k :=
    matrixInterfNoiseTerm_pos h s σc η P n k hη (fun i ↦ hP i n)
  rw [optimalAuxY_apply, quadTransformInner_self hA hB.ne']
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr (hYpos n k))
    (Set.mem_Ioi.mpr (by positivity))
    (quadTransformInner_le hA hB)

/-- Monotone objective ascent theorem for Algorithm 1 (Joint Design Algorithm): in any iteration
where Step 1 sets $\bm{Y}^{(t+1)} = \bm{Y}^*(\bm{P}^{(t)})$ via Equation (23) and Step 2 updates
$\bm{P}^{(t+1)}$ so that $Q(\bm{P}^{(t)}, \bm{Y}^{(t+1)}) \le Q(\bm{P}^{(t+1)}, \bm{Y}^{(t+1)})$,
the original multiuser sum-rate objective is monotonically non-decreasing:
$\sum_{k=1}^K R_k(\bm{P}^{(t)}) \le \sum_{k=1}^K R_k(\bm{P}^{(t+1)})$. -/
theorem algorithm1_monotone_improvement
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P_old P_new : Matrix (Fin (K + 1)) (Fin N) ℝ)
    (hη : 0 ≤ η)
    (hP_old : ∀ i n, 0 ≤ P_old i n) (hP_new : ∀ i n, 0 ≤ P_new i n)
    (hstep2_pos : ∀ n k, 0 < quadTransformInner
      (matrixSignalTerm h σc P_new n k)
      (matrixInterfNoiseTerm h s σc η P_new n k)
      (optimalAuxY h s σc η P_old n k))
    (hstep2_impr :
      quadTransformObj h s σc η P_old (optimalAuxY h s σc η P_old) ≤
        quadTransformObj h s σc η P_new (optimalAuxY h s σc η P_old)) :
    matrixSumRate h s σc η P_old ≤ matrixSumRate h s σc η P_new := by
  calc matrixSumRate h s σc η P_old
      = quadTransformObj h s σc η P_old (optimalAuxY h s σc η P_old) :=
        (quadTransformObj_optimalAuxY_eq_matrixSumRate h s σc η P_old hη hP_old).symm
    _ ≤ quadTransformObj h s σc η P_new (optimalAuxY h s σc η P_old) := hstep2_impr
    _ ≤ matrixSumRate h s σc η P_new :=
        quadTransformObj_le_matrixSumRate h s σc η P_new
          (optimalAuxY h s σc η P_old) hη hP_new hstep2_pos

/-- For any fixed non-negative auxiliary variable $y \ge 0$, the quadratic-transform inner
function $(A, B) \mapsto 1 + 2 y \sqrt{A} - y^2 B$ is concave on $\{ (A, B) \mid A \ge 0 \}$. -/
theorem quadTransformInner_concave {A₁ A₂ B₁ B₂ y a b : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * quadTransformInner A₁ B₁ y + b * quadTransformInner A₂ B₂ y ≤
      quadTransformInner (a * A₁ + b * A₂) (a * B₁ + b * B₂) y := by
  rw [quadTransformInner_def, quadTransformInner_def, quadTransformInner_def]
  have hsqrt_le : a * √A₁ + b * √A₂ ≤ √(a * A₁ + b * A₂) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * √A₁ + b * √A₂)]
    apply Real.sqrt_le_sqrt
    have hdiff :
        (a * A₁ + b * A₂) - (a * √A₁ + b * √A₂) ^ 2 =
          a * b * (√A₁ - √A₂) ^ 2 := by
      calc (a * A₁ + b * A₂) - (a * √A₁ + b * √A₂) ^ 2
          = (a + b) * (a * (√A₁ * √A₁) + b * (√A₂ * √A₂)) -
              (a * √A₁ + b * √A₂) ^ 2 := by
            rw [hab, one_mul, Real.mul_self_sqrt hA₁, Real.mul_self_sqrt hA₂]
        _ = a * b * (√A₁ - √A₂) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (√A₁ - √A₂) ^ 2 := by positivity
    linarith
  have hmul : 2 * y * (a * √A₁ + b * √A₂) ≤ 2 * y * √(a * A₁ + b * A₂) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hlin :
      a * (1 + 2 * y * √A₁ - y ^ 2 * B₁) + b * (1 + 2 * y * √A₂ - y ^ 2 * B₂) =
        (a + b) + 2 * y * (a * √A₁ + b * √A₂) - y ^ 2 * (a * B₁ + b * B₂) := by
    ring
  rw [hlin, hab]
  linarith

/-- The matrix feasible set of Problem (20) (`\label{OP1}`) and Problem (21) (`\label{OP2}`) is a
convex subset of $\mathbb{R}^{(K+1) \times N}$ whenever $N \ge 1$. -/
theorem convex_setOf_isMatrixFeasible [NeZero N]
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ) :
    Convex ℝ {P : Matrix (Fin (K + 1)) (Fin N) ℝ |
      IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr P} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rcases hP₁ with ⟨hsinr1, hPcMax1, hPrMax1, hPc1, hPr1⟩
  rcases hP₂ with ⟨hsinr2, hPcMax2, hPrMax2, hPc2, hPr2⟩
  have hcomb_eq (i : Fin (K + 1)) (n : Fin N) :
      (a • P₁ + b • P₂) i n = a * P₁ i n + b * P₂ i n :=
    rfl
  have hden_pos : ∀ P : Matrix (Fin (K + 1)) (Fin N) ℝ,
      (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n) →
      0 < ∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P n + 1) := by
    intro P hPnonneg
    refine sum_pos (fun n _ ↦ ?_) univ_nonempty
    rw [vecMatrixCol_gammaVec]
    have hsum : 0 ≤ ∑ k : Fin K, ((u n) ^ 2 / σr ^ 2) * P k.castSucc n :=
      sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hPnonneg n k)
    linarith
  have hden1 : 0 < ∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P₁ n + 1) :=
    hden_pos P₁ (fun n k ↦ (hPc1 n k).1)
  have hden2 : 0 < ∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P₂ n + 1) :=
    hden_pos P₂ (fun n k ↦ (hPc2 n k).1)
  have hcomb_nonneg : ∀ (n : Fin N) (k : Fin K), 0 ≤ (a • P₁ + b • P₂) k.castSucc n := by
    intro n k
    rw [hcomb_eq]
    have := (hPc1 n k).1
    have := (hPc2 n k).1
    positivity
  have hden12 : 0 < ∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) (a • P₁ + b • P₂) n + 1) :=
    hden_pos (a • P₁ + b • P₂) hcomb_nonneg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [matrixRadarSINR_def] at hsinr1 hsinr2 ⊢
    rw [le_div_iff₀ hden1] at hsinr1
    rw [le_div_iff₀ hden2] at hsinr2
    rw [le_div_iff₀ hden12]
    have hnum_lin :
        (∑ n : Fin N, vecMatrixCol (xiVec g σr n) (a • P₁ + b • P₂) n) =
          a * (∑ n : Fin N, vecMatrixCol (xiVec g σr n) P₁ n) +
          b * (∑ n : Fin N, vecMatrixCol (xiVec g σr n) P₂ n) := by
      simp only [vecMatrixCol_xiVec, hcomb_eq, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      ring
    have hden_lin :
        (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) (a • P₁ + b • P₂) n + 1)) =
          a * (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P₁ n + 1)) +
          b * (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P₂ n + 1)) := by
      simp only [vecMatrixCol_gammaVec, hcomb_eq, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      have hsum_in :
          (∑ k : Fin K, (u n) ^ 2 / σr ^ 2 * (a * P₁ k.castSucc n + b * P₂ k.castSucc n)) =
            a * (∑ k : Fin K, (u n) ^ 2 / σr ^ 2 * P₁ k.castSucc n) +
            b * (∑ k : Fin K, (u n) ^ 2 / σr ^ 2 * P₂ k.castSucc n) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum_in]
      linarith
    rw [hnum_lin, hden_lin]
    have ha_sinr := mul_le_mul_of_nonneg_left hsinr1 ha
    have hb_sinr := mul_le_mul_of_nonneg_left hsinr2 hb
    linarith
  · have hlin :
        (∑ k : Fin K, ∑ n : Fin N, (a • P₁ + b • P₂) k.castSucc n) =
          a * (∑ k : Fin K, ∑ n : Fin N, P₁ k.castSucc n) +
          b * (∑ k : Fin K, ∑ n : Fin N, P₂ k.castSucc n) := by
      simp only [hcomb_eq, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_add_distrib]
    rw [hlin]
    have ha_le := mul_le_mul_of_nonneg_left hPcMax1 ha
    have hb_le := mul_le_mul_of_nonneg_left hPcMax2 hb
    calc a * (∑ k : Fin K, ∑ n : Fin N, P₁ k.castSucc n) +
          b * (∑ k : Fin K, ∑ n : Fin N, P₂ k.castSucc n)
        ≤ a * PcMax + b * PcMax := add_le_add ha_le hb_le
      _ = (a + b) * PcMax := by ring
      _ = PcMax := by rw [hab, one_mul]
  · have hlin :
        (∑ n : Fin N, (a • P₁ + b • P₂) (Fin.last K) n) =
          a * (∑ n : Fin N, P₁ (Fin.last K) n) +
          b * (∑ n : Fin N, P₂ (Fin.last K) n) := by
      simp only [hcomb_eq, mul_sum, ← sum_add_distrib]
    rw [hlin]
    have ha_le := mul_le_mul_of_nonneg_left hPrMax1 ha
    have hb_le := mul_le_mul_of_nonneg_left hPrMax2 hb
    calc a * (∑ n : Fin N, P₁ (Fin.last K) n) +
          b * (∑ n : Fin N, P₂ (Fin.last K) n)
        ≤ a * PrMax + b * PrMax := add_le_add ha_le hb_le
      _ = (a + b) * PrMax := by ring
      _ = PrMax := by rw [hab, one_mul]
  · intro n k
    refine ⟨hcomb_nonneg n k, ?_⟩
    rw [hcomb_eq]
    have ha_le := mul_le_mul_of_nonneg_left (hPc1 n k).2 ha
    have hb_le := mul_le_mul_of_nonneg_left (hPc2 n k).2 hb
    calc a * P₁ k.castSucc n + b * P₂ k.castSucc n
        ≤ a * Pc + b * Pc := add_le_add ha_le hb_le
      _ = (a + b) * Pc := by ring
      _ = Pc := by rw [hab, one_mul]
  · intro n
    rw [hcomb_eq]
    have h1 := (hPr1 n).1
    have h2 := (hPr2 n).1
    have ha_le := mul_le_mul_of_nonneg_left (hPr1 n).2 ha
    have hb_le := mul_le_mul_of_nonneg_left (hPr2 n).2 hb
    refine ⟨by positivity, ?_⟩
    calc a * P₁ (Fin.last K) n + b * P₂ (Fin.last K) n
        ≤ a * Pr + b * Pr := add_le_add ha_le hb_le
      _ = (a + b) * Pr := by ring
      _ = Pr := by rw [hab, one_mul]

/-- The repaired matrix feasible set of Problem (20) (`\label{OP1}`) and Problem (21)
(`\label{OP2}`) with per-subcarrier sum constraints $\sum_{k=1}^K P_{k,n} \le P_c$ is convex
whenever $N \ge 1$. -/
theorem convex_setOf_isMatrixSubcarrierSumFeasible [NeZero N]
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ) :
    Convex ℝ {P : Matrix (Fin (K + 1)) (Fin N) ℝ |
      IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  have hconv := convex_setOf_isMatrixFeasible g u σr μ PcMax PrMax Pc Pr
    hP₁.toIsMatrixFeasible hP₂.toIsMatrixFeasible ha hb hab
  rcases hconv with ⟨hsinr, hPcMax, hPrMax, hPc, hPr⟩
  refine ⟨hsinr, hPcMax, hPrMax, fun n k ↦ (hPc n k).1, fun n ↦ ?_, hPr⟩
  have hlin :
      (∑ k : Fin K, (a • P₁ + b • P₂) k.castSucc n) =
        a * (∑ k : Fin K, P₁ k.castSucc n) + b * (∑ k : Fin K, P₂ k.castSucc n) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  rw [hlin]
  have ha_le := mul_le_mul_of_nonneg_left (hP₁.2.2.2.2.1 n) ha
  have hb_le := mul_le_mul_of_nonneg_left (hP₂.2.2.2.2.1 n) hb
  calc a * (∑ k : Fin K, P₁ k.castSucc n) + b * (∑ k : Fin K, P₂ k.castSucc n)
      ≤ a * Pc + b * Pc := add_le_add ha_le hb_le
    _ = (a + b) * Pc := by ring
    _ = Pc := by rw [hab, one_mul]

private theorem matrixSignalTerm_convexComb (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P₁ P₂ : Matrix (Fin (K + 1)) (Fin N) ℝ) (a b : ℝ) (n : Fin N) (k : Fin K) :
    matrixSignalTerm h σc (a • P₁ + b • P₂) n k =
      a * matrixSignalTerm h σc P₁ n k + b * matrixSignalTerm h σc P₂ n k := by
  simp only [matrixSignalTerm_def, vecMatrixCol_alphaVec, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private theorem matrixInterfNoiseTerm_convexComb (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (η : ℝ) (P₁ P₂ : Matrix (Fin (K + 1)) (Fin N) ℝ) {a b : ℝ} (hab : a + b = 1)
    (n : Fin N) (k : Fin K) :
    matrixInterfNoiseTerm h s σc η (a • P₁ + b • P₂) n k =
      a * matrixInterfNoiseTerm h s σc η P₁ n k + b * matrixInterfNoiseTerm h s σc η P₂ n k := by
  simp only [matrixInterfNoiseTerm_def, vecMatrixCol_betaVec, vecMatrixCol_alphaVec,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i ∈ univ.erase k, ((h n i) ^ 2 / (σc i) ^ 2) * (a * P₁ i.castSucc n +
        b * P₂ i.castSucc n)) =
        (∑ i ∈ univ.erase k, a * (((h n i) ^ 2 / (σc i) ^ 2) * P₁ i.castSucc n)) +
        (∑ i ∈ univ.erase k, b * (((h n i) ^ 2 / (σc i) ^ 2) * P₂ i.castSucc n)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  calc ((s n k) ^ 2 / (σc k) ^ 2) * (a * P₁ (Fin.last K) n + b * P₂ (Fin.last K) n) +
        η * ((∑ i ∈ univ.erase k, a * (((h n i) ^ 2 / (σc i) ^ 2) * P₁ i.castSucc n)) +
          (∑ i ∈ univ.erase k, b * (((h n i) ^ 2 / (σc i) ^ 2) * P₂ i.castSucc n))) + 1
      = a * (((s n k) ^ 2 / (σc k) ^ 2) * P₁ (Fin.last K) n +
          η * (∑ i ∈ univ.erase k, ((h n i) ^ 2 / (σc i) ^ 2) * P₁ i.castSucc n)) +
        b * (((s n k) ^ 2 / (σc k) ^ 2) * P₂ (Fin.last K) n +
          η * (∑ i ∈ univ.erase k, ((h n i) ^ 2 / (σc i) ^ 2) * P₂ i.castSucc n)) + (a + b) := by
        simp only [← mul_sum]
        rw [hab]
        ring
    _ = a * (((s n k) ^ 2 / (σc k) ^ 2) * P₁ (Fin.last K) n +
          η * (∑ i ∈ univ.erase k, ((h n i) ^ 2 / (σc i) ^ 2) * P₁ i.castSucc n) + 1) +
        b * (((s n k) ^ 2 / (σc k) ^ 2) * P₂ (Fin.last K) n +
          η * (∑ i ∈ univ.erase k, ((h n i) ^ 2 / (σc i) ^ 2) * P₂ i.castSucc n) + 1) := by
        ring

private theorem quadTransformInner_convexComb_ge
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (Y : Matrix (Fin N) (Fin K) ℝ)
    (P₁ P₂ : Matrix (Fin (K + 1)) (Fin N) ℝ)
    (hY : ∀ n k, 0 ≤ Y n k)
    (hP₁_nonneg : ∀ (n : Fin N) (k : Fin K), 0 ≤ P₁ k.castSucc n)
    (hP₂_nonneg : ∀ (n : Fin N) (k : Fin K), 0 ≤ P₂ k.castSucc n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (n : Fin N) (k : Fin K) :
    a * quadTransformInner
        (matrixSignalTerm h σc P₁ n k) (matrixInterfNoiseTerm h s σc η P₁ n k) (Y n k) +
      b * quadTransformInner
        (matrixSignalTerm h σc P₂ n k) (matrixInterfNoiseTerm h s σc η P₂ n k) (Y n k) ≤
      quadTransformInner
        (matrixSignalTerm h σc (a • P₁ + b • P₂) n k)
        (matrixInterfNoiseTerm h s σc η (a • P₁ + b • P₂) n k)
        (Y n k) := by
  have hA₁ := matrixSignalTerm_nonneg h σc P₁ n k (hP₁_nonneg n k)
  have hA₂ := matrixSignalTerm_nonneg h σc P₂ n k (hP₂_nonneg n k)
  have hc := quadTransformInner_concave (B₁ := matrixInterfNoiseTerm h s σc η P₁ n k)
    (B₂ := matrixInterfNoiseTerm h s σc η P₂ n k) hA₁ hA₂ (hY n k) ha hb hab
  rwa [← matrixSignalTerm_convexComb h σc P₁ P₂ a b n k,
    ← matrixInterfNoiseTerm_convexComb h s σc η P₁ P₂ hab n k] at hc

/-- For any fixed non-negative auxiliary matrix $\bm{Y}$ ($Y_{n,k} \ge 0$), the quadratic-transform
objective $\bm{P} \mapsto Q(\bm{P}, \bm{Y})$ (Equation (22)) is concave on the convex domain of
matrices with $P_{k,n} \ge 0$ and positive quadratic-transform inner expressions (Section III-B,
line 304). -/
theorem concaveOn_quadTransformObj
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (Y : Matrix (Fin N) (Fin K) ℝ)
    (hY : ∀ n k, 0 ≤ Y n k) :
    ConcaveOn ℝ
      {P : Matrix (Fin (K + 1)) (Fin N) ℝ |
        (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n) ∧
        (∀ n k, 0 < quadTransformInner
          (matrixSignalTerm h σc P n k)
          (matrixInterfNoiseTerm h s σc η P n k)
          (Y n k))}
      (fun P ↦ quadTransformObj h s σc η P Y) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    refine ⟨fun n k ↦ ?_, fun n k ↦ ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have := hP₁.1 n k
      have := hP₂.1 n k
      positivity
    · have hcomb := quadTransformInner_convexComb_ge h s σc η Y P₁ P₂ hY hP₁.1 hP₂.1 ha hb hab n k
      have hq₁ := hP₁.2 n k
      have hq₂ := hP₂.2 n k
      have hpos : 0 < a * quadTransformInner (matrixSignalTerm h σc P₁ n k)
            (matrixInterfNoiseTerm h s σc η P₁ n k) (Y n k) +
          b * quadTransformInner (matrixSignalTerm h σc P₂ n k)
            (matrixInterfNoiseTerm h s σc η P₂ n k) (Y n k) := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : 0 < a * quadTransformInner (matrixSignalTerm h σc P₁ n k)
              (matrixInterfNoiseTerm h s σc η P₁ n k) (Y n k) := mul_pos ha_pos hq₁
          have h2 : 0 ≤ b * quadTransformInner (matrixSignalTerm h σc P₂ n k)
              (matrixInterfNoiseTerm h s σc η P₂ n k) (Y n k) := mul_nonneg hb hq₂.le
          linarith
      linarith
  · intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    simp only [quadTransformObj_def, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ sum_le_sum fun n _ ↦ ?_
    set q₁ := quadTransformInner
      (matrixSignalTerm h σc P₁ n k) (matrixInterfNoiseTerm h s σc η P₁ n k) (Y n k)
    set q₂ := quadTransformInner
      (matrixSignalTerm h σc P₂ n k) (matrixInterfNoiseTerm h s σc η P₂ n k) (Y n k)
    set q₁₂ := quadTransformInner
      (matrixSignalTerm h σc (a • P₁ + b • P₂) n k)
      (matrixInterfNoiseTerm h s σc η (a • P₁ + b • P₂) n k) (Y n k)
    have hq₁ : 0 < q₁ := hP₁.2 n k
    have hq₂ : 0 < q₂ := hP₂.2 n k
    have hcomb : a * q₁ + b * q₂ ≤ q₁₂ :=
      quadTransformInner_convexComb_ge h s σc η Y P₁ P₂ hY hP₁.1 hP₂.1 ha hb hab n k
    have hpos : 0 < a * q₁ + b * q₂ := by
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have hlog_conc : a * Real.log q₁ + b * Real.log q₂ ≤ Real.log (a * q₁ + b * q₂) := by
      simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr hq₁) (Set.mem_Ioi.mpr hq₂) ha hb hab
    have hlog_mono : Real.log (a * q₁ + b * q₂) ≤ Real.log q₁₂ :=
      Real.log_le_log hpos hcomb
    simp only [Real.logb]
    calc a * (Real.log q₁ / Real.log 2) + b * (Real.log q₂ / Real.log 2)
        = (a * Real.log q₁ + b * Real.log q₂) / Real.log 2 := by ring
      _ ≤ Real.log q₁₂ / Real.log 2 :=
          div_le_div_of_nonneg_right (hlog_conc.trans hlog_mono) hlog2_pos.le

/-- Full fixed-$\bm{Y}$ concavity of $Q(\bm{P}, \bm{Y})$ restricted to the repaired matrix
feasible set of Problem (21) (`\label{OP2}`) with per-subcarrier sum power constraints. -/
theorem concaveOn_quadTransformObj_subcarrierSum [NeZero N]
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (Y : Matrix (Fin N) (Fin K) ℝ)
    (hY : ∀ n k, 0 ≤ Y n k) :
    ConcaveOn ℝ
      {P : Matrix (Fin (K + 1)) (Fin N) ℝ |
        IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P ∧
        ∀ n k, 0 < quadTransformInner
          (matrixSignalTerm h σc P n k)
          (matrixInterfNoiseTerm h s σc η P n k)
          (Y n k)}
      (fun P ↦ quadTransformObj h s σc η P Y) := by
  have hconc := concaveOn_quadTransformObj h s σc η Y hY
  have hfeas_conv := convex_setOf_isMatrixSubcarrierSumFeasible (K := K) g u σr μ PcMax PrMax Pc Pr
  refine ⟨?_, ?_⟩
  · intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    refine ⟨hfeas_conv hP₁.1 hP₂.1 ha hb hab, ?_⟩
    exact (hconc.1 ⟨hP₁.1.2.2.2.1, hP₁.2⟩ ⟨hP₂.1.2.2.2.1, hP₂.2⟩ ha hb hab).2
  · intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    exact hconc.2 ⟨hP₁.1.2.2.2.1, hP₁.2⟩ ⟨hP₂.1.2.2.2.1, hP₂.2⟩ ha hb hab

/-- Interference-free upper bound on the matrix multiuser sum-rate objective: for any power
allocation matrix $\bm{P}$ with $0 \le P_{k,n} \le P_c$ and $P_{K+1,n} \ge 0$, the sum rate is
bounded above by $\sum_{k=1}^K \sum_{n=1}^N \log_2(1 + \frac{h_{n,k}^2}{\sigma_{c,k}^2} P_c)$. -/
theorem matrixSumRate_le_upperBound
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Pc : ℝ)
    (hσ : ∀ k, σc k ≠ 0) (hη : 0 ≤ η) (hPc : 0 ≤ Pc)
    (hP : ∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n ∧ P k.castSucc n ≤ Pc)
    (hpR : ∀ n, 0 ≤ P (Fin.last K) n) :
    matrixSumRate h s σc η P ≤
      ∑ k : Fin K, ∑ n : Fin N, Real.logb 2 (1 + ((h n k) ^ 2 / (σc k) ^ 2) * Pc) := by
  rw [matrixSumRate_def]
  refine sum_le_sum fun k _ ↦ ?_
  rw [matrixUserRate_def]
  refine sum_le_sum fun n _ ↦ ?_
  rw [matrixSubcarrierRate_def]
  have hσ2 : 0 < (σc k) ^ 2 := sq_pos_of_ne_zero (hσ k)
  have hcnr_nonneg : 0 ≤ (h n k) ^ 2 / (σc k) ^ 2 := div_nonneg (sq_nonneg (h n k)) hσ2.le
  have hnum_nonneg : 0 ≤ vecMatrixCol (alphaVec h σc n k) P n := by
    rw [vecMatrixCol_alphaVec]
    exact mul_nonneg hcnr_nonneg (hP n k).1
  have hnum_le : vecMatrixCol (alphaVec h σc n k) P n ≤ ((h n k) ^ 2 / (σc k) ^ 2) * Pc := by
    rw [vecMatrixCol_alphaVec]
    exact mul_le_mul_of_nonneg_left (hP n k).2 hcnr_nonneg
  have hden_ge :
      1 ≤ vecMatrixCol (betaVec s σc n k) P n +
        η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1 := by
    rw [vecMatrixCol_betaVec]
    have hb1 : 0 ≤ ((s n k) ^ 2 / (σc k) ^ 2) * P (Fin.last K) n :=
      mul_nonneg (div_nonneg (sq_nonneg (s n k)) hσ2.le) (hpR n)
    have hb2 : 0 ≤ η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) := by
      refine mul_nonneg hη (sum_nonneg fun i _ ↦ ?_)
      rw [vecMatrixCol_alphaVec]
      exact mul_nonneg (div_nonneg (sq_nonneg (h n i)) (sq_pos_of_ne_zero (hσ i)).le) (hP n i).1
    linarith
  have hdiv_le :
      vecMatrixCol (alphaVec h σc n k) P n /
        (vecMatrixCol (betaVec s σc n k) P n +
          η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1) ≤
        ((h n k) ^ 2 / (σc k) ^ 2) * Pc :=
    (div_le_self hnum_nonneg hden_ge).trans hnum_le
  have hpos1 :
      0 < 1 + vecMatrixCol (alphaVec h σc n k) P n /
        (vecMatrixCol (betaVec s σc n k) P n +
          η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1) := by
    have hnonneg :
        0 ≤ vecMatrixCol (alphaVec h σc n k) P n /
          (vecMatrixCol (betaVec s σc n k) P n +
            η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1) :=
      div_nonneg hnum_nonneg (zero_lt_one.trans_le hden_ge).le
    linarith
  have hpos2 : 0 < 1 + ((h n k) ^ 2 / (σc k) ^ 2) * Pc := by
    have hnonneg : 0 ≤ ((h n k) ^ 2 / (σc k) ^ 2) * Pc := mul_nonneg hcnr_nonneg hPc
    linarith
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2) (by linarith)

/-- Convergence of Algorithm 1 (Joint Design Algorithm, line 327): any sequence of feasible power
allocation matrices $\bm{P}^{(t)}$ whose multiuser sum-rate objective is monotonically
non-decreasing converges to its finite supremum $\sup_t \sum_{k=1}^K R_k(\bm{P}^{(t)})$. -/
theorem algorithm1_tendsto
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (Pseq : ℕ → Matrix (Fin (K + 1)) (Fin N) ℝ)
    (hσ : ∀ k, σc k ≠ 0) (hη : 0 ≤ η) (hPc : 0 ≤ Pc)
    (hfeas : ∀ t, IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr (Pseq t))
    (hstep : ∀ t, matrixSumRate h s σc η (Pseq t) ≤ matrixSumRate h s σc η (Pseq (t + 1))) :
    Filter.Tendsto (fun t ↦ matrixSumRate h s σc η (Pseq t)) Filter.atTop
      (nhds (⨆ t, matrixSumRate h s σc η (Pseq t))) := by
  have hmono : Monotone (fun t ↦ matrixSumRate h s σc η (Pseq t)) :=
    monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range (fun t ↦ matrixSumRate h s σc η (Pseq t))) := by
    refine ⟨∑ k : Fin K, ∑ n : Fin N, Real.logb 2 (1 + ((h n k) ^ 2 / (σc k) ^ 2) * Pc), ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht := hfeas t
    exact matrixSumRate_le_upperBound h s σc η (Pseq t) Pc hσ hη hPc ht.2.2.2.1
      (fun n ↦ (ht.2.2.2.2 n).1)
  exact tendsto_atTop_ciSup hmono hbdd

/-- CNR-aligned interference-plus-noise denominator $B_{n,k}^{\mathrm{aligned}}(\bm{P})$ weighting
interfering user $i \ne k$ by user $k$'s channel-to-noise ratio $\frac{h_{n,k}^2}{\sigma_{c,k}^2}$,
matching `matrixAlignedSubcarrierRate` for arbitrary heterogeneous channel gains. -/
noncomputable def matrixAlignedInterfNoiseTerm (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  vecMatrixCol (betaVec s σc n k) P n +
    η * (∑ i ∈ univ.erase k,
      vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) + 1

theorem matrixAlignedInterfNoiseTerm_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    matrixAlignedInterfNoiseTerm h s σc η P n k =
      vecMatrixCol (betaVec s σc n k) P n +
        η * (∑ i ∈ univ.erase k,
          vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) + 1 :=
  rfl

theorem matrixAlignedInterfNoiseTerm_pos (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K)
    (hη : 0 ≤ η) (hP : ∀ i, 0 ≤ P i n) :
    0 < matrixAlignedInterfNoiseTerm h s σc η P n k := by
  rw [matrixAlignedInterfNoiseTerm_def, vecMatrixCol_betaVec]
  have h1 : 0 ≤ ((s n k) ^ 2 / (σc k) ^ 2) * P (Fin.last K) n :=
    mul_nonneg (by positivity) (hP (Fin.last K))
  have h2 :
      0 ≤ η * (∑ i ∈ univ.erase k,
        vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) := by
    refine mul_nonneg hη (sum_nonneg fun i _ ↦ ?_)
    rw [vecMatrixCol_scale_basisRowVec]
    exact mul_nonneg (by positivity) (hP i.castSucc)
  linarith

/-- Closed-form optimal auxiliary variable update for the CNR-aligned quadratic transform. -/
noncomputable def optimalAlignedAuxY (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun n k ↦
    √(matrixSignalTerm h σc P n k) / matrixAlignedInterfNoiseTerm h s σc η P n k

@[simp]
theorem optimalAlignedAuxY_apply (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    optimalAlignedAuxY h s σc η P n k =
      √(matrixSignalTerm h σc P n k) / matrixAlignedInterfNoiseTerm h s σc η P n k :=
  rfl

/-- CNR-aligned quadratic-transform objective $Q^{\mathrm{aligned}}(\bm{P}, \bm{Y})$ matching
`matrixAlignedSumRate` for arbitrary heterogeneous channel-to-noise ratios. -/
noncomputable def quadTransformAlignedObj (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N,
    Real.logb 2 (quadTransformInner
      (matrixSignalTerm h σc P n k)
      (matrixAlignedInterfNoiseTerm h s σc η P n k)
      (Y n k))

theorem quadTransformAlignedObj_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ) :
    quadTransformAlignedObj h s σc η P Y =
      ∑ k : Fin K, ∑ n : Fin N,
        Real.logb 2 (quadTransformInner
          (matrixSignalTerm h σc P n k)
          (matrixAlignedInterfNoiseTerm h s σc η P n k)
          (Y n k)) :=
  rfl

/-- Plugging the optimal auxiliary matrix into `quadTransformAlignedObj` recovers
`matrixAlignedSumRate` for arbitrary heterogeneous channel-to-noise ratios. -/
theorem quadTransformAlignedObj_optimalAuxY_eq_matrixAlignedSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ)
    (hη : 0 ≤ η) (hP : ∀ i n, 0 ≤ P i n) :
    quadTransformAlignedObj h s σc η P (optimalAlignedAuxY h s σc η P) =
      matrixAlignedSumRate h s σc η P := by
  rw [quadTransformAlignedObj_def, matrixAlignedSumRate_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [matrixAlignedUserRate_def]
  refine sum_congr rfl fun n _ ↦ ?_
  have hA : 0 ≤ matrixSignalTerm h σc P n k :=
    matrixSignalTerm_nonneg h σc P n k (hP k.castSucc n)
  have hB : 0 < matrixAlignedInterfNoiseTerm h s σc η P n k :=
    matrixAlignedInterfNoiseTerm_pos h s σc η P n k hη (fun i ↦ hP i n)
  rw [optimalAlignedAuxY_apply, quadTransformInner_self hA hB.ne',
    matrixSignalTerm_def, matrixAlignedInterfNoiseTerm_def]

/-- For any auxiliary matrix $\bm{Y}$ with positive quadratic-transform inner terms,
`quadTransformAlignedObj` lower-bounds `matrixAlignedSumRate`. -/
theorem quadTransformAlignedObj_le_matrixAlignedSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin K) ℝ)
    (hη : 0 ≤ η) (hP : ∀ i n, 0 ≤ P i n)
    (hYpos : ∀ n k, 0 < quadTransformInner
      (matrixSignalTerm h σc P n k)
      (matrixAlignedInterfNoiseTerm h s σc η P n k)
      (Y n k)) :
    quadTransformAlignedObj h s σc η P Y ≤ matrixAlignedSumRate h s σc η P := by
  rw [← quadTransformAlignedObj_optimalAuxY_eq_matrixAlignedSumRate h s σc η P hη hP,
    quadTransformAlignedObj_def, quadTransformAlignedObj_def]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun n _ ↦ ?_
  have hA : 0 ≤ matrixSignalTerm h σc P n k :=
    matrixSignalTerm_nonneg h σc P n k (hP k.castSucc n)
  have hB : 0 < matrixAlignedInterfNoiseTerm h s σc η P n k :=
    matrixAlignedInterfNoiseTerm_pos h s σc η P n k hη (fun i ↦ hP i n)
  rw [optimalAlignedAuxY_apply, quadTransformInner_self hA hB.ne']
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr (hYpos n k))
    (Set.mem_Ioi.mpr (by positivity))
    (quadTransformInner_le hA hB)

end QuadraticTransform

section PowerSaturation

variable {N K : ℕ}

/-- Section IV radar-interference comparison (line 372): for any non-negative sharing factors
$f_{n,k} \ge 0$ and transmit powers $P_n^c \ge 0, P_n^r \ge 0$, the multiuser sum rate in the
presence of radar interference $s_{n,k}$ cannot exceed the sum rate in the absence of radar
interference ($s_{n,k} = 0$). -/
theorem origSumRate_le_zero_radarInterf
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (hf : ∀ n k, 0 ≤ f n k) (hpC : ∀ n, 0 ≤ pC n) (hpR : ∀ n, 0 ≤ pR n)
    (hσ : ∀ k, σc k ≠ 0) :
    origSumRate h s σc f pC pR ≤ origSumRate h (fun _ _ ↦ 0) σc f pC pR := by
  rw [origSumRate_def, origSumRate_def]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun n _ ↦ ?_
  rw [subcarrierRate_def, subcarrierRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (hf n k)
  have hσ2 : 0 < (σc k) ^ 2 := sq_pos_of_ne_zero (hσ k)
  have hnum : 0 ≤ (h n k) ^ 2 * pC n := mul_nonneg (sq_nonneg (h n k)) (hpC n)
  have hden0 : 0 < (0 : ℝ) ^ 2 * pR n + (σc k) ^ 2 := by linarith
  have hden_le : (0 : ℝ) ^ 2 * pR n + (σc k) ^ 2 ≤ (s n k) ^ 2 * pR n + (σc k) ^ 2 := by
    have : 0 ≤ (s n k) ^ 2 * pR n := mul_nonneg (sq_nonneg (s n k)) (hpR n)
    linarith
  have hdiv :
      (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2) ≤
        (h n k) ^ 2 * pC n / ((0 : ℝ) ^ 2 * pR n + (σc k) ^ 2) :=
    div_le_div_of_nonneg_left hnum hden0 hden_le
  have hpos1 : 0 < 1 + (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2) := by
    have hnonneg := div_nonneg hnum (hden0.trans_le hden_le).le
    linarith
  have hpos2 : 0 < 1 + (h n k) ^ 2 * pC n / ((0 : ℝ) ^ 2 * pR n + (σc k) ^ 2) := by
    have hnonneg := div_nonneg hnum hden0.le
    linarith
  exact (Real.strictMonoOn_logb (by norm_num)).monotoneOn
    (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2) (by linarith)

/-- Section IV radar-SINR feasibility monotonicity (line 372): relaxing the minimum required radar
SINR threshold from $\mu_2$ to $\mu_1 \le \mu_2$ enlarges the feasible set of the original
mixed-integer optimization problem (and hence cannot decrease the optimal communication sum
rate). -/
theorem isOrigFeasible_mono_mu
    (g u : Fin N → ℝ) (σr μ₁ μ₂ PcMax PrMax Pc Pr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (hμ : μ₁ ≤ μ₂)
    (hfeas : IsOrigFeasible g u σr μ₂ PcMax PrMax Pc Pr f pC pR) :
    IsOrigFeasible g u σr μ₁ PcMax PrMax Pc Pr f pC pR := by
  rcases hfeas with ⟨hbin, hexcl, hsinr, hPcMax, hPrMax, hpC, hpR⟩
  exact ⟨hbin, hexcl, hμ.trans hsinr, hPcMax, hPrMax, hpC, hpR⟩

/-- Radar-SINR-induced communication power ceiling: under a positive radar SINR requirement
$\mathrm{SINR} \ge \mu > 0$, maximum per-subcarrier radar power $P_r$, and minimum BS-to-radar
interference gain $u_{\min} > 0$, the total communication power cannot exceed
$P_{\mathrm{thresh}} = \frac{(\sum_{n=1}^N g_n^2 P_r) / \mu - N \sigma_r^2}{u_{\min}^2}$. -/
noncomputable def radarSINRPowerThreshold (g : Fin N → ℝ) (σr μ Pr uMin : ℝ) : ℝ :=
  ((∑ n : Fin N, (g n) ^ 2 * Pr) / μ - N * σr ^ 2) / uMin ^ 2

theorem radarSINRPowerThreshold_def (g : Fin N → ℝ) (σr μ Pr uMin : ℝ) :
    radarSINRPowerThreshold g σr μ Pr uMin =
      ((∑ n : Fin N, (g n) ^ 2 * Pr) / μ - N * σr ^ 2) / uMin ^ 2 :=
  rfl

/-- Section IV threshold anti-monotonicity in the radar SINR requirement $\mu$ (line 383):
a larger required radar SINR $\mu_2 \ge \mu_1 > 0$ yields a lower communication power saturation
threshold $P_{\mathrm{thresh}}(\mu_2) \le P_{\mathrm{thresh}}(\mu_1)$. -/
theorem radarSINRPowerThreshold_anti_mu
    (g : Fin N → ℝ) (σr μ₁ μ₂ Pr uMin : ℝ)
    (hg : 0 < ∑ n : Fin N, (g n) ^ 2 * Pr)
    (huMin : 0 < uMin) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    radarSINRPowerThreshold g σr μ₂ Pr uMin ≤ radarSINRPowerThreshold g σr μ₁ Pr uMin := by
  rw [radarSINRPowerThreshold_def, radarSINRPowerThreshold_def]
  have huMin2 : 0 < uMin ^ 2 := sq_pos_of_pos huMin
  have hdiv :
      (∑ n : Fin N, (g n) ^ 2 * Pr) / μ₂ ≤ (∑ n : Fin N, (g n) ^ 2 * Pr) / μ₁ :=
    div_le_div_of_nonneg_left hg.le hμ₁ hμ
  exact div_le_div_of_nonneg_right (by linarith) huMin2.le

/-- Theorem (Section IV & Section V power-saturation mechanism): any allocation $(w, P^r)$
satisfying the radar SINR constraint $\mathrm{SINR} \ge \mu > 0$ with $w_{n,k} \ge 0$,
$P_n^r \le P_r$, and $u_n^2 \ge u_{\min}^2 > 0$ satisfies the uniform total communication power
bound
$\sum_{k=1}^K \sum_{n=1}^N w_{n,k} \le
  \mathrm{radarSINRPowerThreshold}\,g\,\sigma_r\,\mu\,P_r\,u_{\min}$,
independent of the budget $P_c^{\max}$. -/
theorem total_commPower_le_radarSINRPowerThreshold [NeZero N]
    (g u : Fin N → ℝ) (σr μ Pr uMin : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hσr : σr ≠ 0) (hμ : 0 < μ) (huMin : 0 < uMin)
    (hu : ∀ n, uMin ^ 2 ≤ (u n) ^ 2)
    (hw : ∀ n k, 0 ≤ w n k) (hpR : ∀ n, pR n ≤ Pr)
    (hsinr : μ ≤ relaxedRadarSINR g u σr w pR) :
    (∑ k : Fin K, ∑ n : Fin N, w n k) ≤ radarSINRPowerThreshold g σr μ Pr uMin := by
  rw [relaxedRadarSINR_def] at hsinr
  have hσr2 : 0 < σr ^ 2 := sq_pos_of_ne_zero hσr
  have huMin2 : 0 < uMin ^ 2 := sq_pos_of_pos huMin
  have hden_pos : 0 < ∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * w n k) + σr ^ 2) := by
    refine sum_pos (fun n _ ↦ ?_) univ_nonempty
    have hsum : 0 ≤ ∑ k : Fin K, (u n) ^ 2 * w n k :=
      sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hw n k)
    linarith
  rw [le_div_iff₀ hden_pos] at hsinr
  have hnum_le : (∑ n : Fin N, (g n) ^ 2 * pR n) ≤ ∑ n : Fin N, (g n) ^ 2 * Pr :=
    sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hpR n) (sq_nonneg (g n))
  have hden_ge :
      uMin ^ 2 * (∑ k : Fin K, ∑ n : Fin N, w n k) + N * σr ^ 2 ≤
        ∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * w n k) + σr ^ 2) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 :
        uMin ^ 2 * (∑ k : Fin K, ∑ n : Fin N, w n k) =
          ∑ n : Fin N, ∑ k : Fin K, uMin ^ 2 * w n k := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun n _ ↦ mul_sum _ _ _
    rw [h1]
    have h2 :
        (∑ n : Fin N, ∑ k : Fin K, uMin ^ 2 * w n k) ≤
          ∑ n : Fin N, ∑ k : Fin K, (u n) ^ 2 * w n k :=
      sum_le_sum fun n _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hu n) (hw n k)
    linarith
  rw [radarSINRPowerThreshold_def, le_div_iff₀ huMin2, le_sub_iff_add_le, le_div_iff₀ hμ]
  nlinarith

/-- Communication sum-rate saturation theorem (Sections IV and V): once the maximum communication
power budget $P_c^{\max}$ reaches `radarSINRPowerThreshold g σr μ Pr uMin`, increasing
$P_c^{\max}$ further leaves the feasible set of the original mixed-integer optimization problem
(and therefore the maximum achievable multiuser sum rate) completely unchanged. -/
theorem isOrigFeasible_iff_of_pcMax_ge_threshold [NeZero N]
    (g u : Fin N → ℝ) (σr μ PcMax₁ PcMax₂ PrMax Pc Pr uMin : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (hσr : σr ≠ 0) (hμ : 0 < μ) (huMin : 0 < uMin)
    (hu : ∀ n, uMin ^ 2 ≤ (u n) ^ 2)
    (hPc₁ : radarSINRPowerThreshold g σr μ Pr uMin ≤ PcMax₁)
    (hPc₂ : radarSINRPowerThreshold g σr μ Pr uMin ≤ PcMax₂) :
    IsOrigFeasible g u σr μ PcMax₁ PrMax Pc Pr f pC pR ↔
      IsOrigFeasible g u σr μ PcMax₂ PrMax Pc Pr f pC pR := by
  have haux : ∀ PcMax',
      IsOrigFeasible g u σr μ PcMax' PrMax Pc Pr f pC pR →
      (∑ k : Fin K, ∑ n : Fin N, f n k * pC n) ≤
        radarSINRPowerThreshold g σr μ Pr uMin := by
    intro PcMax' horig
    have hrel := isRelaxedFeasible_mul_of_isOrigFeasible horig
    exact total_commPower_le_radarSINRPowerThreshold g u σr μ Pr uMin
      (fun n k ↦ f n k * pC n) pR hσr hμ huMin hu
      (fun n k ↦ (hrel.2.2.2.1 n k).1) (fun n ↦ (hrel.2.2.2.2 n).2) hrel.1
  constructor
  · intro h1
    have hbound := (haux PcMax₁ h1).trans hPc₂
    rcases h1 with ⟨hbin, hexcl, hsinr, _, hPrMax, hpC, hpR⟩
    exact ⟨hbin, hexcl, hsinr, hbound, hPrMax, hpC, hpR⟩
  · intro h2
    have hbound := (haux PcMax₂ h2).trans hPc₁
    rcases h2 with ⟨hbin, hexcl, hsinr, _, hPrMax, hpC, hpR⟩
    exact ⟨hbin, hexcl, hsinr, hbound, hPrMax, hpC, hpR⟩

/-- Non-vacuity witness: the matrix feasibility predicates, quadratic-transform objective, and
radar-SINR power saturation threshold are jointly satisfiable with strictly positive physical
parameters, objective value, and threshold on a two-subcarrier, two-user ($N = 2, K = 2$) system. -/
theorem exists_nondegenerate_matrixFeasible_and_threshold :
    ∃ (h s : Fin 2 → Fin 2 → ℝ) (g u : Fin 2 → ℝ) (σc : Fin 2 → ℝ)
      (σr μ PcMax PrMax Pc Pr η uMin : ℝ) (P : Matrix (Fin 3) (Fin 2) ℝ),
      0 < σr ∧ 0 < μ ∧ 0 < η ∧ 0 < uMin ∧
      (∀ k, 0 < σc k) ∧ (∀ n k, 0 < h n k) ∧
      IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P ∧
      IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr P ∧
      0 < quadTransformObj h s σc η P (optimalAuxY h s σc η P) ∧
      0 < radarSINRPowerThreshold g σr μ Pr uMin := by
  let P₀ : Matrix (Fin (2 + 1)) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hfeas : IsMatrixSubcarrierSumFeasible (K := 2)
      (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 1 4 4 2 2 P₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [P₀, matrixRadarSINR_def, Fin.sum_univ_two]
    · norm_num [P₀, Fin.sum_univ_two]
    · norm_num [P₀, Fin.sum_univ_two]
    · intro n k
      norm_num [P₀]
    · intro n
      norm_num [P₀, Fin.sum_univ_two]
    · intro n
      norm_num [P₀]
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1,
    1, 1, 4, 4, 2, 2, 1, 1, P₀,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    hfeas, hfeas.toIsMatrixFeasible, ?_, ?_⟩
  · rw [quadTransformObj_optimalAuxY_eq_matrixSumRate (K := 2) _ _ _ _ P₀ (by norm_num)
      (fun _ _ ↦ by norm_num [P₀])]
    simp only [P₀, matrixSumRate_def, matrixUserRate_def, matrixSubcarrierRate_def,
      Fin.sum_univ_two, vecMatrixCol_alphaVec, vecMatrixCol_betaVec, Matrix.of_apply]
    have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase0, herase1]
    simp only [sum_singleton]
    norm_num
    have hlog : 0 < Real.logb 2 (1 + 1 / (1 + 1 + 1)) :=
      Real.logb_pos (by norm_num) (by norm_num)
    linarith
  · norm_num [radarSINRPowerThreshold, Fin.sum_univ_two]

end PowerSaturation

end Papers.arxiv_2308_02298
