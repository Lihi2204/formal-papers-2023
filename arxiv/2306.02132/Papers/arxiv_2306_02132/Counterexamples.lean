module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2306_02132.Contraction
public import Papers.arxiv_2306_02132.VertexMatrix

/-!
# Counterexamples to the Unamended Large-Angle Contraction and Convergence Claims

This module constructs a single six-agent planar multi-agent system on `Fin 6` that satisfies all
standing and local coupling, neighbor-sharing, misalignment-angle, and sampling-interval
assumptions of `arXiv:2306.02132v1` (Section II and Section III.B), while refuting the unamended
large-angle one-step vertex-matrix contraction claim and the unamended closed-loop formation
convergence claim:

1. **Circulant six-agent signed coupling matrix** (`circulantSixAgentMatrix`):
   on `Fin 6`, each agent `i` has four cooperative incoming weights `1 / 6` and one competitive
   incoming weight `-1 / 24` at `j = i + 5`. For `α = 1 / 6` and `β = 1 / 24`, this matrix
   satisfies `IsGeneralCouplingMatrix (1 / 6) (1 / 24)`, both `IsStrictNeighborShared`
   and `IsNeighborShared`, rowwise cooperative sums in `[α, 1 - α]`, rowwise competitive
   sums in `[-β, 0)`, and `1 - outLaplacian ∈ generalStochasticBeta (Fin 6) (1 / 24)`.
2. **Pythagorean misalignment angle** (`pythagoreanMisalignmentAngle`):
   `θ = arccos (200 / 10001)` lies strictly inside `(-π / 2, π / 2)` (and hence in
   `(-π / 2, π / 2]`) with rational trigonometric values `cos θ = 200 / 10001` and
   `sin θ = 9999 / 10001`.
3. **One-step intertwining operator-norm counterexample**
   (`unamended_lemma6_counterexample`):
   at uniform step size `h_k = 1 / 12 = 1 / (2 * 6)`, all hypotheses and conclusions of the
   centered polar return inclusions hold, yet the image of `liftedDiffHalfVec 0 1 0` under
   `1 - h_k • ((outLaplacianᵀ ⊗ₖ 1) * agentRotBlock θ_k)` has exact `ℓ₁` norm
   `3067469 / 2880288 > 1`. Consequently every intertwining matrix `M` satisfies
   `1 < maxColL1Norm M`, and no nonnegative matrix `M` satisfies the claimed bound
   `maxColL1Norm M ≤ 1 - (1 - η) h_k`.
4. **Closed-loop exponential divergence counterexample**
   (`unamended_theorem1_counterexample`):
   initializing the six agents on the alternating collinear mode `(-1)^i • ![1, 0]` with zero
   desired formation `d = 0`, uniform step size `h_k = 1 / 12 ∈ [1 / 12, 1 / 12]`, and rate
   parameter `δ = 1 / 144 ∈ (0, 1)` satisfying `δ / (1 - η) ≤ h^m`, the trajectory evolves
   conformally via `stepMat = 1 - (7 / 144) • (planarRot pythagoreanMisalignmentAngle)ᵀ` with
   per-step squared Euclidean growth factor `counterexampleGrowthSq > 1`, so the pairwise
   displacement norm `‖p_k^0 - p_k^1 - d^0 + d^1‖` diverges to `+∞` rather than converging to `0`.

## Main declarations

- `circulantSixAgentMatrix`, `sum_pos_circulantSixAgentMatrix`,
  `sum_neg_circulantSixAgentMatrix`, `outWeight_circulantSixAgentMatrix`,
  `circulantSixAgentMatrix_standing_assumptions`
- `pythagoreanMisalignmentAngle`, `pythagoreanMisalignmentAngle_mem_Ioo`,
  `pythagoreanMisalignmentAngle_mem_Ioc`, `cos_pythagoreanMisalignmentAngle`,
  `sin_pythagoreanMisalignmentAngle`
- `vecNormL1_step_liftedDiffHalfVec_eq`, `one_lt_vecNormL1_step_liftedDiffHalfVec`,
  `unamended_lemma6_counterexample`
- `outLaplacian_circulantSixAgentMatrix_mulVec_alternating`,
  `counterexampleTrajectory`, `stepMat`,
  `counterexampleTrajectory_eq_stepMat_pow`, `counterexampleGrowthSq`,
  `one_lt_counterexampleGrowthSq`, `sum_sq_stepMat_mulVec`,
  `sum_sq_counterexampleTrajectory_zero_eq`,
  `two_mul_counterexampleGrowthSq_pow_le_norm_sq`,
  `tendsto_norm_counterexampleTrajectory_sub_atTop`,
  `not_tendsto_norm_counterexampleTrajectory_sub_nhds_zero`,
  `unamended_theorem1_counterexample`

## Source correspondence

- `P2a.tex` (`arXiv:2306.02132v1`), `\label{S32}`:
  - `\label{lemma6}` (standing-assumption-compliant refutation of the unamended intertwining
    contraction bound): `Papers.arxiv_2306_02132.circulantSixAgentMatrix`,
    `Papers.arxiv_2306_02132.circulantSixAgentMatrix_standing_assumptions`,
    `Papers.arxiv_2306_02132.pythagoreanMisalignmentAngle`,
    `Papers.arxiv_2306_02132.vecNormL1_step_liftedDiffHalfVec_eq`,
    `Papers.arxiv_2306_02132.unamended_lemma6_counterexample`.
  - `\label{theorem1}` (standing-assumption-compliant refutation of unamended closed-loop
    convergence across `(-π / 2, π / 2]`): `Papers.arxiv_2306_02132.counterexampleTrajectory`,
    `Papers.arxiv_2306_02132.stepMat`, `Papers.arxiv_2306_02132.counterexampleGrowthSq`,
    `Papers.arxiv_2306_02132.two_mul_counterexampleGrowthSq_pow_le_norm_sq`,
    `Papers.arxiv_2306_02132.unamended_theorem1_counterexample`.

## Formalization notes

- In Section III-B (`arXiv:2306.02132v1`, `\label{lemma6}` and `\label{theorem1}`), the proof of
  `\label{lemma6}` decomposes
  $I_{2N} - h_k (\mathcal{L}_k^\top \otimes I_2) \mathcal{R}_k =
    I_{2N} - h_k \Lambda \mathcal{R}_k + h_k \Lambda \mathcal{S}_k^\top \mathcal{R}_k$
  and invokes the aligned Dobrushin bound on
  $\mathcal{S}_k^\top \mathcal{P}_{\overline{\mathcal{V}}}$ without accounting for the
  off-hyperplane rotation error $(\mathcal{R}_k - I_{2N})$. For
  misalignment angles near $\pm \pi / 2$ inside $(-\pi / 2, \pi / 2)$, the planar rotation skew
  component amplifies the alternating Laplacian mode:
  `Papers.arxiv_2306_02132.unamended_lemma6_counterexample` and
  `Papers.arxiv_2306_02132.unamended_theorem1_counterexample` exhibit a concrete `N = 6` system
  satisfying every standing and local assumption of `arXiv:2306.02132v1` for which every
  intertwining matrix has `ℓ₁` column-sum norm strictly exceeding `1` and the closed-loop relative
  displacement error diverges to `+∞`.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Kronecker Pointwise

/-! ### 1. Circulant Six-Agent Signed Coupling Matrix -/

section CirculantSixAgent

/-- Circulant `6`-agent signed coupling matrix on `Fin 6` with zero diagonal, competitive weight
`-1 / 24` on `j = i + 5`, and cooperative weight `1 / 6` on the remaining four off-diagonal
entries in each row. -/
@[expose] noncomputable def circulantSixAgentMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if j = i then 0 else if j = i + 5 then (-1 / 24 : ℝ) else (1 / 6 : ℝ)

theorem circulantSixAgentMatrix_def :
    circulantSixAgentMatrix =
      Matrix.of fun i j ↦ if j = i then 0 else if j = i + 5 then (-1 / 24 : ℝ) else (1 / 6 : ℝ) :=
  rfl

@[simp, grind =] theorem circulantSixAgentMatrix_apply (i j : Fin 6) :
    circulantSixAgentMatrix i j =
      if j = i then 0 else if j = i + 5 then (-1 / 24 : ℝ) else (1 / 6 : ℝ) :=
  rfl

/-- In every row of `circulantSixAgentMatrix`, the strictly positive (cooperative) entries sum to
`2 / 3`. -/
theorem sum_pos_circulantSixAgentMatrix (i : Fin 6) :
    (∑ j with 0 < circulantSixAgentMatrix i j, circulantSixAgentMatrix i j) = 2 / 3 := by
  fin_cases i <;> simp [Fin.sum_univ_six, Finset.sum_filter] <;> norm_num

/-- In every row of `circulantSixAgentMatrix`, the strictly negative (competitive) entries sum to
`-1 / 24`. -/
theorem sum_neg_circulantSixAgentMatrix (i : Fin 6) :
    (∑ j with circulantSixAgentMatrix i j < 0, circulantSixAgentMatrix i j) = -1 / 24 := by
  fin_cases i <;> simp [Fin.sum_univ_six, Finset.sum_filter] <;> norm_num

/-- Every vertex in `circulantSixAgentMatrix` has weighted out-degree `5 / 8`. -/
theorem outWeight_circulantSixAgentMatrix (i : Fin 6) :
    circulantSixAgentMatrix.outWeight i = 5 / 8 := by
  rw [outWeight_def]
  fin_cases i <;> simp [Fin.sum_univ_six] <;> norm_num

/-- Joint verification of all standing graph and coupling-weight assumptions on
`circulantSixAgentMatrix` for `α = 1 / 6` and `β = 1 / 24`: general coupling bounds, strict and
closed-neighborhood neighbor sharing, existence and interval bounds for both cooperative and
competitive arcs in every row, and membership of `1 - outLaplacian` in
`generalStochasticBeta (Fin 6) (1 / 24)`. -/
theorem circulantSixAgentMatrix_standing_assumptions :
    IsGeneralCouplingMatrix (1 / 6) (1 / 24) circulantSixAgentMatrix ∧
      IsStrictNeighborShared circulantSixAgentMatrix ∧
      IsNeighborShared circulantSixAgentMatrix ∧
      (∀ i : Fin 6,
        (∃ j, 0 < circulantSixAgentMatrix i j) ∧
          (∑ j with 0 < circulantSixAgentMatrix i j, circulantSixAgentMatrix i j) ∈
            Set.Icc (1 / 6 : ℝ) (1 - 1 / 6)) ∧
      (∀ i : Fin 6,
        (∃ j, circulantSixAgentMatrix i j < 0) ∧
          (∑ j with circulantSixAgentMatrix i j < 0, circulantSixAgentMatrix i j) ∈
            Set.Ico (-1 / 24 : ℝ) 0) ∧
      1 - circulantSixAgentMatrix.outLaplacian ∈ generalStochasticBeta (Fin 6) (1 / 24) := by
  have hgc : IsGeneralCouplingMatrix (1 / 6) (1 / 24) circulantSixAgentMatrix := by
    rw [isGeneralCouplingMatrix_iff]
    refine ⟨by norm_num, by norm_num, fun i ↦ by simp, ?_, ?_, ?_⟩
    · intro i j hij
      rw [circulantSixAgentMatrix_apply] at hij ⊢
      split_ifs at hij ⊢
      · linarith
      · linarith
      · norm_num
    · intro i
      rw [sum_pos_circulantSixAgentMatrix]
      norm_num
    · intro i
      rw [sum_neg_circulantSixAgentMatrix]
      norm_num
  have hsns : IsStrictNeighborShared circulantSixAgentMatrix := by
    rw [isStrictNeighborShared_iff]
    intro p q _
    let B : Finset (Fin 6) := {p, p + 5, q, q + 5}
    have hB : B.card ≤ 4 := by
      dsimp only [B]
      calc
        ({p, p + 5, q, q + 5} : Finset (Fin 6)).card
            ≤ ({p + 5, q, q + 5} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({q, q + 5} : Finset (Fin 6)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({q + 5} : Finset (Fin 6)).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    have hsdiff : 0 < (Finset.univ \ B).card := by
      have hle := Finset.le_card_sdiff B (Finset.univ : Finset (Fin 6))
      have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hsdiff
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hi
    obtain ⟨hip, hip5, hiq, hiq5⟩ := hi
    refine ⟨i, Ne.symm hip, Ne.symm hiq, ?_, ?_⟩
    · rw [circulantSixAgentMatrix_apply, ite_eq_right hip, ite_eq_right hip5]
      norm_num
    · rw [circulantSixAgentMatrix_apply, ite_eq_right hiq, ite_eq_right hiq5]
      norm_num
  have hpos_row :
      ∀ i : Fin 6,
        (∃ j, 0 < circulantSixAgentMatrix i j) ∧
          (∑ j with 0 < circulantSixAgentMatrix i j, circulantSixAgentMatrix i j) ∈
            Set.Icc (1 / 6 : ℝ) (1 - 1 / 6) := by
    intro i
    have hex : ∃ j, 0 < circulantSixAgentMatrix i j := by
      refine ⟨i + 1, ?_⟩
      fin_cases i <;> norm_num [circulantSixAgentMatrix_apply]
    exact ⟨hex, hgc.sum_pos_mem_Icc hex⟩
  have hneg_row :
      ∀ i : Fin 6,
        (∃ j, circulantSixAgentMatrix i j < 0) ∧
          (∑ j with circulantSixAgentMatrix i j < 0, circulantSixAgentMatrix i j) ∈
            Set.Ico (-1 / 24 : ℝ) 0 := by
    intro i
    refine ⟨⟨i + 5, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num [circulantSixAgentMatrix_apply]
    · rw [sum_neg_circulantSixAgentMatrix]
      norm_num
  exact ⟨hgc, hsns, isNeighborShared_of_strict hsns, hpos_row, hneg_row,
    one_sub_outLaplacian_mem_generalStochasticBeta hgc⟩

end CirculantSixAgent

/-! ### 2. Pythagorean Misalignment Angle -/

section PythagoreanAngle

/-- Misalignment angle `arccos (200 / 10001)` associated with the Pythagorean triple
`200^2 + 9999^2 = 10001^2`. -/
@[expose] noncomputable def pythagoreanMisalignmentAngle : ℝ :=
  Real.arccos (200 / 10001)

theorem pythagoreanMisalignmentAngle_def :
    pythagoreanMisalignmentAngle = Real.arccos (200 / 10001) :=
  rfl

/-- `pythagoreanMisalignmentAngle` lies strictly inside the open interval `(-π / 2, π / 2)`. -/
theorem pythagoreanMisalignmentAngle_mem_Ioo :
    pythagoreanMisalignmentAngle ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  rw [pythagoreanMisalignmentAngle_def, Set.mem_Ioo]
  have hpos : 0 < Real.arccos (200 / 10001) := Real.arccos_pos.mpr (by norm_num)
  exact ⟨by linarith [Real.pi_pos], Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩

/-- `pythagoreanMisalignmentAngle` lies in the half-open interval `(-π / 2, π / 2]`. -/
theorem pythagoreanMisalignmentAngle_mem_Ioc :
    pythagoreanMisalignmentAngle ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2) :=
  Set.Ioo_subset_Ioc_self pythagoreanMisalignmentAngle_mem_Ioo

/-- Exact rational cosine `cos pythagoreanMisalignmentAngle = 200 / 10001`. -/
@[simp, grind =] theorem cos_pythagoreanMisalignmentAngle :
    Real.cos pythagoreanMisalignmentAngle = 200 / 10001 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- Exact rational sine `sin pythagoreanMisalignmentAngle = 9999 / 10001`. -/
@[simp, grind =] theorem sin_pythagoreanMisalignmentAngle :
    Real.sin pythagoreanMisalignmentAngle = 9999 / 10001 := by
  rw [pythagoreanMisalignmentAngle_def, Real.sin_arccos]
  have hsq : (1 : ℝ) - (200 / 10001) ^ 2 = (9999 / 10001) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

end PythagoreanAngle

/-! ### 3. Counterexample to the Unamended One-Step Vertex-Matrix Contraction Bound -/

section IntertwiningCounterexample

private lemma agentRotBlock_pythagorean_liftedDiffHalfVec_apply (i : Fin 6) (a : Fin 2) :
    (agentRotBlock (fun _ : Fin 6 ↦ pythagoreanMisalignmentAngle) *ᵥ
        liftedDiffHalfVec 0 1 0) (i, a) =
      diffHalfVec (0 : Fin 6) 1 i *
        if a = 0 then (200 / 10001 : ℝ) else (9999 / 10001 : ℝ) := by
  rw [agentRotBlock_mulVec_apply]
  fin_cases a <;>
    simp [mulVec, dotProduct, mul_comm]

private lemma outLaplacian_transpose_kronecker_mulVec_apply
    (u : Fin 6 × Fin 2 → ℝ) (i : Fin 6) (a : Fin 2) :
    ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ u) (i, a) =
      ∑ j : Fin 6, circulantSixAgentMatrix.outLaplacian j i * u (j, a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Matrix.one_apply_ne hba.symm]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private lemma outLaplacian_transpose_diffHalfVec_zero_one (i : Fin 6) :
    (∑ j : Fin 6,
        circulantSixAgentMatrix.outLaplacian j i * diffHalfVec (0 : Fin 6) 1 j) =
      2⁻¹ * (circulantSixAgentMatrix.outLaplacian 0 i -
        circulantSixAgentMatrix.outLaplacian 1 i) := by
  simp only [Fin.sum_univ_six, diffHalfVec_apply]
  norm_num
  ring

/-- Exact coordinatewise `ℓ₁` norm of the image of `liftedDiffHalfVec 0 1 0` under the
one-step transposed operator
`1 - (1 / 12) • ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ 1) * agentRotBlock θ)`:
its value is `3067469 / 2880288`. -/
theorem vecNormL1_step_liftedDiffHalfVec_eq :
    vecNormL1
        ((1 - (1 / 12 : ℝ) •
            ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              agentRotBlock (fun _ : Fin 6 ↦ pythagoreanMisalignmentAngle))) *ᵥ
          liftedDiffHalfVec 0 1 0) =
      3067469 / 2880288 := by
  set R : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ :=
    agentRotBlock (fun _ : Fin 6 ↦ pythagoreanMisalignmentAngle)
  set K : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ :=
    circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set w : Fin 6 × Fin 2 → ℝ := liftedDiffHalfVec 0 1 0
  have hcoord : ∀ (i : Fin 6) (a : Fin 2),
      ((1 - (1 / 12 : ℝ) • (K * R)) *ᵥ w) (i, a) =
        w (i, a) -
          (1 / 12 : ℝ) *
            ((2⁻¹ * (circulantSixAgentMatrix.outLaplacian 0 i -
                circulantSixAgentMatrix.outLaplacian 1 i)) *
              if a = 0 then (200 / 10001 : ℝ) else (9999 / 10001 : ℝ)) := by
    intro i a
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, outLaplacian_transpose_kronecker_mulVec_apply]
    have hsum :
        (∑ j : Fin 6, circulantSixAgentMatrix.outLaplacian j i * (R *ᵥ w) (j, a)) =
          (∑ j : Fin 6,
              circulantSixAgentMatrix.outLaplacian j i * diffHalfVec (0 : Fin 6) 1 j) *
            if a = 0 then (200 / 10001 : ℝ) else (9999 / 10001 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [agentRotBlock_pythagorean_liftedDiffHalfVec_apply, mul_assoc]
    rw [hsum, outLaplacian_transpose_diffHalfVec_zero_one]
  rw [vecNormL1_prod_eq]
  simp_rw [hcoord]
  simp only [w, Fin.sum_univ_six, Fin.sum_univ_two, liftedDiffHalfVec_apply,
    diffHalfVec_apply, outLaplacian_apply, outWeight_circulantSixAgentMatrix,
    circulantSixAgentMatrix_apply]
  norm_num

/-- At `h = 1 / 12` and uniform misalignment `pythagoreanMisalignmentAngle`, the transformed
half-difference vertex `liftedDiffHalfVec 0 1 0` has `ℓ₁` norm strictly exceeding `1`. -/
theorem one_lt_vecNormL1_step_liftedDiffHalfVec :
    1 < vecNormL1
      ((1 - (1 / 12 : ℝ) •
          ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            agentRotBlock (fun _ : Fin 6 ↦ pythagoreanMisalignmentAngle))) *ᵥ
        liftedDiffHalfVec 0 1 0) := by
  rw [vecNormL1_step_liftedDiffHalfVec_eq]
  norm_num

/-- Every matrix `M` intertwining `liftedDiffVertexMatrix (Fin 6)` with
`1 - (1 / 12) • ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ 1) * agentRotBlock θ)` satisfies
`1 < maxColL1Norm M` (even without requiring `M` to be entrywise nonnegative). -/
private lemma one_lt_maxColL1Norm_of_circulantSixAgentMatrix_intertwining
    (M : Matrix (OffDiagPair (Fin 6) × Fin 2) (OffDiagPair (Fin 6) × Fin 2) ℝ)
    (hM :
      (1 - (1 / 12 : ℝ) •
          ((circulantSixAgentMatrix.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            agentRotBlock (fun _ : Fin 6 ↦ pythagoreanMisalignmentAngle))) *
        liftedDiffVertexMatrix (Fin 6) =
        liftedDiffVertexMatrix (Fin 6) * M) :
    1 < maxColL1Norm M := by
  let pq : OffDiagPair (Fin 6) := ⟨(0, 1), by decide⟩
  exact one_lt_vecNormL1_step_liftedDiffHalfVec.trans_le
    (vecNormL1_col_le_maxColL1Norm_of_mul_liftedDiffVertexMatrix_eq hM pq 0)

/-- Self-contained `6`-agent counterexample to the unamended one-step vertex-matrix contraction
bound: for `A_k = circulantSixAgentMatrix`, `θ_k ≡ pythagoreanMisalignmentAngle`, `h_k = 1 / 12`,
`α = 1 / 6`, and `β = 1 / 24`, all general-coupling, strict/closed neighbor-sharing, polar
enclosure, and centered polytope return inclusions hold at step `k`, yet every intertwining matrix
`M` satisfies `1 < maxColL1Norm M` and no nonnegative intertwining matrix satisfies
`maxColL1Norm M ≤ 1 - (1 - (1 - α + 2 * β)) * h_k`. -/
theorem unamended_lemma6_counterexample (k : ℕ) :
    let A : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun _ ↦ circulantSixAgentMatrix
    let θ : ℕ → Fin 6 → ℝ := fun _ _ ↦ pythagoreanMisalignmentAngle
    let h : ℕ → ℝ := fun _ ↦ 1 / 12
    IsGeneralCouplingMatrix (1 / 6) (1 / 24) (A k) ∧
      IsStrictNeighborShared (A k) ∧
      IsNeighborShared (A k) ∧
      (∀ i : Fin 6, θ k i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ i : Fin 6, θ k i ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)) ∧
      h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card (Fin 6) : ℝ))) ∧
      (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
          convexHull ℝ (liftedDiffHalfVertices (Fin 6)) ⊂
        convexHull ℝ (liftedDiffHalfVertices (Fin 6))) ∧
      h k • dotProductPolar (crosspolytope (Fin 6 × Fin 2)) ⊆
        crosspolytope (Fin 6 × Fin 2) ∧
      ((h k • (formationProj (Fin 6) * agentRotBlock (θ k))).mulVec ''
            convexHull ℝ (liftedDiffHalfVertices (Fin 6)) ⊆
          convexHull ℝ (liftedDiffHalfVertices (Fin 6)) ∧
        (h k • (formationProj (Fin 6) *
            (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              agentRotBlock (θ k)))).mulVec ''
            convexHull ℝ (liftedDiffHalfVertices (Fin 6)) ⊆
          convexHull ℝ (liftedDiffHalfVertices (Fin 6))) ∧
      (∀ M : Matrix (OffDiagPair (Fin 6) × Fin 2) (OffDiagPair (Fin 6) × Fin 2) ℝ,
        (1 - h k • (((A k).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            agentRotBlock (θ k))) * liftedDiffVertexMatrix (Fin 6) =
          liftedDiffVertexMatrix (Fin 6) * M →
        1 < maxColL1Norm M) ∧
      ¬ ∃ M : Matrix (OffDiagPair (Fin 6) × Fin 2) (OffDiagPair (Fin 6) × Fin 2) ℝ,
          (∀ r s, 0 ≤ M r s) ∧
          (1 - h k • (((A k).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              agentRotBlock (θ k))) * liftedDiffVertexMatrix (Fin 6) =
            liftedDiffVertexMatrix (Fin 6) * M ∧
          maxColL1Norm M ≤ 1 - (1 - (1 - (1 / 6 : ℝ) + 2 * (1 / 24 : ℝ))) * h k := by
  dsimp only
  obtain ⟨hgc, hsns, hns, -, -, -⟩ := circulantSixAgentMatrix_standing_assumptions
  have hh : (1 / 12 : ℝ) ∈ Set.Ioc 0 (1 / (2 * (Fintype.card (Fin 6) : ℝ))) := by
    norm_num [Fintype.card_fin]
  refine ⟨hgc, hsns, hns, fun _ ↦ pythagoreanMisalignmentAngle_mem_Ioo,
    fun _ ↦ pythagoreanMisalignmentAngle_mem_Ioc, hh,
    kroneckerTranspose_image_liftedPolytope_ssubset hgc hns,
    smul_dotProductPolar_crosspolytope_subset hh,
    smul_formationProj_images_subset_liftedPolytope
      (fun _ ↦ circulantSixAgentMatrix) (fun _ _ ↦ pythagoreanMisalignmentAngle)
      (fun _ ↦ (1 / 12 : ℝ)) k hgc hh,
    fun M hM ↦ one_lt_maxColL1Norm_of_circulantSixAgentMatrix_intertwining M hM, ?_⟩
  rintro ⟨M, -, hM_eq, hM_le⟩
  have hgt : 1 < maxColL1Norm M :=
    one_lt_maxColL1Norm_of_circulantSixAgentMatrix_intertwining M hM_eq
  linarith

end IntertwiningCounterexample

/-! ### 4. Counterexample to Unamended Closed-Loop Formation Convergence -/

section TrajectoryCounterexample

/-- Alternating sign vector `i ↦ (-1)^i` is a right eigenvector of
`circulantSixAgentMatrix.outLaplacian` with eigenvalue `7 / 12`. -/
theorem outLaplacian_circulantSixAgentMatrix_mulVec_alternating :
    circulantSixAgentMatrix.outLaplacian *ᵥ (fun i : Fin 6 ↦ (-1 : ℝ) ^ i.val) =
      (7 / 12 : ℝ) • (fun i : Fin 6 ↦ (-1 : ℝ) ^ i.val) := by
  ext i
  rw [outLaplacian_mulVec_apply]
  fin_cases i <;> simp [Fin.sum_univ_six] <;> norm_num

/-- Discrete-time `6`-agent trajectory initialized at `(-1)^i • ![1, 0]` and evolving under
`formationControlInput circulantSixAgentMatrix` with uniform misalignment
`pythagoreanMisalignmentAngle`, zero desired formation `d = 0`, and step size `1 / 12`. -/
@[expose] noncomputable def counterexampleTrajectory : ℕ → Fin 6 → Fin 2 → ℝ
  | 0 => fun i ↦ ((-1 : ℝ) ^ i.val) • ![1, 0]
  | k + 1 => fun i ↦
      counterexampleTrajectory k i +
        (1 / 12 : ℝ) •
          formationControlInput circulantSixAgentMatrix
            (fun _ ↦ pythagoreanMisalignmentAngle) (counterexampleTrajectory k) 0 i

@[simp, grind =] theorem counterexampleTrajectory_zero (i : Fin 6) :
    counterexampleTrajectory 0 i = ((-1 : ℝ) ^ i.val) • ![1, 0] :=
  rfl

@[simp, grind =] theorem counterexampleTrajectory_succ (k : ℕ) (i : Fin 6) :
    counterexampleTrajectory (k + 1) i =
      counterexampleTrajectory k i +
        (1 / 12 : ℝ) •
          formationControlInput circulantSixAgentMatrix
            (fun _ ↦ pythagoreanMisalignmentAngle) (counterexampleTrajectory k) 0 i :=
  rfl

/-- Planar `2 × 2` modal transition matrix
`1 - (7 / 144) • (planarRot pythagoreanMisalignmentAngle)ᵀ` governing the alternating mode of
`counterexampleTrajectory`. -/
@[expose] noncomputable def stepMat : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - (7 / 144 : ℝ) • (planarRot pythagoreanMisalignmentAngle)ᵀ

theorem stepMat_def :
    stepMat = 1 - (7 / 144 : ℝ) • (planarRot pythagoreanMisalignmentAngle)ᵀ :=
  rfl

/-- Closed-form alternating modal representation of `counterexampleTrajectory`: at every step `k`
and agent `i`, `counterexampleTrajectory k i = (-1)^i • (stepMat ^ k *ᵥ ![1, 0])`. -/
theorem counterexampleTrajectory_eq_stepMat_pow (k : ℕ) (i : Fin 6) :
    counterexampleTrajectory k i = ((-1 : ℝ) ^ i.val) • (stepMat ^ k *ᵥ ![1, 0]) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have herr := formationError_succ_eq
      (fun _ ↦ circulantSixAgentMatrix)
      (fun _ _ ↦ pythagoreanMisalignmentAngle)
      (fun _ ↦ (1 / 12 : ℝ))
      counterexampleTrajectory 0 k (fun j ↦ counterexampleTrajectory_succ k j) i
    have herr_eq : ∀ p : Fin 6 → Fin 2 → ℝ, ∀ j : Fin 6, formationError p 0 j = p j :=
      fun p j ↦ by rw [formationError_def, Pi.zero_apply, sub_zero]
    simp_rw [herr_eq] at herr
    rw [herr]
    set w : Fin 2 → ℝ := stepMat ^ k *ᵥ ![1, 0]
    have hsum :
        (∑ j : Fin 6, circulantSixAgentMatrix.outLaplacian i j • counterexampleTrajectory k j) =
          ((7 / 12 : ℝ) * (-1 : ℝ) ^ i.val) • w := by
      simp_rw [ih, smul_smul, ← Finset.sum_smul]
      have heig := congrFun outLaplacian_circulantSixAgentMatrix_mulVec_alternating i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
      rw [heig]
    have hpow : stepMat ^ (k + 1) *ᵥ ![1, 0] = stepMat *ᵥ w := by
      rw [pow_succ', mulVec_mulVec]
    rw [hsum, ih i, mulVec_smul, smul_smul, hpow, stepMat_def, sub_mulVec, one_mulVec, smul_mulVec,
      smul_sub, smul_smul]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Per-step squared Euclidean norm amplification factor
`1 - 14 * (200 / 10001) / 144 + 49 / 144 ^ 2` of `stepMat`. -/
@[expose] noncomputable def counterexampleGrowthSq : ℝ :=
  1 - 14 * (200 / 10001) / 144 + 49 / 144 ^ 2

theorem counterexampleGrowthSq_def :
    counterexampleGrowthSq = 1 - 14 * (200 / 10001) / 144 + 49 / 144 ^ 2 :=
  rfl

/-- `counterexampleGrowthSq` is strictly greater than `1`. -/
theorem one_lt_counterexampleGrowthSq : 1 < counterexampleGrowthSq := by
  rw [counterexampleGrowthSq_def]
  norm_num

/-- Conformal Euclidean norm-amplification identity for `stepMat`:
`∑ a, ((stepMat *ᵥ v) a)^2 = counterexampleGrowthSq * ∑ a, (v a)^2`. -/
theorem sum_sq_stepMat_mulVec (v : Fin 2 → ℝ) :
    ∑ a : Fin 2, ((stepMat *ᵥ v) a) ^ 2 = counterexampleGrowthSq * ∑ a : Fin 2, (v a) ^ 2 := by
  rw [stepMat_def, counterexampleGrowthSq_def]
  simp only [Fin.sum_univ_two, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, transpose_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one,
    one_ne_zero, planarRot_zero_zero, planarRot_zero_one, planarRot_one_zero, planarRot_one_one,
    cos_pythagoreanMisalignmentAngle, sin_pythagoreanMisalignmentAngle]
  ring

private lemma sum_sq_stepMat_pow_mulVec (k : ℕ) (v : Fin 2 → ℝ) :
    ∑ a : Fin 2, ((stepMat ^ k *ᵥ v) a) ^ 2 =
      counterexampleGrowthSq ^ k * ∑ a : Fin 2, (v a) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, sum_sq_stepMat_mulVec, ih, pow_succ', mul_assoc]

/-- Exact exponential Euclidean norm-squared law for agent `0` along `counterexampleTrajectory`:
`∑ a, (counterexampleTrajectory k 0 a)^2 = counterexampleGrowthSq ^ k`. -/
theorem sum_sq_counterexampleTrajectory_zero_eq (k : ℕ) :
    ∑ a : Fin 2, (counterexampleTrajectory k 0 a) ^ 2 = counterexampleGrowthSq ^ k := by
  rw [counterexampleTrajectory_eq_stepMat_pow k 0]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [sum_sq_stepMat_pow_mulVec]
  simp [Fin.sum_univ_two]

/-- Exponential lower bound on the squared supremum norm of the pairwise displacement error between
agents `0` and `1`:
`2 * counterexampleGrowthSq ^ k ≤ ‖p_k^0 - p_k^1 - d^0 + d^1‖^2` for `d = 0`. -/
theorem two_mul_counterexampleGrowthSq_pow_le_norm_sq (k : ℕ) :
    2 * counterexampleGrowthSq ^ k ≤
      ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
          (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖ ^ 2 := by
  set u : Fin 2 → ℝ :=
    counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
      (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1
  have hu_eq : u = (2 : ℝ) • counterexampleTrajectory k 0 := by
    ext a
    dsimp only [u]
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, counterexampleTrajectory_eq_stepMat_pow k 0,
      counterexampleTrajectory_eq_stepMat_pow k 1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hu_sum_sq : (u 0) ^ 2 + (u 1) ^ 2 = 4 * counterexampleGrowthSq ^ k := by
    have h0 := sum_sq_counterexampleTrajectory_zero_eq k
    rw [Fin.sum_univ_two] at h0
    rw [hu_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hle0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h := norm_le_pi_norm u 0
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
  have hle1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h := norm_le_pi_norm u 1
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
  linarith

/-- Along `counterexampleTrajectory`, the pairwise relative position error norm between agents `0`
and `1` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_norm_counterexampleTrajectory_sub_atTop :
    Filter.Tendsto
      (fun k ↦
        ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
            (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hpow :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_counterexampleGrowthSq))
      (max B 0 ^ 2)
  filter_upwards [hpow] with k hk
  set f : ℝ :=
    ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
        (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖
  have hf_nn : 0 ≤ f := norm_nonneg _
  have hm_nn : 0 ≤ max B 0 := le_max_right B 0
  have hpow_nn : 0 ≤ counterexampleGrowthSq ^ k :=
    pow_nonneg (zero_lt_one.trans one_lt_counterexampleGrowthSq).le k
  have hsq_le : max B 0 ^ 2 ≤ f ^ 2 := by
    linarith [two_mul_counterexampleGrowthSq_pow_le_norm_sq k]
  have hm_le : max B 0 ≤ f := by nlinarith
  exact (le_max_left B 0).trans hm_le

/-- Along `counterexampleTrajectory`, the pairwise relative position error norm between agents `0`
and `1` does not converge to `0` as `k → ∞`. -/
theorem not_tendsto_norm_counterexampleTrajectory_sub_nhds_zero :
    ¬ Filter.Tendsto
      (fun k ↦
        ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
            (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖)
      Filter.atTop (nhds 0) := by
  intro h0
  have hge1 := (Filter.tendsto_atTop.mp tendsto_norm_counterexampleTrajectory_sub_atTop) 1
  have hlt1 := (tendsto_order.mp h0).2 1 zero_lt_one
  obtain ⟨k, hk1, hk2⟩ := (hge1.and hlt1).exists
  linarith

/-- Self-contained `6`-agent counterexample to the unamended closed-loop formation convergence
statement: with `A_k = circulantSixAgentMatrix`, `θ_k ≡ pythagoreanMisalignmentAngle`,
`t_k = k / 12`, `h_k = 1 / 12`, `h^m = h^M = 1 / 12`, `δ = 1 / 144`, `α = 1 / 6`, `β = 1 / 24`,
and desired formation `d = 0`, every standing coupling, strict/closed neighbor-sharing, misalignment
angle, sampling-interval, rate-solvability, and closed-loop protocol step hypothesis holds, yet
`‖p_k^0 - p_k^1 - d^0 + d^1‖` diverges to `+∞` and fails to tend to `0`. -/
theorem unamended_theorem1_counterexample :
    let A : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun _ ↦ circulantSixAgentMatrix
    let θ : ℕ → Fin 6 → ℝ := fun _ _ ↦ pythagoreanMisalignmentAngle
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) / 12
    let h : ℕ → ℝ := fun _ ↦ 1 / 12
    let hm : ℝ := 1 / 12
    let hM : ℝ := 1 / 12
    let δ : ℝ := 1 / 144
    let d : Fin 6 → Fin 2 → ℝ := 0
    (∀ k : ℕ, IsGeneralCouplingMatrix (1 / 6) (1 / 24) (A k)) ∧
      (∀ k : ℕ, IsStrictNeighborShared (A k)) ∧
      (∀ k : ℕ, IsNeighborShared (A k)) ∧
      (∀ k : ℕ, ∀ i : Fin 6, θ k i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ k : ℕ, ∀ i : Fin 6, θ k i ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ k : ℕ, h k = t (k + 1) - t k) ∧
      (∀ k : ℕ, h k ∈ Set.Icc hm hM) ∧
      hM ≤ 1 / (2 * (Fintype.card (Fin 6) : ℝ)) ∧
      hM ≤ 1 / (2 * 6) ∧
      δ ∈ Set.Ioo 0 1 ∧
      δ / (1 - (1 - (1 / 6 : ℝ) + 2 * (1 / 24 : ℝ))) ≤ hm ∧
      (∀ k : ℕ, ∀ i : Fin 6,
        counterexampleTrajectory (k + 1) i =
          counterexampleTrajectory k i +
            h k • formationControlInput (A k) (θ k) (counterexampleTrajectory k) d i) ∧
      (∀ k : ℕ, ∀ i : Fin 6,
        forwardDiff h (fun m ↦ counterexampleTrajectory m i) k =
          formationControlInput (A k) (θ k) (counterexampleTrajectory k) d i) ∧
      Filter.Tendsto
        (fun k ↦
          ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
              (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
        (fun k ↦
          ‖counterexampleTrajectory k 0 - counterexampleTrajectory k 1 -
              (0 : Fin 6 → Fin 2 → ℝ) 0 + (0 : Fin 6 → Fin 2 → ℝ) 1‖)
        Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨hgc, hsns, hns, -, -, -⟩ := circulantSixAgentMatrix_standing_assumptions
  refine ⟨fun _ ↦ hgc, fun _ ↦ hsns, fun _ ↦ hns,
    fun _ _ ↦ pythagoreanMisalignmentAngle_mem_Ioo,
    fun _ _ ↦ pythagoreanMisalignmentAngle_mem_Ioc,
    fun k ↦ by push_cast; ring,
    fun _ ↦ ⟨le_rfl, le_rfl⟩,
    by norm_num [Fintype.card_fin],
    by norm_num,
    by norm_num,
    by norm_num,
    fun k i ↦ counterexampleTrajectory_succ k i,
    fun k i ↦ (forwardDiff_eq_iff (by norm_num : (1 / 12 : ℝ) ≠ 0)).mpr
      (counterexampleTrajectory_succ k i),
    tendsto_norm_counterexampleTrajectory_sub_atTop,
    not_tendsto_norm_counterexampleTrajectory_sub_nhds_zero⟩

end TrajectoryCounterexample

end Papers.arxiv_2306_02132
