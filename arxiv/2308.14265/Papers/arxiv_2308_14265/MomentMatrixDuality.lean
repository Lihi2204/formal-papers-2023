module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Moment Matrices and Zymler–Kuhn–Rustem Quadratic Moment–SDP Duality

This module formalizes under standard Lean axioms the second-order moment matrix geometry,
quadratic loss homogenization, Zymler–Kuhn–Rustem inner moment–semidefinite strong duality,
zero-mean sign conjugation, and exact directional excess expectation formula underlying Section II
and Section III of Masako Kishida, *"A Risk-Aware Control: Integrating Worst-Case CVaR with Control
Barrier Function"* (`arXiv:2308.14265v1`).

## Main declarations

- `Papers.arxiv_2308_14265.homogVec`, `Papers.arxiv_2308_14265.secondMomentMatrix`,
  `Papers.arxiv_2308_14265.secondMomentMatrix_zero_mean`,
  `Papers.arxiv_2308_14265.posSemidef_secondMomentMatrix`,
  `Papers.arxiv_2308_14265.posDef_secondMomentMatrix`,
  `Papers.arxiv_2308_14265.mem_meanCovAmbiguitySet_iff_secondMomentMatrix`,
  `Papers.arxiv_2308_14265.integral_homogVec_mul_iid_eq`,
  `Papers.arxiv_2308_14265.integral_dotProduct_homogVec_eq_trace`.
- `Papers.arxiv_2308_14265.quadLoss`, `Papers.arxiv_2308_14265.quadLoss_eq_inhomogQuad`,
  `Papers.arxiv_2308_14265.quadLoss_sub_eq_homogQuadMatrix`,
  `Papers.arxiv_2308_14265.exists_quadLoss_growth_bound`,
  `Papers.arxiv_2308_14265.integrable_quadLoss`,
  `Papers.arxiv_2308_14265.integrable_max_quadLoss_sub`.
- `Papers.arxiv_2308_14265.IsQuadCVaRSDPFeasible`,
  `Papers.arxiv_2308_14265.exists_isQuadCVaRSDPFeasible`,
  `Papers.arxiv_2308_14265.integral_max_quadLoss_le_trace_of_sdpFeasible`,
  `Papers.arxiv_2308_14265.sSup_integral_max_quadLoss_eq_sInf_sdp`.
- `Papers.arxiv_2308_14265.signFlipDiag`, `Papers.arxiv_2308_14265.signFlipDiag_mul_self`,
  `Papers.arxiv_2308_14265.signFlipDiag_mul_secondMomentMatrix_zero`,
  `Papers.arxiv_2308_14265.isQuadCVaRSDPFeasible_neg_iff`,
  `Papers.arxiv_2308_14265.sSup_integral_max_quadLoss_neg_eq`.
- `Papers.arxiv_2308_14265.sSup_integral_max_inner_sub_eq`,
  `Papers.arxiv_2308_14265.exists_mem_meanCovAmbiguitySet_integral_max_inner_sub_eq`.

## Source correspondence

Corresponding passages in `2023arxiv.tex`:
- Section II-B (lines 108–116, `\eqref{eq:Ome}` on lines 171–173) and Section III (lines 273–284,
  `\eqref{eq:omega_w}` on lines 281–283): `homogVec`, `secondMomentMatrix`,
  `secondMomentMatrix_zero_mean`, `posSemidef_secondMomentMatrix`, `posDef_secondMomentMatrix`,
  `mem_meanCovAmbiguitySet_iff_secondMomentMatrix`, `integral_homogVec_mul_iid_eq`,
  `integral_dotProduct_homogVec_eq_trace`.
- Section II-B, Lemma II.4 (`\label{lem:CVaR_quadratic}`, `\eqref{eq:sdp}`, lines 174–187):
  `quadLoss`, `quadLoss_eq_inhomogQuad`, `quadLoss_sub_eq_homogQuadMatrix`,
  `IsQuadCVaRSDPFeasible`, `exists_isQuadCVaRSDPFeasible`,
  `integral_max_quadLoss_le_trace_of_sdpFeasible`, `sSup_integral_max_quadLoss_eq_sInf_sdp`.
- Section II-B, Lemma II.5 proof (`\label{lem:CVaR_cross}`, lines 204–211): `signFlipDiag`,
  `signFlipDiag_mul_self`, `signFlipDiag_mul_secondMomentMatrix_zero`,
  `isQuadCVaRSDPFeasible_neg_iff`, `sSup_integral_max_quadLoss_neg_eq`.
- Section II-B / Section IV-A / Section VI directional worst-case affine excess expectation:
  `sSup_integral_max_inner_sub_eq`, `exists_mem_meanCovAmbiguitySet_integral_max_inner_sub_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2308_14265

/-! ### Homogenized vectors and second-order moment matrices -/

section SecondMomentMatrix

/-- Homogenized coordinate vector `[ξᵀ, 1]ᵀ : Fin n ⊕ Unit → ℝ` associated with
`ξ : EuclideanSpace ℝ (Fin n)`. -/
def homogVec {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : Fin n ⊕ Unit → ℝ :=
  Sum.elim ξ.ofLp (fun _ ↦ 1)

/-- Definitional expansion of `homogVec`. -/
theorem homogVec_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    homogVec ξ = Sum.elim ξ.ofLp (fun _ ↦ 1) := rfl

/-- Evaluation of `homogVec ξ` on a state index `Sum.inl i` recovers `ξ.ofLp i`. -/
@[simp, grind =]
theorem homogVec_inl {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    homogVec ξ (.inl i) = ξ.ofLp i := rfl

/-- Evaluation of `homogVec ξ` on the homogenizing coordinate `Sum.inr u` equals `1`. -/
@[simp, grind =]
theorem homogVec_inr {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (u : Unit) :
    homogVec ξ (.inr u) = 1 := rfl

/-- Second-order moment matrix `Ω = [[S + μ μᵀ, μ], [μᵀ, 1]]` on `Fin n ⊕ Unit` associated with
mean vector `μ : EuclideanSpace ℝ (Fin n)` and covariance matrix `S : Matrix (Fin n) (Fin n) ℝ`. -/
def secondMomentMatrix {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (S + Matrix.vecMulVec μ.ofLp μ.ofLp)
    (Matrix.of fun i _ ↦ μ.ofLp i) (Matrix.of fun _ j ↦ μ.ofLp j) (Matrix.of fun _ _ ↦ 1)

/-- Definitional block formula for `secondMomentMatrix`. -/
theorem secondMomentMatrix_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    secondMomentMatrix μ S = Matrix.fromBlocks (S + Matrix.vecMulVec μ.ofLp μ.ofLp)
      (Matrix.of fun i _ ↦ μ.ofLp i) (Matrix.of fun _ j ↦ μ.ofLp j) (Matrix.of fun _ _ ↦ 1) := rfl

/-- Top-left `(inl i, inl j)` entry of `secondMomentMatrix μ S`. -/
@[simp, grind =]
theorem secondMomentMatrix_inl_inl {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    secondMomentMatrix μ S (.inl i) (.inl j) = S i j + μ.ofLp i * μ.ofLp j := rfl

/-- Top-right `(inl i, inr u)` entry of `secondMomentMatrix μ S`. -/
@[simp, grind =]
theorem secondMomentMatrix_inl_inr {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (u : Unit) :
    secondMomentMatrix μ S (.inl i) (.inr u) = μ.ofLp i := rfl

/-- Bottom-left `(inr u, inl j)` entry of `secondMomentMatrix μ S`. -/
@[simp, grind =]
theorem secondMomentMatrix_inr_inl {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (u : Unit) (j : Fin n) :
    secondMomentMatrix μ S (.inr u) (.inl j) = μ.ofLp j := rfl

/-- Bottom-right `(inr u, inr v)` entry of `secondMomentMatrix μ S`. -/
@[simp, grind =]
theorem secondMomentMatrix_inr_inr {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (u v : Unit) :
    secondMomentMatrix μ S (.inr u) (.inr v) = 1 := rfl

/-- At zero mean `μ = 0`, `secondMomentMatrix 0 S` reduces to `diag(S, 1)`. -/
theorem secondMomentMatrix_zero_mean {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    secondMomentMatrix 0 S = Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ 1) := by
  ext (i | u) (j | v) <;> simp

/-- If `S` is symmetric, then `secondMomentMatrix μ S` is symmetric. -/
theorem isSymm_secondMomentMatrix {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) : (secondMomentMatrix μ S).IsSymm := by
  ext (i | u) (j | v) <;> simp [hS.apply, mul_comm]

private lemma dotProduct_secondMomentMatrix_mulVec {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (z : Fin n ⊕ Unit → ℝ) :
    z ⬝ᵥ (secondMomentMatrix μ S *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (S *ᵥ (z ∘ Sum.inl)) + (μ.ofLp ⬝ᵥ (z ∘ Sum.inl) + z (.inr ())) ^ 2 := by
  let x : Fin n → ℝ := z ∘ Sum.inl
  let t : ℝ := z (.inr ())
  have hz : z = (x ⊕ᵥ fun _ : Unit ↦ t) := by ext (i | ⟨⟩) <;> rfl
  have hmat : secondMomentMatrix μ S =
      Matrix.homogQuadMatrix (S + Matrix.vecMulVec μ.ofLp μ.ofLp) μ.ofLp 1 := by
    rw [secondMomentMatrix_def, Matrix.homogQuadMatrix_def]
  conv_lhs => rw [hz, hmat]
  rw [Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  have hvv : x ⬝ᵥ ((S + Matrix.vecMulVec μ.ofLp μ.ofLp) *ᵥ x) =
      x ⬝ᵥ (S *ᵥ x) + (μ.ofLp ⬝ᵥ x) ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add]; congr 1
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, x i * (μ.ofLp i * μ.ofLp j * x j)
      _ = ∑ i : Fin n, (μ.ofLp i * x i) * ∑ j : Fin n, μ.ofLp j * x j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin n, μ.ofLp i * x i) ^ 2 := by rw [← Finset.sum_mul, sq]
  rw [hvv]
  change x ⬝ᵥ (S *ᵥ x) + (μ.ofLp ⬝ᵥ x) ^ 2 + 2 * t * (μ.ofLp ⬝ᵥ x) + 1 * t ^ 2 =
    x ⬝ᵥ (S *ᵥ x) + (μ.ofLp ⬝ᵥ x + t) ^ 2
  ring

/-- If `S` is positive semidefinite, then `secondMomentMatrix μ S` is positive semidefinite. -/
theorem posSemidef_secondMomentMatrix {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) : (secondMomentMatrix μ S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_secondMomentMatrix μ (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian))) fun z ↦ ?_
  rw [star_trivial, dotProduct_secondMomentMatrix_mulVec]
  exact add_nonneg (by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (sq_nonneg _)

/-- If `S` is positive definite, then `secondMomentMatrix μ S` is positive definite. -/
theorem posDef_secondMomentMatrix {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : (secondMomentMatrix μ S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_secondMomentMatrix μ (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian))) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_secondMomentMatrix_mulVec]
  by_cases hx : z ∘ Sum.inl = 0
  · have ht : z (.inr ()) ≠ 0 := fun ht0 ↦ hz <| by
      ext (i | ⟨⟩)
      · exact congrFun hx i
      · exact ht0
    rw [hx, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, zero_add, zero_add]
    exact sq_pos_of_ne_zero ht
  · exact add_pos_of_pos_of_nonneg (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx)
      (sq_nonneg _)

private lemma memLp_homogVec {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] (hLp : MemLp id 2 P) (a : Fin n ⊕ Unit) :
    MemLp (fun ξ ↦ homogVec ξ a) 2 P := by
  rcases a with i | ⟨⟩
  · simpa only [homogVec_inl, id_eq, EuclideanSpace.coe_proj] using
      hLp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  · simpa only [homogVec_inr] using memLp_const (1 : ℝ)

/-- **Second-order moment-matrix characterization of `ChanceConstrained.meanCovAmbiguitySet`**:
`P ∈ ChanceConstrained.meanCovAmbiguitySet μ S` holds iff `P` is a probability measure with finite
second moment (`MemLp id 2 P`) whose homogenized outer-product expectation equals
`secondMomentMatrix μ S` entrywise. -/
theorem mem_meanCovAmbiguitySet_iff_secondMomentMatrix {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} :
    P ∈ ChanceConstrained.meanCovAmbiguitySet μ S ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧
        ∀ a b : Fin n ⊕ Unit,
          (∫ ξ, homogVec ξ a * homogVec ξ b ∂P) = secondMomentMatrix μ S a b := by
  rw [ChanceConstrained.mem_meanCovAmbiguitySet_iff]
  refine ⟨fun ⟨hprob, hLp, hmean, hcov⟩ ↦ ⟨hprob, hLp, fun a b ↦ ?_⟩,
    fun ⟨hprob, hLp, hmom⟩ ↦ ⟨hprob, hLp, ?_, ?_⟩⟩
  · have hcoord : ∀ i : Fin n, MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) 2 P :=
      fun i ↦ memLp_homogVec hLp (.inl i)
    have hcoord_mean : ∀ i : Fin n, (∫ ξ : EuclideanSpace ℝ (Fin n), ξ.ofLp i ∂P) = μ.ofLp i :=
      fun i ↦ by
        simpa [hmean] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLp.integrable one_le_two)
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · simp only [homogVec_inl, secondMomentMatrix_inl_inl]
      have hsub := ProbabilityTheory.covariance_eq_sub (hcoord i) (hcoord j)
      have hcov_ij : ProbabilityTheory.covariance (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i)
          (fun ξ ↦ ξ.ofLp j) P = S i j := by rw [← hcov, TauCeti.covMatrix_apply]
      change (∫ ξ, ξ.ofLp i * ξ.ofLp j ∂P) = S i j + μ.ofLp i * μ.ofLp j
      rw [hcov_ij, hcoord_mean i, hcoord_mean j] at hsub
      change S i j = (∫ ξ, ξ.ofLp i * ξ.ofLp j ∂P) - μ.ofLp i * μ.ofLp j at hsub
      linarith
    · simp [hcoord_mean i]
    · simp [hcoord_mean j]
    · simp
  · ext i
    have hi : (∫ ξ : EuclideanSpace ℝ (Fin n), ξ ∂P).ofLp i =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ξ.ofLp i ∂P := by
      simpa using
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLp.integrable one_le_two)).symm
    rw [hi, show (∫ ξ : EuclideanSpace ℝ (Fin n), ξ.ofLp i ∂P) = μ.ofLp i by
      simpa using hmom (.inl i) (.inr ())]
  · have hcoord : ∀ i : Fin n, MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) 2 P :=
      fun i ↦ memLp_homogVec hLp (.inl i)
    have hcoord_mean : ∀ i : Fin n, (∫ ξ : EuclideanSpace ℝ (Fin n), ξ.ofLp i ∂P) = μ.ofLp i :=
      fun i ↦ by simpa using hmom (.inl i) (.inr ())
    ext i j
    rw [TauCeti.covMatrix_apply]
    have hsub := ProbabilityTheory.covariance_eq_sub (hcoord i) (hcoord j)
    have hij : (∫ ξ : EuclideanSpace ℝ (Fin n), ξ.ofLp i * ξ.ofLp j ∂P) =
        S i j + μ.ofLp i * μ.ofLp j := by simpa using hmom (.inl i) (.inl j)
    change ProbabilityTheory.covariance (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i)
      (fun ξ ↦ ξ.ofLp j) P = S i j
    rw [hsub]
    change (∫ ξ, ξ.ofLp i * ξ.ofLp j ∂P) - (∫ ξ, ξ.ofLp i ∂P) * (∫ ξ, ξ.ofLp j ∂P) = S i j
    rw [hij, hcoord_mean i, hcoord_mean j]
    ring

private lemma continuous_homogVec_apply {n : ℕ} (a : Fin n ⊕ Unit) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ homogVec ξ a) := by
  rcases a with i | ⟨⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · exact continuous_const

/-- **Kronecker-delta homogenized second-moment identity for independent zero-mean sequences**:
for an independent sequence `w : ℕ → Ω → EuclideanSpace ℝ (Fin n)` of random vectors whose marginal
laws belong to `ChanceConstrained.meanCovAmbiguitySet 0 S`, the cross-moment matrix of
`homogVec (w i)` and `homogVec (w j)` equals `secondMomentMatrix 0 S` when `i = j` and
`diag(0, 1)` when `i ≠ j`. -/
theorem integral_homogVec_mul_iid_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Matrix (Fin n) (Fin n) ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_indep : ProbabilityTheory.iIndepFun w P)
    (hw_meas : ∀ t, AEMeasurable (w t) P)
    (hw_mem : ∀ t, P.map (w t) ∈ ChanceConstrained.meanCovAmbiguitySet 0 S)
    (i j : ℕ) (a b : Fin n ⊕ Unit) :
    (∫ ω, homogVec (w i ω) a * homogVec (w j ω) b ∂P) =
      (if i = j then secondMomentMatrix 0 S
       else Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ 1)) a b := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hmap : (∫ ω, homogVec (w i ω) a * homogVec (w i ω) b ∂P) =
        ∫ ξ, homogVec ξ a * homogVec ξ b ∂(P.map (w i)) :=
      (integral_map (hw_meas i) (f := fun ξ ↦ homogVec ξ a * homogVec ξ b)
        ((continuous_homogVec_apply a).mul (continuous_homogVec_apply b)).aestronglyMeasurable).symm
    exact hmap.trans ((mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp (hw_mem i)).2.2 a b)
  · simp only [hij, ↓reduceIte]
    have hind : w i ⟂ᵢ[P] w j := hw_indep.indepFun hij
    rw [hind.integral_fun_comp_mul_comp (hw_meas i) (hw_meas j)
      (continuous_homogVec_apply a).aestronglyMeasurable
      (continuous_homogVec_apply b).aestronglyMeasurable]
    have hmarg : ∀ (t : ℕ) (c : Fin n ⊕ Unit),
        (∫ ω, homogVec (w t ω) c ∂P) = secondMomentMatrix 0 S c (.inr ()) := fun t c ↦ by
      rw [← integral_map (hw_meas t) (continuous_homogVec_apply c).aestronglyMeasurable,
        ← (mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp (hw_mem t)).2.2 c (.inr ())]
      simp
    rw [hmarg i a, hmarg j b]
    rcases a with k | ⟨⟩ <;> rcases b with l | ⟨⟩ <;> simp

/-- For every `prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S` and every matrix
`N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ`, `ξ ↦ homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ)` is
`prob`-integrable. -/
theorem integrable_dotProduct_homogVec {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {prob : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    Integrable (fun ξ ↦ homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ)) prob := by
  rcases mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp hprob with ⟨_, hLp, _⟩
  have hexp : (fun ξ ↦ homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ)) =
      fun ξ ↦ ∑ a, ∑ b, N a b * (homogVec ξ a * homogVec ξ b) := by
    ext ξ
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    ((memLp_homogVec hLp a).integrable_mul (memLp_homogVec hLp b)).const_mul (N a b)

/-- **Trace-expectation identity**: for `prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S` and
symmetric `N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ`,
`∫ ξ, homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ) ∂prob = (secondMomentMatrix μ S * N).trace`. -/
theorem integral_dotProduct_homogVec_eq_trace {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {prob : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    {N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hN : N.IsSymm) :
    (∫ ξ, homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ) ∂prob) = (secondMomentMatrix μ S * N).trace := by
  rcases mem_meanCovAmbiguitySet_iff_secondMomentMatrix.mp hprob with ⟨_, hLp, hmom⟩
  have hint : ∀ a b : Fin n ⊕ Unit,
      Integrable (fun ξ ↦ N a b * (homogVec ξ a * homogVec ξ b)) prob := fun a b ↦
    ((memLp_homogVec hLp a).integrable_mul (memLp_homogVec hLp b)).const_mul (N a b)
  have hexp : ∀ ξ : EuclideanSpace ℝ (Fin n), homogVec ξ ⬝ᵥ (N *ᵥ homogVec ξ) =
      ∑ a, ∑ b, N a b * (homogVec ξ a * homogVec ξ b) := fun ξ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, hmom a b, hN.apply b a, mul_comm]

end SecondMomentMatrix

/-! ### Quadratic loss function, homogenization, and `L^1` integrability -/

section QuadLoss

/-- Inhomogeneous quadratic loss function `L(ξ) = ⟪ξ, P ξ⟫ + 2 ⟪q, ξ⟫ + r` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadLoss {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪ξ, P.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r

/-- Definitional expansion of `quadLoss`. -/
theorem quadLoss_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    quadLoss P q r = fun ξ ↦ ⟪ξ, P.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r := rfl

/-- Pointwise evaluation formula for `quadLoss`. -/
@[simp, grind =]
theorem quadLoss_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadLoss P q r ξ = ⟪ξ, P.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r := rfl

/-- `quadLoss P q r ξ` agrees unconditionally with `Matrix.inhomogQuad P q.ofLp r ξ.ofLp`. -/
theorem quadLoss_eq_inhomogQuad {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadLoss P q r ξ = Matrix.inhomogQuad P q.ofLp r ξ.ofLp := by
  rw [quadLoss_apply, Matrix.inhomogQuad_apply]
  have h1 : ⟪ξ, P.toEuclideanLin ξ⟫ = ξ.ofLp ⬝ᵥ (P *ᵥ ξ.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have h2 : ⟪q, ξ⟫ = q.ofLp ⬝ᵥ ξ.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, h2]

/-- Transposed-matrix variant of `quadLoss_eq_inhomogQuad`: `quadLoss P q r ξ` also equals
`Matrix.inhomogQuad Pᵀ q.ofLp r ξ.ofLp`. -/
theorem quadLoss_eq_inhomogQuad_transpose {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadLoss P q r ξ = Matrix.inhomogQuad Pᵀ q.ofLp r ξ.ofLp := by
  rw [quadLoss_eq_inhomogQuad, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Homogenized block-matrix identity: `quadLoss P q r ξ - β` equals the quadratic form of
`Matrix.homogQuadMatrix P q.ofLp (r - β)` evaluated at `homogVec ξ`. -/
theorem quadLoss_sub_eq_homogQuadMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadLoss P q r ξ - β =
      homogVec ξ ⬝ᵥ (Matrix.homogQuadMatrix P q.ofLp (r - β) *ᵥ homogVec ξ) := by
  have hvec : homogVec ξ = (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := rfl
  rw [quadLoss_eq_inhomogQuad, hvec, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec,
    Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply]
  ring

/-- `quadLoss P q r` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadLoss {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Continuous (quadLoss P q r) :=
  ((continuous_id.inner P.toEuclideanLin.continuous_of_finiteDimensional).add
    (continuous_const.mul (continuous_const.inner continuous_id))).add continuous_const

/-- `quadLoss P q r` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_quadLoss {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Measurable (quadLoss P q r) :=
  (continuous_quadLoss P q r).measurable

/-- Quadratic growth bound for `quadLoss P q r`: there exists `C ≥ 0` such that
`|quadLoss P q r ξ| ≤ C * (1 + ‖ξ‖ ^ 2)` for all `ξ`. -/
theorem exists_quadLoss_growth_bound {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      |quadLoss P q r ξ| ≤ C * (1 + ‖ξ‖ ^ 2) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    P.toEuclideanLin.toContinuousLinearMap
  refine ⟨‖L‖ + ‖q‖ + |r|, by positivity, fun ξ ↦ ?_⟩
  have h1 : |⟪ξ, P.toEuclideanLin ξ⟫| ≤ ‖L‖ * (1 + ‖ξ‖ ^ 2) := calc
    |⟪ξ, P.toEuclideanLin ξ⟫| ≤ ‖ξ‖ * ‖L ξ‖ := abs_real_inner_le_norm ξ (L ξ)
    _ ≤ ‖ξ‖ * (‖L‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (L.le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖L‖ * ‖ξ‖ ^ 2 := by ring
    _ ≤ ‖L‖ * (1 + ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L)
  have h2 : |2 * ⟪q, ξ⟫| ≤ ‖q‖ * (1 + ‖ξ‖ ^ 2) := by
    have h2n : 2 * ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
    calc |2 * ⟪q, ξ⟫| = 2 * |⟪q, ξ⟫| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (‖q‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm q ξ) (by norm_num)
      _ = ‖q‖ * (2 * ‖ξ‖) := by ring
      _ ≤ ‖q‖ * (1 + ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h2n (norm_nonneg q)
  have h3 : |r| ≤ |r| * (1 + ‖ξ‖ ^ 2) := by nlinarith [abs_nonneg r, sq_nonneg ‖ξ‖]
  have htri : |quadLoss P q r ξ| ≤ |⟪ξ, P.toEuclideanLin ξ⟫| + |2 * ⟪q, ξ⟫| + |r| := by
    rw [quadLoss_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- For every `prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S`, `quadLoss P q r` is
`prob`-integrable. -/
theorem integrable_quadLoss {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {prob : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Integrable (quadLoss P q r) prob := by
  have heq : quadLoss P q r =
      fun ξ ↦ homogVec ξ ⬝ᵥ (Matrix.homogQuadMatrix P q.ofLp r *ᵥ homogVec ξ) := by
    ext ξ; simpa only [sub_zero] using quadLoss_sub_eq_homogQuadMatrix P q r 0 ξ
  rw [heq]
  exact integrable_dotProduct_homogVec hprob (Matrix.homogQuadMatrix P q.ofLp r)

private lemma max_zero_eq_half_add_abs (x : ℝ) : max x 0 = 2⁻¹ * (x + |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring

/-- For every `prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S` and threshold `β : ℝ`, the positive
part `ξ ↦ max (quadLoss P q r ξ - β) 0` is `prob`-integrable. -/
theorem integrable_max_quadLoss_sub {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {prob : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    Integrable (fun ξ ↦ max (quadLoss P q r ξ - β) 0) prob := by
  have hprob_inst : IsProbabilityMeasure prob :=
    (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hprob).1
  have hsub : Integrable (fun ξ ↦ quadLoss P q r ξ - β) prob :=
    (integrable_quadLoss hprob P q r).sub (integrable_const β)
  have hexp : (fun ξ ↦ max (quadLoss P q r ξ - β) 0) =
      fun ξ ↦ 2⁻¹ * ((quadLoss P q r ξ - β) + |quadLoss P q r ξ - β|) :=
    funext fun _ ↦ max_zero_eq_half_add_abs _
  rw [hexp]
  exact (hsub.add hsub.norm).const_mul 2⁻¹

end QuadLoss

/-! ### Zymler–Kuhn–Rustem inner moment–SDP strong duality -/

section MomentSDPDuality

/-- Semidefinite dual matrix feasibility predicate `N ≽ 0` and
`N - [[P, q], [qᵀ, r - β]] ≽ 0` on `Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ`. -/
def IsQuadCVaRSDPFeasible {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ)
    (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : Prop :=
  N.PosSemidef ∧ (N - Matrix.homogQuadMatrix P q.ofLp (r - β)).PosSemidef

/-- Definitional formula for `IsQuadCVaRSDPFeasible`. -/
theorem isQuadCVaRSDPFeasible_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ)
    (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    IsQuadCVaRSDPFeasible P q r β N =
      (N.PosSemidef ∧ (N - Matrix.homogQuadMatrix P q.ofLp (r - β)).PosSemidef) := rfl

/-- Unfolding equivalence for `IsQuadCVaRSDPFeasible`. -/
@[simp, grind =]
theorem isQuadCVaRSDPFeasible_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {r β : ℝ}
    {N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} :
    IsQuadCVaRSDPFeasible P q r β N ↔
      N.PosSemidef ∧ (N - Matrix.homogQuadMatrix P q.ofLp (r - β)).PosSemidef := Iff.rfl

/-- Unconditional strict feasibility of the semidefinite dual constraints for every symmetric
`P`, linear vector `q`, constant `r`, and threshold `β`. -/
theorem exists_isQuadCVaRSDPFeasible {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ, IsQuadCVaRSDPFeasible P q r β N := by
  let Hβ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.homogQuadMatrix P q.ofLp (r - β)
  let C : ℝ := ∑ a : Fin n ⊕ Unit, ∑ b : Fin n ⊕ Unit, |Hβ a b|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := (C + 1) • 1
  refine ⟨N, Matrix.PosSemidef.one.smul (by linarith), ?_⟩
  have hNH_herm : (N - Hβ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    ((Matrix.isSymm_one.smul (C + 1)).sub (hP.homogQuadMatrix q.ofLp (r - β)))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hNH_herm fun z ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  have hN_quad : z ⬝ᵥ (N *ᵥ z) = (C + 1) * (z ⬝ᵥ z) := by
    simp [N, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hzz_nn : 0 ≤ z ⬝ᵥ z :=
    Finset.sum_nonneg fun a _ ↦ by simpa only [← sq] using sq_nonneg (z a)
  have hcoord_le : ∀ a : Fin n ⊕ Unit, |z a| ≤ √(z ⬝ᵥ z) := fun a ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    simpa only [dotProduct, ← sq] using
      Finset.single_le_sum (fun c _ ↦ sq_nonneg (z c)) (Finset.mem_univ a)
  have hH_quad : z ⬝ᵥ (Hβ *ᵥ z) ≤ C * (z ⬝ᵥ z) := calc
    z ⬝ᵥ (Hβ *ᵥ z) = ∑ a, ∑ b, z a * (Hβ a b * z b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ a, ∑ b, |z a * (Hβ a b * z b)| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ a, ∑ b, |Hβ a b| * (z ⬝ᵥ z) := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rw [abs_mul, abs_mul]
      have hprod : |z a| * |z b| ≤ z ⬝ᵥ z := by
        simpa only [Real.mul_self_sqrt hzz_nn] using
          mul_le_mul (hcoord_le a) (hcoord_le b) (abs_nonneg _) (Real.sqrt_nonneg _)
      calc |z a| * (|Hβ a b| * |z b|) = |Hβ a b| * (|z a| * |z b|) := by ring
        _ ≤ |Hβ a b| * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = C * (z ⬝ᵥ z) := by dsimp [C]; simp_rw [← Finset.sum_mul]
  rw [hN_quad]
  linarith

/-- **Moment–SDP weak duality**: for every `prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S` and
every SDP-feasible matrix `N` (`IsQuadCVaRSDPFeasible P q r β N`),
`∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob ≤ (secondMomentMatrix μ S * N).trace`. -/
theorem integral_max_quadLoss_le_trace_of_sdpFeasible {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {prob : Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : prob ∈ ChanceConstrained.meanCovAmbiguitySet μ S)
    {P : Matrix (Fin n) (Fin n) ℝ} {q : EuclideanSpace ℝ (Fin n)} {r β : ℝ}
    {N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ}
    (hN : IsQuadCVaRSDPFeasible P q r β N) :
    (∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ≤ (secondMomentMatrix μ S * N).trace := by
  have hN_symm : N.IsSymm := Matrix.isHermitian_iff_isSymm.mp hN.1.isHermitian
  rw [← integral_dotProduct_homogVec_eq_trace hprob hN_symm]
  refine integral_mono (integrable_max_quadLoss_sub hprob P q r β)
    (integrable_dotProduct_homogVec hprob N) fun ξ ↦ max_le ?_ ?_
  · rw [quadLoss_sub_eq_homogQuadMatrix]
    have hdiff : 0 ≤ homogVec ξ ⬝ᵥ
        ((N - Matrix.homogQuadMatrix P q.ofLp (r - β)) *ᵥ homogVec ξ) := by
      simpa only [star_trivial] using hN.2.dotProduct_mulVec_nonneg (homogVec ξ)
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  · simpa only [star_trivial] using hN.1.dotProduct_mulVec_nonneg (homogVec ξ)

/-- For symmetric `P`, the primal expected excess values across
`ChanceConstrained.meanCovAmbiguitySet μ S` are bounded above. -/
theorem bddAbove_integral_max_quadLoss {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    BddAbove ((fun prob ↦ ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet μ S) := by
  obtain ⟨N, hN⟩ := exists_isQuadCVaRSDPFeasible hP q r β
  refine ⟨(secondMomentMatrix μ S * N).trace, ?_⟩
  rintro _ ⟨prob, hprob, rfl⟩
  exact integral_max_quadLoss_le_trace_of_sdpFeasible hprob hN

/-- For positive-semidefinite `S`, the semidefinite dual objective values
`{(secondMomentMatrix μ S * N).trace | IsQuadCVaRSDPFeasible P q r β N}` are bounded below by
`0`. -/
theorem bddBelow_sdp_trace {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    BddBelow {val : ℝ | ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      IsQuadCVaRSDPFeasible P q r β N ∧ (secondMomentMatrix μ S * N).trace = val} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  exact (posSemidef_secondMomentMatrix μ hS).trace_mul_nonneg hN.1

private abbrev SepSpace (n : ℕ) : Type :=
  WithLp 2 (Matrix.SymmFrobenius (Fin n ⊕ Unit) ×
    WithLp 2 (Matrix.SymmFrobenius (Fin n ⊕ Unit) × ℝ))

private def sepPack {n : ℕ} (A B : Matrix.SymmFrobenius (Fin n ⊕ Unit)) (t : ℝ) :
    SepSpace n :=
  WithLp.toLp 2 (A, WithLp.toLp 2 (B, t))

private lemma sepPack_add {n : ℕ} (A₁ A₂ B₁ B₂ : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (t₁ t₂ : ℝ) :
    sepPack (A₁ + A₂) (B₁ + B₂) (t₁ + t₂) = sepPack A₁ B₁ t₁ + sepPack A₂ B₂ t₂ := rfl

private lemma sepPack_smul {n : ℕ} (c : ℝ) (A B : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (t : ℝ) :
    sepPack (c • A) (c • B) (c * t) = c • sepPack A B t := rfl

private lemma inner_sepPack {n : ℕ} (M₀ M₁ A B : Matrix.SymmFrobenius (Fin n ⊕ Unit))
    (γ t : ℝ) :
    inner ℝ (sepPack M₀ M₁ γ) (sepPack A B t) =
      inner ℝ M₀ A + inner ℝ M₁ B + γ * t := by
  simp only [sepPack, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma exists_dual_psd_decomp {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    let dStar := sInf {val : ℝ | ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      IsQuadCVaRSDPFeasible P q r β N ∧ (secondMomentMatrix μ S * N).trace = val}
    ∃ M₀ M₁ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      M₀.PosSemidef ∧ M₁.PosSemidef ∧ M₁ + M₀ = secondMomentMatrix μ S ∧
      dStar ≤ (Matrix.homogQuadMatrix P q.ofLp (r - β) * M₁).trace := by
  intro dStar
  let Idx := Fin n ⊕ Unit
  let K := ProperCone.psdCone Idx
  let Ωmat := secondMomentMatrix μ S
  have hΩ_psd : Ωmat.PosSemidef := posSemidef_secondMomentMatrix μ hS
  let Ωs := Matrix.SymmFrobenius.ofIsSymm Ωmat (Matrix.isHermitian_iff_isSymm.mp hΩ_psd.isHermitian)
  let Hβ := Matrix.homogQuadMatrix P q.ofLp (r - β)
  let Hs := Matrix.SymmFrobenius.ofIsSymm Hβ (hP.homogQuadMatrix q.ofLp (r - β))
  have hBdd := bddBelow_sdp_trace μ hS P q r β
  let W : Set (SepSpace n) :=
    {z | ∃ (Ns Z₀ Z₁ : Matrix.SymmFrobenius Idx) (δ : ℝ),
      Z₀ ∈ K ∧ Z₁ ∈ K ∧ 0 < δ ∧
      z = sepPack (Z₀ - Ns) (Z₁ - (Ns - Hs)) (inner ℝ Ωs Ns - dStar + δ)}
  have hW_ne : W.Nonempty :=
    ⟨sepPack 0 Hs (inner ℝ Ωs 0 - dStar + 1), 0, 0, 0, 1, K.zero_mem, K.zero_mem,
      zero_lt_one, by simp⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨Ns₁, Z₀₁, Z₁₁, δ₁, hZ₀₁, hZ₁₁, hδ₁, rfl⟩
      _ ⟨Ns₂, Z₀₂, Z₁₂, δ₂, hZ₀₂, hZ₁₂, hδ₂, rfl⟩ u v hu hv huv
    have hδ : 0 < u * δ₁ + v * δ₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hδ₁) (mul_nonneg hv hδ₂.le)
    refine ⟨u • Ns₁ + v • Ns₂, u • Z₀₁ + v • Z₀₂, u • Z₁₁ + v • Z₁₂, u * δ₁ + v * δ₂,
      K.convex hZ₀₁ hZ₀₂ hu hv huv, K.convex hZ₁₁ hZ₁₂ hu hv huv, hδ, ?_⟩
    rw [← sepPack_smul, ← sepPack_smul, ← sepPack_add]
    congr 1
    · module
    · calc u • (Z₁₁ - (Ns₁ - Hs)) + v • (Z₁₂ - (Ns₂ - Hs))
        _ = (u • Z₁₁ + v • Z₁₂) - ((u • Ns₁ + v • Ns₂) - (u + v) • Hs) := by module
        _ = (u • Z₁₁ + v • Z₁₂) - ((u • Ns₁ + v • Ns₂) - Hs) := by rw [huv, one_smul]
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc u * (inner ℝ Ωs Ns₁ - dStar + δ₁) + v * (inner ℝ Ωs Ns₂ - dStar + δ₂)
        _ = u * inner ℝ Ωs Ns₁ + v * inner ℝ Ωs Ns₂ - (u + v) * dStar + (u * δ₁ + v * δ₂) := by
            ring
        _ = u * inner ℝ Ωs Ns₁ + v * inner ℝ Ωs Ns₂ - dStar + (u * δ₁ + v * δ₂) := by
            rw [huv, one_mul]
  have h0_not_mem : (0 : SepSpace n) ∉ W := by
    rintro ⟨Ns, Z₀, Z₁, δ, hZ₀, hZ₁, hδ, heq⟩
    have h1 : Z₀ - Ns = 0 := congrArg (fun z : SepSpace n ↦ z.ofLp.1) heq.symm
    have h2 : Z₁ - (Ns - Hs) = 0 := congrArg (fun z : SepSpace n ↦ z.ofLp.2.ofLp.1) heq.symm
    have h3 : inner ℝ Ωs Ns - dStar + δ = 0 :=
      congrArg (fun z : SepSpace n ↦ z.ofLp.2.ofLp.2) heq.symm
    have hfeas : IsQuadCVaRSDPFeasible P q r β Ns.toMatrix := by
      refine ⟨ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp h1 ▸ hZ₀), ?_⟩
      have hp := ProperCone.mem_psdCone_iff.mp (sub_eq_zero.mp h2 ▸ hZ₁)
      rwa [map_sub, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hp
    have hd_le : dStar ≤ inner ℝ Ωs Ns := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact csInf_le hBdd ⟨Ns.toMatrix, hfeas, rfl⟩
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let M₀s : Matrix.SymmFrobenius Idx := v.ofLp.1
  let M₁s : Matrix.SymmFrobenius Idx := v.ofLp.2.ofLp.1
  let γ : ℝ := v.ofLp.2.ofLp.2
  have hv_eq : v = sepPack M₀s M₁s γ := rfl
  have hsep : ∀ (Ns Z₀ Z₁ : Matrix.SymmFrobenius Idx) (δ : ℝ), Z₀ ∈ K → Z₁ ∈ K → 0 < δ →
      0 ≤ inner ℝ M₀s (Z₀ - Ns) + inner ℝ M₁s (Z₁ - (Ns - Hs)) +
        γ * (inner ℝ Ωs Ns - dStar + δ) := fun Ns Z₀ Z₁ δ hZ₀ hZ₁ hδ ↦ by
    have h := hvW _ ⟨Ns, Z₀, Z₁, δ, hZ₀, hZ₁, hδ, rfl⟩
    rwa [hv_eq, inner_sepPack] at h
  have hγ_nn : 0 ≤ γ := by
    by_contra! hγ_neg
    let B : ℝ := inner ℝ M₁s Hs - γ * dStar
    let δ : ℝ := (|B| + 1) / (-γ)
    have hle := hsep 0 0 0 δ K.zero_mem K.zero_mem (div_pos (by positivity) (by linarith))
    simp only [sub_zero, zero_sub, neg_neg, inner_zero_right, zero_add] at hle
    have hcancel : γ * δ = -(|B| + 1) := by have := hγ_neg.ne; dsimp [δ]; field_simp
    have hexp : γ * (-dStar + δ) = -γ * dStar + γ * δ := by ring
    rw [hexp, hcancel] at hle
    linarith [le_abs_self B]
  have hM₀_K : M₀s ∈ K := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    by_contra! hneg
    let C₀ : ℝ := inner ℝ M₁s Hs + γ * (1 - dStar)
    let t : ℝ := (|C₀| + 1) / (-inner ℝ M₀s B)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have hle := hsep 0 (t • B) 0 1 (K.smul_mem hB ht.le) K.zero_mem zero_lt_one
    simp only [sub_zero, zero_sub, neg_neg, inner_zero_right, inner_smul_right] at hle
    have hcancel : t * inner ℝ M₀s B = -(|C₀| + 1) := by have := hneg.ne; dsimp [t]; field_simp
    have hexp : γ * (-dStar + 1) = γ * (1 - dStar) := by ring
    rw [hexp, hcancel] at hle
    linarith [le_abs_self C₀]
  have hM₁_K : M₁s ∈ K := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    by_contra! hneg
    let C₀ : ℝ := inner ℝ M₁s Hs + γ * (1 - dStar)
    let t : ℝ := (|C₀| + 1) / (-inner ℝ M₁s B)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have hle := hsep 0 0 (t • B) 1 K.zero_mem (K.smul_mem hB ht.le) zero_lt_one
    rw [sub_zero, inner_zero_right, zero_add, zero_sub, sub_neg_eq_add, inner_add_right,
      inner_smul_right, inner_zero_right, zero_sub] at hle
    have hcancel : t * inner ℝ M₁s B = -(|C₀| + 1) := by have := hneg.ne; dsimp [t]; field_simp
    have hexp : γ * (-dStar + 1) = γ * (1 - dStar) := by ring
    rw [hexp, hcancel] at hle
    linarith [le_abs_self C₀]
  have hSum_γ : M₀s + M₁s = γ • Ωs := by
    let D : Matrix.SymmFrobenius Idx := γ • Ωs - (M₀s + M₁s)
    suffices hD0 : D = 0 by exact (sub_eq_zero.mp hD0).symm
    by_contra hD_ne
    have hDn : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD_ne)
    let C₀ : ℝ := inner ℝ M₁s Hs + γ * (1 - dStar)
    let t : ℝ := (|C₀| + 1) / ‖D‖ ^ 2
    have hle := hsep ((-t) • D) 0 0 1 K.zero_mem K.zero_mem zero_lt_one
    have halg : inner ℝ M₀s (0 - (-t) • D) + inner ℝ M₁s (0 - ((-t) • D - Hs)) +
        γ * (inner ℝ Ωs ((-t) • D) - dStar + 1) = C₀ + (-t) * inner ℝ D D := by
      have hsub1 : (0 : Matrix.SymmFrobenius Idx) - (-t) • D = t • D := by module
      have hsub2 : (0 : Matrix.SymmFrobenius Idx) - ((-t) • D - Hs) = t • D + Hs := by module
      rw [hsub1, hsub2, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
      dsimp [D, C₀]
      rw [inner_sub_left, inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      ring
    rw [halg, real_inner_self_eq_norm_sq] at hle
    have hcancel : (-t) * ‖D‖ ^ 2 = -(|C₀| + 1) := by have := hDn.ne'; dsimp [t]; field_simp
    rw [hcancel] at hle
    linarith [le_abs_self C₀]
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nn fun h0 ↦ ?_
    have h0' : γ = 0 := h0.symm
    rw [h0', zero_smul] at hSum_γ
    have hM₁_eq : M₁s = -M₀s := eq_neg_of_add_eq_zero_right hSum_γ
    have hnn := ProperCone.inner_nonneg_of_mem_psdCone hM₀_K (hM₁_eq ▸ hM₁_K)
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hnn
    have hM₀_zero : M₀s = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    apply hv0
    rw [hv_eq, hM₀_zero, hM₁_eq, hM₀_zero, neg_zero, h0']
    rfl
  let Y₀ : Matrix.SymmFrobenius Idx := γ⁻¹ • M₀s
  let Y₁ : Matrix.SymmFrobenius Idx := γ⁻¹ • M₁s
  have hY₀_K : Y₀ ∈ K := K.smul_mem hM₀_K (inv_nonneg.mpr hγ_pos.le)
  have hY₁_K : Y₁ ∈ K := K.smul_mem hM₁_K (inv_nonneg.mpr hγ_pos.le)
  have hY_sum : Y₁.toMatrix + Y₀.toMatrix = Ωmat := by
    have hs : Y₁ + Y₀ = Ωs := by
      dsimp [Y₀, Y₁]; rw [add_comm, ← smul_add, hSum_γ, inv_smul_smul₀ hγ_pos.ne']
    have hm := congrArg Matrix.SymmFrobenius.toMatrix hs
    rwa [map_add, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hm
  have hd_le_tr : dStar ≤ (Hβ * Y₁.toMatrix).trace := by
    rw [show (Hβ * Y₁.toMatrix).trace = inner ℝ Y₁ Hs by
      rw [real_inner_comm, Matrix.SymmFrobenius.inner_eq_trace_mul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle := hsep 0 0 0 δ K.zero_mem K.zero_mem hδ
    simp only [sub_zero, zero_sub, neg_neg, inner_zero_right, zero_add] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγ_pos.le)
    have halg : γ⁻¹ * (inner ℝ M₁s Hs + γ * (-dStar + δ)) = inner ℝ Y₁ Hs - dStar + δ := by
      dsimp [Y₁]; rw [inner_smul_left]; simp only [conj_trivial]; field_simp [hγ_pos.ne']; ring
    rw [mul_zero, halg] at hmul
    linarith
  exact ⟨Y₀.toMatrix, Y₁.toMatrix, ProperCone.mem_psdCone_iff.mp hY₀_K,
    ProperCone.mem_psdCone_iff.mp hY₁_K, hY_sum, hd_le_tr⟩

private lemma posSemidef_sum_col_mul_col {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (a b : ι) :
    let _ := Classical.decEq ι
    (∑ k : ι, CFC.sqrt M a k * CFC.sqrt M b k) = M a b := by
  classical
  let R : Matrix ι ι ℝ := CFC.sqrt M
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
  calc ∑ k : ι, R a k * R b k
    _ = ∑ k : ι, R a k * R k b := Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm.apply k b]
    _ = (R * R) a b := (Matrix.mul_apply (M := R) (N := R) (i := a) (k := b)).symm
    _ = M a b := by rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]

private lemma memLp_finset_sum_smul_dirac {α : Type*} {n : ℕ}
    (s : Finset α) (c : α → ℝ≥0) (x : α → EuclideanSpace ℝ (Fin n)) :
    MemLp id 2 (∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact memLp_measure_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, memLp_add_measure]
    exact ⟨(memLp_dirac (by simp)).smul_measure ENNReal.coe_ne_top, ih⟩

private lemma integral_finset_sum_smul_dirac {α : Type*} {n : ℕ}
    (s : Finset α) (c : α → ℝ≥0) (x : α → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ ξ, f ξ ∂(∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i))) =
      ∑ i ∈ s, (c i : ℝ) * f (x i) := by
  rw [integral_finsetSum_measure
    (fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac]; rfl

private lemma isProbabilityMeasure_finset_sum_smul_dirac {α : Type*} {n : ℕ}
    {s : Finset α} {c : α → ℝ≥0} (x : α → EuclideanSpace ℝ (Fin n))
    (hsum : (∑ i ∈ s, (c i : ℝ)) = 1) :
    IsProbabilityMeasure (∑ i ∈ s, ((c i : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x i)) := by
  refine ⟨?_⟩
  rw [sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  have hnn : (∑ i ∈ s, c i) = 1 := by ext; rw [NNReal.coe_sum, NNReal.coe_one]; exact hsum
  exact_mod_cast hnn

/-- **Zymler–Kuhn–Rustem Strong Moment–SDP Duality**: for every positive-semidefinite covariance
matrix `S`, mean vector `μ`, symmetric quadratic matrix `P`, linear vector `q`, constant `r`, and
threshold `β`, the worst-case expected excess loss over `ChanceConstrained.meanCovAmbiguitySet μ S`
equals the optimal value of the semidefinite program over `IsQuadCVaRSDPFeasible P q r β`. -/
theorem sSup_integral_max_quadLoss_eq_sInf_sdp {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    sSup ((fun prob ↦ ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet μ S) =
    sInf {val : ℝ | ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      IsQuadCVaRSDPFeasible P q r β N ∧ (secondMomentMatrix μ S * N).trace = val} := by
  classical
  let primalSet : Set ℝ :=
    (fun prob ↦ ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet μ S
  let dualSet : Set ℝ :=
    {val : ℝ | ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      IsQuadCVaRSDPFeasible P q r β N ∧ (secondMomentMatrix μ S * N).trace = val}
  have hPrimal_ne : primalSet.Nonempty :=
    ((ChanceConstrained.nonempty_meanCovAmbiguitySet_iff (m := μ) (S := S)).mpr hS).image _
  have hPrimal_bdd : BddAbove primalSet := bddAbove_integral_max_quadLoss μ S hP q r β
  have hDual_ne : dualSet.Nonempty :=
    let ⟨N, hN⟩ := exists_isQuadCVaRSDPFeasible hP q r β
    ⟨(secondMomentMatrix μ S * N).trace, N, hN, rfl⟩
  refine le_antisymm (csSup_le hPrimal_ne fun _ ⟨prob, hprob, hval⟩ ↦ hval ▸
    le_csInf hDual_ne fun _ ⟨N, hN, htr⟩ ↦ htr ▸
      integral_max_quadLoss_le_trace_of_sdpFeasible hprob hN) ?_
  obtain ⟨M₀, M₁, hM₀, hM₁, hSum, hd_le⟩ := exists_dual_psd_decomp μ hS hP q r β
  change sInf dualSet ≤ sSup primalSet
  let Idx := Fin n ⊕ Unit
  let BIdx := Bool × Idx
  let Hβ : Matrix Idx Idx ℝ := Matrix.homogQuadMatrix P q.ofLp (r - β)
  let w : BIdx → Idx → ℝ := fun idx a ↦
    if idx.1 then CFC.sqrt M₀ a idx.2 else CFC.sqrt M₁ a idx.2
  have hw_M₀ : ∀ a b : Idx, (∑ k : Idx, w (true, k) a * w (true, k) b) = M₀ a b := fun a b ↦ by
    dsimp [w]; convert posSemidef_sum_col_mul_col hM₀ a b
  have hw_M₁ : ∀ a b : Idx, (∑ k : Idx, w (false, k) a * w (false, k) b) = M₁ a b := fun a b ↦ by
    dsimp [w]; convert posSemidef_sum_col_mul_col hM₁ a b
  have hw_sum : ∀ a b : Idx,
      (∑ idx : BIdx, w idx a * w idx b) = secondMomentMatrix μ S a b := fun a b ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hw_M₀ a b, hw_M₁ a b, add_comm]
    exact congrFun (congrFun hSum a) b
  have htr_M₁ : (Hβ * M₁).trace =
      ∑ idx : BIdx, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Finset.sum_const_zero, Bool.false_eq_true, ite_false, zero_add]
    calc (Hβ * M₁).trace
      _ = ∑ a : Idx, ∑ b : Idx, Hβ a b * M₁ b a := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = ∑ a : Idx, ∑ b : Idx, Hβ a b * (∑ k : Idx, w (false, k) b * w (false, k) a) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [← hw_M₁ b a]
      _ = ∑ a : Idx, ∑ b : Idx, ∑ k : Idx, w (false, k) a * (Hβ a b * w (false, k) b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ b : Idx, ∑ k : Idx, ∑ a : Idx, w (false, k) a * (Hβ a b * w (false, k) b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ k : Idx, ∑ b : Idx, ∑ a : Idx, w (false, k) a * (Hβ a b * w (false, k) b) :=
          Finset.sum_comm
      _ = ∑ k : Idx, w (false, k) ⬝ᵥ (Hβ *ᵥ w (false, k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  let t : BIdx → ℝ := fun idx ↦ w idx (.inr ())
  let v : BIdx → EuclideanSpace ℝ (Fin n) := fun idx ↦ WithLp.toLp 2 fun i ↦ w idx (.inl i)
  let ξAct : BIdx → EuclideanSpace ℝ (Fin n) := fun idx ↦ (t idx)⁻¹ • v idx
  let Active : Finset BIdx := Finset.univ.filter fun idx ↦ t idx ≠ 0
  let Recess : Finset BIdx := Finset.univ.filter fun idx ↦ t idx = 0
  have hpart_sum : ∀ f : BIdx → ℝ,
      (∑ idx ∈ Active, f idx) + (∑ idx ∈ Recess, f idx) = ∑ idx : BIdx, f idx := fun f ↦ by
    simpa [Active, Recess] using
      Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun idx : BIdx ↦ t idx ≠ 0) f
  have ht_sum_act : (∑ idx ∈ Active, t idx ^ 2) = 1 := by
    have htot : (∑ idx : BIdx, t idx ^ 2) = 1 := by
      simpa only [t, sq, secondMomentMatrix_inr_inr] using hw_sum (.inr ()) (.inr ())
    have hrec0 : (∑ idx ∈ Recess, t idx ^ 2) = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]; norm_num
    linarith [hpart_sum fun idx ↦ t idx ^ 2]
  have hAct_ne : Active.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at ht_sum_act
    norm_num at ht_sum_act
  have hact_homog : ∀ {idx : BIdx}, idx ∈ Active → ∀ a : Idx,
      t idx * homogVec (ξAct idx) a = w idx a := by
    intro idx hidx a
    have ht_ne : t idx ≠ 0 := (Finset.mem_filter.mp hidx).2
    rcases a with i | ⟨⟩
    · simp only [ξAct, homogVec_inl, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, v]
      exact mul_inv_cancel_left₀ ht_ne _
    · simp [t]
  have hact_prod : ∀ {idx : BIdx}, idx ∈ Active → ∀ a b : Idx,
      t idx ^ 2 * (homogVec (ξAct idx) a * homogVec (ξAct idx) b) = w idx a * w idx b := by
    intro idx hidx a b
    calc t idx ^ 2 * (homogVec (ξAct idx) a * homogVec (ξAct idx) b)
      _ = (t idx * homogVec (ξAct idx) a) * (t idx * homogVec (ξAct idx) b) := by ring
      _ = w idx a * w idx b := by rw [hact_homog hidx a, hact_homog hidx b]
  have hact_quad : ∀ {idx : BIdx}, idx ∈ Active →
      t idx ^ 2 * (quadLoss P q r (ξAct idx) - β) = w idx ⬝ᵥ (Hβ *ᵥ w idx) := by
    intro idx hidx
    rw [quadLoss_sub_eq_homogQuadMatrix]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    calc t idx ^ 2 * (homogVec (ξAct idx) a * (Hβ a b * homogVec (ξAct idx) b))
      _ = Hβ a b * (t idx ^ 2 * (homogVec (ξAct idx) a * homogVec (ξAct idx) b)) := by ring
      _ = w idx a * (Hβ a b * w idx b) := by rw [hact_prod hidx a b]; ring
  by_cases hRec : Recess.Nonempty
  · obtain ⟨idx₀, hidx₀⟩ := hAct_ne
    let p₀ : ℝ := t idx₀ ^ 2
    have hp₀_pos : 0 < p₀ := sq_pos_of_ne_zero (Finset.mem_filter.mp hidx₀).2
    let ξ₀ : EuclideanSpace ℝ (Fin n) := ξAct idx₀
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ quadLoss P q r ξ - β
    let m : ℕ := Recess.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hRec.card_pos
    refine le_trans hd_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let η : ℝ := min (p₀ / 2) (ε / (2 * (|g ξ₀| + 1)))
    have hη_pos : 0 < η := lt_min (by positivity) (div_pos hε (by positivity))
    have hη_lt_p₀ : η < p₀ := (min_le_left _ _).trans_lt (by linarith)
    let α : ℝ := √((m : ℝ) / η)
    have hα_sq : α ^ 2 = (m : ℝ) / η := Real.sq_sqrt (div_nonneg hm_pos.le hη_pos.le)
    let wtRec : ℝ := η / (2 * (m : ℝ))
    have hwt_nn : 0 ≤ wtRec := div_nonneg hη_pos.le (by positivity)
    have hwt_sum : (m : ℝ) * (2 * wtRec) = η := by dsimp [wtRec]; field_simp [hm_pos.ne']
    have hwt_α : 2 * wtRec * α ^ 2 = 1 := by
      rw [hα_sq]; dsimp [wtRec]; field_simp [hm_pos.ne', hη_pos.ne']
    let Atom := BIdx ⊕ (BIdx × Bool)
    let SAtom : Finset Atom := Active.disjSum (Recess ×ˢ (Finset.univ : Finset Bool))
    let cAtom : Atom → ℝ≥0 := fun
      | .inl idx => Real.toNNReal (if idx = idx₀ then p₀ - η else t idx ^ 2)
      | .inr _ => Real.toNNReal wtRec
    let xAtom : Atom → EuclideanSpace ℝ (Fin n) := fun
      | .inl idx => ξAct idx
      | .inr (idx, b) => if b then ξ₀ + α • v idx else ξ₀ - α • v idx
    have hcAtom_inl : ∀ {idx : BIdx}, idx ∈ Active →
        (cAtom (.inl idx) : ℝ) = if idx = idx₀ then p₀ - η else t idx ^ 2 := by
      intro idx _
      refine Real.coe_toNNReal (if idx = idx₀ then p₀ - η else t idx ^ 2) ?_
      split_ifs
      · linarith
      · exact sq_nonneg _
    have hcAtom_inr : ∀ p : BIdx × Bool, (cAtom (.inr p) : ℝ) = wtRec := fun _ ↦
      Real.coe_toNNReal _ hwt_nn
    let prob_η : Measure (EuclideanSpace ℝ (Fin n)) :=
      ∑ a ∈ SAtom, ((cAtom a : ℝ≥0) : ℝ≥0∞) • Measure.dirac (xAtom a)
    have hsum_eval : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        (∑ a ∈ SAtom, (cAtom a : ℝ) * f (xAtom a)) =
          (∑ idx ∈ Active, t idx ^ 2 * f (ξAct idx)) - η * f ξ₀ +
            ∑ idx ∈ Recess, wtRec * (f (ξ₀ + α • v idx) + f (ξ₀ - α • v idx)) := fun f ↦ by
      rw [Finset.sum_disjSum]
      have hact_part :
          (∑ idx ∈ Active, (cAtom (.inl idx) : ℝ) * f (xAtom (.inl idx))) =
            (∑ idx ∈ Active, t idx ^ 2 * f (ξAct idx)) - η * f ξ₀ := by
        rw [← Finset.add_sum_erase Active _ hidx₀,
          ← Finset.add_sum_erase Active (fun idx ↦ t idx ^ 2 * f (ξAct idx)) hidx₀]
        have h0 : (cAtom (.inl idx₀) : ℝ) * f (xAtom (.inl idx₀)) = p₀ * f ξ₀ - η * f ξ₀ := by
          rw [hcAtom_inl hidx₀]; simp only [↓reduceIte]; dsimp [xAtom, ξ₀]; ring
        have hrest : (∑ idx ∈ Active.erase idx₀, (cAtom (.inl idx) : ℝ) * f (xAtom (.inl idx))) =
            ∑ idx ∈ Active.erase idx₀, t idx ^ 2 * f (ξAct idx) :=
          Finset.sum_congr rfl fun idx hmem ↦ by
            have hne : idx ≠ idx₀ := (Finset.mem_erase.mp hmem).1
            rw [hcAtom_inl (Finset.mem_erase.mp hmem).2]; simp only [hne, ↓reduceIte]; rfl
        rw [h0, hrest]; dsimp [p₀, ξ₀]; ring
      have hrec_part :
          (∑ p ∈ Recess ×ˢ (Finset.univ : Finset Bool),
            (cAtom (.inr p) : ℝ) * f (xAtom (.inr p))) =
            ∑ idx ∈ Recess, wtRec * (f (ξ₀ + α • v idx) + f (ξ₀ - α • v idx)) := by
        simp_rw [hcAtom_inr]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Fintype.sum_bool]
        change wtRec * f (ξ₀ + α • v idx) + wtRec * f (ξ₀ - α • v idx) = _
        ring
      rw [hact_part, hrec_part]
    have hprob_wt : (∑ a ∈ SAtom, (cAtom a : ℝ)) = 1 := by
      have h1 := hsum_eval fun _ ↦ 1
      simp only [mul_one] at h1
      have hrec_one : (∑ _idx ∈ Recess, wtRec * ((1 : ℝ) + 1)) = η := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp [m] at hwt_sum; linarith
      rw [h1, ht_sum_act, hrec_one]; ring
    have hprob_mem : prob_η ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
      rw [mem_meanCovAmbiguitySet_iff_secondMomentMatrix]
      refine ⟨isProbabilityMeasure_finset_sum_smul_dirac xAtom hprob_wt,
        memLp_finset_sum_smul_dirac SAtom cAtom xAtom, fun a b ↦ ?_⟩
      rw [integral_finset_sum_smul_dirac,
        hsum_eval (fun ξ ↦ homogVec ξ a * homogVec ξ b),
        Finset.sum_congr rfl fun idx hidx ↦ hact_prod hidx a b]
      have hshift_homog : ∀ (idx : BIdx) (s : ℝ) (c : Idx), idx ∈ Recess →
          homogVec (ξ₀ + s • v idx) c = homogVec ξ₀ c + s * w idx c := by
        intro idx s c hidx
        have ht0 : w idx (.inr ()) = 0 := (Finset.mem_filter.mp hidx).2
        rcases c with i | ⟨⟩ <;> simp [v, ht0]
      have hrec_pair : ∀ {idx : BIdx}, idx ∈ Recess →
          wtRec * (homogVec (ξ₀ + α • v idx) a * homogVec (ξ₀ + α • v idx) b +
            homogVec (ξ₀ - α • v idx) a * homogVec (ξ₀ - α • v idx) b) =
            2 * wtRec * (homogVec ξ₀ a * homogVec ξ₀ b) + w idx a * w idx b := by
        intro idx hidx
        have hminus : ξ₀ - α • v idx = ξ₀ + (-α) • v idx := by rw [sub_eq_add_neg, neg_smul]
        rw [hminus, hshift_homog idx α a hidx, hshift_homog idx α b hidx,
          hshift_homog idx (-α) a hidx, hshift_homog idx (-α) b hidx]
        calc wtRec * ((homogVec ξ₀ a + α * w idx a) * (homogVec ξ₀ b + α * w idx b) +
              (homogVec ξ₀ a + -α * w idx a) * (homogVec ξ₀ b + -α * w idx b))
          _ = 2 * wtRec * (homogVec ξ₀ a * homogVec ξ₀ b) +
                (2 * wtRec * α ^ 2) * (w idx a * w idx b) := by ring
          _ = 2 * wtRec * (homogVec ξ₀ a * homogVec ξ₀ b) + w idx a * w idx b := by
                rw [hwt_α, one_mul]
      have hrec_ab :
          (∑ idx ∈ Recess, wtRec * (homogVec (ξ₀ + α • v idx) a * homogVec (ξ₀ + α • v idx) b +
            homogVec (ξ₀ - α • v idx) a * homogVec (ξ₀ - α • v idx) b)) =
            η * (homogVec ξ₀ a * homogVec ξ₀ b) + ∑ idx ∈ Recess, w idx a * w idx b := by
        rw [Finset.sum_congr rfl fun idx hidx ↦ hrec_pair hidx, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        dsimp [m] at hwt_sum; rw [hwt_sum]
      rw [hrec_ab]
      linarith [hpart_sum fun idx ↦ w idx a * w idx b, hw_sum a b]
    have hint_val : (Hβ * M₁).trace - 2 * η * |g ξ₀| ≤ ∫ ξ, max (g ξ) 0 ∂prob_η := by
      rw [integral_finset_sum_smul_dirac, hsum_eval (fun ξ ↦ max (g ξ) 0)]
      have hact_lb : (∑ idx ∈ Active, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)) ≤
          ∑ idx ∈ Active, t idx ^ 2 * max (g (ξAct idx)) 0 := by
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        by_cases hb : idx.1
        · simp only [hb, ↓reduceIte]; exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, ← hact_quad hidx]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      have hrec_quad_pair : ∀ {idx : BIdx}, idx ∈ Recess →
          wtRec * (g (ξ₀ + α • v idx) + g (ξ₀ - α • v idx)) =
            2 * wtRec * g ξ₀ + w idx ⬝ᵥ (Hβ *ᵥ w idx) := by
        intro idx hidx
        have ht0 : w idx (.inr ()) = 0 := (Finset.mem_filter.mp hidx).2
        have hw_eq : w idx = ((v idx).ofLp ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) := by
          ext (i | ⟨⟩)
          · rfl
          · exact ht0
        have hw_Hβ : w idx ⬝ᵥ (Hβ *ᵥ w idx) = (v idx).ofLp ⬝ᵥ (P *ᵥ (v idx).ofLp) := by
          conv_lhs => rw [hw_eq]
          rw [Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]; ring
        have hminus : (ξ₀ - α • v idx).ofLp = ξ₀.ofLp + (-α) • (v idx).ofLp := by
          ext i; simp [sub_eq_add_neg]
        have hg_eq : ∀ ξ : EuclideanSpace ℝ (Fin n),
            g ξ = Matrix.inhomogQuad P q.ofLp (r - β) ξ.ofLp := fun ξ ↦ by
          change quadLoss P q r ξ - β = _
          rw [quadLoss_eq_inhomogQuad, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply]; ring
        rw [hg_eq (ξ₀ + α • v idx), hg_eq (ξ₀ - α • v idx), hg_eq ξ₀,
          show (ξ₀ + α • v idx).ofLp = ξ₀.ofLp + α • (v idx).ofLp from rfl, hminus,
          Matrix.inhomogQuad_add_smul hP q.ofLp (r - β) ξ₀.ofLp (v idx).ofLp α,
          Matrix.inhomogQuad_add_smul hP q.ofLp (r - β) ξ₀.ofLp (v idx).ofLp (-α), hw_Hβ]
        calc wtRec * (((v idx).ofLp ⬝ᵥ (P *ᵥ (v idx).ofLp) * α ^ 2 +
                2 * ((v idx).ofLp ⬝ᵥ (P *ᵥ ξ₀.ofLp) + q.ofLp ⬝ᵥ (v idx).ofLp) * α +
                Matrix.inhomogQuad P q.ofLp (r - β) ξ₀.ofLp) +
              ((v idx).ofLp ⬝ᵥ (P *ᵥ (v idx).ofLp) * (-α) ^ 2 +
                2 * ((v idx).ofLp ⬝ᵥ (P *ᵥ ξ₀.ofLp) + q.ofLp ⬝ᵥ (v idx).ofLp) * (-α) +
                Matrix.inhomogQuad P q.ofLp (r - β) ξ₀.ofLp))
          _ = 2 * wtRec * Matrix.inhomogQuad P q.ofLp (r - β) ξ₀.ofLp +
                (2 * wtRec * α ^ 2) * ((v idx).ofLp ⬝ᵥ (P *ᵥ (v idx).ofLp)) := by ring
          _ = 2 * wtRec * Matrix.inhomogQuad P q.ofLp (r - β) ξ₀.ofLp +
                (v idx).ofLp ⬝ᵥ (P *ᵥ (v idx).ofLp) := by rw [hwt_α, one_mul]
      have hrec_lb : ∀ {idx : BIdx}, idx ∈ Recess →
          (if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)) ≤
            wtRec * (max (g (ξ₀ + α • v idx)) 0 + max (g (ξ₀ - α • v idx)) 0) +
              2 * wtRec * |g ξ₀| := by
        intro idx hidx
        by_cases hb : idx.1
        · simp only [hb, ↓reduceIte]
          have hnn1 := mul_nonneg hwt_nn
            (add_nonneg (le_max_right (g (ξ₀ + α • v idx)) 0) (le_max_right (g (ξ₀ - α • v idx)) 0))
          nlinarith [abs_nonneg (g ξ₀)]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add (le_max_left (g (ξ₀ + α • v idx)) 0) (le_max_left (g (ξ₀ - α • v idx)) 0))
            hwt_nn
          rw [hrec_quad_pair hidx] at hmul
          nlinarith [neg_abs_le (g ξ₀)]
      have hrec_sum_lb :
          (∑ idx ∈ Recess, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)) ≤
            (∑ idx ∈ Recess,
              wtRec * (max (g (ξ₀ + α • v idx)) 0 + max (g (ξ₀ - α • v idx)) 0)) +
              η * |g ξ₀| := by
        calc (∑ idx ∈ Recess, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx))
          _ ≤ ∑ idx ∈ Recess,
                (wtRec * (max (g (ξ₀ + α • v idx)) 0 + max (g (ξ₀ - α • v idx)) 0) +
                  2 * wtRec * |g ξ₀|) := Finset.sum_le_sum fun _ hidx ↦ hrec_lb hidx
          _ = (∑ idx ∈ Recess,
                wtRec * (max (g (ξ₀ + α • v idx)) 0 + max (g (ξ₀ - α • v idx)) 0)) +
                η * |g ξ₀| := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
              dsimp [m] at hwt_sum; rw [hwt_sum]
      have hmax_le_abs : max (g ξ₀) 0 ≤ |g ξ₀| := max_le (le_abs_self _) (abs_nonneg _)
      have htr_split : (Hβ * M₁).trace =
          (∑ idx ∈ Active, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)) +
            (∑ idx ∈ Recess, if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)) := by
        rw [htr_M₁, ← hpart_sum]
      nlinarith
    have hle_sup : (∫ ξ, max (g ξ) 0 ∂prob_η) ≤ sSup primalSet :=
      le_csSup hPrimal_bdd ⟨prob_η, hprob_mem, rfl⟩
    have hη_err2 : 2 * η * |g ξ₀| ≤ ε := by
      have hle2 : η * (2 * (|g ξ₀| + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [abs_nonneg (g ξ₀)]
    change (Hβ * M₁).trace ≤ sSup primalSet + ε
    linarith
  · have hRec_empty : Recess = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRec
    let cAct : BIdx → ℝ≥0 := fun idx ↦ Real.toNNReal (t idx ^ 2)
    have hcAct : ∀ idx : BIdx, (cAct idx : ℝ) = t idx ^ 2 := fun _ ↦
      Real.coe_toNNReal _ (sq_nonneg _)
    let prob₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
      ∑ idx ∈ Active, ((cAct idx : ℝ≥0) : ℝ≥0∞) • Measure.dirac (ξAct idx)
    have hprob₀_wt : (∑ idx ∈ Active, (cAct idx : ℝ)) = 1 := by simp_rw [hcAct]; exact ht_sum_act
    have hprob₀_mem : prob₀ ∈ ChanceConstrained.meanCovAmbiguitySet μ S := by
      rw [mem_meanCovAmbiguitySet_iff_secondMomentMatrix]
      refine ⟨isProbabilityMeasure_finset_sum_smul_dirac ξAct hprob₀_wt,
        memLp_finset_sum_smul_dirac Active cAct ξAct, fun a b ↦ ?_⟩
      rw [integral_finset_sum_smul_dirac]
      simp_rw [hcAct]
      rw [Finset.sum_congr rfl fun idx hidx ↦ hact_prod hidx a b]
      have htot := hpart_sum fun idx ↦ w idx a * w idx b
      rw [hRec_empty, Finset.sum_empty, add_zero] at htot
      rw [htot, hw_sum a b]
    have hint₀ : (Hβ * M₁).trace ≤ ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob₀ := by
      rw [integral_finset_sum_smul_dirac]
      simp_rw [hcAct]
      have htot := hpart_sum fun idx ↦ if idx.1 then 0 else w idx ⬝ᵥ (Hβ *ᵥ w idx)
      rw [hRec_empty, Finset.sum_empty, add_zero] at htot
      rw [htr_M₁, ← htot]
      refine Finset.sum_le_sum fun idx hidx ↦ ?_
      by_cases hb : idx.1
      · simp only [hb, ↓reduceIte]; exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ← hact_quad hidx]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
    exact hd_le.trans (hint₀.trans (le_csSup hPrimal_bdd ⟨prob₀, hprob₀_mem, rfl⟩))

end MomentSDPDuality

/-! ### Sign conjugation for zero-mean quadratic forms -/

section SignConjugation

/-- Block-diagonal sign-flip matrix `diag(I_n, -1)` on `Fin n ⊕ Unit`. -/
def signFlipDiag (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ -1)

/-- Definitional block formula for `signFlipDiag`. -/
theorem signFlipDiag_def (n : ℕ) :
    signFlipDiag n = Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ -1) := rfl

/-- `signFlipDiag n` is symmetric. -/
theorem isSymm_signFlipDiag (n : ℕ) : (signFlipDiag n).IsSymm := by
  ext (i | u) (j | v) <;> simp [signFlipDiag, Matrix.one_apply, eq_comm]

/-- Transpose of `signFlipDiag n` equals `signFlipDiag n`. -/
@[simp, grind =]
theorem transpose_signFlipDiag (n : ℕ) : (signFlipDiag n)ᵀ = signFlipDiag n :=
  isSymm_signFlipDiag n

/-- `signFlipDiag n` is involutive: `signFlipDiag n * signFlipDiag n = 1`. -/
@[simp, grind =]
theorem signFlipDiag_mul_self (n : ℕ) : signFlipDiag n * signFlipDiag n = 1 := by
  have h1 : (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) *
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) = 1 := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
  rw [signFlipDiag_def, Matrix.fromBlocks_multiply]
  simp only [mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, h1]
  exact Matrix.fromBlocks_one

/-- Conjugating `secondMomentMatrix 0 S` by `signFlipDiag n` leaves it invariant. -/
@[simp, grind =]
theorem signFlipDiag_mul_secondMomentMatrix_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    signFlipDiag n * secondMomentMatrix 0 S * signFlipDiag n = secondMomentMatrix 0 S := by
  have h1 : (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) *
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (1 : ℝ)) *
      (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (-1 : ℝ)) =
      Matrix.of fun (_ : Unit) (_ : Unit) ↦ (1 : ℝ) := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
  rw [secondMomentMatrix_zero_mean, signFlipDiag_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [h1]

private lemma signFlipDiag_conj_homogQuadMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    signFlipDiag n * Matrix.homogQuadMatrix P q.ofLp c * signFlipDiag n =
      Matrix.homogQuadMatrix P (-q).ofLp c := by
  rw [signFlipDiag_def, Matrix.homogQuadMatrix_def, Matrix.homogQuadMatrix_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1; · simp
  · ext i ⟨⟩; simp [Matrix.mul_apply]
  · ext ⟨⟩ j; simp [Matrix.mul_apply]
  · ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]

private lemma posSemidef_signFlipDiag_conj {n : ℕ}
    {M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hM : M.PosSemidef) :
    (signFlipDiag n * M * signFlipDiag n).PosSemidef := by
  have hconj : (signFlipDiag n)ᴴ = signFlipDiag n := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_signFlipDiag]
  simpa only [Matrix.mul_assoc, hconj] using hM.conjTranspose_mul_mul_same (signFlipDiag n)

private lemma signFlipDiag_conj_invol {n : ℕ}
    (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    signFlipDiag n * (signFlipDiag n * A * signFlipDiag n) * signFlipDiag n = A := by
  calc signFlipDiag n * (signFlipDiag n * A * signFlipDiag n) * signFlipDiag n
    _ = (signFlipDiag n * signFlipDiag n) * A * (signFlipDiag n * signFlipDiag n) := by
        simp only [Matrix.mul_assoc]
    _ = A := by simp

/-- Sign-conjugation equivalence for `IsQuadCVaRSDPFeasible`: `N` is feasible for `(P, -q, r, β)`
if and only if `signFlipDiag n * N * signFlipDiag n` is feasible for `(P, q, r, β)`. -/
theorem isQuadCVaRSDPFeasible_neg_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ)
    (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    IsQuadCVaRSDPFeasible P (-q) r β N ↔
      IsQuadCVaRSDPFeasible P q r β (signFlipDiag n * N * signFlipDiag n) := by
  refine ⟨fun ⟨hN1, hN2⟩ ↦ ⟨posSemidef_signFlipDiag_conj hN1, ?_⟩, fun ⟨hN1, hN2⟩ ↦ ?_⟩
  · have hc := posSemidef_signFlipDiag_conj hN2
    rwa [Matrix.mul_sub, Matrix.sub_mul, signFlipDiag_conj_homogQuadMatrix, neg_neg] at hc
  · refine ⟨by simpa only [signFlipDiag_conj_invol N] using posSemidef_signFlipDiag_conj hN1, ?_⟩
    have hc := posSemidef_signFlipDiag_conj hN2
    rwa [Matrix.mul_sub, Matrix.sub_mul, signFlipDiag_conj_invol N,
      signFlipDiag_conj_homogQuadMatrix] at hc

/-- At zero mean `μ = 0`, negating the linear coefficient `q` in `quadLoss P q r` leaves the
worst-case expected excess over `ChanceConstrained.meanCovAmbiguitySet 0 S` unchanged. -/
theorem sSup_integral_max_quadLoss_neg_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r β : ℝ) :
    sSup ((fun prob ↦ ∫ ξ, max (quadLoss P (-q) r ξ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet 0 S) =
    sSup ((fun prob ↦ ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet 0 S) := by
  rw [sSup_integral_max_quadLoss_eq_sInf_sdp hS hP (-q) r β,
    sSup_integral_max_quadLoss_eq_sInf_sdp hS hP q r β]
  have htr_conj : ∀ A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
      (secondMomentMatrix 0 S * (signFlipDiag n * A * signFlipDiag n)).trace =
        (secondMomentMatrix 0 S * A).trace := fun A ↦ by
    calc (secondMomentMatrix 0 S * (signFlipDiag n * A * signFlipDiag n)).trace
      _ = (secondMomentMatrix 0 S * (signFlipDiag n * (A * signFlipDiag n))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (signFlipDiag n * (A * signFlipDiag n) * secondMomentMatrix 0 S).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((signFlipDiag n * A) * (signFlipDiag n * secondMomentMatrix 0 S)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((signFlipDiag n * secondMomentMatrix 0 S) * (signFlipDiag n * A)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((signFlipDiag n * secondMomentMatrix 0 S * signFlipDiag n) * A).trace := by
          simp only [Matrix.mul_assoc]
      _ = (secondMomentMatrix 0 S * A).trace := by rw [signFlipDiag_mul_secondMomentMatrix_zero]
  congr 1; ext val; refine ⟨?_, ?_⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨signFlipDiag n * N * signFlipDiag n,
      (isQuadCVaRSDPFeasible_neg_iff P q r β N).mp hN, htr_conj N⟩
  · rintro ⟨N, hN, rfl⟩
    let Nbar := signFlipDiag n * N * signFlipDiag n
    exact ⟨Nbar,
      (isQuadCVaRSDPFeasible_neg_iff P q r β Nbar).mpr ((signFlipDiag_conj_invol N).symm ▸ hN),
      (htr_conj Nbar).symm.trans (by rw [signFlipDiag_conj_invol N])⟩

end SignConjugation

/-! ### Exact directional excess expectation formula -/

section DirectionalExcess

private lemma integral_extremalMeanCovMeasure_real {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ ξ, f ξ ∂ChanceConstrained.extremalMeanCovMeasure m S w s) =
      ∑ ω : Bool × (Fin n → Bool),
        (ChanceConstrained.extremalAtomWeight (Fin n) s ω : ℝ) *
          f (ChanceConstrained.extremalLiftMap m S w s ω) := by
  rw [ChanceConstrained.extremalMeanCovMeasure_def]
  exact integral_finset_sum_smul_dirac Finset.univ _ _ f

private lemma sum_uniform_rademacher_fin (n : ℕ) :
    (∑ _η : Fin n → Bool, (2⁻¹ : ℝ) ^ Fintype.card (Fin n)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast; rw [← mul_pow]; norm_num

/-- **Attainment of the directional worst-case affine excess expectation**: for every
positive-semidefinite covariance matrix `S`, direction `q`, and threshold `β`, there exists a
distribution `prob ∈ ChanceConstrained.meanCovAmbiguitySet 0 S` attaining
`∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob = 2⁻¹ * (-β + √(‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2))`. -/
theorem exists_mem_meanCovAmbiguitySet_integral_max_inner_sub_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    ∃ prob ∈ ChanceConstrained.meanCovAmbiguitySet 0 S,
      (∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) =
        2⁻¹ * (-β + √(‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2)) := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  let u : EuclideanSpace ℝ (Fin n) := R.toEuclideanLin q
  let σ : ℝ := ‖u‖
  have hσ_nn : 0 ≤ σ := norm_nonneg u
  rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
  · obtain ⟨P₀, hP₀_mem⟩ :=
      (ChanceConstrained.nonempty_meanCovAmbiguitySet_iff (m := (0 : EuclideanSpace ℝ (Fin n)))
        (S := S)).mpr hS
    refine ⟨P₀, hP₀_mem, ?_⟩
    have hprob₀ : IsProbabilityMeasure P₀ :=
      (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₀_mem).1
    have hLp_q := ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet hP₀_mem q
    have hmean_q : (∫ ξ, ⟪q, ξ⟫ ∂P₀) = 0 := by
      simpa using ChanceConstrained.integral_inner_of_mem_meanCovAmbiguitySet hP₀_mem q
    have hvar_q : ProbabilityTheory.variance (fun ξ ↦ ⟪q, ξ⟫) P₀ = 0 := by
      rw [ChanceConstrained.variance_inner_eq_norm_sqrt_sq_of_mem_meanCovAmbiguitySet hP₀_mem q]
      change σ ^ 2 = 0; rw [← hσ0, sq, mul_zero]
    have hae_max : (fun ξ ↦ max (⟪q, ξ⟫ - β) 0) =ᵐ[P₀] fun _ ↦ max (-β) 0 := by
      filter_upwards [ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hLp_q hvar_q] with ξ hξ
      rw [hξ, hmean_q, zero_sub]
    change (∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂P₀) = 2⁻¹ * (-β + √(σ ^ 2 + β ^ 2))
    rw [integral_congr_ae hae_max, integral_const, probReal_univ, one_smul, ← hσ0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq_eq_abs]
    rw [max_zero_eq_half_add_abs (-β), abs_neg]
  · let rad : ℝ := √(σ ^ 2 + β ^ 2)
    have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by positivity)
    have hrad_sq : rad ^ 2 = σ ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    have hβ_abs_lt : |β| < rad := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg β) (by nlinarith [sq_pos_of_pos hσ_pos])
    have hβ_add_pos : 0 < β + rad := by linarith [neg_abs_le β]
    let s : ℝ := (β + rad) / σ
    have hs_pos : 0 < s := div_pos hβ_add_pos hσ_pos
    let w : EuclideanSpace ℝ (Fin n) := σ⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos), inv_mul_cancel₀ hσ_pos.ne']
    have hu_eq : u = σ • w := by rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
    let prob := ChanceConstrained.extremalMeanCovMeasure 0 S w s
    refine ⟨prob, ChanceConstrained.extremalMeanCovMeasure_mem_meanCovAmbiguitySet 0 hS hw_norm
      hs_pos, ?_⟩
    rw [integral_extremalMeanCovMeasure_real]
    have hproj : ∀ ω : Bool × (Fin n → Bool),
        ⟪q, ChanceConstrained.extremalLiftMap 0 S w s ω⟫ =
          σ * ChanceConstrained.extremalTwoPointVal s ω.1 := fun ω ↦ by
      rw [ChanceConstrained.extremalLiftMap_def, zero_add]
      have hadj : ⟪q, R.toEuclideanLin (ChanceConstrained.extremalLiftStdVec w s ω)⟫ =
          ⟪u, ChanceConstrained.extremalLiftStdVec w s ω⟫ := by
        rw [← LinearMap.adjoint_inner_left R.toEuclideanLin _ q,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq]
      rw [hadj, hu_eq, inner_smul_left, ChanceConstrained.inner_extremalLiftStdVec hw_norm s ω]
      simp
    have hwt_coe : ∀ ω : Bool × (Fin n → Bool),
        (ChanceConstrained.extremalAtomWeight (Fin n) s ω : ℝ) =
          (if ω.1 then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
            (2⁻¹ : ℝ) ^ Fintype.card (Fin n) := fun ω ↦ by
      rw [ChanceConstrained.extremalAtomWeight_def, NNReal.coe_mul,
        Real.coe_toNNReal _ (by split_ifs <;> positivity), NNReal.coe_pow]
      norm_num
    simp_rw [hproj, hwt_coe]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Bool,
        (∑ _η : Fin n → Bool,
          ((if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
            (2⁻¹ : ℝ) ^ Fintype.card (Fin n)) *
              max (σ * ChanceConstrained.extremalTwoPointVal s a - β) 0) =
          (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
            max (σ * ChanceConstrained.extremalTwoPointVal s a - β) 0 := fun a ↦ by
      calc (∑ _η : Fin n → Bool,
            ((if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
              (2⁻¹ : ℝ) ^ Fintype.card (Fin n)) *
                max (σ * ChanceConstrained.extremalTwoPointVal s a - β) 0)
        _ = ((if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
              max (σ * ChanceConstrained.extremalTwoPointVal s a - β) 0) *
              ∑ _η : Fin n → Bool, (2⁻¹ : ℝ) ^ Fintype.card (Fin n) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (if a then (1 + s ^ 2)⁻¹ else s ^ 2 / (1 + s ^ 2)) *
              max (σ * ChanceConstrained.extremalTwoPointVal s a - β) 0 := by
            rw [sum_uniform_rademacher_fin, mul_one]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false,
      ChanceConstrained.extremalTwoPointVal_true, ChanceConstrained.extremalTwoPointVal_false]
    have htrue_val : σ * s - β = rad := by
      dsimp [s]; rw [mul_div_cancel₀ _ hσ_pos.ne']; ring
    have hprod : (β + rad) * (-β + rad) = σ ^ 2 := by
      calc (β + rad) * (-β + rad) = rad ^ 2 - β ^ 2 := by ring
        _ = σ ^ 2 := by linarith [hrad_sq]
    have hfalse_val : σ * -s⁻¹ - β ≤ 0 := by
      have hsinv : σ * -s⁻¹ - β = -rad := by
        dsimp [s]; have := hβ_add_pos.ne'; field_simp [hσ_pos.ne']; linarith [hprod]
      linarith
    rw [htrue_val, max_eq_left hrad_pos.le, max_eq_right hfalse_val, mul_zero, add_zero]
    have hden : 1 + s ^ 2 = 2 * rad * (β + rad) / σ ^ 2 := by
      have hnum : σ ^ 2 + (β + rad) ^ 2 = 2 * rad * (β + rad) := by
        linarith [hrad_sq]
      dsimp [s]
      rw [div_pow, one_add_div (pow_ne_zero 2 hσ_pos.ne'), hnum]
    change (1 + s ^ 2)⁻¹ * rad = 2⁻¹ * (-β + rad)
    rw [hden]
    have hbne : β + rad ≠ 0 := hβ_add_pos.ne'
    have hrne : rad ≠ 0 := hrad_pos.ne'
    field_simp [hσ_pos.ne', hbne, hrne]
    linarith [hprod]

/-- **Exact 1D / directional excess expectation formula**: for every positive-semidefinite
covariance matrix `S`, direction `q : EuclideanSpace ℝ (Fin n)`, and threshold `β : ℝ`,
`sup_{prob ∈ 𝒫(0, S)} ∫ max(⟪q, ξ⟫ - β, 0) dprob = (1/2) (-β + √(‖S^{1/2} q‖² + β²))`. -/
theorem sSup_integral_max_inner_sub_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    sSup ((fun prob ↦ ∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet 0 S) =
      2⁻¹ * (-β + √(‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2)) := by
  let Simg : Set ℝ :=
    (fun prob ↦ ∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) ''
      ChanceConstrained.meanCovAmbiguitySet 0 S
  let rhs : ℝ := 2⁻¹ * (-β + √(‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2))
  obtain ⟨prob_opt, hprob_opt, hval_opt⟩ :=
    exists_mem_meanCovAmbiguitySet_integral_max_inner_sub_eq hS q β
  have hub : ∀ prob ∈ ChanceConstrained.meanCovAmbiguitySet 0 S,
      (∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) ≤ rhs := fun prob hprob ↦ by
    have hprob_inst : IsProbabilityMeasure prob :=
      (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hprob).1
    let X : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ⟪q, ξ⟫
    let Y : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ X ξ - β
    have hX_Lp : MemLp X 2 prob :=
      ChanceConstrained.memLp_inner_of_mem_meanCovAmbiguitySet hprob q
    have hY_Lp : MemLp Y 2 prob := hX_Lp.sub (memLp_const β)
    have hY_int : Integrable Y prob := hY_Lp.integrable one_le_two
    have hX_mean : (∫ ξ, X ξ ∂prob) = 0 := by
      simpa [X] using ChanceConstrained.integral_inner_of_mem_meanCovAmbiguitySet hprob q
    have hY_mean : (∫ ξ, Y ξ ∂prob) = -β := by
      dsimp [Y]
      rw [integral_sub (hX_Lp.integrable one_le_two) (integrable_const β), hX_mean,
        integral_const, probReal_univ, one_smul, zero_sub]
    have hX_sq : (∫ ξ, X ξ ^ 2 ∂prob) = ‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 := by
      have hcov := ProbabilityTheory.covariance_eq_sub hX_Lp hX_Lp
      rw [ProbabilityTheory.covariance_self hX_Lp.aemeasurable,
        ChanceConstrained.variance_inner_eq_norm_sqrt_sq_of_mem_meanCovAmbiguitySet hprob q,
        hX_mean] at hcov
      change ‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 = (∫ ξ, X ξ * X ξ ∂prob) - 0 * 0 at hcov
      simp only [← sq] at hcov
      linarith
    have hY_sq : (∫ ξ, Y ξ ^ 2 ∂prob) = ‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2 := by
      have hexp : (fun ξ ↦ Y ξ ^ 2) = fun ξ ↦ (X ξ ^ 2 - 2 * β * X ξ) + β ^ 2 := by
        ext ξ; dsimp [Y]; ring
      have hX2_int : Integrable (fun ξ ↦ X ξ ^ 2) prob := by
        simpa only [sq, Pi.mul_def] using hX_Lp.integrable_mul hX_Lp
      have hlin_int : Integrable (fun ξ ↦ 2 * β * X ξ) prob :=
        (hX_Lp.integrable one_le_two).const_mul (2 * β)
      rw [hexp, integral_add (f := fun ξ ↦ X ξ ^ 2 - 2 * β * X ξ) (g := fun _ ↦ β ^ 2)
          (hX2_int.sub hlin_int) (integrable_const (β ^ 2)),
        integral_sub (f := fun ξ ↦ X ξ ^ 2) (g := fun ξ ↦ 2 * β * X ξ) hX2_int hlin_int,
        integral_const_mul, hX_sq, hX_mean, integral_const, probReal_univ, one_smul]
      ring
    have hcs_var := ProbabilityTheory.variance_nonneg (fun ξ ↦ |Y ξ|) prob
    have hYabs_Lp : MemLp (fun ξ ↦ |Y ξ|) 2 prob := hY_Lp.abs
    have hcov_abs := ProbabilityTheory.covariance_eq_sub hYabs_Lp hYabs_Lp
    rw [ProbabilityTheory.covariance_self hYabs_Lp.aemeasurable] at hcov_abs
    have habs_sq_int : (∫ ξ, |Y ξ| * |Y ξ| ∂prob) = ∫ ξ, Y ξ ^ 2 ∂prob :=
      integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [← sq, sq_abs])
    change ProbabilityTheory.variance (fun ξ ↦ |Y ξ|) prob =
      (∫ ξ, |Y ξ| * |Y ξ| ∂prob) - (∫ ξ, |Y ξ| ∂prob) * (∫ ξ, |Y ξ| ∂prob) at hcov_abs
    rw [habs_sq_int, hY_sq, ← sq] at hcov_abs
    have habs_le : (∫ ξ, |Y ξ| ∂prob) ≤ √(‖(CFC.sqrt S).toEuclideanLin q‖ ^ 2 + β ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have habs_int : Integrable (fun ξ ↦ |Y ξ|) prob := by
      simpa only [Real.norm_eq_abs] using hY_int.norm
    rw [show (fun ξ ↦ max (⟪q, ξ⟫ - β) 0) = fun ξ ↦ 2⁻¹ * (Y ξ + |Y ξ|) from
      funext fun ξ ↦ max_zero_eq_half_add_abs (Y ξ),
      integral_const_mul, integral_add (f := Y) (g := fun ξ ↦ |Y ξ|) hY_int habs_int, hY_mean]
    dsimp [rhs]; linarith
  have hBdd : BddAbove Simg := ⟨rhs, by rintro _ ⟨prob, hprob, rfl⟩; exact hub prob hprob⟩
  refine le_antisymm (csSup_le ⟨_, prob_opt, hprob_opt, rfl⟩ ?_)
    (hval_opt ▸ le_csSup hBdd ⟨prob_opt, hprob_opt, rfl⟩)
  rintro _ ⟨prob, hprob, rfl⟩
  exact hub prob hprob

end DirectionalExcess

end Papers.arxiv_2308_14265
