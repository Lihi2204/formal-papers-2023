module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2308_06720.ChannelModel

/-!
# CSSCA Recursive Quadratic Surrogates and Separable Subproblem Decomposition

This module formalizes Section III-A and Section III-B (eqs. (12)–(18) and (20)–(22)) of
`arXiv:2308.06720v1`: recursive quadratic objective surrogates, concave quadratic separation
constraint minorants, convex iterate updates, two-timescale Robbins–Monro step-size rules, and
separable parallel decomposition of Problems (13) and (14).

## Main declarations

* `Papers.arxiv_2308_06720.posQuadraticSurrogate`,
  `Papers.arxiv_2308_06720.posQuadraticSurrogate_step_eq`,
  `Papers.arxiv_2308_06720.concaveOn_posQuadraticSurrogate`: recursive quadratic antenna-position
  surrogate (eq. (12a)–(12b)), exact coefficient recursion, and global concavity for `a ≤ 0`.
* `Papers.arxiv_2308_06720.surrogateLeadingCoeff_neg`: preservation of strict negativity
  `a^t < 0` for `ρ^t ∈ (0, 1]` and `τ < 0`.
* `Papers.arxiv_2308_06720.covQuadraticSurrogate`,
  `Papers.arxiv_2308_06720.covQuadraticSurrogate_step_eq`,
  `Papers.arxiv_2308_06720.isHermitian_covSurrogateLinearCoeff`,
  `Papers.arxiv_2308_06720.concaveOn_covQuadraticSurrogate`: recursive quadratic transmit
  covariance surrogate (eq. (12c)), Hermitian symmetry preservation, and concavity for `a_Q ≤ 0`.
* `Papers.arxiv_2308_06720.sepSurrogate`, `Papers.arxiv_2308_06720.sepSurrogate_self`,
  `Papers.arxiv_2308_06720.sepSurrogate_le_norm_sub_sq`,
  `Papers.arxiv_2308_06720.isSeparated_of_sepSurrogate_ge`,
  `Papers.arxiv_2308_06720.concaveOn_sepSurrogate`: concave quadratic separation minorants
  (eq. (12d)–(12e)), tightness at the current iterate, global minorant soundness, and concavity.
* `Papers.arxiv_2308_06720.convexUpdate`, `Papers.arxiv_2308_06720.convexUpdate_posSemidef`,
  `Papers.arxiv_2308_06720.convexUpdate_trace_re_le`,
  `Papers.arxiv_2308_06720.problem13_feasible_of_generalFeasible`,
  `Papers.arxiv_2308_06720.isSeparated_convexUpdate_of_sepSurrogate_ge`,
  `Papers.arxiv_2308_06720.cssca_stepsize_witness`: convex combination variable updates
  (eq. (15)), inductive preservation of Problem (11) feasibility, and explicit two-timescale
  step-size inhabitation.
* `Papers.arxiv_2308_06720.totalSurrogateObjective`,
  `Papers.arxiv_2308_06720.surrogateProblem1_maximizer_iff`,
  `Papers.arxiv_2308_06720.surrogateProblem2_feasible_iff`,
  `Papers.arxiv_2308_06720.surrogateProblem2_maximizer_of_subproblems`: parallel decomposition of
  Problems (13) and (14) into Subproblems (16)–(18) and (20)–(22).

## Source correspondence

* Section III-A, eqs. (12)–(15) (lines 167–220, ,
  , , ):
  `posQuadraticSurrogate`, `posQuadraticSurrogate_step_eq`, `concaveOn_posQuadraticSurrogate`,
  `surrogateLeadingCoeff_neg`, `covQuadraticSurrogate`, `covQuadraticSurrogate_step_eq`,
  `isHermitian_covSurrogateLinearCoeff`, `trace_im_conjTranspose_mul_eq_zero_of_isHermitian`,
  `concaveOn_covQuadraticSurrogate`, `sepSurrogate`, `sepSurrogate_self`,
  `sepSurrogate_le_norm_sub_sq`, `isSeparated_of_sepSurrogate_ge`, `concaveOn_sepSurrogate`,
  `convexUpdate`, `convexUpdate_mem_of_convex`, `convexUpdate_posSemidef`,
  `convexUpdate_trace_re_le`, `problem13_feasible_of_generalFeasible`,
  `isSeparated_convexUpdate_of_sepSurrogate_ge`, `cssca_stepsize_witness`.
* Section III-B, eqs. (16)–(18) and (20)–(22) (lines 223–241, 256–274, ,
  , , ,
  , ): `totalSurrogateObjective`,
  `surrogateProblem1_maximizer_iff`, `surrogateProblem2_feasible_iff`,
  `surrogateProblem2_maximizer_of_subproblems`.

## Formalization notes

No discrepancies in this module (see `Papers/arxiv_2308_06720/CovarianceOptimization.lean` and
`Papers/arxiv_2308_06720/README.md` `## Formalization Notes` for the active vs. inactive
power-constraint multiplier analysis in Proposition 1).
-/

public section

namespace Papers.arxiv_2308_06720

open Matrix Complex MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {k m n : Type*}

/-! ### Section III-A: Recursive Quadratic Objective Surrogates -/

/-- Recursive quadratic surrogate function for transmit or receive antenna positions:
`f̄_p^t(p) = a ‖p‖^2 + b^T p + c` (Section III-A, eq. (12a)–(12b),
). -/
def posQuadraticSurrogate [Fintype k] (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (p : k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (∑ i : k, ‖p i‖ ^ 2) + (∑ i : k, @inner ℝ _ _ (b i) (p i)) + c

lemma posQuadraticSurrogate_def [Fintype k] (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (p : k → EuclideanSpace ℝ (Fin 2)) :
    posQuadraticSurrogate a b c p =
      a * (∑ i : k, ‖p i‖ ^ 2) + (∑ i : k, @inner ℝ _ _ (b i) (p i)) + c := by
  rfl

@[simp]
lemma posQuadraticSurrogate_zero_coeffs [Fintype k] (p : k → EuclideanSpace ℝ (Fin 2)) :
    posQuadraticSurrogate 0 (0 : k → EuclideanSpace ℝ (Fin 2)) 0 p = 0 := by
  simp [posQuadraticSurrogate]

/-- Recursive update law for the position quadratic surrogate in eq. (12a)–(12b): taking a
convex combination with step size `ρ` of `posQuadraticSurrogate aPrev bPrev cPrev p` and the
local quadratic proximal linearization `g^T (p - pCur) + τ ‖p - pCur‖^2` yields
`posQuadraticSurrogate aNext bNext cNext p` with explicit closed-form coefficients. -/
theorem posQuadraticSurrogate_step_eq [Fintype k]
    (ρ τ aPrev cPrev : ℝ) (bPrev g pCur p : k → EuclideanSpace ℝ (Fin 2)) :
    (1 - ρ) * posQuadraticSurrogate aPrev bPrev cPrev p +
      ρ * ((∑ i : k, @inner ℝ _ _ (g i) (p i - pCur i)) +
        τ * (∑ i : k, ‖p i - pCur i‖ ^ 2)) =
      posQuadraticSurrogate
        ((1 - ρ) * aPrev + ρ * τ)
        (fun i ↦ (1 - ρ) • bPrev i + ρ • (g i - (2 * τ) • pCur i))
        ((1 - ρ) * cPrev + ρ * (-(∑ i : k, @inner ℝ _ _ (g i) (pCur i)) +
          τ * (∑ i : k, ‖pCur i‖ ^ 2)))
        p := by
  have hnorm : ∀ i : k,
      ‖p i - pCur i‖ ^ 2 = ‖p i‖ ^ 2 - 2 * @inner ℝ _ _ (pCur i) (p i) + ‖pCur i‖ ^ 2 := by
    intro i
    rw [norm_sub_sq_real, real_inner_comm (pCur i) (p i)]
  have hinner : ∀ i : k,
      @inner ℝ _ _ ((1 - ρ) • bPrev i + ρ • (g i - (2 * τ) • pCur i)) (p i) =
        (1 - ρ) * @inner ℝ _ _ (bPrev i) (p i) +
          ρ * @inner ℝ _ _ (g i) (p i) - 2 * ρ * τ * @inner ℝ _ _ (pCur i) (p i) := by
    intro i
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left]
    ring
  have hsub : ∀ i : k,
      @inner ℝ _ _ (g i) (p i - pCur i) =
        @inner ℝ _ _ (g i) (p i) - @inner ℝ _ _ (g i) (pCur i) :=
    fun i ↦ inner_sub_right (g i) (p i) (pCur i)
  unfold posQuadraticSurrogate
  simp_rw [hnorm, hinner, hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma convex_norm_sq_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (x y : E) :
    ‖α • x + β • y‖ ^ 2 ≤ α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 := by
  have h1 : ‖α • x + β • y‖ ^ 2 + α * β * ‖x - y‖ ^ 2 = α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
      real_inner_smul_left, real_inner_smul_right]
    have hα2 : α ^ 2 = α - α * β := by nlinarith
    have hβ2 : β ^ 2 = β - α * β := by nlinarith
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg ‖x - y‖)]

/-- For `a ≤ 0`, the position quadratic surrogate `posQuadraticSurrogate a b c` is globally
concave on `k → EuclideanSpace ℝ (Fin 2)`. -/
theorem concaveOn_posQuadraticSurrogate [Fintype k] {a : ℝ} (ha : a ≤ 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ConcaveOn ℝ Set.univ (posQuadraticSurrogate a b c) := by
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ ↦ ?_⟩
  unfold posQuadraticSurrogate
  have hsum_norm :
      (∑ i : k, ‖α • p i + β • q i‖ ^ 2) ≤
        α * (∑ i : k, ‖p i‖ ^ 2) + β * (∑ i : k, ‖q i‖ ^ 2) := by
    calc
      (∑ i : k, ‖α • p i + β • q i‖ ^ 2)
        ≤ ∑ i : k, (α * ‖p i‖ ^ 2 + β * ‖q i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ convex_norm_sq_combo hα hβ hαβ (p i) (q i)
      _ = α * (∑ i : k, ‖p i‖ ^ 2) + β * (∑ i : k, ‖q i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_inner :
      (∑ i : k, @inner ℝ _ _ (b i) (α • p i + β • q i)) =
        α * (∑ i : k, @inner ℝ _ _ (b i) (p i)) +
          β * (∑ i : k, @inner ℝ _ _ (b i) (q i)) := by
    simp_rw [inner_add_right, real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul :
      α * (a * (∑ i : k, ‖p i‖ ^ 2)) + β * (a * (∑ i : k, ‖q i‖ ^ 2)) ≤
        a * (∑ i : k, ‖α • p i + β • q i‖ ^ 2) := by
    nlinarith
  have hc : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [hsum_inner]
  linarith

/-- The leading quadratic coefficient `a^t = (1 - ρ^t) a^{t-1} + ρ^t τ` remains strictly
negative whenever `a^{t-1} ≤ 0`, `ρ^t ∈ (0, 1]`, and `τ < 0` (Section III-A, line 167). -/
theorem surrogateLeadingCoeff_neg {ρ τ aPrev : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hτ : τ < 0) (haPrev : aPrev ≤ 0) :
    (1 - ρ) * aPrev + ρ * τ < 0 := by
  have h1 : (1 - ρ) * aPrev ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) haPrev
  have h2 : ρ * τ < 0 := mul_neg_of_pos_of_neg hρ_pos hτ
  linarith

/-- Recursive quadratic surrogate function for the transmit covariance matrix:
`f̄_Q^t(Q) = a_Q^t ‖Q‖_F^2 + Re Tr((B_Q^t)^H Q) + c_Q^t`
(Section III-A, eq. (12c), ). -/
def covQuadraticSurrogate [Fintype n] (aQ : ℝ) (BQ : Matrix n n ℂ) (cQ : ℝ)
    (Q : Matrix n n ℂ) : ℝ :=
  aQ * ‖Q‖ ^ 2 + (BQᴴ * Q).trace.re + cQ

lemma covQuadraticSurrogate_def [Fintype n] (aQ : ℝ) (BQ : Matrix n n ℂ) (cQ : ℝ)
    (Q : Matrix n n ℂ) :
    covQuadraticSurrogate aQ BQ cQ Q = aQ * ‖Q‖ ^ 2 + (BQᴴ * Q).trace.re + cQ := by
  rfl

@[simp]
lemma covQuadraticSurrogate_zero_coeffs [Fintype n] (Q : Matrix n n ℂ) :
    covQuadraticSurrogate 0 (0 : Matrix n n ℂ) 0 Q = 0 := by
  simp [covQuadraticSurrogate]

/-- For Hermitian matrices `B` and `Q`, the Hilbert-Schmidt trace `Tr(B^H Q)` is purely real
(`im = 0`), confirming that taking `.re` in `covQuadraticSurrogate` drops no imaginary part
on the Hermitian domain of eq. (12c) and Problem (18). -/
theorem trace_im_conjTranspose_mul_eq_zero_of_isHermitian [Fintype n]
    {B Q : Matrix n n ℂ} (hB : B.IsHermitian) (hQ : Q.IsHermitian) :
    (Bᴴ * Q).trace.im = 0 := by
  have hconj : star (Bᴴ * Q).trace = (Bᴴ * Q).trace := by
    calc
      star (Bᴴ * Q).trace = (Bᴴ * Q)ᴴ.trace := (trace_conjTranspose (Bᴴ * Q)).symm
      _ = (Qᴴ * B).trace := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (B * Qᴴ).trace := trace_mul_comm Qᴴ B
      _ = (Bᴴ * Q).trace := by rw [hB.eq, hQ.eq]
  have him : -(Bᴴ * Q).trace.im = (Bᴴ * Q).trace.im := by
    have h1 := congrArg Complex.im hconj
    simpa [RCLike.star_def, Complex.conj_im] using h1
  linarith

/-- For any complex square matrices `A, B : Matrix n n ℂ`,
`‖A - B‖_F^2 = ‖A‖_F^2 - 2 Re Tr(B^H A) + ‖B‖_F^2`. -/
theorem frobenius_norm_sub_sq [Fintype n] (A B : Matrix n n ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * (Bᴴ * A).trace.re + ‖B‖ ^ 2 := by
  simp_rw [frobenius_norm_sq, Matrix.sub_apply]
  have hentry : ∀ i j : n,
      ‖A i j - B i j‖ ^ 2 =
        ‖A i j‖ ^ 2 - 2 * (star (B i j) * A i j).re + ‖B i j‖ ^ 2 := by
    intro i j
    simp only [Complex.sq_norm, Complex.normSq_sub, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have htr : (Bᴴ * A).trace.re = ∑ i : n, ∑ j : n, (star (B i j) * A i j).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [hentry, htr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- For any complex square matrix `A : Matrix n n ℂ`, `Re Tr(A^H A) = ‖A‖_F^2`. -/
theorem trace_re_conjTranspose_mul_self [Fintype n] (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ‖A‖ ^ 2 := by
  have h := frobenius_norm_sub_sq A A
  rw [sub_self, norm_zero, sq, mul_zero] at h
  linarith

/-- Recursive update law for the covariance matrix quadratic surrogate in eq. (12c): taking a
convex combination with step size `ρ` of `covQuadraticSurrogate aPrev BPrev cPrev Q` and the
local quadratic proximal linearization `Re Tr(G^H (Q - QCur)) + τ ‖Q - QCur‖_F^2` yields
`covQuadraticSurrogate aNext BNext cNext Q`. -/
theorem covQuadraticSurrogate_step_eq [Fintype n]
    (ρ τ aPrev cPrev : ℝ) (BPrev G QCur Q : Matrix n n ℂ) :
    (1 - ρ) * covQuadraticSurrogate aPrev BPrev cPrev Q +
      ρ * ((Gᴴ * (Q - QCur)).trace.re + τ * ‖Q - QCur‖ ^ 2) =
      covQuadraticSurrogate
        ((1 - ρ) * aPrev + ρ * τ)
        ((1 - ρ) • BPrev + ρ • (G - (2 * τ) • QCur))
        ((1 - ρ) * cPrev + ρ * (-(Gᴴ * QCur).trace.re + τ * ‖QCur‖ ^ 2))
        Q := by
  unfold covQuadraticSurrogate
  rw [frobenius_norm_sub_sq Q QCur]
  have htr1 : (Gᴴ * (Q - QCur)).trace.re = (Gᴴ * Q).trace.re - (Gᴴ * QCur).trace.re := by
    rw [mul_sub, trace_sub, sub_re]
  have htr2 :
      (((1 - ρ) • BPrev + ρ • (G - (2 * τ) • QCur))ᴴ * Q).trace.re =
        (1 - ρ) * (BPrevᴴ * Q).trace.re +
          ρ * (Gᴴ * Q).trace.re - 2 * ρ * τ * (QCurᴴ * Q).trace.re := by
    simp only [conjTranspose_add, conjTranspose_smul, star_trivial,
      conjTranspose_sub, add_mul, sub_mul, smul_mul_assoc, trace_add, trace_sub, trace_smul,
      add_re, sub_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  rw [htr1, htr2]
  ring

/-- The recursive update for `B_Q^t` in eq. (12c) preserves Hermitian symmetry whenever the
previous coefficient matrix `BPrev`, gradient matrix `G`, and iterate `QCur` are Hermitian. -/
theorem isHermitian_covSurrogateLinearCoeff (ρ τ : ℝ) {BPrev G QCur : Matrix n n ℂ}
    (hB : BPrev.IsHermitian) (hG : G.IsHermitian) (hQ : QCur.IsHermitian) :
    ((1 - ρ) • BPrev + ρ • (G - (2 * τ) • QCur)).IsHermitian :=
  (hB.smul (.all (1 - ρ))).add ((hG.sub (hQ.smul (.all (2 * τ)))).smul (.all ρ))

/-- For `aQ ≤ 0`, the covariance quadratic surrogate `covQuadraticSurrogate aQ BQ cQ` is globally
concave on `Matrix n n ℂ`. -/
theorem concaveOn_covQuadraticSurrogate [Fintype n] {aQ : ℝ} (haQ : aQ ≤ 0)
    (BQ : Matrix n n ℂ) (cQ : ℝ) :
    ConcaveOn ℝ Set.univ (covQuadraticSurrogate aQ BQ cQ) := by
  refine ⟨convex_univ, fun P _ Q _ α β hα hβ hαβ ↦ ?_⟩
  unfold covQuadraticSurrogate
  have hnorm : ‖α • P + β • Q‖ ^ 2 ≤ α * ‖P‖ ^ 2 + β * ‖Q‖ ^ 2 := by
    simp_rw [frobenius_norm_sq, Matrix.add_apply, Matrix.smul_apply]
    have hentry : ∀ i j : n,
        ‖α • P i j + β • Q i j‖ ^ 2 ≤ α * ‖P i j‖ ^ 2 + β * ‖Q i j‖ ^ 2 :=
      fun i j ↦ convex_norm_sq_combo hα hβ hαβ (P i j) (Q i j)
    calc
      (∑ i : n, ∑ j : n, ‖α • P i j + β • Q i j‖ ^ 2)
        ≤ ∑ i : n, ∑ j : n, (α * ‖P i j‖ ^ 2 + β * ‖Q i j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = α * (∑ i : n, ∑ j : n, ‖P i j‖ ^ 2) + β * (∑ i : n, ∑ j : n, ‖Q i j‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr :
      (BQᴴ * (α • P + β • Q)).trace.re =
        α * (BQᴴ * P).trace.re + β * (BQᴴ * Q).trace.re := by
    simp only [mul_add, mul_smul_comm, trace_add, trace_smul, add_re, real_smul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hmul : α * (aQ * ‖P‖ ^ 2) + β * (aQ * ‖Q‖ ^ 2) ≤ aQ * ‖α • P + β • Q‖ ^ 2 := by
    nlinarith
  have hc : α * cQ + β * cQ = cQ := by rw [← add_mul, hαβ, one_mul]
  rw [htr]
  simp only [smul_eq_mul, mul_add]
  linarith

/-! ### Section III-A: Separation Surrogates, Variable Updates, and Step Sizes -/

/-- Concave quadratic surrogate minorant for the pairwise antenna separation constraint:
`ḡ_{(i,j)}^t(p_i, p_j) = τ (‖p_i - p_i^t‖^2 + ‖p_j - p_j^t‖^2)`
`+ 2 (p_i^t - p_j^t)^T (p_i - p_j) - ‖p_i^t - p_j^t‖^2`
(Section III-A, eq. (12d)–(12e), ). -/
def sepSurrogate (τ : ℝ) (pi_t pj_t pi pj : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  τ * (‖pi - pi_t‖ ^ 2 + ‖pj - pj_t‖ ^ 2) +
    2 * @inner ℝ _ _ (pi_t - pj_t) (pi - pj) - ‖pi_t - pj_t‖ ^ 2

lemma sepSurrogate_def (τ : ℝ) (pi_t pj_t pi pj : EuclideanSpace ℝ (Fin 2)) :
    sepSurrogate τ pi_t pj_t pi pj =
      τ * (‖pi - pi_t‖ ^ 2 + ‖pj - pj_t‖ ^ 2) +
        2 * @inner ℝ _ _ (pi_t - pj_t) (pi - pj) - ‖pi_t - pj_t‖ ^ 2 := by
  rfl

/-- At the expansion point `(pi, pj) = (pi_t, pj_t)`, the separation surrogate `sepSurrogate`
touches the exact squared distance `‖pi_t - pj_t‖ ^ 2`. -/
@[simp]
theorem sepSurrogate_self (τ : ℝ) (pi_t pj_t : EuclideanSpace ℝ (Fin 2)) :
    sepSurrogate τ pi_t pj_t pi_t pj_t = ‖pi_t - pj_t‖ ^ 2 := by
  unfold sepSurrogate
  rw [sub_self, sub_self, norm_zero, real_inner_self_eq_norm_sq]
  ring

/-- Exact algebraic decomposition showing that `sepSurrogate` equals `‖pi - pj‖ ^ 2` minus
two non-negative quadratic penalty terms when `τ ≤ 0`. -/
theorem sepSurrogate_eq_norm_sub_sq_sub (τ : ℝ)
    (pi_t pj_t pi pj : EuclideanSpace ℝ (Fin 2)) :
    sepSurrogate τ pi_t pj_t pi pj =
      ‖pi - pj‖ ^ 2 - ‖(pi - pj) - (pi_t - pj_t)‖ ^ 2 +
        τ * (‖pi - pi_t‖ ^ 2 + ‖pj - pj_t‖ ^ 2) := by
  unfold sepSurrogate
  rw [norm_sub_sq_real (pi - pj) (pi_t - pj_t), real_inner_comm (pi - pj) (pi_t - pj_t)]
  ring

/-- Global minorant inequality: for `τ ≤ 0`, `sepSurrogate τ pi_t pj_t pi pj ≤ ‖pi - pj‖ ^ 2`
everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sepSurrogate_le_norm_sub_sq {τ : ℝ} (hτ : τ ≤ 0)
    (pi_t pj_t pi pj : EuclideanSpace ℝ (Fin 2)) :
    sepSurrogate τ pi_t pj_t pi pj ≤ ‖pi - pj‖ ^ 2 := by
  rw [sepSurrogate_eq_norm_sub_sq_sub]
  have h1 : 0 ≤ ‖(pi - pj) - (pi_t - pj_t)‖ ^ 2 := sq_nonneg _
  have h2 : τ * (‖pi - pi_t‖ ^ 2 + ‖pj - pj_t‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hτ (by positivity)
  linarith

/-- For `τ ≤ 0`, the pairwise separation surrogate `(pi, pj) ↦ sepSurrogate τ pi_t pj_t pi pj` is
jointly concave on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, ensuring that
constraints (13b)–(13c) and (14b)–(14c) define convex feasible regions. -/
theorem concaveOn_sepSurrogate {τ : ℝ} (hτ : τ ≤ 0) (pi_t pj_t : EuclideanSpace ℝ (Fin 2)) :
    ConcaveOn ℝ Set.univ
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        sepSurrogate τ pi_t pj_t q.1 q.2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  unfold sepSurrogate
  have hsub1 : α • u.1 + β • v.1 - pi_t = α • (u.1 - pi_t) + β • (v.1 - pi_t) := by
    have h1 : pi_t = (α + β) • pi_t := by rw [hαβ, one_smul]
    conv_lhs => rw [h1]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have hsub2 : α • u.2 + β • v.2 - pj_t = α • (u.2 - pj_t) + β • (v.2 - pj_t) := by
    have h1 : pj_t = (α + β) • pj_t := by rw [hαβ, one_smul]
    conv_lhs => rw [h1]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have hn1 : ‖α • u.1 + β • v.1 - pi_t‖ ^ 2 ≤
      α * ‖u.1 - pi_t‖ ^ 2 + β * ‖v.1 - pi_t‖ ^ 2 := by
    rw [hsub1]
    exact convex_norm_sq_combo hα hβ hαβ (u.1 - pi_t) (v.1 - pi_t)
  have hn2 : ‖α • u.2 + β • v.2 - pj_t‖ ^ 2 ≤
      α * ‖u.2 - pj_t‖ ^ 2 + β * ‖v.2 - pj_t‖ ^ 2 := by
    rw [hsub2]
    exact convex_norm_sq_combo hα hβ hαβ (u.2 - pj_t) (v.2 - pj_t)
  have hdiff : (α • u.1 + β • v.1) - (α • u.2 + β • v.2) =
      α • (u.1 - u.2) + β • (v.1 - v.2) := by
    rw [smul_sub, smul_sub]
    abel
  have hinn :
      @inner ℝ _ _ (pi_t - pj_t) ((α • u.1 + β • v.1) - (α • u.2 + β • v.2)) =
        α * @inner ℝ _ _ (pi_t - pj_t) (u.1 - u.2) +
          β * @inner ℝ _ _ (pi_t - pj_t) (v.1 - v.2) := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hinn]
  nlinarith

/-- Soundness of the CSSCA separation surrogate constraints (eqs. (13b)–(13c)): if `τ_{i,j} ≤ 0`
and `0 ≤ D`, any position profile `p` satisfying
`sepSurrogate (τ i j) (p_t i) (p_t j) (p i) (p j) ≥ D^2`
for all `i ≠ j` satisfies the original non-convex separation constraint `IsSeparated D p`. -/
theorem isSeparated_of_sepSurrogate_ge {D : ℝ} (hD : 0 ≤ D)
    {τ : k → k → ℝ} (hτ : ∀ i j, i ≠ j → τ i j ≤ 0)
    (p_t p : k → EuclideanSpace ℝ (Fin 2))
    (hsurr : ∀ i j, i ≠ j → D ^ 2 ≤ sepSurrogate (τ i j) (p_t i) (p_t j) (p i) (p j)) :
    IsSeparated D p := by
  rw [isSeparated_iff_sq hD]
  intro i j hij
  exact (hsurr i j hij).trans (sepSurrogate_le_norm_sub_sq (hτ i j hij) (p_t i) (p_t j) (p i) (p j))

/-- Convex combination update rule `(1 - γ) x + γ x̄` of Section III-A, eq. (15). -/
def convexUpdate {E : Type*} [AddCommMonoid E] [Module ℝ E] (γ : ℝ) (x xBar : E) : E :=
  (1 - γ) • x + γ • xBar

lemma convexUpdate_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (γ : ℝ) (x xBar : E) :
    convexUpdate γ x xBar = (1 - γ) • x + γ • xBar := by
  rfl

/-- The convex combination update `(1 - γ) x + γ x̄` in eq. (15) preserves membership in any
convex feasible region `C` whenever `γ ∈ [0, 1]`. -/
theorem convexUpdate_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {x xBar : E} (hx : x ∈ C) (hxBar : xBar ∈ C) :
    convexUpdate γ x xBar ∈ C := by
  rw [convexUpdate_def]
  exact hC hx hxBar (by linarith) hγ0 (by ring)

/-- The covariance update `Q^{t+1} = (1 - γ^t) Q^t + γ^t Q̄^t` in eq. (15c) preserves positive
semidefiniteness for any step size `γ^t ∈ [0, 1]`. -/
theorem convexUpdate_posSemidef {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {Q QBar : Matrix n n ℂ} (hQ : Q.PosSemidef) (hQBar : QBar.PosSemidef) :
    (convexUpdate γ Q QBar).PosSemidef :=
  (hQ.smul (by linarith)).add (hQBar.smul hγ0)

/-- The covariance update `Q^{t+1} = (1 - γ^t) Q^t + γ^t Q̄^t` in eq. (15c) preserves the
maximum transmit power constraint `Re Tr(Q^{t+1}) ≤ P` for any step size `γ^t ∈ [0, 1]`. -/
theorem convexUpdate_trace_re_le [Fintype n] {γ P : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {Q QBar : Matrix n n ℂ} (hQ : Q.trace.re ≤ P) (hQBar : QBar.trace.re ≤ P) :
    (convexUpdate γ Q QBar).trace.re ≤ P := by
  unfold convexUpdate
  simp only [trace_add, trace_smul, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- Any iterate `(tCur, rCur, QCur)` feasible for Problem (11) (`IsGeneralFeasible`) is
feasible for the CSSCA surrogate Problem (13) anchored at `(tCur, rCur)` (Section III-A,
eq. (13) vs. eq. (11)), because `sepSurrogate` touches `‖· - ·‖ ^ 2` at the current iterate. -/
theorem problem13_feasible_of_generalFeasible [Fintype n]
    (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) {D P : ℝ} (hD : 0 ≤ D)
    (τ_g : n → n → ℝ) (τ_h : m → m → ℝ)
    (tCur : n → EuclideanSpace ℝ (Fin 2)) (rCur : m → EuclideanSpace ℝ (Fin 2))
    (QCur : Matrix n n ℂ) (hfeas : IsGeneralFeasible Ct Cr D P tCur rCur QCur) :
    (∀ i, tCur i ∈ Ct) ∧ (∀ j, rCur j ∈ Cr) ∧ QCur.PosSemidef ∧ QCur.trace.re ≤ P ∧
      (∀ i j : n, i ≠ j →
        D ^ 2 ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (tCur i) (tCur j)) ∧
      (∀ i j : m, i ≠ j →
        D ^ 2 ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (rCur i) (rCur j)) := by
  rcases (isGeneralFeasible_iff Ct Cr D P tCur rCur QCur).mp hfeas with
    ⟨ht_mem, hr_mem, hQ_psd, ht_sep, hr_sep, hQ_tr⟩
  refine ⟨ht_mem, hr_mem, hQ_psd, hQ_tr, ?_, ?_⟩
  · intro i j hij
    rw [sepSurrogate_self]
    exact (isSeparated_iff_sq hD tCur).mp ht_sep i j hij
  · intro i j hij
    rw [sepSurrogate_self]
    exact (isSeparated_iff_sq hD rCur).mp hr_sep i j hij

/-- Inductive preservation of Problem (11) separation constraints under the CSSCA convex
combination update (Section III-A, eq. (15)): if `pCur` is `D`-separated, `τ i j ≤ 0`,
`γ ∈ [0, 1]`, and `pBar` satisfies the Problem (13) separation surrogate constraints anchored at
`pCur`, then `convexUpdate γ pCur pBar` remains `D`-separated. -/
theorem isSeparated_convexUpdate_of_sepSurrogate_ge {D γ : ℝ} (hD : 0 ≤ D)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {τ : k → k → ℝ} (hτ : ∀ i j, i ≠ j → τ i j ≤ 0)
    {pCur pBar : k → EuclideanSpace ℝ (Fin 2)} (hCur : IsSeparated D pCur)
    (hBar : ∀ i j, i ≠ j → D ^ 2 ≤ sepSurrogate (τ i j) (pCur i) (pCur j) (pBar i) (pBar j)) :
    IsSeparated D (convexUpdate γ pCur pBar) := by
  refine isSeparated_of_sepSurrogate_ge hD hτ pCur (convexUpdate γ pCur pBar) fun i j hij ↦ ?_
  have hcur_sq : D ^ 2 ≤ sepSurrogate (τ i j) (pCur i) (pCur j) (pCur i) (pCur j) := by
    rw [sepSurrogate_self]
    exact (isSeparated_iff_sq hD pCur).mp hCur i j hij
  have hconc := (concaveOn_sepSurrogate (hτ i j hij) (pCur i) (pCur j)).2
    (Set.mem_univ (pCur i, pCur j)) (Set.mem_univ (pBar i, pBar j))
    (sub_nonneg.mpr hγ1) hγ0 (by ring)
  have hcomb :
      D ^ 2 ≤ (1 - γ) * sepSurrogate (τ i j) (pCur i) (pCur j) (pCur i) (pCur j) +
        γ * sepSurrogate (τ i j) (pCur i) (pCur j) (pBar i) (pBar j) := by
    have h1 : (1 - γ) * D ^ 2 ≤
        (1 - γ) * sepSurrogate (τ i j) (pCur i) (pCur j) (pCur i) (pCur j) :=
      mul_le_mul_of_nonneg_left hcur_sq (sub_nonneg.mpr hγ1)
    have h2 : γ * D ^ 2 ≤
        γ * sepSurrogate (τ i j) (pCur i) (pCur j) (pBar i) (pBar j) :=
      mul_le_mul_of_nonneg_left (hBar i j hij) hγ0
    linarith
  have hpt :
      (1 - γ) • (pCur i, pCur j) + γ • (pBar i, pBar j) =
        (convexUpdate γ pCur pBar i, convexUpdate γ pCur pBar j) := by
    simp [convexUpdate_def]
  rw [hpt] at hconc
  exact hcomb.trans hconc

/-- Explicit inhabitation of the two-timescale CSSCA step-size conditions in Section III-A
(lines 167 and 220): `ρ^t = (t + 1)^(-2/3)` and `γ^t = (t + 1)^(-1)` satisfy
`ρ^t, γ^t ∈ (0, 1]`, `γ^t` decreasing with `γ^t → 0`, `∑ ρ^t = ∞`, `∑ (ρ^t)^2 < ∞`,
`∑ γ^t = ∞`, `∑ (γ^t)^2 < ∞`, `γ^t / ρ^t → 0`, and `∑ (γ^t)^2 / ρ^t < ∞`. -/
theorem cssca_stepsize_witness :
    let ρ : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ)
    let γ : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 1
    (∀ t, 0 < ρ t ∧ ρ t ≤ 1) ∧
      ProbabilityTheory.IsRobbinsMonroStepSize ρ ∧
      (∀ t, 0 < γ t ∧ γ t ≤ 1) ∧
      Antitone γ ∧
      Tendsto γ atTop (𝓝 0) ∧
      ProbabilityTheory.IsRobbinsMonroStepSize γ ∧
      Tendsto (fun t ↦ γ t / ρ t) atTop (𝓝 0) ∧
      Summable (fun t ↦ γ t ^ 2 / ρ t) := by
  dsimp
  have hρ_rm :
      ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ)) :=
    (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff zero_lt_one zero_lt_one).mpr
      ⟨by norm_num, by norm_num⟩
  have hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 1) :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one zero_lt_one zero_lt_one
  refine ⟨fun t ↦ ⟨ProbabilityTheory.polyStepSize_pos zero_lt_one zero_lt_one t, ?_⟩, hρ_rm,
    fun t ↦ ⟨ProbabilityTheory.polyStepSize_pos zero_lt_one zero_lt_one t, ?_⟩,
    ProbabilityTheory.polyStepSize_antitone zero_le_one zero_lt_one zero_le_one,
    hγ_rm.tendsto_zero, hγ_rm, ?_, ?_⟩
  · rw [ProbabilityTheory.polyStepSize_apply]
    have hge : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact div_le_one_of_le₀ (Real.one_le_rpow hge (by norm_num)) (by positivity)
  · rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
    have hge : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact div_le_one_of_le₀ hge (by positivity)
  · have hratio : ∀ t : ℕ,
        ProbabilityTheory.polyStepSize 1 1 1 t /
            ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ) t =
          (((t : ℝ) + 1) ^ (1 / 3 : ℝ))⁻¹ := by
      intro t
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply,
        one_div, one_div, div_inv_eq_mul, inv_mul_eq_div,
        ← Real.rpow_sub hpos, ← Real.rpow_neg (le_of_lt hpos)]
      congr 1
      norm_num
    simp_rw [hratio]
    have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hbase
    exact tendsto_inv_atTop_zero.comp hrpow
  · have hsq_ratio : ∀ t : ℕ,
        ProbabilityTheory.polyStepSize 1 1 1 t ^ 2 /
            ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ) t =
          ProbabilityTheory.polyStepSize 1 1 (4 / 3 : ℝ) t := by
      intro t
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply,
        ProbabilityTheory.polyStepSize_apply, Real.rpow_one, one_div, one_div, one_div,
        inv_pow, div_inv_eq_mul, inv_mul_eq_div,
        ← Real.rpow_natCast ((t : ℝ) + 1) 2, ← Real.rpow_sub hpos,
        ← Real.rpow_neg (le_of_lt hpos)]
      congr 1
      norm_num
    simp_rw [hsq_ratio]
    exact (ProbabilityTheory.summable_polyStepSize_iff zero_lt_one zero_lt_one).mpr (by norm_num)

/-! ### Section III-B: Separable Parallel Decomposition of Problems (13) and (14) -/

/-- Total CSSCA surrogate objective function
`f̄^t(t, r, Q) = f̄_t^t(t) + f̄_r^t(r) + f̄_Q^t(Q) + s(t^t, r^t, Q^t, G^t)`
of Section III-A, line 167 and Problem (13a). -/
def totalSurrogateObjective [Fintype m] [Fintype n]
    (at_t : ℝ) (bt_t : n → EuclideanSpace ℝ (Fin 2)) (ct_t : ℝ)
    (ar_t : ℝ) (br_t : m → EuclideanSpace ℝ (Fin 2)) (cr_t : ℝ)
    (aQ_t : ℝ) (BQ_t : Matrix n n ℂ) (cQ_t : ℝ) (s_t : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) : ℝ :=
  posQuadraticSurrogate at_t bt_t ct_t t +
    posQuadraticSurrogate ar_t br_t cr_t r +
    covQuadraticSurrogate aQ_t BQ_t cQ_t Q + s_t

lemma totalSurrogateObjective_def [Fintype m] [Fintype n]
    (at_t : ℝ) (bt_t : n → EuclideanSpace ℝ (Fin 2)) (ct_t : ℝ)
    (ar_t : ℝ) (br_t : m → EuclideanSpace ℝ (Fin 2)) (cr_t : ℝ)
    (aQ_t : ℝ) (BQ_t : Matrix n n ℂ) (cQ_t : ℝ) (s_t : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) :
    totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t t r Q =
      posQuadraticSurrogate at_t bt_t ct_t t +
        posQuadraticSurrogate ar_t br_t cr_t r +
        covQuadraticSurrogate aQ_t BQ_t cQ_t Q + s_t := by
  rfl

/-- Separable subproblem equivalence for Problem (13) and
Subproblems (16)–(18):
a feasible triple `(t̄, r̄, Q̄)` maximizes the joint surrogate objective `totalSurrogateObjective`
over all feasible `(t, r, Q)` if and only if `t̄`, `r̄`, and `Q̄` independently maximize their
respective subproblems (16), (17), and (18). -/
theorem surrogateProblem1_maximizer_iff [Fintype m] [Fintype n]
    (at_t : ℝ) (bt_t : n → EuclideanSpace ℝ (Fin 2)) (ct_t : ℝ)
    (ar_t : ℝ) (br_t : m → EuclideanSpace ℝ (Fin 2)) (cr_t : ℝ)
    (aQ_t : ℝ) (BQ_t : Matrix n n ℂ) (cQ_t : ℝ) (s_t : ℝ)
    {FeasT : (n → EuclideanSpace ℝ (Fin 2)) → Prop}
    {FeasR : (m → EuclideanSpace ℝ (Fin 2)) → Prop}
    {FeasQ : Matrix n n ℂ → Prop}
    {tBar : n → EuclideanSpace ℝ (Fin 2)} {rBar : m → EuclideanSpace ℝ (Fin 2)}
    {QBar : Matrix n n ℂ}
    (htBar : FeasT tBar) (hrBar : FeasR rBar) (hQBar : FeasQ QBar) :
    (∀ t r Q, FeasT t → FeasR r → FeasQ Q →
      totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t t r Q ≤
        totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t
          tBar rBar QBar) ↔
      (∀ t, FeasT t → posQuadraticSurrogate at_t bt_t ct_t t ≤
        posQuadraticSurrogate at_t bt_t ct_t tBar) ∧
      (∀ r, FeasR r → posQuadraticSurrogate ar_t br_t cr_t r ≤
        posQuadraticSurrogate ar_t br_t cr_t rBar) ∧
      (∀ Q, FeasQ Q → covQuadraticSurrogate aQ_t BQ_t cQ_t Q ≤
        covQuadraticSurrogate aQ_t BQ_t cQ_t QBar) := by
  unfold totalSurrogateObjective
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, fun r hr ↦ ?_, fun Q hQ ↦ ?_⟩,
    fun ⟨ht, hr, hQ⟩ t r Q hft hfr hfQ ↦ ?_⟩
  · have := h t rBar QBar ht hrBar hQBar
    linarith
  · have := h tBar r QBar htBar hr hQBar
    linarith
  · have := h tBar rBar Q htBar hrBar hQ
    linarith
  · have h1 := ht t hft
    have h2 := hr r hfr
    have h3 := hQ Q hfQ
    linarith

/-- Separable decomposition equivalence for Feasibility Problem (14)
and Subproblems (20)–(22) (, ,
, Section III-B, lines 256–274): a slack level `α` is jointly
satisfiable by `(t, r)` for constraints (14b) and (14c) if and only if `α ≤ min α_t α_r` for
slack levels `α_t` and `α_r` satisfied independently by `t` and `r`. -/
theorem surrogateProblem2_feasible_iff (D : ℝ)
    (gSurr : (n → EuclideanSpace ℝ (Fin 2)) → n → n → ℝ)
    (hSurr : (m → EuclideanSpace ℝ (Fin 2)) → m → m → ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ((∀ i j : n, i ≠ j → D ^ 2 + α ≤ gSurr t i j) ∧
      (∀ i j : m, i ≠ j → D ^ 2 + α ≤ hSurr r i j)) ↔
      ∃ α_t α_r : ℝ,
        α ≤ min α_t α_r ∧
        (∀ i j : n, i ≠ j → D ^ 2 + α_t ≤ gSurr t i j) ∧
        (∀ i j : m, i ≠ j → D ^ 2 + α_r ≤ hSurr r i j) := by
  refine ⟨fun ⟨ht, hr⟩ ↦ ⟨α, α, by simp, ht, hr⟩, fun ⟨α_t, α_r, hα, ht, hr⟩ ↦ ⟨?_, ?_⟩⟩
  · intro i j hij
    have hle : α ≤ α_t := hα.trans (min_le_left α_t α_r)
    linarith [ht i j hij]
  · intro i j hij
    have hle : α ≤ α_r := hα.trans (min_le_right α_t α_r)
    linarith [hr i j hij]

/-- Global optimality of the parallel decomposition (20)–(22) for Feasibility Problem (14)
(Section III-B, lines 256–274): if `(tBar, α_t)` maximizes Subproblem (20), `(rBar, α_r)`
maximizes Subproblem (21), and `QCur` satisfies `QCur.PosSemidef` and `Re Tr(QCur) ≤ P`, then
`(tBar, rBar, QCur, min α_t α_r)` is feasible for Problem (14) and achieves its optimal value
`α = min(α_t, α_r)`. -/
theorem surrogateProblem2_maximizer_of_subproblems [Fintype n]
    (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (D P : ℝ)
    (gSurr : (n → EuclideanSpace ℝ (Fin 2)) → n → n → ℝ)
    (hSurr : (m → EuclideanSpace ℝ (Fin 2)) → m → m → ℝ)
    {tBar : n → EuclideanSpace ℝ (Fin 2)} {rBar : m → EuclideanSpace ℝ (Fin 2)}
    {QCur : Matrix n n ℂ} {α_t α_r : ℝ}
    (htBar_mem : ∀ i, tBar i ∈ Ct)
    (htBar_feas : ∀ i j : n, i ≠ j → D ^ 2 + α_t ≤ gSurr tBar i j)
    (htBar_max : ∀ t : n → EuclideanSpace ℝ (Fin 2), ∀ α : ℝ,
      (∀ i, t i ∈ Ct) → (∀ i j : n, i ≠ j → D ^ 2 + α ≤ gSurr t i j) → α ≤ α_t)
    (hrBar_mem : ∀ j, rBar j ∈ Cr)
    (hrBar_feas : ∀ i j : m, i ≠ j → D ^ 2 + α_r ≤ hSurr rBar i j)
    (hrBar_max : ∀ r : m → EuclideanSpace ℝ (Fin 2), ∀ α : ℝ,
      (∀ j, r j ∈ Cr) → (∀ i j : m, i ≠ j → D ^ 2 + α ≤ hSurr r i j) → α ≤ α_r)
    (hQCur_psd : QCur.PosSemidef) (hQCur_tr : QCur.trace.re ≤ P) :
    ((∀ i, tBar i ∈ Ct) ∧ (∀ j, rBar j ∈ Cr) ∧ QCur.PosSemidef ∧ QCur.trace.re ≤ P ∧
      (∀ i j : n, i ≠ j → D ^ 2 + min α_t α_r ≤ gSurr tBar i j) ∧
      (∀ i j : m, i ≠ j → D ^ 2 + min α_t α_r ≤ hSurr rBar i j)) ∧
      (∀ (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
        (Q : Matrix n n ℂ) (α : ℝ),
        (∀ i, t i ∈ Ct) → (∀ j, r j ∈ Cr) → Q.PosSemidef → Q.trace.re ≤ P →
        (∀ i j : n, i ≠ j → D ^ 2 + α ≤ gSurr t i j) →
        (∀ i j : m, i ≠ j → D ^ 2 + α ≤ hSurr r i j) →
        α ≤ min α_t α_r) := by
  refine ⟨⟨htBar_mem, hrBar_mem, hQCur_psd, hQCur_tr, ?_, ?_⟩, ?_⟩
  · intro i j hij
    linarith [min_le_left α_t α_r, htBar_feas i j hij]
  · intro i j hij
    linarith [min_le_right α_t α_r, hrBar_feas i j hij]
  · intro t r Q α ht hr _ _ hg hh
    exact le_min (htBar_max t α ht hg) (hrBar_max r α hr hh)

/-- Concrete Problem (13) parallel decomposition into Subproblems
(16)–(18), instantiated
explicitly on the separation surrogates `sepSurrogate` (eq. (12d)–(12e)) and the transmit
covariance constraints `Q.PosSemidef ∧ Q.trace.re ≤ P`. -/
theorem surrogateProblem1_general_maximizer_iff [Fintype m] [Fintype n]
    (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (D P : ℝ)
    (τ_g : n → n → ℝ) (τ_h : m → m → ℝ)
    (tCur : n → EuclideanSpace ℝ (Fin 2)) (rCur : m → EuclideanSpace ℝ (Fin 2))
    (at_t : ℝ) (bt_t : n → EuclideanSpace ℝ (Fin 2)) (ct_t : ℝ)
    (ar_t : ℝ) (br_t : m → EuclideanSpace ℝ (Fin 2)) (cr_t : ℝ)
    (aQ_t : ℝ) (BQ_t : Matrix n n ℂ) (cQ_t : ℝ) (s_t : ℝ)
    {tBar : n → EuclideanSpace ℝ (Fin 2)} {rBar : m → EuclideanSpace ℝ (Fin 2)}
    {QBar : Matrix n n ℂ}
    (htBar_mem : ∀ i, tBar i ∈ Ct)
    (htBar_sep : ∀ i j : n, i ≠ j →
      D ^ 2 ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (tBar i) (tBar j))
    (hrBar_mem : ∀ j, rBar j ∈ Cr)
    (hrBar_sep : ∀ i j : m, i ≠ j →
      D ^ 2 ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (rBar i) (rBar j))
    (hQBar_psd : QBar.PosSemidef) (hQBar_tr : QBar.trace.re ≤ P) :
    (∀ t r Q,
      (∀ i, t i ∈ Ct) → (∀ i j : n, i ≠ j →
        D ^ 2 ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j)) →
      (∀ j, r j ∈ Cr) → (∀ i j : m, i ≠ j →
        D ^ 2 ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j)) →
      Q.PosSemidef → Q.trace.re ≤ P →
      totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t t r Q ≤
        totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t
          tBar rBar QBar) ↔
      (∀ t, (∀ i, t i ∈ Ct) →
        (∀ i j : n, i ≠ j → D ^ 2 ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j)) →
        posQuadraticSurrogate at_t bt_t ct_t t ≤ posQuadraticSurrogate at_t bt_t ct_t tBar) ∧
      (∀ r, (∀ j, r j ∈ Cr) →
        (∀ i j : m, i ≠ j → D ^ 2 ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j)) →
        posQuadraticSurrogate ar_t br_t cr_t r ≤ posQuadraticSurrogate ar_t br_t cr_t rBar) ∧
      (∀ Q, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ_t BQ_t cQ_t Q ≤ covQuadraticSurrogate aQ_t BQ_t cQ_t QBar) := by
  have hiff := surrogateProblem1_maximizer_iff at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t
    (FeasT := fun t ↦ (∀ i, t i ∈ Ct) ∧
      (∀ i j : n, i ≠ j → D ^ 2 ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j)))
    (FeasR := fun r ↦ (∀ j, r j ∈ Cr) ∧
      (∀ i j : m, i ≠ j → D ^ 2 ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j)))
    (FeasQ := fun Q ↦ Q.PosSemidef ∧ Q.trace.re ≤ P)
    ⟨htBar_mem, htBar_sep⟩ ⟨hrBar_mem, hrBar_sep⟩ ⟨hQBar_psd, hQBar_tr⟩
  simpa only [and_imp] using hiff

/-- Concrete simplified-mode parallel decomposition (Section IV-B, eqs. (24)–(25) and (18)) on
per-antenna movement regions `Ct : n → Set _` and `Cr : m → Set _`. -/
theorem surrogateProblem1_simplified_maximizer_iff [Fintype m] [Fintype n]
    (Ct : n → Set (EuclideanSpace ℝ (Fin 2))) (Cr : m → Set (EuclideanSpace ℝ (Fin 2))) (P : ℝ)
    (at_t : ℝ) (bt_t : n → EuclideanSpace ℝ (Fin 2)) (ct_t : ℝ)
    (ar_t : ℝ) (br_t : m → EuclideanSpace ℝ (Fin 2)) (cr_t : ℝ)
    (aQ_t : ℝ) (BQ_t : Matrix n n ℂ) (cQ_t : ℝ) (s_t : ℝ)
    {tBar : n → EuclideanSpace ℝ (Fin 2)} {rBar : m → EuclideanSpace ℝ (Fin 2)}
    {QBar : Matrix n n ℂ}
    (htBar : ∀ i, tBar i ∈ Ct i) (hrBar : ∀ j, rBar j ∈ Cr j)
    (hQBar_psd : QBar.PosSemidef) (hQBar_tr : QBar.trace.re ≤ P) :
    (∀ t r Q, (∀ i, t i ∈ Ct i) → (∀ j, r j ∈ Cr j) → Q.PosSemidef → Q.trace.re ≤ P →
      totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t t r Q ≤
        totalSurrogateObjective at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t
          tBar rBar QBar) ↔
      (∀ t, (∀ i, t i ∈ Ct i) →
        posQuadraticSurrogate at_t bt_t ct_t t ≤ posQuadraticSurrogate at_t bt_t ct_t tBar) ∧
      (∀ r, (∀ j, r j ∈ Cr j) →
        posQuadraticSurrogate ar_t br_t cr_t r ≤ posQuadraticSurrogate ar_t br_t cr_t rBar) ∧
      (∀ Q, Q.PosSemidef → Q.trace.re ≤ P →
        covQuadraticSurrogate aQ_t BQ_t cQ_t Q ≤ covQuadraticSurrogate aQ_t BQ_t cQ_t QBar) := by
  have hiff := surrogateProblem1_maximizer_iff at_t bt_t ct_t ar_t br_t cr_t aQ_t BQ_t cQ_t s_t
    (FeasT := fun t ↦ ∀ i, t i ∈ Ct i)
    (FeasR := fun r ↦ ∀ j, r j ∈ Cr j)
    (FeasQ := fun Q ↦ Q.PosSemidef ∧ Q.trace.re ≤ P)
    htBar hrBar ⟨hQBar_psd, hQBar_tr⟩
  simpa only [and_imp] using hiff

/-- Concrete Problem (14) parallel decomposition into Subproblems
(20)–(22) instantiated explicitly on `sepSurrogate` (eq. (12d)–(12e)). -/
theorem surrogateProblem2_general_maximizer_of_subproblems [Fintype n]
    (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (D P : ℝ)
    (τ_g : n → n → ℝ) (τ_h : m → m → ℝ)
    (tCur : n → EuclideanSpace ℝ (Fin 2)) (rCur : m → EuclideanSpace ℝ (Fin 2))
    {tBar : n → EuclideanSpace ℝ (Fin 2)} {rBar : m → EuclideanSpace ℝ (Fin 2)}
    {QCur : Matrix n n ℂ} {α_t α_r : ℝ}
    (htBar_mem : ∀ i, tBar i ∈ Ct)
    (htBar_feas : ∀ i j : n, i ≠ j →
      D ^ 2 + α_t ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (tBar i) (tBar j))
    (htBar_max : ∀ t : n → EuclideanSpace ℝ (Fin 2), ∀ α : ℝ,
      (∀ i, t i ∈ Ct) →
      (∀ i j : n, i ≠ j → D ^ 2 + α ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j)) →
      α ≤ α_t)
    (hrBar_mem : ∀ j, rBar j ∈ Cr)
    (hrBar_feas : ∀ i j : m, i ≠ j →
      D ^ 2 + α_r ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (rBar i) (rBar j))
    (hrBar_max : ∀ r : m → EuclideanSpace ℝ (Fin 2), ∀ α : ℝ,
      (∀ j, r j ∈ Cr) →
      (∀ i j : m, i ≠ j → D ^ 2 + α ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j)) →
      α ≤ α_r)
    (hQCur_psd : QCur.PosSemidef) (hQCur_tr : QCur.trace.re ≤ P) :
    ((∀ i, tBar i ∈ Ct) ∧ (∀ j, rBar j ∈ Cr) ∧ QCur.PosSemidef ∧ QCur.trace.re ≤ P ∧
      (∀ i j : n, i ≠ j →
        D ^ 2 + min α_t α_r ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (tBar i) (tBar j)) ∧
      (∀ i j : m, i ≠ j →
        D ^ 2 + min α_t α_r ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (rBar i) (rBar j))) ∧
      (∀ (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
        (Q : Matrix n n ℂ) (α : ℝ),
        (∀ i, t i ∈ Ct) → (∀ j, r j ∈ Cr) → Q.PosSemidef → Q.trace.re ≤ P →
        (∀ i j : n, i ≠ j → D ^ 2 + α ≤ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j)) →
        (∀ i j : m, i ≠ j → D ^ 2 + α ≤ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j)) →
        α ≤ min α_t α_r) :=
  surrogateProblem2_maximizer_of_subproblems Ct Cr D P
    (fun t i j ↦ sepSurrogate (τ_g i j) (tCur i) (tCur j) (t i) (t j))
    (fun r i j ↦ sepSurrogate (τ_h i j) (rCur i) (rCur j) (r i) (r j))
    htBar_mem htBar_feas htBar_max hrBar_mem hrBar_feas hrBar_max hQCur_psd hQCur_tr

end

end Papers.arxiv_2308_06720
