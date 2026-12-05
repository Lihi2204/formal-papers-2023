module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diptimayee Jena and Salila Dutta,
"Fractional ordered Euler Riesz difference sequence spaces" (listed in source metadata as
"Fractional ordered Euler Riesz sequence space"), arXiv:2301.05828,
https://arxiv.org/abs/2301.05828v1. Original paper copyright (c) 2023 Diptimayee Jena and Salila
Dutta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.RingTheory.Binomial

/-!
# Fractional Ordered Euler-Riesz Difference Matrices and Linear Transforms

This module formalizes the Riesz partial sums, the fractional difference matrix
$\Delta^{(\tau)}$, the Euler-Riesz matrix $\tilde{B}$ and its inverse, the fractional ordered
Euler-Riesz matrix $\tilde{B}^{(\tau)} = \tilde{B} \Delta^{(\tau)}$ and its explicit inverse
$(\tilde{B}^{(\tau)})^{-1} = \Delta^{(-\tau)} \tilde{B}^{-1}$, the Gamma-quotient bridge
between `Ring.choose` and `Real.gammaChoose`, and the induced linear equivalence
$x \mapsto \tilde{B}^{(\tau)} x$ on $\mathbb{R}^{\mathbb{N}}$.

## Main declarations

* `rieszPartialSum`, `rieszPartialSum_pos`: Riesz partial sums
  $Q_n = \sum_{k=0}^n q_k$ and strict positivity for strictly positive weights.
* `fracDiffMatrix`, `isTriangleMatrix_fracDiffMatrix`, `triMatrixMul_fracDiffMatrix`,
  `triMatrixMul_fracDiffMatrix_neg_right`, `triMatrixMul_fracDiffMatrix_neg_left`,
  `triMatrixInv_fracDiffMatrix`: fractional difference matrix $\Delta^{(\tau)}$, composition law
  $\Delta^{(\alpha)} \Delta^{(\beta)} = \Delta^{(\alpha + \beta)}$ via Chu–Vandermonde, and
  explicit inverse $\Delta^{(-\tau)}$.
* `ringChoose_eq_gammaChoose`, `fracDiffMatrix_eq_gammaQuotient`: identification of
  `Ring.choose` with `Real.gammaChoose` away from negative integer poles and the Gamma-quotient
  representation of $\Delta^{(\tau)}$.
* `eulerRieszMatrix`, `eulerRieszInvMatrix`, `isTriangleMatrix_eulerRieszMatrix`,
  `triMatrixMul_eulerRieszMatrix_inv_right`, `triMatrixMul_eulerRieszMatrix_inv_left`,
  `triMatrixInv_eulerRieszMatrix`: Euler-Riesz triangle matrix $\tilde{B}$ and its two-sided
  triangular inverse.
* `eulerRieszFracMatrix`, `eulerRieszFracInvMatrix`, `eulerRieszFracMatrix_eq_triMatrixMul`,
  `eulerRieszFracInvMatrix_eq_triMatrixMul`, `isTriangleMatrix_eulerRieszFracMatrix`,
  `triMatrixMul_eulerRieszFracMatrix_inv_right`, `triMatrixMul_eulerRieszFracMatrix_inv_left`,
  `triMatrixInv_eulerRieszFracMatrix`, `eulerRieszFracMatrix_eq_gammaQuotient`,
  `eulerRieszFracInvMatrix_eq_gammaQuotient`: fractional ordered Euler-Riesz matrix
  $\tilde{B}^{(\tau)} = \tilde{B}\Delta^{(\tau)}$, its explicit inverse
  $\Delta^{(-\tau)}\tilde{B}^{-1}$, and Gamma-quotient expressions.
* `eulerRieszFracLM`, `eulerRieszFracEquiv`: linear operator and linear automorphism on `ℕ → ℝ`
  induced by $\tilde{B}^{(\tau)}$.

## Source correspondence

* `main.tex` (Sections 1–2):
  - `\label{1.2}`, `\label{1.3}`: fractional difference operators $\Delta^{(\tau)}$ and
    $\Delta^{(-\tau)}$ (`fracDiffMatrix`, `ringChoose_eq_gammaChoose`,
    `fracDiffMatrix_eq_gammaQuotient`).
  - `\label{1.1}`: inverse of the fractional difference matrix
    (`triMatrixMul_fracDiffMatrix_neg_right`, `triMatrixMul_fracDiffMatrix_neg_left`,
    `triMatrixInv_fracDiffMatrix`).
  - `\label{2}`: Euler-Riesz matrix $\tilde{B}$ and its inverse (`rieszPartialSum`,
    `eulerRieszMatrix`, `eulerRieszInvMatrix`, `isTriangleMatrix_eulerRieszMatrix`,
    `triMatrixMul_eulerRieszMatrix_inv_right`, `triMatrixMul_eulerRieszMatrix_inv_left`,
    `triMatrixInv_eulerRieszMatrix`).
  - `\label{2.1}`, `\label{*}`: fractional ordered Euler-Riesz matrix $\tilde{B}^{(\tau)}$
    (`eulerRieszFracMatrix`, `eulerRieszFracMatrix_eq_triMatrixMul`,
    `isTriangleMatrix_eulerRieszFracMatrix`, `eulerRieszFracMatrix_eq_gammaQuotient`).
  - `\label{4}`: inverse of $\tilde{B}^{(\tau)}$ (`eulerRieszFracInvMatrix`,
    `eulerRieszFracInvMatrix_eq_triMatrixMul`,
    `triMatrixMul_eulerRieszFracMatrix_inv_right`,
    `triMatrixMul_eulerRieszFracMatrix_inv_left`, `triMatrixInv_eulerRieszFracMatrix`,
    `eulerRieszFracInvMatrix_eq_gammaQuotient`).
  - `\label{3.1}`, `\label{3.5}`: forward and inverse coordinate transforms and
    linearity (`matrixTransform_eulerRieszFracMatrix_apply`,
    `matrixTransform_eulerRieszFracInvMatrix_apply`, `eulerRieszFracLM`, `eulerRieszFracEquiv`).

## Formalization notes

* In `\label{*}`, the displayed matrix uses 1-based row and column indexing ($n, k \ge 1$) with
  $Q_1 = q_1$ in the $(1, 1)$-entry $\frac{1}{2}$, whereas `\label{2.1}` uses 0-based indexing
  ($0 \le k \le n$, giving $(0, 0)$-entry $q_0 / Q_0 = 1$ when $Q_0 = q_0$).
* In `\label{3.2}` and the Remark following `\label{3.5}`, the notation $\tilde{B}^{(-\tau)}$
  denotes the inverse matrix $(\tilde{B}^{(\tau)})^{-1} = \Delta^{(-\tau)}\tilde{B}^{-1}$
  (`eulerRieszFracInvMatrix`), rather than the matrix `\label{2.1}` evaluated at $-\tau$
  (`eulerRieszFracMatrix (-τ) q Q = \tilde{B} \Delta^{(-\tau)}`).
* At positive integer orders $\tau \in \mathbb{N}^+$, $\Gamma(-\tau + 1)$ vanishes at a pole
  while `Ring.choose (-τ)` remains finite and preserves invertibility across all
  $\tau \in \mathbb{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2301_05828

open SequenceSpace
open scoped Nat

/-! ### Private algebraic and summation helpers -/

private theorem eq_triMatrixInv_of_triMatrixMul_right {T S : ℕ → ℕ → ℝ}
    (hT : IsTriangleMatrix T) (hTS : triMatrixMul T S = idMatrix) : triMatrixInv T = S := by
  have hT_tri : IsLowerTriangularMatrix T := ((isTriangleMatrix_def T).1 hT).1
  have hinv_tri : IsLowerTriangularMatrix (triMatrixInv T) :=
    ((isTriangleMatrix_def _).1 hT.triMatrixInv_isTriangleMatrix).1
  calc triMatrixInv T
      = triMatrixMul (triMatrixInv T) idMatrix := hinv_tri.triMatrixMul_id_right.symm
    _ = triMatrixMul (triMatrixInv T) (triMatrixMul T S) := by rw [hTS]
    _ = triMatrixMul (triMatrixMul (triMatrixInv T) T) S := (triMatrixMul_assoc hT_tri).symm
    _ = triMatrixMul idMatrix S := by rw [hT.triMatrixMul_triMatrixInv_left]
    _ = S := triMatrixMul_id_left S

private lemma sum_range_mul_eq_sum_Icc {T U : ℕ → ℕ → ℝ} (hU : IsLowerTriangularMatrix U)
    {n k : ℕ} :
    ∑ j ∈ Finset.range (n + 1), T n j * U j k = ∑ j ∈ Finset.Icc k n, T n j * U j k := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hjn ↦ ?_)
  · simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
    exact hj.2
  · have hjk : j < k := by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj hjn
      omega
    rw [(isLowerTriangularMatrix_def U).1 hU j k hjk, mul_zero]

private lemma sum_Icc_eq_sum_range_add {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n, f j = ∑ m ∈ Finset.range (n - k + 1), f (k + m) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [show n + 1 - k = n - k + 1 by omega]

/-! ### Section 1: Riesz partial sums -/

section RieszPartialSum

/-- The `n`-th Riesz partial sum `Q_n = ∑_{k = 0}^n q_k` of a weight sequence `q`. -/
noncomputable def rieszPartialSum (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), q k

theorem rieszPartialSum_def (q : ℕ → ℝ) (n : ℕ) :
    rieszPartialSum q n = ∑ k ∈ Finset.range (n + 1), q k := (rfl)

@[simp]
theorem rieszPartialSum_zero (q : ℕ → ℝ) : rieszPartialSum q 0 = q 0 := by
  simp [rieszPartialSum_def]

theorem rieszPartialSum_succ (q : ℕ → ℝ) (n : ℕ) :
    rieszPartialSum q (n + 1) = rieszPartialSum q n + q (n + 1) := by
  simp [rieszPartialSum_def, Finset.sum_range_succ]

/-- Every Riesz partial sum of a strictly positive sequence is strictly positive. -/
theorem rieszPartialSum_pos {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (n : ℕ) :
    0 < rieszPartialSum q n :=
  Finset.sum_pos (fun k _ ↦ hq k) ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩

/-- Every Riesz partial sum of a strictly positive sequence is nonzero. -/
theorem rieszPartialSum_ne_zero {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (n : ℕ) :
    rieszPartialSum q n ≠ 0 :=
  (rieszPartialSum_pos hq n).ne'

end RieszPartialSum

/-! ### Section 2: Fractional difference matrix `Δ^(τ)` -/

section FracDiffMatrix

/-- The fractional difference matrix `Δ^(τ)` with entries
`(Δ^(τ))_{n,k} = (-1)^(n - k) * Ring.choose τ (n - k)` for `k ≤ n` and `0` for `k > n`. -/
noncomputable def fracDiffMatrix (τ : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (-1 : ℝ) ^ (n - k) * Ring.choose τ (n - k) else 0

theorem fracDiffMatrix_def (τ : ℝ) (n k : ℕ) :
    fracDiffMatrix τ n k = if k ≤ n then (-1 : ℝ) ^ (n - k) * Ring.choose τ (n - k) else 0 :=
  (rfl)

theorem fracDiffMatrix_apply_of_le (τ : ℝ) {n k : ℕ} (h : k ≤ n) :
    fracDiffMatrix τ n k = (-1 : ℝ) ^ (n - k) * Ring.choose τ (n - k) :=
  ite_eq_left h

@[simp]
theorem fracDiffMatrix_apply_of_gt (τ : ℝ) {n k : ℕ} (h : n < k) :
    fracDiffMatrix τ n k = 0 :=
  ite_eq_right (not_le.2 h)

@[simp]
theorem fracDiffMatrix_diag (τ : ℝ) (n : ℕ) : fracDiffMatrix τ n n = 1 := by
  rw [fracDiffMatrix_apply_of_le τ le_rfl, Nat.sub_self, pow_zero, Ring.choose_zero_right,
    one_mul]

/-- At order `τ = 0`, the fractional difference matrix reduces to the identity matrix. -/
theorem fracDiffMatrix_zero : fracDiffMatrix 0 = (idMatrix : ℕ → ℕ → ℝ) := by
  ext n k
  rw [fracDiffMatrix_def, idMatrix_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, Ring.choose_zero_ite]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hsub : n - k ≠ 0 := by omega
      simp [hnk, hsub]
  · have hne : n ≠ k := by omega
    simp [hkn, hne]

/-- The fractional difference matrix `Δ^(τ)` is lower-triangular. -/
theorem isLowerTriangularMatrix_fracDiffMatrix (τ : ℝ) :
    IsLowerTriangularMatrix (fracDiffMatrix τ) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ fracDiffMatrix_apply_of_gt τ h

/-- The fractional difference matrix `Δ^(τ)` is a triangle matrix for every `τ : ℝ`. -/
theorem isTriangleMatrix_fracDiffMatrix (τ : ℝ) : IsTriangleMatrix (fracDiffMatrix τ) :=
  (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_fracDiffMatrix τ, fun n ↦ by simp⟩

/-- Semigroup composition law `Δ^(α) * Δ^(β) = Δ^(α + β)` via the Chu–Vandermonde identity. -/
theorem triMatrixMul_fracDiffMatrix (α β : ℝ) :
    triMatrixMul (fracDiffMatrix α) (fracDiffMatrix β) = fracDiffMatrix (α + β) := by
  ext n k
  rw [triMatrixMul_apply, fracDiffMatrix_def]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, sum_range_mul_eq_sum_Icc (isLowerTriangularMatrix_fracDiffMatrix β)]
    have hterm : ∀ j ∈ Finset.Icc k n,
        fracDiffMatrix α n j * fracDiffMatrix β j k =
          (-1 : ℝ) ^ (n - k) * (Ring.choose α (n - j) * Ring.choose β (j - k)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [fracDiffMatrix_apply_of_le α hj.2, fracDiffMatrix_apply_of_le β hj.1]
      have hpow : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j - k) = (-1 : ℝ) ^ (n - k) := by
        rw [← pow_add, show n - j + (j - k) = n - k by omega]
      calc (-1 : ℝ) ^ (n - j) * Ring.choose α (n - j) *
            ((-1 : ℝ) ^ (j - k) * Ring.choose β (j - k))
          = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j - k) *
              (Ring.choose α (n - j) * Ring.choose β (j - k)) := by ring
        _ = (-1 : ℝ) ^ (n - k) * (Ring.choose α (n - j) * Ring.choose β (j - k)) := by
            rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_eq_sum_range_add _ hkn]
    congr 1
    rw [Ring.add_choose_eq (n - k) (Commute.all α β), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.choose α i * Ring.choose β j)]
    rw [← Finset.sum_range_reflect (fun m ↦ Ring.choose α m * Ring.choose β (n - k - m))
      (n - k + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [show n - (k + m) = n - k + 1 - 1 - m by omega, show k + m - k = m by omega,
      show n - k - (n - k + 1 - 1 - m) = m by omega]
  · rw [ite_eq_right hkn]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := by rw [Finset.mem_range] at hj; omega
      rw [fracDiffMatrix_apply_of_gt β hjk, mul_zero]

/-- Right-inverse identity `Δ^(τ) * Δ^(-τ) = I` for the fractional difference matrix. -/
theorem triMatrixMul_fracDiffMatrix_neg_right (τ : ℝ) :
    triMatrixMul (fracDiffMatrix τ) (fracDiffMatrix (-τ)) = idMatrix := by
  rw [triMatrixMul_fracDiffMatrix, add_neg_cancel, fracDiffMatrix_zero]

/-- Left-inverse identity `Δ^(-τ) * Δ^(τ) = I` for the fractional difference matrix. -/
theorem triMatrixMul_fracDiffMatrix_neg_left (τ : ℝ) :
    triMatrixMul (fracDiffMatrix (-τ)) (fracDiffMatrix τ) = idMatrix := by
  rw [triMatrixMul_fracDiffMatrix, neg_add_cancel, fracDiffMatrix_zero]

/-- The unique triangular inverse of `Δ^(τ)` is `Δ^(-τ)`. -/
theorem triMatrixInv_fracDiffMatrix (τ : ℝ) :
    triMatrixInv (fracDiffMatrix τ) = fracDiffMatrix (-τ) :=
  eq_triMatrixInv_of_triMatrixMul_right (isTriangleMatrix_fracDiffMatrix τ)
    (triMatrixMul_fracDiffMatrix_neg_right τ)

end FracDiffMatrix

/-! ### Section 3: Gamma-quotient bridge for binomial and fractional-difference entries -/

section GammaBridge

private lemma not_exists_neg_nat_succ_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∃ m : ℕ, α = -((m : ℝ) + 1) := by
  rintro ⟨m, rfl⟩
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma not_exists_neg_nat_succ_neg_of_not_pnat {τ : ℝ} (hτ : ¬ ∃ m : ℕ+, τ = (m : ℝ)) :
    ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1) := by
  rintro ⟨m, hm⟩
  apply hτ
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
  change τ = ((m + 1 : ℕ) : ℝ)
  push_cast
  linarith

private lemma not_exists_neg_nat_succ_of_mem_Ioo {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    (¬ ∃ m : ℕ, τ = -((m : ℝ) + 1)) ∧ (¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1)) := by
  refine ⟨not_exists_neg_nat_succ_of_nonneg h0.le, not_exists_neg_nat_succ_neg_of_not_pnat ?_⟩
  rintro ⟨m, rfl⟩
  have hm : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  linarith

/-- One-step downward recurrence for `Ring.choose`:
`Ring.choose α (k + 1) = (α - k) / (k + 1) * Ring.choose α k`. -/
theorem ringChoose_succ_right (α : ℝ) (k : ℕ) :
    Ring.choose α (k + 1) = (α - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose α k := by
  have h := Ring.choose_smul_choose α (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  change ((k : ℝ) + 1) * Ring.choose α (k + 1) = Ring.choose α k * (α - (k : ℝ)) at h
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hk1]
  linarith

/-- Bridge between algebraic `Ring.choose α k` and analytic `Real.gammaChoose α k` whenever `α`
avoids the poles `-1, -2, …` of `Γ(α + 1)`. -/
theorem ringChoose_eq_gammaChoose {α : ℝ} (hα : ¬ ∃ m : ℕ, α = -((m : ℝ) + 1)) (k : ℕ) :
    Ring.choose α k = Real.gammaChoose α k := by
  have hΓ : Real.Gamma (α + 1) ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hα ⟨m, by linarith⟩
  induction k with
  | zero =>
    rw [Ring.choose_zero_right, Nat.cast_zero, Real.gammaChoose_zero_right hΓ]
  | succ k ih =>
    rw [ringChoose_succ_right, ih, Nat.cast_add, Nat.cast_one]
    by_cases hak : α - (k : ℝ) = 0
    · have hzero : α - ((k : ℝ) + 1) + 1 = 0 := by linarith
      rw [hak, zero_div, zero_mul, Real.gammaChoose_def, hzero, Real.Gamma_zero, mul_zero,
        div_zero]
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      exact (Real.gammaChoose_add_one_right hk1 hak).symm

/-- Nonnegative parameters `0 ≤ α` satisfy `Ring.choose α k = Real.gammaChoose α k`. -/
theorem ringChoose_eq_gammaChoose_of_nonneg {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    Ring.choose α k = Real.gammaChoose α k :=
  ringChoose_eq_gammaChoose (not_exists_neg_nat_succ_of_nonneg hα) k

/-- Any real parameter `τ ∉ ℕ+` satisfies `Ring.choose (-τ) k = Real.gammaChoose (-τ) k`. -/
theorem ringChoose_neg_eq_gammaChoose_of_not_pnat {τ : ℝ} (hτ : ¬ ∃ m : ℕ+, τ = (m : ℝ))
    (k : ℕ) : Ring.choose (-τ) k = Real.gammaChoose (-τ) k :=
  ringChoose_eq_gammaChoose (not_exists_neg_nat_succ_neg_of_not_pnat hτ) k

/-- Proper fractions `0 < τ < 1` satisfy `Ring.choose τ k = Real.gammaChoose τ k`. -/
theorem ringChoose_eq_gammaChoose_of_mem_Ioo {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (k : ℕ) :
    Ring.choose τ k = Real.gammaChoose τ k :=
  ringChoose_eq_gammaChoose (not_exists_neg_nat_succ_of_mem_Ioo h0 h1).1 k

/-- Proper fractions `0 < τ < 1` satisfy `Ring.choose (-τ) k = Real.gammaChoose (-τ) k`. -/
theorem ringChoose_neg_eq_gammaChoose_of_mem_Ioo {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (k : ℕ) :
    Ring.choose (-τ) k = Real.gammaChoose (-τ) k :=
  ringChoose_eq_gammaChoose (not_exists_neg_nat_succ_of_mem_Ioo h0 h1).2 k

/-- Gamma-quotient expression for the fractional difference matrix `Δ^(τ)` whenever `τ` avoids the
poles `-1, -2, …`. -/
theorem fracDiffMatrix_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    (n k : ℕ) :
    fracDiffMatrix τ n k =
      if k ≤ n then
        (-1 : ℝ) ^ (n - k) *
          (Real.Gamma (τ + 1) / (((n - k)! : ℝ) * Real.Gamma (τ - (n - k : ℕ) + 1)))
      else 0 := by
  rw [fracDiffMatrix_def]
  split_ifs with hkn
  · rw [ringChoose_eq_gammaChoose hτ (n - k), Real.gammaChoose_def,
      Real.Gamma_nat_eq_factorial (n - k)]
  · rfl

/-- Coordinate formula for the fractional difference transform
`matrixTransform (fracDiffMatrix τ) x`. -/
theorem matrixTransform_fracDiffMatrix_apply (τ : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    matrixTransform (fracDiffMatrix τ) x k =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * Ring.choose τ i * x (k - i) := by
  rw [(isLowerTriangularMatrix_fracDiffMatrix τ).matrixTransform_apply,
    ← Finset.sum_range_reflect
      (fun i ↦ (-1 : ℝ) ^ i * Ring.choose τ i * x (k - i)) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [fracDiffMatrix_apply_of_le τ hjk, show k + 1 - 1 - j = k - j by omega,
    Nat.sub_sub_self hjk]

/-- Gamma-quotient coordinate formula for `matrixTransform (fracDiffMatrix τ) x` whenever `τ`
avoids `-1, -2, …`. -/
theorem matrixTransform_fracDiffMatrix_apply_gammaQuotient {τ : ℝ}
    (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1)) (x : ℕ → ℝ) (k : ℕ) :
    matrixTransform (fracDiffMatrix τ) x k =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (Real.Gamma (τ + 1) / ((i ! : ℝ) * Real.Gamma (τ - (i : ℝ) + 1))) *
          x (k - i) := by
  rw [matrixTransform_fracDiffMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringChoose_eq_gammaChoose hτ i, Real.gammaChoose_def, Real.Gamma_nat_eq_factorial i]

end GammaBridge

/-! ### Section 4: Euler-Riesz matrix `B̃` and its inverse -/

section EulerRieszMatrix

/-- The Euler-Riesz product matrix `(B̃)_{n,k} = C(n, k) q_k / (2^n Q_n)` for `k ≤ n` and `0`
for `k > n`. -/
noncomputable def eulerRieszMatrix (q Q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (n.choose k : ℝ) * q k / (2 ^ n * Q n) else 0

theorem eulerRieszMatrix_def (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszMatrix q Q n k = if k ≤ n then (n.choose k : ℝ) * q k / (2 ^ n * Q n) else 0 :=
  (rfl)

theorem eulerRieszMatrix_apply_of_le (q Q : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszMatrix q Q n k = (n.choose k : ℝ) * q k / (2 ^ n * Q n) :=
  ite_eq_left h

@[simp]
theorem eulerRieszMatrix_apply_of_gt (q Q : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszMatrix q Q n k = 0 :=
  ite_eq_right (not_le.2 h)

@[simp]
theorem eulerRieszMatrix_diag (q Q : ℕ → ℝ) (n : ℕ) :
    eulerRieszMatrix q Q n n = q n / (2 ^ n * Q n) := by
  rw [eulerRieszMatrix_apply_of_le q Q le_rfl, Nat.choose_self, Nat.cast_one, one_mul]

/-- The explicit inverse Euler-Riesz matrix
`(B̃⁻¹)_{n,k} = (-1)^(n - k) * C(n, k) * (Q_k * 2^k / q_n)` for `k ≤ n` and `0` for `k > n`. -/
noncomputable def eulerRieszInvMatrix (q Q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (Q k * 2 ^ k / q n) else 0

theorem eulerRieszInvMatrix_def (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszInvMatrix q Q n k =
      if k ≤ n then (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (Q k * 2 ^ k / q n) else 0 :=
  (rfl)

theorem eulerRieszInvMatrix_apply_of_le (q Q : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszInvMatrix q Q n k = (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (Q k * 2 ^ k / q n) :=
  ite_eq_left h

@[simp]
theorem eulerRieszInvMatrix_apply_of_gt (q Q : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszInvMatrix q Q n k = 0 :=
  ite_eq_right (not_le.2 h)

@[simp]
theorem eulerRieszInvMatrix_diag (q Q : ℕ → ℝ) (n : ℕ) :
    eulerRieszInvMatrix q Q n n = Q n * 2 ^ n / q n := by
  rw [eulerRieszInvMatrix_apply_of_le q Q le_rfl, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul]

/-- The Euler-Riesz matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_eulerRieszMatrix (q Q : ℕ → ℝ) :
    IsLowerTriangularMatrix (eulerRieszMatrix q Q) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ eulerRieszMatrix_apply_of_gt q Q h

/-- The explicit inverse Euler-Riesz matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_eulerRieszInvMatrix (q Q : ℕ → ℝ) :
    IsLowerTriangularMatrix (eulerRieszInvMatrix q Q) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ eulerRieszInvMatrix_apply_of_gt q Q h

/-- The Euler-Riesz matrix is a triangle matrix whenever `q_k ≠ 0` and `Q_k ≠ 0` for all `k`. -/
theorem isTriangleMatrix_eulerRieszMatrix {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    IsTriangleMatrix (eulerRieszMatrix q Q) := by
  refine (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_eulerRieszMatrix q Q, fun n ↦ ?_⟩
  rw [eulerRieszMatrix_diag]
  exact div_ne_zero (hq n) (mul_ne_zero (pow_ne_zero n two_ne_zero) (hQ n))

/-- The explicit inverse Euler-Riesz matrix is a triangle matrix whenever `q_k ≠ 0` and `Q_k ≠ 0`
for all `k`. -/
theorem isTriangleMatrix_eulerRieszInvMatrix {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0)
    (hQ : ∀ k, Q k ≠ 0) : IsTriangleMatrix (eulerRieszInvMatrix q Q) := by
  refine (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_eulerRieszInvMatrix q Q, fun n ↦ ?_⟩
  rw [eulerRieszInvMatrix_diag]
  exact div_ne_zero (mul_ne_zero (hQ n) (pow_ne_zero n two_ne_zero)) (hq n)

/-- Right-inverse identity `B̃ * B̃⁻¹ = I` for the Euler-Riesz matrix. -/
theorem triMatrixMul_eulerRieszMatrix_inv_right {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0)
    (hQ : ∀ k, Q k ≠ 0) :
    triMatrixMul (eulerRieszMatrix q Q) (eulerRieszInvMatrix q Q) = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  by_cases hkn : k ≤ n
  · rw [sum_range_mul_eq_sum_Icc (isLowerTriangularMatrix_eulerRieszInvMatrix q Q)]
    have hterm : ∀ j ∈ Finset.Icc k n,
        eulerRieszMatrix q Q n j * eulerRieszInvMatrix q Q j k =
          (n.choose k : ℝ) * (Q k * 2 ^ k / (2 ^ n * Q n)) *
            ((-1 : ℝ) ^ (j - k) * ((n - k).choose (j - k) : ℝ)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [eulerRieszMatrix_apply_of_le q Q hj.2, eulerRieszInvMatrix_apply_of_le q Q hj.1]
      have hch : (n.choose j : ℝ) * (j.choose k : ℝ) =
          (n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ) := by
        exact_mod_cast Nat.choose_mul hj.1
      have hqj : q j ≠ 0 := hq j
      calc ((n.choose j : ℝ) * q j / (2 ^ n * Q n)) *
            ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (Q k * 2 ^ k / q j))
          = ((n.choose j : ℝ) * (j.choose k : ℝ)) * (q j / q j) *
              (Q k * 2 ^ k / (2 ^ n * Q n)) * (-1 : ℝ) ^ (j - k) := by ring
        _ = (n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ) * 1 *
              (Q k * 2 ^ k / (2 ^ n * Q n)) * (-1 : ℝ) ^ (j - k) := by
            rw [hch, div_self hqj]
        _ = (n.choose k : ℝ) * (Q k * 2 ^ k / (2 ^ n * Q n)) *
              ((-1 : ℝ) ^ (j - k) * ((n - k).choose (j - k) : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_eq_sum_range_add _ hkn]
    have hsum : ∑ m ∈ Finset.range (n - k + 1),
        (-1 : ℝ) ^ m * ((n - k).choose m : ℝ) =
        if n - k = 0 then (1 : ℝ) else 0 := by
      have hint : (∑ m ∈ Finset.range (n - k + 1), ((-1) ^ m * (n - k).choose m : ℤ)) =
          if n - k = 0 then 1 else 0 := Int.alternating_sum_range_choose
      have hcast := congrArg (Int.cast (R := ℝ)) hint
      push_cast at hcast
      simpa using hcast
    have hsimp : ∀ m ∈ Finset.range (n - k + 1),
        (-1 : ℝ) ^ (k + m - k) * ((n - k).choose (k + m - k) : ℝ) =
          (-1 : ℝ) ^ m * ((n - k).choose m : ℝ) := fun m _ ↦ by
      rw [Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl hsimp, hsum]
    by_cases hnk : n = k
    · subst hnk
      have hQn : Q n ≠ 0 := hQ n
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      simp only [Nat.sub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
      rw [mul_comm (Q n) (2 ^ n)]
      exact div_self (mul_ne_zero h2n hQn)
    · have hsub : n - k ≠ 0 := by omega
      simp [hnk, hsub]
  · have hnk : n < k := by omega
    rw [ite_eq_right hnk.ne]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := by rw [Finset.mem_range] at hj; omega
      rw [eulerRieszInvMatrix_apply_of_gt q Q hjk, mul_zero]

/-- The unique triangular inverse of the Euler-Riesz matrix is `eulerRieszInvMatrix`. -/
theorem triMatrixInv_eulerRieszMatrix {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    triMatrixInv (eulerRieszMatrix q Q) = eulerRieszInvMatrix q Q :=
  eq_triMatrixInv_of_triMatrixMul_right (isTriangleMatrix_eulerRieszMatrix hq hQ)
    (triMatrixMul_eulerRieszMatrix_inv_right hq hQ)

/-- Left-inverse identity `B̃⁻¹ * B̃ = I` for the Euler-Riesz matrix. -/
theorem triMatrixMul_eulerRieszMatrix_inv_left {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0)
    (hQ : ∀ k, Q k ≠ 0) :
    triMatrixMul (eulerRieszInvMatrix q Q) (eulerRieszMatrix q Q) = idMatrix := by
  rw [← triMatrixInv_eulerRieszMatrix hq hQ]
  exact (isTriangleMatrix_eulerRieszMatrix hq hQ).triMatrixMul_triMatrixInv_left

end EulerRieszMatrix

/-! ### Section 5: Fractional ordered Euler-Riesz matrix `B̃^(τ)` and its inverse -/

section EulerRieszFracMatrix

/-- The fractional ordered Euler-Riesz matrix `B̃^(τ) = B̃ * Δ^(τ)`. -/
noncomputable def eulerRieszFracMatrix (τ : ℝ) (q Q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    ∑ i ∈ Finset.Icc k n,
      (-1 : ℝ) ^ (i - k) * (n.choose i : ℝ) * Ring.choose τ (i - k) * (q i / (2 ^ n * Q n))
  else 0

theorem eulerRieszFracMatrix_def (τ : ℝ) (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszFracMatrix τ q Q n k =
      if k ≤ n then
        ∑ i ∈ Finset.Icc k n,
          (-1 : ℝ) ^ (i - k) * (n.choose i : ℝ) * Ring.choose τ (i - k) * (q i / (2 ^ n * Q n))
      else 0 := (rfl)

theorem eulerRieszFracMatrix_apply_of_le (τ : ℝ) (q Q : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszFracMatrix τ q Q n k =
      ∑ i ∈ Finset.Icc k n,
        (-1 : ℝ) ^ (i - k) * (n.choose i : ℝ) * Ring.choose τ (i - k) * (q i / (2 ^ n * Q n)) :=
  ite_eq_left h

@[simp]
theorem eulerRieszFracMatrix_apply_of_gt (τ : ℝ) (q Q : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszFracMatrix τ q Q n k = 0 :=
  ite_eq_right (not_le.2 h)

@[simp]
theorem eulerRieszFracMatrix_diag (τ : ℝ) (q Q : ℕ → ℝ) (n : ℕ) :
    eulerRieszFracMatrix τ q Q n n = q n / (2 ^ n * Q n) := by
  rw [eulerRieszFracMatrix_apply_of_le τ q Q le_rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, Ring.choose_zero_right, one_mul,
    one_mul, one_mul]

/-- The explicit inverse of the fractional ordered Euler-Riesz matrix:
`(B̃^(τ))⁻¹ = Δ^(-τ) * B̃⁻¹`. -/
noncomputable def eulerRieszFracInvMatrix (τ : ℝ) (q Q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    ∑ j ∈ Finset.Icc k n,
      (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) * (2 ^ k * Q k / q j)
  else 0

theorem eulerRieszFracInvMatrix_def (τ : ℝ) (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszFracInvMatrix τ q Q n k =
      if k ≤ n then
        ∑ j ∈ Finset.Icc k n,
          (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) * (2 ^ k * Q k / q j)
      else 0 := (rfl)

theorem eulerRieszFracInvMatrix_apply_of_le (τ : ℝ) (q Q : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    eulerRieszFracInvMatrix τ q Q n k =
      ∑ j ∈ Finset.Icc k n,
        (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) * (2 ^ k * Q k / q j) :=
  ite_eq_left h

@[simp]
theorem eulerRieszFracInvMatrix_apply_of_gt (τ : ℝ) (q Q : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    eulerRieszFracInvMatrix τ q Q n k = 0 :=
  ite_eq_right (not_le.2 h)

@[simp]
theorem eulerRieszFracInvMatrix_diag (τ : ℝ) (q Q : ℕ → ℝ) (n : ℕ) :
    eulerRieszFracInvMatrix τ q Q n n = 2 ^ n * Q n / q n := by
  rw [eulerRieszFracInvMatrix_apply_of_le τ q Q le_rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, Ring.choose_zero_right, one_mul,
    one_mul, one_mul]

/-- The fractional ordered Euler-Riesz matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_eulerRieszFracMatrix (τ : ℝ) (q Q : ℕ → ℝ) :
    IsLowerTriangularMatrix (eulerRieszFracMatrix τ q Q) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ eulerRieszFracMatrix_apply_of_gt τ q Q h

/-- The explicit inverse fractional ordered Euler-Riesz matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_eulerRieszFracInvMatrix (τ : ℝ) (q Q : ℕ → ℝ) :
    IsLowerTriangularMatrix (eulerRieszFracInvMatrix τ q Q) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ eulerRieszFracInvMatrix_apply_of_gt τ q Q h

/-- Factorization `B̃^(τ) = B̃ * Δ^(τ)` as a triangular matrix product. -/
theorem eulerRieszFracMatrix_eq_triMatrixMul (τ : ℝ) (q Q : ℕ → ℝ) :
    eulerRieszFracMatrix τ q Q = triMatrixMul (eulerRieszMatrix q Q) (fracDiffMatrix τ) := by
  ext n k
  rw [eulerRieszFracMatrix_def, triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, sum_range_mul_eq_sum_Icc (isLowerTriangularMatrix_fracDiffMatrix τ)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [eulerRieszMatrix_apply_of_le q Q hi.2, fracDiffMatrix_apply_of_le τ hi.1]
    ring
  · rw [ite_eq_right hkn]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < k := by rw [Finset.mem_range] at hi; omega
      rw [fracDiffMatrix_apply_of_gt τ hik, mul_zero]

/-- Factorization `(B̃^(τ))⁻¹ = Δ^(-τ) * B̃⁻¹` as a triangular matrix product. -/
theorem eulerRieszFracInvMatrix_eq_triMatrixMul (τ : ℝ) (q Q : ℕ → ℝ) :
    eulerRieszFracInvMatrix τ q Q =
      triMatrixMul (fracDiffMatrix (-τ)) (eulerRieszInvMatrix q Q) := by
  ext n k
  rw [eulerRieszFracInvMatrix_def, triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, sum_range_mul_eq_sum_Icc (isLowerTriangularMatrix_eulerRieszInvMatrix q Q)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [fracDiffMatrix_apply_of_le (-τ) hj.2, eulerRieszInvMatrix_apply_of_le q Q hj.1]
    have hpow : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j - k) = (-1 : ℝ) ^ (n - k) := by
      rw [← pow_add, show n - j + (j - k) = n - k by omega]
    calc (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) * (2 ^ k * Q k / q j)
        = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j - k) *
            ((j.choose k : ℝ) * Ring.choose (-τ) (n - j) * (2 ^ k * Q k / q j)) := by
          rw [hpow]; ring
      _ = (-1 : ℝ) ^ (n - j) * Ring.choose (-τ) (n - j) *
            ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (Q k * 2 ^ k / q j)) := by ring
  · rw [ite_eq_right hkn]
    symm
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := by rw [Finset.mem_range] at hj; omega
      rw [eulerRieszInvMatrix_apply_of_gt q Q hjk, mul_zero]

/-- At order `τ = 0`, `eulerRieszFracMatrix 0 q Q` reduces to the Euler-Riesz matrix
`eulerRieszMatrix q Q`. -/
theorem eulerRieszFracMatrix_zero (q Q : ℕ → ℝ) :
    eulerRieszFracMatrix 0 q Q = eulerRieszMatrix q Q := by
  rw [eulerRieszFracMatrix_eq_triMatrixMul, fracDiffMatrix_zero]
  exact (isLowerTriangularMatrix_eulerRieszMatrix q Q).triMatrixMul_id_right

/-- At order `τ = 0`, `eulerRieszFracInvMatrix 0 q Q` reduces to `eulerRieszInvMatrix q Q`. -/
theorem eulerRieszFracInvMatrix_zero (q Q : ℕ → ℝ) :
    eulerRieszFracInvMatrix 0 q Q = eulerRieszInvMatrix q Q := by
  rw [eulerRieszFracInvMatrix_eq_triMatrixMul, neg_zero, fracDiffMatrix_zero, triMatrixMul_id_left]

/-- `eulerRieszFracMatrix τ q Q` is a triangle matrix whenever `q_k ≠ 0` and `Q_k ≠ 0` for all
`k`. -/
theorem isTriangleMatrix_eulerRieszFracMatrix (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    IsTriangleMatrix (eulerRieszFracMatrix τ q Q) := by
  rw [eulerRieszFracMatrix_eq_triMatrixMul]
  exact (isTriangleMatrix_eulerRieszMatrix hq hQ).triMatrixMul (isTriangleMatrix_fracDiffMatrix τ)

/-- `eulerRieszFracInvMatrix τ q Q` is a triangle matrix whenever `q_k ≠ 0` and `Q_k ≠ 0` for all
`k`. -/
theorem isTriangleMatrix_eulerRieszFracInvMatrix (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    IsTriangleMatrix (eulerRieszFracInvMatrix τ q Q) := by
  rw [eulerRieszFracInvMatrix_eq_triMatrixMul]
  exact (isTriangleMatrix_fracDiffMatrix (-τ)).triMatrixMul
    (isTriangleMatrix_eulerRieszInvMatrix hq hQ)

/-- Right-inverse identity `B̃^(τ) * (B̃^(τ))⁻¹ = I`. -/
theorem triMatrixMul_eulerRieszFracMatrix_inv_right (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    triMatrixMul (eulerRieszFracMatrix τ q Q) (eulerRieszFracInvMatrix τ q Q) = idMatrix := by
  calc triMatrixMul (eulerRieszFracMatrix τ q Q) (eulerRieszFracInvMatrix τ q Q)
      = triMatrixMul (triMatrixMul (eulerRieszMatrix q Q) (fracDiffMatrix τ))
          (triMatrixMul (fracDiffMatrix (-τ)) (eulerRieszInvMatrix q Q)) := by
        rw [eulerRieszFracMatrix_eq_triMatrixMul, eulerRieszFracInvMatrix_eq_triMatrixMul]
    _ = triMatrixMul (eulerRieszMatrix q Q)
          (triMatrixMul (fracDiffMatrix τ)
            (triMatrixMul (fracDiffMatrix (-τ)) (eulerRieszInvMatrix q Q))) :=
        triMatrixMul_assoc (isLowerTriangularMatrix_fracDiffMatrix τ)
    _ = triMatrixMul (eulerRieszMatrix q Q)
          (triMatrixMul (triMatrixMul (fracDiffMatrix τ) (fracDiffMatrix (-τ)))
            (eulerRieszInvMatrix q Q)) := by
        rw [← triMatrixMul_assoc (isLowerTriangularMatrix_fracDiffMatrix (-τ))]
    _ = triMatrixMul (eulerRieszMatrix q Q) (triMatrixMul idMatrix (eulerRieszInvMatrix q Q)) := by
        rw [triMatrixMul_fracDiffMatrix_neg_right]
    _ = triMatrixMul (eulerRieszMatrix q Q) (eulerRieszInvMatrix q Q) := by
        rw [triMatrixMul_id_left]
    _ = idMatrix := triMatrixMul_eulerRieszMatrix_inv_right hq hQ

/-- The unique triangular inverse of `eulerRieszFracMatrix τ q Q` is
`eulerRieszFracInvMatrix τ q Q`. -/
theorem triMatrixInv_eulerRieszFracMatrix (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    triMatrixInv (eulerRieszFracMatrix τ q Q) = eulerRieszFracInvMatrix τ q Q :=
  eq_triMatrixInv_of_triMatrixMul_right (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
    (triMatrixMul_eulerRieszFracMatrix_inv_right τ hq hQ)

/-- Left-inverse identity `(B̃^(τ))⁻¹ * B̃^(τ) = I`. -/
theorem triMatrixMul_eulerRieszFracMatrix_inv_left (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    triMatrixMul (eulerRieszFracInvMatrix τ q Q) (eulerRieszFracMatrix τ q Q) = idMatrix := by
  rw [← triMatrixInv_eulerRieszFracMatrix τ hq hQ]
  exact (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ).triMatrixMul_triMatrixInv_left

/-- Gamma-quotient expression for `eulerRieszFracMatrix τ q Q` whenever `τ` avoids `-1, -2, …`. -/
theorem eulerRieszFracMatrix_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszFracMatrix τ q Q n k =
      if k ≤ n then
        ∑ i ∈ Finset.Icc k n,
          (-1 : ℝ) ^ (i - k) * (n.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - k)! : ℝ) * Real.Gamma (τ - (i - k : ℕ) + 1))) *
            (q i / (2 ^ n * Q n))
      else 0 := by
  rw [eulerRieszFracMatrix_def]
  split_ifs with hkn
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ringChoose_eq_gammaChoose hτ (i - k), Real.gammaChoose_def,
      Real.Gamma_nat_eq_factorial (i - k)]
  · rfl

/-- Gamma-quotient expression for `eulerRieszFracInvMatrix τ q Q` whenever `-τ` avoids
`-1, -2, …` (e.g., `τ ∉ ℕ+`). -/
theorem eulerRieszFracInvMatrix_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1))
    (q Q : ℕ → ℝ) (n k : ℕ) :
    eulerRieszFracInvMatrix τ q Q n k =
      if k ≤ n then
        ∑ j ∈ Finset.Icc k n,
          (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) *
            (Real.Gamma (-τ + 1) / (((n - j)! : ℝ) * Real.Gamma (-τ - (n - j : ℕ) + 1))) *
            (2 ^ k * Q k / q j)
      else 0 := by
  rw [eulerRieszFracInvMatrix_def]
  split_ifs with hkn
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ringChoose_eq_gammaChoose hτ (n - j), Real.gammaChoose_def,
      Real.Gamma_nat_eq_factorial (n - j)]
  · rfl

end EulerRieszFracMatrix

/-! ### Section 6: Linear operator `B̃^(τ)` and linear equivalence on `ℕ → ℝ` -/

section LinearEquiv

/-- Coordinate formula for the forward matrix transform
`matrixTransform (eulerRieszFracMatrix τ q Q) x`. -/
theorem matrixTransform_eulerRieszFracMatrix_apply (τ : ℝ) (q Q x : ℕ → ℝ) (k : ℕ) :
    matrixTransform (eulerRieszFracMatrix τ q Q) x k =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
        (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) * Ring.choose τ (i - j) *
          (q i * x j / (2 ^ k * Q k)) := by
  rw [(isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).matrixTransform_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [eulerRieszFracMatrix_apply_of_le τ q Q hjk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gamma-quotient coordinate formula for `matrixTransform (eulerRieszFracMatrix τ q Q) x`
whenever `τ` avoids `-1, -2, …`. -/
theorem matrixTransform_eulerRieszFracMatrix_apply_gammaQuotient {τ : ℝ}
    (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1)) (q Q x : ℕ → ℝ) (k : ℕ) :
    matrixTransform (eulerRieszFracMatrix τ q Q) x k =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
        (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) *
          (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
          (q i * x j / (2 ^ k * Q k)) := by
  rw [matrixTransform_eulerRieszFracMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringChoose_eq_gammaChoose hτ (i - j), Real.gammaChoose_def,
    Real.Gamma_nat_eq_factorial (i - j)]

/-- Coordinate formula for the inverse matrix transform
`matrixTransform (eulerRieszFracInvMatrix τ q Q) y`. -/
theorem matrixTransform_eulerRieszFracInvMatrix_apply (τ : ℝ) (q Q y : ℕ → ℝ) (k : ℕ) :
    matrixTransform (eulerRieszFracInvMatrix τ q Q) y k =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc i k,
        (-1 : ℝ) ^ (k - i) * (j.choose i : ℝ) * Ring.choose (-τ) (k - j) *
          (2 ^ i * Q i * y i / q j) := by
  rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [eulerRieszFracInvMatrix_apply_of_le τ q Q hik, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Gamma-quotient coordinate formula for `matrixTransform (eulerRieszFracInvMatrix τ q Q) y`
whenever `-τ` avoids `-1, -2, …`. -/
theorem matrixTransform_eulerRieszFracInvMatrix_apply_gammaQuotient {τ : ℝ}
    (hτ : ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1)) (q Q y : ℕ → ℝ) (k : ℕ) :
    matrixTransform (eulerRieszFracInvMatrix τ q Q) y k =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc i k,
        (-1 : ℝ) ^ (k - i) * (j.choose i : ℝ) *
          (Real.Gamma (-τ + 1) / (((k - j)! : ℝ) * Real.Gamma (-τ - (k - j : ℕ) + 1))) *
          (2 ^ i * Q i * y i / q j) := by
  rw [matrixTransform_eulerRieszFracInvMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ringChoose_eq_gammaChoose hτ (k - j), Real.gammaChoose_def,
    Real.Gamma_nat_eq_factorial (k - j)]

/-- Left-inverse transform identity `(B̃^(τ))⁻¹ (B̃^(τ) x) = x`. -/
theorem matrixTransform_eulerRieszFracInvMatrix_left (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (x : ℕ → ℝ) :
    matrixTransform (eulerRieszFracInvMatrix τ q Q)
      (matrixTransform (eulerRieszFracMatrix τ q Q) x) = x := by
  rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_comp
      (isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q),
    triMatrixMul_eulerRieszFracMatrix_inv_left τ hq hQ, matrixTransform_idMatrix]

/-- Right-inverse transform identity `B̃^(τ) ((B̃^(τ))⁻¹ y) = y`. -/
theorem matrixTransform_eulerRieszFracMatrix_right (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (y : ℕ → ℝ) :
    matrixTransform (eulerRieszFracMatrix τ q Q)
      (matrixTransform (eulerRieszFracInvMatrix τ q Q) y) = y := by
  rw [(isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).matrixTransform_comp
      (isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q),
    triMatrixMul_eulerRieszFracMatrix_inv_right τ hq hQ, matrixTransform_idMatrix]

/-- Applying `B̃^(τ)` to the `k`-th column of `(B̃^(τ))⁻¹` yields the `k`-th unit sequence `e^(k)`.
-/
theorem matrixTransform_eulerRieszFracMatrix_inv_col (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (k : ℕ) :
    matrixTransform (eulerRieszFracMatrix τ q Q)
      (fun n ↦ eulerRieszFracInvMatrix τ q Q n k) = unitSeq k := by
  have h := matrixTransform_eulerRieszFracMatrix_right τ hq hQ (unitSeq k)
  simpa only [matrixTransform_unitSeq] using h

/-- The linear map `x ↦ B̃^(τ) x` on the sequence space `ℕ → ℝ`. -/
noncomputable def eulerRieszFracLM (τ : ℝ) (q Q : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := matrixTransform (eulerRieszFracMatrix τ q Q)
  map_add' x y := matrixTransform_add _
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x)
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul y)
  map_smul' c x := matrixTransform_smul _ c
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x)

theorem eulerRieszFracLM_def (τ : ℝ) (q Q : ℕ → ℝ) :
    ⇑(eulerRieszFracLM τ q Q) = matrixTransform (eulerRieszFracMatrix τ q Q) := (rfl)

@[simp]
theorem eulerRieszFracLM_apply (τ : ℝ) (q Q : ℕ → ℝ) (x : ℕ → ℝ) :
    eulerRieszFracLM τ q Q x = matrixTransform (eulerRieszFracMatrix τ q Q) x := (rfl)

/-- The linear automorphism `x ↦ B̃^(τ) x` on `ℕ → ℝ` when `q_k ≠ 0` and `Q_k ≠ 0` for all `k`,
with inverse given by `matrixTransform (eulerRieszFracInvMatrix τ q Q)`. -/
noncomputable def eulerRieszFracEquiv (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) : (ℕ → ℝ) ≃ₗ[ℝ] (ℕ → ℝ) where
  toLinearMap := eulerRieszFracLM τ q Q
  invFun := matrixTransform (eulerRieszFracInvMatrix τ q Q)
  left_inv := matrixTransform_eulerRieszFracInvMatrix_left τ hq hQ
  right_inv := matrixTransform_eulerRieszFracMatrix_right τ hq hQ

theorem eulerRieszFracEquiv_toLinearMap (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) :
    (eulerRieszFracEquiv τ hq hQ).toLinearMap = eulerRieszFracLM τ q Q := (rfl)

@[simp]
theorem eulerRieszFracEquiv_apply (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (x : ℕ → ℝ) :
    eulerRieszFracEquiv τ hq hQ x = matrixTransform (eulerRieszFracMatrix τ q Q) x := (rfl)

@[simp]
theorem eulerRieszFracEquiv_symm_apply (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (y : ℕ → ℝ) :
    (eulerRieszFracEquiv τ hq hQ).symm y = matrixTransform (eulerRieszFracInvMatrix τ q Q) y :=
  (rfl)

end LinearEquiv

/-! ### Section 7: Concrete intended-domain sanity checks -/

section SanityChecks

/-- For constant weight `q _ = 1`, the `n`-th Riesz partial sum is `n + 1`. -/
theorem rieszPartialSum_constOne (n : ℕ) :
    rieszPartialSum (fun _ ↦ (1 : ℝ)) n = (n : ℝ) + 1 := by
  simp [rieszPartialSum_def]

/-- Intended-domain evaluation: for `τ = 1 / 2`, `q _ = 1`, `Q = rieszPartialSum q`,
`(B̃^(1/2))_{0,0} = 1`. -/
theorem eulerRieszFracMatrix_half_constOne_zero_zero :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracMatrix (1 / 2) q Q 0 0 = 1 := by
  dsimp only
  rw [eulerRieszFracMatrix_diag, rieszPartialSum_constOne]
  norm_num

/-- Intended-domain evaluation: for `τ = 1 / 2`, `q _ = 1`, `Q = rieszPartialSum q`,
`(B̃^(1/2))_{1,0} = 1 / 8`. -/
theorem eulerRieszFracMatrix_half_constOne_one_zero :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracMatrix (1 / 2) q Q 1 0 = 1 / 8 := by
  dsimp only
  rw [eulerRieszFracMatrix_apply_of_le (1 / 2) _ _ (by decide)]
  rw [show Finset.Icc 0 1 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), rieszPartialSum_constOne]
  norm_num [Ring.choose_zero_right, Ring.choose_one_right]

/-- Intended-domain evaluation: for `τ = 1 / 2`, `q _ = 1`, `Q = rieszPartialSum q`,
`(B̃^(1/2))_{1,1} = 1 / 4`. -/
theorem eulerRieszFracMatrix_half_constOne_one_one :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracMatrix (1 / 2) q Q 1 1 = 1 / 4 := by
  dsimp only
  rw [eulerRieszFracMatrix_diag, rieszPartialSum_constOne]
  norm_num

/-- Intended-domain evaluation of the inverse entry: for `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, `((B̃^(1/2))⁻¹)_{1,0} = -1 / 2`. -/
theorem eulerRieszFracInvMatrix_half_constOne_one_zero :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracInvMatrix (1 / 2) q Q 1 0 = -(1 / 2) := by
  dsimp only
  rw [eulerRieszFracInvMatrix_apply_of_le (1 / 2) _ _ (by decide)]
  rw [show Finset.Icc 0 1 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), rieszPartialSum_constOne]
  norm_num [Ring.choose_zero_right, Ring.choose_one_right]

/-- Intended-domain evaluation of the linear equivalence `eulerRieszFracEquiv` for `τ = 1 / 2`,
`q _ = 1`, `Q = rieszPartialSum q` on `unitSeq 0` at coordinate `1`. -/
theorem eulerRieszFracEquiv_half_constOne_unitSeq_zero_one :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    have hq : ∀ k, q k ≠ 0 := fun _ ↦ one_ne_zero
    have hQ : ∀ k, Q k ≠ 0 := rieszPartialSum_ne_zero fun _ ↦ zero_lt_one
    eulerRieszFracEquiv (1 / 2) hq hQ (unitSeq 0) 1 = 1 / 8 := by
  dsimp only
  rw [eulerRieszFracEquiv_apply, matrixTransform_unitSeq]
  exact eulerRieszFracMatrix_half_constOne_one_zero

/-- Intended-domain separation of the 0-based matrix `\label{2.1}` from the `1 / 2` diagonal
entries printed in `\label{*}` for constant weight `q _ = 1` and `Q = rieszPartialSum q`:
under 0-based indexing, `(B̃^(τ))_{0,0} = 1 ≠ 1 / 2` and `(B̃^(τ))_{1,1} = 1 / 4 ≠ 1 / 2`. -/
theorem eulerRieszFracMatrix_displayed_mismatch (τ : ℝ) :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracMatrix τ q Q 0 0 = 1 ∧
      eulerRieszFracMatrix τ q Q 0 0 ≠ 1 / 2 ∧
      eulerRieszFracMatrix τ q Q 1 1 = 1 / 4 ∧
      eulerRieszFracMatrix τ q Q 1 1 ≠ 1 / 2 := by
  dsimp only
  rw [eulerRieszFracMatrix_diag, eulerRieszFracMatrix_diag,
    rieszPartialSum_constOne, rieszPartialSum_constOne]
  norm_num

/-- Separation witness showing that `(B̃^(0))⁻¹` (`eulerRieszFracInvMatrix 0 q Q`) differs from
`B̃^(-0)` (`eulerRieszFracMatrix (-0) q Q`) at entry `(1, 0)` for `q _ = 1` and
`Q = rieszPartialSum q`. -/
theorem eulerRieszFracInvMatrix_ne_eulerRieszFracMatrix_neg :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    eulerRieszFracInvMatrix 0 q Q 1 0 = -1 ∧
      eulerRieszFracMatrix (-0) q Q 1 0 = 1 / 4 ∧
      eulerRieszFracInvMatrix 0 q Q ≠ eulerRieszFracMatrix (-0) q Q := by
  dsimp only
  have h1 : eulerRieszFracInvMatrix 0 (fun _ ↦ (1 : ℝ)) (rieszPartialSum fun _ ↦ 1) 1 0 = -1 := by
    rw [eulerRieszFracInvMatrix_apply_of_le 0 _ _ (by decide),
      show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide), rieszPartialSum_constOne]
    norm_num [Ring.choose_zero_right, Ring.choose_one_right]
  have h2 : eulerRieszFracMatrix (-0) (fun _ ↦ (1 : ℝ)) (rieszPartialSum fun _ ↦ 1) 1 0 =
      1 / 4 := by
    rw [eulerRieszFracMatrix_apply_of_le (-0) _ _ (by decide),
      show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide), rieszPartialSum_constOne]
    norm_num [Ring.choose_zero_right, Ring.choose_one_right]
  refine ⟨h1, h2, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun h 1) 0
  rw [h1, h2] at h10
  norm_num at h10

end SanityChecks

end Papers.arxiv_2301_05828
