module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2301_07251.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Spectral Theory of Eventually-Free Jacobi Matrices via Jost Polynomials

Complete, unconditional proof under standard Lean axioms of the spectral theorem for
eventually-free (finite-rank perturbation) Jacobi matrices stated in
Weichen Xie and Christino Tamon, *No Infinite Tail Beats Optimal Spatial Search*
(`arXiv:2301.07251`, Section 3, Theorem at `main.tex:399-409`, citing Golinskii [g16, p. 8] and
Damanik–Simon [ds06, Theorem A.4]).

## Main definitions

* `Papers.arxiv_2301_07251.EventuallyFreeJacobi`: an eventually-free Jacobi matrix with real
  diagonal entries `b_k` and strictly positive off-diagonal entries `a_k > 0` satisfying `a_k = 1`
  and `b_k = 0` for all sufficiently large `k`.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.toOp`: the associated bounded self-adjoint
  operator on `ℓ²(ℕ)`.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.jostPoly`: the sequence of Jost polynomials
  `y_k(x) ∈ ℝ[X]` (`k ≥ 0`), with `y_0(x)` being the Jost function `jostFunction`.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.jostVec`: the `ℓ²(ℕ)` Jost solution vector
  `(y_1(x), y_2(x), ...)` for `‖x‖ < 1`.

## Main results

* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.jostFunction_eval_zero_ne_zero`: `y_0(0) ≠ 0`.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.jostFunction_root_im_eq_zero`: every root of
  `y_0(x)` in the open complex unit disk `{‖x‖ < 1}` is real.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.jostFunction_root_deriv_ne_zero`: every root of
  `y_0(x)` in `{‖x‖ < 1}` is simple (`y_0'(x) ≠ 0`), via the discrete Wronskian identity.
* `Papers.arxiv_2301_07251.EventuallyFreeJacobi.isEigenvalue_toOp_iff`: `λ ∈ ℝ` is an
  eigenvalue of `J` iff `λ = x + x⁻¹` for some `x ∈ (-1, 1) \ {0}` with `y_0(x) = 0`.
* `Papers.arxiv_2301_07251.golinskii_jacobi_spectral_theorem`: combined statement of the
  Theorem at `main.tex:399-409`.
-/

public section
noncomputable section

open Complex Filter Polynomial Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-- Evaluating a real polynomial `p ∈ ℝ[X]` at a real number `r` coerced to `ℂ` agrees with
evaluating `p` in `ℝ` and coercing to `ℂ`. -/
theorem aeval_ofReal (p : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem tendsto_const_add_atTop (c : ℕ) :
    Tendsto (fun m : ℕ ↦ c + m) atTop atTop :=
  (tendsto_add_atTop_nat c).congr (fun m ↦ add_comm m c)

/-! ### 1. Eventually-Free Jacobi Matrices and Bounded Operator Realization -/

/-- An eventually-free (finite-rank) Jacobi matrix on `ℓ²(ℕ)` (`main.tex:374, 400`).
Here `b k` is the `k`-th diagonal entry and `a k > 0` couples coordinates `k` and `k + 1`, with
`a k = 1` and `b k = 0` for all sufficiently large `k`. -/
@[ext]
structure EventuallyFreeJacobi where
  /-- Off-diagonal entries `a k > 0` coupling indices `k` and `k + 1`. -/
  a : ℕ → ℝ
  /-- Real diagonal entries `b k`. -/
  b : ℕ → ℝ
  /-- Positivity of all off-diagonal entries. -/
  a_pos : ∀ k, 0 < a k
  /-- Eventually equal to the free Jacobi matrix (`a k = 1`, `b k = 0`). -/
  eventually_free : ∃ N : ℕ, ∀ k, N ≤ k → a k = 1 ∧ b k = 0

namespace EventuallyFreeJacobi

/-- Extended off-diagonal sequence with boundary entry `aExt 0 = 1` and `aExt (k + 1) = a k`. -/
def aExt (J : EventuallyFreeJacobi) : ℕ → ℝ
  | 0 => 1
  | k + 1 => J.a k

/-- Boundary value `aExt 0 = 1`. -/
@[simp]
theorem aExt_zero (J : EventuallyFreeJacobi) : J.aExt 0 = 1 := by rfl

/-- Successor value `aExt (k + 1) = a k`. -/
@[simp]
theorem aExt_succ (J : EventuallyFreeJacobi) (k : ℕ) : J.aExt (k + 1) = J.a k := by rfl

/-- Every extended off-diagonal entry is strictly positive. -/
theorem aExt_pos (J : EventuallyFreeJacobi) (k : ℕ) : 0 < J.aExt k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact J.a_pos k

/-- Formal tridiagonal action `(J u)_k` on sequences `u : ℕ → ℂ`. -/
def formalApply (J : EventuallyFreeJacobi) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => (J.b 0 : ℂ) * u 0 + (J.a 0 : ℂ) * u 1
  | k + 1 => (J.a k : ℂ) * u k + (J.b (k + 1) : ℂ) * u (k + 1) + (J.a (k + 1) : ℂ) * u (k + 2)

private def entryBound (J : EventuallyFreeJacobi) : ℝ :=
  1 + ∑ k ∈ Finset.range (Classical.choose J.eventually_free), (|J.a k| + |J.b k|)

private theorem entryBound_nonneg (J : EventuallyFreeJacobi) : 0 ≤ J.entryBound := by
  unfold entryBound
  have hsum : 0 ≤ ∑ k ∈ Finset.range (Classical.choose J.eventually_free), (|J.a k| + |J.b k|) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

private theorem abs_a_le_entryBound (J : EventuallyFreeJacobi) (k : ℕ) :
    |J.a k| ≤ J.entryBound := by
  unfold entryBound
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  by_cases hk : k < N
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hle : |J.a k| + |J.b k| ≤ ∑ j ∈ Finset.range N, (|J.a j| + |J.b j|) :=
      Finset.single_le_sum (f := fun j ↦ |J.a j| + |J.b j|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    linarith [abs_nonneg (J.b k)]
  · rw [(hN k (Nat.le_of_not_lt hk)).1, abs_one]
    have hsum : 0 ≤ ∑ j ∈ Finset.range N, (|J.a j| + |J.b j|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith

private theorem abs_b_le_entryBound (J : EventuallyFreeJacobi) (k : ℕ) :
    |J.b k| ≤ J.entryBound := by
  unfold entryBound
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  by_cases hk : k < N
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hle : |J.a k| + |J.b k| ≤ ∑ j ∈ Finset.range N, (|J.a j| + |J.b j|) :=
      Finset.single_le_sum (f := fun j ↦ |J.a j| + |J.b j|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    linarith [abs_nonneg (J.a k)]
  · rw [(hN k (Nat.le_of_not_lt hk)).2, abs_zero]
    exact J.entryBound_nonneg

private theorem sum_formalApply_norm_sq_le (J : EventuallyFreeJacobi)
    (u : lp (fun _ : ℕ ↦ ℂ) 2) (S : Finset ℕ) :
    ∑ k ∈ S, ‖J.formalApply (u : ℕ → ℂ) k‖ ^ (2 : ℝ≥0∞).toReal ≤
      (3 * J.entryBound * ‖u‖) ^ (2 : ℝ≥0∞).toReal := by
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let M := J.entryBound
  have hM : 0 ≤ M := J.entryBound_nonneg
  let prev : ℕ → ℝ
    | 0 => 0
    | k + 1 => ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ)
  have hpt : ∀ k : ℕ, ‖J.formalApply (u : ℕ → ℂ) k‖ ^ (2 : ℕ) ≤
      3 * M ^ 2 * (prev k + ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ)) := by
    intro k
    cases k with
    | zero =>
      have h1 : ‖J.formalApply (u : ℕ → ℂ) 0‖ ≤
          M * (‖(u : ℕ → ℂ) 0‖ + ‖(u : ℕ → ℂ) 1‖) := by
        simp only [formalApply]
        calc ‖(J.b 0 : ℂ) * (u : ℕ → ℂ) 0 + (J.a 0 : ℂ) * (u : ℕ → ℂ) 1‖
            ≤ ‖(J.b 0 : ℂ) * (u : ℕ → ℂ) 0‖ + ‖(J.a 0 : ℂ) * (u : ℕ → ℂ) 1‖ :=
              norm_add_le _ _
          _ = |J.b 0| * ‖(u : ℕ → ℂ) 0‖ + |J.a 0| * ‖(u : ℕ → ℂ) 1‖ := by
              simp [Complex.norm_real]
          _ ≤ M * ‖(u : ℕ → ℂ) 0‖ + M * ‖(u : ℕ → ℂ) 1‖ := by
              gcongr
              · exact J.abs_b_le_entryBound 0
              · exact J.abs_a_le_entryBound 0
          _ = M * (‖(u : ℕ → ℂ) 0‖ + ‖(u : ℕ → ℂ) 1‖) := by ring
      have h2 : ‖J.formalApply (u : ℕ → ℂ) 0‖ ^ (2 : ℕ) ≤
          (M * (‖(u : ℕ → ℂ) 0‖ + ‖(u : ℕ → ℂ) 1‖)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖(u : ℕ → ℂ) 0‖ + ‖(u : ℕ → ℂ) 1‖) ^ (2 : ℕ) ≤
          3 * (0 + ‖(u : ℕ → ℂ) 0‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) 1‖ ^ (2 : ℕ)) := by
        nlinarith [sq_nonneg (‖(u : ℕ → ℂ) 0‖ - ‖(u : ℕ → ℂ) 1‖),
          sq_nonneg ‖(u : ℕ → ℂ) 0‖, sq_nonneg ‖(u : ℕ → ℂ) 1‖]
      calc ‖J.formalApply (u : ℕ → ℂ) 0‖ ^ (2 : ℕ)
          ≤ M ^ 2 * (‖(u : ℕ → ℂ) 0‖ + ‖(u : ℕ → ℂ) 1‖) ^ (2 : ℕ) := by linarith
        _ ≤ M ^ 2 * (3 * (0 + ‖(u : ℕ → ℂ) 0‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) 1‖ ^ (2 : ℕ))) := by
            gcongr
        _ = 3 * M ^ 2 * (prev 0 + ‖(u : ℕ → ℂ) 0‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) 1‖ ^ (2 : ℕ)) := by
            simp [prev]; ring
    | succ k =>
      have h1 : ‖J.formalApply (u : ℕ → ℂ) (k + 1)‖ ≤
          M * (‖(u : ℕ → ℂ) k‖ + ‖(u : ℕ → ℂ) (k + 1)‖ + ‖(u : ℕ → ℂ) (k + 2)‖) := by
        simp only [formalApply]
        calc ‖(J.a k : ℂ) * (u : ℕ → ℂ) k + (J.b (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 1) +
              (J.a (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 2)‖
            ≤ ‖(J.a k : ℂ) * (u : ℕ → ℂ) k + (J.b (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 1)‖ +
              ‖(J.a (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 2)‖ := norm_add_le _ _
          _ ≤ ‖(J.a k : ℂ) * (u : ℕ → ℂ) k‖ + ‖(J.b (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 1)‖ +
              ‖(J.a (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 2)‖ := by gcongr; exact norm_add_le _ _
          _ = |J.a k| * ‖(u : ℕ → ℂ) k‖ + |J.b (k + 1)| * ‖(u : ℕ → ℂ) (k + 1)‖ +
              |J.a (k + 1)| * ‖(u : ℕ → ℂ) (k + 2)‖ := by
              simp [Complex.norm_real]
          _ ≤ M * ‖(u : ℕ → ℂ) k‖ + M * ‖(u : ℕ → ℂ) (k + 1)‖ + M * ‖(u : ℕ → ℂ) (k + 2)‖ := by
              gcongr
              · exact J.abs_a_le_entryBound k
              · exact J.abs_b_le_entryBound (k + 1)
              · exact J.abs_a_le_entryBound (k + 1)
          _ = M * (‖(u : ℕ → ℂ) k‖ + ‖(u : ℕ → ℂ) (k + 1)‖ + ‖(u : ℕ → ℂ) (k + 2)‖) := by ring
      have h2 : ‖J.formalApply (u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) ≤
          (M * (‖(u : ℕ → ℂ) k‖ + ‖(u : ℕ → ℂ) (k + 1)‖ + ‖(u : ℕ → ℂ) (k + 2)‖)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖(u : ℕ → ℂ) k‖ + ‖(u : ℕ → ℂ) (k + 1)‖ + ‖(u : ℕ → ℂ) (k + 2)‖) ^ (2 : ℕ) ≤
          3 * (‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) +
            ‖(u : ℕ → ℂ) (k + 2)‖ ^ (2 : ℕ)) := by
        nlinarith [sq_nonneg (‖(u : ℕ → ℂ) k‖ - ‖(u : ℕ → ℂ) (k + 1)‖),
          sq_nonneg (‖(u : ℕ → ℂ) k‖ - ‖(u : ℕ → ℂ) (k + 2)‖),
          sq_nonneg (‖(u : ℕ → ℂ) (k + 1)‖ - ‖(u : ℕ → ℂ) (k + 2)‖)]
      calc ‖J.formalApply (u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ)
          ≤ M ^ 2 * (‖(u : ℕ → ℂ) k‖ + ‖(u : ℕ → ℂ) (k + 1)‖ +
              ‖(u : ℕ → ℂ) (k + 2)‖) ^ (2 : ℕ) := by linarith
        _ ≤ M ^ 2 * (3 * (‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) +
              ‖(u : ℕ → ℂ) (k + 2)‖ ^ (2 : ℕ))) := by gcongr
        _ = 3 * M ^ 2 * (prev (k + 1) + ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) +
              ‖(u : ℕ → ℂ) (k + 2)‖ ^ (2 : ℕ)) := by simp [prev]; ring
  have hsum_le : ∀ T : Finset ℕ, ∑ k ∈ T, ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) := fun T ↦ by
    simpa using lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u T
  have hprev : ∑ k ∈ S, prev k ≤ ‖u‖ ^ (2 : ℕ) := by
    let S' : Finset ℕ := (S.filter (fun k ↦ 0 < k)).image (fun k ↦ k - 1)
    have heq : ∑ k ∈ S, prev k = ∑ m ∈ S', ‖(u : ℕ → ℂ) m‖ ^ (2 : ℕ) := by
      rw [Finset.sum_image (by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hab
        omega)]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ 0 < k)]
      have hzero : ∑ k ∈ S.filter (fun k ↦ ¬ 0 < k), prev k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hk
        rw [hk.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk.2)
      rfl
    rw [heq]
    exact hsum_le S'
  have hcurr : ∑ k ∈ S, ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) := hsum_le S
  have hnext : ∑ k ∈ S, ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) := by
    have heq : ∑ k ∈ S, ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ) =
        ∑ m ∈ S.image (fun k ↦ k + 1), ‖(u : ℕ → ℂ) m‖ ^ (2 : ℕ) :=
      (Finset.sum_image (f := fun m ↦ ‖(u : ℕ → ℂ) m‖ ^ (2 : ℕ)) (g := fun k ↦ k + 1)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)).symm
    rw [heq]
    exact hsum_le _
  calc ∑ k ∈ S, ‖J.formalApply (u : ℕ → ℂ) k‖ ^ (2 : ℕ)
      ≤ ∑ k ∈ S, 3 * M ^ 2 *
          (prev k + ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) + ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ)) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = 3 * M ^ 2 * (∑ k ∈ S, prev k + ∑ k ∈ S, ‖(u : ℕ → ℂ) k‖ ^ (2 : ℕ) +
          ∑ k ∈ S, ‖(u : ℕ → ℂ) (k + 1)‖ ^ (2 : ℕ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * M ^ 2 * (‖u‖ ^ (2 : ℕ) + ‖u‖ ^ (2 : ℕ) + ‖u‖ ^ (2 : ℕ)) := by gcongr
    _ = (3 * M * ‖u‖) ^ (2 : ℕ) := by ring

/-- Bounded self-adjoint Jacobi operator on `ℓ²(ℕ)` associated to an eventually-free Jacobi
matrix `J`. -/
def toOp (J : EventuallyFreeJacobi) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨J.formalApply (u : ℕ → ℂ), memℓp_gen' (J.sum_formalApply_norm_sq_le u)⟩
      map_add' := fun u v ↦ by
        ext k
        cases k with
        | zero =>
          change (J.b 0 : ℂ) * ((u : ℕ → ℂ) 0 + (v : ℕ → ℂ) 0) +
              (J.a 0 : ℂ) * ((u : ℕ → ℂ) 1 + (v : ℕ → ℂ) 1) = _
          simp only [lp.coeFn_add, Pi.add_apply, formalApply]
          ring
        | succ k =>
          change (J.a k : ℂ) * ((u : ℕ → ℂ) k + (v : ℕ → ℂ) k) +
              (J.b (k + 1) : ℂ) * ((u : ℕ → ℂ) (k + 1) + (v : ℕ → ℂ) (k + 1)) +
              (J.a (k + 1) : ℂ) * ((u : ℕ → ℂ) (k + 2) + (v : ℕ → ℂ) (k + 2)) = _
          simp only [lp.coeFn_add, Pi.add_apply, formalApply]
          ring
      map_smul' := fun c u ↦ by
        ext k
        cases k with
        | zero =>
          change (J.b 0 : ℂ) * (c * (u : ℕ → ℂ) 0) + (J.a 0 : ℂ) * (c * (u : ℕ → ℂ) 1) = _
          simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, formalApply]
          ring
        | succ k =>
          change (J.a k : ℂ) * (c * (u : ℕ → ℂ) k) +
              (J.b (k + 1) : ℂ) * (c * (u : ℕ → ℂ) (k + 1)) +
              (J.a (k + 1) : ℂ) * (c * (u : ℕ → ℂ) (k + 2)) = _
          simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, formalApply]
          ring }
    (3 * J.entryBound)
    (fun u ↦
      lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) J.entryBound_nonneg) (norm_nonneg u))
        (J.sum_formalApply_norm_sq_le u))

/-- Coordinate `0` of `J.toOp u`. -/
theorem toOp_apply_zero (J : EventuallyFreeJacobi) (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    (J.toOp u : ℕ → ℂ) 0 = (J.b 0 : ℂ) * (u : ℕ → ℂ) 0 + (J.a 0 : ℂ) * (u : ℕ → ℂ) 1 := by
  change J.formalApply (u : ℕ → ℂ) 0 = _
  rfl

/-- Coordinate `k + 1` of `J.toOp u`. -/
theorem toOp_apply_succ (J : EventuallyFreeJacobi) (u : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (J.toOp u : ℕ → ℂ) (k + 1) =
      (J.a k : ℂ) * (u : ℕ → ℂ) k + (J.b (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 1) +
        (J.a (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 2) := by
  change J.formalApply (u : ℕ → ℂ) (k + 1) = _
  rfl

/-- Every eventually-free Jacobi operator `J.toOp` is self-adjoint on `ℓ²(ℕ)`. -/
theorem isSelfAdjoint_toOp (J : EventuallyFreeJacobi) : IsSelfAdjoint J.toOp := by
  refine isSelfAdjoint_of_inner_basisVec fun i j ↦ ?_
  rw [inner_basisVec_right, inner_basisVec_left]
  cases i with
  | zero =>
    cases j with
    | zero =>
      rw [toOp_apply_zero, basisVec_apply, basisVec_apply]
      simp
    | succ j =>
      rw [toOp_apply_succ, toOp_apply_zero]
      simp only [basisVec_apply]
      cases j with
      | zero => simp
      | succ j => simp
  | succ i =>
    cases j with
    | zero =>
      rw [toOp_apply_zero, toOp_apply_succ]
      simp only [basisVec_apply]
      cases i with
      | zero => simp
      | succ i => simp
    | succ j =>
      rw [toOp_apply_succ, toOp_apply_succ]
      simp only [basisVec_apply]
      by_cases h1 : i = j
      · subst h1; simp
      · by_cases h2 : j = i + 1
        · subst h2
          have hne : i ≠ i + 2 := by omega
          simp [hne]
        · by_cases h3 : i = j + 1
          · subst h3
            have hne : j ≠ j + 2 := by omega
            simp [hne]
          · have h4 : j ≠ i := Ne.symm h1
            have h5 : j + 1 ≠ i := by omega
            have h6 : i + 1 ≠ j := by omega
            simp [h1, h2, h3, h4, h5, h6]

/-! ### 2. Jost Polynomials and Jost Function `y_0(x)` -/

private def jostPolyAux (J : EventuallyFreeJacobi) (N k : ℕ) : Polynomial ℝ :=
  if _ : k ≤ N then
    Polynomial.C ((J.aExt k)⁻¹) *
      ((jostPolyAux J N (k + 1)).divX +
        (Polynomial.X - Polynomial.C (J.b k)) * jostPolyAux J N (k + 1) -
        Polynomial.C (J.a k) * jostPolyAux J N (k + 2))
  else
    Polynomial.X ^ k
termination_by N + 1 - k

private theorem jostPolyAux_of_gt (J : EventuallyFreeJacobi) {N k : ℕ} (hk : N < k) :
    jostPolyAux J N k = Polynomial.X ^ k := by
  rw [jostPolyAux]
  simp [not_le.mpr hk]

private theorem jostPolyAux_recurrence (J : EventuallyFreeJacobi) {N : ℕ}
    (hN : ∀ m, N ≤ m → J.a m = 1 ∧ J.b m = 0) (k : ℕ) :
    jostPolyAux J N k =
      Polynomial.C ((J.aExt k)⁻¹) *
        ((jostPolyAux J N (k + 1)).divX +
          (Polynomial.X - Polynomial.C (J.b k)) * jostPolyAux J N (k + 1) -
          Polynomial.C (J.a k) * jostPolyAux J N (k + 2)) := by
  by_cases hk : k ≤ N
  · rw [jostPolyAux]
    simp [hk]
  · have hgt : N < k := Nat.lt_of_not_le hk
    rw [jostPolyAux_of_gt J hgt, jostPolyAux_of_gt J (by omega), jostPolyAux_of_gt J (by omega)]
    have ha : J.a k = 1 := (hN k (by omega)).1
    have hb : J.b k = 0 := (hN k (by omega)).2
    have haExt : J.aExt k = 1 := by
      have hk0 : k ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [hm]
      exact (hN m (by omega)).1
    have hdiv : (Polynomial.X ^ (k + 1) : Polynomial ℝ).divX = Polynomial.X ^ k := by
      ext i
      simp [Polynomial.coeff_divX, Polynomial.coeff_X_pow]
    rw [ha, hb, haExt, hdiv]
    simp [pow_succ']

private theorem jostPolyAux_eq_of_cutoffs (J : EventuallyFreeJacobi) {N₁ N₂ : ℕ}
    (hN₁ : ∀ m, N₁ ≤ m → J.a m = 1 ∧ J.b m = 0)
    (hN₂ : ∀ m, N₂ ≤ m → J.a m = 1 ∧ J.b m = 0) (k : ℕ) :
    jostPolyAux J N₁ k = jostPolyAux J N₂ k := by
  let M := max N₁ N₂
  suffices h : ∀ d k : ℕ, M + 1 - k ≤ d → jostPolyAux J N₁ k = jostPolyAux J N₂ k from
    h (M + 1 - k) k le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hgt : M < k := by omega
    rw [jostPolyAux_of_gt J (lt_of_le_of_lt (le_max_left _ _) hgt),
      jostPolyAux_of_gt J (lt_of_le_of_lt (le_max_right _ _) hgt)]
  | succ d ih =>
    intro k hk
    by_cases hgt : M < k
    · rw [jostPolyAux_of_gt J (lt_of_le_of_lt (le_max_left _ _) hgt),
        jostPolyAux_of_gt J (lt_of_le_of_lt (le_max_right _ _) hgt)]
    · rw [jostPolyAux_recurrence J hN₁ k, jostPolyAux_recurrence J hN₂ k,
        ih (k + 1) (by omega), ih (k + 2) (by omega)]

/-- The `k`-th Jost polynomial `y_k(x) ∈ ℝ[X]` of an eventually-free Jacobi matrix `J`
(`main.tex:376-394`). For `k ≥ 1`, `(y_1(x), y_2(x), ...)` is the Jost solution, and `y_0(x)` is
the Jost function. -/
def jostPoly (J : EventuallyFreeJacobi) (k : ℕ) : Polynomial ℝ :=
  jostPolyAux J (Classical.choose J.eventually_free) k

/-- The Jost function `y_0(x) ∈ ℝ[X]` of an eventually-free Jacobi matrix `J`
(`main.tex:390, 400`). -/
def jostFunction (J : EventuallyFreeJacobi) : Polynomial ℝ :=
  J.jostPoly 0

/-- The Jost function is the `0`-th Jost polynomial `y_0`. -/
theorem jostFunction_eq_jostPoly_zero (J : EventuallyFreeJacobi) :
    J.jostFunction = J.jostPoly 0 := by rfl

/-- For any cutoff `N` beyond which `J` is free and any `k > N`, `y_k(x) = x^k`. -/
theorem jostPoly_eq_X_pow_of_cutoff (J : EventuallyFreeJacobi) {N : ℕ}
    (hN : ∀ m, N ≤ m → J.a m = 1 ∧ J.b m = 0) {k : ℕ} (hk : N < k) :
    J.jostPoly k = Polynomial.X ^ k := by
  unfold jostPoly
  rw [jostPolyAux_eq_of_cutoffs J (Classical.choose_spec J.eventually_free) hN k]
  exact jostPolyAux_of_gt J hk

/-- Exact downward recurrence satisfied by `J.jostPoly` for all `k : ℕ`. -/
theorem jostPoly_recurrence (J : EventuallyFreeJacobi) (k : ℕ) :
    J.jostPoly k =
      Polynomial.C ((J.aExt k)⁻¹) *
        ((J.jostPoly (k + 1)).divX +
          (Polynomial.X - Polynomial.C (J.b k)) * J.jostPoly (k + 1) -
          Polynomial.C (J.a k) * J.jostPoly (k + 2)) :=
  jostPolyAux_recurrence J (Classical.choose_spec J.eventually_free) k

/-- `X^k` divides `y_k(x)` for all `k : ℕ`. -/
theorem X_pow_dvd_jostPoly (J : EventuallyFreeJacobi) (k : ℕ) :
    Polynomial.X ^ k ∣ J.jostPoly k := by
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  suffices h : ∀ d k : ℕ, N + 1 - k ≤ d → Polynomial.X ^ k ∣ J.jostPoly k from
    h (N + 1 - k) k le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [J.jostPoly_eq_X_pow_of_cutoff hN (by omega)]
  | succ d ih =>
    intro k hk
    by_cases hgt : N < k
    · rw [J.jostPoly_eq_X_pow_of_cutoff hN hgt]
    · rw [J.jostPoly_recurrence k]
      refine dvd_mul_of_dvd_right ?_ _
      have hd1 : Polynomial.X ^ (k + 1) ∣ J.jostPoly (k + 1) := ih (k + 1) (by omega)
      have hd2 : Polynomial.X ^ (k + 2) ∣ J.jostPoly (k + 2) := ih (k + 2) (by omega)
      have hdivX : Polynomial.X ^ k ∣ (J.jostPoly (k + 1)).divX := by
        obtain ⟨q, hq⟩ := hd1
        refine ⟨q, ?_⟩
        ext i
        rw [Polynomial.coeff_divX, hq]
        simp [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
      have hmid : Polynomial.X ^ k ∣ (Polynomial.X - Polynomial.C (J.b k)) * J.jostPoly (k + 1) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ k)) hd1) _
      have hlast : Polynomial.X ^ k ∣ Polynomial.C (J.a k) * J.jostPoly (k + 2) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hd2) _
      exact dvd_sub (dvd_add hdivX hmid) hlast

/-- For every `k ≥ 1`, `y_k(x)` has constant term `0`, so `X * y_k.divX = y_k`. -/
theorem X_mul_divX_jostPoly_succ (J : EventuallyFreeJacobi) (k : ℕ) :
    Polynomial.X * (J.jostPoly (k + 1)).divX = J.jostPoly (k + 1) := by
  obtain ⟨q, hq⟩ := J.X_pow_dvd_jostPoly (k + 1)
  have hcoeff0 : (J.jostPoly (k + 1)).coeff 0 = 0 := by
    rw [hq, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  have h := Polynomial.X_mul_divX_add (J.jostPoly (k + 1))
  rw [hcoeff0, map_zero, add_zero] at h
  exact h

/-- The `k`-th coefficient of `y_k(x)` is strictly positive for every `k : ℕ`. -/
theorem coeff_jostPoly_pos (J : EventuallyFreeJacobi) (k : ℕ) :
    0 < (J.jostPoly k).coeff k := by
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  suffices h : ∀ d k : ℕ, N + 1 - k ≤ d → 0 < (J.jostPoly k).coeff k from
    h (N + 1 - k) k le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [J.jostPoly_eq_X_pow_of_cutoff hN (by omega), Polynomial.coeff_X_pow_self]
    exact zero_lt_one
  | succ d ih =>
    intro k hk
    by_cases hgt : N < k
    · rw [J.jostPoly_eq_X_pow_of_cutoff hN hgt, Polynomial.coeff_X_pow_self]
      exact zero_lt_one
    · rw [J.jostPoly_recurrence k, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_divX]
      have hcoeff_lt : ∀ {m : ℕ} {p : Polynomial ℝ}, Polynomial.X ^ m ∣ p →
          ∀ i < m, p.coeff i = 0 := by
        intro m p ⟨q, hq⟩ i hi
        rw [hq, Polynomial.coeff_X_pow_mul']
        simp [not_le.mpr hi]
      have hmid0 : ((Polynomial.X - Polynomial.C (J.b k)) * J.jostPoly (k + 1)).coeff k = 0 := by
        have hd : Polynomial.X ^ (k + 1) ∣ (Polynomial.X - Polynomial.C (J.b k)) *
            J.jostPoly (k + 1) := dvd_mul_of_dvd_right (J.X_pow_dvd_jostPoly (k + 1)) _
        exact hcoeff_lt hd k (Nat.lt_succ_self k)
      have hlast0 : (Polynomial.C (J.a k) * J.jostPoly (k + 2)).coeff k = 0 := by
        have hd : Polynomial.X ^ (k + 2) ∣ Polynomial.C (J.a k) * J.jostPoly (k + 2) :=
          dvd_mul_of_dvd_right (J.X_pow_dvd_jostPoly (k + 2)) _
        exact hcoeff_lt hd k (by omega)
      rw [hmid0, hlast0, add_zero, sub_zero]
      exact mul_pos (inv_pos.mpr (J.aExt_pos k)) (ih (k + 1) (by omega))

/-- `y_0(0) > 0` for every eventually-free Jacobi matrix `J` (`main.tex:401`). -/
theorem jostFunction_eval_zero_pos (J : EventuallyFreeJacobi) :
    0 < J.jostFunction.eval 0 := by
  rw [jostFunction, ← Polynomial.coeff_zero_eq_eval_zero]
  exact J.coeff_jostPoly_pos 0

/-- `y_0(0) ≠ 0` in `ℂ` (`main.tex:401`). -/
theorem jostFunction_eval_zero_ne_zero (J : EventuallyFreeJacobi) :
    Polynomial.aeval (0 : ℂ) J.jostFunction ≠ 0 := by
  have h : Polynomial.aeval (0 : ℂ) J.jostFunction = ((J.jostFunction.eval 0 : ℝ) : ℂ) := by
    simpa using aeval_ofReal J.jostFunction 0
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt J.jostFunction_eval_zero_pos)

/-- Polynomial form of the three-term Jost recurrence:
`aExt(k) · X · y_k + b_k · X · y_{k+1} + a_k · X · y_{k+2} = (X^2 + 1) · y_{k+1}`. -/
theorem jostPoly_poly_identity (J : EventuallyFreeJacobi) (k : ℕ) :
    Polynomial.C (J.aExt k) * Polynomial.X * J.jostPoly k +
      Polynomial.C (J.b k) * Polynomial.X * J.jostPoly (k + 1) +
      Polynomial.C (J.a k) * Polynomial.X * J.jostPoly (k + 2) =
      (Polynomial.X ^ 2 + 1) * J.jostPoly (k + 1) := by
  have hrec := J.jostPoly_recurrence k
  have hmul : Polynomial.C (J.aExt k) * J.jostPoly k =
      (J.jostPoly (k + 1)).divX +
        (Polynomial.X - Polynomial.C (J.b k)) * J.jostPoly (k + 1) -
        Polynomial.C (J.a k) * J.jostPoly (k + 2) := by
    rw [hrec, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (ne_of_gt (J.aExt_pos k)),
      map_one, one_mul]
  have hmulX := congr_arg (fun p ↦ Polynomial.X * p) hmul
  rw [mul_sub, mul_add, J.X_mul_divX_jostPoly_succ k] at hmulX
  have h1 : Polynomial.C (J.aExt k) * Polynomial.X * J.jostPoly k =
      Polynomial.X * (Polynomial.C (J.aExt k) * J.jostPoly k) := by ring
  rw [h1, hmulX]
  ring

/-! ### 3. Jost Solutions in `ℓ²(ℕ)` and Real/Simple Roots in the Unit Disk -/

private theorem memℓp_jostPoly_aeval (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1) :
    Memℓp (fun k : ℕ ↦ Polynomial.aeval x (J.jostPoly (k + 1))) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  have hgeom : Summable (fun k : ℕ ↦ (‖x‖ ^ 2) ^ (k + 1)) := by
    have hlt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hs := (summable_geometric_of_lt_one h0 hlt).mul_left (‖x‖ ^ 2)
    exact hs.congr fun k ↦ (pow_succ' (‖x‖ ^ 2) k).symm
  rw [← summable_nat_add_iff N] at hgeom ⊢
  refine hgeom.congr fun k ↦ ?_
  rw [J.jostPoly_eq_X_pow_of_cutoff hN (by omega), map_pow, aeval_X, norm_pow, ← pow_mul,
    mul_comm, pow_mul]

/-- The `ℓ²(ℕ)` Jost solution vector `k ↦ y_{k+1}(x)` for `‖x‖ < 1`. -/
def jostVec (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ Polynomial.aeval x (J.jostPoly (k + 1)), J.memℓp_jostPoly_aeval hx⟩

/-- Coordinatewise evaluation of `J.jostVec hx`. -/
theorem jostVec_apply (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    (J.jostVec hx : ℕ → ℂ) k = Polynomial.aeval x (J.jostPoly (k + 1)) := by
  rfl

/-- For `0 < ‖x‖ < 1`, the Jost vector `J.jostVec hx` is nonzero. -/
theorem jostVec_ne_zero (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    J.jostVec hx ≠ 0 := by
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  intro hzero
  have hcoord : (J.jostVec hx : ℕ → ℂ) N = 0 := by rw [hzero]; rfl
  rw [jostVec_apply, J.jostPoly_eq_X_pow_of_cutoff hN (by omega), map_pow, aeval_X] at hcoord
  exact pow_ne_zero (N + 1) hx0 hcoord

/-- Evaluation of the three-term recurrence on `J.jostPoly` at any nonzero `x : ℂ`. -/
theorem jostPoly_eval_recurrence (J : EventuallyFreeJacobi) {x : ℂ} (hx0 : x ≠ 0) (k : ℕ) :
    (J.aExt k : ℂ) * Polynomial.aeval x (J.jostPoly k) +
      (J.b k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 1)) +
      (J.a k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 2)) =
      (x + x⁻¹) * Polynomial.aeval x (J.jostPoly (k + 1)) := by
  have h := congr_arg (Polynomial.aeval x) (J.jostPoly_poly_identity k)
  simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X] at h
  change (J.aExt k : ℂ) * x * Polynomial.aeval x (J.jostPoly k) +
    (J.b k : ℂ) * x * Polynomial.aeval x (J.jostPoly (k + 1)) +
    (J.a k : ℂ) * x * Polynomial.aeval x (J.jostPoly (k + 2)) =
    (x ^ 2 + 1) * Polynomial.aeval x (J.jostPoly (k + 1)) at h
  have hmul : x * ((J.aExt k : ℂ) * Polynomial.aeval x (J.jostPoly k) +
      (J.b k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 1)) +
      (J.a k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 2))) =
      x * ((x + x⁻¹) * Polynomial.aeval x (J.jostPoly (k + 1))) := by
    calc x * ((J.aExt k : ℂ) * Polynomial.aeval x (J.jostPoly k) +
          (J.b k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 1)) +
          (J.a k : ℂ) * Polynomial.aeval x (J.jostPoly (k + 2)))
        = (J.aExt k : ℂ) * x * Polynomial.aeval x (J.jostPoly k) +
          (J.b k : ℂ) * x * Polynomial.aeval x (J.jostPoly (k + 1)) +
          (J.a k : ℂ) * x * Polynomial.aeval x (J.jostPoly (k + 2)) := by ring
      _ = (x ^ 2 + 1) * Polynomial.aeval x (J.jostPoly (k + 1)) := h
      _ = x * ((x + x⁻¹) * Polynomial.aeval x (J.jostPoly (k + 1))) := by
          field_simp [hx0]
  exact mul_left_cancel₀ hx0 hmul

/-- If `y_0(x) = 0` with `‖x‖ < 1`, then `J.jostVec hx` is an eigenvector of `J.toOp` with
eigenvalue `x + x⁻¹`. -/
theorem toOp_jostVec_of_root (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1)
    (hroot : Polynomial.aeval x J.jostFunction = 0) :
    J.toOp (J.jostVec hx) = (x + x⁻¹) • J.jostVec hx := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact J.jostFunction_eval_zero_ne_zero hroot
  ext k
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, jostVec_apply]
  cases k with
  | zero =>
    rw [toOp_apply_zero, jostVec_apply, jostVec_apply]
    have h0 := J.jostPoly_eval_recurrence hx0 0
    change (1 : ℂ) * Polynomial.aeval x J.jostFunction +
      (J.b 0 : ℂ) * Polynomial.aeval x (J.jostPoly 1) +
      (J.a 0 : ℂ) * Polynomial.aeval x (J.jostPoly 2) =
      (x + x⁻¹) * Polynomial.aeval x (J.jostPoly 1) at h0
    rw [hroot, mul_zero, zero_add] at h0
    exact h0
  | succ k =>
    rw [toOp_apply_succ, jostVec_apply, jostVec_apply, jostVec_apply]
    exact J.jostPoly_eval_recurrence hx0 (k + 1)

/-- Every root of `y_0(x)` in the complex open unit disk `{x ∈ ℂ | ‖x‖ < 1}` is real
(`main.tex:401`). -/
theorem jostFunction_root_im_eq_zero (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1)
    (hroot : Polynomial.aeval x J.jostFunction = 0) :
    x.im = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact J.jostFunction_eval_zero_ne_zero hroot
  let u := J.jostVec hx
  have hu_ne : u ≠ 0 := J.jostVec_ne_zero hx hx0
  have heig : J.toOp u = (x + x⁻¹) • u := J.toOp_jostVec_of_root hx hroot
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp J.isSelfAdjoint_toOp) u u
  change ⟪J.toOp u, u⟫_ℂ = ⟪u, J.toOp u⟫_ℂ at hsym
  rw [heig, inner_smul_left, inner_smul_right] at hsym
  have hu_inner : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  have hconj : (starRingEnd ℂ) (x + x⁻¹) = x + x⁻¹ := mul_right_cancel₀ hu_inner hsym
  have him : (x + x⁻¹).im = 0 := by
    have h := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  have hnorm_sq : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have hinv_im : (x⁻¹).im = -x.im / ‖x‖ ^ 2 := by
    rw [Complex.inv_im, hnorm_sq]
  rw [Complex.add_im, hinv_im] at him
  have hns_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hns_lt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hfact : x.im * (1 - (‖x‖ ^ 2)⁻¹) = 0 := by
    have : x.im + -x.im / ‖x‖ ^ 2 = x.im * (1 - (‖x‖ ^ 2)⁻¹) := by ring
    rwa [← this]
  have hne : 1 - (‖x‖ ^ 2)⁻¹ ≠ 0 := by
    have h1 : 1 < (‖x‖ ^ 2)⁻¹ := (one_lt_inv₀ hns_pos).mpr hns_lt
    linarith
  exact (mul_eq_zero.mp hfact).resolve_right hne

/-- Every root of `y_0(x)` in the complex open unit disk `{x ∈ ℂ | ‖x‖ < 1}` is simple:
`y_0'(x) ≠ 0` (`main.tex:401`). -/
theorem jostFunction_root_deriv_ne_zero (J : EventuallyFreeJacobi) {x : ℂ} (hx : ‖x‖ < 1)
    (hroot : Polynomial.aeval x J.jostFunction = 0) :
    Polynomial.aeval x J.jostFunction.derivative ≠ 0 := by
  have him : x.im = 0 := J.jostFunction_root_im_eq_zero hx hroot
  let r : ℝ := x.re
  have hxr : x = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hr_abs : |r| < 1 := by
    have hnorm : ‖x‖ = |r| := by rw [hxr, Complex.norm_real, Real.norm_eq_abs]
    rwa [← hnorm]
  have hroot_r : J.jostFunction.eval r = 0 := by
    rw [hxr, aeval_ofReal] at hroot
    exact Complex.ofReal_eq_zero.mp hroot
  have hr0 : r ≠ 0 := by
    intro hr0_eq
    rw [hr0_eq] at hroot_r
    exact ne_of_gt J.jostFunction_eval_zero_pos hroot_r
  -- Work with real evaluations `u k = y_k(r)` and `v k = y_k'(r)`.
  let u : ℕ → ℝ := fun k ↦ (J.jostPoly k).eval r
  let v : ℕ → ℝ := fun k ↦ (J.jostPoly k).derivative.eval r
  have hu_rec : ∀ k : ℕ,
      J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2) = (r + r⁻¹) * u (k + 1) := by
    intro k
    have h := congr_arg (Polynomial.eval r) (J.jostPoly_poly_identity k)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one] at h
    have hmul : r * (J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2)) =
        r * ((r + r⁻¹) * u (k + 1)) := by
      calc r * (J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2))
          = J.aExt k * r * u k + J.b k * r * u (k + 1) + J.a k * r * u (k + 2) := by ring
        _ = (r ^ 2 + 1) * u (k + 1) := h
        _ = r * ((r + r⁻¹) * u (k + 1)) := by field_simp [hr0]
    exact mul_left_cancel₀ hr0 hmul
  have hv_rec : ∀ k : ℕ,
      J.aExt k * v k + J.b k * v (k + 1) + J.a k * v (k + 2) =
        (1 - (r ^ 2)⁻¹) * u (k + 1) + (r + r⁻¹) * v (k + 1) := by
    intro k
    have hd := congr_arg (fun p ↦ Polynomial.eval r p.derivative) (J.jostPoly_poly_identity k)
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.derivative_one,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one] at hd
    norm_num at hd
    have hmul : r * (J.aExt k * v k + J.b k * v (k + 1) + J.a k * v (k + 2)) =
        r * ((1 - (r ^ 2)⁻¹) * u (k + 1) + (r + r⁻¹) * v (k + 1)) := by
      have h1 : J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2) =
          (r + r⁻¹) * u (k + 1) := hu_rec k
      have h2 : r * (J.aExt k * v k + J.b k * v (k + 1) + J.a k * v (k + 2)) =
          (2 * r * u (k + 1) + (r ^ 2 + 1) * v (k + 1)) -
            (J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2)) := by
        linarith
      rw [h2, h1]
      field_simp [hr0]
      ring
    exact mul_left_cancel₀ hr0 hmul
  -- Discrete Wronskian telescoping identity for all `M : ℕ`.
  let W : ℕ → ℝ := fun k ↦ J.aExt k * (u k * v (k + 1) - v k * u (k + 1))
  have hstep : ∀ k : ℕ, W (k + 1) - W k = (1 - (r ^ 2)⁻¹) * u (k + 1) ^ 2 := by
    intro k
    have h1 := hu_rec k
    have h2 := hv_rec k
    have ha : J.aExt (k + 1) = J.a k := rfl
    dsimp only [W]
    rw [ha]
    have hcomb : u (k + 1) * (J.aExt k * v k + J.b k * v (k + 1) + J.a k * v (k + 2)) -
        v (k + 1) * (J.aExt k * u k + J.b k * u (k + 1) + J.a k * u (k + 2)) =
        u (k + 1) * ((1 - (r ^ 2)⁻¹) * u (k + 1) + (r + r⁻¹) * v (k + 1)) -
        v (k + 1) * ((r + r⁻¹) * u (k + 1)) := by
      rw [h1, h2]
    linarith
  have htelesc : ∀ M : ℕ, W M - W 0 = (1 - (r ^ 2)⁻¹) * ∑ k ∈ Finset.range M, u (k + 1) ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, ← hstep M]
      ring
  -- Evaluate at `M = N + 1`: `W (N + 1) = r^(2(N + 1)) > 0` while `W (N + 1) - W 0 < 0`.
  set N := Classical.choose J.eventually_free
  have hN := Classical.choose_spec J.eventually_free
  have hWN1 : W (N + 1) = r ^ (2 * (N + 1)) := by
    dsimp only [W, u, v]
    have haM : J.aExt (N + 1) = 1 := (hN N le_rfl).1
    have hpM : J.jostPoly (N + 1) = Polynomial.X ^ (N + 1) :=
      J.jostPoly_eq_X_pow_of_cutoff hN (Nat.lt_succ_self N)
    have hpM1 : J.jostPoly (N + 2) = Polynomial.X ^ (N + 2) :=
      J.jostPoly_eq_X_pow_of_cutoff hN (by omega)
    rw [haM, one_mul, hpM, hpM1, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Nat.add_sub_cancel]
    have hpow : 2 * (N + 1) = N + N + 2 := by omega
    rw [hpow, pow_add, pow_add]
    push_cast
    ring
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  have hr_sq_lt : r ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  have hcoeff_neg : 1 - (r ^ 2)⁻¹ < 0 := by
    have : 1 < (r ^ 2)⁻¹ := (one_lt_inv₀ hr_sq_pos).mpr hr_sq_lt
    linarith
  have hterm_pos : 0 < u (N + 1) ^ 2 := by
    dsimp only [u]
    rw [J.jostPoly_eq_X_pow_of_cutoff hN (Nat.lt_succ_self N), Polynomial.eval_pow,
      Polynomial.eval_X]
    exact sq_pos_of_ne_zero (pow_ne_zero _ hr0)
  have hsum_ge : u (N + 1) ^ 2 ≤ ∑ k ∈ Finset.range (N + 1), u (k + 1) ^ 2 := by
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    exact Finset.single_le_sum (f := fun k ↦ u (k + 1) ^ 2)
      (fun k _ ↦ sq_nonneg (u (k + 1))) hmem
  have hdiff_neg : W (N + 1) - W 0 < 0 := by
    rw [htelesc (N + 1)]
    exact mul_neg_of_neg_of_pos hcoeff_neg (lt_of_lt_of_le hterm_pos hsum_ge)
  have hWN1_pos : 0 < W (N + 1) := by
    rw [hWN1, pow_mul]
    exact pow_pos hr_sq_pos (N + 1)
  have hW0_pos : 0 < W 0 := by linarith
  have hW0_eq : W 0 = -(v 0 * u 1) := by
    dsimp only [W, aExt, u]
    have hu0 : (J.jostPoly 0).eval r = 0 := hroot_r
    rw [hu0]
    ring
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    rw [hW0_eq, hv0, zero_mul, neg_zero] at hW0_pos
    exact lt_irrefl 0 hW0_pos
  rw [hxr, aeval_ofReal]
  exact Complex.ofReal_ne_zero.mpr hv0_ne

/-! ### 4. Complete Characterization of the Point Spectrum of `J` -/

private theorem tail_recurrence_zero_of_abs_le_two {u : ℕ → ℂ} {lam : ℝ} {N : ℕ}
    (htend : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0))
    (hrec : ∀ k, N ≤ k → u k + u (k + 2) = (lam : ℂ) * u (k + 1))
    (hlam : |lam| ≤ 2) :
    u N = 0 ∧ u (N + 1) = 0 := by
  by_cases hlt : |lam| < 2
  · -- Case `|lam| < 2`: write `lam = 2 cos θ` with `θ ∈ (0, π)`.
    have hhalf_lt : |lam / 2| < 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmem : lam / 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hhalf_lt
    let θ : ℝ := Real.arccos (lam / 2)
    have hcos : Real.cos θ = lam / 2 := Real.cos_arccos (le_of_lt hmem.1) (le_of_lt hmem.2)
    have hsin_pos : 0 < Real.sin θ := by
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.mpr (by nlinarith [hmem.1, hmem.2])
    let ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let ωb : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    have hω_norm : ‖ω‖ = 1 := by
      have : Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I := by ring
      rw [show ω = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) by simp [ω, this]]
      exact Complex.norm_exp_ofReal_mul_I θ
    have hωb_norm : ‖ωb‖ = 1 := by
      have : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [show ωb = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp [ωb, this]]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hsum_ω : ω + ωb = (lam : ℂ) := by
      have hcos_c : Complex.cos (θ : ℂ) = ((lam / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, hcos]
      rw [Complex.cos] at hcos_c
      have h1 : ω = Complex.exp ((θ : ℂ) * Complex.I) := by simp [ω, mul_comm]
      have h2 : ωb = Complex.exp (-(θ : ℂ) * Complex.I) := by simp [ωb]; ring_nf
      rw [h1, h2]
      have h3 := congr_arg (fun z : ℂ ↦ 2 * z) hcos_c
      push_cast at h3
      linear_combination h3
    have hprod_ω : ω * ωb = 1 := by
      simp only [ω, ωb, ← Complex.exp_add]
      have : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    -- Show `u (k + 1) - ωb * u k` has constant norm for `k ≥ N`.
    have hstep1 : ∀ m : ℕ, u (N + m + 1) - ωb * u (N + m) = ω ^ m * (u (N + 1) - ωb * u N) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hr := hrec (N + m) (Nat.le_add_right N m)
        have hcalc : u (N + (m + 1) + 1) - ωb * u (N + (m + 1)) =
            ω * (u (N + m + 1) - ωb * u (N + m)) := by
          have : N + (m + 1) + 1 = N + m + 2 := by omega
          rw [this]
          have hsub : u (N + m + 2) = (lam : ℂ) * u (N + m + 1) - u (N + m) := by
            linear_combination hr
          rw [hsub, ← hsum_ω]
          linear_combination u (N + m) * hprod_ω
        rw [hcalc, ih, pow_succ', mul_assoc]
    have hstep2 : ∀ m : ℕ, u (N + m + 1) - ω * u (N + m) = ωb ^ m * (u (N + 1) - ω * u N) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hr := hrec (N + m) (Nat.le_add_right N m)
        have hcalc : u (N + (m + 1) + 1) - ω * u (N + (m + 1)) =
            ωb * (u (N + m + 1) - ω * u (N + m)) := by
          have : N + (m + 1) + 1 = N + m + 2 := by omega
          rw [this]
          have hsub : u (N + m + 2) = (lam : ℂ) * u (N + m + 1) - u (N + m) := by
            linear_combination hr
          rw [hsub, ← hsum_ω]
          linear_combination u (N + m) * hprod_ω
        rw [hcalc, ih, pow_succ', mul_assoc]
    have ha : Tendsto (fun m : ℕ ↦ ‖u (N + m + 1)‖) atTop (𝓝 0) :=
      (htend.comp (tendsto_const_add_atTop (N + 1))).congr
        (fun m ↦ by dsimp only [Function.comp_apply]; congr 2; omega)
    have hb : Tendsto (fun m : ℕ ↦ ‖u (N + m)‖) atTop (𝓝 0) :=
      htend.comp (tendsto_const_add_atTop N)
    have ht1 : Tendsto (fun m : ℕ ↦ ‖u (N + m + 1) - ωb * u (N + m)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using ha.add hb)
      calc ‖u (N + m + 1) - ωb * u (N + m)‖
          ≤ ‖u (N + m + 1)‖ + ‖ωb * u (N + m)‖ := norm_sub_le _ _
        _ = ‖u (N + m + 1)‖ + ‖u (N + m)‖ := by rw [norm_mul, hωb_norm, one_mul]
    have ht2 : Tendsto (fun m : ℕ ↦ ‖u (N + m + 1) - ω * u (N + m)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using ha.add hb)
      calc ‖u (N + m + 1) - ω * u (N + m)‖
          ≤ ‖u (N + m + 1)‖ + ‖ω * u (N + m)‖ := norm_sub_le _ _
        _ = ‖u (N + m + 1)‖ + ‖u (N + m)‖ := by rw [norm_mul, hω_norm, one_mul]
    have hconst1 : (fun m : ℕ ↦ ‖u (N + m + 1) - ωb * u (N + m)‖) =
        fun _ ↦ ‖u (N + 1) - ωb * u N‖ := by
      ext m
      rw [hstep1 m, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    have hconst2 : (fun m : ℕ ↦ ‖u (N + m + 1) - ω * u (N + m)‖) =
        fun _ ↦ ‖u (N + 1) - ω * u N‖ := by
      ext m
      rw [hstep2 m, norm_mul, norm_pow, hωb_norm, one_pow, one_mul]
    rw [hconst1] at ht1
    rw [hconst2] at ht2
    have hz1 : u (N + 1) - ωb * u N = 0 :=
      norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht1)
    have hz2 : u (N + 1) - ω * u N = 0 :=
      norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht2)
    have hω_ne : ω - ωb ≠ 0 := by
      intro heq
      have him := congr_arg Complex.im heq
      have h1 : ω.im = Real.sin θ := by
        have h : ω = Complex.exp ((θ : ℂ) * Complex.I) := by simp [ω, mul_comm]
        rw [h, Complex.exp_ofReal_mul_I_im]
      have h2 : ωb.im = -Real.sin θ := by
        have h : ωb = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
          simp only [ωb]; congr 1; push_cast; ring
        rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp only [Complex.sub_im, Complex.zero_im, h1, h2] at him
      linarith
    have huN : u N = 0 := by
      have hdiff : (ω - ωb) * u N = 0 := by linear_combination hz1 - hz2
      exact (mul_eq_zero.mp hdiff).resolve_left hω_ne
    have huN1 : u (N + 1) = 0 := by
      rw [huN, mul_zero, sub_zero] at hz1
      exact hz1
    exact ⟨huN, huN1⟩
  · -- Case `|lam| = 2`: `lam = 2` or `lam = -2`.
    have heq : lam = 2 ∨ lam = -2 := by
      have : |lam| = 2 := le_antisymm hlam (le_of_not_gt hlt)
      exact abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp this
    let s : ℂ := if lam = 2 then 1 else -1
    have hs_sq : s * s = 1 := by rcases heq with rfl | rfl <;> norm_num [s]
    have hs_norm : ‖s‖ = 1 := by rcases heq with rfl | rfl <;> norm_num [s]
    have hlam_s : (lam : ℂ) = 2 * s := by rcases heq with rfl | rfl <;> norm_num [s]
    let w : ℕ → ℂ := fun m ↦ s ^ m * u (N + m)
    have hw_lin : ∀ m : ℕ, w m = w 0 + (m : ℂ) * (w 1 - w 0) := by
      have hdiff : ∀ m : ℕ, w (m + 1) - w m = w 1 - w 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          have hr := hrec (N + m) (Nat.le_add_right N m)
          have hstep : w (m + 2) - 2 * w (m + 1) + w m = 0 := by
            dsimp only [w]
            have h1 : s ^ (m + 2) * u (N + (m + 2)) =
                s ^ m * (s * s) * u (N + m + 2) := by
              rw [show N + (m + 2) = N + m + 2 by omega]; ring
            have h2 : 2 * (s ^ (m + 1) * u (N + (m + 1))) =
                s ^ m * (2 * s) * u (N + m + 1) := by
              rw [show N + (m + 1) = N + m + 1 by omega]; ring
            rw [h1, h2, hs_sq, mul_one, ← hlam_s]
            linear_combination s ^ m * hr
          linear_combination hstep + ih
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        push_cast
        linear_combination ih + hdiff m
    have hwt : Tendsto (fun m : ℕ ↦ ‖w m‖) atTop (𝓝 0) := by
      have h : (fun m : ℕ ↦ ‖w m‖) = (fun m : ℕ ↦ ‖u (N + m)‖) := by
        ext m; simp [w, norm_pow, hs_norm]
      rw [h]
      exact htend.comp (tendsto_const_add_atTop N)
    have hdiff0 : w 1 - w 0 = 0 := by
      by_contra hne
      have hdpos : 0 < ‖w 1 - w 0‖ := norm_pos_iff.mpr hne
      have hbound : ∀ m : ℕ, (m : ℝ) * ‖w 1 - w 0‖ - ‖w 0‖ ≤ ‖w m‖ := fun m ↦ by
        rw [hw_lin m]
        have h1 := norm_sub_norm_le ((m : ℂ) * (w 1 - w 0)) (-w 0)
        simpa [sub_neg_eq_add, add_comm, norm_mul, Complex.norm_natCast] using h1
      have hinf : Tendsto (fun m : ℕ ↦ (m : ℝ) * ‖w 1 - w 0‖ - ‖w 0‖) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hdpos).atTop_add tendsto_const_nhds
      have hbot : Tendsto (fun m : ℕ ↦ ‖w m‖) atTop atTop :=
        tendsto_atTop_mono hbound hinf
      exact not_tendsto_atTop_of_tendsto_nhds hwt hbot
    have hw0 : w 0 = 0 := by
      have hconst : (fun m : ℕ ↦ ‖w m‖) = fun _ ↦ ‖w 0‖ := by
        ext m; rw [hw_lin m, hdiff0, mul_zero, add_zero]
      rw [hconst] at hwt
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hwt)
    have huN : u N = 0 := by simpa [w] using hw0
    have huN1 : u (N + 1) = 0 := by
      have hw1 : w 1 = 0 := by linear_combination hdiff0 + hw0
      have h1 : s * u (N + 1) = 0 := by simpa [w] using hw1
      exact (mul_eq_zero.mp h1).resolve_left (by
        intro hs0; rw [hs0, zero_mul] at hs_sq; exact zero_ne_one hs_sq)
    exact ⟨huN, huN1⟩

/-- A real number `λ` is an eigenvalue of an eventually-free Jacobi operator `J.toOp` if and only
if `λ = x + x⁻¹` for some `x ∈ (-1, 1) \ {0}` with `y_0(x) = 0` (`main.tex:402-405`). -/
theorem isEigenvalue_toOp_iff (J : EventuallyFreeJacobi) (lam : ℝ) :
    (∃ u : lp (fun _ : ℕ ↦ ℂ) 2, u ≠ 0 ∧ J.toOp u = (lam : ℂ) • u) ↔
      ∃ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 ∧ x ≠ 0 ∧ J.jostFunction.eval x = 0 ∧ lam = x + x⁻¹ := by
  constructor
  · rintro ⟨u, hu_ne, heig⟩
    set N := Classical.choose J.eventually_free
    have hN := Classical.choose_spec J.eventually_free
    have hcoord0 : (J.b 0 : ℂ) * (u : ℕ → ℂ) 0 + (J.a 0 : ℂ) * (u : ℕ → ℂ) 1 =
        (lam : ℂ) * (u : ℕ → ℂ) 0 := by
      have h := congr_arg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (v : ℕ → ℂ) 0) heig
      simp only [toOp_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have hcoordS : ∀ k : ℕ, (J.a k : ℂ) * (u : ℕ → ℂ) k +
        (J.b (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 1) +
        (J.a (k + 1) : ℂ) * (u : ℕ → ℂ) (k + 2) = (lam : ℂ) * (u : ℕ → ℂ) (k + 1) := by
      intro k
      have h := congr_arg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (v : ℕ → ℂ) (k + 1)) heig
      simp only [toOp_apply_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have hrec_tail : ∀ k : ℕ, N ≤ k →
        (u : ℕ → ℂ) k + (u : ℕ → ℂ) (k + 2) = (lam : ℂ) * (u : ℕ → ℂ) (k + 1) := by
      intro k hk
      have h := hcoordS k
      rw [(hN k hk).1, (hN (k + 1) (by omega)).2, (hN (k + 1) (by omega)).1] at h
      simpa using h
    have htend : Tendsto (fun k : ℕ ↦ ‖(u : ℕ → ℂ) k‖) atTop (𝓝 0) := by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum := (lp.memℓp u).summable h2
      have hsq : Tendsto (fun k : ℕ ↦ ‖(u : ℕ → ℂ) k‖ ^ 2) atTop (𝓝 0) := by
        have h0 := hsum.tendsto_cofinite_zero
        rw [Nat.cofinite_eq_atTop] at h0
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h0
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    -- Downward uniqueness: if `u N = 0` and `u (N + 1) = 0`, then `u = 0`.
    have htail_ne : ¬ ((u : ℕ → ℂ) N = 0 ∧ (u : ℕ → ℂ) (N + 1) = 0) := by
      rintro ⟨h0, h1⟩
      have hge : ∀ m : ℕ, (u : ℕ → ℂ) (N + m) = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          match m with
          | 0 => simpa using h0
          | 1 => simpa using h1
          | m + 2 =>
            have hr := hrec_tail (N + m) (Nat.le_add_right N m)
            have hm0 := ih m (by omega)
            have hm1 := ih (m + 1) (by omega)
            rw [show N + (m + 2) = N + m + 2 by omega]
            rw [hm0, show N + m + 1 = N + (m + 1) by omega, hm1] at hr
            simpa using hr
      have hle : ∀ d k : ℕ, N - k ≤ d → (u : ℕ → ℂ) k = 0 := by
        intro d
        induction d with
        | zero =>
          intro k hk
          have : k = N + (k - N) := by omega
          rw [this]; exact hge (k - N)
        | succ d ih =>
          intro k hk
          by_cases hkn : N ≤ k
          · have : k = N + (k - N) := by omega
            rw [this]; exact hge (k - N)
          · have hr := hcoordS k
            have hk1 := ih (k + 1) (by omega)
            have hk2 := ih (k + 2) (by omega)
            rw [hk1, hk2] at hr
            simp only [mul_zero, add_zero] at hr
            have ha0 : (J.a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (J.a_pos k))
            exact (mul_eq_zero.mp hr).resolve_left ha0
      apply hu_ne
      ext k
      exact hle (N - k) k le_rfl
    -- Hence `|lam| > 2`.
    have hlam_gt : 2 < |lam| := by
      by_contra hle
      exact htail_ne (tail_recurrence_zero_of_abs_le_two htend hrec_tail (not_lt.mp hle))
    -- Construct the unique root `x ∈ (-1, 1) \ {0}` of `x + x⁻¹ = lam`.
    let s : ℝ := if 0 ≤ lam then 1 else -1
    have hs_sq : s ^ 2 = 1 := by by_cases h : 0 ≤ lam <;> simp [s, h]
    have hs_lam : s * lam = |lam| := by
      by_cases h : 0 ≤ lam
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    have hdisc_pos : 0 < lam ^ 2 - 4 := by
      have h4 : 4 < |lam| ^ 2 := by nlinarith
      rw [sq_abs] at h4
      linarith
    let x : ℝ := (lam - s * Real.sqrt (lam ^ 2 - 4)) / 2
    let y : ℝ := (lam + s * Real.sqrt (lam ^ 2 - 4)) / 2
    have hxy_sum : x + y = lam := by dsimp only [x, y]; ring
    have hxy_prod : x * y = 1 := by
      dsimp only [x, y]
      have hsq : Real.sqrt (lam ^ 2 - 4) ^ 2 = lam ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc_pos)
      calc (lam - s * Real.sqrt (lam ^ 2 - 4)) / 2 * ((lam + s * Real.sqrt (lam ^ 2 - 4)) / 2)
          = (lam ^ 2 - s ^ 2 * Real.sqrt (lam ^ 2 - 4) ^ 2) / 4 := by ring
        _ = (lam ^ 2 - 1 * (lam ^ 2 - 4)) / 4 := by rw [hs_sq, hsq]
        _ = 1 := by ring
    have hx_ne : x ≠ 0 := by intro hx0; rw [hx0, zero_mul] at hxy_prod; exact zero_ne_one hxy_prod
    have hy_eq : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy_prod
    have hlam_eq : lam = x + x⁻¹ := by rw [← hy_eq, hxy_sum]
    have hy_gt : 1 < |y| := by
      have hsy : s * y = (|lam| + Real.sqrt (lam ^ 2 - 4)) / 2 := by
        dsimp only [y]
        have : s * ((lam + s * Real.sqrt (lam ^ 2 - 4)) / 2) =
            (s * lam + s ^ 2 * Real.sqrt (lam ^ 2 - 4)) / 2 := by ring
        rw [this, hs_lam, hs_sq, one_mul]
      have hsqrt_pos : 0 < Real.sqrt (lam ^ 2 - 4) := Real.sqrt_pos.mpr hdisc_pos
      have h1 : 1 < s * y := by rw [hsy]; linarith
      have habs_s : |s| = 1 := by by_cases h : 0 ≤ lam <;> simp [s, h]
      calc (1 : ℝ) < s * y := h1
        _ ≤ |s * y| := le_abs_self _
        _ = |y| := by rw [abs_mul, habs_s, one_mul]
    have hx_lt : |x| < 1 := by
      have hprod_abs : |x| * |y| = 1 := by rw [← abs_mul, hxy_prod, abs_one]
      have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
      nlinarith
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx_lt
    -- Solve the tail recurrence `u (N + m) = A * x^m + B * y^m` and show `B = 0`.
    have hxy_ne : (y : ℂ) - (x : ℂ) ≠ 0 := by
      intro heq
      have hr : y = x := Complex.ofReal_injective (sub_eq_zero.mp heq)
      rw [hr] at hy_gt
      linarith
    let B : ℂ := ((u : ℕ → ℂ) (N + 1) - (x : ℂ) * (u : ℕ → ℂ) N) / ((y : ℂ) - (x : ℂ))
    let A : ℂ := ((y : ℂ) * (u : ℕ → ℂ) N - (u : ℕ → ℂ) (N + 1)) / ((y : ℂ) - (x : ℂ))
    have htail_form : ∀ m : ℕ, (u : ℕ → ℂ) (N + m) = A * (x : ℂ) ^ m + B * (y : ℂ) ^ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 =>
          simp only [add_zero, pow_zero, mul_one, A, B]
          field_simp [hxy_ne]
          ring
        | 1 =>
          simp only [pow_one, A, B]
          field_simp [hxy_ne]
          ring
        | m + 2 =>
          have hr := hrec_tail (N + m) (Nat.le_add_right N m)
          have hm0 := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          rw [show N + (m + 2) = N + m + 2 by omega]
          have hsub : (u : ℕ → ℂ) (N + m + 2) =
              ((x : ℂ) + (y : ℂ)) * (u : ℕ → ℂ) (N + m + 1) - (u : ℕ → ℂ) (N + m) := by
            have hsum_c : (lam : ℂ) = (x : ℂ) + (y : ℂ) := by exact_mod_cast hxy_sum.symm
            rw [← hsum_c]
            linear_combination hr
          rw [hsub, show N + m + 1 = N + (m + 1) by omega, hm0, hm1]
          have hprod_c : (x : ℂ) * (y : ℂ) = 1 := by exact_mod_cast hxy_prod
          have hpowx : (x : ℂ) ^ (m + 2) = (x : ℂ) * (x : ℂ) ^ (m + 1) := by ring
          have hpowy : (y : ℂ) ^ (m + 2) = (y : ℂ) * (y : ℂ) ^ (m + 1) := by ring
          have hpx : (x : ℂ) ^ (m + 1) = (x : ℂ) * (x : ℂ) ^ m := by ring
          have hpy : (y : ℂ) ^ (m + 1) = (y : ℂ) * (y : ℂ) ^ m := by ring
          rw [hpowx, hpowy, hpx, hpy]
          linear_combination (A * (x : ℂ) ^ m + B * (y : ℂ) ^ m) * hprod_c
    have hB0 : B = 0 := by
      by_contra hBne
      have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hBne
      have hx_t : Tendsto (fun m : ℕ ↦ ‖A * (x : ℂ) ^ m‖) atTop (𝓝 0) := by
        have h : (fun m : ℕ ↦ ‖A * (x : ℂ) ^ m‖) = fun m ↦ ‖A‖ * |x| ^ m := by
          ext m; simp [norm_pow, Complex.norm_real]
        rw [h]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx_lt).const_mul ‖A‖
      have hu_t : Tendsto (fun m : ℕ ↦ ‖(u : ℕ → ℂ) (N + m)‖) atTop (𝓝 0) :=
        htend.comp (tendsto_const_add_atTop N)
      have hBy_t : Tendsto (fun m : ℕ ↦ ‖B * (y : ℂ) ^ m‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using hu_t.add hx_t)
        have h1 : B * (y : ℂ) ^ m = (u : ℕ → ℂ) (N + m) - A * (x : ℂ) ^ m := by
          linear_combination -(htail_form m)
        rw [h1]
        calc ‖(u : ℕ → ℂ) (N + m) - A * (x : ℂ) ^ m‖
            ≤ ‖(u : ℕ → ℂ) (N + m)‖ + ‖A * (x : ℂ) ^ m‖ := norm_sub_le _ _
          _ = ‖(u : ℕ → ℂ) (N + m)‖ + ‖A‖ * |x| ^ m := by simp [Complex.norm_real]
      have hBy_inf : Tendsto (fun m : ℕ ↦ ‖B * (y : ℂ) ^ m‖) atTop atTop := by
        have h : (fun m : ℕ ↦ ‖B * (y : ℂ) ^ m‖) = fun m ↦ ‖B‖ * |y| ^ m := by
          ext m; simp [norm_pow, Complex.norm_real]
        rw [h]
        exact (tendsto_pow_atTop_atTop_of_one_lt hy_gt).const_mul_atTop hBpos
      exact not_tendsto_atTop_of_tendsto_nhds hBy_t hBy_inf
    -- Hence `u (N + m) = c * x^(N + m + 1) = c * y_{N + m + 1}(x)` with `c ≠ 0`.
    let c : ℂ := A * ((x : ℂ) ^ (N + 1))⁻¹
    have hx_c_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
    have hA_ne : A ≠ 0 := by
      intro hA0
      apply htail_ne
      constructor
      · simpa [hA0, hB0] using htail_form 0
      · simpa [hA0, hB0] using htail_form 1
    have hc_ne : c ≠ 0 := mul_ne_zero hA_ne (inv_ne_zero (pow_ne_zero _ hx_c_ne))
    have hmatch_tail : ∀ m : ℕ,
        (u : ℕ → ℂ) (N + m) = c * Polynomial.aeval (x : ℂ) (J.jostPoly (N + m + 1)) := by
      intro m
      rw [htail_form m, hB0, zero_mul, add_zero,
        J.jostPoly_eq_X_pow_of_cutoff hN (by omega), map_pow, aeval_X]
      dsimp only [c]
      have hpow : (x : ℂ) ^ (N + m + 1) = (x : ℂ) ^ (N + 1) * (x : ℂ) ^ m := by
        rw [← pow_add]; congr 1; omega
      have hpx : (x : ℂ) ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hx_c_ne
      rw [hpow, mul_assoc, ← mul_assoc ((x : ℂ) ^ (N + 1))⁻¹, inv_mul_cancel₀ hpx, one_mul]
    have hmatch : ∀ k : ℕ, (u : ℕ → ℂ) k = c * Polynomial.aeval (x : ℂ) (J.jostPoly (k + 1)) := by
      suffices h : ∀ d k : ℕ, N - k ≤ d →
          (u : ℕ → ℂ) k = c * Polynomial.aeval (x : ℂ) (J.jostPoly (k + 1)) from
        fun k ↦ h (N - k) k le_rfl
      intro d
      induction d with
      | zero =>
        intro k hk
        have hkn : N ≤ k := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
        exact hmatch_tail m
      | succ d ih =>
        intro k hk
        by_cases hkn : N ≤ k
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
          exact hmatch_tail m
        · have hk1 := ih (k + 1) (by omega)
          have hk2 := ih (k + 2) (by omega)
          have h1 := hcoordS k
          have h2 := J.jostPoly_eval_recurrence hx_c_ne (k + 1)
          have hlam_c : (lam : ℂ) = (x : ℂ) + (x : ℂ)⁻¹ := by exact_mod_cast hlam_eq
          rw [hlam_c, hk1, hk2] at h1
          have ha_eq : J.aExt (k + 1) = J.a k := rfl
          rw [ha_eq] at h2
          have hdiff : (J.a k : ℂ) * ((u : ℕ → ℂ) k -
              c * Polynomial.aeval (x : ℂ) (J.jostPoly (k + 1))) = 0 := by
            linear_combination h1 - c * h2
          have ha_ne : (J.a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (J.a_pos k))
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha_ne)
    -- Evaluate at `k = 0` to get `c * y_0(x) = 0`, hence `y_0(x) = 0`.
    have h0_rec := J.jostPoly_eval_recurrence hx_c_ne 0
    have hlam_c : (lam : ℂ) = (x : ℂ) + (x : ℂ)⁻¹ := by exact_mod_cast hlam_eq
    rw [hmatch 0, hmatch 1, hlam_c] at hcoord0
    have hcy0 : c * Polynomial.aeval (x : ℂ) J.jostFunction = 0 := by
      change c * Polynomial.aeval (x : ℂ) (J.jostPoly 0) = 0
      have ha0 : (J.aExt 0 : ℂ) = 1 := by simp [aExt]
      rw [ha0, one_mul] at h0_rec
      linear_combination c * h0_rec - hcoord0
    have hy0_c : Polynomial.aeval (x : ℂ) J.jostFunction = 0 :=
      (mul_eq_zero.mp hcy0).resolve_left hc_ne
    have hy0_r : J.jostFunction.eval x = 0 := by
      rw [aeval_ofReal] at hy0_c
      exact Complex.ofReal_eq_zero.mp hy0_c
    exact ⟨x, hx_Ioo, hx_ne, hy0_r, hlam_eq⟩
  · rintro ⟨x, hx_Ioo, hx_ne, hy0, rfl⟩
    have hx_norm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr hx_Ioo
    have hx_c_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
    have hy0_c : Polynomial.aeval (x : ℂ) J.jostFunction = 0 := by
      rw [aeval_ofReal, hy0, Complex.ofReal_zero]
    refine ⟨J.jostVec hx_norm, J.jostVec_ne_zero hx_norm hx_c_ne, ?_⟩
    simpa using J.toOp_jostVec_of_root hx_norm hy0_c

end EventuallyFreeJacobi

/-- **Theorem (Golinskii [g16, p. 8]; `main.tex:399-409`)**: For any eventually-free Jacobi matrix
`J` with Jost function `y_0(x)`:
1. `y_0(0) ≠ 0`;
2. every root of `y_0(x)` in the complex open unit disk `{x ∈ ℂ | ‖x‖ < 1}` is real and simple;
3. a real number `λ` is an eigenvalue of `J` if and only if `λ = x + x⁻¹` for some
   `x ∈ (-1, 1) \ {0}` with `y_0(x) = 0`. -/
theorem golinskii_jacobi_spectral_theorem (J : EventuallyFreeJacobi) :
    Polynomial.aeval (0 : ℂ) J.jostFunction ≠ 0 ∧
    (∀ x : ℂ, ‖x‖ < 1 → Polynomial.aeval x J.jostFunction = 0 →
      x.im = 0 ∧ Polynomial.aeval x J.jostFunction.derivative ≠ 0) ∧
    (∀ lam : ℝ, (∃ u : lp (fun _ : ℕ ↦ ℂ) 2, u ≠ 0 ∧ J.toOp u = (lam : ℂ) • u) ↔
      ∃ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 ∧ x ≠ 0 ∧ J.jostFunction.eval x = 0 ∧ lam = x + x⁻¹) :=
  ⟨J.jostFunction_eval_zero_ne_zero,
   fun _ hx hroot ↦ ⟨J.jostFunction_root_im_eq_zero hx hroot,
     J.jostFunction_root_deriv_ne_zero hx hroot⟩,
   J.isEigenvalue_toOp_iff⟩

end Papers.arxiv_2301_07251
