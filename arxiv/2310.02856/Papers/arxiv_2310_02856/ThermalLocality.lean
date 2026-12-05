module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ThermalDecayBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generic `d`-Local Thermal Locality Bounds and Intended-Domain Witnesses

This module completes Appendix A ("Locality of the canonical density matrix for a single particle",
lines 733–762) of `main.tex` (`arXiv:2310.02856v1`) in Lean under
standard Lean axioms, building on `ThermalWeights`, `ThermalMasterDecay`, and `ThermalDecayBounds`:

* **Generic `d`-local bounded positive-semidefinite Hamiltonians**:
  * `IsFiniteRangeOp`, `isFiniteRangeOp_def`: off-diagonal vanishing `⟪|n⟩, H |m⟩⟫ = 0` for
    `|n - m| > d`.
  * `neg_re_inner_dLocal_clamped_le`, `sum_sq_dist_norm_matrixElement_le`,
    `sum_abs_cosh_sub_one_matrixElement_le`: repaired Eqs. (A14)–(A17).
  * `dLocalCorrConst`, `dLocalCorrConst_pos`, `thermal_matrixElement_le_dLocal`: Eq. (A18)
    correlation-length bound `ξ ≤ c √β` for all `β ≥ 1`.
  * `erratum_thermal_dLocal_factor_two_counterexample`,
    `erratum_thermal_dLocal_second_moment_counterexample`: counterexamples to the omitted factor of
    `2` in Eq. (A15) and the linear-in-`d` bound `2 d` in Eq. (A17).
* **Intended-domain non-vacuity witnesses**:
  * `exists_thermal_unbounded_potential_witness`: `α = 2`, unbounded harmonic `V(n) = n²`, `β = 4`.
  * `exists_thermal_dLocal_witness`: `d = 2`, `H = Δ_lat² ≠ 0`, `β = 4`.

## Source correspondence

Corresponds to Appendix A (`\label{eq:xi=sqrtbeta}`, lines 733–762) of
`main.tex` (`arXiv:2310.02856v1`).

## Formalization Notes

* **Appendix A Eq. (A15) (line 743)**: omits a factor of `2` when symmetrizing
  `2 |ϕ_n| |ϕ_m| ≤ |ϕ_n|² + |ϕ_m|²` against the prefactor `2(cosh(μ(n-m)/2) - 1)` from Eq. (A14);
  refuted in `erratum_thermal_dLocal_factor_two_counterexample` and repaired in
  `neg_re_inner_dLocal_clamped_le`.
* **Appendix A Eq. (A17) (line 753)**: bounds `∑_{|m-n| ≤ d} |n - m|² |H_{nm}|` by
  `2 d sup_{n,m} |H_{nm}|` instead of `(d(d+1)(2d+1)/3) sup_{n,m} |H_{nm}|` (`≤ 2 d³ sup |H_{nm}|`);
  refuted at `d = 2` (`5 > 4`) in `erratum_thermal_dLocal_second_moment_counterexample` and
  repaired in `sum_sq_dist_norm_matrixElement_le`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Generic `d`-Local Bounded `H ≥ 0`: Repaired Bounds and Erratum Counterexamples -/

section FiniteRangeLocality

/-- Finite-range (`d`-local) bounded operator predicate on `ℓ²(ℤ)`: off-diagonal matrix elements
`⟪|n⟩, H |m⟩⟫` vanish whenever `|n - m| > d`. -/
def IsFiniteRangeOp (d : ℕ) (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) : Prop :=
  ∀ n m : ℤ, d < (n - m).natAbs → ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ = 0

/-- Unfolding of `IsFiniteRangeOp`. -/
theorem isFiniteRangeOp_def (d : ℕ) (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :
    IsFiniteRangeOp d H ↔ ∀ n m : ℤ, d < (n - m).natAbs → ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ = 0 :=
  Iff.rfl

private lemma norm_matrixElement_le_opNorm (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    (n m : ℤ) :
    ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤ ‖H‖ := by
  calc ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖
      ≤ ‖lpKet ℤ n‖ * ‖H (lpKet ℤ m)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖H‖ * ‖lpKet ℤ m‖) := by
        rw [norm_lpKet]
        exact mul_le_mul_of_nonneg_left (H.le_opNorm _) zero_le_one
    _ = ‖H‖ := by rw [norm_lpKet, mul_one, one_mul]

private lemma norm_matrixElement_symm {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (n m : ℤ) :
    ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ = ‖⟪lpKet ℤ m, H (lpKet ℤ n)⟫_ℂ‖ := by
  have hadj : ContinuousLinearMap.adjoint H = H := ContinuousLinearMap.isSelfAdjoint_iff'.mp hH
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← inner_conj_symm (lpKet ℤ m),
    RCLike.norm_conj]

private lemma apply_eq_sum_Icc_of_isFiniteRangeOp {d : ℕ}
    {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2} (hd : IsFiniteRangeOp d H)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    H ψ n = ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
      ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ * ψ m := by
  have h1 : HasSum (fun m : ℤ ↦ H ((ψ m) • lpKet ℤ m)) (H ψ) :=
    H.hasSum (hasSum_lpKet ψ)
  have h2 : HasSum (fun m : ℤ ↦ ⟪lpKet ℤ n, H ((ψ m) • lpKet ℤ m)⟫_ℂ)
      ⟪lpKet ℤ n, H ψ⟫_ℂ :=
    (innerSL ℂ (lpKet ℤ n)).hasSum h1
  rw [inner_lpKet_left] at h2
  have h3 : HasSum (fun m : ℤ ↦ ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ * ψ m) (H ψ n) := by
    refine h2.congr_fun fun m ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  refine (hasSum_sum_of_ne_finset_zero ?_).unique h3 |>.symm
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hgt : d < (n - m).natAbs := by omega
  rw [hd n m hgt, zero_mul]

private lemma sum_Icc_shift_sub {α : Type*} [AddCommMonoid α] (n : ℤ) (d : ℕ) (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)), f m =
      ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f (n - j) := by
  refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro m _
    congr 1; omega

private lemma sum_Icc_neg_symm {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℤ → α) :
    ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f (-j) =
      ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f j := by
  refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j₁ _ j₂ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨-j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- **Repaired Eq. (A14)–(A15) quadratic-form bound** (`arXiv:2310.02856v1` Appendix A, lines
736–745, with the missing factor of `2` restored): for any bounded self-adjoint positive
semidefinite `d`-local operator `H` on `ℓ²(ℤ)` and any clamped weight `F_R`,
`-Re ⟪ϕ, (F_R^{-1/2} H F_R^{1/2} + F_R^{1/2} H F_R^{-1/2}) ϕ⟫ ≤
  2 * ∑' n, ‖ϕ n‖² * ∑_{m ∈ [n - d, n + d]} (cosh(μ (n - m) / 2) - 1) ‖⟪|n⟩, H |m⟩⟫‖`. -/
theorem neg_re_inner_dLocal_clamped_le {d : ℕ}
    {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (hH0 : ∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re) (hd : IsFiniteRangeOp d H)
    (R : ℕ) (μ : ℝ) (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) :
    -(⟪ϕ, ((clampedExpWeight R (-μ / 2)).comp (H.comp (clampedExpWeight R (μ / 2))) +
        (clampedExpWeight R (μ / 2)).comp (H.comp (clampedExpWeight R (-μ / 2)))) ϕ⟫_ℂ).re ≤
      2 * ∑' n : ℤ, ‖ϕ n‖ ^ 2 *
        ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          (Real.cosh (μ * (n - m : ℝ) / 2) - 1) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ := by
  let Fpos := clampedExpWeight R (μ / 2)
  let Fneg := clampedExpWeight R (-μ / 2)
  let T_R := Fneg.comp (H.comp Fpos) + Fpos.comp (H.comp Fneg)
  let D_R := T_R - (2 : ℂ) • H
  have hT_le_D : -(⟪ϕ, T_R ϕ⟫_ℂ).re ≤ -(⟪ϕ, D_R ϕ⟫_ℂ).re := by
    have hsplit : T_R ϕ = (2 : ℂ) • H ϕ + D_R ϕ := by
      dsimp only [D_R]; rw [sub_apply, smul_apply]; abel
    rw [hsplit, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hH0 ϕ]
  have hDR_coord (n : ℤ) :
      D_R ϕ n = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        ((2 * (Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) - 1) : ℝ) : ℂ) *
          ⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ * ϕ (n - j) := by
    dsimp only [D_R, T_R, Fpos, Fneg]
    rw [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, clampedExpWeight_apply, clampedExpWeight_apply,
      apply_eq_sum_Icc_of_isFiniteRangeOp hd, apply_eq_sum_Icc_of_isFiniteRangeOp hd,
      apply_eq_sum_Icc_of_isFiniteRangeOp hd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      sum_Icc_shift_sub n d]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clampedExpWeight_apply, clampedExpWeight_apply, Real.cosh_eq]
    have he1 : Real.exp (-μ / 2 * clampInt R n) * Real.exp (μ / 2 * clampInt R (n - j)) =
        Real.exp (-(μ * (clampInt R n - clampInt R (n - j)) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (μ / 2 * clampInt R n) * Real.exp (-μ / 2 * clampInt R (n - j)) =
        Real.exp (μ * (clampInt R n - clampInt R (n - j)) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc1 : ((Real.exp (-μ / 2 * clampInt R n) : ℝ) : ℂ) *
        (⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ *
          (((Real.exp (μ / 2 * clampInt R (n - j)) : ℝ) : ℂ) * ϕ (n - j))) =
        ((Real.exp (-(μ * (clampInt R n - clampInt R (n - j)) / 2)) : ℝ) : ℂ) *
          ⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ * ϕ (n - j) := by
      rw [← he1, Complex.ofReal_mul]; ring
    have hc2 : ((Real.exp (μ / 2 * clampInt R n) : ℝ) : ℂ) *
        (⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ *
          (((Real.exp (-μ / 2 * clampInt R (n - j)) : ℝ) : ℂ) * ϕ (n - j))) =
        ((Real.exp (μ * (clampInt R n - clampInt R (n - j)) / 2) : ℝ) : ℂ) *
          ⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ * ϕ (n - j) := by
      rw [← he2, Complex.ofReal_mul]; ring
    rw [hc1, hc2]
    push_cast
    ring
  let w : ℤ → ℤ → ℝ := fun n j ↦
    (Real.cosh (μ * (j : ℝ) / 2) - 1) * ‖⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ‖
  have hw_nn (n j : ℤ) : 0 ≤ w n j := mul_nonneg (cosh_sub_one_nonneg _) (norm_nonneg _)
  have hw_le (n j : ℤ) : w n j ≤ (Real.cosh (μ * (j : ℝ) / 2) - 1) * ‖H‖ :=
    mul_le_mul_of_nonneg_left (norm_matrixElement_le_opNorm H n (n - j)) (cosh_sub_one_nonneg _)
  have hpt_bound (n : ℤ) :
      -(⟪ϕ n, D_R ϕ n⟫_ℂ).re ≤
        ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), w n j * (‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2) := by
    calc -(⟪ϕ n, D_R ϕ n⟫_ℂ).re
        ≤ ‖⟪ϕ n, D_R ϕ n⟫_ℂ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖ϕ n‖ * ‖D_R ϕ n‖ := norm_inner_le_norm _ _
      _ ≤ ‖ϕ n‖ * ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            2 * (Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) - 1) *
              ‖⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ‖ * ‖ϕ (n - j)‖ := by
          gcongr
          rw [hDR_coord n]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have hc0 : 0 ≤ 2 * (Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) - 1) :=
            mul_nonneg zero_le_two (cosh_sub_one_nonneg _)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      _ = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            (Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) - 1) *
              ‖⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ‖ * (2 * ‖ϕ n‖ * ‖ϕ (n - j)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), w n j * (‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hclamp_j : |clampInt R n - clampInt R (n - j)| ≤ |(j : ℝ)| := by
            refine (abs_clampInt_sub_clampInt_le R n (n - j)).trans_eq ?_
            have : ((n : ℝ) - ((n - j : ℤ) : ℝ)) = (j : ℝ) := by push_cast; ring
            rw [this]
          have hcosh_le : Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) ≤
              Real.cosh (μ * (j : ℝ) / 2) := by
            apply cosh_le_cosh_of_abs_le
            rw [abs_div, abs_div, abs_mul, abs_mul, abs_two]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hclamp_j (abs_nonneg μ)) zero_le_two
          have hw_step :
              (Real.cosh (μ * (clampInt R n - clampInt R (n - j)) / 2) - 1) *
                ‖⟪lpKet ℤ n, H (lpKet ℤ (n - j))⟫_ℂ‖ ≤ w n j :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hcosh_le 1) (norm_nonneg _)
          have hamgm : 2 * ‖ϕ n‖ * ‖ϕ (n - j)‖ ≤ ‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖ϕ n‖ - ‖ϕ (n - j)‖)]
          exact mul_le_mul hw_step hamgm (by positivity) (hw_nn n j)
  have hsum_ϕ : Summable (fun n : ℤ ↦ ‖ϕ n‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ϕ
    exact h.summable.congr fun n ↦ by simp
  have hsum_ϕ_shift (j : ℤ) : Summable (fun n : ℤ ↦ ‖ϕ (n - j)‖ ^ 2) := by
    have := (Equiv.addRight (-j)).summable_iff.mpr hsum_ϕ
    exact this.congr fun n ↦ by simp [sub_eq_add_neg]
  have hsum_w1 (j : ℤ) : Summable (fun n : ℤ ↦ w n j * ‖ϕ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n j) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hw_le n j) (sq_nonneg _))
      (hsum_ϕ.mul_left _)
  have hsum_w2 (j : ℤ) : Summable (fun n : ℤ ↦ w n j * ‖ϕ (n - j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n j) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hw_le n j) (sq_nonneg _))
      ((hsum_ϕ_shift j).mul_left _)
  have hsum_rhs_n : Summable (fun n : ℤ ↦
      ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), w n j * (‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2)) := by
    refine summable_sum fun j _ ↦ ?_
    exact ((hsum_w1 j).add (hsum_w2 j)).congr fun n ↦ (mul_add _ _ _).symm
  have hsum_lhs_n : Summable (fun n : ℤ ↦ -(⟪ϕ n, D_R ϕ n⟫_ℂ).re) :=
    (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) ϕ (D_R ϕ))).neg.summable
  have hDR_tsum : -(⟪ϕ, D_R ϕ⟫_ℂ).re = ∑' n : ℤ, -(⟪ϕ n, D_R ϕ n⟫_ℂ).re :=
    ((Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) ϕ (D_R ϕ))).neg).tsum_eq.symm
  have hsym_sum :
      (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ (n - j)‖ ^ 2) =
        ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2 := by
    have hshift_each (j : ℤ) :
        (∑' n : ℤ, w n j * ‖ϕ (n - j)‖ ^ 2) = ∑' n : ℤ, w n (-j) * ‖ϕ n‖ ^ 2 := by
      rw [← (Equiv.addRight j).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      dsimp only [w]
      have hmn : n + j - j = n := by omega
      have hnn : n - -j = n + j := by omega
      have hcosh_neg : Real.cosh (μ * ((-j : ℤ) : ℝ) / 2) = Real.cosh (μ * (j : ℝ) / 2) := by
        push_cast
        rw [show μ * -(j : ℝ) / 2 = -(μ * (j : ℝ) / 2) by ring, Real.cosh_neg]
      rw [hmn, hnn, hcosh_neg, norm_matrixElement_symm hH (n + j) n]
    calc (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ (n - j)‖ ^ 2)
        = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n (-j) * ‖ϕ n‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hshift_each j
      _ = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2 :=
          sum_Icc_neg_symm d (fun j ↦ ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2)
  have hrewrite_target :
      (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2) =
        ∑' n : ℤ, ‖ϕ n‖ ^ 2 *
          ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
            (Real.cosh (μ * (n - m : ℝ) / 2) - 1) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ := by
    rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_w1 j)]
    refine tsum_congr fun n ↦ ?_
    rw [sum_Icc_shift_sub n d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    have hnj : ((n : ℝ) - ((n - j : ℤ) : ℝ)) = (j : ℝ) := by push_cast; ring
    rw [hnj]
    ring
  refine hT_le_D.trans ?_
  rw [hDR_tsum]
  calc ∑' n : ℤ, -(⟪ϕ n, D_R ϕ n⟫_ℂ).re
      ≤ ∑' n : ℤ, ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          w n j * (‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2) :=
        hsum_lhs_n.tsum_le_tsum hpt_bound hsum_rhs_n
    _ = ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          ∑' n : ℤ, (w n j * ‖ϕ n‖ ^ 2 + w n j * ‖ϕ (n - j)‖ ^ 2) := by
        have hcongr : (fun n : ℤ ↦ ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            w n j * (‖ϕ n‖ ^ 2 + ‖ϕ (n - j)‖ ^ 2)) =
          (fun n : ℤ ↦ ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            (w n j * ‖ϕ n‖ ^ 2 + w n j * ‖ϕ (n - j)‖ ^ 2)) := by
          ext n; exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
        rw [hcongr, Summable.tsum_finsetSum (fun j _ ↦ (hsum_w1 j).add (hsum_w2 j))]
    _ = (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2) +
          (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ (n - j)‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (hsum_w1 j).tsum_add (hsum_w2 j)
    _ = 2 * (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑' n : ℤ, w n j * ‖ϕ n‖ ^ 2) := by
        rw [hsym_sum]; ring
    _ = _ := by rw [hrewrite_target]

private lemma sum_Icc_int_sq (d : ℕ) :
    ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (j : ℝ) ^ 2 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
        insert (-((d + 1 : ℕ) : ℤ))
          (insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (-(d : ℤ)) (d : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hm1 : (-((d + 1 : ℕ) : ℤ)) ∉
        insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (-(d : ℤ)) (d : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hm2 : ((d + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    rw [hsplit, Finset.sum_insert hm1, Finset.sum_insert hm2, ih]
    push_cast
    ring

/-- **Repaired Eq. (A17) second-moment bound** (`arXiv:2310.02856v1` Appendix A, line 753):
`∑_{m ∈ [n - d, n + d]} (n - m)² ‖⟪|n⟩, H |m⟩⟫‖ ≤ (d(d + 1)(2d + 1) / 3) * M_H` for any entrywise
bound `M_H`, and in particular `≤ (d(d + 1)(2d + 1) / 3) * ‖H‖` (and `≤ 2 d³ ‖H‖` for `1 ≤ d`). -/
theorem sum_sq_dist_norm_matrixElement_le (d : ℕ)
    (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (∀ M_H : ℝ, (∀ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
        ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤ M_H) →
      ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤
        ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * M_H) ∧
    ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
        ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤
      ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * ‖H‖ ∧
    (1 ≤ d →
      ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤
        2 * (d : ℝ) ^ 3 * ‖H‖) := by
  have h1 : ∀ M_H : ℝ, (∀ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
        ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤ M_H) →
      ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤
        ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * M_H := by
    intro M_H hM
    calc ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
            ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖
        ≤ ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)), ((n - m : ℝ) ^ 2) * M_H :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hM m hm) (sq_nonneg _)
      _ = (∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)), (n - m : ℝ) ^ 2) * M_H :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (j : ℝ) ^ 2) * M_H := by
          rw [sum_Icc_shift_sub n d]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; push_cast; ring
      _ = ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * M_H := by
          rw [sum_Icc_int_sq d]
  have h2 := h1 ‖H‖ (fun m _ ↦ norm_matrixElement_le_opNorm H n m)
  refine ⟨h1, h2, fun hd1 ↦ h2.trans ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hpoly : (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3 ≤ 2 * (d : ℝ) ^ 3 := by
    have : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) * (4 * (d : ℝ) + 1) := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg H)

/-- **Eq. (A16) small-`μ` quadratic bound** (`arXiv:2310.02856v1` Appendix A, line 749): for any
`d`-local bounded operator `H`, there exists `J > 0` such that for all `|μ| ≤ 1` and all `n : ℤ`,
`∑_{m ∈ [n - d, n + d]} |cosh(μ (n - m) / 2) - 1| ‖⟪|n⟩, H |m⟩⟫‖ ≤ μ² * J`. -/
theorem sum_abs_cosh_sub_one_matrixElement_le (d : ℕ)
    (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :
    ∃ J : ℝ, 0 < J ∧
      ∀ {μ : ℝ}, |μ| ≤ 1 → ∀ n : ℤ,
        ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
            |Real.cosh (μ * (n - m : ℝ) / 2) - 1| * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤
          μ ^ 2 * J := by
  let J : ℝ := (Real.cosh ((d : ℝ) / 2) / 8) *
    (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * ‖H‖) + 1
  refine ⟨J, by positivity, fun {μ} hμ n ↦ ?_⟩
  calc ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          |Real.cosh (μ * (n - m : ℝ) / 2) - 1| * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖
      ≤ ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
          ((Real.cosh ((d : ℝ) / 2) / 8) * μ ^ 2 * (n - m : ℝ) ^ 2) *
            ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_of_nonneg (cosh_sub_one_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hdist : |(n - m : ℝ)| ≤ (d : ℝ) := by
          rw [Finset.mem_Icc] at hm
          rw [abs_le]
          constructor <;>
            (have : (-(d : ℤ) : ℝ) ≤ ((n - m : ℤ) : ℝ) ∧ ((n - m : ℤ) : ℝ) ≤ (d : ℝ) := by
              constructor <;> exact_mod_cast (by omega);
             push_cast at this; linarith)
        have hu : |μ * (n - m : ℝ) / 2| ≤ (d : ℝ) / 2 := by
          rw [abs_div, abs_mul, abs_two]
          have h1 : |μ| * |(n - m : ℝ)| ≤ 1 * (d : ℝ) :=
            mul_le_mul hμ hdist (abs_nonneg _) zero_le_one
          linarith
        have hcs := cosh_sub_one_le_sq hu
        calc Real.cosh (μ * (n - m : ℝ) / 2) - 1
            ≤ (Real.cosh ((d : ℝ) / 2) / 2) * (μ * (n - m : ℝ) / 2) ^ 2 := hcs
          _ = (Real.cosh ((d : ℝ) / 2) / 8) * μ ^ 2 * (n - m : ℝ) ^ 2 := by ring
    _ = (Real.cosh ((d : ℝ) / 2) / 8) * μ ^ 2 *
          ∑ m ∈ Finset.Icc (n - (d : ℤ)) (n + (d : ℤ)),
            ((n - m : ℝ) ^ 2) * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ (Real.cosh ((d : ℝ) / 2) / 8) * μ ^ 2 *
          (((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 3) * ‖H‖) := by
        gcongr
        exact (sum_sq_dist_norm_matrixElement_le d H n).2.1
    _ ≤ μ ^ 2 * J := by
        dsimp only [J]
        nlinarith [sq_nonneg μ]

/-- Explicit correlation-length prefactor `c > 0` for `ξ = c √β` in the generic `d`-local bounded
positive-semidefinite thermal locality theorem. -/
def dLocalCorrConst (d : ℕ) (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) : ℝ :=
  max (d : ℝ) (Real.sqrt (Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) + 1)

/-- `dLocalCorrConst d H` is strictly positive for every `d : ℕ` and operator `H`. -/
theorem dLocalCorrConst_pos (d : ℕ) (H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :
    0 < dLocalCorrConst d H := by
  rw [dLocalCorrConst]
  exact lt_max_of_lt_right (by positivity)

/-- **Generic `d`-local bounded `H ≥ 0` thermal correlation-length bound**
(`arXiv:2310.02856v1` Appendix A Eq. A18, lines 755–759): for any `1 ≤ d`
and any bounded self-adjoint positive-semidefinite `d`-local operator `H` on `ℓ²(ℤ)`, with
`c = dLocalCorrConst d H > 0` (`ξ = c √β`), for all `β ≥ 1` and `n, m : ℤ`,
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖ ≤ e * exp(-|n - m| / (c * √β))`. -/
theorem thermal_matrixElement_le_dLocal {d : ℕ} (hd1 : 1 ≤ d)
    {H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (hH0 : ∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re) (hd : IsFiniteRangeOp d H)
    {β : ℝ} (hβ : 1 ≤ β) (n m : ℤ) :
    let H_pmap := (H : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤
    let hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
    ‖⟪lpKet ℤ n, thermalSemigroup H_pmap hH_sa β (lpKet ℤ m)⟫_ℂ‖ ≤
      Real.exp 1 * Real.exp (-|(n - m : ℝ)| / (dLocalCorrConst d H * Real.sqrt β)) := by
  intro H_pmap hH_sa
  have hβ_pos : 0 < β := by linarith
  have hH_nn : H_pmap.IsNonnegative := fun u ↦ by
    change 0 * ‖(u : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ (⟪u.1, H u.1⟫_ℂ).re
    rw [zero_mul]
    exact hH0 u.1
  set c : ℝ := dLocalCorrConst d H
  have hc_pos : 0 < c := dLocalCorrConst_pos d H
  have hc_ge_d : (d : ℝ) ≤ c := le_max_left _ _
  have hc_ge_sqrt : Real.sqrt (Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) + 1 ≤ c := le_max_right _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_β_ge1 : 1 ≤ Real.sqrt β := by
    simpa using Real.sqrt_le_sqrt hβ
  have hsqrt_β_pos : 0 < Real.sqrt β := by linarith
  let μ : ℝ := 2 / (c * Real.sqrt β)
  have hμ_pos : 0 < μ := by positivity
  have hμd_le : |μ| * (d : ℝ) / 2 ≤ 1 := by
    rw [abs_of_pos hμ_pos]
    dsimp only [μ]
    have hcd : (d : ℝ) ≤ c * Real.sqrt β :=
      (mul_one (d : ℝ)).symm.trans_le
        (mul_le_mul hc_ge_d hsqrt_β_ge1 zero_le_one (by positivity))
    calc (2 / (c * Real.sqrt β)) * (d : ℝ) / 2
        = (d : ℝ) / (c * Real.sqrt β) := by ring
      _ ≤ 1 := div_le_one_of_le₀ hcd (by positivity)
  let B : ℝ := (Real.cosh 1 / 2) * (d : ℝ) ^ 3 * ‖H‖ * μ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hrow_le (k : ℤ) :
      2 * ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
          (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖ ≤ B := by
    have hstep :
        ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
            (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖ ≤
          (Real.cosh 1 / 8) * μ ^ 2 *
            ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
              ((k - m' : ℝ) ^ 2) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m' hm' ↦ ?_
      have hdist : |(k - m' : ℝ)| ≤ (d : ℝ) := by
        rw [Finset.mem_Icc] at hm'
        rw [abs_le]
        constructor <;>
          (have : (-(d : ℤ) : ℝ) ≤ ((k - m' : ℤ) : ℝ) ∧ ((k - m' : ℤ) : ℝ) ≤ (d : ℝ) := by
            constructor <;> exact_mod_cast (by omega);
           push_cast at this; linarith)
      have hu : |μ * (k - m' : ℝ) / 2| ≤ 1 := by
        rw [abs_div, abs_mul, abs_two]
        calc |μ| * |(k - m' : ℝ)| / 2 ≤ |μ| * (d : ℝ) / 2 := by gcongr
          _ ≤ 1 := hμd_le
      have hcs := cosh_sub_one_le_sq hu
      calc (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖
          ≤ ((Real.cosh 1 / 2) * (μ * (k - m' : ℝ) / 2) ^ 2) *
              ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖ :=
            mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
        _ = (Real.cosh 1 / 8) * μ ^ 2 *
              (((k - m' : ℝ) ^ 2) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖) := by ring
    have hm2 := (sum_sq_dist_norm_matrixElement_le d H k).2.2 hd1
    calc 2 * ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
            (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖
        ≤ 2 * ((Real.cosh 1 / 8) * μ ^ 2 * (2 * (d : ℝ) ^ 3 * ‖H‖)) := by
          gcongr
          exact hstep.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
      _ = B := by dsimp only [B]; ring
  have hmain : ∀ p q : ℤ,
      ‖⟪lpKet ℤ p, thermalSemigroup H_pmap hH_sa β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤
        Real.exp (B * β - μ * ((p : ℝ) - (q : ℝ))) := by
    intro p q
    let R : ℕ := max p.natAbs q.natAbs
    have hpR : p.natAbs ≤ R := le_max_left _ _
    have hqR : q.natAbs ≤ R := le_max_right _ _
    let g_R : ℝ → ℝ :=
      fun s ↦ ‖clampedExpWeight R (μ / 2) (thermalSemigroup H_pmap hH_sa s (lpKet ℤ q))‖ ^ 2
    have hcont_g : ContinuousOn g_R (Set.Icc 0 β) :=
      (((clampedExpWeight R (μ / 2)).continuous.comp
        (continuous_thermalSemigroup H_pmap hH_sa (lpKet ℤ q))).norm.pow 2).continuousOn
    have hdiff_R : ∀ s ∈ Set.Ioo 0 β, ∃ D : ℝ, HasDerivAt g_R D s ∧ D ≤ B * g_R s := by
      intro s hs
      set W := clampedExpWeight R (μ / 2)
      set ψ_s := thermalSemigroup H_pmap hH_sa s (lpKet ℤ q)
      have hd_ψ : HasDerivAt (fun t : ℝ ↦ thermalSemigroup H_pmap hH_sa t (lpKet ℤ q))
          (-H ψ_s) s :=
        hasDerivAt_thermalSemigroup hH_sa hH_nn hs.1 (lpKet ℤ q)
      have hd_u : HasDerivAt (fun t : ℝ ↦ W (thermalSemigroup H_pmap hH_sa t (lpKet ℤ q)))
          (W (-H ψ_s)) s :=
        (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd_ψ
      have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd_u.inner ℂ hd_u)).congr_deriv
        (by simp only [Complex.reCLM_apply]; rw [add_comm])
      have hfun_eq : g_R = Complex.reCLM ∘ fun t : ℝ ↦
          ⟪W (thermalSemigroup H_pmap hH_sa t (lpKet ℤ q)),
            W (thermalSemigroup H_pmap hH_sa t (lpKet ℤ q))⟫_ℂ := by
        ext t
        simp only [g_R, Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
        norm_cast
      set ϕ_s := W ψ_s
      refine ⟨(⟪W (-H ψ_s), ϕ_s⟫_ℂ + ⟪ϕ_s, W (-H ψ_s)⟫_ℂ).re, hfun_eq ▸ hd_re, ?_⟩
      have hψ_pre : ψ_s = clampedExpWeight R (-μ / 2) ϕ_s :=
        (clampedExpWeight_apply_neg R (μ / 2) ψ_s).symm.trans (by
          rw [show -(μ / 2) = -μ / 2 by ring])
      have hadj_H : ContinuousLinearMap.adjoint H = H :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hH
      have hquad_eq :
          (⟪W (-H ψ_s), ϕ_s⟫_ℂ + ⟪ϕ_s, W (-H ψ_s)⟫_ℂ).re =
            -(⟪ϕ_s, ((clampedExpWeight R (-μ / 2)).comp (H.comp W) +
                W.comp (H.comp (clampedExpWeight R (-μ / 2)))) ϕ_s⟫_ℂ).re := by
        have ht1 : ⟪W (-H ψ_s), ϕ_s⟫_ℂ =
            -⟪ϕ_s, ((clampedExpWeight R (-μ / 2)).comp (H.comp W)) ϕ_s⟫_ℂ := by
          rw [map_neg, inner_neg_left, hψ_pre, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
            adjoint_clampedExpWeight, ← ContinuousLinearMap.adjoint_inner_right, hadj_H,
            ← ContinuousLinearMap.adjoint_inner_right, adjoint_clampedExpWeight]
        have ht2 : ⟪ϕ_s, W (-H ψ_s)⟫_ℂ =
            -⟪ϕ_s, (W.comp (H.comp (clampedExpWeight R (-μ / 2)))) ϕ_s⟫_ℂ := by
          rw [map_neg, inner_neg_right, hψ_pre, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply]
        rw [add_apply, inner_add_right, ht1, ht2, Complex.add_re, Complex.neg_re, Complex.neg_re,
          Complex.add_re]
        ring
      have hclamped := neg_re_inner_dLocal_clamped_le hH hH0 hd R μ ϕ_s
      have hsum_ϕ : Summable (fun k : ℤ ↦ ‖ϕ_s k‖ ^ 2) := by
        have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ϕ_s
        exact h.summable.congr fun k ↦ by simp
      have hnorm_tsum : ∑' k : ℤ, ‖ϕ_s k‖ ^ 2 = ‖ϕ_s‖ ^ 2 := by
        have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ϕ_s
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2, Real.rpow_two] at h
        exact (h.congr_fun fun k ↦ by rw [Real.rpow_two]).tsum_eq
      have hsum_lhs : Summable (fun k : ℤ ↦ ‖ϕ_s k‖ ^ 2 *
          (2 * ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
            (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖)) :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (sq_nonneg _)
            (mul_nonneg zero_le_two
              (Finset.sum_nonneg fun m' _ ↦ mul_nonneg (cosh_sub_one_nonneg _) (norm_nonneg _))))
          (fun k ↦ mul_le_mul_of_nonneg_left (hrow_le k) (sq_nonneg _))
          (hsum_ϕ.mul_right B)
      rw [hquad_eq]
      refine hclamped.trans ?_
      rw [← tsum_mul_left]
      calc ∑' k : ℤ, 2 * (‖ϕ_s k‖ ^ 2 *
              ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
                (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖)
          = ∑' k : ℤ, ‖ϕ_s k‖ ^ 2 *
              (2 * ∑ m' ∈ Finset.Icc (k - (d : ℤ)) (k + (d : ℤ)),
                (Real.cosh (μ * (k - m' : ℝ) / 2) - 1) * ‖⟪lpKet ℤ k, H (lpKet ℤ m')⟫_ℂ‖) :=
            tsum_congr fun k ↦ by ring
        _ ≤ ∑' k : ℤ, ‖ϕ_s k‖ ^ 2 * B :=
            hsum_lhs.tsum_le_tsum
              (fun k ↦ mul_le_mul_of_nonneg_left (hrow_le k) (sq_nonneg _))
              (hsum_ϕ.mul_right B)
        _ = B * g_R s := by
            rw [tsum_mul_right, hnorm_tsum, mul_comm]
    choose g_R' hg_R' using fun s : Set.Ioo 0 β ↦ hdiff_R s.1 s.2
    let g_R'_ext : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ioo 0 β then g_R' ⟨s, hs⟩ else 0
    have hgron := gronwall_linear_inhomog (g := g_R) (g' := g_R'_ext) (B := B) (ε := 0)
      hB_nn le_rfl hβ_pos.le hcont_g
      (fun s hs ↦ by
        have h1 := (hg_R' ⟨s, hs⟩).1
        rwa [show g_R'_ext s = g_R' ⟨s, hs⟩ from dite_eq_left hs])
      (fun s hs ↦ by
        have h2 := (hg_R' ⟨s, hs⟩).2
        rw [add_zero, show g_R'_ext s = g_R' ⟨s, hs⟩ from dite_eq_left hs]
        exact h2)
    rw [zero_mul, add_zero] at hgron
    have hg0 : g_R 0 = Real.exp (μ * (q : ℝ)) := by
      dsimp only [g_R]
      rw [thermalSemigroup_zero, ContinuousLinearMap.id_apply, clampedExpWeight_lpKet,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_lpKet,
        mul_one, ← Real.exp_nat_mul, clampInt_eq_of_natAbs_le hqR]
      congr 1; push_cast; ring
    have hgβ : Real.exp (μ * (p : ℝ)) *
        ‖⟪lpKet ℤ p, thermalSemigroup H_pmap hH_sa β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤ g_R β := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_coord_le_norm
          (clampedExpWeight R (μ / 2) (thermalSemigroup H_pmap hH_sa β (lpKet ℤ q))) p) 2
      rw [clampedExpWeight_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul,
        clampInt_eq_of_natAbs_le hpR, ← inner_lpKet_left p] at h1
      have h2 : (2 : ℕ) * (μ / 2 * (p : ℝ)) = μ * (p : ℝ) := by push_cast; ring
      rwa [h2] at h1
    rw [hg0] at hgron
    calc ‖⟪lpKet ℤ p, thermalSemigroup H_pmap hH_sa β (lpKet ℤ q)⟫_ℂ‖ ^ 2
        = Real.exp (B * β - μ * (p : ℝ)) *
            (Real.exp (-B * β) *
              (Real.exp (μ * (p : ℝ)) *
                ‖⟪lpKet ℤ p, thermalSemigroup H_pmap hH_sa β (lpKet ℤ q)⟫_ℂ‖ ^ 2)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
            show B * β - μ * (p : ℝ) + -B * β + μ * (p : ℝ) = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (B * β - μ * (p : ℝ)) * Real.exp (μ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hgβ (Real.exp_nonneg _)).trans hgron)
            (Real.exp_nonneg _)
      _ = Real.exp (B * β - μ * ((p : ℝ) - (q : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
  have hsq_abs :
      ‖⟪lpKet ℤ n, thermalSemigroup H_pmap hH_sa β (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
        Real.exp (B * β - μ * |(n - m : ℝ)|) := by
    rcases le_total m n with hmn | hnm
    · have habs : |(n - m : ℝ)| = (n : ℝ) - (m : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hmn)
        simpa [Int.cast_sub] using abs_of_nonneg this
      rw [habs]; exact hmain n m
    · have hadj : ContinuousLinearMap.adjoint (thermalSemigroup H_pmap hH_sa β) =
          thermalSemigroup H_pmap hH_sa β :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_thermalSemigroup H_pmap hH_sa β)
      have hsym_norm : ‖⟪lpKet ℤ n, thermalSemigroup H_pmap hH_sa β (lpKet ℤ m)⟫_ℂ‖ =
          ‖⟪lpKet ℤ m, thermalSemigroup H_pmap hH_sa β (lpKet ℤ n)⟫_ℂ‖ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← inner_conj_symm (lpKet ℤ m),
          RCLike.norm_conj]
      have habs : |(n - m : ℝ)| = (m : ℝ) - (n : ℝ) := by
        have : (n : ℝ) - (m : ℝ) ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr hnm)
        calc |(n - m : ℝ)| = |(n : ℝ) - (m : ℝ)| := rfl
          _ = -((n : ℝ) - (m : ℝ)) := abs_of_nonpos this
          _ = (m : ℝ) - (n : ℝ) := by ring
      rw [hsym_norm, habs]; exact hmain m n
  have hBβ_le : B * β ≤ 2 := by
    have hc_sq : Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖ ≤ c ^ 2 := by
      have hs0 : 0 ≤ Real.sqrt (Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) := Real.sqrt_nonneg _
      have h1 : Real.sqrt (Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) ≤ c := by linarith
      calc Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖
          = Real.sqrt (Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ hs0 h1 2
    dsimp only [B, μ]
    rw [div_pow, mul_pow, Real.sq_sqrt hβ_pos.le]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    calc (Real.cosh 1 / 2) * (d : ℝ) ^ 3 * ‖H‖ * (2 ^ 2 / (c ^ 2 * β)) * β
        = 2 * ((Real.cosh 1 * (d : ℝ) ^ 3 * ‖H‖) / c ^ 2) := by
          field_simp [hβ_pos.ne', hc2_pos.ne']
      _ ≤ 2 * 1 := by
          gcongr
          exact div_le_one_of_le₀ hc_sq hc2_pos.le
      _ = 2 := mul_one 2
  have hsq_final := hsq_abs.trans (Real.exp_le_exp.mpr (sub_le_sub_right hBβ_le _))
  have hrhs_sq : Real.exp (2 - μ * |(n - m : ℝ)|) =
      (Real.exp 1 * Real.exp (-|(n - m : ℝ)| / (c * Real.sqrt β))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; dsimp only [μ]; push_cast; ring
  rw [hrhs_sq] at hsq_final
  have hrhs_pos : 0 < Real.exp 1 * Real.exp (-|(n - m : ℝ)| / (c * Real.sqrt β)) :=
    mul_pos (Real.exp_pos 1) (Real.exp_pos _)
  nlinarith [norm_nonneg ⟪lpKet ℤ n, thermalSemigroup H_pmap hH_sa β (lpKet ℤ m)⟫_ℂ]

private def rankOneOp (χ : lp (fun _ : ℤ ↦ ℂ) 2) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (innerSL ℂ χ).smulRight χ

private lemma rankOneOp_apply (χ ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    rankOneOp χ ψ = ⟪χ, ψ⟫_ℂ • χ := rfl

private lemma isSelfAdjoint_rankOneOp (χ : lp (fun _ : ℤ ↦ ℂ) 2) :
    IsSelfAdjoint (rankOneOp χ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, rankOneOp_apply, rankOneOp_apply, inner_smul_left,
    inner_smul_right, ← inner_conj_symm χ v, ← inner_conj_symm u χ]
  simp only [starRingEnd_apply]
  ring

private lemma re_inner_rankOneOp_nonneg (χ ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 ≤ (⟪ψ, rankOneOp χ ψ⟫_ℂ).re := by
  rw [rankOneOp_apply, inner_smul_right]
  have h : ⟪ψ, χ⟫_ℂ * ⟪χ, ψ⟫_ℂ = ((‖⟪χ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm χ ψ]
    simpa [RCLike.star_def] using Complex.conj_mul' ⟪χ, ψ⟫_ℂ
  rw [mul_comm ⟪χ, ψ⟫_ℂ ⟪ψ, χ⟫_ℂ, h, Complex.ofReal_re]
  exact sq_nonneg _

/-- **Source erratum counterexample (`arXiv:2310.02856v1` Appendix A, line 743, Eq. A15)**:
for `d = 1`, `χ = |0⟩ - |1⟩`, `H ψ = ⟪χ, ψ⟫ • χ`, `ϕ = |0⟩ + |1⟩`, and `μ = 2` (on clamped weight
`F_1`, which acts identically as `e^{μ k}` on `{0, 1}`), `H` is bounded, self-adjoint, positive
semidefinite, and `1`-local, yet
`-Re ⟪ϕ, (F_1^{-1/2} H F_1^{1/2} + F_1^{1/2} H F_1^{-1/2}) ϕ⟫ = 4 (cosh 1 - 1) >
  ∑' n, ‖ϕ n‖² ∑_{m ∈ [n - 1, n + 1]} |cosh(μ (n - m) / 2) - 1| ‖⟪|n⟩, H |m⟩⟫‖ = 2 (cosh 1 - 1)`,
demonstrating the missing factor of `2` in Eq. (A15). -/
theorem erratum_thermal_dLocal_factor_two_counterexample :
    let χ : lp (fun _ : ℤ ↦ ℂ) 2 := lpKet ℤ 0 - lpKet ℤ 1
    let H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      (innerSL ℂ χ).smulRight χ
    let ϕ : lp (fun _ : ℤ ↦ ℂ) 2 := lpKet ℤ 0 + lpKet ℤ 1
    let μ : ℝ := 2
    let F_half := clampedExpWeight 1 (μ / 2)
    let F_neg_half := clampedExpWeight 1 (-μ / 2)
    IsSelfAdjoint H ∧
      (∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re) ∧
      IsFiniteRangeOp 1 H ∧
      (∀ k : ℤ, (clampedExpWeight 1 μ ϕ) k = ((Real.exp (μ * (k : ℝ)) : ℝ) : ℂ) * ϕ k) ∧
      -(⟪ϕ, (F_neg_half.comp (H.comp F_half) + F_half.comp (H.comp F_neg_half)) ϕ⟫_ℂ).re >
        ∑' n : ℤ, ‖ϕ n‖ ^ 2 *
          ∑ m ∈ Finset.Icc (n - (1 : ℤ)) (n + (1 : ℤ)),
            |Real.cosh (μ * (n - m : ℝ) / 2) - 1| * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ := by
  intro χ H ϕ μ F_half F_neg_half
  have hχ_coord (k : ℤ) : χ k = if k = 0 then 1 else if k = 1 then -1 else 0 := by
    dsimp only [χ]
    simp only [lp.coeFn_sub, Pi.sub_apply, lpKet_apply]
    split_ifs <;> first | omega | norm_num
  have hϕ_coord (k : ℤ) : ϕ k = if k = 0 then 1 else if k = 1 then 1 else 0 := by
    dsimp only [ϕ]
    simp only [lp.coeFn_add, Pi.add_apply, lpKet_apply]
    split_ifs <;> first | omega | norm_num
  have hH_elem (n m : ℤ) : ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ = conj (χ m) * χ n := by
    change ⟪lpKet ℤ n, ⟪χ, lpKet ℤ m⟫_ℂ • χ⟫_ℂ = _
    rw [inner_smul_right, inner_lpKet_right, inner_lpKet_left]
  have hd : IsFiniteRangeOp 1 H := by
    intro n m hgt
    rw [hH_elem, hχ_coord m, hχ_coord n]
    split_ifs <;> first | omega | simp
  have hclamp0 : clampInt 1 0 = 0 :=
    (clampInt_eq_of_natAbs_le (R := 1) (k := 0) (by decide)).trans Int.cast_zero
  have hclamp1 : clampInt 1 1 = 1 :=
    (clampInt_eq_of_natAbs_le (R := 1) (k := 1) (by decide)).trans Int.cast_one
  have hF_exact (k : ℤ) :
      clampedExpWeight 1 μ ϕ k = ((Real.exp (μ * (k : ℝ)) : ℝ) : ℂ) * ϕ k := by
    rw [clampedExpWeight_apply, hϕ_coord]
    split_ifs with h0 h1
    · subst h0; rw [hclamp0]; simp
    · subst h1; rw [hclamp1]; simp
    · simp
  have hF_pos_ϕ : F_half ϕ = lpKet ℤ 0 + ((Real.exp 1 : ℝ) : ℂ) • lpKet ℤ 1 := by
    dsimp only [F_half, ϕ, μ]
    rw [map_add, clampedExpWeight_lpKet, clampedExpWeight_lpKet, hclamp0, hclamp1]
    simp
  have hF_neg_ϕ : F_neg_half ϕ = lpKet ℤ 0 + ((Real.exp (-1) : ℝ) : ℂ) • lpKet ℤ 1 := by
    dsimp only [F_neg_half, ϕ, μ]
    rw [map_add, clampedExpWeight_lpKet, clampedExpWeight_lpKet, hclamp0, hclamp1]
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul, mul_one]
    rw [show -(2 : ℝ) / 2 = -1 by ring]
  have hin_χ_pos : ⟪χ, F_half ϕ⟫_ℂ = 1 - ((Real.exp 1 : ℝ) : ℂ) := by
    dsimp only [χ]
    rw [hF_pos_ϕ, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_lpKet_lpKet, inner_lpKet_lpKet, inner_lpKet_lpKet,
      inner_lpKet_lpKet]
    norm_num
  have hin_χ_neg : ⟪χ, F_neg_half ϕ⟫_ℂ = 1 - ((Real.exp (-1) : ℝ) : ℂ) := by
    dsimp only [χ]
    rw [hF_neg_ϕ, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_lpKet_lpKet, inner_lpKet_lpKet, inner_lpKet_lpKet,
      inner_lpKet_lpKet]
    norm_num
  have hlhs :
      -(⟪ϕ, (F_neg_half.comp (H.comp F_half) + F_half.comp (H.comp F_neg_half)) ϕ⟫_ℂ).re =
        4 * (Real.cosh 1 - 1) := by
    have ht1 : ⟪ϕ, (F_neg_half.comp (H.comp F_half)) ϕ⟫_ℂ =
        (1 - ((Real.exp (-1) : ℝ) : ℂ)) * (1 - ((Real.exp 1 : ℝ) : ℂ)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_clampedExpWeight]
      change ⟪F_neg_half ϕ, ⟪χ, F_half ϕ⟫_ℂ • χ⟫_ℂ = _
      rw [inner_smul_right, ← inner_conj_symm (F_neg_half ϕ) χ, hin_χ_pos, hin_χ_neg, map_sub,
        map_one, Complex.conj_ofReal, mul_comm]
    have ht2 : ⟪ϕ, (F_half.comp (H.comp F_neg_half)) ϕ⟫_ℂ =
        (1 - ((Real.exp 1 : ℝ) : ℂ)) * (1 - ((Real.exp (-1) : ℝ) : ℂ)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_clampedExpWeight]
      change ⟪F_half ϕ, ⟪χ, F_neg_half ϕ⟫_ℂ • χ⟫_ℂ = _
      rw [inner_smul_right, ← inner_conj_symm (F_half ϕ) χ, hin_χ_pos, hin_χ_neg, map_sub,
        map_one, Complex.conj_ofReal, mul_comm]
    have hprod_exp : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [add_apply, inner_add_right, ht1, ht2]
    have hsum_c :
        (1 - ((Real.exp (-1) : ℝ) : ℂ)) * (1 - ((Real.exp 1 : ℝ) : ℂ)) +
          (1 - ((Real.exp 1 : ℝ) : ℂ)) * (1 - ((Real.exp (-1) : ℝ) : ℂ)) =
        ((-4 * (Real.cosh 1 - 1) : ℝ) : ℂ) := by
      rw [Real.cosh_eq]
      calc (1 - ((Real.exp (-1) : ℝ) : ℂ)) * (1 - ((Real.exp 1 : ℝ) : ℂ)) +
              (1 - ((Real.exp 1 : ℝ) : ℂ)) * (1 - ((Real.exp (-1) : ℝ) : ℂ))
          = 2 - 2 * ((Real.exp 1 : ℝ) : ℂ) - 2 * ((Real.exp (-1) : ℝ) : ℂ) +
              2 * (((Real.exp 1 * Real.exp (-1) : ℝ) : ℂ)) := by push_cast; ring
        _ = ((-4 * ((Real.exp 1 + Real.exp (-1)) / 2 - 1) : ℝ) : ℂ) := by
            rw [hprod_exp]; push_cast; ring
    rw [hsum_c, Complex.ofReal_re]
    ring
  have hcosh1_gt : 0 < Real.cosh 1 - 1 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq_pos : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    rw [Real.cosh_eq]
    nlinarith [Real.exp_pos (-1)]
  have hrhs :
      (∑' n : ℤ, ‖ϕ n‖ ^ 2 *
        ∑ m ∈ Finset.Icc (n - (1 : ℤ)) (n + (1 : ℤ)),
          |Real.cosh (μ * (n - m : ℝ) / 2) - 1| * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖) =
        2 * (Real.cosh 1 - 1) := by
    let g : ℤ → ℝ := fun n ↦ ‖ϕ n‖ ^ 2 *
      ∑ m ∈ Finset.Icc (n - (1 : ℤ)) (n + (1 : ℤ)),
        |Real.cosh (μ * (n - m : ℝ) / 2) - 1| * ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖
    have hg_supp : ∀ n ∉ ({0, 1} : Finset ℤ), g n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp only [g]
      rw [hϕ_coord n]
      split_ifs with h0 h1
      · exact False.elim (hn.1 h0)
      · exact False.elim (hn.2 h1)
      · simp
    rw [tsum_eq_sum hg_supp, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    have hIcc0 : Finset.Icc ((0 : ℤ) - 1) ((0 : ℤ) + 1) = {-1, 0, 1} := by decide
    have hIcc1 : Finset.Icc ((1 : ℤ) - 1) ((1 : ℤ) + 1) = {0, 1, 2} := by decide
    dsimp only [g, μ]
    rw [hIcc0, hIcc1, hϕ_coord 0, hϕ_coord 1]
    simp only [↓reduceIte, norm_one, one_pow, one_mul, hH_elem, hχ_coord]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [Real.cosh_zero, Real.cosh_neg, abs_of_pos hcosh1_gt]
    ring
  refine ⟨isSelfAdjoint_rankOneOp χ, re_inner_rankOneOp_nonneg χ, hd, hF_exact, ?_⟩
  rw [hlhs, hrhs]
  linarith

/-- **Source erratum counterexample (`arXiv:2310.02856v1` Appendix A, line 753, Eq. A17)**:
for `d = 2`, `χ = |0⟩ + |1⟩ + |2⟩`, and `H ψ = ⟪χ, ψ⟫ • χ`, `H` is bounded, self-adjoint, positive
semidefinite, and `2`-local with `∀ n m, ‖⟪|n⟩, H |m⟩⟫‖ ≤ 1` (attaining `1` at `(0, 0)`), yet at
`n = 0`:
`∑_{m ∈ [-2, 2]} |0 - m|² ‖⟪|0⟩, H |m⟩⟫‖ = 5 > 2 * 2 * 1`, refuting the linear-in-`d` prefactor
`2 d` in Eq. (A17). -/
theorem erratum_thermal_dLocal_second_moment_counterexample :
    let χ : lp (fun _ : ℤ ↦ ℂ) 2 := lpKet ℤ 0 + lpKet ℤ 1 + lpKet ℤ 2
    let H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      (innerSL ℂ χ).smulRight χ
    IsSelfAdjoint H ∧
      (∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re) ∧
      IsFiniteRangeOp 2 H ∧
      (∀ n m : ℤ, ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤ 1) ∧
      ‖⟪lpKet ℤ 0, H (lpKet ℤ 0)⟫_ℂ‖ = 1 ∧
      ∑ m ∈ Finset.Icc ((0 : ℤ) - (2 : ℤ)) ((0 : ℤ) + (2 : ℤ)),
          (((0 : ℤ) - m : ℝ) ^ 2) * ‖⟪lpKet ℤ 0, H (lpKet ℤ m)⟫_ℂ‖ >
        2 * (2 : ℝ) * 1 := by
  intro χ H
  have hχ_coord (k : ℤ) :
      χ k = if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 1 else 0 := by
    dsimp only [χ]
    simp only [lp.coeFn_add, Pi.add_apply, lpKet_apply]
    split_ifs <;> first | omega | norm_num
  have hH_elem (n m : ℤ) : ⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ = conj (χ m) * χ n := by
    change ⟪lpKet ℤ n, ⟪χ, lpKet ℤ m⟫_ℂ • χ⟫_ℂ = _
    rw [inner_smul_right, inner_lpKet_right, inner_lpKet_left]
  have hd : IsFiniteRangeOp 2 H := by
    intro n m hgt
    rw [hH_elem, hχ_coord m, hχ_coord n]
    split_ifs <;> first | omega | simp
  have hle1 (n m : ℤ) : ‖⟪lpKet ℤ n, H (lpKet ℤ m)⟫_ℂ‖ ≤ 1 := by
    rw [hH_elem, norm_mul, RCLike.norm_conj, hχ_coord m, hχ_coord n]
    split_ifs <;> norm_num
  have h00 : ‖⟪lpKet ℤ 0, H (lpKet ℤ 0)⟫_ℂ‖ = 1 := by
    rw [hH_elem, hχ_coord 0]; simp
  have hsum5 :
      ∑ m ∈ Finset.Icc ((0 : ℤ) - (2 : ℤ)) ((0 : ℤ) + (2 : ℤ)),
          (((0 : ℤ) - m : ℝ) ^ 2) * ‖⟪lpKet ℤ 0, H (lpKet ℤ m)⟫_ℂ‖ = 5 := by
    have hIcc : Finset.Icc ((0 : ℤ) - 2) ((0 : ℤ) + 2) = {-2, -1, 0, 1, 2} := by decide
    rw [hIcc]
    norm_num [hH_elem, hχ_coord]
  refine ⟨isSelfAdjoint_rankOneOp χ, re_inner_rankOneOp_nonneg χ, hd, hle1, h00, ?_⟩
  rw [hsum5]
  norm_num

end FiniteRangeLocality

/-! ### 2. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Intended-domain unbounded-potential thermal locality witness**: for `α = 2`, the **unbounded**
harmonic potential `V(n) = n²` (`∀ n, 0 ≤ V(n)`, `¬ BddAbove (range V)`), and `β = 4 ≥ 1`, the
evolved state `thermalSemigroup H hH 4 |0⟩` is nonzero and satisfies both the exact `α = 2` bound
and the universal `ξ = β^(1/4)` bound across all lattice sites `n, m : ℤ`. -/
theorem exists_thermal_unbounded_potential_witness :
    let V : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let H := latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (∀ n, 0 ≤ V n) ∧
      ¬ BddAbove (Set.range V) ∧
      thermalSemigroup H hH 4 (lpKet ℤ 0) ≠ 0 ∧
      (∀ (μ : ℝ) (n m : ℤ),
        ‖⟪lpKet ℤ n, thermalSemigroup H hH 4 (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
          Real.exp (16 * Real.sinh (μ / 2) ^ 4 * 4 - μ * |(n - m : ℝ)|)) ∧
      (∀ n m : ℤ,
        ‖⟪lpKet ℤ n, thermalSemigroup H hH 4 (lpKet ℤ m)⟫_ℂ‖ ≤
          thermalUniversalPrefactor 2 *
            Real.exp (-|(n - m : ℝ)| / (4 : ℝ) ^ (1 / (2 * (2 : ℝ))))) := by
  intro V H hH
  have hV_nn : ∀ n, 0 ≤ V n := fun n ↦ sq_nonneg (n : ℝ)
  have hV_unbd : ¬ BddAbove (Set.range V) := by
    rw [not_bddAbove_iff]; intro M
    let m : ℤ := Int.ceil (max M 0) + 1
    refine ⟨V m, ⟨m, rfl⟩, ?_⟩
    have hm1 : max M 0 + 1 ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Int.le_ceil (max M 0)]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith [le_max_right M 0]
    have hsq : (m : ℝ) ≤ V m := by dsimp only [V]; nlinarith
    linarith [le_max_left M 0]
  have hsemi_ne : thermalSemigroup H hH 4 (lpKet ℤ 0) ≠ 0 := by
    let u₀ : H.domain :=
      ⟨lpKet ℤ 0, lpKet_mem_latticeHamiltonian_domain 2 (fun _ ↦ 1) V zero_le_one
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) 0⟩
    have hlt17 : (⟪(u₀ : lp (fun _ : ℤ ↦ ℂ) 2), H u₀⟫_ℂ).re <
        17 * ‖(u₀ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 := by
      change (⟪lpKet ℤ 0, latticeKinetic 2 (fun _ ↦ 1) zero_le_one (fun _ ↦ le_rfl)
          (fun _ ↦ le_rfl) (lpKet ℤ 0) +
        lpRealDiag V ⟨lpKet ℤ 0, lpKet_mem_lpRealDiag_domain V 0⟩⟫_ℂ).re <
        17 * ‖lpKet ℤ 0‖ ^ 2
      rw [norm_lpKet, one_pow, mul_one, lpRealDiag_lpKet, show V 0 = 0 by simp [V],
        Complex.ofReal_zero, zero_smul, add_zero, latticeKinetic_const_one,
        pow_two, mul_apply_eq_comp, inner_lpKet_left, latticeLaplacian_apply,
        latticeLaplacian_apply, latticeLaplacian_apply, latticeLaplacian_apply]
      simp [lpKet_apply]
      norm_num
    have hproj_ne : lowEnergyProj H hH 17 (lpKet ℤ 0) ≠ 0 :=
      lowEnergyProj_ne_zero_of_re_inner_lt hH u₀ hlt17
    set P := H.realSpectralPVM hH
    let invBBF : TauCeti.BoundedBorelFunction ℝ :=
      TauCeti.BoundedBorelFunction.ofFunction
        (fun t : ℝ ↦ if t ≤ 17 then ((Real.exp (4 * max t 0) : ℝ) : ℂ) else 0)
        (Measurable.ite measurableSet_Iic
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.max continuous_const)))).measurable
          measurable_const)
        ⟨Real.exp 68, Real.exp_nonneg _, fun t ↦ by
          split_ifs with ht
          · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr (by linarith [max_le ht (by norm_num : (0 : ℝ) ≤ 17)])
          · simp [Real.exp_nonneg]⟩
    have hmul_ind :
        invBBF * expNegClampedBBF 4 (by norm_num) =
          TauCeti.BoundedBorelFunction.indicator (Set.Iic 17) measurableSet_Iic 1 := by
      ext t
      rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.ofFunction_apply,
        expNegClampedBBF_apply, TauCeti.BoundedBorelFunction.indicator_apply, Set.indicator]
      by_cases ht : t ≤ 17
      · have hmem : t ∈ Set.Iic (17 : ℝ) := ht
        simp only [ht, ↓reduceIte, hmem, TauCeti.BoundedBorelFunction.one_apply,
          ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show 4 * max t 0 + -4 * max t 0 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
      · have hnot : t ∉ Set.Iic (17 : ℝ) := ht
        simp only [ht, ↓reduceIte, hnot, zero_mul]
    have recover :
        P.integral invBBF (thermalSemigroup H hH 4 (lpKet ℤ 0)) =
          lowEnergyProj H hH 17 (lpKet ℤ 0) := by
      rw [thermalSemigroup_eq_of_nonneg H hH (by norm_num), ← mul_apply_eq_comp, ← map_mul,
        hmul_ind, P.integral_indicator measurableSet_Iic, ← lowEnergyProj_def]
    intro h0
    rw [h0, map_zero] at recover
    exact hproj_ne recover.symm
  exact ⟨hV_nn, hV_unbd, hsemi_ne,
    fun μ n m ↦ thermal_matrixElement_sq_le_alpha_two V hV_nn (by norm_num) μ n m,
    fun n m ↦ thermal_matrixElement_le_universal (by norm_num) V hV_nn (by norm_num) n m⟩

/-- **Intended-domain `2`-local bounded thermal locality witness**: for `d = 2`, the translation-
invariant positive biharmonic operator `H = Δ_lat² ≠ 0` on `ℓ²(ℤ)`, and `β = 4 ≥ 1`, the evolved
state `thermalSemigroup H.toPMap _ 4 |0⟩` is nonzero and satisfies the generic `ξ ≤ c √β` decay
bound across all sites `n, m : ℤ`. -/
theorem exists_thermal_dLocal_witness :
    let H : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := latticeLaplacian ^ 2
    have hH : IsSelfAdjoint H := by
      simpa [H, latticeKinetic_const_one] using
        isSelfAdjoint_latticeKinetic 2 (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let H_pmap := (H : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤
    let hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
    H ≠ 0 ∧
      (∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re) ∧
      IsFiniteRangeOp 2 H ∧
      thermalSemigroup H_pmap hH_sa 4 (lpKet ℤ 0) ≠ 0 ∧
      (∀ n m : ℤ,
        ‖⟪lpKet ℤ n, thermalSemigroup H_pmap hH_sa 4 (lpKet ℤ m)⟫_ℂ‖ ≤
          Real.exp 1 * Real.exp (-|(n - m : ℝ)| / (dLocalCorrConst 2 H * Real.sqrt 4))) := by
  intro H hH H_pmap hH_sa
  have hH0 : ∀ ψ, 0 ≤ (⟪ψ, H ψ⟫_ℂ).re := fun ψ ↦ by
    dsimp only [H]
    rw [re_inner_latticeLaplacian_pow]
    exact sq_nonneg _
  have hket0_eval : H (lpKet ℤ 0) 0 = 6 := by
    dsimp only [H]
    rw [sq, mul_apply_eq_comp, latticeLaplacian_apply, latticeLaplacian_apply,
      latticeLaplacian_apply, latticeLaplacian_apply]
    simp [lpKet_apply]
    norm_num
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0] at hket0_eval
    simp at hket0_eval
  have hd : IsFiniteRangeOp 2 H := by
    intro n m hgt
    dsimp only [H]
    rw [inner_lpKet_left, sq, mul_apply_eq_comp, latticeLaplacian_apply, latticeLaplacian_apply,
      latticeLaplacian_apply, latticeLaplacian_apply]
    simp only [lpKet_apply]
    split_ifs <;> first | omega | norm_num
  have hsemi_ne : thermalSemigroup H_pmap hH_sa 4 (lpKet ℤ 0) ≠ 0 := by
    have hlt7 : (⟪(lpKet ℤ 0 : lp (fun _ : ℤ ↦ ℂ) 2),
        H_pmap ⟨lpKet ℤ 0, trivial⟩⟫_ℂ).re < 7 * ‖lpKet ℤ 0‖ ^ 2 := by
      change (⟪lpKet ℤ 0, H (lpKet ℤ 0)⟫_ℂ).re < 7 * ‖lpKet ℤ 0‖ ^ 2
      rw [inner_lpKet_left, hket0_eval, norm_lpKet]
      norm_num
    have hproj_ne : lowEnergyProj H_pmap hH_sa 7 (lpKet ℤ 0) ≠ 0 :=
      lowEnergyProj_ne_zero_of_re_inner_lt hH_sa ⟨lpKet ℤ 0, trivial⟩ hlt7
    set P := H_pmap.realSpectralPVM hH_sa
    let invBBF : TauCeti.BoundedBorelFunction ℝ :=
      TauCeti.BoundedBorelFunction.ofFunction
        (fun t : ℝ ↦ if t ≤ 7 then ((Real.exp (4 * max t 0) : ℝ) : ℂ) else 0)
        (Measurable.ite measurableSet_Iic
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.max continuous_const)))).measurable
          measurable_const)
        ⟨Real.exp 28, Real.exp_nonneg _, fun t ↦ by
          split_ifs with ht
          · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr (by linarith [max_le ht (by norm_num : (0 : ℝ) ≤ 7)])
          · simp [Real.exp_nonneg]⟩
    have hmul_ind :
        invBBF * expNegClampedBBF 4 (by norm_num) =
          TauCeti.BoundedBorelFunction.indicator (Set.Iic 7) measurableSet_Iic 1 := by
      ext t
      rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.ofFunction_apply,
        expNegClampedBBF_apply, TauCeti.BoundedBorelFunction.indicator_apply, Set.indicator]
      by_cases ht : t ≤ 7
      · have hmem : t ∈ Set.Iic (7 : ℝ) := ht
        simp only [ht, ↓reduceIte, hmem, TauCeti.BoundedBorelFunction.one_apply,
          ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show 4 * max t 0 + -4 * max t 0 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
      · have hnot : t ∉ Set.Iic (7 : ℝ) := ht
        simp only [ht, ↓reduceIte, hnot, zero_mul]
    have recover :
        P.integral invBBF (thermalSemigroup H_pmap hH_sa 4 (lpKet ℤ 0)) =
          lowEnergyProj H_pmap hH_sa 7 (lpKet ℤ 0) := by
      rw [thermalSemigroup_eq_of_nonneg H_pmap hH_sa (by norm_num), ← mul_apply_eq_comp, ← map_mul,
        hmul_ind, P.integral_indicator measurableSet_Iic, ← lowEnergyProj_def]
    intro h0
    rw [h0, map_zero] at recover
    exact hproj_ne recover.symm
  exact ⟨hH_ne, hH0, hd, hsemi_ne,
    fun n m ↦ thermal_matrixElement_le_dLocal (by norm_num) hH hH0 hd (by norm_num) n m⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_02856
end
