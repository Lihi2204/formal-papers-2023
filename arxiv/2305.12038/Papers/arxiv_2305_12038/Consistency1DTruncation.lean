/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2305_12038.Galerkin1D
public import Papers.arxiv_2305_12038.OneDimExact

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.Sqrt

/-!
# 1D Discrete Stencil Operator, Taylor Expansions, and Fourth-Order Truncation Analysis

Formalization of the first part of Appendix E of Esmaily and Jia
(`arXiv:2305.12038v1`): the 1D discrete stencil operator `galerkinStencilOp` (`E1`), five-term
Taylor expansions (`E2`), second-order stencil truncation estimates, and the repaired fourth-order
expansion (`E3`) with printed-formula counterexamples (`e3_printed_discrepancy_quadratic`,
`e3_printed_discrepancy_exactSol1D`). Second-order consistency (`E4`, `E5`) and mesh convergence
(`sec:msh`) are formalized in `Papers.arxiv_2305_12038.Consistency1D`.

## Main declarations

* `galerkinStencilOp`, `galerkinStencilOp_def`, `galerkinStencilOp_eq_lincomb`,
  `galerkinWeakForm1D_eq_zero_iff_galerkinStencilOp`.
* `taylor_five_add_isBigO`, `taylor_five_sub_isBigO`, `stencil_pieces_second_order`.
* `consistency_galerkinStencilOp_fourth_order_nhdsNE`,
  `consistency_galerkinStencilOp_fourth_order`, `e3_printed_discrepancy_quadratic`,
  `e3_printed_discrepancy_exactSol1D`.

## Source correspondence (`main.tex`, `arXiv:2305.12038v1`)

* Appendix E –: `galerkinStencilOp`, `taylor_five_add_isBigO`,
  `taylor_five_sub_isBigO`, `consistency_galerkinStencilOp_fourth_order`,
  `e3_printed_discrepancy_quadratic`, `e3_printed_discrepancy_exactSol1D`.

## Formalization Notes

* Equations `A9` and `E1` (`main.tex` lines 1121, 1354) print `k / h` for `κ / h`.
* Equation `E3` (`main.tex` line 1365) omits a factor of `2` on `i ω φ_{,xx}` in the
  `(h^2 / 12)` truncation term.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Stencil Operator (`E1`) and Galerkin Weak-Form Equivalence -/

section StencilOperator

/-- Divided 1D finite-element discrete stencil operator from Eq. `E1`:
`((i ω h / 6 + a / 2 - κ / h) φ(x + h) + (2 i ω h / 3 + 2 κ / h) φ(x) +
(i ω h / 6 - a / 2 - κ / h) φ(x - h)) / h`. -/
def galerkinStencilOp (a ω κ : ℂ) (φ : ℝ → ℂ) (x h : ℝ) : ℂ :=
  ((Complex.I * ω * (h : ℂ) / 6 + a / 2 - κ / (h : ℂ)) * φ (x + h) +
      (2 * Complex.I * ω * (h : ℂ) / 3 + 2 * κ / (h : ℂ)) * φ x +
      (Complex.I * ω * (h : ℂ) / 6 - a / 2 - κ / (h : ℂ)) * φ (x - h)) /
    (h : ℂ)

/-- Definitional unfolding of `galerkinStencilOp`. -/
theorem galerkinStencilOp_def (a ω κ : ℂ) (φ : ℝ → ℂ) (x h : ℝ) :
    galerkinStencilOp a ω κ φ x h =
      ((Complex.I * ω * (h : ℂ) / 6 + a / 2 - κ / (h : ℂ)) * φ (x + h) +
          (2 * Complex.I * ω * (h : ℂ) / 3 + 2 * κ / (h : ℂ)) * φ x +
          (Complex.I * ω * (h : ℂ) / 6 - a / 2 - κ / (h : ℂ)) * φ (x - h)) /
        (h : ℂ) := by rfl

/-- Decomposition of `galerkinStencilOp` into consistent mass, central convection, and central
diffusion finite differences when `h ≠ 0`. -/
theorem galerkinStencilOp_eq_lincomb (a ω κ : ℂ) (φ : ℝ → ℂ) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    galerkinStencilOp a ω κ φ x h =
      Complex.I * ω * ((φ (x + h) + 4 * φ x + φ (x - h)) / 6) +
        a * ((φ (x + h) - φ (x - h)) / (2 * (h : ℂ))) -
        κ * ((φ (x + h) - 2 * φ x + φ (x - h)) / (h : ℂ) ^ 2) := by
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [galerkinStencilOp_def]
  field_simp [hhc]
  ring

private lemma uniformMeshNode_add_step {L : ℝ} {N : ℕ} (A : ℕ) :
    Real.uniformMeshNode 0 L N A + L / N = Real.uniformMeshNode 0 L N (A + 1) := by
  rw [Real.uniformMeshNode_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_zero]
  ring

private lemma uniformMeshNode_sub_step {L : ℝ} {N A : ℕ} (hA : 1 ≤ A) :
    Real.uniformMeshNode 0 L N A - L / N = Real.uniformMeshNode 0 L N (A - 1) := by
  rw [Real.uniformMeshNode_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def,
    Nat.cast_sub hA]
  simp only [Nat.cast_one, zero_add, sub_zero]
  ring

/-- Equivalence between `galerkinWeakForm1D` vanishing on boundary-vanishing test functions and
`galerkinStencilOp` vanishing at every interior node `1 ≤ A < N` (`E1`, `A9`). -/
theorem galerkinWeakForm1D_eq_zero_iff_galerkinStencilOp (a ω κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (φ : ℝ → ℂ) :
    (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D a ω κ L N w (fun i ↦ φ (Real.uniformMeshNode 0 L N i.1)) = 0) ↔
    ∀ (A : ℕ), 1 ≤ A → A < N →
      galerkinStencilOp a ω κ φ (Real.uniformMeshNode 0 L N A) (L / N) = 0 := by
  rw [galerkinWeakForm1D_eq_zero_iff_stencil a ω κ hL hN]
  have hh_pos : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  have hhc : ((L / N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
  refine ⟨fun h A hA1 hAN ↦ ?_, fun h A hA1 hAN ↦ ?_⟩
  · rw [galerkinStencilOp_def, uniformMeshNode_add_step A, uniformMeshNode_sub_step hA1]
    exact div_eq_zero_iff.mpr (Or.inl (h A hA1 hAN))
  · have hst := h A hA1 hAN
    rw [galerkinStencilOp_def, uniformMeshNode_add_step A, uniformMeshNode_sub_step hA1,
      div_eq_zero_iff] at hst
    rcases hst with h0 | h0
    · exact h0
    · exact absurd h0 hhc

end StencilOperator

/-! ### 2. Five-Term Taylor Expansions (`E2`) -/

section TaylorExpansions

private lemma taylor_shift_isBigO {φ : ℝ → ℂ} {n : ℕ} (hφ : ContDiff ℝ (n + 1) φ) (x : ℝ) :
    (fun h : ℝ ↦ φ (x + h) -
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k φ x * ((h ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
  have htay : (fun y : ℝ ↦ φ y - taylorWithinEval φ (n + 1) Set.univ x y)
      =o[𝓝 x] (fun y : ℝ ↦ (y - x) ^ (n + 1)) :=
    taylor_isLittleO_univ hφ
  have hcomp : (fun h : ℝ ↦ φ (x + h) - taylorWithinEval φ (n + 1) Set.univ x (x + h))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
    have h0 := htay.isBigO.comp_tendsto (k := fun h : ℝ ↦ x + h) (l' := 𝓝 (0 : ℝ))
      (by simpa using (continuous_const_add x).tendsto 0)
    simpa only [Function.comp_def, add_sub_cancel_left] using h0
  have hval : ∀ h : ℝ, taylorWithinEval φ (n + 1) Set.univ x (x + h) =
      (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k φ x * ((h ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) +
      (((((n + 1 : ℝ) * (Nat.factorial n : ℝ))⁻¹ * h ^ (n + 1) : ℝ) : ℂ) *
        iteratedDeriv (n + 1) φ x) := by
    intro h
    rw [taylorWithinEval_succ, taylor_within_apply, add_sub_cancel_left, iteratedDerivWithin_univ]
    simp only [iteratedDerivWithin_univ, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hrem : (fun h : ℝ ↦
      (((((n + 1 : ℝ) * (Nat.factorial n : ℝ))⁻¹ * h ^ (n + 1) : ℝ) : ℂ) *
        iteratedDeriv (n + 1) φ x)) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖iteratedDeriv (n + 1) φ x / ((((n + 1 : ℝ) * (Nat.factorial n : ℝ) : ℝ) : ℂ))‖,
      Filter.Eventually.of_forall fun h ↦ ?_⟩
    have hrew : (((((n + 1 : ℝ) * (Nat.factorial n : ℝ))⁻¹ * h ^ (n + 1) : ℝ) : ℂ) *
        iteratedDeriv (n + 1) φ x) =
        (iteratedDeriv (n + 1) φ x / ((((n + 1 : ℝ) * (Nat.factorial n : ℝ) : ℝ) : ℂ))) *
          ((h ^ (n + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real]
  have hsum := hcomp.add hrem
  refine hsum.congr_left fun h ↦ ?_
  rw [hval h]
  ring

private lemma taylor_neg_shift_isBigO {φ : ℝ → ℂ} {n : ℕ} (hφ : ContDiff ℝ (n + 1) φ) (x : ℝ) :
    (fun h : ℝ ↦ φ (x - h) -
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k φ x * ((((-h) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
  have hplus := (taylor_shift_isBigO hφ x).comp_tendsto (k := fun h : ℝ ↦ -h) (l' := 𝓝 (0 : ℝ))
    (by simpa using (continuous_neg (G := ℝ)).tendsto 0)
  have hneg : (fun h : ℝ ↦ (-h) ^ (n + 1)) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_pow, abs_neg, one_mul, le_refl]
  refine (hplus.trans hneg).congr_left fun h ↦ ?_
  simp only [Function.comp_apply, sub_eq_add_neg]

private lemma sum_range_five_add (φ : ℝ → ℂ) (x h : ℝ) :
    ∑ k ∈ Finset.range (4 + 1),
        iteratedDeriv k φ x * ((h ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) =
      φ x + iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
    mul_one, pow_one, Nat.factorial_one]
  norm_num [Nat.factorial]

private lemma sum_range_five_sub (φ : ℝ → ℂ) (x h : ℝ) :
    ∑ k ∈ Finset.range (4 + 1),
        iteratedDeriv k φ x * ((((-h) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) =
      φ x - iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
    mul_one, pow_one, Nat.factorial_one]
  norm_num [Nat.factorial]
  ring

/-- Forward five-term Taylor expansion at `x + h` with `O(h^5)` remainder (`E2`). -/
theorem taylor_five_add_isBigO {φ : ℝ → ℂ} (hφ : ContDiff ℝ 5 φ) (x : ℝ) :
    (fun h : ℝ ↦ φ (x + h) -
      (φ x + iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  simpa only [sum_range_five_add] using taylor_shift_isBigO (n := 4) hφ x

/-- Backward five-term Taylor expansion at `x - h` with `O(h^5)` remainder (`E2`). -/
theorem taylor_five_sub_isBigO {φ : ℝ → ℂ} (hφ : ContDiff ℝ 5 φ) (x : ℝ) :
    (fun h : ℝ ↦ φ (x - h) -
      (φ x - iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  simpa only [sum_range_five_sub] using taylor_neg_shift_isBigO (n := 4) hφ x

end TaylorExpansions

/-! ### 3. Fourth-Order Expansion (`E3`), Stencil Truncation, and Errata Counterexamples -/

section FourthOrderAndErrata

private lemma isBigO_div_pow_of_nhds {f : ℝ → ℂ} {d k : ℕ}
    (hf : f =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (d + k))) :
    (fun h : ℝ ↦ f h / (h : ℂ) ^ k) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ d) := by
  have h1 : f =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ (d + k)) := hf.mono nhdsWithin_le_nhds
  have hinv : (fun h : ℝ ↦ ((h : ℂ) ^ k)⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ (h ^ k)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, one_mul, le_refl]
  have hmul := h1.mul hinv
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), h ≠ 0 := eventually_mem_nhdsWithin
  refine hmul.congr' (Filter.Eventually.of_forall fun h ↦ ?_) ?_
  · dsimp only; rw [← div_eq_mul_inv]
  · filter_upwards [hev] with h hh
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hh), mul_one]

private lemma isBigO_pow_ge {m n : ℕ} (hmn : n ≤ m) :
    (fun h : ℝ ↦ h ^ m) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
    h hh
  have hab : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul, ← Nat.sub_add_cancel hmn,
    pow_add]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg h) n) (pow_le_one₀ (abs_nonneg h) hab)

private lemma sum_range_six_add (φ : ℝ → ℂ) (x h : ℝ) :
    ∑ k ∈ Finset.range (5 + 1),
        iteratedDeriv k φ x * ((h ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) =
      φ x + iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) +
        iteratedDeriv 5 φ x * ((h ^ 5 / 120 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
    mul_one, pow_one, Nat.factorial_one]
  norm_num [Nat.factorial]

private lemma sum_range_six_sub (φ : ℝ → ℂ) (x h : ℝ) :
    ∑ k ∈ Finset.range (5 + 1),
        iteratedDeriv k φ x * ((((-h) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) =
      φ x - iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) -
        iteratedDeriv 5 φ x * ((h ^ 5 / 120 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
    mul_one, pow_one, Nat.factorial_one]
  norm_num [Nat.factorial]
  ring

private lemma isBigO_const_mul_pow {c : ℂ} {k : ℕ} {l : Filter ℝ} :
    (fun h : ℝ ↦ c * ((h ^ k : ℝ) : ℂ)) =O[l] (fun h : ℝ ↦ h ^ k) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖, Filter.Eventually.of_forall fun h ↦ ?_⟩
  rw [norm_mul, Complex.norm_real]

/-- Second-order truncation error bounds for the consistent mass, central first-derivative, and
central second-derivative finite-difference stencils on a `C^4` complex-valued function. -/
theorem stencil_pieces_second_order {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    ((fun h : ℝ ↦ (φ (x + h) + 4 * φ x + φ (x - h)) / 6 - φ x)
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) ∧
      ((fun h : ℝ ↦ (φ (x + h) - φ (x - h)) / (2 * (h : ℂ)) - iteratedDeriv 1 φ x)
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) ∧
      ((fun h : ℝ ↦ (φ (x + h) - 2 * φ x + φ (x - h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 φ x)
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) := by
  have sum_four_add : ∀ h : ℝ,
      ∑ k ∈ Finset.range (3 + 1),
          iteratedDeriv k φ x * ((h ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) =
        φ x + iteratedDeriv 1 φ x * (h : ℂ) + iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
          iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) := fun h ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
      mul_one, pow_one, Nat.factorial_one]
    norm_num [Nat.factorial]
  have sum_four_sub : ∀ h : ℝ,
      ∑ k ∈ Finset.range (3 + 1),
          iteratedDeriv k φ x * ((((-h) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) =
        φ x - iteratedDeriv 1 φ x * (h : ℂ) + iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
          iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) := fun h ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
      mul_one, pow_one, Nat.factorial_one]
    norm_num [Nat.factorial]; ring
  have hadd : (fun h : ℝ ↦ φ (x + h) -
      (φ x + iteratedDeriv 1 φ x * (h : ℂ) + iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ))) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    simpa only [sum_four_add] using taylor_shift_isBigO (n := 3) hφ x
  have hsub : (fun h : ℝ ↦ φ (x - h) -
      (φ x - iteratedDeriv 1 φ x * (h : ℂ) + iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ))) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    simpa only [sum_four_sub] using taylor_neg_shift_isBigO (n := 3) hφ x
  have hmass : (fun h : ℝ ↦ (φ (x + h) + 4 * φ x + φ (x - h)) / 6 - φ x)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hlead : (fun h : ℝ ↦ (iteratedDeriv 2 φ x / 6) * ((h ^ 2 : ℝ) : ℂ))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := isBigO_const_mul_pow
    have h0 := (((hadd.add hsub).const_mul_left ((1 / 6 : ℝ) : ℂ)).trans
      (isBigO_pow_ge (m := 4) (n := 2) (by omega))).add hlead
    refine (h0.mono nhdsWithin_le_nhds).congr_left fun h ↦ ?_
    simp only [Complex.ofReal_div, Complex.ofReal_one]; push_cast; ring
  have hconv : (fun h : ℝ ↦ (φ (x + h) - φ (x - h)) / (2 * (h : ℂ)) - iteratedDeriv 1 φ x)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hnum : (fun h : ℝ ↦ φ (x + h) - φ (x - h) -
        (2 * iteratedDeriv 1 φ x * (h : ℂ) + iteratedDeriv 3 φ x * ((h ^ 3 / 3 : ℝ) : ℂ)))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
      refine (hadd.sub hsub).congr_left fun h ↦ ?_; push_cast; ring
    have hdiv := (isBigO_div_pow_of_nhds (d := 3) (k := 1) hnum).trans
      ((isBigO_pow_ge (m := 3) (n := 2) (by omega)).mono nhdsWithin_le_nhds)
    have hlead : (fun h : ℝ ↦ (iteratedDeriv 3 φ x / 6) * ((h ^ 2 : ℝ) : ℂ))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := isBigO_const_mul_pow
    refine ((hdiv.const_mul_left ((1 / 2 : ℝ) : ℂ)).add hlead).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast; field_simp [hhc]; ring
  have hdiff : (fun h : ℝ ↦ (φ (x + h) - 2 * φ x + φ (x - h)) / (h : ℂ) ^ 2 -
      iteratedDeriv 2 φ x) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hnum : (fun h : ℝ ↦ φ (x + h) - 2 * φ x + φ (x - h) -
        iteratedDeriv 2 φ x * (h : ℂ) ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
      refine (hadd.add hsub).congr_left fun h ↦ ?_; push_cast; ring
    refine (isBigO_div_pow_of_nhds (d := 2) (k := 2) hnum).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    field_simp [hhc]
  exact ⟨hmass, hconv, hdiff⟩

/-- Repaired fourth-order modified-equation expansion of `galerkinStencilOp` along `𝓝[≠] (0 : ℝ)`
(`E3`): the `(h^2 / 12)` term carries `2 * i * ω * φ'' + 2 * a * φ''' - κ * φ''''`. -/
theorem consistency_galerkinStencilOp_fourth_order_nhdsNE (a ω κ : ℂ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 6 φ) (x : ℝ) :
    (fun h : ℝ ↦ galerkinStencilOp a ω κ φ x h -
      ((Complex.I * ω * φ x + a * iteratedDeriv 1 φ x - κ * iteratedDeriv 2 φ x) +
        ((h ^ 2 / 12 : ℝ) : ℂ) *
          (2 * Complex.I * ω * iteratedDeriv 2 φ x + 2 * a * iteratedDeriv 3 φ x -
            κ * iteratedDeriv 4 φ x)))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  have hadd : (fun h : ℝ ↦ φ (x + h) -
      (φ x + iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) +
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) +
        iteratedDeriv 5 φ x * ((h ^ 5 / 120 : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    simpa only [sum_range_six_add] using taylor_shift_isBigO (n := 5) hφ x
  have hsub : (fun h : ℝ ↦ φ (x - h) -
      (φ x - iteratedDeriv 1 φ x * (h : ℂ) +
        iteratedDeriv 2 φ x * ((h ^ 2 / 2 : ℝ) : ℂ) -
        iteratedDeriv 3 φ x * ((h ^ 3 / 6 : ℝ) : ℂ) +
        iteratedDeriv 4 φ x * ((h ^ 4 / 24 : ℝ) : ℂ) -
        iteratedDeriv 5 φ x * ((h ^ 5 / 120 : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    simpa only [sum_range_six_sub] using taylor_neg_shift_isBigO (n := 5) hφ x
  have hmass_err : (fun h : ℝ ↦
      Complex.I * ω * ((φ (x + h) + 4 * φ x + φ (x - h)) / 6) -
        (Complex.I * ω * φ x +
          ((h ^ 2 / 12 : ℝ) : ℂ) * (2 * Complex.I * ω * iteratedDeriv 2 φ x)))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    have hnum : (fun h : ℝ ↦
        (φ (x + h) + 4 * φ x + φ (x - h)) / 6 -
          (φ x + iteratedDeriv 2 φ x * ((h ^ 2 / 6 : ℝ) : ℂ) +
            iteratedDeriv 4 φ x * ((h ^ 4 / 72 : ℝ) : ℂ)))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine ((hadd.add hsub).const_mul_left ((1 / 6 : ℝ) : ℂ)).congr_left fun h ↦ ?_
      simp only [Complex.ofReal_div, Complex.ofReal_one]
      push_cast; ring
    have h4 : (fun h : ℝ ↦
        (Complex.I * ω * iteratedDeriv 4 φ x / 72) * ((h ^ 4 : ℝ) : ℂ))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := isBigO_const_mul_pow
    have htot := ((hnum.const_mul_left (Complex.I * ω)).trans (isBigO_pow_ge (by omega))).add h4
    refine (htot.mono nhdsWithin_le_nhds).congr_left fun h ↦ ?_
    push_cast; ring
  have hconv_err : (fun h : ℝ ↦
      a * ((φ (x + h) - φ (x - h)) / (2 * (h : ℂ))) -
        (a * iteratedDeriv 1 φ x +
          ((h ^ 2 / 12 : ℝ) : ℂ) * (2 * a * iteratedDeriv 3 φ x)))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    have hdiff_num : (fun h : ℝ ↦
        φ (x + h) - φ (x - h) -
          (2 * iteratedDeriv 1 φ x * (h : ℂ) +
            iteratedDeriv 3 φ x * ((h ^ 3 / 3 : ℝ) : ℂ) +
            iteratedDeriv 5 φ x * ((h ^ 5 / 60 : ℝ) : ℂ)))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine (hadd.sub hsub).congr_left fun h ↦ ?_; push_cast; ring
    have h54 := ((isBigO_div_pow_of_nhds (d := 5) (k := 1) hdiff_num).trans
      ((isBigO_pow_ge (m := 5) (n := 4) (by omega)).mono nhdsWithin_le_nhds)).const_mul_left
      (a / 2)
    have hrem5 : (fun h : ℝ ↦ (a / 2 * (iteratedDeriv 5 φ x / 60)) * ((h ^ 4 : ℝ) : ℂ))
        =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := isBigO_const_mul_pow
    refine (h54.add hrem5).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast; field_simp [hhc]; ring
  have hdiff_err : (fun h : ℝ ↦
      -κ * ((φ (x + h) - 2 * φ x + φ (x - h)) / (h : ℂ) ^ 2) -
        (-κ * iteratedDeriv 2 φ x +
          ((h ^ 2 / 12 : ℝ) : ℂ) * (-κ * iteratedDeriv 4 φ x)))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    have hnum : (fun h : ℝ ↦
        φ (x + h) - 2 * φ x + φ (x - h) -
          (iteratedDeriv 2 φ x * (h : ℂ) ^ 2 +
            iteratedDeriv 4 φ x * ((h ^ 4 / 12 : ℝ) : ℂ)))
        =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
      refine (hadd.add hsub).congr_left fun h ↦ ?_; push_cast; ring
    refine ((isBigO_div_pow_of_nhds (d := 4) (k := 2) hnum).const_mul_left (-κ)).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast; field_simp [hhc]; ring
  refine ((hmass_err.add hconv_err).add hdiff_err).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  rw [galerkinStencilOp_eq_lincomb a ω κ φ x hh]
  push_cast
  ring

/-- Repaired fourth-order modified-equation expansion of `galerkinStencilOp` along `𝓝[>] (0 : ℝ)`
(`E3`). -/
theorem consistency_galerkinStencilOp_fourth_order (a ω κ : ℂ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 6 φ) (x : ℝ) :
    (fun h : ℝ ↦ galerkinStencilOp a ω κ φ x h -
      ((Complex.I * ω * φ x + a * iteratedDeriv 1 φ x - κ * iteratedDeriv 2 φ x) +
        ((h ^ 2 / 12 : ℝ) : ℂ) *
          (2 * Complex.I * ω * iteratedDeriv 2 φ x + 2 * a * iteratedDeriv 3 φ x -
            κ * iteratedDeriv 4 φ x)))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) :=
  (consistency_galerkinStencilOp_fourth_order_nhdsNE a ω κ hφ x).mono
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

private lemma not_sq_isBigO_pow_four {c : ℂ} (hc : c ≠ 0) :
    ¬ ((fun h : ℝ ↦ c * ((h ^ 2 : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := eventually_mem_nhdsWithin
  have hle : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ‖c‖ ≤ C * h ^ 2 := by
    filter_upwards [hC, hpos] with h hhC hh0
    have hnorm : ‖c * ((h ^ 2 : ℝ) : ℂ)‖ = ‖c‖ * h ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    have hrhs : ‖h ^ 4‖ = h ^ 2 * h ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0.le 4)]
      ring
    rw [hnorm, hrhs, ← mul_assoc] at hhC
    exact le_of_mul_le_mul_right hhC (sq_pos_of_pos hh0)
  have htend : Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝 (0 : ℝ)) (𝓝 (C * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simpa using hlim.mono_left nhdsWithin_le_nhds
  have hzero : ‖c‖ ≤ 0 := ge_of_tendsto htend hle
  exact hc (norm_le_zero_iff.mp hzero)

private lemma iteratedDeriv_sq_ofReal (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 = if k = 2 then (2 : ℂ) else 0 := by
  have hd1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ 2) = fun t : ℝ ↦ 2 * (t : ℂ) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    simpa [pow_two, two_mul] using (h1.fun_mul h1).deriv
  have hd2 : deriv (fun t : ℝ ↦ 2 * (t : ℂ)) = fun _ : ℝ ↦ (2 : ℂ) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.const_mul (2 : ℂ)).deriv
  rcases k with _ | _ | _ | k
  · simp
  · simp [iteratedDeriv_one, hd1]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; simp
  · rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const]; simp

/-- Erratum 4 witness on `φ(x) = x^2` (`a = 0`, `ω = 1`, `κ = 1`, `x = 0`): for all `h ≠ 0`, the
printed Eq. `E3` expression differs from `galerkinStencilOp` by `(I / 6) * h^2`, which is not
`O(h^4)` as `h → 0+`. -/
theorem e3_printed_discrepancy_quadratic :
    let φ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ 2
    (∀ {h : ℝ}, h ≠ 0 →
      galerkinStencilOp 0 1 1 φ 0 h -
        ((Complex.I * (1 : ℂ) * φ 0 + (0 : ℂ) * iteratedDeriv 1 φ 0 -
            (1 : ℂ) * iteratedDeriv 2 φ 0) +
          ((h ^ 2 / 12 : ℝ) : ℂ) *
            (Complex.I * (1 : ℂ) * iteratedDeriv 2 φ 0 +
              2 * (0 : ℂ) * iteratedDeriv 3 φ 0 -
              (1 : ℂ) * iteratedDeriv 4 φ 0)) =
        (Complex.I / 6) * (h : ℂ) ^ 2) ∧
      ¬ ((fun h : ℝ ↦
          galerkinStencilOp 0 1 1 φ 0 h -
            ((Complex.I * (1 : ℂ) * φ 0 + (0 : ℂ) * iteratedDeriv 1 φ 0 -
                (1 : ℂ) * iteratedDeriv 2 φ 0) +
              ((h ^ 2 / 12 : ℝ) : ℂ) *
                (Complex.I * (1 : ℂ) * iteratedDeriv 2 φ 0 +
                  2 * (0 : ℂ) * iteratedDeriv 3 φ 0 -
                  (1 : ℂ) * iteratedDeriv 4 φ 0)))
          =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4)) := by
  dsimp only
  have hdiff : ∀ {h : ℝ}, h ≠ 0 →
      galerkinStencilOp 0 1 1 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 h -
        ((Complex.I * (1 : ℂ) * ((0 : ℝ) : ℂ) ^ 2 +
            (0 : ℂ) * iteratedDeriv 1 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 -
            (1 : ℂ) * iteratedDeriv 2 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0) +
          ((h ^ 2 / 12 : ℝ) : ℂ) *
            (Complex.I * (1 : ℂ) * iteratedDeriv 2 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 +
              2 * (0 : ℂ) * iteratedDeriv 3 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 -
              (1 : ℂ) * iteratedDeriv 4 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0)) =
        (Complex.I / 6) * (h : ℂ) ^ 2 := by
    intro h hh
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [galerkinStencilOp_eq_lincomb 0 1 1 (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 hh,
      iteratedDeriv_sq_ofReal 1, iteratedDeriv_sq_ofReal 2, iteratedDeriv_sq_ofReal 3,
      iteratedDeriv_sq_ofReal 4]
    simp only [OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, ite_false, ite_true,
      Nat.reduceEqDiff, zero_add, zero_sub, Complex.ofReal_zero, ne_eq, not_false_eq_true,
      zero_pow, mul_zero, add_zero, sub_zero, one_mul, Complex.ofReal_neg, Complex.ofReal_div]
    push_cast
    field_simp [hhc]
    ring
  refine ⟨hdiff, fun hO ↦ ?_⟩
  have hO' : (fun h : ℝ ↦ (Complex.I / 6) * ((h ^ 2 : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    refine hO.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
    simpa [Complex.ofReal_pow] using hdiff hh.ne'
  have hc : (Complex.I / 6 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  exact not_sq_isBigO_pow_four hc hO'

private lemma exactSol1D_unit_midpoint_ne_zero : exactSol1D 0 1 1 1 (1 / 2) ≠ 0 := by
  intro hzero
  rw [exactSol1D_def] at hzero
  have hden : Complex.exp (charRootPlus 0 1 1 1) - Complex.exp (charRootMinus 0 1 1 1) ≠ 0 :=
    cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero one_pos one_pos (Or.inr one_ne_zero)
  have hnum : Complex.exp (charRootPlus 0 1 1 1 * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) -
      Complex.exp (charRootMinus 0 1 1 1 * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hden
  set z : ℂ := Complex.sqrt Complex.I
  have hrp : charRootPlus 0 1 1 1 = z := by
    rw [charRootPlus_def, pecletNumber_zero_left, womersleySq_def]
    simp [z]
  have hrm : charRootMinus 0 1 1 1 = -z := by
    rw [charRootMinus_def, pecletNumber_zero_left, womersleySq_def]
    simp [z]
  rw [hrp, hrm] at hnum
  have heq : Complex.exp (z * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (-z * ((1 / 2 : ℝ) : ℂ)) := by
    simpa [div_one] using sub_eq_zero.mp hnum
  have hexp1 : Complex.exp z = 1 := by
    calc
      Complex.exp z = Complex.exp (z * ((1 / 2 : ℝ) : ℂ) + z * ((1 / 2 : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      _ = Complex.exp (z * ((1 / 2 : ℝ) : ℂ)) * Complex.exp (z * ((1 / 2 : ℝ) : ℂ)) :=
        Complex.exp_add _ _
      _ = Complex.exp (z * ((1 / 2 : ℝ) : ℂ)) * Complex.exp (-z * ((1 / 2 : ℝ) : ℂ)) := by
        rw [heq]
      _ = Complex.exp (z * ((1 / 2 : ℝ) : ℂ) + -z * ((1 / 2 : ℝ) : ℂ)) :=
        (Complex.exp_add _ _).symm
      _ = Complex.exp 0 := by congr 1; ring
      _ = 1 := Complex.exp_zero
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hsq : Complex.I = -((((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ)) := by
    calc
      Complex.I = z ^ 2 := (Complex.sq_sqrt Complex.I).symm
      _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) ^ 2 := by rw [hk]
      _ = -((((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ)) := by
        push_cast
        rw [mul_pow, mul_pow, Complex.I_sq]
        ring
  have him := congrArg Complex.im hsq
  rw [Complex.I_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
  exact one_ne_zero him

/-- Erratum 4 witness on the paper's exact BVP solution `φ = exactSol1D 0 1 1 1` at the interior
midpoint `x = 1 / 2`: `φ` satisfies the BVP `φ 0 = 0`, `φ 1 = 1`, `i φ - φ'' = 0` everywhere, and
the printed Eq. `E3` expression vanishes identically at `x = 1 / 2`, yet `galerkinStencilOp` is
not `O(h^4)` as `h → 0+` because `φ''(1 / 2) = i φ(1 / 2) ≠ 0`. -/
theorem e3_printed_discrepancy_exactSol1D :
    let φ : ℝ → ℂ := exactSol1D 0 1 1 1
    φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ x : ℝ, Complex.I * φ x - iteratedDeriv 2 φ x = 0) ∧
      iteratedDeriv 2 φ (1 / 2) = Complex.I * φ (1 / 2) ∧
      iteratedDeriv 2 φ (1 / 2) ≠ 0 ∧
      (∀ h : ℝ,
        (Complex.I * (1 : ℂ) * φ (1 / 2) + (0 : ℂ) * iteratedDeriv 1 φ (1 / 2) -
            (1 : ℂ) * iteratedDeriv 2 φ (1 / 2)) +
          ((h ^ 2 / 12 : ℝ) : ℂ) *
            (Complex.I * (1 : ℂ) * iteratedDeriv 2 φ (1 / 2) +
              2 * (0 : ℂ) * iteratedDeriv 3 φ (1 / 2) -
              (1 : ℂ) * iteratedDeriv 4 φ (1 / 2)) = 0) ∧
      ¬ ((fun h : ℝ ↦ galerkinStencilOp 0 1 1 φ (1 / 2) h) =O[𝓝[>] (0 : ℝ)]
          (fun h : ℝ ↦ h ^ 4)) := by
  let φ : ℝ → ℂ := exactSol1D 0 1 1 1
  have h0 : φ 0 = 0 := exactSol1D_zero 0 1 1 1
  have h1 : φ 1 = 1 := exactSol1D_L one_pos one_pos (Or.inr one_ne_zero)
  have hd2_fun : iteratedDeriv 2 φ = fun x ↦ Complex.I * φ x := by
    ext x
    have hode := exactSol1D_ode (a := 0) (ω := 1) one_pos one_pos x
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul] at hode
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hode, mul_one]
  have hode_all : ∀ x : ℝ, Complex.I * φ x - iteratedDeriv 2 φ x = 0 := fun x ↦ by
    rw [hd2_fun, sub_self]
  have hd2_mid : iteratedDeriv 2 φ (1 / 2) = Complex.I * φ (1 / 2) := by
    rw [hd2_fun]
  have hd2_ne : iteratedDeriv 2 φ (1 / 2) ≠ 0 := by
    rw [hd2_mid]
    exact mul_ne_zero Complex.I_ne_zero exactSol1D_unit_midpoint_ne_zero
  have hd3_fun : iteratedDeriv 3 φ = fun x ↦ Complex.I * deriv φ x := by
    ext x
    rw [iteratedDeriv_succ, hd2_fun, deriv_const_mul_field]
  have hd4_fun : iteratedDeriv 4 φ = fun x ↦ -φ x := by
    ext x
    rw [iteratedDeriv_succ, hd3_fun, deriv_const_mul_field]
    have hode : deriv (deriv φ) x = Complex.I * φ x := by
      have h := hd2_fun
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      exact congrFun h x
    rw [hode, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hprinted : ∀ h : ℝ,
      (Complex.I * (1 : ℂ) * φ (1 / 2) + (0 : ℂ) * iteratedDeriv 1 φ (1 / 2) -
          (1 : ℂ) * iteratedDeriv 2 φ (1 / 2)) +
        ((h ^ 2 / 12 : ℝ) : ℂ) *
          (Complex.I * (1 : ℂ) * iteratedDeriv 2 φ (1 / 2) +
            2 * (0 : ℂ) * iteratedDeriv 3 φ (1 / 2) -
            (1 : ℂ) * iteratedDeriv 4 φ (1 / 2)) = 0 := by
    intro h
    rw [hd2_mid, hd4_fun]
    simp only [mul_one, zero_mul, add_zero, one_mul, sub_self, sub_neg_eq_add]
    have hc : Complex.I * (Complex.I * φ (1 / 2)) + φ (1 / 2) = 0 := by
      rw [← mul_assoc, Complex.I_mul_I]
      ring
    linear_combination ((h ^ 2 / 12 : ℝ) : ℂ) * hc
  refine ⟨h0, h1, hode_all, hd2_mid, hd2_ne, hprinted, ?_⟩
  intro hO
  have hrep := consistency_galerkinStencilOp_fourth_order (0 : ℂ) 1 1
    (contDiff_exactSol1D 0 1 1 1) (1 / 2)
  have hdiff := hO.sub hrep
  have hlead : (fun h : ℝ ↦ (-φ (1 / 2) / 12) * ((h ^ 2 : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
    refine hdiff.congr_left fun h ↦ ?_
    rw [hd2_mid, hd4_fun]
    push_cast
    linear_combination (Complex.I_sq) * ((h : ℂ) ^ 2 * φ (1 / 2) / 6)
  have hc : -φ (1 / 2) / 12 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr exactSol1D_unit_midpoint_ne_zero) (by norm_num)
  exact not_sq_isBigO_pow_four hc hlead

end FourthOrderAndErrata

end Papers.arxiv_2305_12038

end
