module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.ConstrainedMin
public import Papers.arxiv_2304_00488.SaddleAlgorithm
public import Papers.arxiv_2304_00488.GradientFlowMirror
public import PaperLib.Optimization.SparseSphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Minimum $\ell_1$-Norm Uniqueness, Mirror Potential Bounds, and Uniform Iterate Bounds

This module formalizes three ingredients from Scott Pesme and Nicolas Flammarion,
*Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`):

1. **Uniqueness of the minimum $\ell_1$-norm interpolator** (`betaStarL1`,
   `existsUnique_isMinOn_l1Norm_of_generalPosition`) under `GeneralPosition X`.
2. **Asymptotic potential bounds** (`l1Norm_sub_div_le_rescaledHypEntropy`,
   `l1Norm_sub_one_le_rescaledHypEntropy`, `rescaledHypEntropy_le_three_halves_l1Norm`) on the
   rescaled hyperbolic entropy `rescaledHypEntropy`.
3. **Uniform iterate bounds (Proposition 4, `app:prop:bounded_iterates`)**: for
   `0 < α < alphaBound X y`, the accelerated predictions `accelBeta X y α t` and unrescaled
   predictions `dlnBeta X y α s` remain bounded in $\ell_1$, $\ell_\infty$, and $\ell_2$ norms
   independently of `α` and time.

## Source correspondence

- `Sections/setup.tex` §1.1 (`betaStarL1`, `existsUnique_isMinOn_l1Norm_of_generalPosition`).
- `Appendix/appendix.tex` §C (`app:prop:bounded_iterates`, Woodworth bounds).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2304_00488

/-! ### 1. Uniqueness of the Minimum `ℓ₁`-Norm Solution (`Sections/setup.tex:19`) -/

/-- Canonical minimum `ℓ₁`-norm minimizer `β⋆_{ℓ₁}` returned at termination of Algorithm 1. -/
def betaStarL1 {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  (s2sState X y (s2sNumSteps X y)).β

/-- Definitional equality for `betaStarL1`. -/
theorem betaStarL1_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    betaStarL1 X y = (s2sState X y (s2sNumSteps X y)).β := rfl

/-- Under `GeneralPosition X`, `betaStarL1 X y` globally minimizes `quadLoss X y`. -/
theorem betaStarL1_isMinOn_quadLoss {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadLoss X y) univ (betaStarL1 X y) :=
  (s2s_terminates_and_props hgp y).2.2.2.2.2.1

/-- Under `GeneralPosition X`, `betaStarL1 X y` minimizes `EuclideanSpace.l1Norm` over the
affine space of global minimizers of `quadLoss X y`. -/
theorem betaStarL1_isMinOn_l1Norm {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn EuclideanSpace.l1Norm {β | IsMinOn (quadLoss X y) univ β} (betaStarL1 X y) :=
  (s2s_terminates_and_props hgp y).2.2.2.2.2.2

/-- Under `GeneralPosition X`, every minimum `ℓ₁`-norm global minimizer of `quadLoss X y`
equals `betaStarL1 X y`. -/
theorem eq_betaStarL1_of_isMinOn {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n))
    {β : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ β)
    (hl1 : IsMinOn EuclideanSpace.l1Norm {β' | IsMinOn (quadLoss X y) univ β'} β) :
    β = betaStarL1 X y := by
  by_cases hn0 : n = 0
  · subst hn0
    have hmin0 : IsMinOn (quadLoss X y) univ (0 : EuclideanSpace ℝ (Fin d)) := by
      intro b _; simp [quadLoss_def]
    have h0_le : EuclideanSpace.l1Norm β ≤ 0 := by
      simpa using hl1 hmin0
    have h0_le' : EuclideanSpace.l1Norm (betaStarL1 X y) ≤ 0 := by
      simpa using betaStarL1_isMinOn_l1Norm hgp y hmin0
    have hb0 : β = 0 := (EuclideanSpace.l1Norm_eq_zero_iff β).1
      (le_antisymm h0_le (EuclideanSpace.l1Norm_nonneg β))
    have hstar0 : betaStarL1 X y = 0 := (EuclideanSpace.l1Norm_eq_zero_iff _).1
      (le_antisymm h0_le' (EuclideanSpace.l1Norm_nonneg _))
    exact hb0.trans hstar0.symm
  · set p := s2sNumSteps X y
    set β₀ := betaStarL1 X y
    set s := (s2sState X y p).s
    have hmin₀ : IsMinOn (quadLoss X y) univ β₀ := betaStarL1_isMinOn_quadLoss hgp y
    have hgrad₀ : quadGrad X y β₀ = 0 := (quadGrad_eq_zero_iff_isMinOn X y β₀).2 hmin₀
    have hloss_eq : quadLoss X y β = quadLoss X y β₀ := le_antisymm (hmin (mem_univ _))
      (hmin₀ (mem_univ _))
    have htaylor := quadLoss_taylor X y β₀ β
    rw [hgrad₀, inner_zero_left, add_zero] at htaylor
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hsum0 : ∑ i : Fin n, ⟪β - β₀, matrixRow X i⟫_ℝ ^ 2 = 0 := by
      have heq0 : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪β - β₀, matrixRow X i⟫_ℝ ^ 2 = 0 := by
        linarith
      exact (mul_eq_zero.1 heq0).resolve_left (inv_ne_zero hn_pos.ne')
    have hrow_orth : ∀ i : Fin n, ⟪β - β₀, matrixRow X i⟫_ℝ = 0 := fun i ↦
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
        hsum0 i (Finset.mem_univ i))
    have inv_p := s2sState_invariants hgp y p
    obtain ⟨r, hr⟩ := inv_p.2.1
    have hinner_diff : ⟪β - β₀, s⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      calc ∑ j : Fin d, ⟪(β - β₀) j, s j⟫_ℝ
          = ∑ j : Fin d, (∑ i : Fin n, r i * X i j) * (β - β₀) j :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hrj : s j = ∑ i : Fin n, r i * X i j := by
                change (s2sState X y p).s j = _
                rw [hr j, PiLp.inner_apply]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  simp [matrixCol_apply, mul_comm]
              simp only [RCLike.inner_apply, conj_trivial, hrj]
        _ = ∑ i : Fin n, r i * ∑ j : Fin d, X i j * (β - β₀) j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin n, r i * ⟪β - β₀, matrixRow X i⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [inner_matrixRow_eq]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hrow_orth i, mul_zero]
    have hinner_eq : ⟪β, s⟫_ℝ = ⟪β₀, s⟫_ℝ :=
      sub_eq_zero.1 ((inner_sub_left β β₀ s).symm.trans hinner_diff)
    have hsub₀ := (subdifferential_l1Norm_iff s β₀).1 inv_p.2.2.2.2.2.2.2.1
    have hdot₀ : ⟪β₀, s⟫_ℝ = EuclideanSpace.l1Norm β₀ := by
      rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rcases lt_trichotomy (β₀ j) 0 with hlt | heq | hgt
      · rw [(hsub₀ j).2.2.1 hlt, abs_of_neg hlt]; ring
      · simp [heq]
      · rw [(hsub₀ j).2.1 hgt, abs_of_pos hgt]; ring
    have hl1_eq : EuclideanSpace.l1Norm β = EuclideanSpace.l1Norm β₀ :=
      le_antisymm (hl1 hmin₀) ((betaStarL1_isMinOn_l1Norm hgp y) hmin)
    have hdiff_sum : ∑ j : Fin d, (|β j| - s j * β j) = 0 := by
      rw [Finset.sum_sub_distrib, ← EuclideanSpace.l1Norm_def]
      have hsβ : ∑ j : Fin d, s j * β j = ⟪β, s⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [hsβ, hinner_eq, hdot₀, hl1_eq, sub_self]
    have hterm_nn : ∀ j : Fin d, 0 ≤ |β j| - s j * β j := fun j ↦ by
      have habs_s : |s j| ≤ 1 := abs_le.2 (inv_p.2.2.1 j)
      have hmul : s j * β j ≤ |β j| :=
        calc s j * β j ≤ |s j * β j| := le_abs_self _
          _ = |s j| * |β j| := abs_mul _ _
          _ ≤ 1 * |β j| := mul_le_mul_of_nonneg_right habs_s (abs_nonneg _)
          _ = |β j| := one_mul _
      linarith
    have hterm_eq : ∀ j : Fin d, s j * β j = |β j| := fun j ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).1 hdiff_sum j
        (Finset.mem_univ j)
      linarith
    have hsupp_diff : ∀ j : Fin d, j ∉ equicorrSet s → (β - β₀) j = 0 := fun j hj ↦ by
      have hβ₀_j : β₀ j = 0 := eq_zero_of_notMem_equicorrSet inv_p.2.2.2.2.2.1 hj
      have hsj_lt : |s j| < 1 := by
        rw [mem_equicorrSet_iff] at hj
        push Not at hj
        exact abs_lt.2 ⟨lt_of_le_of_ne (inv_p.2.2.1 j).1 hj.2.symm,
          lt_of_le_of_ne (inv_p.2.2.1 j).2 hj.1⟩
      have hβj : β j = 0 := by
        by_contra hne
        have hpos : 0 < |β j| := abs_pos.2 hne
        have hlt : |s j| * |β j| < 1 * |β j| := mul_lt_mul_of_pos_right hsj_lt hpos
        have hle : |β j| ≤ |s j| * |β j| := by
          calc |β j| = s j * β j := (hterm_eq j).symm
            _ ≤ |s j * β j| := le_abs_self _
            _ = |s j| * |β j| := abs_mul _ _
        linarith
      simp [PiLp.sub_apply, hβj, hβ₀_j]
    have hcomb : (∑ j : equicorrSet s, (β - β₀) j • matrixCol X j) = 0 := by
      ext i
      have hsum_apply : ∀ (t : Finset (equicorrSet s))
          (f : equicorrSet s → EuclideanSpace ℝ (Fin n)),
          (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i := fun t f ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_apply, PiLp.zero_apply]
      have hrow := hrow_orth i
      rw [inner_matrixRow_eq] at hrow
      have hsplit : ∑ j : Fin d, X i j * (β - β₀) j =
          ∑ j : equicorrSet s, (β - β₀) j * X i j := by
        have hsum_univ : ∑ j : Fin d, X i j * (β - β₀) j =
            ∑ j ∈ equicorrSet s, (β - β₀) j * X i j := by
          rw [← Finset.sum_subset (Finset.subset_univ (equicorrSet s))]
          · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          · intro j _ hj; simp [hsupp_diff j hj]
        exact hsum_univ.trans
          (Finset.sum_coe_sort (equicorrSet s) (fun j ↦ (β - β₀) j * X i j)).symm
      have hsub : ∑ j : equicorrSet s, ((β - β₀) j • matrixCol X j) i =
          ∑ j : equicorrSet s, (β - β₀) j * X i j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [matrixCol_apply]
      rw [hsub, ← hsplit, hrow]
    have hcoeff0 := (linearIndependent_iff'.1 inv_p.2.2.2.1) Finset.univ
      (fun j : equicorrSet s ↦ (β - β₀) j) hcomb
    refine sub_eq_zero.1 (PiLp.ext fun j ↦ ?_)
    by_cases hj : j ∈ equicorrSet s
    · exact hcoeff0 ⟨j, hj⟩ (Finset.mem_univ _)
    · exact hsupp_diff j hj

/-- Under `GeneralPosition X`, there exists a unique minimum `ℓ₁`-norm minimizer of
`quadLoss X y`. -/
theorem existsUnique_isMinOn_l1Norm_of_generalPosition {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃! β : EuclideanSpace ℝ (Fin d),
      IsMinOn (quadLoss X y) univ β ∧
      IsMinOn EuclideanSpace.l1Norm {β' | IsMinOn (quadLoss X y) univ β'} β :=
  ⟨betaStarL1 X y, ⟨betaStarL1_isMinOn_quadLoss hgp y, betaStarL1_isMinOn_l1Norm hgp y⟩,
    fun _ ⟨hm, hl⟩ ↦ eq_betaStarL1_of_isMinOn hgp y hm hl⟩

/-! ### 2. Woodworth Potential Bounds (`Appendix/appendix.tex:251-261`) -/

private lemma arsinh_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arsinh t ≤ t := by
  let f : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hf_mono : Monotone f := monotone_of_deriv_nonneg
    (Real.differentiable_sinh.sub differentiable_id) fun u ↦ by
      have hd : HasDerivAt f (Real.cosh u - 1) u := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
      rw [hd.deriv]
      linarith [Real.one_le_cosh u]
  have hle : t ≤ Real.sinh t := by
    have h0 := hf_mono ht
    simp only [f, Real.sinh_zero, sub_zero] at h0
    linarith
  calc Real.arsinh t ≤ Real.arsinh (Real.sinh t) := Real.arsinh_strictMono.monotone hle
    _ = t := Real.arsinh_sinh t

private lemma coord_hypEntropy_lower {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    |x| * Real.log (1 / α ^ 2) - 1 ≤ x * Real.arsinh (x / α ^ 2) - √(x ^ 2 + α ^ 4) + α ^ 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      y * Real.log (1 / α ^ 2) - 1 ≤
        y * Real.arsinh (y / α ^ 2) - √(y ^ 2 + α ^ 4) + α ^ 2 := by
    intro y hy
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
    set u : ℝ := y + √(y ^ 2 + α ^ 4)
    have hrad_ge : α ^ 2 ≤ √(y ^ 2 + α ^ 4) := by
      rw [← Real.sqrt_sq hα2_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y, show α ^ 4 = (α ^ 2) ^ 2 by ring])
    have hu_pos : 0 < u := by linarith
    have hsqrt_div : √((y / α ^ 2) ^ 2 + 1) = √(y ^ 2 + α ^ 4) / α ^ 2 := by
      have hmul : (y / α ^ 2) ^ 2 + 1 = (y ^ 2 + α ^ 4) / (α ^ 2) ^ 2 := by
        rw [div_pow, ← pow_mul]
        field_simp [hα.1.ne']
      rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_sq hα2_pos.le]
    have harsinh : Real.arsinh (y / α ^ 2) = Real.log u + Real.log (1 / α ^ 2) := by
      rw [Real.arsinh, add_comm 1, hsqrt_div, ← add_div]
      change Real.log (u / α ^ 2) = _
      rw [one_div, Real.log_inv, Real.log_div hu_pos.ne' hα2_pos.ne']
      ring
    have hlog_lb : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu_pos
    have hy_log : y * (1 - u⁻¹) ≤ y * Real.log u := mul_le_mul_of_nonneg_left hlog_lb hy
    have hprod_id : u * (√(y ^ 2 + α ^ 4) - y) = α ^ 4 := by
      calc u * (√(y ^ 2 + α ^ 4) - y)
          = (√(y ^ 2 + α ^ 4)) ^ 2 - y ^ 2 := by dsimp [u]; ring
        _ = (y ^ 2 + α ^ 4) - y ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = α ^ 4 := by ring
    have hy_id : 2 * y = u - α ^ 4 / u := by
      have hdiff : √(y ^ 2 + α ^ 4) - y = α ^ 4 / u :=
        eq_div_of_mul_eq hu_pos.ne' (mul_comm _ u ▸ hprod_id)
      dsimp [u] at hdiff ⊢
      linarith
    have hr_id : 2 * √(y ^ 2 + α ^ 4) = u + α ^ 4 / u := by
      have hdiff : √(y ^ 2 + α ^ 4) - y = α ^ 4 / u :=
        eq_div_of_mul_eq hu_pos.ne' (mul_comm _ u ▸ hprod_id)
      dsimp [u] at hdiff ⊢
      linarith
    have hexact : y * (1 - u⁻¹) - √(y ^ 2 + α ^ 4) + α ^ 2 =
        (-(1 - α ^ 2) ^ 2 + α ^ 4 * (1 - u⁻¹) ^ 2) / 2 := by
      have hmul2 : 2 * (y * (1 - u⁻¹) - √(y ^ 2 + α ^ 4) + α ^ 2) =
          -(1 - α ^ 2) ^ 2 + α ^ 4 * (1 - u⁻¹) ^ 2 := by
        calc 2 * (y * (1 - u⁻¹) - √(y ^ 2 + α ^ 4) + α ^ 2)
            = (2 * y) * (1 - u⁻¹) - (2 * √(y ^ 2 + α ^ 4)) + 2 * α ^ 2 := by ring
          _ = (u - α ^ 4 / u) * (1 - u⁻¹) - (u + α ^ 4 / u) + 2 * α ^ 2 := by
              rw [hy_id, hr_id]
          _ = -(1 - α ^ 2) ^ 2 + α ^ 4 * (1 - u⁻¹) ^ 2 := by
              field_simp [hu_pos.ne']
              ring
      linarith
    have hsq_le : (1 - α ^ 2) ^ 2 ≤ 1 := by
      have hα2_lt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
      nlinarith [hα2_pos, hα2_lt]
    have htail : -1 ≤ (-(1 - α ^ 2) ^ 2 + α ^ 4 * (1 - u⁻¹) ^ 2) / 2 := by
      nlinarith [sq_nonneg (1 - u⁻¹), show (0 : ℝ) ≤ α ^ 4 by positivity]
    rw [harsinh]
    linarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · have hpos : 0 ≤ -x := by linarith
    have h := hnonneg (-x) hpos
    rw [abs_of_neg hx]
    rw [neg_div, Real.arsinh_neg, neg_sq] at h
    linarith

/-- Lower bound on `rescaledHypEntropy`: `‖β‖₁ - d / ln(1 / α²) ≤ φ̃_α(β)` for `α ∈ (0, 1)`. -/
theorem l1Norm_sub_div_le_rescaledHypEntropy {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (β : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l1Norm β - (d : ℝ) / Real.log (1 / α ^ 2) ≤ rescaledHypEntropy d α β := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hlog2 : Real.log (1 / α ^ 2) = 2 * Real.log (1 / α) := by
    rw [show 1 / α ^ 2 = (1 / α) ^ 2 by ring, Real.log_pow]
    norm_num
  have hsum : ∑ i : Fin d, (|β i| * Real.log (1 / α ^ 2) - 1) ≤
      ∑ i : Fin d, (β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ coord_hypEntropy_lower hα (β i)
  have hlhs : ∑ i : Fin d, (|β i| * Real.log (1 / α ^ 2) - 1) =
      EuclideanSpace.l1Norm β * (2 * Real.log (1 / α)) - d := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← EuclideanSpace.l1Norm_def, hlog2]
  rw [hlhs] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.2 (mul_pos zero_lt_two hlog)).le
  have heq_l : (2 * Real.log (1 / α))⁻¹ * (EuclideanSpace.l1Norm β * (2 * Real.log (1 / α)) - d) =
      EuclideanSpace.l1Norm β - (d : ℝ) / Real.log (1 / α ^ 2) := by
    rw [hlog2]
    field_simp [hlog.ne']
  have heq_r : (2 * Real.log (1 / α))⁻¹ *
      ∑ i : Fin d, (β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2) =
      rescaledHypEntropy d α β := by
    rw [rescaledHypEntropy_def, hypEntropy_def]
    ring
  rwa [heq_l, heq_r] at hmul

/-- When `α ≤ exp (-d / 2)` and `α ∈ (0, 1)`, `‖β‖₁ - 1 ≤ φ̃_α(β)`. -/
theorem l1Norm_sub_one_le_rescaledHypEntropy {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hα_exp : α ≤ Real.exp (-(d : ℝ) / 2)) (β : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l1Norm β - 1 ≤ rescaledHypEntropy d α β := by
  have hbase := l1Norm_sub_div_le_rescaledHypEntropy hα β
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [Nat.cast_zero, zero_div, sub_zero] at hbase
    linarith
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    have hα2_lt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
    have hlog2_pos : 0 < Real.log (1 / α ^ 2) :=
      Real.log_pos (one_lt_one_div (sq_pos_of_pos hα.1) hα2_lt)
    have hlog_alpha : Real.log α ≤ -(d : ℝ) / 2 := by
      have := Real.log_le_log hα.1 hα_exp
      rwa [Real.log_exp] at this
    have hd_le_log : (d : ℝ) ≤ Real.log (1 / α ^ 2) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      norm_num
      linarith
    have hdiv_le : (d : ℝ) / Real.log (1 / α ^ 2) ≤ 1 := (div_le_one hlog2_pos).2 hd_le_log
    linarith

private lemma coord_hypEntropy_unit_upper {t : ℝ} (ht : 0 ≤ t) :
    t * Real.arsinh t - √(t ^ 2 + 1) + 1 ≤ t * Real.log (2 * max t 1) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [max_eq_right ht1, mul_one]
    have hars : t * Real.arsinh t ≤ t ^ 2 := by
      calc t * Real.arsinh t ≤ t * t := mul_le_mul_of_nonneg_left (arsinh_le_self_of_nonneg ht) ht
        _ = t ^ 2 := by ring
    have hsqrt_lb : 1 + t ^ 2 / 3 ≤ √(t ^ 2 + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht, ht1]
      nlinarith [sq_nonneg t]
    have ht2_le : t ^ 2 ≤ t := by nlinarith [ht, ht1]
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc t * Real.arsinh t - √(t ^ 2 + 1) + 1
        ≤ t ^ 2 - (1 + t ^ 2 / 3) + 1 := by linarith
      _ = (2 / 3 : ℝ) * t ^ 2 := by ring
      _ ≤ (2 / 3 : ℝ) * t := by linarith
      _ ≤ Real.log 2 * t := mul_le_mul_of_nonneg_right hlog2 ht
      _ = t * Real.log 2 := mul_comm _ _
  · rw [max_eq_left ht1.le]
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hsqrt_ub : √(t ^ 2 + 1) ≤ (3 / 2 : ℝ) * t := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [ht1]
    have hsqrt_lb : 1 + (2 / 5 : ℝ) * t ≤ √(t ^ 2 + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [ht1]
    have hratio_pos : 0 < (t + √(t ^ 2 + 1)) / (2 * t) := by positivity
    have hratio_le : (t + √(t ^ 2 + 1)) / (2 * t) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_ratio : Real.log ((t + √(t ^ 2 + 1)) / (2 * t)) ≤ 1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos hratio_pos]
    have hars_eq : Real.arsinh t =
        Real.log (2 * t) + Real.log ((t + √(t ^ 2 + 1)) / (2 * t)) := by
      have hmul_eq : t + √(t ^ 2 + 1) = (2 * t) * ((t + √(t ^ 2 + 1)) / (2 * t)) := by
        field_simp [ht_pos.ne']
      calc Real.arsinh t = Real.log (t + √(t ^ 2 + 1)) := by rw [Real.arsinh, add_comm 1]
        _ = Real.log ((2 * t) * ((t + √(t ^ 2 + 1)) / (2 * t))) := congrArg Real.log hmul_eq
        _ = Real.log (2 * t) + Real.log ((t + √(t ^ 2 + 1)) / (2 * t)) :=
            Real.log_mul (by positivity) hratio_pos.ne'
    rw [hars_eq]
    nlinarith [ht_pos, hlog_ratio, hsqrt_lb]

/-- Upper bound on `rescaledHypEntropy`: `φ̃_α(β) ≤ (3 / 2) ‖β‖₁` whenever `α ∈ (0, 1)` and, for
`β ≠ 0`, `α < √‖β‖₁` and `α < (2 ‖β‖₁)⁻¹`. -/
theorem rescaledHypEntropy_le_three_halves_l1Norm {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {β : EuclideanSpace ℝ (Fin d)} (hα_lt1 : β ≠ 0 → α < √(EuclideanSpace.l1Norm β))
    (hα_lt2 : β ≠ 0 → α < (2 * EuclideanSpace.l1Norm β)⁻¹) :
    rescaledHypEntropy d α β ≤ (3 / 2 : ℝ) * EuclideanSpace.l1Norm β := by
  by_cases hβ0 : β = 0
  · subst hβ0; simp
  · have hb_pos : 0 < EuclideanSpace.l1Norm β :=
      lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg β)
        (Ne.symm (mt (EuclideanSpace.l1Norm_eq_zero_iff β).1 hβ0))
    have h1 := hα_lt1 hβ0
    have h2 := hα_lt2 hβ0
    have hα_sq : α ^ 2 < EuclideanSpace.l1Norm β := by
      have := mul_self_lt_mul_self hα.1.le h1
      rwa [← sq, Real.mul_self_sqrt hb_pos.le] at this
    have hb_lt : 2 * EuclideanSpace.l1Norm β < α⁻¹ :=
      (lt_inv_comm₀ hα.1 (mul_pos zero_lt_two hb_pos)).1 h2
    have h2_lt : (2 : ℝ) < α⁻¹ ^ 3 := by
      have hα_inv_gt : 2 * α ^ 2 < α⁻¹ := by linarith
      have hpow : α⁻¹ ^ 3 = α⁻¹ * (α ^ 2)⁻¹ := by field_simp [hα.1.ne']
      rw [hpow, lt_mul_inv_iff₀ (sq_pos_of_pos hα.1)]
      exact hα_inv_gt
    have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
    have hcoord : ∀ i : Fin d,
        β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2 ≤
          |β i| * (3 * Real.log (1 / α)) := fun i ↦ by
      set t : ℝ := |β i| / α ^ 2
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα.1
      have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg _) hα2_pos.le
      have hscaled : β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2 =
          α ^ 2 * (t * Real.arsinh t - √(t ^ 2 + 1) + 1) := by
        have hars_abs : β i * Real.arsinh (β i / α ^ 2) = |β i| * Real.arsinh (|β i| / α ^ 2) := by
          rcases le_or_gt 0 (β i) with hx | hx
          · rw [abs_of_nonneg hx]
          · rw [abs_of_neg hx, neg_div, Real.arsinh_neg]; ring
        have hsqrt_eq : √(β i ^ 2 + α ^ 4) = α ^ 2 * √(t ^ 2 + 1) := by
          have hmul : β i ^ 2 + α ^ 4 = (α ^ 2) ^ 2 * (t ^ 2 + 1) := by
            dsimp [t]
            rw [div_pow, sq_abs, ← pow_mul]
            field_simp [hα.1.ne']
          rw [hmul, Real.sqrt_mul (sq_nonneg (α ^ 2)), Real.sqrt_sq hα2_pos.le]
        have habs_eq : |β i| = α ^ 2 * t := by
          dsimp [t]; field_simp [hα.1.ne']
        rw [hars_abs, hsqrt_eq,
          show α ^ 2 * (t * Real.arsinh t - √(t ^ 2 + 1) + 1) =
            (α ^ 2 * t) * Real.arsinh t - α ^ 2 * √(t ^ 2 + 1) + α ^ 2 by ring,
          ← habs_eq]
      have hunit := mul_le_mul_of_nonneg_left (coord_hypEntropy_unit_upper ht_nn) hα2_pos.le
      have h_abs_le : |β i| ≤ EuclideanSpace.l1Norm β := by
        rw [EuclideanSpace.l1Norm_def]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (β j)) (Finset.mem_univ i)
      have hmax_le : 2 * max t 1 ≤ α⁻¹ ^ 3 := by
        rw [mul_max_of_nonneg _ _ zero_le_two]
        refine max_le ?_ (by linarith)
        calc 2 * t = (2 * |β i|) / α ^ 2 := by dsimp [t]; ring
          _ ≤ (2 * EuclideanSpace.l1Norm β) / α ^ 2 := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_abs_le zero_le_two)
                hα2_pos.le
          _ ≤ α⁻¹ / α ^ 2 := div_le_div_of_nonneg_right hb_lt.le hα2_pos.le
          _ = α⁻¹ ^ 3 := by rw [inv_pow]; field_simp [hα.1.ne']
      have hlog_le : Real.log (2 * max t 1) ≤ 3 * Real.log (1 / α) := by
        have h := Real.log_le_log (by positivity) hmax_le
        rwa [Real.log_pow, Nat.cast_ofNat, ← one_div] at h
      calc β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2
          = α ^ 2 * (t * Real.arsinh t - √(t ^ 2 + 1) + 1) := hscaled
        _ ≤ α ^ 2 * (t * Real.log (2 * max t 1)) := hunit
        _ = |β i| * Real.log (2 * max t 1) := by
            dsimp [t]; field_simp [hα.1.ne']
        _ ≤ |β i| * (3 * Real.log (1 / α)) :=
            mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
    rw [← Finset.sum_mul, ← EuclideanSpace.l1Norm_def] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.2 (mul_pos zero_lt_two hlog)).le
    have heq_l : (2 * Real.log (1 / α))⁻¹ *
        ∑ i : Fin d, (β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2) =
        rescaledHypEntropy d α β := by
      rw [rescaledHypEntropy_def, hypEntropy_def]; ring
    have heq_r : (2 * Real.log (1 / α))⁻¹ *
        (EuclideanSpace.l1Norm β * (3 * Real.log (1 / α))) =
        (3 / 2 : ℝ) * EuclideanSpace.l1Norm β := by
      field_simp [hlog.ne']
    rwa [heq_l, heq_r] at hmul

/-! ### 3. Uniform Boundedness of Iterates (Proposition 4, `app:prop:bounded_iterates`) -/

/-- Threshold `α₀(X, y) > 0` below which `accelBeta` and `dlnFlow` satisfy uniform bounds
independent of `α` (`Appendix/appendix.tex:263`). Guarded cleanly at `betaStarL1 X y = 0`. -/
def alphaBound {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let b := EuclideanSpace.l1Norm (betaStarL1 X y)
  if b = 0 then Real.exp (-(d : ℝ) / 2)
  else min 1 (min √b (min (2 * b)⁻¹ (Real.exp (-(d : ℝ) / 2))))

/-- Definitional equality for `alphaBound`. -/
theorem alphaBound_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    alphaBound X y =
      let b := EuclideanSpace.l1Norm (betaStarL1 X y)
      if b = 0 then Real.exp (-(d : ℝ) / 2)
      else min 1 (min √b (min (2 * b)⁻¹ (Real.exp (-(d : ℝ) / 2)))) := rfl

/-- `alphaBound X y` is strictly positive. -/
theorem alphaBound_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < alphaBound X y := by
  dsimp [alphaBound]
  split_ifs with hb0
  · exact Real.exp_pos _
  · have hb_pos : 0 < EuclideanSpace.l1Norm (betaStarL1 X y) :=
      lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg _) (Ne.symm hb0)
    refine lt_min one_pos (lt_min (Real.sqrt_pos.2 hb_pos)
      (lt_min (inv_pos.2 (mul_pos zero_lt_two hb_pos)) (Real.exp_pos _)))

/-- `alphaBound X y ≤ 1`. -/
theorem alphaBound_le_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : alphaBound X y ≤ 1 := by
  dsimp [alphaBound]
  split_ifs
  · exact Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])
  · exact min_le_left _ _

/-- `alphaBound X y ≤ Real.exp (-d / 2)`. -/
theorem alphaBound_le_exp {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : alphaBound X y ≤ Real.exp (-(d : ℝ) / 2) := by
  dsimp [alphaBound]
  split_ifs
  · exact le_rfl
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

private def dataForwardCLM {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin n ↦ ⟪v, matrixRow X i⟫_ℝ
      map_add' := fun u v ↦ by ext i; simp [inner_add_left]
      map_smul' := fun c u ↦ by ext i; simp [inner_smul_left] }
    (√(∑ i : Fin n, ‖matrixRow X i‖ ^ 2))
    (fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        EuclideanSpace.real_norm_sq_eq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      calc ∑ i : Fin n, ⟪v, matrixRow X i⟫_ℝ ^ 2
          ≤ ∑ i : Fin n, ‖v‖ ^ 2 * ‖matrixRow X i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← mul_pow]
              exact sq_le_sq.2 (by simpa [Real.norm_eq_abs, abs_mul] using
                abs_real_inner_le_norm v (matrixRow X i))
        _ = (∑ i : Fin n, ‖matrixRow X i‖ ^ 2) * ‖v‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring)

private def quadGradLinearCLM {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let C : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖matrixRow X i‖ * ‖matrixRow X i‖
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin d ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪v, matrixRow X i⟫_ℝ
      map_add' := fun u v ↦ by
        ext j
        simp only [inner_add_left, mul_add, Finset.sum_add_distrib, PiLp.add_apply]
      map_smul' := fun c u ↦ by
        ext j
        simp only [inner_smul_left, starRingEnd_apply, star_trivial, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
    (√d * C)
    (fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _)),
        EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      have hcoord : ∀ j : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪v, matrixRow X i⟫_ℝ) ^ 2 ≤
          (C * ‖v‖) ^ 2 := fun j ↦ by
        have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪v, matrixRow X i⟫_ℝ| ≤ C * ‖v‖ := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, X i j * ⟪v, matrixRow X i⟫_ℝ|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i j * ⟪v, matrixRow X i⟫_ℝ| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (‖matrixRow X i‖ * ‖matrixRow X i‖) * ‖v‖ := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
                have hX : |X i j| ≤ ‖matrixRow X i‖ := by
                  simpa [Real.norm_eq_abs, matrixRow_apply] using
                    PiLp.norm_apply_le (matrixRow X i) j
                have hin : |⟪v, matrixRow X i⟫_ℝ| ≤ ‖v‖ * ‖matrixRow X i‖ := by
                  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v (matrixRow X i)
                rw [abs_mul]
                exact (mul_le_mul hX hin (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
            _ = C * ‖v‖ := by rw [← Finset.sum_mul]; ring
        exact sq_le_sq.2 (by rwa [abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))])
      calc ∑ j : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪v, matrixRow X i⟫_ℝ) ^ 2
          ≤ ∑ _j : Fin d, (C * ‖v‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (d : ℝ) * C ^ 2 * ‖v‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma quadGrad_sub_eq_linear {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin d)) :
    quadGrad X y u - quadGrad X y v = quadGradLinearCLM X (u - v) := by
  ext j
  simp only [PiLp.sub_apply, quadGrad_apply, quadGradLinearCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, inner_sub_left]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_quadGradLinearCLM_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪quadGradLinearCLM X u, v⟫_ℝ = (n : ℝ)⁻¹ * ⟪dataForwardCLM X u, dataForwardCLM X v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, quadGradLinearCLM, dataForwardCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  calc ∑ j : Fin d, v j * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪u, matrixRow X i⟫_ℝ)
      = (n : ℝ)⁻¹ * ∑ j : Fin d, ∑ i : Fin n, v j * (X i j * ⟪u, matrixRow X i⟫_ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, matrixRow X i⟫_ℝ * ∑ j : Fin d, X i j * v j := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, matrixRow X i⟫_ℝ * ⟪u, matrixRow X i⟫_ℝ := by
        refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [inner_matrixRow_eq X i v, mul_comm]

private lemma quadLoss_sub_eq_norm_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {βstar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (quadLoss X y) univ βstar) (w : EuclideanSpace ℝ (Fin d)) :
    quadLoss X y w - quadLoss X y βstar = (2 * (n : ℝ))⁻¹ * ‖dataForwardCLM X (w - βstar)‖ ^ 2 := by
  have hgrad0 : quadGrad X y βstar = 0 := (quadGrad_eq_zero_iff_isMinOn X y βstar).2 hmin
  have ht := quadLoss_taylor X y βstar w
  rw [hgrad0, inner_zero_left, add_zero] at ht
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dataForwardCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  change quadLoss X y w - quadLoss X y βstar = _
  linarith

/-- Energy bound along `accelBeta`: for `α ∈ (0, 1)` and `t ≥ 0`,
`φ̃_α(β̃_t^α) ≤ 2 φ̃_α(β⋆_{ℓ₁})`. -/
theorem rescaledHypEntropy_accelBeta_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    rescaledHypEntropy d α (accelBeta X y α t) ≤
      2 * rescaledHypEntropy d α (betaStarL1 X y) := by
  set βstar := betaStarL1 X y
  have hmin : IsMinOn (quadLoss X y) univ βstar := betaStarL1_isMinOn_quadLoss hgp y
  have hgrad0 : quadGrad X y βstar = 0 := (quadGrad_eq_zero_iff_isMinOn X y βstar).2 hmin
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [accelBeta_zero, rescaledHypEntropy_zero]
    have hnn : 0 ≤ bregmanDiv (rescaledHypEntropy d α) (gradRescaledHypEntropy d α) βstar 0 :=
      bregmanDiv_nonneg_of_convexOn (strictConvexOn_rescaledHypEntropy hα).convexOn
        (hasGradientAt_rescaledHypEntropy hα.1.ne') βstar 0
    rw [bregmanDiv_def, rescaledHypEntropy_zero, gradRescaledHypEntropy_zero,
      inner_zero_left, sub_zero, sub_zero] at hnn
    linarith
  · set β_t := accelBeta X y α t
    set β_bar := t⁻¹ • ∫ s in (0 : ℝ)..t, accelBeta X y α s
    have hcont : ContinuousOn (accelBeta X y α) (Icc 0 t) :=
      (continuousOn_accelBeta X y hα).mono Icc_subset_Ici_self
    have hint_β : IntervalIntegrable (accelBeta X y α) volume 0 t :=
      hcont.intervalIntegrable_of_Icc ht
    have hint_sub : IntervalIntegrable (fun s ↦ accelBeta X y α s - βstar) volume 0 t :=
      hint_β.sub intervalIntegrable_const
    have hgrad_eq : ∀ s : ℝ, quadGrad X y (accelBeta X y α s) =
        quadGradLinearCLM X (accelBeta X y α s - βstar) := fun s ↦ by
      rw [← quadGrad_sub_eq_linear, hgrad0, sub_zero]
    have hmir := gradRescaledHypEntropy_accelBeta_eq_neg_integral X y hα ht
    change gradRescaledHypEntropy d α β_t = -∫ s in (0 : ℝ)..t, quadGrad X y (accelBeta X y α s)
      at hmir
    simp_rw [hgrad_eq] at hmir
    have hclm := (quadGradLinearCLM X).intervalIntegral_comp_comm hint_sub
    have hint_shift : ∫ s in (0 : ℝ)..t, (accelBeta X y α s - βstar) = t • (β_bar - βstar) := by
      rw [intervalIntegral.integral_sub hint_β intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
      dsimp [β_bar]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rw [hclm, hint_shift, map_smul] at hmir
    have hinner_eq : ⟪gradRescaledHypEntropy d α β_t, β_t - βstar⟫_ℝ =
        -(t * (n : ℝ)⁻¹ *
          ⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ) := by
      rw [hmir, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_quadGradLinearCLM_eq]
      ring
    have hcs : |⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ| ≤
        (‖dataForwardCLM X (β_bar - βstar)‖ ^ 2 + ‖dataForwardCLM X (β_t - βstar)‖ ^ 2) / 2 := by
      have habs := abs_real_inner_le_norm (dataForwardCLM X (β_bar - βstar))
        (dataForwardCLM X (β_t - βstar))
      nlinarith [sq_nonneg (‖dataForwardCLM X (β_bar - βstar)‖ - ‖dataForwardCLM X (β_t - βstar)‖)]
    have hrate_t := quadLoss_accelBeta_sub_le X y hα ht_pos hmin
    have hrate_avg := quadLoss_avg_accelBeta_sub_le X y hα ht_pos hmin
    rw [quadLoss_sub_eq_norm_sq X y hmin] at hrate_t hrate_avg
    have hinner_ub : ⟪gradRescaledHypEntropy d α β_t, β_t - βstar⟫_ℝ ≤
        rescaledHypEntropy d α βstar := by
      have hn_inv : 0 ≤ t * (n : ℝ)⁻¹ := mul_nonneg ht (inv_nonneg.2 (Nat.cast_nonneg n))
      have h2 : t * (n : ℝ)⁻¹ *
            |⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ| ≤
          t * ((2 * (n : ℝ))⁻¹ * ‖dataForwardCLM X (β_bar - βstar)‖ ^ 2 +
            (2 * (n : ℝ))⁻¹ * ‖dataForwardCLM X (β_t - βstar)‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hcs hn_inv).trans_eq (by ring)
      have h3 : t * (rescaledHypEntropy d α βstar / (2 * t) +
            rescaledHypEntropy d α βstar / (2 * t)) = rescaledHypEntropy d α βstar := by
        field_simp [ht_pos.ne']; ring
      have h4 : (2 * (n : ℝ))⁻¹ * ‖dataForwardCLM X (β_bar - βstar)‖ ^ 2 +
            (2 * (n : ℝ))⁻¹ * ‖dataForwardCLM X (β_t - βstar)‖ ^ 2 ≤
          rescaledHypEntropy d α βstar / (2 * t) + rescaledHypEntropy d α βstar / (2 * t) := by
        linarith
      rw [hinner_eq]
      have hneg := neg_le_abs
        (⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ)
      have h1 : -(t * (n : ℝ)⁻¹ *
            ⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ) ≤
          t * (n : ℝ)⁻¹ *
            |⟪dataForwardCLM X (β_bar - βstar), dataForwardCLM X (β_t - βstar)⟫_ℝ| := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 ht]
    have hnn := bregmanDiv_nonneg_of_convexOn (strictConvexOn_rescaledHypEntropy hα).convexOn
      (hasGradientAt_rescaledHypEntropy hα.1.ne') βstar β_t
    rw [bregmanDiv_def, show βstar - β_t = -(β_t - βstar) by abel, inner_neg_right] at hnn
    linarith

/-- **Proposition 4 (`app:prop:bounded_iterates`, $\ell_1$ bound)**: under `GeneralPosition X`,
for `0 < α < alphaBound X y` and all `t ≥ 0`,
`‖β̃_t^α‖₁ ≤ 3 ‖β⋆_{ℓ₁}‖₁ + 1`. -/
theorem l1Norm_accelBeta_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (ht : 0 ≤ t) :
    EuclideanSpace.l1Norm (accelBeta X y α t) ≤
      3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1 := by
  have hα : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα_lt.trans_le (alphaBound_le_one X y)⟩
  have hα_exp : α ≤ Real.exp (-(d : ℝ) / 2) := (hα_lt.trans_le (alphaBound_le_exp X y)).le
  have hlb := l1Norm_sub_one_le_rescaledHypEntropy hα hα_exp (accelBeta X y α t)
  have henergy := rescaledHypEntropy_accelBeta_le hgp y hα ht
  have hub : rescaledHypEntropy d α (betaStarL1 X y) ≤
      (3 / 2 : ℝ) * EuclideanSpace.l1Norm (betaStarL1 X y) := by
    refine rescaledHypEntropy_le_three_halves_l1Norm hα ?_ ?_
    · intro hne
      have hb_ne : EuclideanSpace.l1Norm (betaStarL1 X y) ≠ 0 :=
        mt (EuclideanSpace.l1Norm_eq_zero_iff _).1 hne
      have hbound : alphaBound X y ≤ √(EuclideanSpace.l1Norm (betaStarL1 X y)) := by
        dsimp [alphaBound]
        rw [ite_eq_right hb_ne]
        exact (min_le_right _ _).trans (min_le_left _ _)
      exact hα_lt.trans_le hbound
    · intro hne
      have hb_ne : EuclideanSpace.l1Norm (betaStarL1 X y) ≠ 0 :=
        mt (EuclideanSpace.l1Norm_eq_zero_iff _).1 hne
      have hbound : alphaBound X y ≤ (2 * EuclideanSpace.l1Norm (betaStarL1 X y))⁻¹ := by
        dsimp [alphaBound]
        rw [ite_eq_right hb_ne]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact hα_lt.trans_le hbound
  linarith

/-- **Proposition 4 (`app:prop:bounded_iterates`, $\ell_\infty$ bound)**: under `GeneralPosition X`,
for `0 < α < alphaBound X y` and all `t ≥ 0`,
`‖β̃_t^α‖_∞ ≤ 3 ‖β⋆_{ℓ₁}‖₁ + 1`. -/
theorem pi_norm_accelBeta_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (ht : 0 ≤ t) :
    ‖WithLp.ofLp (accelBeta X y α t)‖ ≤ 3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1 :=
  (EuclideanSpace.pi_norm_le_norm (accelBeta X y α t)).trans
    ((EuclideanSpace.norm_le_l1Norm (accelBeta X y α t)).trans
      (l1Norm_accelBeta_le hgp y hα_pos hα_lt ht))

/-- Uniform Euclidean norm bound on `accelBeta X y α t` for `0 < α < alphaBound X y` and `t ≥ 0`. -/
theorem norm_accelBeta_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (ht : 0 ≤ t) :
    ‖accelBeta X y α t‖ ≤ 3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1 :=
  (EuclideanSpace.norm_le_l1Norm (accelBeta X y α t)).trans
    (l1Norm_accelBeta_le hgp y hα_pos hα_lt ht)

/-- Uniform $\ell_1$-norm bound on the unrescaled prediction `dlnBeta X y α s` for
`0 < α < alphaBound X y` and `s ≥ 0`. -/
theorem l1Norm_dlnBeta_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {α s : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < alphaBound X y) (hs : 0 ≤ s) :
    EuclideanSpace.l1Norm (dlnBeta X y α s) ≤ 3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1 := by
  have hα_lt1 : α < 1 := hα_lt.trans_le (alphaBound_le_one X y)
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα_pos hα_lt1)
  have heq : dlnBeta X y α s = accelBeta X y α (s / Real.log (1 / α)) := by
    rw [accelBeta_def, mul_div_cancel₀ _ hlog.ne']
  rw [heq]
  exact l1Norm_accelBeta_le hgp y hα_pos hα_lt (div_nonneg hs hlog.le)

end Papers.arxiv_2304_00488
