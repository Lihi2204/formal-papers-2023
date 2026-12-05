module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Core Definitions and Parameter Algebra for Stochastic Conjugate Frameworks

Core problem setup, smoothness assumptions, SARAH mini-batch gradient updates, stochastic conjugate
gradient parameters, proximal-momentum steps, optimality criteria, and rate/radius algebraic
identities for Wang and Peng, *Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization* (`arXiv:2310.13251`), from `SCG.tex`.

## Main declarations

* `Papers.arxiv_2310_13251.HasAvgSmoothGrad`: `L`-average smoothness of a finite-sum objective
  with `HasAvgSmoothGrad.hasLipschitzGrad_finiteSumObj`, `HasAvgSmoothGrad.descent_ineq`, and
  `hasAvgSmoothGrad_of_individual`.
* `Papers.arxiv_2310_13251.sarahGradUpdate`: mini-batch SARAH recursive gradient estimator with
  difference rewriting and full-batch exact gradient recovery (`sarahGradUpdate_univ`).
* `Papers.arxiv_2310_13251.betaFR`, `Papers.arxiv_2310_13251.betaAFR`,
  `Papers.arxiv_2310_13251.betaPR`, `Papers.arxiv_2310_13251.betaFRPR`: Fletcher–Reeves,
  adaptive FR, Polak–Ribière, and hybrid FR–PR conjugate parameters (covering both step-1 and
  switching-frequency formulas) with norm-ratio bounds.
* `Papers.arxiv_2310_13251.scgProxStep`, `Papers.arxiv_2310_13251.scgMomentumStep`,
  `Papers.arxiv_2310_13251.scgStochGradMap`: proximal-momentum iterate updates, stochastic
  gradient mapping, zero-regularizer reduction, and exponentially weighted average representation.
* `Papers.arxiv_2310_13251.IsEpsOptimal`, `Papers.arxiv_2310_13251.IsGradientDominant`:
  expected squared gradient-mapping `ε`-optimality and composite `τ₀`-gradient dominance.
* `Papers.arxiv_2310_13251.phiAux`, `Papers.arxiv_2310_13251.dirBoundCoeff`: strong-Wolfe
  auxiliary function `Φ(x) = (1 + x) / (1 - x)` and conjugate search-direction geometric
  coefficients `g(k)` with exact finite sums and uniform upper bounds.
* `Papers.arxiv_2310_13251.scgXi`, `Papers.arxiv_2310_13251.scgC`,
  `Papers.arxiv_2310_13251.scgXi2`, `Papers.arxiv_2310_13251.scgC2`,
  `Papers.arxiv_2310_13251.scgXiSt`, `Papers.arxiv_2310_13251.scgCSt`: convergence rate and
  noise-radius constants for the standard, `c₂ ∈ (0, 1/5)`, and switching variants, with exact
  simplification identities.
* `Papers.arxiv_2310_13251.Thm1ParamCond`, `Papers.arxiv_2310_13251.Thm3ParamCond`: batch-size
  and momentum step-size conditions together with the implied upper bound and quadratic-root
  sufficiency bound (`thm1ParamCond_of_le_sqrt_bound`) on `γ`.

## Source correspondence

Read against `SCG.tex` (Sections 2–5):
* Section 2.1, `\label{v}`: `Papers.arxiv_2310_13251.sarahGradUpdate`.
* Section 2.3, Assumption 1 (`\label{L3}`, line 287):
  `Papers.arxiv_2310_13251.HasAvgSmoothGrad`, `hasAvgSmoothGrad_of_individual`,
  `HasAvgSmoothGrad.hasLipschitzGrad_finiteSumObj`, `HasAvgSmoothGrad.descent_ineq`.
* Section 3, Steps 8–9/20–21, lines 423–435, and
  Section 5.1, `\label{FRPR2}`:
  `Papers.arxiv_2310_13251.betaFR`, `Papers.arxiv_2310_13251.betaAFR`,
  `Papers.arxiv_2310_13251.betaPR`, `Papers.arxiv_2310_13251.betaFRPR`,
  `Papers.arxiv_2310_13251.scgProxStep`, `Papers.arxiv_2310_13251.scgMomentumStep`,
  `Papers.arxiv_2310_13251.scgStochGradMap`,
  `Papers.arxiv_2310_13251.scgMomentumStep_iterate_eq_weighted_sum`.
* Section 4.1, `\label{optimality2}`:
  `TauCeti.gradMapping`, `Papers.arxiv_2310_13251.IsEpsOptimal`.
* Section 4.2, lines 480–490, `\label{Thm_3}` (line 1382), lines 554–581, `\label{C}`:
  `Papers.arxiv_2310_13251.phiAux`, `Papers.arxiv_2310_13251.dirBoundCoeff`,
  `Papers.arxiv_2310_13251.sum_dirBoundCoeff_eq`,
  `Papers.arxiv_2310_13251.sum_dirBoundCoeff_two_eq`, `Papers.arxiv_2310_13251.scgXi`,
  `Papers.arxiv_2310_13251.scgC`, `Papers.arxiv_2310_13251.scgXi2`,
  `Papers.arxiv_2310_13251.scgC2`.
* Section 4.4, line 650, and Appendix C, `\label{Thm1}`:
  `Papers.arxiv_2310_13251.IsGradientDominant`, `Papers.arxiv_2310_13251.Thm1ParamCond`,
  `Papers.arxiv_2310_13251.Thm1ParamCond.gamma_le`,
  `Papers.arxiv_2310_13251.thm1ParamCond_of_le_sqrt_bound`.
* Section 5.1, and Appendix D, `\label{Thm3}`:
  `Papers.arxiv_2310_13251.scgXiSt`, `Papers.arxiv_2310_13251.scgCSt`,
  `Papers.arxiv_2310_13251.Thm3ParamCond`.

## Source notes

All definitions follow `SCG.tex` verbatim.
In `scgXiSt_mul_gap_coeff`, the gap multiplier matches Appendix D (line 1486) and line 825,
while `SwitchingVariant.lean` also proves the literal Theorem 3 display (line 800) via the
firm-nonexpansiveness sharpening in `InnerDescent.lean`; `scgStochGradMap_zero_regularizer` records
the exact sign `-d` of the stochastic gradient mapping at `φ = 0` (which agrees with `v` when
`d = -v`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators NNReal InnerProductSpace

namespace Papers.arxiv_2310_13251

private lemma one_add_ne_zero {x : ℝ} (h : x ≠ -1) : 1 + x ≠ 0 := fun h0 ↦ h (by linarith)

/-! ### Average smoothness (`Assumption 1`) -/

section AvgSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- `L`-average smoothness (`0 < L`) of `n` differentiable components `f i` with gradient fields
`g i`: `(n : ℝ)⁻¹ * ∑ i, ‖g i x - g i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2`. -/
def HasAvgSmoothGrad (L : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H) : Prop :=
  0 < L ∧ (∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
    ∀ x y, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.HasAvgSmoothGrad`. -/
theorem hasAvgSmoothGrad_def (L : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H) :
    HasAvgSmoothGrad L f g =
      (0 < L ∧ (∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        ∀ x y, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.HasAvgSmoothGrad`. -/
@[simp, grind =]
theorem hasAvgSmoothGrad_iff {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} :
    HasAvgSmoothGrad L f g ↔
      0 < L ∧ (∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
        ∀ x y, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

namespace HasAvgSmoothGrad
/-- The average smoothness constant `L` is strictly positive. -/
theorem pos {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) : 0 < L := h.1
/-- The average smoothness constant `L` is nonnegative. -/
theorem nonneg {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) : 0 ≤ L := h.1.le
/-- Each component `f i` has Fréchet derivative `innerSL ℝ (g i x)` at `x`. -/
theorem hasFDerivAt {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (i : Fin n) (x : H) :
    HasFDerivAt (f i) (innerSL ℝ (g i x)) x := h.2.1 i x
/-- Mean squared gradient-difference Lipschitz bound. -/
theorem avg_lipschitz_sq {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (x y : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := h.2.2 x y
/-- Monotonicity of `HasAvgSmoothGrad` in the smoothness constant `L ≤ L'`. -/
theorem mono {L L' : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (hLL' : L ≤ L') : HasAvgSmoothGrad L' f g := by
  refine ⟨h.pos.trans_le hLL', h.hasFDerivAt, fun x y ↦ ?_⟩
  have hsq : L ^ 2 ≤ L' ^ 2 := by nlinarith [h.nonneg]
  exact (h.avg_lipschitz_sq x y).trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

/-- For `0 < n`, `L`-average smoothness implies `L`-Lipschitz smoothness of
`TauCeti.finiteSumObj f` with gradient `TauCeti.finiteSumGrad g`. -/
theorem hasLipschitzGrad_finiteSumObj {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (hn : 0 < n) :
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h.hasFDerivAt i x
    refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
    ext v; simp [TauCeti.finiteSumGrad_def]
  · rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
    have hsq : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g i x - g i y)‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
      have htri : ‖∑ i : Fin n, (g i x - g i y)‖ ^ 2 ≤ (∑ i : Fin n, ‖g i x - g i y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have hcs : (∑ i : Fin n, ‖g i x - g i y‖) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖g i x - g i y‖))
      calc (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, (g i x - g i y)‖ ^ 2
          ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (htri.trans hcs) (sq_nonneg _)
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := h.avg_lipschitz_sq x y
        _ = (L * ‖x - y‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg h.nonneg (norm_nonneg _))

/-- Quadratic descent inequality for the finite-sum objective under `L`-average smoothness. -/
theorem descent_ineq {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (x y : H) :
    TauCeti.finiteSumObj f y ≤
      TauCeti.finiteSumObj f x + ⟪TauCeti.finiteSumGrad g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hobj : ∀ z : H, TauCeti.finiteSumObj f z = 0 := fun z ↦ by simp [TauCeti.finiteSumObj_def]
    have hgrad : TauCeti.finiteSumGrad g x = 0 := by simp [TauCeti.finiteSumGrad_def]
    rw [hobj y, hobj x, hgrad, inner_zero_left, add_zero, zero_add]
    exact mul_nonneg (div_nonneg h.nonneg (by norm_num)) (sq_nonneg _)
  · exact (h.hasLipschitzGrad_finiteSumObj hn).apply_le_add_inner_add_div_norm_sq x y
end HasAvgSmoothGrad

/-- Individual `Li`-Lipschitz gradient smoothness with `(n : ℝ)⁻¹ * ∑ i, (Li i) ^ 2 ≤ L ^ 2` and
`0 < L` implies `HasAvgSmoothGrad L f g`. -/
theorem hasAvgSmoothGrad_of_individual {L : ℝ} {Li : Fin n → ℝ} {f : Fin n → H → ℝ}
    {g : Fin n → H → H} (hL : 0 < L) (hLi : ∀ i, TauCeti.HasLipschitzGrad (Li i) (f i) (g i))
    (havg : (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2 ≤ L ^ 2) : HasAvgSmoothGrad L f g := by
  refine ⟨hL, fun i x ↦ (hLi i).hasFDerivAt x, fun x y ↦ ?_⟩
  have hcomp : ∀ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ (Li i) ^ 2 * ‖x - y‖ ^ 2 := fun i ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((hLi i).lipschitz x y) 2
  have hsum : ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ (∑ i : Fin n, (Li i) ^ 2) * ‖x - y‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (Finset.sum_mul _ _ _).symm
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, (Li i) ^ 2) * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2) * ‖x - y‖ ^ 2 := by ring
    _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right havg (sq_nonneg _)
/-- Uniform `L`-Lipschitz gradient smoothness of all components (`0 < L`) implies `L`-average
smoothness. -/
theorem hasAvgSmoothGrad_of_uniform {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (hL : 0 < L)
    (hLi : ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)) : HasAvgSmoothGrad L f g := by
  refine hasAvgSmoothGrad_of_individual hL hLi ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sq_nonneg L]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]

end AvgSmooth

/-! ### SARAH mini-batch gradient update -/

section SarahUpdate

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}

/-- Mini-batch SARAH recursive gradient update
`miniBatchAvg (g · wCurr) B - miniBatchAvg (g · wPrev) B + vPrev`. -/
def sarahGradUpdate (g : Fin n → H → H) (B : Finset (Fin n)) (wPrev wCurr vPrev : H) : H :=
  ProbabilityTheory.miniBatchAvg (fun i ↦ g i wCurr) B -
    ProbabilityTheory.miniBatchAvg (fun i ↦ g i wPrev) B + vPrev
/-- Defining formula for `Papers.arxiv_2310_13251.sarahGradUpdate`. -/
theorem sarahGradUpdate_def (g : Fin n → H → H) (B : Finset (Fin n)) (wPrev wCurr vPrev : H) :
    sarahGradUpdate g B wPrev wCurr vPrev =
      ProbabilityTheory.miniBatchAvg (fun i ↦ g i wCurr) B -
        ProbabilityTheory.miniBatchAvg (fun i ↦ g i wPrev) B + vPrev := rfl
/-- Rewriting `sarahGradUpdate` using the mini-batch average of gradient differences. -/
theorem sarahGradUpdate_eq_sub_add (g : Fin n → H → H) (B : Finset (Fin n))
    (wPrev wCurr vPrev : H) :
    sarahGradUpdate g B wPrev wCurr vPrev =
      ProbabilityTheory.miniBatchAvg (fun i ↦ g i wCurr - g i wPrev) B + vPrev := by
  rw [sarahGradUpdate_def, ProbabilityTheory.miniBatchAvg_sub]
/-- Increment identity `sarahGradUpdate g B wPrev wCurr vPrev - vPrev`. -/
theorem sarahGradUpdate_sub_self (g : Fin n → H → H) (B : Finset (Fin n))
    (wPrev wCurr vPrev : H) :
    sarahGradUpdate g B wPrev wCurr vPrev - vPrev =
      ProbabilityTheory.miniBatchAvg (fun i ↦ g i wCurr - g i wPrev) B := by
  rw [sarahGradUpdate_eq_sub_add, add_sub_cancel_right]
/-- Over an empty mini-batch `∅`, `sarahGradUpdate` leaves `vPrev` unchanged. -/
@[simp, grind =] theorem sarahGradUpdate_empty (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    sarahGradUpdate g ∅ wPrev wCurr vPrev = vPrev := by simp [sarahGradUpdate_def]
/-- When `wCurr = wPrev`, `sarahGradUpdate` leaves `vPrev` unchanged. -/
@[simp, grind =] theorem sarahGradUpdate_same (g : Fin n → H → H) (B : Finset (Fin n))
    (w vPrev : H) : sarahGradUpdate g B w w vPrev = vPrev := by simp [sarahGradUpdate_def]
/-- Full-batch `sarahGradUpdate` expansion in terms of `TauCeti.finiteSumGrad`. -/
theorem sarahGradUpdate_univ_eq (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    sarahGradUpdate g Finset.univ wPrev wCurr vPrev =
      TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev + vPrev := by
  simp only [sarahGradUpdate_def, ProbabilityTheory.miniBatchAvg_def, TauCeti.finiteSumGrad_def,
    Finset.card_univ, Fintype.card_fin]
/-- Full-batch `sarahGradUpdate` initialized at `vPrev = TauCeti.finiteSumGrad g wPrev` recovers
`TauCeti.finiteSumGrad g wCurr`. -/
@[simp, grind =] theorem sarahGradUpdate_univ (g : Fin n → H → H) (wPrev wCurr : H) :
    sarahGradUpdate g Finset.univ wPrev wCurr (TauCeti.finiteSumGrad g wPrev) =
      TauCeti.finiteSumGrad g wCurr := by rw [sarahGradUpdate_univ_eq, sub_add_cancel]

end SarahUpdate

/-! ### Conjugate gradient parameters (`FR`, `AFR`, `PR`, `FRPR`, and switching variants) -/

section ConjugateParams

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Fletcher–Reeves conjugate parameter `‖vCurr‖ ^ 2 / ‖vPrev‖ ^ 2` (unit-lag and switching). -/
def betaFR (vPrev vCurr : H) : ℝ := ‖vCurr‖ ^ 2 / ‖vPrev‖ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.betaFR`. -/
theorem betaFR_def (vPrev vCurr : H) : betaFR vPrev vCurr = ‖vCurr‖ ^ 2 / ‖vPrev‖ ^ 2 := rfl
/-- `betaFR` is always nonnegative. -/
theorem betaFR_nonneg (vPrev vCurr : H) : 0 ≤ betaFR vPrev vCurr := by rw [betaFR_def]; positivity
/-- When `vPrev = 0`, `betaFR 0 vCurr = 0`. -/
@[simp, grind =] theorem betaFR_zero_left (vCurr : H) : betaFR (0 : H) vCurr = 0 := by
  simp [betaFR_def]
/-- When `vCurr = 0`, `betaFR vPrev 0 = 0`. -/
@[simp, grind =] theorem betaFR_zero_right (vPrev : H) : betaFR vPrev (0 : H) = 0 := by
  simp [betaFR_def]

/-- Adaptive Fletcher–Reeves parameter `min betaO (rho * betaFR vPrev vCurr)`. -/
def betaAFR (betaO rho : ℝ) (vPrev vCurr : H) : ℝ := min betaO (rho * betaFR vPrev vCurr)
/-- Defining formula for `Papers.arxiv_2310_13251.betaAFR`. -/
theorem betaAFR_def (betaO rho : ℝ) (vPrev vCurr : H) :
    betaAFR betaO rho vPrev vCurr = min betaO (rho * betaFR vPrev vCurr) := rfl
/-- `betaAFR` is nonnegative when `0 ≤ betaO` and `0 ≤ rho`. -/
theorem betaAFR_nonneg {betaO rho : ℝ} (hβ : 0 ≤ betaO) (hρ : 0 ≤ rho) (vPrev vCurr : H) :
    0 ≤ betaAFR betaO rho vPrev vCurr := le_min hβ (mul_nonneg hρ (betaFR_nonneg vPrev vCurr))
/-- `betaAFR` is bounded above by `betaO`. -/
theorem betaAFR_le_betaO (betaO rho : ℝ) (vPrev vCurr : H) :
    betaAFR betaO rho vPrev vCurr ≤ betaO := min_le_left _ _
/-- When `rho ≤ 1`, `betaAFR betaO rho vPrev vCurr ≤ betaFR vPrev vCurr`. -/
theorem betaAFR_le_betaFR {betaO rho : ℝ} (hρ : rho ≤ 1) (vPrev vCurr : H) :
    betaAFR betaO rho vPrev vCurr ≤ betaFR vPrev vCurr :=
  (min_le_right _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hρ (betaFR_nonneg vPrev vCurr))
/-- When `0 ≤ betaO`, `0 ≤ rho`, and `rho ≤ 1`, `|betaAFR betaO rho vPrev vCurr| ≤ betaFR`. -/
theorem abs_betaAFR_le_betaFR {betaO rho : ℝ} (hβ : 0 ≤ betaO) (hρ0 : 0 ≤ rho) (hρ1 : rho ≤ 1)
    (vPrev vCurr : H) : |betaAFR betaO rho vPrev vCurr| ≤ betaFR vPrev vCurr := by
  rw [abs_of_nonneg (betaAFR_nonneg hβ hρ0 vPrev vCurr)]; exact betaAFR_le_betaFR hρ1 vPrev vCurr
/-- Monotonicity of `betaAFR` in `betaO`. -/
theorem betaAFR_mono_betaO {betaO₁ betaO₂ rho : ℝ} (h : betaO₁ ≤ betaO₂) (vPrev vCurr : H) :
    betaAFR betaO₁ rho vPrev vCurr ≤ betaAFR betaO₂ rho vPrev vCurr := min_le_min_right _ h
/-- Monotonicity of `betaAFR` in `rho`. -/
theorem betaAFR_mono_rho {betaO rho₁ rho₂ : ℝ} (h : rho₁ ≤ rho₂) (vPrev vCurr : H) :
    betaAFR betaO rho₁ vPrev vCurr ≤ betaAFR betaO rho₂ vPrev vCurr :=
  min_le_min_left _ (mul_le_mul_of_nonneg_right h (betaFR_nonneg vPrev vCurr))

end Seminormed

/-- When `v ≠ 0` in a normed additive commutative group, `betaFR v v = 1`. -/
@[simp, grind =] theorem betaFR_self_of_ne_zero {H : Type*} [NormedAddCommGroup H] {v : H}
    (hv : v ≠ 0) : betaFR v v = 1 := by
  rw [betaFR_def, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))]

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polak–Ribière conjugate parameter `⟪vCurr, vCurr - vPrev⟫_ℝ / ‖vPrev‖ ^ 2`. -/
def betaPR (vPrev vCurr : H) : ℝ := ⟪vCurr, vCurr - vPrev⟫_ℝ / ‖vPrev‖ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.betaPR`. -/
theorem betaPR_def (vPrev vCurr : H) :
    betaPR vPrev vCurr = ⟪vCurr, vCurr - vPrev⟫_ℝ / ‖vPrev‖ ^ 2 := rfl
/-- When `vPrev = 0`, `betaPR 0 vCurr = 0`. -/
@[simp, grind =] theorem betaPR_zero_left (vCurr : H) : betaPR (0 : H) vCurr = 0 := by
  simp [betaPR_def]
/-- When `vCurr = 0`, `betaPR vPrev 0 = 0`. -/
@[simp, grind =] theorem betaPR_zero_right (vPrev : H) : betaPR vPrev (0 : H) = 0 := by
  simp [betaPR_def]
/-- For equal vectors `vPrev = vCurr`, `betaPR v v = 0`. -/
@[simp, grind =] theorem betaPR_self (v : H) : betaPR v v = 0 := by simp [betaPR_def]

/-- Hybrid FR–PR conjugate parameter clamping `betaPR` to `[-betaFR, betaFR]`. -/
def betaFRPR (vPrev vCurr : H) : ℝ :=
  if betaPR vPrev vCurr < -betaFR vPrev vCurr then -betaFR vPrev vCurr
  else if |betaPR vPrev vCurr| ≤ betaFR vPrev vCurr then betaPR vPrev vCurr
  else betaFR vPrev vCurr
/-- Defining formula for `Papers.arxiv_2310_13251.betaFRPR`. -/
theorem betaFRPR_def (vPrev vCurr : H) :
    betaFRPR vPrev vCurr =
      if betaPR vPrev vCurr < -betaFR vPrev vCurr then -betaFR vPrev vCurr
      else if |betaPR vPrev vCurr| ≤ betaFR vPrev vCurr then betaPR vPrev vCurr
      else betaFR vPrev vCurr := rfl
/-- When `|betaPR vPrev vCurr| ≤ betaFR vPrev vCurr`, `betaFRPR` agrees with `betaPR`. -/
theorem betaFRPR_eq_betaPR_of_abs_le {vPrev vCurr : H}
    (h : |betaPR vPrev vCurr| ≤ betaFR vPrev vCurr) :
    betaFRPR vPrev vCurr = betaPR vPrev vCurr := by
  have hnot : ¬ betaPR vPrev vCurr < -betaFR vPrev vCurr := by linarith [(abs_le.1 h).1]
  rw [betaFRPR_def, ite_eq_right_iff.2 fun hlt ↦ absurd hlt hnot,
    ite_eq_left_iff.2 fun hn ↦ absurd h hn]
/-- Fundamental FR–PR magnitude bound: `|betaFRPR vPrev vCurr| ≤ betaFR vPrev vCurr`. -/
theorem abs_betaFRPR_le_betaFR (vPrev vCurr : H) :
    |betaFRPR vPrev vCurr| ≤ betaFR vPrev vCurr := by
  have hfr : 0 ≤ betaFR vPrev vCurr := betaFR_nonneg vPrev vCurr
  rw [betaFRPR_def]; split_ifs
  · rw [abs_neg, abs_of_nonneg hfr]
  · assumption
  · rw [abs_of_nonneg hfr]

end InnerProduct

end ConjugateParams

/-! ### Proximal-momentum step and stochastic gradient mapping -/

section ProxMomentum

/-- Proximal stochastic gradient step `y = prox_{η φ}(w + η • d)`. -/
def scgProxStep {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → EReal) (η : ℝ≥0) (w d : H) : H := TauCeti.proximalMap φ η (w + (η : ℝ) • d)
/-- Defining formula for `Papers.arxiv_2310_13251.scgProxStep`. -/
theorem scgProxStep_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → EReal) (η : ℝ≥0) (w d : H) :
    scgProxStep φ η w d = TauCeti.proximalMap φ η (w + (η : ℝ) • d) := rfl
/-- With zero regularizer `φ = 0`, `scgProxStep` reduces to explicit step `w + η • d`. -/
@[simp, grind =] theorem scgProxStep_zero_regularizer {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (η : ℝ≥0) (w d : H) :
    scgProxStep (0 : H → EReal) η w d = w + (η : ℝ) • d := by
  have hstep : scgProxStep (0 : H → EReal) η w d =
      TauCeti.proxGradStep (fun _ : H ↦ -d) 0 η w := by
    rw [scgProxStep_def, TauCeti.proxGradStep_def, smul_neg, sub_neg_eq_add]
  rw [hstep, TauCeti.proxGradStep_zero_regularizer, smul_neg, sub_neg_eq_add]
/-- When `d = -g w`, `scgProxStep` coincides with `TauCeti.proxGradStep g φ η w`. -/
theorem scgProxStep_neg_eq_proxGradStep {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : H → H) (φ : H → EReal) (η : ℝ≥0) (w : H) :
    scgProxStep φ η w (-g w) = TauCeti.proxGradStep g φ η w := by
  rw [scgProxStep_def, TauCeti.proxGradStep_def, smul_neg, sub_eq_add_neg]

/-- Nesterov momentum combination `(1 - γ) • w + γ • y`. -/
def scgMomentumStep {H : Type*} [AddCommGroup H] [Module ℝ H] (γ : ℝ) (w y : H) : H :=
  (1 - γ) • w + γ • y
/-- Defining formula for `Papers.arxiv_2310_13251.scgMomentumStep`. -/
theorem scgMomentumStep_def {H : Type*} [AddCommGroup H] [Module ℝ H] (γ : ℝ) (w y : H) :
    scgMomentumStep γ w y = (1 - γ) • w + γ • y := rfl
/-- At `γ = 1`, `scgMomentumStep 1 w y = y`. -/
@[simp, grind =] theorem scgMomentumStep_one {H : Type*} [AddCommGroup H] [Module ℝ H]
    (w y : H) : scgMomentumStep 1 w y = y := by simp [scgMomentumStep_def]
/-- At `γ = 0`, `scgMomentumStep 0 w y = w`. -/
@[simp, grind =] theorem scgMomentumStep_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (w y : H) : scgMomentumStep 0 w y = w := by simp [scgMomentumStep_def]
/-- At `y = w`, `scgMomentumStep γ w w = w`. -/
@[simp, grind =] theorem scgMomentumStep_self {H : Type*} [AddCommGroup H] [Module ℝ H]
    (γ : ℝ) (w : H) : scgMomentumStep γ w w = w := by rw [scgMomentumStep_def]; module
/-- Step difference identity `scgMomentumStep γ w y - w = γ • (y - w)`. -/
theorem scgMomentumStep_sub_eq {H : Type*} [AddCommGroup H] [Module ℝ H] (γ : ℝ) (w y : H) :
    scgMomentumStep γ w y - w = γ • (y - w) := by rw [scgMomentumStep_def]; module

/-- Stochastic gradient mapping `H_η(w, d) = η⁻¹ • (w - scgProxStep φ η w d)` (`0` at `η = 0`).
-/
def scgStochGradMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → EReal) (η : ℝ≥0) (w d : H) : H :=
  if η = 0 then 0 else (η : ℝ)⁻¹ • (w - scgProxStep φ η w d)
/-- Defining formula for `Papers.arxiv_2310_13251.scgStochGradMap`. -/
theorem scgStochGradMap_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → EReal) (η : ℝ≥0) (w d : H) :
    scgStochGradMap φ η w d =
      if η = 0 then 0 else (η : ℝ)⁻¹ • (w - scgProxStep φ η w d) := rfl
/-- At `η = 0`, `scgStochGradMap φ 0 w d = 0`. -/
@[simp, grind =] theorem scgStochGradMap_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (φ : H → EReal) (w d : H) : scgStochGradMap φ 0 w d = 0 := by
  simp [scgStochGradMap_def]
/-- For `0 < η`, `scgStochGradMap φ η w d = (η : ℝ)⁻¹ • (w - scgProxStep φ η w d)`. -/
theorem scgStochGradMap_of_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → EReal) {η : ℝ≥0} (hη : 0 < η) (w d : H) :
    scgStochGradMap φ η w d = (η : ℝ)⁻¹ • (w - scgProxStep φ η w d) := by
  rw [scgStochGradMap_def, ite_eq_right_iff.2 fun h0 ↦ absurd h0 hη.ne']
/-- When `d = -g w`, `scgStochGradMap` coincides with `TauCeti.gradMapping g φ η w`. -/
theorem scgStochGradMap_neg_eq_gradMapping {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : H → H) (φ : H → EReal) (η : ℝ≥0) (w : H) :
    scgStochGradMap φ η w (-g w) = TauCeti.gradMapping g φ η w := by
  rw [scgStochGradMap_def, TauCeti.gradMapping_def, scgProxStep_neg_eq_proxGradStep]
/-- For `0 < η` and zero regularizer `φ = 0`, `scgStochGradMap 0 η w d = -d`. -/
theorem scgStochGradMap_zero_regularizer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {η : ℝ≥0} (hη : 0 < η) (w d : H) : scgStochGradMap (0 : H → EReal) η w d = -d := by
  rw [scgStochGradMap_of_pos 0 hη w d, scgProxStep_zero_regularizer, sub_add_cancel_left,
    smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hη).ne']

/-- Combined step-size rewrite for `0 < η`:
`scgMomentumStep γ w (scgProxStep φ η w d) = w - ((η : ℝ) * γ) • scgStochGradMap φ η w d`. -/
theorem scgMomentumStep_eq_sub_smul_stochGradMap {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (φ : H → EReal) {η : ℝ≥0} (hη : 0 < η) (γ : ℝ) (w d : H) :
    scgMomentumStep γ w (scgProxStep φ η w d) =
      w - ((η : ℝ) * γ) • scgStochGradMap φ η w d := by
  rw [scgStochGradMap_of_pos φ hη w d, mul_comm, ← smul_smul,
    smul_inv_smul₀ (NNReal.coe_pos.2 hη).ne', scgMomentumStep_def]; module

/-- Exponentially weighted average representation of a momentum sequence: if
`w (k + 1) = scgMomentumStep γ (w k) (y k)` for all `k`, then
`w k = (1 - γ) ^ k • w 0 + γ • ∑ j ∈ Finset.range k, (1 - γ) ^ j • y (k - (j + 1))`. -/
theorem scgMomentumStep_iterate_eq_weighted_sum {H : Type*} [AddCommGroup H] [Module ℝ H]
    (γ : ℝ) (w y : ℕ → H) (hw : ∀ k, w (k + 1) = scgMomentumStep γ (w k) (y k)) (k : ℕ) :
    w k = (1 - γ) ^ k • w 0 + γ • ∑ j ∈ Finset.range k, (1 - γ) ^ j • y (k - (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hw k, scgMomentumStep_def, ih, smul_add, smul_smul, ← pow_succ', smul_comm (1 - γ) γ,
      Finset.smul_sum]
    have hshift : ∑ j ∈ Finset.range (k + 1), (1 - γ) ^ j • y (k + 1 - (j + 1)) =
        y k + ∑ j ∈ Finset.range k, (1 - γ) ^ (j + 1) • y (k - (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul, Nat.add_sub_cancel, add_comm]
      refine congrArg (y k + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      congr 2; omega
    have hpow : ∑ j ∈ Finset.range k, (1 - γ) • ((1 - γ) ^ j • y (k - (j + 1))) =
        ∑ j ∈ Finset.range k, (1 - γ) ^ (j + 1) • y (k - (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, pow_succ']
    rw [hshift, smul_add, hpow]; abel

end ProxMomentum

/-! ### Optimality and gradient dominance conditions -/

section Optimality

/-- `ε`-stationarity in expectation: `0 < ε` and
`∫ ω, ‖TauCeti.gradMapping g φ η (w ω)‖ ^ 2 ∂μ ≤ ε`. -/
def IsEpsOptimal {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : H → H) (φ : H → EReal) (η : ℝ≥0) (w : Ω → H) (ε : ℝ) : Prop :=
  0 < ε ∧ ∫ ω, ‖TauCeti.gradMapping g φ η (w ω)‖ ^ 2 ∂μ ≤ ε
/-- Defining formula for `Papers.arxiv_2310_13251.IsEpsOptimal`. -/
theorem isEpsOptimal_def {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : H → H) (φ : H → EReal) (η : ℝ≥0) (w : Ω → H) (ε : ℝ) :
    IsEpsOptimal μ g φ η w ε =
      (0 < ε ∧ ∫ ω, ‖TauCeti.gradMapping g φ η (w ω)‖ ^ 2 ∂μ ≤ ε) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.IsEpsOptimal`. -/
@[simp, grind =]
theorem isEpsOptimal_iff {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {g : H → H} {φ : H → EReal} {η : ℝ≥0} {w : Ω → H} {ε : ℝ} :
    IsEpsOptimal μ g φ η w ε ↔
      0 < ε ∧ ∫ ω, ‖TauCeti.gradMapping g φ η (w ω)‖ ^ 2 ∂μ ≤ ε := Iff.rfl

namespace IsEpsOptimal
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℝ H] {g : H → H} {φ : H → EReal} {η : ℝ≥0} {w : Ω → H}
/-- The target accuracy `ε` is strictly positive. -/
theorem pos {ε : ℝ} (h : IsEpsOptimal μ g φ η w ε) : 0 < ε := h.1
/-- Expected squared norm of the gradient mapping is bounded by `ε`. -/
theorem integral_le {ε : ℝ} (h : IsEpsOptimal μ g φ η w ε) :
    ∫ ω, ‖TauCeti.gradMapping g φ η (w ω)‖ ^ 2 ∂μ ≤ ε := h.2
/-- Monotonicity of `IsEpsOptimal` in the accuracy `ε ≤ ε'`. -/
theorem mono {ε ε' : ℝ} (h : IsEpsOptimal μ g φ η w ε) (hε : ε ≤ ε') :
    IsEpsOptimal μ g φ η w ε' := ⟨h.pos.trans_le hε, h.integral_le.trans hε⟩
end IsEpsOptimal

/-- For `φ = 0` and `0 < η`, `IsEpsOptimal` reduces to `∫ ω, ‖g (w ω)‖ ^ 2 ∂μ ≤ ε`. -/
theorem isEpsOptimal_zero_regularizer_iff {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : H → H} {η : ℝ≥0} (hη : 0 < η)
    {w : Ω → H} {ε : ℝ} :
    IsEpsOptimal μ g 0 η w ε ↔ 0 < ε ∧ ∫ ω, ‖g (w ω)‖ ^ 2 ∂μ ≤ ε := by
  simp only [isEpsOptimal_iff, TauCeti.gradMapping_zero_regularizer g hη]

/-- Composite `τ₀`-gradient dominance around `wStar`: `0 < τ₀`, `φ wStar ≠ ⊤`, and
`compositeObj f φ w - compositeObj f φ wStar ≤ (τ₀ / 2) * ‖gradMapping g φ η w‖ ^ 2` for every
`w` with `φ w ≠ ⊤` and every `0 < η`. -/
def IsGradientDominant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (g : H → H) (φ : H → EReal) (τ₀ : ℝ) (wStar : H) : Prop :=
  0 < τ₀ ∧ φ wStar ≠ ⊤ ∧ ∀ w : H, φ w ≠ ⊤ → ∀ η : ℝ≥0, 0 < η →
    TauCeti.compositeObj f φ w - TauCeti.compositeObj f φ wStar ≤
      (τ₀ / 2) * ‖TauCeti.gradMapping g φ η w‖ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.IsGradientDominant`. -/
theorem isGradientDominant_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (g : H → H) (φ : H → EReal) (τ₀ : ℝ) (wStar : H) :
    IsGradientDominant f g φ τ₀ wStar =
      (0 < τ₀ ∧ φ wStar ≠ ⊤ ∧ ∀ w : H, φ w ≠ ⊤ → ∀ η : ℝ≥0, 0 < η →
        TauCeti.compositeObj f φ w - TauCeti.compositeObj f φ wStar ≤
          (τ₀ / 2) * ‖TauCeti.gradMapping g φ η w‖ ^ 2) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.IsGradientDominant`. -/
@[simp, grind =]
theorem isGradientDominant_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ} {g : H → H} {φ : H → EReal} {τ₀ : ℝ} {wStar : H} :
    IsGradientDominant f g φ τ₀ wStar ↔
      0 < τ₀ ∧ φ wStar ≠ ⊤ ∧ ∀ w : H, φ w ≠ ⊤ → ∀ η : ℝ≥0, 0 < η →
        TauCeti.compositeObj f φ w - TauCeti.compositeObj f φ wStar ≤
          (τ₀ / 2) * ‖TauCeti.gradMapping g φ η w‖ ^ 2 := Iff.rfl

namespace IsGradientDominant
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : H → ℝ} {g : H → H} {φ : H → EReal} {τ₀ : ℝ} {wStar : H}
/-- The gradient dominance constant `τ₀` is strictly positive. -/
theorem pos (h : IsGradientDominant f g φ τ₀ wStar) : 0 < τ₀ := h.1
/-- The minimizer `wStar` lies in the effective domain `{x | φ x ≠ ⊤}`. -/
theorem wStar_ne_top (h : IsGradientDominant f g φ τ₀ wStar) : φ wStar ≠ ⊤ := h.2.1
/-- Pointwise gradient dominance inequality on the effective domain `φ w ≠ ⊤` for `0 < η`. -/
theorem le (h : IsGradientDominant f g φ τ₀ wStar) {w : H} (hw : φ w ≠ ⊤)
    {η : ℝ≥0} (hη : 0 < η) :
    TauCeti.compositeObj f φ w - TauCeti.compositeObj f φ wStar ≤
      (τ₀ / 2) * ‖TauCeti.gradMapping g φ η w‖ ^ 2 := h.2.2 w hw η hη
/-- Monotonicity of `IsGradientDominant` in the dominance constant `τ₀ ≤ τ₀'`. -/
theorem mono (h : IsGradientDominant f g φ τ₀ wStar) {τ₀' : ℝ} (hτ : τ₀ ≤ τ₀') :
    IsGradientDominant f g φ τ₀' wStar :=
  ⟨h.pos.trans_le hτ, h.wStar_ne_top, fun w hw η hη ↦
    (h.le hw hη).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
end IsGradientDominant

/-- A `μ`-Polyak–Łojasiewicz smooth objective (`φ = 0`) is `(1 / μ)`-gradient dominant. -/
theorem isGradientDominant_of_isPolyakLojasiewicz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {f : H → ℝ} {g : H → H} {wStar : H}
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f wStar) f g) :
    IsGradientDominant f g 0 (1 / μ) wStar := by
  have hμ : 0 < μ := hpl.pos
  refine ⟨div_pos one_pos hμ, by simp, fun w _ η hη ↦ ?_⟩
  simp only [TauCeti.compositeObj_zero_right, TauCeti.gradMapping_zero_regularizer g hη]
  have hdiv := div_le_div_of_nonneg_right (hpl.two_mul_sub_le_norm_sq w) (by positivity : 0 ≤ 2 * μ)
  calc f w - f wStar = 2 * μ * (f w - f wStar) / (2 * μ) := by field_simp [hμ.ne']
    _ ≤ ‖g w‖ ^ 2 / (2 * μ) := hdiv
    _ = (1 / μ / 2) * ‖g w‖ ^ 2 := by ring

end Optimality

/-! ### Auxiliary functions, direction-bound coefficients, and rate/radius parameters -/

section AuxiliaryAndCoefficients

/-- Strong-Wolfe auxiliary function `Φ(x) = (1 + x) / (1 - x)`. -/
def phiAux (x : ℝ) : ℝ := (1 + x) / (1 - x)
/-- Defining formula for `Papers.arxiv_2310_13251.phiAux`. -/
theorem phiAux_def (x : ℝ) : phiAux x = (1 + x) / (1 - x) := rfl
/-- At `x = 0`, `phiAux 0 = 1`. -/
@[simp, grind =] theorem phiAux_zero : phiAux 0 = 1 := by simp [phiAux_def]
/-- `phiAux x > 0` on `(-1, 1)`. -/
theorem phiAux_pos {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) : 0 < phiAux x := by
  rw [phiAux_def]; exact div_pos (by linarith) (by linarith)
/-- `1 < phiAux x` on `(0, 1)`. -/
theorem one_lt_phiAux {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 1 < phiAux x := by
  rw [phiAux_def, lt_div_iff₀ (by linarith)]; linarith
/-- `phiAux` is strictly monotone on `(-∞, 1)`. -/
theorem phiAux_strictMonoOn : StrictMonoOn phiAux (Set.Iio 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Iio] at hx hy
  rw [phiAux_def, phiAux_def, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- For `c₂ < 1 / 5`, `phiAux c₂ < 2`. -/
theorem phiAux_lt_two_of_lt_fifth {c₂ : ℝ} (hc : c₂ < 1 / 5) : phiAux c₂ < 2 := by
  rw [phiAux_def, div_lt_iff₀ (by linarith)]; linarith
/-- For `c₂ ≤ 1 / 3`, `phiAux c₂ ≤ 2`. -/
theorem phiAux_le_two_of_le_third {c₂ : ℝ} (hc : c₂ ≤ 1 / 3) : phiAux c₂ ≤ 2 := by
  rw [phiAux_def, div_le_iff₀ (by linarith)]; linarith

/-- Search-direction geometric bound coefficient
`g(k) = (α / (1 - βHat)) * βHat ^ k - ((α - 1 + βHat) / (1 - βHat)) * βHat ^ (2 * k)`. -/
def dirBoundCoeff (α βHat : ℝ) (k : ℕ) : ℝ :=
  (α / (1 - βHat)) * βHat ^ k - ((α - 1 + βHat) / (1 - βHat)) * βHat ^ (2 * k)
/-- Defining formula for `Papers.arxiv_2310_13251.dirBoundCoeff`. -/
theorem dirBoundCoeff_def (α βHat : ℝ) (k : ℕ) :
    dirBoundCoeff α βHat k =
      (α / (1 - βHat)) * βHat ^ k - ((α - 1 + βHat) / (1 - βHat)) * βHat ^ (2 * k) := rfl
/-- At `k = 0`, `dirBoundCoeff α βHat 0 = 1` whenever `βHat ≠ 1`. -/
theorem dirBoundCoeff_zero (α : ℝ) {βHat : ℝ} (hβ : βHat ≠ 1) :
    dirBoundCoeff α βHat 0 = 1 := by
  have h1 : 1 - βHat ≠ 0 := sub_ne_zero.2 hβ.symm
  simp only [dirBoundCoeff_def, mul_zero, pow_zero, mul_one]; field_simp; ring
/-- At `βHat = 0` and `k = 0`, `dirBoundCoeff α 0 0 = 1`. -/
@[simp, grind =] theorem dirBoundCoeff_zero_zero (α : ℝ) : dirBoundCoeff α 0 0 = 1 :=
  dirBoundCoeff_zero α zero_ne_one
/-- At `βHat = 0` and `k + 1`, `dirBoundCoeff α 0 (k + 1) = 0`. -/
@[simp, grind =] theorem dirBoundCoeff_zero_succ (α : ℝ) (k : ℕ) :
    dirBoundCoeff α 0 (k + 1) = 0 := by
  rw [dirBoundCoeff_def, zero_pow (Nat.succ_ne_zero k),
    zero_pow (Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero k)), mul_zero, mul_zero, sub_zero]
/-- Geometric-sum representation of `dirBoundCoeff` for `βHat ≠ 1`. -/
theorem dirBoundCoeff_eq_geom_sum (α : ℝ) {βHat : ℝ} (hβ : βHat ≠ 1) (k : ℕ) :
    dirBoundCoeff α βHat k =
      α * βHat ^ k * (∑ j ∈ Finset.range k, βHat ^ j) + βHat ^ (2 * k) := by
  rw [geom_sum_eq hβ k, dirBoundCoeff_def,
    show βHat ^ (2 * k) = βHat ^ k * βHat ^ k by rw [← pow_add, two_mul]]
  field_simp [sub_ne_zero.2 hβ.symm, sub_ne_zero.2 hβ]; ring
/-- Nonnegativity of `dirBoundCoeff α βHat k` when `0 ≤ α`, `0 ≤ βHat`, and `βHat < 1`. -/
theorem dirBoundCoeff_nonneg {α βHat : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (k : ℕ) :
    0 ≤ dirBoundCoeff α βHat k := by
  rw [dirBoundCoeff_eq_geom_sum α hβ1.ne k]
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, βHat ^ j := Finset.sum_nonneg fun j _ ↦ pow_nonneg hβ0 j
  positivity
/-- Exact closed-form partial sum of `dirBoundCoeff α βHat k` over `k ∈ Finset.range m`
for `βHat ≠ 1` and `βHat ≠ -1`. -/
theorem sum_dirBoundCoeff_eq (α : ℝ) {βHat : ℝ} (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) (m : ℕ) :
    ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k =
      (((α - 1) * βHat + 1 - (α - 1 + βHat) * βHat ^ m) * (1 - βHat ^ m)) /
        ((1 - βHat) ^ 2 * (1 + βHat)) := by
  have hsq1 : βHat ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.1 h).elim hβ1 hβm1
  have hsplit : ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k =
      (α / (1 - βHat)) * (∑ k ∈ Finset.range m, βHat ^ k) -
        ((α - 1 + βHat) / (1 - βHat)) * (∑ k ∈ Finset.range m, (βHat ^ 2) ^ k) := by
    simp only [dirBoundCoeff_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul]
  rw [hsplit, geom_sum_eq hβ1 m, geom_sum_eq hsq1 m,
    show (βHat ^ 2) ^ m = (βHat ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]]
  field_simp [sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1, sub_ne_zero.2 hβ1,
    sub_ne_zero.2 hsq1]; ring
/-- Uniform upper bound
`∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤ α / ((1 - βHat) ^ 2 * (1 + βHat))`
when `0 ≤ βHat < 1` and `1 < α`. -/
theorem sum_dirBoundCoeff_le {α βHat : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (hα : 1 < α)
    (m : ℕ) :
    ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤ α / ((1 - βHat) ^ 2 * (1 + βHat)) := by
  rw [sum_dirBoundCoeff_eq α hβ1.ne (by linarith) m]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (sq_pos_of_pos (sub_pos.2 hβ1)) (by linarith)).le
  have hpow0 : 0 ≤ βHat ^ m := pow_nonneg hβ0 m
  have hpow1 : βHat ^ m ≤ 1 := pow_le_one₀ hβ0 hβ1.le
  have hfac1 : (α - 1) * βHat + 1 - (α - 1 + βHat) * βHat ^ m ≤ α := by
    have hmul1 : (α - 1) * βHat ≤ α - 1 := by
      simpa using mul_le_mul_of_nonneg_left hβ1.le (sub_nonneg.2 hα.le)
    have hmul2 : 0 ≤ (α - 1 + βHat) * βHat ^ m := mul_nonneg (by linarith) hpow0
    linarith
  nlinarith [hα]
/-- Exact partial sum for `α = 2` and `βHat ≠ 1`:
`∑ k ∈ Finset.range m, dirBoundCoeff 2 βHat k = (1 - βHat ^ m) ^ 2 / (1 - βHat) ^ 2`. -/
theorem sum_dirBoundCoeff_two_eq {βHat : ℝ} (hβ1 : βHat ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, dirBoundCoeff 2 βHat k = (1 - βHat ^ m) ^ 2 / (1 - βHat) ^ 2 := by
  by_cases hβm1 : βHat = -1
  · subst hβm1
    have hcoeff : ∀ k : ℕ, dirBoundCoeff 2 (-1) k = (-1 : ℝ) ^ k := fun k ↦ by
      rw [dirBoundCoeff_def]; norm_num
    have hsum_even : ∀ j : ℕ, ∑ k ∈ Finset.range (2 * j), (-1 : ℝ) ^ k = 0 := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; simp [pow_add, pow_mul]
    simp only [hcoeff]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega, hsum_even j, pow_mul]; norm_num
    · have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [Finset.sum_range_succ, hsum_even j, zero_add, hodd]; norm_num
  · rw [sum_dirBoundCoeff_eq 2 hβ1 hβm1 m]
    field_simp [sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1]; ring
/-- Upper bound for `α = 2` and `0 ≤ βHat < 1`:
`∑ k ∈ Finset.range m, dirBoundCoeff 2 βHat k ≤ 1 / (1 - βHat) ^ 2`. -/
theorem sum_dirBoundCoeff_two_le {βHat : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, dirBoundCoeff 2 βHat k ≤ 1 / (1 - βHat) ^ 2 := by
  rw [sum_dirBoundCoeff_two_eq hβ1.ne m]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hpow0 : 0 ≤ βHat ^ m := pow_nonneg hβ0 m
  have hpow1 : βHat ^ m ≤ 1 := pow_le_one₀ hβ0 hβ1.le
  nlinarith

/-- Rate constant `ξ` for Algorithms 1 and 2. -/
def scgXi (m : ℕ) (α βHat η₁ η₂ : ℝ) : ℝ :=
  ((2 + 4 * η₂ ^ 2) * α * βHat ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))
/-- Defining formula for `Papers.arxiv_2310_13251.scgXi`. -/
theorem scgXi_def (m : ℕ) (α βHat η₁ η₂ : ℝ) :
    scgXi m α βHat η₁ η₂ =
      ((2 + 4 * η₂ ^ 2) * α * βHat ^ 2) /
        (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat)) := rfl
/-- Nonnegativity of `scgXi` when `0 ≤ α` and `-1 < βHat`. -/
theorem scgXi_nonneg (m : ℕ) {α βHat : ℝ} (hα : 0 ≤ α) (hβ : -1 < βHat) (η₁ η₂ : ℝ) :
    0 ≤ scgXi m α βHat η₁ η₂ := by
  rw [scgXi_def]; have h1 : 0 < 1 + βHat := by linarith
  positivity
/-- Positivity of `scgXi` when `0 < α`, `0 < βHat < 1`, and `η₁ ≠ 0`. -/
theorem scgXi_pos (m : ℕ) {α βHat η₁ : ℝ} (hα : 0 < α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
    (hη₁ : η₁ ≠ 0) (η₂ : ℝ) : 0 < scgXi m α βHat η₁ η₂ := by
  rw [scgXi_def]; have h1 : 0 < 1 - βHat := sub_pos.2 hβ1; have h2 : 0 < 1 + βHat := by linarith
  positivity
/-- Algebraic simplification of the objective-gap coefficient in `scgXi`. -/
theorem scgXi_mul_gap_coeff (m : ℕ) {α βHat η₁ η₂ γ : ℝ} (hα : α ≠ 0) (hβ0 : βHat ≠ 0)
    (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) (hη₁ : η₁ ≠ 0) (hγ : γ ≠ 0) :
    scgXi m α βHat η₁ η₂ * ((1 - βHat) ^ 2 * (1 + βHat) / (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2)) =
      2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
  rw [scgXi_def]
  field_simp [hα, hβ0, sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1, hη₁, hγ,
    (by positivity : 1 + 2 * η₂ ^ 2 ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
/-- Noise-radius constant `C` for Algorithm 1. -/
def scgC (α βHat τ σ : ℝ) : ℝ :=
  ((1 - βHat) / α * τ + (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2)) * σ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.scgC`. -/
theorem scgC_def (α βHat τ σ : ℝ) :
    scgC α βHat τ σ =
      ((1 - βHat) / α * τ + (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2)) * σ ^ 2 := rfl
/-- Nonnegativity of `scgC` when `0 ≤ α`, `0 ≤ βHat ≤ 1`, and `0 ≤ τ`. -/
theorem scgC_nonneg {α βHat τ : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1) (hτ : 0 ≤ τ)
    (σ : ℝ) : 0 ≤ scgC α βHat τ σ := by
  rw [scgC_def]; have h1 : 0 ≤ 1 - βHat := sub_nonneg.2 hβ1; have h2 : 0 ≤ 1 + βHat := by linarith
  positivity
/-- Positivity of `scgC` when `0 < α`, `0 < βHat < 1`, `0 ≤ τ`, and `σ ≠ 0`. -/
theorem scgC_pos {α βHat τ σ : ℝ} (hα : 0 < α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
    (hτ : 0 ≤ τ) (hσ : σ ≠ 0) : 0 < scgC α βHat τ σ := by
  rw [scgC_def]; have h1 : 0 < 1 - βHat := sub_pos.2 hβ1; have h2 : 0 < 1 + βHat := by linarith
  exact mul_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (sq_pos_of_ne_zero hσ)
/-- Exact product identity `scgXi * scgC` from Appendix C. -/
theorem scgXi_mul_scgC (m : ℕ) {α βHat η₁ η₂ τ σ : ℝ} (hα : α ≠ 0) (hβ0 : βHat ≠ 0)
    (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) :
    scgXi m α βHat η₁ η₂ * scgC α βHat τ σ =
      ((2 + 4 * η₂ ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2)) *
        ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  by_cases hη₁ : η₁ = 0
  · simp [scgXi_def, hη₁]
  · rw [scgXi_def, scgC_def]
    have hsq : 1 - βHat ^ 2 ≠ 0 := fun h ↦
      (sq_eq_one_iff.1 (by linarith : βHat ^ 2 = 1)).elim hβ1 hβm1
    field_simp [hα, hβ0, sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1, hsq, hη₁,
      (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
/-- Specialized rate constant `ξ₂` for `c₂ ∈ (0, 1 / 5)` (lines 579–581). -/
def scgXi2 (m : ℕ) (βHat η₁ η₂ : ℝ) : ℝ :=
  ((2 + 4 * η₂ ^ 2) * βHat ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2)
/-- Defining formula for `Papers.arxiv_2310_13251.scgXi2`. -/
theorem scgXi2_def (m : ℕ) (βHat η₁ η₂ : ℝ) :
    scgXi2 m βHat η₁ η₂ =
      ((2 + 4 * η₂ ^ 2) * βHat ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2) := rfl
/-- Nonnegativity of `scgXi2`. -/
theorem scgXi2_nonneg (m : ℕ) (βHat η₁ η₂ : ℝ) : 0 ≤ scgXi2 m βHat η₁ η₂ := by
  rw [scgXi2_def]; positivity
/-- Positivity of `scgXi2` when `βHat ≠ 0`, `βHat ≠ 1`, and `η₁ ≠ 0`. -/
theorem scgXi2_pos (m : ℕ) {βHat η₁ : ℝ} (hβ0 : βHat ≠ 0) (hβ1 : βHat ≠ 1) (hη₁ : η₁ ≠ 0)
    (η₂ : ℝ) : 0 < scgXi2 m βHat η₁ η₂ := by
  rw [scgXi2_def]; have h1 : 1 - βHat ≠ 0 := sub_ne_zero.2 hβ1.symm; positivity
/-- Algebraic simplification of the objective-gap coefficient in `scgXi2`. -/
theorem scgXi2_mul_gap_coeff (m : ℕ) {βHat η₁ η₂ γ : ℝ} (hβ0 : βHat ≠ 0) (hβ1 : βHat ≠ 1)
    (hη₁ : η₁ ≠ 0) (hγ : γ ≠ 0) :
    scgXi2 m βHat η₁ η₂ * ((1 - βHat) ^ 2 / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2)) =
      2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
  rw [scgXi2_def]
  field_simp [hβ0, sub_ne_zero.2 hβ1.symm, hη₁, hγ, (by positivity : 1 + 2 * η₂ ^ 2 ≠ 0),
    (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
/-- Specialized noise-radius constant `C₂` for `c₂ ∈ (0, 1 / 5)` (lines 579–581). -/
def scgC2 (βHat τ σ : ℝ) : ℝ :=
  ((1 - βHat) / (1 + βHat) * τ + (1 - βHat) ^ 2 / (2 * βHat ^ 2)) * σ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.scgC2`. -/
theorem scgC2_def (βHat τ σ : ℝ) :
    scgC2 βHat τ σ =
      ((1 - βHat) / (1 + βHat) * τ + (1 - βHat) ^ 2 / (2 * βHat ^ 2)) * σ ^ 2 := rfl
/-- Nonnegativity of `scgC2` when `0 ≤ βHat ≤ 1` and `0 ≤ τ`. -/
theorem scgC2_nonneg {βHat τ : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1) (hτ : 0 ≤ τ) (σ : ℝ) :
    0 ≤ scgC2 βHat τ σ := by
  rw [scgC2_def]; have h1 : 0 ≤ 1 - βHat := sub_nonneg.2 hβ1; have h2 : 0 ≤ 1 + βHat := by linarith
  positivity
/-- Positivity of `scgC2` when `0 < βHat < 1`, `0 ≤ τ`, and `σ ≠ 0`. -/
theorem scgC2_pos {βHat τ σ : ℝ} (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hτ : 0 ≤ τ) (hσ : σ ≠ 0) :
    0 < scgC2 βHat τ σ := by
  rw [scgC2_def]; have h1 : 0 < 1 - βHat := sub_pos.2 hβ1; have h2 : 0 < 1 + βHat := by linarith
  exact mul_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (sq_pos_of_ne_zero hσ)
/-- Exact product identity `scgXi2 * scgC2`. -/
theorem scgXi2_mul_scgC2 (m : ℕ) {βHat η₁ η₂ τ σ : ℝ} (hβ0 : βHat ≠ 0) (hβ1 : βHat ≠ 1)
    (hβm1 : βHat ≠ -1) :
    scgXi2 m βHat η₁ η₂ * scgC2 βHat τ σ =
      ((2 + 4 * η₂ ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2)) *
        ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  by_cases hη₁ : η₁ = 0
  · simp [scgXi2_def, hη₁]
  · rw [scgXi2_def, scgC2_def]
    have hsq : 1 - βHat ^ 2 ≠ 0 := fun h ↦
      (sq_eq_one_iff.1 (by linarith : βHat ^ 2 = 1)).elim hβ1 hβm1
    field_simp [hβ0, sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1, hsq, hη₁,
      (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
/-- Rate constant `ξ^{st}` for the switching variant. -/
def scgXiSt (m q : ℕ) (α βHat η₁ η₂ : ℝ) : ℝ :=
  ((2 + 4 * η₂ ^ 2) * α * βHat ^ 2 * (1 - βHat ^ q)) /
    (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))
/-- Defining formula for `Papers.arxiv_2310_13251.scgXiSt`. -/
theorem scgXiSt_def (m q : ℕ) (α βHat η₁ η₂ : ℝ) :
    scgXiSt m q α βHat η₁ η₂ =
      ((2 + 4 * η₂ ^ 2) * α * βHat ^ 2 * (1 - βHat ^ q)) /
        (((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat)) := rfl
/-- Nonnegativity of `scgXiSt` when `0 ≤ α` and `0 ≤ βHat ≤ 1`. -/
theorem scgXiSt_nonneg (m q : ℕ) {α βHat : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1)
    (η₁ η₂ : ℝ) : 0 ≤ scgXiSt m q α βHat η₁ η₂ := by
  rw [scgXiSt_def]; have h1 : 0 ≤ 1 - βHat ^ q := sub_nonneg.2 (pow_le_one₀ hβ0 hβ1)
  have h2 : 0 ≤ 1 + βHat := by linarith
  positivity
/-- Positivity of `scgXiSt` when `0 < q`, `0 < α`, `0 < βHat < 1`, and `η₁ ≠ 0`. -/
theorem scgXiSt_pos (m : ℕ) {q : ℕ} (hq : 0 < q) {α βHat η₁ : ℝ} (hα : 0 < α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hη₁ : η₁ ≠ 0) (η₂ : ℝ) :
    0 < scgXiSt m q α βHat η₁ η₂ := by
  rw [scgXiSt_def]; have h1 : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 hq.ne')
  have h2 : 0 < 1 - βHat := sub_pos.2 hβ1; have h3 : 0 < 1 + βHat := by linarith
  positivity
/-- Comparison `scgXiSt m q α βHat η₁ η₂ ≤ scgXi m α βHat η₁ η₂` for `0 ≤ α` and `0 ≤ βHat < 1`. -/
theorem scgXiSt_le_scgXi (m q : ℕ) {α βHat : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    (η₁ η₂ : ℝ) : scgXiSt m q α βHat η₁ η₂ ≤ scgXi m α βHat η₁ η₂ := by
  rw [scgXiSt_def, scgXi_def]
  have hnum : (2 + 4 * η₂ ^ 2) * α * βHat ^ 2 * (1 - βHat ^ q) ≤
      (2 + 4 * η₂ ^ 2) * α * βHat ^ 2 := by
    have hnonneg : 0 ≤ (2 + 4 * η₂ ^ 2) * α * βHat ^ 2 := by positivity
    simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hβ0 q)) hnonneg
  have h1 : 0 ≤ 1 + βHat := by linarith
  exact div_le_div_of_nonneg_right hnum (by positivity)
/-- Algebraic simplification of the objective-gap coefficient in `scgXiSt`. -/
theorem scgXiSt_mul_gap_coeff (m q : ℕ) {α βHat η₁ η₂ γ : ℝ} (hα : α ≠ 0) (hβ0 : βHat ≠ 0)
    (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) (hβq : βHat ^ q ≠ 1) (hη₁ : η₁ ≠ 0) (hγ : γ ≠ 0) :
    scgXiSt m q α βHat η₁ η₂ *
        ((1 - βHat) ^ 2 * (1 + βHat) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ q))) =
      2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
  rw [scgXiSt_def]
  field_simp [hα, hβ0, sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1,
    sub_ne_zero.2 hβq.symm, hη₁, hγ, (by positivity : 1 + 2 * η₂ ^ 2 ≠ 0),
    (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
/-- Noise-radius constant `C^{st}` for the switching variant. -/
def scgCSt (q : ℕ) (α βHat τ σ : ℝ) : ℝ :=
  ((1 - βHat) * (1 + βHat ^ q) / α * τ +
    (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2 * (1 - βHat ^ q))) * σ ^ 2
/-- Defining formula for `Papers.arxiv_2310_13251.scgCSt`. -/
theorem scgCSt_def (q : ℕ) (α βHat τ σ : ℝ) :
    scgCSt q α βHat τ σ =
      ((1 - βHat) * (1 + βHat ^ q) / α * τ +
        (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2 * (1 - βHat ^ q))) * σ ^ 2 := rfl
/-- Nonnegativity of `scgCSt` when `0 ≤ α`, `0 ≤ βHat ≤ 1`, and `0 ≤ τ`. -/
theorem scgCSt_nonneg (q : ℕ) {α βHat τ : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1)
    (hτ : 0 ≤ τ) (σ : ℝ) : 0 ≤ scgCSt q α βHat τ σ := by
  rw [scgCSt_def]; have h1 : 0 ≤ 1 - βHat := sub_nonneg.2 hβ1; have h2 : 0 ≤ 1 + βHat := by linarith
  have h3 : 0 ≤ 1 - βHat ^ q := sub_nonneg.2 (pow_le_one₀ hβ0 hβ1)
  have h4 : 0 ≤ 1 + βHat ^ q := by linarith [pow_nonneg hβ0 q]
  positivity
/-- Positivity of `scgCSt` when `0 < q`, `0 < α`, `0 < βHat < 1`, `0 ≤ τ`, and `σ ≠ 0`. -/
theorem scgCSt_pos {q : ℕ} (hq : 0 < q) {α βHat τ σ : ℝ} (hα : 0 < α) (hβ0 : 0 < βHat)
    (hβ1 : βHat < 1) (hτ : 0 ≤ τ) (hσ : σ ≠ 0) : 0 < scgCSt q α βHat τ σ := by
  rw [scgCSt_def]; have h1 : 0 < 1 - βHat := sub_pos.2 hβ1; have h2 : 0 < 1 + βHat := by linarith
  have h3 : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 hq.ne')
  have h4 : 0 ≤ 1 + βHat ^ q := by linarith [pow_nonneg hβ0.le q]
  exact mul_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (sq_pos_of_ne_zero hσ)
/-- Exact product identity `scgXiSt * scgCSt` from Appendix D. -/
theorem scgXiSt_mul_scgCSt (m q : ℕ) {α βHat η₁ η₂ τ σ : ℝ} (hα : α ≠ 0) (hβ0 : βHat ≠ 0)
    (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) (hβq : βHat ^ q ≠ 1) :
    scgXiSt m q α βHat η₁ η₂ * scgCSt q α βHat τ σ =
      ((2 + 4 * η₂ ^ 2) / (((m : ℝ) + 1) * η₁ ^ 2)) *
        ((βHat ^ 2 * (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  by_cases hη₁ : η₁ = 0
  · simp [scgXiSt_def, hη₁]
  · rw [scgXiSt_def, scgCSt_def]
    have hsq : 1 - βHat ^ 2 ≠ 0 := fun h ↦
      (sq_eq_one_iff.1 (by linarith : βHat ^ 2 = 1)).elim hβ1 hβm1
    rw [show βHat ^ (2 * q) = (βHat ^ q) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]]
    field_simp [hα, hβ0, sub_ne_zero.2 hβ1.symm, one_add_ne_zero hβm1,
      sub_ne_zero.2 hβq.symm, hsq, hη₁, (by positivity : (m : ℝ) + 1 ≠ 0)]; ring

end AuxiliaryAndCoefficients

/-! ### Step-size and batch-size conditions (`\label{Thm1}` and `\label{Thm3}`) -/

section ParamConditions

/-- Step-size and batch-size admissibility condition. -/
def Thm1ParamCond (n b m : ℕ) (L γ η₂ : ℝ) : Prop :=
  (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 * (m : ℝ) -
    (2 / η₂ - L * γ - 3) ≤ 0
/-- Defining formula for `Papers.arxiv_2310_13251.Thm1ParamCond`. -/
theorem thm1ParamCond_def (n b m : ℕ) (L γ η₂ : ℝ) :
    Thm1ParamCond n b m L γ η₂ =
      ((2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 * (m : ℝ) -
        (2 / η₂ - L * γ - 3) ≤ 0) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.Thm1ParamCond`. -/
@[simp, grind =]
theorem thm1ParamCond_iff {n b m : ℕ} {L γ η₂ : ℝ} :
    Thm1ParamCond n b m L γ η₂ ↔
      (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 * (m : ℝ) -
        (2 / η₂ - L * γ - 3) ≤ 0 := Iff.rfl

private lemma param_coeff_nonneg {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n)
    (L γ η₂ : ℝ) :
    0 ≤ (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 := by
  have hden : 0 < (b : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (Nat.cast_pos.2 hb1) (sub_pos.2 (by exact_mod_cast hn2))
  have hfrac : 0 ≤ ((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast hbn)) hden.le
  positivity

private lemma step_coeff_nonneg_and_gamma_le {n b : ℕ} {L γ η₂ t : ℝ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hL : 0 < L) (hη₂ : 0 < η₂) (ht : 0 ≤ t)
    (h : (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 * t -
      (2 / η₂ - L * γ - 3) ≤ 0) :
    0 ≤ 2 / η₂ - L * γ - 3 ∧ γ ≤ (2 - 3 * η₂) / (η₂ * L) := by
  have hlead : 0 ≤ (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) *
      L ^ 2 * γ ^ 2 * t := mul_nonneg (param_coeff_nonneg hb1 hbn hn2 L γ η₂) ht
  have hpos : 0 ≤ 2 / η₂ - L * γ - 3 := by linarith
  refine ⟨hpos, (le_div_iff₀ (mul_pos hη₂ hL)).2 ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hpos hη₂.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hη₂.ne'] at hmul; linarith

namespace Thm1ParamCond
/-- Implied nonnegativity of `2 / η₂ - L * γ - 3` and upper bound `γ ≤ (2 - 3 * η₂) / (η₂ * L)`
when `1 ≤ b ≤ n`, `2 ≤ n`, `0 < L`, and `0 < η₂`. -/
theorem gamma_le {n b m : ℕ} {L γ η₂ : ℝ} (h : Thm1ParamCond n b m L γ η₂)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hL : 0 < L) (hη₂ : 0 < η₂) :
    0 ≤ 2 / η₂ - L * γ - 3 ∧ γ ≤ (2 - 3 * η₂) / (η₂ * L) :=
  step_coeff_nonneg_and_gamma_le hb1 hbn hn2 hL hη₂ (Nat.cast_nonneg m) h
/-- When `0 < γ` as well, `Thm1ParamCond` forces `η₂ < 2 / 3`. -/
theorem eta2_lt_two_thirds {n b m : ℕ} {L γ η₂ : ℝ} (h : Thm1ParamCond n b m L γ η₂)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hL : 0 < L) (hγ : 0 < γ) (hη₂ : 0 < η₂) :
    η₂ < 2 / 3 := by
  have hnum : 0 < 2 - 3 * η₂ :=
    (div_pos_iff_of_pos_right (mul_pos hη₂ hL)).1 (hγ.trans_le (h.gamma_le hb1 hbn hn2 hL hη₂).2)
  linarith
/-- Monotonicity of `Thm1ParamCond` when decreasing the epoch length `m' ≤ m`. -/
theorem mono_m {n b m m' : ℕ} {L γ η₂ : ℝ} (h : Thm1ParamCond n b m L γ η₂)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hmm' : m' ≤ m) :
    Thm1ParamCond n b m' L γ η₂ := by
  rw [thm1ParamCond_iff] at h ⊢; have hcoeff := param_coeff_nonneg hb1 hbn hn2 L γ η₂
  have hmR : (m' : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hmm'); nlinarith
end Thm1ParamCond

/-- Step-size and batch-size admissibility condition for the switching variant. -/
def Thm3ParamCond (n b m q : ℕ) (L γ η₂ : ℝ) : Prop :=
  (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 *
      ((m : ℝ) + (q : ℝ) - 1) - (2 / η₂ - L * γ - 3) ≤ 0
/-- Defining formula for `Papers.arxiv_2310_13251.Thm3ParamCond`. -/
theorem thm3ParamCond_def (n b m q : ℕ) (L γ η₂ : ℝ) :
    Thm3ParamCond n b m q L γ η₂ =
      ((2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 *
        ((m : ℝ) + (q : ℝ) - 1) - (2 / η₂ - L * γ - 3) ≤ 0) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.Thm3ParamCond`. -/
@[simp, grind =]
theorem thm3ParamCond_iff {n b m q : ℕ} {L γ η₂ : ℝ} :
    Thm3ParamCond n b m q L γ η₂ ↔
      (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 *
        ((m : ℝ) + (q : ℝ) - 1) - (2 / η₂ - L * γ - 3) ≤ 0 := Iff.rfl
/-- When `q = 1`, `Thm3ParamCond` reduces identically to `Thm1ParamCond`. -/
theorem thm3ParamCond_one_right (n b m : ℕ) (L γ η₂ : ℝ) :
    Thm3ParamCond n b m 1 L γ η₂ ↔ Thm1ParamCond n b m L γ η₂ := by
  simp [thm3ParamCond_iff, thm1ParamCond_iff]

namespace Thm3ParamCond
/-- For `1 ≤ q` and `1 ≤ b ≤ n`, `2 ≤ n`, `Thm3ParamCond` implies `Thm1ParamCond`. -/
theorem to_thm1ParamCond {n b m q : ℕ} {L γ η₂ : ℝ} (h : Thm3ParamCond n b m q L γ η₂)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hq : 1 ≤ q) : Thm1ParamCond n b m L γ η₂ := by
  rw [thm3ParamCond_iff] at h; rw [thm1ParamCond_iff]
  have hcoeff := param_coeff_nonneg hb1 hbn hn2 L γ η₂
  have hqR : (1 : ℝ) ≤ q := (by exact_mod_cast hq); nlinarith
/-- Implied nonnegativity of `2 / η₂ - L * γ - 3` and upper bound `γ ≤ (2 - 3 * η₂) / (η₂ * L)`
when `1 ≤ m + q`, `1 ≤ b ≤ n`, `2 ≤ n`, `0 < L`, and `0 < η₂`. -/
theorem gamma_le {n b m q : ℕ} {L γ η₂ : ℝ} (h : Thm3ParamCond n b m q L γ η₂)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hmq : 1 ≤ m + q) (hL : 0 < L) (hη₂ : 0 < η₂) :
    0 ≤ 2 / η₂ - L * γ - 3 ∧ γ ≤ (2 - 3 * η₂) / (η₂ * L) :=
  step_coeff_nonneg_and_gamma_le hb1 hbn hn2 hL hη₂
    (sub_nonneg.2 (by exact_mod_cast hmq : (1 : ℝ) ≤ (m : ℝ) + (q : ℝ))) h
end Thm3ParamCond

/-- Sufficient quadratic-root bound on `γ` from `SCG.tex` line 650: letting
`ϖ = (1 + 2 * η₂²) * (n - b) / (η₂ * b * (n - 1))`, any `γ` satisfying `0 ≤ γ` and
`4 * L * η₂ * m * ϖ * γ ≤ -1 + √(1 + (16 - 24 * η₂) * m * ϖ)` (with `0 < m`, `0 < ϖ`,
`0 < η₂ ≤ 2 / 3`, `0 < L`, `1 ≤ b < n`, `2 ≤ n`) satisfies `Thm1ParamCond n b m L γ η₂`. -/
theorem thm1ParamCond_of_le_sqrt_bound {n b m : ℕ} {L γ η₂ : ℝ} (hb1 : 1 ≤ b) (hbn : b < n)
    (hn2 : 2 ≤ n) (hm : 0 < m) (hL : 0 < L) (hη₂0 : 0 < η₂) (hη₂ : η₂ ≤ 2 / 3) (hγ0 : 0 ≤ γ)
    (hγ : let ϖ := (1 + 2 * η₂ ^ 2) * ((n : ℝ) - b) / (η₂ * (b : ℝ) * ((n : ℝ) - 1));
      γ ≤ (-1 + Real.sqrt (1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ)) /
        (4 * L * η₂ * (m : ℝ) * ϖ)) :
    Thm1ParamCond n b m L γ η₂ := by
  dsimp only at hγ
  set ϖ : ℝ := (1 + 2 * η₂ ^ 2) * ((n : ℝ) - b) / (η₂ * (b : ℝ) * ((n : ℝ) - 1))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hnb : (0 : ℝ) < (n : ℝ) - b := sub_pos.2 (by exact_mod_cast hbn)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb1
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < n))
  have hϖ : 0 < ϖ := by dsimp only [ϖ]; positivity
  have hden : 0 < 4 * L * η₂ * (m : ℝ) * ϖ := by positivity
  have hdiscr : 1 ≤ 1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ := by
    have hnonneg : 0 ≤ (16 - 24 * η₂) * (m : ℝ) * ϖ :=
      mul_nonneg (mul_nonneg (by linarith) hm_pos.le) hϖ.le
    linarith
  have hquad_le : (4 * L * η₂ * (m : ℝ) * ϖ * γ + 1) ^ 2 ≤
      1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ := by
    have hmul : 4 * L * η₂ * (m : ℝ) * ϖ * γ + 1 ≤
        Real.sqrt (1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ) := by
      linarith [(le_div_iff₀ hden).1 hγ]
    calc (4 * L * η₂ * (m : ℝ) * ϖ * γ + 1) ^ 2
        ≤ (Real.sqrt (1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
      _ = 1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ := Real.sq_sqrt (by linarith)
  have hsimp : 2 * L ^ 2 * η₂ ^ 2 * (m : ℝ) * ϖ * γ ^ 2 + L * η₂ * γ - (2 - 3 * η₂) ≤ 0 := by
    have hmul8 : 8 * (m : ℝ) * ϖ *
        (2 * L ^ 2 * η₂ ^ 2 * (m : ℝ) * ϖ * γ ^ 2 + L * η₂ * γ - (2 - 3 * η₂)) =
        (4 * L * η₂ * (m : ℝ) * ϖ * γ + 1) ^ 2 -
          (1 - 24 * (m : ℝ) * η₂ * ϖ + 16 * (m : ℝ) * ϖ) := by ring
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 8 * (m : ℝ)) hϖ]
  have hrew : (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) *
        L ^ 2 * γ ^ 2 * (m : ℝ) - (2 / η₂ - L * γ - 3) =
      (2 * L ^ 2 * η₂ ^ 2 * (m : ℝ) * ϖ * γ ^ 2 + L * η₂ * γ - (2 - 3 * η₂)) / η₂ := by
    dsimp only [ϖ]; field_simp [hη₂0.ne', hb_pos.ne', hn1.ne']; ring
  rw [thm1ParamCond_iff, hrew]; exact div_nonpos_of_nonpos_of_nonneg hsimp hη₂0.le

end ParamConditions

end Papers.arxiv_2310_13251

end

end
