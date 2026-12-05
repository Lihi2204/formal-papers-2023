module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.OptimalAlgorithms

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Benchmark Infinite-Dimensional SDE Models and Section 5.2 Analysis

This module formalizes Section 5.2 (`main.tex:822-899`, equations `(43)`–`(47)`) of Łukasz Stępień,
*Adaptive step-size control for global approximation of SDEs driven by countably dimensional Wiener
process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms, and instantiates
multiple independent non-trivial coefficient models satisfying `DriftHypotheses` and
`DiffusionHypotheses`:

1. **Section 5.2 benchmark model (`simDrift`, `simDiffusion`)**:
   - Drift $a(t, x) = (t + 2)(x - 1)$, proved to satisfy
     `DriftHypotheses T (T + 2) simDrift` for every $T > 0$ (`driftHypotheses_simDrift`).
   - Countably-infinite-dimensional diffusion $\sigma_k(t) = (e^{2t} + 2) / ((k + 1)^p
     \sqrt{\log(k + 1)})$ (`\label{eq:sim_sig}`, $p > 1/2$, indexed at $0$-based $i = k - 1$ so
     $k + 1 = i + 2$), with exact norm formula $\|\sigma(t)\|_{\ell^2} = (e^{2t} + 2)\gamma_p$
     (`norm_simDiffusion`), improper exponential-integral tail bound `\label{eq:gamma_integral}`
     (`simDiffusion_norm_sub_projL2_sq_le_integral`), exact integer-order upper incomplete gamma
     identity `\label{eq:incomplete_gamma}` (`incompleteGamma_nat_eq`), counterexample
     `exists_exp_integral_gt_incompleteGamma_one` showing that the integral in `(45)` is
     $\Gamma(0, x) = E_1(x)$ rather than $\Gamma(1, x) = e^{-x}$ when $(2p - 1)\log(l + 1)$ is
     small, sharp large-$M$ tail bound `simDiffusion_norm_sub_projL2_le_of_one_le`, and global
     `DiffusionHypotheses` instance `diffusionHypotheses_simDiffusion` for all $T > 0$ and
     $p > 1/2$.
   - Closed-form expressions for $\mathcal{C}_{noneq}$ and $\mathcal{C}_{eq}$
     (`constNoneq_simDiffusion`, `constEq_simDiffusion`), strict asymptotic improvement
     $\mathcal{C}_{noneq} < \mathcal{C}_{eq}$ (`constNoneq_lt_constEq_simDiffusion`), admissibility
     of $M_n = \lceil (n + 1)^{1.28} \rceil$ at $p = 0.9$ (`simTruncation_mem_admissible`), and
     end-to-end optimality instantiation (`simModel_adaptive_and_equidistant_asympEq`).
2. **Independent nonlinear benchmark model (`dampedSinDrift`, `oscillatoryDiffusion`)**:
   - Smooth non-affine drift $a(t, x) = -x + \sin(t + x)$ (`driftHypotheses_dampedSinDrift`) and
     non-separable infinite-dimensional diffusion $\sigma_i(t) = \cos(t + i) / 2^i$
     (`diffusionHypotheses_oscillatoryDiffusion`), providing a second independent family of
     non-trivial producers for `DriftHypotheses` and `DiffusionHypotheses`.

## Main declarations

* `Papers.arxiv_2303_13171.simDrift`,
  `Papers.arxiv_2303_13171.driftHypotheses_simDrift`
* `Papers.arxiv_2303_13171.simBasisVec`,
  `Papers.arxiv_2303_13171.simGamma`,
  `Papers.arxiv_2303_13171.simDiffusion`,
  `Papers.arxiv_2303_13171.norm_simDiffusion`,
  `Papers.arxiv_2303_13171.simDiffusion_norm_sub_projL2_sq_le_integral`,
  `Papers.arxiv_2303_13171.incompleteGamma_nat_eq`,
  `Papers.arxiv_2303_13171.exists_exp_integral_gt_incompleteGamma_one`,
  `Papers.arxiv_2303_13171.simDiffusion_norm_sub_projL2_le_of_one_le`,
  `Papers.arxiv_2303_13171.diffusionHypotheses_simDiffusion`
* `Papers.arxiv_2303_13171.constNoneq_simDiffusion`,
  `Papers.arxiv_2303_13171.constEq_simDiffusion`,
  `Papers.arxiv_2303_13171.constNoneq_lt_constEq_simDiffusion`,
  `Papers.arxiv_2303_13171.simTruncation_mem_admissible`,
  `Papers.arxiv_2303_13171.simModel_adaptive_and_equidistant_asympEq`
* `Papers.arxiv_2303_13171.dampedSinDrift`,
  `Papers.arxiv_2303_13171.driftHypotheses_dampedSinDrift`,
  `Papers.arxiv_2303_13171.oscillatoryDiffusion`,
  `Papers.arxiv_2303_13171.diffusionHypotheses_oscillatoryDiffusion`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 822–899):
  * `\label{eq:sim_a}`: `simDrift`, `driftHypotheses_simDrift`.
  * `\label{eq:sim_sig}`: `simBasisVec`, `simDiffusion`, `diffusionHypotheses_simDiffusion`.
  * `\label{eq:gamma_integral}`, `\label{eq:incomplete_gamma}`:
    `simDiffusion_norm_sub_projL2_sq_le_integral`, `incompleteGamma_nat_eq`,
    `exists_exp_integral_gt_incompleteGamma_one`, `simDiffusion_norm_sub_projL2_le_of_one_le`.
  * Closed-form constants and simulation parameters (`main.tex:855-873`):
    `constNoneq_simDiffusion`, `constEq_simDiffusion`, `constNoneq_lt_constEq_simDiffusion`,
    `simTruncation_mem_admissible`, `simModel_adaptive_and_equidistant_asympEq`.

## Formalization Notes

See `README.md#formalization-notes` for `main.tex:847-853`: the integral
$\int_x^\infty e^{-v} v^{-1}\,\mathrm{d}v$ in `\eqref{eq:gamma_integral}` is the exponential
integral $\Gamma(0, x) = E_1(x)$ rather than $\Gamma(1, x) = e^{-x}$
(`exists_exp_integral_gt_incompleteGamma_one`); it satisfies $E_1(x) \le e^{-x} / x$, yielding the
exact bound `(e^{2T} + 2)(l + 1)^{1/2 - p}` whenever $(2p - 1)\log(l + 1) \ge 1$ and the global
`DiffusionHypotheses` bound across all $l \ge 0$ with constant factor
$((2p - 1)\log 2)^{-1/2}$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Benchmark SDE coefficients from Section 5.2 (`\label{eq:sim_a}`–`(46)`) -/

private lemma summable_seqL2_sq (u : SeqL2) :
    Summable (fun i : ℕ ↦ ‖(u : SeqL2) i‖ ^ (2 : ℝ)) := by
  have hmem : Memℓp (u : ℕ → ℝ) 2 := u.2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
  rwa [ENNReal.toReal_ofNat] at hmem

private lemma seqL2_norm_sq_eq_tsum (u : SeqL2) :
    ‖u‖ ^ 2 = ∑' i : ℕ, ‖(u : SeqL2) i‖ ^ (2 : ℝ) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
    show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

section SimulationBenchmark

private lemma hasDerivAt_exp_const_mul (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * u)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ c * x) (c * 1) u := (hasDerivAt_id' u).const_mul c
  exact hd.exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_neg (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id' u).neg
  exact hd.exp.congr_deriv (by ring)

/-- Section 5.2 drift coefficient $a(t, x) = (t + 2)(x - 1)$ (`\label{eq:sim_a}`,
`main.tex:828`). -/
def simDrift (t x : ℝ) : ℝ :=
  (t + 2) * (x - 1)

private lemma deriv_simDrift (t x : ℝ) : deriv (simDrift t) x = t + 2 := by
  have hd : HasDerivAt (simDrift t) ((t + 2) * 1) x :=
    ((hasDerivAt_id' x).sub_const 1).const_mul (t + 2)
  simpa using hd.deriv

/-- `simDrift` satisfies `(A1)`–`(A4)` (`DriftHypotheses T (T + 2) simDrift`) for every horizon
`T > 0` (including the Section 5.2 choice `T = 3 / 2`). -/
theorem driftHypotheses_simDrift {T : ℝ} (hT : 0 < T) :
    DriftHypotheses T (T + 2) simDrift where
  pos_T := hT
  pos_C₁ := by linarith
  cont_uncurry :=
    ((continuous_fst.add continuous_const).mul
      (continuous_snd.sub continuous_const)).continuousOn
  contDiff_x _ _ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  cont_deriv_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (simDrift p.1) p.2) = fun p ↦ p.1 + 2 := by
      ext p; exact deriv_simDrift p.1 p.2
    rw [heq]
    exact (continuous_fst.add continuous_const).continuousOn
  cont_deriv2_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (simDrift p.1)) p.2) = fun _ ↦ 0 := by
      ext p
      have h1 : deriv (simDrift p.1) = fun _ ↦ p.1 + 2 := by
        ext y; exact deriv_simDrift p.1 y
      rw [h1]; simp
    rw [heq]
    exact continuousOn_const
  a1 t _ s _ x := by
    dsimp only [simDrift]
    have hfac : (t + 2) * (x - 1) - (s + 2) * (x - 1) = (t - s) * (x - 1) := by ring
    rw [hfac, abs_mul]
    have hx1 : |x - 1| ≤ 1 + |x| := by
      have h := abs_sub (x : ℝ) 1
      simpa [abs_one, add_comm] using h
    calc |t - s| * |x - 1|
        ≤ |t - s| * (1 + |x|) := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      _ = 1 * (1 + |x|) * |t - s| := by ring
      _ ≤ (T + 2) * (1 + |x|) * |t - s| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (abs_nonneg _)
  a2 t ht := by
    dsimp only [simDrift]
    rw [show (t + 2) * (0 - 1) = -(t + 2) by ring, abs_neg,
      abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  a3 t ht x y := by
    dsimp only [simDrift]
    rw [show (t + 2) * (x - 1) - (t + 2) * (y - 1) = (t + 2) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by linarith [ht.1])]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _)
  a4 t _ x y := by
    rw [deriv_simDrift, deriv_simDrift, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (abs_nonneg _)

/-- Spatial-basis coordinate sequence
$b_i(p) = ((i + 2)^p \sqrt{\log(i + 2)})^{-1}$ (`i = 0, 1, ...`, corresponding to `1`-indexed
$k = i + 1$ in `\label{eq:sim_sig}`, `main.tex:832`). -/
noncomputable def simBasisCoeff (p : ℝ) (i : ℕ) : ℝ :=
  1 / (((i : ℝ) + 2) ^ p * Real.sqrt (Real.log ((i : ℝ) + 2)))

private lemma simBasisCoeff_pos (p : ℝ) (i : ℕ) : 0 < simBasisCoeff p i := by
  dsimp only [simBasisCoeff]
  have hi2 : (1 : ℝ) < (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlog : 0 < Real.log ((i : ℝ) + 2) := Real.log_pos hi2
  positivity

private lemma rpow_succ_le_sub_div {p : ℝ} (hp : 1 / 2 < p) (i : ℕ) :
    ((i : ℝ) + 2) ^ (-(2 * p)) ≤
      (((i : ℝ) + 1) ^ (-(2 * p - 1)) - ((i : ℝ) + 2) ^ (-(2 * p - 1))) / (2 * p - 1) := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hab : (i : ℝ) + 1 ≤ (i : ℝ) + 2 := by linarith
  let g : ℝ → ℝ := fun u ↦ -u ^ (-(2 * p - 1)) / (2 * p - 1)
  have hderiv : ∀ u ∈ Set.uIcc ((i : ℝ) + 1) ((i : ℝ) + 2),
      HasDerivAt g (u ^ (-(2 * p))) u := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    have hu_pos : 0 < u := hi1.trans_le hu.1
    have hd1 := (Real.hasDerivAt_rpow_const (p := -(2 * p - 1)) (Or.inl hu_pos.ne')).neg.div_const
      (2 * p - 1)
    convert hd1 using 1
    have hexp : -(2 * p - 1) - 1 = -(2 * p) := by ring
    rw [hexp]
    field_simp [h2p.ne']
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(2 * p))) volume
      ((i : ℝ) + 1) ((i : ℝ) + 2) := by
    refine (ContinuousOn.rpow_const continuousOn_id ?_).intervalIntegrable_of_Icc hab
    intro u hu
    exact Or.inl (hi1.trans_le hu.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u
  have hrhs_eq : g ((i : ℝ) + 2) - g ((i : ℝ) + 1) =
      (((i : ℝ) + 1) ^ (-(2 * p - 1)) - ((i : ℝ) + 2) ^ (-(2 * p - 1))) / (2 * p - 1) := by
    dsimp only [g]; ring
  rw [← hrhs_eq, ← hftc]
  have hconst_eq : ((i : ℝ) + 2) ^ (-(2 * p)) =
      ∫ _ in ((i : ℝ) + 1)..((i : ℝ) + 2), ((i : ℝ) + 2) ^ (-(2 * p)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst_eq]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_u fun u hu ↦ ?_
  have hu_pos : 0 < u := hi1.trans_le hu.1
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hu_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos (2 * p))
    (Real.rpow_le_rpow hu_pos.le hu.2 (by linarith))

private lemma simBasisCoeff_sq_eq (p : ℝ) (i : ℕ) :
    (simBasisCoeff p i) ^ 2 = ((i : ℝ) + 2) ^ (-(2 * p)) / Real.log ((i : ℝ) + 2) := by
  dsimp only [simBasisCoeff]
  have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hlog : 0 < Real.log ((i : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hlog.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hi2.le, Real.rpow_neg hi2.le]
  push_cast
  field_simp [(Real.rpow_pos_of_pos hi2 (2 * p)).ne', hlog.ne']

private lemma sum_simBasisCoeff_sq_tail_le {p : ℝ} (hp : 1 / 2 < p) (M N : ℕ) :
    ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2 ≤
      ((M : ℝ) + 1) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hlogM : 0 < Real.log ((M : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) M])
  calc ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2
      ≤ ∑ k ∈ range N,
          ((((M + k : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) -
            (((M + k : ℕ) : ℝ) + 2) ^ (-(2 * p - 1))) /
            ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [simBasisCoeff_sq_eq]
        have hlog_ge : Real.log ((M : ℝ) + 2) ≤ Real.log (((M + k : ℕ) : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
        calc (((M + k : ℕ) : ℝ) + 2) ^ (-(2 * p)) / Real.log (((M + k : ℕ) : ℝ) + 2)
            ≤ (((M + k : ℕ) : ℝ) + 2) ^ (-(2 * p)) / Real.log ((M : ℝ) + 2) :=
              div_le_div_of_nonneg_left (by positivity) hlogM hlog_ge
          _ ≤ ((((M + k : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) -
                (((M + k : ℕ) : ℝ) + 2) ^ (-(2 * p - 1))) / (2 * p - 1) /
                Real.log ((M : ℝ) + 2) :=
              div_le_div_of_nonneg_right (rpow_succ_le_sub_div hp (M + k)) hlogM.le
          _ = ((((M + k : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) -
                (((M + k : ℕ) : ℝ) + 2) ^ (-(2 * p - 1))) /
                ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := div_div _ _ _
    _ = (∑ k ∈ range N,
          ((((M + k : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) -
            (((M + (k + 1) : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)))) /
          ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
        rw [← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((M + (k + 1) : ℕ) : ℝ) + 1 = ((M + k : ℕ) : ℝ) + 2 by push_cast; ring]
    _ = (((M : ℝ) + 1) ^ (-(2 * p - 1)) - (((M + N : ℕ) : ℝ) + 1) ^ (-(2 * p - 1))) /
          ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
        have htel (r : ℕ) :
            ∑ k ∈ range r,
              ((((M + k : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) -
                (((M + (k + 1) : ℕ) : ℝ) + 1) ^ (-(2 * p - 1))) =
              ((M : ℝ) + 1) ^ (-(2 * p - 1)) - (((M + r : ℕ) : ℝ) + 1) ^ (-(2 * p - 1)) := by
          induction r with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, ih]; ring
        rw [htel N]
    _ ≤ ((M : ℝ) + 1) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos h2p hlogM).le
        linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((M + N : ℕ) : ℝ) + 1)
          (-(2 * p - 1))]

/-- Square-summability of `simBasisCoeff p` in $\ell^2(\mathbb{R})$ for every `p > 1 / 2`. -/
theorem memℓp_simBasisCoeff {p : ℝ} (hp : 1 / 2 < p) : Memℓp (simBasisCoeff p) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat]
  have h2 : (fun i : ℕ ↦ ‖simBasisCoeff p i‖ ^ (2 : ℝ)) = fun i ↦ (simBasisCoeff p i) ^ 2 := by
    ext i
    rw [Real.norm_of_nonneg (simBasisCoeff_pos p i).le, Real.rpow_two]
  rw [h2]
  refine summable_of_sum_range_le
    (c := 1 / ((2 * p - 1) * Real.log 2)) (fun i ↦ sq_nonneg _) fun N ↦ ?_
  simpa using sum_simBasisCoeff_sq_tail_le hp 0 N

/-- Spatial basis element `simBasisVec hp : SeqL2` for Section 5.2 (`p > 1 / 2`). -/
noncomputable def simBasisVec {p : ℝ} (hp : 1 / 2 < p) : SeqL2 :=
  ⟨simBasisCoeff p, memℓp_simBasisCoeff hp⟩

/-- Norm constant $\gamma_p = \|(b_i(p))_{i \ge 0}\|_{\ell^2}$ (`main.tex:858-859`). -/
noncomputable def simGamma {p : ℝ} (hp : 1 / 2 < p) : ℝ :=
  ‖simBasisVec hp‖

/-- Strict positivity `0 < simGamma hp`. -/
theorem simGamma_pos {p : ℝ} (hp : 1 / 2 < p) : 0 < simGamma hp := by
  rw [simGamma, norm_pos_iff]
  intro h0
  have hc0 : (simBasisVec hp : ℕ → ℝ) 0 = 0 := by rw [h0]; rfl
  exact (simBasisCoeff_pos p 0).ne' hc0

/-- Section 5.2 diffusion coefficient $\sigma(t) = (e^{2t} + 2) b(p) \in \ell^2(\mathbb{R})$
(`\label{eq:sim_sig}`, `main.tex:832`). -/
noncomputable def simDiffusion {p : ℝ} (hp : 1 / 2 < p) (t : ℝ) : SeqL2 :=
  (Real.exp (2 * t) + 2) • simBasisVec hp

/-- Exact $\ell^2$-norm formula `‖simDiffusion hp t‖ = (e^{2t} + 2) * simGamma hp`
(`main.tex:858`). -/
theorem norm_simDiffusion {p : ℝ} (hp : 1 / 2 < p) (t : ℝ) :
    ‖simDiffusion hp t‖ = (Real.exp (2 * t) + 2) * simGamma hp := by
  rw [simDiffusion, norm_smul, Real.norm_of_nonneg (by positivity), simGamma]

private lemma norm_simBasisVec_sub_projL2_sq_le {p : ℝ} (hp : 1 / 2 < p) (M : ℕ) :
    ‖simBasisVec hp - projL2 M (simBasisVec hp)‖ ^ 2 ≤
      ((M : ℝ) + 1) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((M : ℝ) + 2)) := by
  have hitem (i : ℕ) :
      ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ) =
        if M ≤ i then (simBasisCoeff p i) ^ 2 else 0 := by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    change (simBasisVec hp i - projL2 M (simBasisVec hp) i) ^ 2 = _
    rw [projL2_apply]
    by_cases hlt : i < M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sub_self, zero_pow two_ne_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]
    · have hge : M ≤ i := not_lt.mp hlt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, sub_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd hge h]
      rfl
  rw [seqL2_norm_sq_eq_tsum]
  refine (summable_seqL2_sq _).tsum_le_of_sum_range_le fun N ↦ ?_
  calc ∑ i ∈ range N, ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ)
      ≤ ∑ i ∈ range (M + N),
          ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_add_left N M)) fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2 := by
        rw [Finset.sum_range_add]
        have hpre : ∑ i ∈ range M,
            ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [hitem, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hi))]
        rw [hpre, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hitem, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right M k) h]
    _ ≤ ((M : ℝ) + 1) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((M : ℝ) + 2)) :=
        sum_simBasisCoeff_sq_tail_le hp M N

/-- Equation `(45)` (`\label{eq:gamma_integral}`, `main.tex:845`): for every `M ≥ 1` and
`t ∈ [0, T]`, the squared truncation residual is bounded by the exponential integral
`(e^{2T} + 2)^2 * ∫_{x_M}^∞ e^{-v} v^{-1} dv` with `x_M = (2p - 1) log(M + 1)`. -/
theorem simDiffusion_norm_sub_projL2_sq_le_integral {T p : ℝ} (hp : 1 / 2 < p)
    {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖simDiffusion hp t - projL2 M (simDiffusion hp t)‖ ^ 2 ≤
      (Real.exp (2 * T) + 2) ^ 2 *
        ∫ v in Ioi ((2 * p - 1) * Real.log ((M : ℝ) + 1)), Real.exp (-v) / v := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let vNode (i : ℕ) : ℝ := (2 * p - 1) * Real.log ((i : ℝ) + 1)
  have hvM_pos : 0 < vNode M := mul_pos h2p (Real.log_pos (by linarith))
  have hint_dom : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / vNode M) (Ioi (vNode M)) volume := by
    have heq : (fun v : ℝ ↦ Real.exp (-v) / vNode M) =
        fun v ↦ (vNode M)⁻¹ * Real.exp (-v) := by ext v; ring
    rw [heq]
    refine integrableOn_Ioi_deriv_of_nonneg'
      (g := fun v ↦ -(vNode M)⁻¹ * Real.exp (-v)) (l := 0) ?_ ?_ ?_
    · intro v _
      exact ((hasDerivAt_exp_neg v).const_mul (-(vNode M)⁻¹)).congr_deriv (by ring)
    · intro v _; positivity
    · have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      simpa using h0.const_mul (-(vNode M)⁻¹)
  have hint_f : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Ioi (vNode M)) volume := by
    refine hint_dom.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id
        ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : vNode M < v)
      have hv_pos : 0 < v := hvM_pos.trans hv
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hvM_pos hv.le
  have hstep_int (i : ℕ) (hi : M ≤ i) :
      (simBasisCoeff p i) ^ 2 ≤ ∫ v in (vNode i)..(vNode (i + 1)), Real.exp (-v) / v := by
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := hM_r.trans (Nat.cast_le.mpr hi)
    have hvi_pos : 0 < vNode i := mul_pos h2p (Real.log_pos (by linarith))
    have hlog_diff : 1 / ((i : ℝ) + 2) ≤ Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1) := by
      have h1 := Real.add_one_le_exp (-1 / ((i : ℝ) + 2))
      have h2 : ((i : ℝ) + 1) / ((i : ℝ) + 2) ≤ Real.exp (-1 / ((i : ℝ) + 2)) := by
        calc ((i : ℝ) + 1) / ((i : ℝ) + 2) = -1 / ((i : ℝ) + 2) + 1 := by
              field_simp [(show (i : ℝ) + 2 ≠ 0 by positivity)]; ring
          _ ≤ Real.exp (-1 / ((i : ℝ) + 2)) := h1
      have hlog := Real.log_le_log (by positivity) h2
      rw [Real.log_div (by positivity) (by positivity), Real.log_exp, neg_div] at hlog
      linarith
    have hv_diff : (2 * p - 1) / ((i : ℝ) + 2) ≤ vNode (i + 1) - vNode i := by
      dsimp only [vNode]
      push_cast
      have hm := mul_le_mul_of_nonneg_left hlog_diff h2p.le
      have h1 : (2 * p - 1) * (1 / ((i : ℝ) + 2)) = (2 * p - 1) / ((i : ℝ) + 2) := by ring
      have h2 : (2 * p - 1) * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) =
          (2 * p - 1) * Real.log ((i : ℝ) + 1 + 1) -
            (2 * p - 1) * Real.log ((i : ℝ) + 1) := by
        rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]; ring
      linarith
    have hv_le : vNode i ≤ vNode (i + 1) := by
      linarith [div_pos h2p (by positivity : (0 : ℝ) < (i : ℝ) + 2)]
    have hexp_vi1 : Real.exp (-vNode (i + 1)) = ((i : ℝ) + 2) ^ (-(2 * p - 1)) := by
      dsimp only [vNode]
      push_cast
      rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 2)]
      congr 1; ring
    have hlow_val : (simBasisCoeff p i) ^ 2 ≤
        (Real.exp (-vNode (i + 1)) / vNode (i + 1)) * (vNode (i + 1) - vNode i) := by
      rw [simBasisCoeff_sq_eq, hexp_vi1]
      dsimp only [vNode]
      push_cast
      rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
      have hlog_pos : 0 < Real.log ((i : ℝ) + 2) := Real.log_pos (by linarith)
      calc ((i : ℝ) + 2) ^ (-(2 * p)) / Real.log ((i : ℝ) + 2)
          = (((i : ℝ) + 2) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((i : ℝ) + 2))) *
              ((2 * p - 1) / ((i : ℝ) + 2)) := by
            have hrp : ((i : ℝ) + 2) ^ (-(2 * p - 1)) / ((i : ℝ) + 2) =
                ((i : ℝ) + 2) ^ (-(2 * p)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one ((i : ℝ) + 2),
                ← Real.rpow_add (by positivity)]
              congr 1; ring
            have hi2_ne : (i : ℝ) + 2 ≠ 0 := by positivity
            rw [← hrp]
            field_simp [h2p.ne', hlog_pos.ne', hi2_ne]
        _ ≤ (((i : ℝ) + 2) ^ (-(2 * p - 1)) / ((2 * p - 1) * Real.log ((i : ℝ) + 2))) *
              ((2 * p - 1) * Real.log ((i : ℝ) + 2) -
                (2 * p - 1) * Real.log ((i : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [vNode] at hv_diff
            push_cast at hv_diff
            rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring] at hv_diff
            exact hv_diff
    have hint_seg : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-v) / v) volume
        (vNode i) (vNode (i + 1)) := by
      refine ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
        ).intervalIntegrable_of_Icc hv_le
      intro v hv; exact (hvi_pos.trans_le hv.1).ne'
    have hconst_int : (Real.exp (-vNode (i + 1)) / vNode (i + 1)) * (vNode (i + 1) - vNode i) =
        ∫ _ in (vNode i)..(vNode (i + 1)), (Real.exp (-vNode (i + 1)) / vNode (i + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine hlow_val.trans (hconst_int.trans_le ?_)
    refine intervalIntegral.integral_mono_on hv_le intervalIntegrable_const hint_seg fun v hv ↦ ?_
    have hv_pos : 0 < v := hvi_pos.trans_le hv.1
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hv.2)) hv_pos hv.2
  have hsum_N (N : ℕ) : ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2 ≤
      ∫ v in Ioi (vNode M), Real.exp (-v) / v := by
    have hv_mono (k : ℕ) : vNode (M + k) ≤ vNode (M + (k + 1)) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by push_cast; linarith)) h2p.le
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k ↦ vNode (M + k)) (f := fun v : ℝ ↦ Real.exp (-v) / v) (n := N) fun k _ ↦ by
        refine ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
          ).intervalIntegrable_of_Icc (hv_mono k)
        intro v hv
        have hpos : 0 < vNode (M + k) :=
          mul_pos h2p (Real.log_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
        exact (hpos.trans_le hv.1).ne'
    calc ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2
        ≤ ∑ k ∈ range N, ∫ v in (vNode (M + k))..(vNode (M + (k + 1))), Real.exp (-v) / v :=
          Finset.sum_le_sum fun k _ ↦ hstep_int (M + k) (Nat.le_add_right M k)
      _ = ∫ v in (vNode M)..(vNode (M + N)), Real.exp (-v) / v := by
          simpa [Nat.add_zero] using hadj
      _ = ∫ v in Ioc (vNode M) (vNode (M + N)), Real.exp (-v) / v := by
          have hvMN : vNode M ≤ vNode (M + N) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity)
                (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])) h2p.le
          exact intervalIntegral.integral_of_le hvMN
      _ ≤ ∫ v in Ioi (vNode M), Real.exp (-v) / v := by
          refine setIntegral_mono_set hint_f ?_ (Eventually.of_forall fun v hv ↦ hv.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : vNode M < v)
          have : 0 < v := hvM_pos.trans hv
          positivity
  have hbasis_le : ‖simBasisVec hp - projL2 M (simBasisVec hp)‖ ^ 2 ≤
      ∫ v in Ioi (vNode M), Real.exp (-v) / v := by
    rw [seqL2_norm_sq_eq_tsum]
    refine (summable_seqL2_sq _).tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ i ∈ range N, ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ)
        ≤ ∑ i ∈ range (M + N),
            ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_add_left N M)) fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ range N, (simBasisCoeff p (M + k)) ^ 2 := by
          rw [Finset.sum_range_add]
          have hpre : ∑ i ∈ range M,
              ‖(simBasisVec hp - projL2 M (simBasisVec hp) : SeqL2) i‖ ^ (2 : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
            change (simBasisVec hp i - projL2 M (simBasisVec hp) i) ^ 2 = 0
            rw [projL2_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h,
              sub_self, zero_pow two_ne_zero]
          rw [hpre, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
          change (simBasisVec hp (M + k) - projL2 M (simBasisVec hp) (M + k)) ^ 2 = _
          rw [projL2_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Nat.le_add_right M k)), sub_zero]
          rfl
      _ ≤ ∫ v in Ioi (vNode M), Real.exp (-v) / v := hsum_N N
  rw [simDiffusion, projL2_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow]
  have hexp_le : (Real.exp (2 * t) + 2) ^ 2 ≤ (Real.exp (2 * T) + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_le_exp.mpr (show 2 * t ≤ 2 * T by linarith [ht.2])]) 2
  exact mul_le_mul hexp_le hbasis_le (sq_nonneg _) (sq_nonneg _)

private lemma hasDerivAt_gammaPolySum (m : ℕ) (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ))
      (∑ k ∈ range m, v ^ k / (k.factorial : ℝ)) v := by
  induction m with
  | zero =>
    have heq : (fun u : ℝ ↦ ∑ k ∈ range 1, u ^ k / (k.factorial : ℝ)) = fun _ ↦ 1 := by
      ext u; simp
    rw [heq, Finset.sum_range_zero]
    exact hasDerivAt_const v 1
  | succ m ih =>
    have hfn : (fun u : ℝ ↦ ∑ k ∈ range (m + 1 + 1), u ^ k / (k.factorial : ℝ)) =
        fun u ↦ (∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)) +
          u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      ext u; exact Finset.sum_range_succ _ (m + 1)
    rw [hfn, Finset.sum_range_succ]
    refine ih.add ?_
    have hd := ((hasDerivAt_pow (m + 1) v).div_const ((m + 1).factorial : ℝ))
    convert hd using 1
    rw [Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hfac]

/-- Equation `(46)` (`\label{eq:incomplete_gamma}`, `main.tex:849`): exact closed form of the upper
incomplete gamma integral $\Gamma(s, x) = \int_x^\infty v^{s - 1} e^{-v}\,\mathrm{d}v =
(s - 1)! \, e^{-x} \sum_{k = 0}^{s - 1} x^k / k!$ for every integer $s \ge 1$ and $x \ge 0$. -/
theorem incompleteGamma_nat_eq {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    ∫ v in Ioi x, v ^ (s - 1) * Real.exp (-v) =
      ((s - 1).factorial : ℝ) * Real.exp (-x) *
        ∑ k ∈ range s, x ^ k / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hm : m + 1 - 1 = m := by omega
  rw [hm]
  let poly (u : ℝ) : ℝ := ∑ k ∈ range (m + 1), u ^ k / (k.factorial : ℝ)
  let F (u : ℝ) : ℝ := -(m.factorial : ℝ) * (Real.exp (-u) * poly u)
  have hderiv : ∀ v ∈ Ici x, HasDerivAt F (v ^ m * Real.exp (-v)) v := by
    intro v _
    have hd_exp := hasDerivAt_exp_neg v
    have hd_prod : HasDerivAt F
        (-(m.factorial : ℝ) *
          (-Real.exp (-v) * poly v +
            Real.exp (-v) * ∑ k ∈ range m, v ^ k / (k.factorial : ℝ))) v :=
      (hd_exp.mul (hasDerivAt_gammaPolySum m v)).const_mul (-(m.factorial : ℝ))
    refine hd_prod.congr_deriv ?_
    dsimp only [poly]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hcancel :
        -(m.factorial : ℝ) *
          (-Real.exp (-v) *
              ((∑ k ∈ range m, v ^ k / (k.factorial : ℝ)) + v ^ m / (m.factorial : ℝ)) +
            Real.exp (-v) * ∑ k ∈ range m, v ^ k / (k.factorial : ℝ)) =
        ((m.factorial : ℝ) * (v ^ m / (m.factorial : ℝ))) * Real.exp (-v) := by ring
    rw [Finset.sum_range_succ, hcancel, mul_div_cancel₀ _ hfac]
  have hnonneg : ∀ v ∈ Ioi x, 0 ≤ v ^ m * Real.exp (-v) := by
    intro v (hv : x < v)
    have hv_nn : 0 ≤ v := hx.trans hv.le
    positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have heq : F = fun u : ℝ ↦ ∑ k ∈ range (m + 1),
        (-(m.factorial : ℝ) / (k.factorial : ℝ)) * (u ^ k * Real.exp (-u)) := by
      ext u
      dsimp only [F, poly]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    suffices ∀ n : ℕ, Tendsto (fun u : ℝ ↦ ∑ k ∈ range n,
        (-(m.factorial : ℝ) / (k.factorial : ℝ)) * (u ^ k * Real.exp (-u))) atTop (𝓝 0) by
      simpa [heq] using this (m + 1)
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul
        (-(m.factorial : ℝ) / (n.factorial : ℝ)))
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  rw [hres]
  dsimp only [F, poly]
  ring

/-- Counterexample to identifying the exponential integral in `\eqref{eq:gamma_integral}` with
$\Gamma(1, (2p - 1)\log(l + 1))$ (`main.tex:847-850`): under standard Lean axioms, there exist
$p > 1 / 2$ and $l > 1$ such that $\int_{(2p-1)\log(l+1)}^\infty e^{-v} v^{-1}\,\mathrm{d}v >
\Gamma(1, (2p - 1)\log(l + 1)) = e^{-(2p-1)\log(l+1)}$. -/
theorem exists_exp_integral_gt_incompleteGamma_one :
    ∃ (p : ℝ) (l : ℕ), 1 / 2 < p ∧ 1 < l ∧
      ∫ v in Ioi ((2 * p - 1) * Real.log ((l : ℝ) + 1)), Real.exp (-v) / v >
        ∫ v in Ioi ((2 * p - 1) * Real.log ((l : ℝ) + 1)), v ^ (1 - 1) * Real.exp (-v) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let p : ℝ := 1 / 2 + 1 / (200 * Real.log 3)
  have hp : 1 / 2 < p := lt_add_of_pos_right _ (by positivity)
  refine ⟨p, 2, hp, by decide, ?_⟩
  have hx_eq : (2 * p - 1) * Real.log ((2 : ℕ) + 1 : ℝ) = (1 / 100 : ℝ) := by
    dsimp only [p]
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
    field_simp [hlog3_pos.ne']
    ring
  rw [hx_eq]
  have hrhs := incompleteGamma_nat_eq (s := 1) le_rfl (x := (1 / 100 : ℝ)) (by norm_num)
  simp only [Nat.sub_self, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one, one_mul] at hrhs
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [hrhs]
  have hint_f : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Ioi (1 / 100 : ℝ)) volume := by
    have hdom : IntegrableOn (fun v : ℝ ↦ (100 : ℝ) * Real.exp (-v)) (Ioi (1 / 100 : ℝ)) volume :=
      integrableOn_Ioi_deriv_of_nonneg'
        (g := fun v ↦ -100 * Real.exp (-v)) (l := 0)
        (fun v _ ↦ ((hasDerivAt_exp_neg v).const_mul (-100)).congr_deriv (by ring))
        (fun v _ ↦ by positivity)
        (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (-100))
    refine hdom.mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div
        measurable_id).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : (1 / 100 : ℝ) < v)
    have hv_pos : 0 < v := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-v) / v ≤ Real.exp (-v) / (1 / 100 : ℝ) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hv.le
      _ = 100 * Real.exp (-v) := by ring
  have hsub_int : ∫ v in Ioc (1 / 100 : ℝ) 1, Real.exp (-v) / v ≤
      ∫ v in Ioi (1 / 100 : ℝ), Real.exp (-v) / v := by
    refine setIntegral_mono_set hint_f ?_ (Eventually.of_forall fun v hv ↦ hv.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : (1 / 100 : ℝ) < v)
    have : 0 < v := by linarith
    positivity
  have hseg_ge : Real.exp (-1) * Real.log 100 ≤
      ∫ v in Ioc (1 / 100 : ℝ) 1, Real.exp (-v) / v := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 100 : ℝ) ≤ 1)]
    have hderiv_log : ∀ v ∈ Set.uIcc (1 / 100 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-1) * Real.log u) (Real.exp (-1) / v) v := by
      rw [Set.uIcc_of_le (by norm_num)]
      intro v hv
      have hv_pos : 0 < v := by linarith [hv.1]
      convert (Real.hasDerivAt_log hv_pos.ne').const_mul (Real.exp (-1)) using 1
      ring
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-1) / v) volume (1 / 100) 1 := by
      refine (continuousOn_const.div continuousOn_id ?_).intervalIntegrable_of_Icc (by norm_num)
      intro v hv; dsimp; linarith [hv.1]
    have hint2 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-v) / v) volume (1 / 100) 1 := by
      refine ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
        ).intervalIntegrable_of_Icc (by norm_num)
      intro v hv; dsimp; linarith [hv.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hint1
    have hval : Real.exp (-1) * Real.log 1 - Real.exp (-1) * Real.log (1 / 100 : ℝ) =
        Real.exp (-1) * Real.log 100 := by
      rw [Real.log_one, mul_zero, zero_sub, one_div, Real.log_inv]
      ring
    rw [← hval, ← hftc]
    refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun v hv ↦ ?_
    have hv_pos : 0 < v := by linarith [hv.1]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv.2])) hv_pos.le
  have he_lt3 : Real.exp 1 < 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
      calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
            pow_le_pow_left₀ (by norm_num) h1 6
        _ = Real.exp ((6 : ℕ) * (-(1 / 6 : ℝ))) := (Real.exp_nat_mul _ 6).symm
        _ = Real.exp (-1) := by congr 1; norm_num
    rw [Real.exp_neg] at h6
    have hgt : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := lt_of_lt_of_le (by norm_num) h6
    have hm := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hgt (by norm_num : (0 : ℝ) < 3)) (Real.exp_pos 1)
    field_simp [(Real.exp_pos 1).ne'] at hm
    linarith
  have hexp3_lt : Real.exp 3 < 100 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [pow_three, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [h3]
    calc (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by decide)
      _ < 100 := by norm_num
  have hlog100_gt3 : 3 < Real.log 100 := by
    have h := Real.log_lt_log (Real.exp_pos 3) hexp3_lt
    rwa [Real.log_exp] at h
  have hexp_m1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) he_lt3 |> fun h ↦ by simpa [one_div] using h
  have hgt1 : 1 < Real.exp (-1) * Real.log 100 := by nlinarith
  have hexp_le1 : Real.exp (-(1 / 100 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- Sharp large-$M$ tail bound (`main.tex:853`): whenever `(2p - 1) * log(M + 1) ≥ 1`,
`‖simDiffusion hp t - projL2 M (simDiffusion hp t)‖ ≤ (e^{2T} + 2) * (M + 1)^{1/2 - p}` with
unit prefactor. -/
theorem simDiffusion_norm_sub_projL2_le_of_one_le {T p : ℝ} (hp : 1 / 2 < p)
    {M : ℕ} (hM : 1 ≤ (2 * p - 1) * Real.log ((M : ℝ) + 1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖simDiffusion hp t - projL2 M (simDiffusion hp t)‖ ≤
      (Real.exp (2 * T) + 2) * ((M : ℝ) + 1) ^ (1 / 2 - p) := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hM_ge1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM; linarith
  set xM := (2 * p - 1) * Real.log ((M : ℝ) + 1)
  have hxM_ge1 : 1 ≤ xM := hM
  have hint_exp : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Ioi xM) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (g := fun v ↦ -1 * Real.exp (-v)) (l := 0)
      (fun v _ ↦ ((hasDerivAt_exp_neg v).const_mul (-1)).congr_deriv (by ring))
      (fun v _ ↦ (Real.exp_pos _).le)
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (-1))
  have hint_f : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Ioi xM) volume := by
    refine hint_exp.mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.div
        measurable_id).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : xM < v)
    have hv1 : 1 < v := hxM_ge1.trans_lt hv
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.exp_pos _).le hv1.le
  have hint_le : ∫ v in Ioi xM, Real.exp (-v) / v ≤ ((M : ℝ) + 1) ^ (-(2 * p - 1)) := by
    calc ∫ v in Ioi xM, Real.exp (-v) / v
        ≤ ∫ v in Ioi xM, Real.exp (-v) :=
          setIntegral_mono_on hint_f hint_exp measurableSet_Ioi fun v (hv : xM < v) ↦
            div_le_self (Real.exp_pos _).le (hxM_ge1.trans hv.le)
      _ = Real.exp (-xM) := by
          have hg := incompleteGamma_nat_eq (s := 1) le_rfl (x := xM) (by linarith)
          simpa using hg
      _ = ((M : ℝ) + 1) ^ (-(2 * p - 1)) := by
          dsimp only [xM]
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
          congr 1; ring
  have hsq := (simDiffusion_norm_sub_projL2_sq_le_integral hp hM_ge1 ht).trans
    (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))
  have hrhs_sq : (Real.exp (2 * T) + 2) ^ 2 * ((M : ℝ) + 1) ^ (-(2 * p - 1)) =
      ((Real.exp (2 * T) + 2) * ((M : ℝ) + 1) ^ (1 / 2 - p)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (((M : ℝ) + 1) ^ _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)]
    congr 2; push_cast; ring
  rw [hrhs_sq] at hsq
  have hrhs_nn : 0 ≤ (Real.exp (2 * T) + 2) * ((M : ℝ) + 1) ^ (1 / 2 - p) := by positivity
  nlinarith [norm_nonneg (simDiffusion hp t - projL2 M (simDiffusion hp t))]

/-- Regularity constant for `simDiffusion hp` on `[0, T]`. -/
noncomputable def simDiffusionConst (T : ℝ) {p : ℝ} (hp : 1 / 2 < p) : ℝ :=
  (2 * Real.exp (2 * T) + 2) * max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2))

/-- `simDiffusion hp` satisfies `(S1)`–`(S3)` (`DiffusionHypotheses`) across all `M ≥ 0` on
`[0, T]` with decay sequence `δ(M) = (M + 1)^{1/2 - p}` for every `T > 0` and `p > 1 / 2`. -/
theorem diffusionHypotheses_simDiffusion {T p : ℝ} (hT : 0 < T) (hp : 1 / 2 < p) :
    DiffusionHypotheses T (simDiffusionConst T hp)
      (fun M : ℕ ↦ ((M : ℝ) + 1) ^ (1 / 2 - p)) (simDiffusion hp) := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos := simGamma_pos hp
  have hmax_pos : 0 < max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) :=
    hγ_pos.trans_le (le_max_left _ _)
  have hdec : IsDecaySeq (fun M : ℕ ↦ ((M : ℝ) + 1) ^ (1 / 2 - p)) := by
    have hscale :=
      (isScalingDecaySeq_iff.mp (isScalingDecaySeq_rpow (q := p - 1 / 2) (by linarith))).1
    convert hscale using 1
    ext M; congr 1; ring
  refine
    { pos_T := hT
      pos_C₂ := by dsimp [simDiffusionConst]; positivity
      decay := hdec
      s1 := ?_
      s2 := fun t ht s hs ↦ ?_
      s3 := fun M t ht ↦ ?_ }
  · rw [norm_simDiffusion, mul_zero, Real.exp_zero]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * T) := Real.one_le_exp (by positivity)
    dsimp only [simDiffusionConst]
    calc (1 + 2) * simGamma hp
        ≤ (2 * Real.exp (2 * T) + 2) * simGamma hp :=
          mul_le_mul_of_nonneg_right (by linarith) hγ_pos.le
      _ ≤ (2 * Real.exp (2 * T) + 2) *
            max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · rw [simDiffusion, simDiffusion, ← sub_smul, norm_smul, Real.norm_eq_abs, ← simGamma]
    have hexp_lip : |Real.exp (2 * t) - Real.exp (2 * s)| ≤ 2 * Real.exp (2 * T) * |t - s| := by
      have haux : ∀ a b : ℝ, a ≤ b → b ≤ T →
          Real.exp (2 * b) - Real.exp (2 * a) ≤ 2 * Real.exp (2 * T) * (b - a) := by
        intro a b hab hbT
        have hderiv : ∀ u ∈ Set.uIcc a b,
            HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) u :=
          fun u _ ↦ hasDerivAt_exp_const_mul 2 u
        have hint : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.exp (2 * u)) volume a b :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
            ).intervalIntegrable a b
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hconst : 2 * Real.exp (2 * T) * (b - a) =
            ∫ _ in a..b, (2 * Real.exp (2 * T)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u hu ↦
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hu.2, hbT])) zero_le_two
      rcases le_total s t with hst | hts
      · have hdiff_nn : 0 ≤ Real.exp (2 * t) - Real.exp (2 * s) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        rw [abs_of_nonneg hdiff_nn, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact haux s t hst ht.2
      · have hdiff_nn : 0 ≤ Real.exp (2 * s) - Real.exp (2 * t) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn, abs_sub_comm t s,
          abs_of_nonneg (sub_nonneg.mpr hts)]
        exact haux t s hts hs.2
    dsimp only [simDiffusionConst]
    calc |(Real.exp (2 * t) + 2) - (Real.exp (2 * s) + 2)| * simGamma hp
        = |Real.exp (2 * t) - Real.exp (2 * s)| * simGamma hp := by ring_nf
      _ ≤ (2 * Real.exp (2 * T) * |t - s|) * simGamma hp :=
          mul_le_mul_of_nonneg_right hexp_lip hγ_pos.le
      _ ≤ ((2 * Real.exp (2 * T) + 2) *
            max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2))) * |t - s| := by
          have h1 : 2 * Real.exp (2 * T) ≤ 2 * Real.exp (2 * T) + 2 := by linarith
          have h2 : simGamma hp ≤
              max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) := le_max_left _ _
          have hm := mul_le_mul h1 h2 hγ_pos.le (by positivity)
          nlinarith [abs_nonneg (t - s)]
  · rw [simDiffusion, projL2_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq_tail := norm_simBasisVec_sub_projL2_sq_le hp M
    have hlog_ge2 : Real.log 2 ≤ Real.log ((M : ℝ) + 2) :=
      Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hsq_le2 : ‖simBasisVec hp - projL2 M (simBasisVec hp)‖ ^ 2 ≤
        ((1 / Real.sqrt ((2 * p - 1) * Real.log 2)) * ((M : ℝ) + 1) ^ (1 / 2 - p)) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos h2p hlog2).le,
        ← Real.rpow_natCast (((M : ℝ) + 1) ^ _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1),
        show (1 / 2 - p) * ((2 : ℕ) : ℝ) = -(2 * p - 1) by push_cast; ring, one_div]
      refine hsq_tail.trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (mul_pos h2p hlog2) (mul_le_mul_of_nonneg_left hlog_ge2 h2p.le))
        (by positivity)
    have htail_le : ‖simBasisVec hp - projL2 M (simBasisVec hp)‖ ≤
        (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) * ((M : ℝ) + 1) ^ (1 / 2 - p) := by
      have hrhs_nn : 0 ≤ (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) *
          ((M : ℝ) + 1) ^ (1 / 2 - p) := by positivity
      nlinarith [norm_nonneg (simBasisVec hp - projL2 M (simBasisVec hp))]
    have hexp_le : Real.exp (2 * t) + 2 ≤ 2 * Real.exp (2 * T) + 2 := by
      have h1 : Real.exp (2 * t) ≤ Real.exp (2 * T) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      linarith [Real.exp_pos (2 * T)]
    dsimp only [simDiffusionConst]
    calc (Real.exp (2 * t) + 2) * ‖simBasisVec hp - projL2 M (simBasisVec hp)‖
        ≤ (2 * Real.exp (2 * T) + 2) *
            ((1 / Real.sqrt ((2 * p - 1) * Real.log 2)) * ((M : ℝ) + 1) ^ (1 / 2 - p)) :=
          mul_le_mul hexp_le htail_le (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.exp (2 * T) + 2) *
            max (simGamma hp) (1 / Real.sqrt ((2 * p - 1) * Real.log 2)) *
            ((M : ℝ) + 1) ^ (1 / 2 - p) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)

/-- Closed-form expression for $\mathcal{C}_{noneq}$ in the Section 5.2 model (`main.tex:866`):
`constNoneq T (simDiffusion hp) = (1 / √6) * ((1 / 2) * e^{2T} - 1 / 2 + 2 * T) * simGamma hp`. -/
theorem constNoneq_simDiffusion {T p : ℝ} (hp : 1 / 2 < p) :
    constNoneq T (simDiffusion hp) =
      (1 / Real.sqrt 6) * ((1 / 2 : ℝ) * Real.exp (2 * T) - 1 / 2 + 2 * T) * simGamma hp := by
  rw [constNoneq_def]
  simp_rw [norm_simDiffusion]
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun u : ℝ ↦ ((1 / 2 : ℝ) * Real.exp (2 * u) + 2 * u) * simGamma hp)
        ((Real.exp (2 * t) + 2) * simGamma hp) t := by
    intro t _
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (2 * u)) (Real.exp (2 * t)) t :=
      ((hasDerivAt_exp_const_mul 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (mul_one 2)
    exact (hd1.add hd2).mul_const (simGamma hp)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.exp (2 * t) + 2) * simGamma hp) volume 0 T :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
      ).mul continuous_const).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero, add_zero]
  ring

/-- Closed-form expression for $\mathcal{C}_{eq}$ in the Section 5.2 model (`main.tex:862`):
`constEq T (simDiffusion hp) = √(T / 6) * √((1/4) e^{4T} + 2 e^{2T} - 9/4 + 4T) * simGamma hp`
for `T ≥ 0`. -/
theorem constEq_simDiffusion {T p : ℝ} (hT : 0 ≤ T) (hp : 1 / 2 < p) :
    constEq T (simDiffusion hp) =
      Real.sqrt (T / 6) *
        Real.sqrt ((1 / 4 : ℝ) * Real.exp (4 * T) + 2 * Real.exp (2 * T) - 9 / 4 + 4 * T) *
          simGamma hp := by
  rw [constEq_def]
  simp_rw [norm_simDiffusion, mul_pow]
  let G (u : ℝ) : ℝ := (1 / 4 : ℝ) * Real.exp (4 * u) + 2 * Real.exp (2 * u) + 4 * u
  have hderiv0 : ∀ t ∈ Set.uIcc 0 T, HasDerivAt G ((Real.exp (2 * t) + 2) ^ 2) t := by
    intro t _
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.exp (4 * u)) (Real.exp (4 * t)) t :=
      ((hasDerivAt_exp_const_mul 4 t).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * Real.exp (2 * u)) (4 * Real.exp (2 * t)) t :=
      ((hasDerivAt_exp_const_mul 2 t).const_mul 2).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun u : ℝ ↦ (4 : ℝ) * u) 4 t :=
      ((hasDerivAt_id' t).const_mul 4).congr_deriv (mul_one 4)
    have hexp4 : (Real.exp (2 * t)) ^ 2 = Real.exp (4 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    exact ((hd1.add hd2).add hd3 : HasDerivAt G _ t).congr_deriv (by rw [← hexp4]; ring)
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun u : ℝ ↦ G u * (simGamma hp) ^ 2)
        ((Real.exp (2 * t) + 2) ^ 2 * (simGamma hp) ^ 2) t :=
    fun t ht ↦ (hderiv0 t ht).mul_const ((simGamma hp) ^ 2)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (Real.exp (2 * t) + 2) ^ 2 * (simGamma hp) ^ 2) volume 0 T :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
      ).pow 2).mul continuous_const).intervalIntegrable 0 T
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (Real.exp (2 * t) + 2) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hftc0 : ∫ t in (0 : ℝ)..T, (Real.exp (2 * t) + 2) ^ 2 =
      (1 / 4 : ℝ) * Real.exp (4 * T) + 2 * Real.exp (2 * T) - 9 / 4 + 4 * T := by
    have hint0 : IntervalIntegrable (fun t : ℝ ↦ (Real.exp (2 * t) + 2) ^ 2) volume 0 T :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
        ).pow 2).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 hint0]
    dsimp only [G]
    simp only [mul_zero, Real.exp_zero, add_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hval : G T * (simGamma hp) ^ 2 - G 0 * (simGamma hp) ^ 2 =
      ((1 / 4 : ℝ) * Real.exp (4 * T) + 2 * Real.exp (2 * T) - 9 / 4 + 4 * T) *
        (simGamma hp) ^ 2 := by
    dsimp only [G]
    simp only [mul_zero, Real.exp_zero, add_zero]
    ring
  rw [hval, Real.sqrt_mul (hftc0 ▸ hint_nn), Real.sqrt_sq (simGamma_pos hp).le, mul_assoc]

/-- Strict asymptotic benefit `constNoneq T (simDiffusion hp) < constEq T (simDiffusion hp)` for
every `T > 0` and `p > 1 / 2` (so the asymptotic error ratio
$\mathcal{C}_{noneq} / \mathcal{C}_{eq}$ in Section 5.2 is strictly less than `1`,
`main.tex:862-873`). -/
theorem constNoneq_lt_constEq_simDiffusion {T p : ℝ} (hT : 0 < T) (hp : 1 / 2 < p) :
    constNoneq T (simDiffusion hp) < constEq T (simDiffusion hp) := by
  let f (t : ℝ) : ℝ := Real.exp (2 * t) + 2
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  let I1 : ℝ := ∫ t in (0 : ℝ)..T, f t
  let I2 : ℝ := ∫ t in (0 : ℝ)..T, (f t) ^ 2
  let c : ℝ := I1 / T
  have hint_var : IntervalIntegrable (fun t : ℝ ↦ (f t - c) ^ 2) volume 0 T :=
    ((hf_cont.sub continuous_const).pow 2).intervalIntegrable 0 T
  -- Strict positivity of ∫_0^T (f t - c)^2 dt since f 0 = 3 < e^{2T} + 2 = f T:
  have hvar_pos : 0 < ∫ t in (0 : ℝ)..T, (f t - c) ^ 2 := by
    let gap : ℝ := (Real.exp (2 * T) - 1) / 2
    have hgap_pos : 0 < gap :=
      div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))) zero_lt_two
    let L : ℝ := 2 * Real.exp (2 * T)
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hf_lip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |f t - f s| ≤ L * |t - s| := by
      intro s hs t ht
      dsimp only [f]
      rw [show (Real.exp (2 * t) + 2) - (Real.exp (2 * s) + 2) =
        Real.exp (2 * t) - Real.exp (2 * s) by ring]
      have haux : ∀ a b : ℝ, a ≤ b → b ≤ T → Real.exp (2 * b) - Real.exp (2 * a) ≤ L * (b - a) := by
        intro a b hab hbT
        have hderiv : ∀ u ∈ Set.uIcc a b,
            HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) u :=
          fun u _ ↦ hasDerivAt_exp_const_mul 2 u
        have hint : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.exp (2 * u)) volume a b :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
            ).intervalIntegrable a b
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hconst : L * (b - a) = ∫ _ in a..b, L := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u hu ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2, hbT])) zero_le_two
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
          abs_of_nonneg (sub_nonneg.mpr hst)]
        exact haux s t hst ht.2
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
          abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact haux t s hts hs.2
    let r : ℝ := min (T / 2) (gap / (2 * L))
    have hr_pos : 0 < r := lt_min (half_pos hT) (div_pos hgap_pos (mul_pos two_pos hL_pos))
    have hr_T : r ≤ T := (min_le_left _ _).trans (by linarith)
    have hLr : L * r ≤ gap / 2 := by
      have h1 : r ≤ gap / (2 * L) := min_le_right _ _
      calc L * r ≤ L * (gap / (2 * L)) := mul_le_mul_of_nonneg_left h1 hL_pos.le
        _ = gap / 2 := by field_simp [hL_pos.ne']
    have hcases : gap ≤ |f 0 - c| ∨ gap ≤ |f T - c| := by
      by_contra hboth
      push Not at hboth
      have hdiff : f T - f 0 = 2 * gap := by
        dsimp only [f, gap]; simp [mul_zero, Real.exp_zero]; ring
      have htri : |f T - f 0| ≤ |f T - c| + |f 0 - c| := by
        calc |f T - f 0| = |(f T - c) - (f 0 - c)| := by ring_nf
          _ ≤ |f T - c| + |f 0 - c| := abs_sub _ _
      rw [hdiff, abs_of_pos (mul_pos two_pos hgap_pos)] at htri
      linarith
    rcases hcases with h0_gap | hT_gap
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_var.mono_set (by
          rw [Set.uIcc_of_le hr_pos.le, Set.uIcc_of_le hT.le]
          exact Icc_subset_Icc_right hr_T))
        (hint_var.mono_set (by
          rw [Set.uIcc_of_le hr_T, Set.uIcc_of_le hT.le]
          exact Icc_subset_Icc_left hr_pos.le))).symm
      rw [hsplit]
      have hright_nn : 0 ≤ ∫ t in r..T, (f t - c) ^ 2 :=
        intervalIntegral.integral_nonneg hr_T fun _ _ ↦ sq_nonneg _
      have hleft_ge : r * (gap / 2) ^ 2 ≤ ∫ t in (0 : ℝ)..r, (f t - c) ^ 2 := by
        have hconst : r * (gap / 2) ^ 2 = ∫ _ in (0 : ℝ)..r, (gap / 2) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hr_pos.le intervalIntegrable_const
          (hint_var.mono_set (by
            rw [Set.uIcc_of_le hr_pos.le, Set.uIcc_of_le hT.le]
            exact Icc_subset_Icc_right hr_T))
          fun t ht ↦ ?_
        have hlip := hf_lip 0 ⟨le_rfl, hT.le⟩ t ⟨ht.1, ht.2.trans hr_T⟩
        rw [sub_zero, abs_of_nonneg ht.1] at hlip
        have habs_ge : gap / 2 ≤ |f t - c| := by
          have htri : |f 0 - c| ≤ |f t - c| + |f t - f 0| := by
            calc |f 0 - c| = |(f t - c) - (f t - f 0)| := by ring_nf
              _ ≤ |f t - c| + |f t - f 0| := abs_sub _ _
          have hlt_r : L * t ≤ L * r := mul_le_mul_of_nonneg_left ht.2 hL_pos.le
          linarith
        calc (gap / 2) ^ 2 ≤ |f t - c| ^ 2 := pow_le_pow_left₀ (by positivity) habs_ge 2
          _ = (f t - c) ^ 2 := sq_abs _
      linarith [mul_pos hr_pos (pow_pos (half_pos hgap_pos) 2)]
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := T - r) (c := T)
        (hint_var.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT.le]
          exact Icc_subset_Icc_right (by linarith)))
        (hint_var.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT.le]
          exact Icc_subset_Icc_left (by linarith)))).symm
      rw [hsplit]
      have hleft_nn : 0 ≤ ∫ t in (0 : ℝ)..(T - r), (f t - c) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hright_ge : r * (gap / 2) ^ 2 ≤ ∫ t in (T - r)..T, (f t - c) ^ 2 := by
        have hconst : r * (gap / 2) ^ 2 = ∫ _ in (T - r)..T, (gap / 2) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hint_var.mono_set (by
            rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hT.le]
            exact Icc_subset_Icc_left (by linarith)))
          fun t ht ↦ ?_
        have hlip := hf_lip T ⟨hT.le, le_rfl⟩ t ⟨by linarith [ht.1], ht.2⟩
        rw [show |t - T| = T - t from by
          rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [ht.2])] at hlip
        have habs_ge : gap / 2 ≤ |f t - c| := by
          have htri : |f T - c| ≤ |f t - c| + |f t - f T| := by
            calc |f T - c| = |(f t - c) - (f t - f T)| := by ring_nf
              _ ≤ |f t - c| + |f t - f T| := abs_sub _ _
          have hlt_r : L * (T - t) ≤ L * r :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL_pos.le
          linarith
        calc (gap / 2) ^ 2 ≤ |f t - c| ^ 2 := pow_le_pow_left₀ (by positivity) habs_ge 2
          _ = (f t - c) ^ 2 := sq_abs _
      linarith [mul_pos hr_pos (pow_pos (half_pos hgap_pos) 2)]
  -- Expand ∫_0^T (f t - c)^2 dt = I2 - I1^2 / T to get I1^2 < T * I2:
  have hint1 : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 T :=
    (hf_cont.pow 2).intervalIntegrable 0 T
  have hexp_var : ∫ t in (0 : ℝ)..T, (f t - c) ^ 2 = I2 - I1 ^ 2 / T := by
    have hfn : (fun t : ℝ ↦ (f t - c) ^ 2) = fun t ↦ ((f t) ^ 2 - (2 * c) * f t) + c ^ 2 := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [I1, I2, c]
    field_simp [hT.ne']
    ring
  have hcs_strict : I1 ^ 2 < T * I2 := by
    have h1 : I1 ^ 2 / T < I2 := by linarith [hvar_pos, hexp_var]
    linarith [(div_lt_iff₀ hT).mp h1]
  have hI1_eq : ∫ t in (0 : ℝ)..T, ‖simDiffusion hp t‖ = I1 * simGamma hp := by
    simp_rw [norm_simDiffusion]
    dsimp only [I1, f]
    rw [intervalIntegral.integral_mul_const]
  have hI2_eq : ∫ t in (0 : ℝ)..T, ‖simDiffusion hp t‖ ^ 2 = I2 * (simGamma hp) ^ 2 := by
    simp_rw [norm_simDiffusion, mul_pow]
    dsimp only [I2, f]
    rw [intervalIntegral.integral_mul_const]
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hγ_pos := simGamma_pos hp
  rw [constNoneq_def, constEq_def, hI1_eq, hI2_eq,
    Real.sqrt_mul hI2_nn, Real.sqrt_sq hγ_pos.le]
  have hsq_lt : ((1 / Real.sqrt 6) * I1) ^ 2 < (Real.sqrt (T / 6) * Real.sqrt I2) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hI2_nn]
    linarith
  have hlhs_lt : (1 / Real.sqrt 6) * I1 < Real.sqrt (T / 6) * Real.sqrt I2 := by
    have hrhs_nn : 0 ≤ Real.sqrt (T / 6) * Real.sqrt I2 := by positivity
    have hI1_nn : 0 ≤ I1 :=
      intervalIntegral.integral_nonneg hT.le fun t _ ↦ by dsimp [f]; positivity
    nlinarith
  calc (1 / Real.sqrt 6) * (I1 * simGamma hp)
      = ((1 / Real.sqrt 6) * I1) * simGamma hp := by ring
    _ < (Real.sqrt (T / 6) * Real.sqrt I2) * simGamma hp :=
        mul_lt_mul_of_pos_right hlhs_lt hγ_pos
    _ = Real.sqrt (T / 6) * (Real.sqrt I2 * simGamma hp) := by ring

/-- Concrete Section 5.2 truncation sequence $M_n = \lceil (n + 1)^{1.28} \rceil$
(`main.tex:855`, where $p = 0.9$, $1 / (2p - 1) = 5 / 4 = 1.25$, and $\varepsilon = 0.03$). -/
noncomputable def simTruncation (n : ℕ) : ℕ :=
  ⌈((n : ℝ) + 1) ^ (32 / 25 : ℝ)⌉₊

/-- Admissibility `simTruncation ∈ admissibleTruncations (fun M ↦ (M + 1)^{1/2 - 9/10})`
(`main.tex:855`). -/
theorem simTruncation_mem_admissible :
    simTruncation ∈ admissibleTruncations (fun M : ℕ ↦ ((M : ℝ) + 1) ^ (1 / 2 - (9 / 10 : ℝ))) := by
  rw [mem_admissibleTruncations_iff]
  have htop_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (32 / 25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 32 / 25)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨fun i j hij ↦ Nat.ceil_mono (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by norm_num)), ?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [htop_r.eventually_ge_atTop (K : ℝ)] with n hge
    rw [simTruncation]
    exact Nat.cast_le.mp (hge.trans (Nat.le_ceil _))
  · have hdom : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 250 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 250)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hdom
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hM_ge : ((n : ℝ) + 1) ^ (32 / 25 : ℝ) ≤ (simTruncation n : ℝ) + 1 := by
      rw [simTruncation]
      exact (Nat.le_ceil _).trans (by linarith)
    have hdec_le : ((simTruncation n : ℝ) + 1) ^ (1 / 2 - (9 / 10 : ℝ)) ≤
        (((n : ℝ) + 1) ^ (32 / 25 : ℝ)) ^ (-(2 / 5 : ℝ)) := by
      rw [show (1 / 2 : ℝ) - 9 / 10 = -(2 / 5 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn1_pos (32 / 25 : ℝ))
          (2 / 5 : ℝ))
        (Real.rpow_le_rpow (by positivity) hM_ge (by norm_num))
    calc Real.sqrt (n : ℝ) * ((simTruncation n : ℝ) + 1) ^ (1 / 2 - (9 / 10 : ℝ))
        ≤ Real.sqrt ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (32 / 25 : ℝ)) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) hdec_le (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ ((32 / 25 : ℝ) * (-(2 / 5 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_mul hn1_pos.le]
      _ = ((n : ℝ) + 1) ^ (-(3 / 250 : ℝ)) := by
          rw [← Real.rpow_add hn1_pos]; congr 1; norm_num

/-- End-to-end instantiation of the Section 4.1 and Section 4.2 optimal algorithms on the concrete
Section 5.2 benchmark SDE (`T = 3 / 2`, `x₀ = 9 / 10`, `p = 9 / 10`, `ε_n = (n + 1)^{-1/4}`,
`M_n = ⌈(n + 1)^{1.28}⌉₊`), establishing both asymptotic equivalences and strict asymptotic
superiority of `adaptiveEulerMethod` over `equidistantEulerMethod`. -/
theorem simModel_adaptive_and_equidistant_asympEq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) :
    let hp : (1 / 2 : ℝ) < 9 / 10 := by norm_num
    let hT : (0 : ℝ) < 3 / 2 := by norm_num
    let ha := driftHypotheses_simDrift hT
    let hσ := diffusionHypotheses_simDiffusion hT hp
    let hε := isStepControlSeq_defaultStepControlSeq
    let hM := simTruncation_mem_admissible
    let alg_ad := adaptiveEulerMethod hW ha hσ (9 / 10) hε simTruncation hM
    let alg_eq := equidistantEulerMethod hW ha hσ (9 / 10) simTruncation hM
    AsympEq
      (fun n ↦ Real.sqrt (methodCost (3 / 2) (simDiffusion hp) alg_ad n) *
        l2ProcessNorm P (3 / 2)
          (fun t ω ↦ sol ℱ W P (3 / 2) simDrift (simDiffusion hp) (9 / 10) t ω -
            alg_ad.eval n t ω))
      (fun n ↦ Real.sqrt (simTruncation n : ℝ) * constNoneq (3 / 2) (simDiffusion hp)) ∧
    AsympEq
      (fun n ↦ Real.sqrt (methodCost (3 / 2) (simDiffusion hp) alg_eq n) *
        l2ProcessNorm P (3 / 2)
          (fun t ω ↦ sol ℱ W P (3 / 2) simDrift (simDiffusion hp) (9 / 10) t ω -
            alg_eq.eval n t ω))
      (fun n ↦ Real.sqrt (simTruncation n : ℝ) * constEq (3 / 2) (simDiffusion hp)) ∧
    constNoneq (3 / 2) (simDiffusion hp) < constEq (3 / 2) (simDiffusion hp) := by
  intro hp hT ha hσ hε hM alg_ad alg_eq
  have hσ_ne : ∃ t ∈ Icc (0 : ℝ) (3 / 2), simDiffusion hp t ≠ 0 := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, fun h0 ↦ ?_⟩
    have hn0 : ‖simDiffusion hp 0‖ = 0 := by rw [h0, norm_zero]
    rw [norm_simDiffusion] at hn0
    have : 0 < (Real.exp (2 * (0 : ℝ)) + 2) * simGamma hp :=
      mul_pos (by positivity) (simGamma_pos hp)
    linarith
  exact ⟨adaptiveEulerMethod_asympEq hW ha hσ (9 / 10) hσ_ne hε simTruncation hM,
    equidistantEulerMethod_asympEq hW ha hσ (9 / 10) hσ_ne simTruncation hM,
    constNoneq_lt_constEq_simDiffusion hT hp⟩

end SimulationBenchmark

/-! ### Section 2: Second independent nonlinear benchmark family -/

section NonlinearOscillatoryModel

/-- Smooth non-affine drift $a(t, x) = -x + \sin(t + x)$ with non-vanishing second spatial
derivative $\partial_{xx} a(t, x) = -\sin(t + x)$. -/
noncomputable def dampedSinDrift (t x : ℝ) : ℝ :=
  -x + Real.sin (t + x)

private lemma deriv_dampedSinDrift (t x : ℝ) :
    deriv (dampedSinDrift t) x = -1 + Real.cos (t + x) := by
  have hd : HasDerivAt (dampedSinDrift t) (-1 + Real.cos (t + x) * 1) x :=
    (hasDerivAt_id' x).neg.add (((hasDerivAt_id' x).const_add t).sin)
  simpa using hd.deriv

private lemma deriv2_dampedSinDrift (t x : ℝ) :
    deriv (deriv (dampedSinDrift t)) x = -Real.sin (t + x) := by
  have heq : deriv (dampedSinDrift t) = fun y ↦ -1 + Real.cos (t + y) := by
    ext y; exact deriv_dampedSinDrift t y
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ -1 + Real.cos (t + y)) (0 + -Real.sin (t + x) * 1) x :=
    (hasDerivAt_const x (-1)).add (((hasDerivAt_id x).const_add t).cos)
  simpa using hd.deriv

/-- `dampedSinDrift` satisfies `DriftHypotheses T 2 dampedSinDrift` for every horizon `T > 0`. -/
theorem driftHypotheses_dampedSinDrift {T : ℝ} (hT : 0 < T) :
    DriftHypotheses T 2 dampedSinDrift where
  pos_T := hT
  pos_C₁ := zero_lt_two
  cont_uncurry :=
    (continuous_snd.neg.add
      (Real.continuous_sin.comp (continuous_fst.add continuous_snd))).continuousOn
  contDiff_x _ _ :=
    contDiff_id.neg.add (Real.contDiff_sin.comp (contDiff_const.add contDiff_id))
  cont_deriv_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (dampedSinDrift p.1) p.2) =
        fun p ↦ -1 + Real.cos (p.1 + p.2) := by
      ext p; exact deriv_dampedSinDrift p.1 p.2
    rw [heq]
    exact (continuous_const.add
      (Real.continuous_cos.comp (continuous_fst.add continuous_snd))).continuousOn
  cont_deriv2_x := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (dampedSinDrift p.1)) p.2) =
        fun p ↦ -Real.sin (p.1 + p.2) := by
      ext p; exact deriv2_dampedSinDrift p.1 p.2
    rw [heq]
    exact (Real.continuous_sin.comp (continuous_fst.add continuous_snd)).neg.continuousOn
  a1 t _ s _ x := by
    dsimp only [dampedSinDrift]
    rw [show (-x + Real.sin (t + x)) - (-x + Real.sin (s + x)) =
      Real.sin (t + x) - Real.sin (s + x) by ring]
    calc |Real.sin (t + x) - Real.sin (s + x)|
        ≤ |(t + x) - (s + x)| := Real.abs_sin_sub_sin_le _ _
      _ = 1 * |t - s| := by rw [show (t + x) - (s + x) = t - s by ring, one_mul]
      _ ≤ 2 * (1 + |x|) * |t - s| :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) (abs_nonneg _)
  a2 t _ := by
    dsimp only [dampedSinDrift]
    simp only [neg_zero, zero_add, add_zero]
    exact (Real.abs_sin_le_one t).trans (by norm_num)
  a3 t _ x y := by
    dsimp only [dampedSinDrift]
    have hsplit : (-x + Real.sin (t + x)) - (-y + Real.sin (t + y)) =
        -(x - y) + (Real.sin (t + x) - Real.sin (t + y)) := by ring
    rw [hsplit]
    calc |-(x - y) + (Real.sin (t + x) - Real.sin (t + y))|
        ≤ |-(x - y)| + |Real.sin (t + x) - Real.sin (t + y)| := abs_add_le _ _
      _ ≤ |x - y| + |(t + x) - (t + y)| := by
          rw [abs_neg]; exact add_le_add le_rfl (Real.abs_sin_sub_sin_le _ _)
      _ = 2 * |x - y| := by rw [show (t + x) - (t + y) = x - y by ring]; ring
  a4 t _ x y := by
    rw [deriv_dampedSinDrift, deriv_dampedSinDrift,
      show (-1 + Real.cos (t + x)) - (-1 + Real.cos (t + y)) =
        Real.cos (t + x) - Real.cos (t + y) by ring]
    calc |Real.cos (t + x) - Real.cos (t + y)|
        ≤ |(t + x) - (t + y)| := Real.abs_cos_sub_cos_le _ _
      _ = 1 * |x - y| := by rw [show (t + x) - (t + y) = x - y by ring, one_mul]
      _ ≤ 2 * |x - y| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- Non-separable infinite-dimensional diffusion $\sigma_i(t) = \cos(t + i) / 2^i \in \ell^2$. -/
noncomputable def oscillatoryDiffusion (t : ℝ) : SeqL2 :=
  ⟨fun i : ℕ ↦ Real.cos (t + (i : ℝ)) / (2 : ℝ) ^ i, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, div_pow]
    calc (Real.cos (t + (i : ℝ))) ^ 2 / ((2 : ℝ) ^ i) ^ 2
        ≤ 1 / ((2 : ℝ) ^ i) ^ 2 :=
          div_le_div_of_nonneg_right (Real.cos_sq_le_one _) (by positivity)
      _ = (1 / 4 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul, one_div, ← inv_pow]
          congr 1; norm_num⟩

/-- `oscillatoryDiffusion` satisfies `DiffusionHypotheses T 2 (fun k ↦ (1/2)^k)` for every horizon
`T > 0`. -/
theorem diffusionHypotheses_oscillatoryDiffusion {T : ℝ} (hT : 0 < T) :
    DiffusionHypotheses T 2 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) oscillatoryDiffusion := by
  have hdec : IsDecaySeq (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
    rw [isDecaySeq_iff]
    refine ⟨fun k ↦ by positivity,
      strictAnti_nat_of_succ_lt fun k ↦ ?_,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hgeom_sum (k N : ℕ) :
      ∑ j ∈ range N, (1 / 4 : ℝ) ^ (k + j) ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have htel : ∑ j ∈ range N, (1 / 4 : ℝ) ^ (k + j) =
        (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k * (1 - (1 / 4 : ℝ) ^ N) := by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_add, pow_add, pow_one]; ring
    rw [htel]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]
  have htail_sq (k : ℕ) (t : ℝ) :
      ‖oscillatoryDiffusion t - projL2 k (oscillatoryDiffusion t)‖ ^ 2 ≤
        4 * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [seqL2_norm_sq_eq_tsum]
    refine (summable_seqL2_sq _).tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ i ∈ range N,
            ‖(oscillatoryDiffusion t - projL2 k (oscillatoryDiffusion t) : SeqL2) i‖ ^ (2 : ℝ)
        ≤ ∑ i ∈ range (k + N),
            ‖(oscillatoryDiffusion t - projL2 k (oscillatoryDiffusion t) : SeqL2) i‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_add_left N k)) fun _ _ _ ↦ by positivity
      _ ≤ ∑ j ∈ range N, (1 / 4 : ℝ) ^ (k + j) := by
          rw [Finset.sum_range_add]
          have hpre : ∑ i ∈ range k,
              ‖(oscillatoryDiffusion t - projL2 k (oscillatoryDiffusion t) : SeqL2) i‖ ^
                (2 : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
            change (oscillatoryDiffusion t i - projL2 k (oscillatoryDiffusion t) i) ^ 2 = 0
            rw [projL2_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h,
              sub_self, zero_pow two_ne_zero]
          rw [hpre, zero_add]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
          change (oscillatoryDiffusion t (k + j) -
            projL2 k (oscillatoryDiffusion t) (k + j)) ^ 2 ≤ _
          rw [projL2_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Nat.le_add_right k j)), sub_zero]
          change (Real.cos (t + ((k + j : ℕ) : ℝ)) / (2 : ℝ) ^ (k + j)) ^ 2 ≤ _
          rw [div_pow]
          calc (Real.cos (t + ((k + j : ℕ) : ℝ))) ^ 2 / ((2 : ℝ) ^ (k + j)) ^ 2
              ≤ 1 / ((2 : ℝ) ^ (k + j)) ^ 2 :=
                div_le_div_of_nonneg_right (Real.cos_sq_le_one _) (by positivity)
            _ = (1 / 4 : ℝ) ^ (k + j) := by
                rw [← pow_mul, mul_comm (k + j) 2, pow_mul, one_div, ← inv_pow]
                congr 1; norm_num
      _ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := hgeom_sum k N
      _ ≤ 4 * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          have hp4 : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; congr 1; norm_num
          rw [hp4]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  refine
    { pos_T := hT
      pos_C₂ := zero_lt_two
      decay := hdec
      s1 := ?_
      s2 := fun t _ s _ ↦ ?_
      s3 := fun k t _ ↦ ?_ }
  · have h0 := htail_sq 0 0
    rw [projL2_zero, sub_zero, pow_zero, one_pow, mul_one] at h0
    nlinarith [norm_nonneg (oscillatoryDiffusion 0)]
  · have hsq_le : ‖oscillatoryDiffusion t - oscillatoryDiffusion s‖ ^ 2 ≤ (2 * |t - s|) ^ 2 := by
      rw [seqL2_norm_sq_eq_tsum]
      refine (summable_seqL2_sq _).tsum_le_of_sum_range_le fun N ↦ ?_
      calc ∑ i ∈ range N,
              ‖(oscillatoryDiffusion t - oscillatoryDiffusion s : SeqL2) i‖ ^ (2 : ℝ)
          ≤ ∑ i ∈ range N, |t - s| ^ 2 * (1 / 4 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
            change (Real.cos (t + (i : ℝ)) / (2 : ℝ) ^ i -
              Real.cos (s + (i : ℝ)) / (2 : ℝ) ^ i) ^ 2 ≤ _
            rw [← sub_div, div_pow]
            have hcos : (Real.cos (t + (i : ℝ)) - Real.cos (s + (i : ℝ))) ^ 2 ≤ |t - s| ^ 2 := by
              have h1 := Real.abs_cos_sub_cos_le (t + (i : ℝ)) (s + (i : ℝ))
              rw [show (t + (i : ℝ)) - (s + (i : ℝ)) = t - s by ring] at h1
              calc (Real.cos (t + (i : ℝ)) - Real.cos (s + (i : ℝ))) ^ 2
                  = |Real.cos (t + (i : ℝ)) - Real.cos (s + (i : ℝ))| ^ 2 := (sq_abs _).symm
                _ ≤ |t - s| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            calc (Real.cos (t + (i : ℝ)) - Real.cos (s + (i : ℝ))) ^ 2 / ((2 : ℝ) ^ i) ^ 2
                ≤ |t - s| ^ 2 / ((2 : ℝ) ^ i) ^ 2 :=
                  div_le_div_of_nonneg_right hcos (by positivity)
              _ = |t - s| ^ 2 * (1 / 4 : ℝ) ^ i := by
                  rw [div_eq_mul_inv, ← pow_mul, mul_comm i 2, pow_mul, ← inv_pow]
                  congr 2; norm_num
        _ = |t - s| ^ 2 * ∑ i ∈ range N, (1 / 4 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
        _ ≤ |t - s| ^ 2 * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (by simpa using hgeom_sum 0 N) (sq_nonneg _)
        _ ≤ (2 * |t - s|) ^ 2 := by nlinarith [sq_nonneg |t - s|]
    nlinarith [norm_nonneg (oscillatoryDiffusion t - oscillatoryDiffusion s), abs_nonneg (t - s)]
  · have hsq := htail_sq k t
    have hrhs : 4 * ((1 / 2 : ℝ) ^ k) ^ 2 = (2 * (1 / 2 : ℝ) ^ k) ^ 2 := by ring
    rw [hrhs] at hsq
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
    nlinarith [norm_nonneg (oscillatoryDiffusion t - projL2 k (oscillatoryDiffusion t))]

end NonlinearOscillatoryModel

end Papers.arxiv_2303_13171
