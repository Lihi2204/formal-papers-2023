module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2303_02502.ParabolicScheme
public import Papers.arxiv_2303_02502.ScalarInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CFL Stability, Spatially Continuous Scheme, and `L^\infty` Contraction Helpers

CFL stability condition `\textup{(A_{CFL})}`, non-circular time-step constant `\tilde{K}_2`,
near-`1` verbatim CFL counterexample, spatially continuous explicit scheme `\eqref{scheme8}`,
and `L^\infty` contraction helpers for the fractional `p`-Laplacian parabolic scheme (`p > 2`).

## Main declarations
* `unitBump`, `bumpKernelConst`, `timeStepDerivConst`,
  `cflConst`, `cflBound`, `IsCFLAdmissible`,
  `not_cfl_verbatim_near_one`, `relation_cfl_tau`,
  `cfl_mul_weightMomentScale_deriv_le`, `cfl_mul_rpow_le`.
* `IsSpaceSchemeSol`, `spaceSchemeSol`,
  `spaceSchemeSol_comp_gridPoint_eq_gridSchemeSol`,
  `spaceSchemeSol_time_shift`.
* `pLaplaceVec_sub_eq_mul_of_mem_uIcc`,
  `summable_discreteNonlocalOp`, `tsum_split_unit_ball_le`,
  `discreteNonlocalOp_sub_contraction`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  `\label{as:cfl}`, `\label{Equi 1}`.

## Formalization notes
* **CFL near `r = 1⁻`**: For `a \ge sp / (p - 1)`, the verbatim bound
  `\tau \le K_{s,p,d} r^a / |\log r|` allows `\tau` to exceed stability thresholds as `r \to 1⁻`
  because `|\log r| \to 0` (`not_cfl_verbatim_near_one`). Restricting `r \in (0, e⁻¹]`
  ensures `|\log r| \ge 1`, `S_\nu(r) \ge 1`, and `\tau < 1`.
* **Circularity of `\tilde{K}_2`**: Defining
  `timeStepDerivConst` directly from `(s, p, d, a, u₀)` via `weightSumConst`, `dataConst a u₀`,
  and `bumpKernelConst d` breaks the mutual dependency between `K_{s,p,d}` and `\tilde{K}_2`.
* **Joint CFL in `\label{Equi 1}` (`spaceSchemeSol_sub_le`)**: Continuous dependence compares two
  solutions `U, V` via `|\eta_\beta|^{p-2} \le |\Delta U_\beta|^{p-2} + |\Delta V_\beta|^{p-2}`,
  requiring `IsCFLAdmissible` for both `(u₀, f)` and `(v₀, g)` so each half sums to `\le 1 / 2`.
-/

@[expose] public section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2303_02502

open TauCeti TauCeti.PDE

/-! ### Section 1: Non-Circular CFL Constants, Admissibility, and Scaling Inequalities -/

section CFLCondition

/-- Canonical normalized-scale unit bump function on `EuclideanSpace ℝ (Fin d)` with inner radius
`1 / 2` and outer radius `1`. -/
def unitBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem unitBump_def (d : ℕ) : unitBump d = ⟨1 / 2, 1, by norm_num, by norm_num⟩ := rfl

/-- Pure dimension-dependent mollifier kernel constant `K_d \ge 2` derived from `unitBump d`. -/
def bumpKernelConst (d : ℕ) : ℝ :=
  max 2 (2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) *
    max (iteratedFDerivSupNorm 1 (Metric.ball 0 5) ((unitBump d).normed volume))
      (iteratedFDerivSupNorm 2 (Metric.ball 0 5) ((unitBump d).normed volume)))

theorem bumpKernelConst_def (d : ℕ) :
    bumpKernelConst d = max 2
      (2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) *
        max (iteratedFDerivSupNorm 1 (Metric.ball 0 5) ((unitBump d).normed volume))
          (iteratedFDerivSupNorm 2 (Metric.ball 0 5) ((unitBump d).normed volume))) := rfl

/-- Unconditional lower bound `2 ≤ bumpKernelConst d`. -/
theorem two_le_bumpKernelConst (d : ℕ) : 2 ≤ bumpKernelConst d := by
  rw [bumpKernelConst_def]; exact le_max_left _ _

/-- Lower bound from the volume and first/second derivative suprema of `(unitBump d).normed`. -/
theorem bumpKernelConst_ge_volume_mul_derivs (d : ℕ) :
    2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) *
      max (iteratedFDerivSupNorm 1 (Metric.ball 0 5) ((unitBump d).normed volume))
        (iteratedFDerivSupNorm 2 (Metric.ball 0 5) ((unitBump d).normed volume)) ≤
      bumpKernelConst d := by
  rw [bumpKernelConst_def]; exact le_max_right _ _

/-- Non-circular time-step derivative constant `\tilde{K}_2` depending only on `(s, p, d, a, u₀)`
via `weightSumConst`, `bumpKernelConst d`, and `dataConst a u₀ ^ (p - 1)`. -/
def timeStepDerivConst (s p : ℝ) (d : ℕ) (a : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 + 2 ^ (p - 1)) * bumpKernelConst d * weightSumConst s p d a * dataConst a u₀ ^ (p - 1)

theorem timeStepDerivConst_def (s p : ℝ) (d : ℕ) (a : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    timeStepDerivConst s p d a u₀ = (1 + 2 ^ (p - 1)) * bumpKernelConst d *
      weightSumConst s p d a * dataConst a u₀ ^ (p - 1) := rfl

/-- `timeStepDerivConst` is always nonnegative. -/
theorem timeStepDerivConst_nonneg (s p : ℝ) (d : ℕ) (a : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ timeStepDerivConst s p d a u₀ := by
  rw [timeStepDerivConst_def]
  have hbk : 0 ≤ bumpKernelConst d := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_bumpKernelConst d)
  have hws : 0 ≤ weightSumConst s p d a := (weightSumConst_pos s p d a).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hbk) hws)
    (Real.rpow_nonneg (dataConst_nonneg a u₀) _)

private theorem supNorm_zero_eq {X : Type*} : supNorm (0 : X → ℝ) = 0 := by rw [supNorm_def]; simp

private theorem holderSeminorm_zero_eq {X : Type*} [PseudoMetricSpace X] (a : ℝ) :
    holderSeminorm a (0 : X → ℝ) = 0 := by
  rw [holderSeminorm_def, eHolderNorm_zero, ENNReal.toReal_zero]

/-- `dataConst a 0 = 0` on `EuclideanSpace ℝ (Fin d)`. -/
theorem dataConst_zero_eq {d : ℕ} (a : ℝ) :
    dataConst a (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  rw [dataConst_def, holderSeminorm_zero_eq, supNorm_zero_eq, max_self]

/-- For `1 < p`, `timeStepDerivConst` vanishes on the zero initial datum. -/
@[simp] theorem timeStepDerivConst_zero (s : ℝ) {p : ℝ} (hp : 1 < p) (d : ℕ) (a : ℝ) :
    timeStepDerivConst s p d a 0 = 0 := by
  rw [timeStepDerivConst_def, dataConst_zero_eq, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), mul_zero]

/-- Monotonicity of `timeStepDerivConst` in `dataConst a` for `1 ≤ p`. -/
theorem timeStepDerivConst_le_of_dataConst_le (s : ℝ) {p : ℝ} (hp : 1 ≤ p) (d : ℕ) (a : ℝ)
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (huv : dataConst a v₀ ≤ dataConst a u₀) :
    timeStepDerivConst s p d a v₀ ≤ timeStepDerivConst s p d a u₀ := by
  rw [timeStepDerivConst_def, timeStepDerivConst_def]
  have hbk : 0 ≤ bumpKernelConst d := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_bumpKernelConst d)
  have hws : 0 ≤ weightSumConst s p d a := (weightSumConst_pos s p d a).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (dataConst_nonneg a v₀) huv (sub_nonneg.mpr hp)) (by positivity)

/-- CFL stability constant `K_{s,p,d}` from `\eqref{eq:constantCFL}`. -/
def cflConst (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  1 / ((p - 1) * 2 ^ p * weightSumConst s p d a *
    (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2))

theorem cflConst_def (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cflConst s p d a T u₀ f = 1 / ((p - 1) * 2 ^ p * weightSumConst s p d a *
      (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2)) := rfl

/-- Strict positivity `0 < cflConst s p d a T u₀ f` when `2 < p` and `0 ≤ T`. -/
theorem cflConst_pos {s p : ℝ} (hp : 2 < p) (d : ℕ) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 < cflConst s p d a T u₀ f := by
  rw [cflConst_def]
  have hbase : 0 < dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1 := by
    have := dataConst_nonneg a u₀; have := dataConst_nonneg a f
    have := timeStepDerivConst_nonneg s p d a u₀; nlinarith
  exact one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by positivity))
    (weightSumConst_pos s p d a)) (Real.rpow_pos_of_pos hbase _))

/-- Uniform upper bound `cflConst s p d a T u₀ f ≤ 1 / 4` when `2 < p` and `0 ≤ T`. -/
theorem cflConst_le_quarter {s p : ℝ} (hp : 2 < p) (d : ℕ) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : cflConst s p d a T u₀ f ≤ 1 / 4 := by
  rw [cflConst_def, one_div, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h2p : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.le
  have hbase : 1 ≤ dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1 := by
    have := dataConst_nonneg a u₀; have := dataConst_nonneg a f
    have := timeStepDerivConst_nonneg s p d a u₀; nlinarith
  have hpow := Real.one_le_rpow hbase (by linarith : 0 ≤ p - 2)
  have hws0 : 0 ≤ weightSumConst s p d a := (weightSumConst_pos s p d a).le
  have h30 : 0 ≤ (p - 1) * (2 : ℝ) ^ p * weightSumConst s p d a :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hws0
  calc (4 : ℝ) = 1 * 4 * 1 * 1 := by norm_num
    _ ≤ (p - 1) * 2 ^ p * weightSumConst s p d a *
          (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul (by linarith) h2p (by norm_num) (by linarith))
          (one_le_weightSumConst s p d a) zero_le_one (mul_nonneg (by linarith) (by positivity)))
          hpow zero_le_one h30

/-- Antitonicity of `cflConst` with respect to `dataConst a` for `2 < p` and `0 ≤ T`. -/
theorem cflConst_le_of_dataConst_le (s : ℝ) {p : ℝ} (hp : 2 < p) (d : ℕ) (a : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {u₀ v₀ f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (huv : dataConst a v₀ ≤ dataConst a u₀) (hfg : dataConst a g ≤ dataConst a f) :
    cflConst s p d a T u₀ f ≤ cflConst s p d a T v₀ g := by
  rw [cflConst_def, cflConst_def, one_div, one_div]
  have hbase_v : 0 < dataConst a v₀ + T * dataConst a g +
      3 * timeStepDerivConst s p d a v₀ + 1 := by
    have := dataConst_nonneg a v₀; have := dataConst_nonneg a g
    have := timeStepDerivConst_nonneg s p d a v₀; nlinarith
  refine inv_anti₀ (mul_pos (mul_pos (mul_pos (by linarith) (by positivity))
    (weightSumConst_pos s p d a)) (Real.rpow_pos_of_pos hbase_v _)) ?_
  have hk2 := timeStepDerivConst_le_of_dataConst_le s (p := p) (by linarith) d a huv
  have hpow := Real.rpow_le_rpow hbase_v.le (add_le_add (add_le_add (add_le_add huv
    (mul_le_mul_of_nonneg_left hfg hT)) (mul_le_mul_of_nonneg_left hk2 (by norm_num))) le_rfl)
    (by linarith : 0 ≤ p - 2)
  have hws : 0 ≤ weightSumConst s p d a := (weightSumConst_pos s p d a).le
  have hp1 : 0 ≤ p - 1 := by linarith
  exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hp1 (by positivity)) hws)

/-- Time-step CFL upper bound from `\eqref{as:cfl}` as a function of `r`. -/
def cflBound (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  cflConst s p d a T u₀ f *
    if a < s * p / (p - 1) then r ^ (2 * s + (s - a) * (p - 2)) else r ^ a / |Real.log r|

theorem cflBound_def (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    cflBound s p d a T u₀ f r = cflConst s p d a T u₀ f *
      if a < s * p / (p - 1) then r ^ (2 * s + (s - a) * (p - 2)) else r ^ a / |Real.log r| := rfl

/-- Strict positivity `0 < cflBound s p d a T u₀ f r` for `2 < p`, `0 ≤ T`, `r ∈ (0, e⁻¹]`. -/
theorem cflBound_pos {s p : ℝ} (hp : 2 < p) (d : ℕ) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1))) :
    0 < cflBound s p d a T u₀ f r := by
  rw [cflBound_def]
  have hc := cflConst_pos hp d a hT u₀ f (s := s)
  have hlog : Real.log r < 0 := (Real.log_le_log hr.1 hr.2).trans_lt (by norm_num)
  split_ifs
  · exact mul_pos hc (Real.rpow_pos_of_pos hr.1 _)
  · exact mul_pos hc (div_pos (Real.rpow_pos_of_pos hr.1 _) (abs_pos.mpr hlog.ne))

/-- Uniform bound `cflBound s p d a T u₀ f r ≤ 1 / 4` on `r ∈ (0, e⁻¹]`. -/
theorem cflBound_le_quarter {s p a T r : ℝ} (d : ℕ) (hp : 2 < p)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1))) : cflBound s p d a T u₀ f r ≤ 1 / 4 := by
  have hr1 : r ≤ 1 := hr.2.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog_le : Real.log r ≤ -1 := by simpa using Real.log_le_log hr.1 hr.2
  have hlog1 : 1 ≤ |Real.log r| := (by linarith : 1 ≤ -Real.log r).trans (neg_le_abs _)
  have hfactor : (if a < s * p / (p - 1) then r ^ (2 * s + (s - a) * (p - 2))
      else r ^ a / |Real.log r|) ≤ 1 := by
    split_ifs with hlt
    · have hexp : 0 ≤ 2 * s + (s - a) * (p - 2) := by
        have hlt' : a * (p - 1) < s * p := (lt_div_iff₀ (by linarith : 0 < p - 1)).mp hlt
        nlinarith [ha.1, show 2 * s + (s - a) * (p - 2) = s * p - a * (p - 2) by ring]
      exact Real.rpow_le_one hr.1.le hr1 hexp
    · exact div_le_one_of_le₀ ((Real.rpow_le_one hr.1.le hr1 ha.1.le).trans hlog1) (abs_nonneg _)
  rw [cflBound_def]
  exact (mul_le_of_le_one_right (cflConst_pos hp d a hT u₀ f).le hfactor).trans
    (cflConst_le_quarter hp d a hT u₀ f)

/-- Admissibility predicate `\textup{(A_{CFL})}`, with `r ∈ (0, e⁻¹]`
repairing the verbatim near-`1` degeneracy. -/
def IsCFLAdmissible (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h r τ : ℝ) : Prop :=
  h ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) ∧
    h ≤ (Real.sqrt d / 2) * r ∧ 0 < τ ∧ τ ≤ cflBound s p d a T u₀ f r

theorem isCFLAdmissible_def (s p : ℝ) (d : ℕ) (a T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h r τ : ℝ) : IsCFLAdmissible s p d a T u₀ f h r τ =
      (h ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) ∧
        h ≤ (Real.sqrt d / 2) * r ∧ 0 < τ ∧ τ ≤ cflBound s p d a T u₀ f r) := rfl

@[simp, grind =] theorem isCFLAdmissible_iff {s p : ℝ} {d : ℕ} {a T : ℝ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {h r τ : ℝ} :
    IsCFLAdmissible s p d a T u₀ f h r τ ↔
      h ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) ∧
        h ≤ (Real.sqrt d / 2) * r ∧ 0 < τ ∧ τ ≤ cflBound s p d a T u₀ f r := Iff.rfl

/-- Spatial grid step `h` lies in `(0, 1)`. -/
theorem IsCFLAdmissible.h_mem {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) : h ∈ Set.Ioo (0 : ℝ) 1 := hcfl.1

/-- Cutoff parameter `r` lies in `(0, exp (-1)]`. -/
theorem IsCFLAdmissible.r_mem {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) := hcfl.2.1

/-- Spatial grid step `h` satisfies `h ≤ (√d / 2) * r`. -/
theorem IsCFLAdmissible.h_le {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    h ≤ (Real.sqrt d / 2) * r := hcfl.2.2.1

/-- Time step `τ` is positive (`0 < τ`). -/
theorem IsCFLAdmissible.tau_pos {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) : 0 < τ := hcfl.2.2.2.1

/-- Time step `τ` satisfies the CFL upper bound `τ ≤ cflBound s p d a T u₀ f r`. -/
theorem IsCFLAdmissible.tau_le {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    τ ≤ cflBound s p d a T u₀ f r := hcfl.2.2.2.2

/-- Every CFL-admissible time step satisfies `τ < 1`. -/
theorem IsCFLAdmissible.tau_lt_one {s p : ℝ} {d : ℕ} {a T : ℝ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {h r τ : ℝ}
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) (hp : 2 < p)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T) : τ < 1 :=
  hcfl.tau_le.trans_lt ((cflBound_le_quarter d hp ha hT u₀ f hcfl.r_mem).trans_lt (by norm_num))

/-- Transfer of `IsCFLAdmissible` to data with smaller `dataConst a`. -/
theorem IsCFLAdmissible.mono_data {s p : ℝ} {d : ℕ} {a T : ℝ}
    {u₀ v₀ f g : EuclideanSpace ℝ (Fin d) → ℝ} {h r τ : ℝ}
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) (hp : 2 < p) (hT : 0 ≤ T)
    (huv : dataConst a v₀ ≤ dataConst a u₀) (hfg : dataConst a g ≤ dataConst a f) :
    IsCFLAdmissible s p d a T v₀ g h r τ := by
  refine ⟨hcfl.h_mem, hcfl.r_mem, hcfl.h_le, hcfl.tau_pos, hcfl.tau_le.trans ?_⟩
  rw [cflBound_def, cflBound_def]
  have hfac : 0 ≤ if a < s * p / (p - 1) then r ^ (2 * s + (s - a) * (p - 2))
      else r ^ a / |Real.log r| := by
    split_ifs
    · exact Real.rpow_nonneg hcfl.r_mem.1.le _
    · exact div_nonneg (Real.rpow_nonneg hcfl.r_mem.1.le _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (cflConst_le_of_dataConst_le s hp d a hT huv hfg) hfac

/-- **CFL-moment contraction:** `\tau S_{a(p-2)}(r) \le K_{s,p,d}`. -/
theorem relation_cfl_tau {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    τ * weightMomentScale s p (a * (p - 2)) r ≤ cflConst s p d a T u₀ f := by
  rcases hcfl.r_mem with ⟨hr0, hre⟩
  have hr1 : r ≤ 1 := hre.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog_le : Real.log r ≤ -1 := by simpa using Real.log_le_log hr0 hre
  have hlog1 : 1 ≤ |Real.log r| := (by linarith : 1 ≤ -Real.log r).trans (neg_le_abs _)
  refine (mul_le_mul_of_nonneg_right hcfl.tau_le (weightMomentScale_nonneg hr0.le s p _)).trans ?_
  rw [cflBound_def, mul_assoc]
  refine mul_le_of_le_one_right (cflConst_pos hp d a hT u₀ f).le ?_
  split_ifs with hlt
  · have hlt2 : a * (p - 2) < s * p :=
      lt_of_le_of_lt (by nlinarith [ha.1]) ((lt_div_iff₀ (by linarith : 0 < p - 1)).mp hlt)
    rw [weightMomentScale_of_lt hlt2, ← Real.rpow_add hr0,
      show 2 * s + (s - a) * (p - 2) + (-s * p + a * (p - 2)) = 0 by ring, Real.rpow_zero]
  · have hge' : s * p ≤ a * (p - 1) := (div_le_iff₀ (by linarith : 0 < p - 1)).mp (not_lt.mp hlt)
    rcases lt_trichotomy (a * (p - 2)) (s * p) with h2 | h2 | h2
    · rw [weightMomentScale_of_lt h2, div_mul_eq_mul_div, ← Real.rpow_add hr0,
        show a + (-s * p + a * (p - 2)) = a * (p - 1) - s * p by ring]
      exact div_le_one_of_le₀
        ((Real.rpow_le_one hr0.le hr1 (sub_nonneg.mpr hge')).trans hlog1) (abs_nonneg _)
    · rw [weightMomentScale_of_eq h2, div_mul_cancel₀ _ (by linarith : |Real.log r| ≠ 0)]
      exact Real.rpow_le_one hr0.le hr1 ha.1.le
    · rw [weightMomentScale_of_gt h2, mul_one]
      exact div_le_one_of_le₀ ((Real.rpow_le_one hr0.le hr1 ha.1.le).trans hlog1) (abs_nonneg _)

/-- Derivative-moment CFL scaling: `\tau S_{a(p-1)}(r) \le K_{s,p,d} r^a`. -/
theorem cfl_mul_weightMomentScale_deriv_le {s p : ℝ} {d : ℕ} {a T : ℝ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {h r τ : ℝ} (hp : 2 < p) (hT : 0 ≤ T)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    τ * weightMomentScale s p (a * (p - 1)) r ≤ cflConst s p d a T u₀ f * r ^ a := by
  rcases hcfl.r_mem with ⟨hr0, hre⟩
  have hlog_le : Real.log r ≤ -1 := by simpa using Real.log_le_log hr0 hre
  have hlog1 : 1 ≤ |Real.log r| := (by linarith : 1 ≤ -Real.log r).trans (neg_le_abs _)
  refine (mul_le_mul_of_nonneg_right hcfl.tau_le (weightMomentScale_nonneg hr0.le s p _)).trans ?_
  rw [cflBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (cflConst_pos hp d a hT u₀ f).le
  split_ifs with hlt
  · rw [weightMomentScale_of_lt ((lt_div_iff₀ (by linarith : 0 < p - 1)).mp hlt),
      ← Real.rpow_add hr0,
      show 2 * s + (s - a) * (p - 2) + (-s * p + a * (p - 1)) = a by ring]
  · have hge' : s * p ≤ a * (p - 1) := (div_le_iff₀ (by linarith : 0 < p - 1)).mp (not_lt.mp hlt)
    rcases eq_or_lt_of_le hge' with heq | hgt
    · rw [weightMomentScale_of_eq heq.symm, div_mul_cancel₀ _ (by linarith : |Real.log r| ≠ 0)]
    · rw [weightMomentScale_of_gt hgt, mul_one]
      exact div_le_self (Real.rpow_nonneg hr0.le a) hlog1

/-- Power-law CFL scaling `\tau r^{a(p-2) - sp} \le K_{s,p,d}` used in viscosity passage. -/
theorem cfl_mul_rpow_le {s p : ℝ} {d : ℕ} {a T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h r τ : ℝ} (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    τ * r ^ (a * (p - 2) - s * p) ≤ cflConst s p d a T u₀ f := by
  rcases hcfl.r_mem with ⟨hr0, hre⟩
  have hr1 : r ≤ 1 := hre.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hrpow_le : r ^ (a * (p - 2) - s * p) ≤ weightMomentScale s p (a * (p - 2)) r := by
    rw [show a * (p - 2) - s * p = -s * p + a * (p - 2) by ring]
    rcases lt_or_ge (a * (p - 2)) (s * p) with hlt | hge
    · rw [weightMomentScale_of_lt hlt]
    · exact (Real.rpow_le_one hr0.le hr1 (by linarith)).trans
        (one_le_weightMomentScale hcfl.r_mem s p (a * (p - 2)))
  exact (mul_le_mul_of_nonneg_left hrpow_le hcfl.tau_pos.le).trans (relation_cfl_tau hp ha hT hcfl)

end CFLCondition

/-! ### Section 2: Spatially Continuous Explicit Scheme -/

section ContinuousSpaceScheme

variable {d : ℕ}

/-- Solution predicate for the spatially continuous explicit scheme `\eqref{scheme8}`. -/
def IsSpaceSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, U 0 x = u₀ x) ∧ ∀ j : Fin N, ∀ x, U j.succ x = U j.castSucc x +
    τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x)

theorem isSpaceSchemeSol_def (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSpaceSchemeSol ω p h τ N u₀ f U = ((∀ x, U 0 x = u₀ x) ∧ ∀ j : Fin N, ∀ x,
      U j.succ x = U j.castSucc x + τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x)) := rfl

@[simp, grind =] theorem isSpaceSchemeSol_iff {ω : (Fin d → ℤ) → ℝ} {p h τ : ℝ} {N : ℕ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSpaceSchemeSol ω p h τ N u₀ f U ↔ (∀ x, U 0 x = u₀ x) ∧ ∀ j : Fin N, ∀ x,
      U j.succ x = U j.castSucc x + τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x) :=
  Iff.rfl

/-- Canonical recursive solution `U : Fin (N + 1) → ℝ^d → ℝ` of `\eqref{scheme8}`. -/
def spaceSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.induction u₀ (fun _ prev x ↦ prev x + τ * (discreteNonlocalOp ω p h prev x + f x))

theorem spaceSchemeSol_def (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spaceSchemeSol ω p h τ N u₀ f =
      Fin.induction u₀ (fun _ prev x ↦ prev x + τ * (discreteNonlocalOp ω p h prev x + f x)) :=
  rfl

@[simp, grind =] theorem spaceSchemeSol_zero (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceSchemeSol ω p h τ N u₀ f 0 x = u₀ x := by simp [spaceSchemeSol_def]

@[simp, grind =] theorem spaceSchemeSol_succ (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    spaceSchemeSol ω p h τ N u₀ f j.succ x = spaceSchemeSol ω p h τ N u₀ f j.castSucc x +
      τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N u₀ f j.castSucc) x + f x) := by
  simp [spaceSchemeSol_def]

/-- `spaceSchemeSol` satisfies `IsSpaceSchemeSol`. -/
theorem isSpaceSchemeSol_spaceSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSpaceSchemeSol ω p h τ N u₀ f (spaceSchemeSol ω p h τ N u₀ f) :=
  ⟨spaceSchemeSol_zero ω p h τ N u₀ f, spaceSchemeSol_succ ω p h τ N u₀ f⟩

/-- Uniqueness of solutions to the spatially continuous explicit scheme `\eqref{scheme8}`. -/
theorem IsSpaceSchemeSol.eq_spaceSchemeSol {ω : (Fin d → ℤ) → ℝ} {p h τ : ℝ} {N : ℕ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsSpaceSchemeSol ω p h τ N u₀ f U) : U = spaceSchemeSol ω p h τ N u₀ f := by
  funext j; induction j using Fin.induction with
  | zero => ext x; exact hU.1 x
  | succ j ih => ext x; rw [hU.2 j x, ih, spaceSchemeSol_succ]

/-- Restriction of `spaceSchemeSol` to the spatial lattice `gridPoint h` agrees with
`gridSchemeSol`. -/
theorem spaceSchemeSol_comp_gridPoint_eq_gridSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ)
    (N : ℕ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin (N + 1)) (α : Fin d → ℤ) :
    spaceSchemeSol ω p h τ N u₀ f j (gridPoint h α) = gridSchemeSol ω p h τ N u₀ f j α := by
  induction j using Fin.induction generalizing α with
  | zero => simp
  | succ j ih =>
    rw [spaceSchemeSol_succ, gridSchemeSol_succ, ih, discreteNonlocalOp_gridPoint_eq_discreteGridOp,
      show (fun γ ↦ spaceSchemeSol ω p h τ N u₀ f j.castSucc (gridPoint h γ)) =
        gridSchemeSol ω p h τ N u₀ f j.castSucc from funext fun γ ↦ ih γ]

/-- Semigroup time-shift identity for `spaceSchemeSol`. -/
theorem spaceSchemeSol_time_shift (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) {N M m : ℕ}
    (hm : m < N + 1) (k : ℕ) (hkM : k < M + 1) (hmk : m + k < N + 1)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ =
      spaceSchemeSol ω p h τ M (spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩) f ⟨k, hkM⟩ := by
  induction k with
  | zero =>
    ext x; rw [show (⟨m + 0, hmk⟩ : Fin (N + 1)) = ⟨m, hm⟩ from Fin.ext rfl]
    change spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x =
      spaceSchemeSol ω p h τ M (spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩) f 0 x
    rw [spaceSchemeSol_zero]
  | succ k ih =>
    have hk' : k < M + 1 := Nat.lt_of_succ_lt hkM
    have hmk' : m + k < N + 1 := Nat.lt_of_succ_lt hmk
    have hk_fin : k < M := Nat.lt_of_succ_lt_succ hkM
    have hmk_fin : m + k < N := Nat.lt_of_succ_lt_succ hmk
    ext x
    rw [show (⟨m + (k + 1), hmk⟩ : Fin (N + 1)) = (⟨m + k, hmk_fin⟩ : Fin N).succ from
        Fin.ext (by simp; ring),
      show (⟨k + 1, hkM⟩ : Fin (M + 1)) = (⟨k, hk_fin⟩ : Fin M).succ from Fin.ext rfl,
      spaceSchemeSol_succ, spaceSchemeSol_succ,
      show (⟨m + k, hmk_fin⟩ : Fin N).castSucc = ⟨m + k, hmk'⟩ from rfl,
      show (⟨k, hk_fin⟩ : Fin M).castSucc = ⟨k, hk'⟩ from rfl, ih hk' hmk']

end ContinuousSpaceScheme

/-! ### Section 3: Verbatim Near-One CFL Counterexample -/

section NearOneCounterexample

private theorem schemeWeightMid_one_half_three_eval {h r : ℝ} (hr : 0 < r)
    (hh : h = r / 2) (k : ℤ) (hk : k ≠ 0) :
    schemeWeightMid (d := 1) (1 / 2) 3 h r (fun _ ↦ k) =
      if |k| = 1 then (4 / 3 : ℝ) * r ^ (-(3 / 2 : ℝ))
      else (2 : ℝ) ^ (3 / 2 : ℝ) / ((|k| : ℝ) ^ (5 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) := by
  have hh0 : 0 < h := by linarith
  have hk_ne : (fun _ : Fin 1 ↦ k) ≠ 0 := fun h0 ↦ hk (congrFun h0 0)
  have hnorm : ‖gridPoint h (fun _ : Fin 1 ↦ k)‖ = h * |(k : ℝ)| := by
    rw [norm_gridPoint, abs_of_pos hh0]; simp [Real.sqrt_sq_eq_abs]
  rw [schemeWeightMid_def]; simp only [hk_ne, ↓reduceIte]
  rcases eq_or_ne |k| 1 with hk1 | hk_ne1
  · have hk_abs : |(k : ℝ)| = 1 := by exact_mod_cast hk1
    have hlt : ‖gridPoint h (fun _ : Fin 1 ↦ k)‖ < |r| := by
      rw [hnorm, hk_abs, mul_one, abs_of_pos hr, hh]; linarith
    simp only [hk1, ↓reduceIte, hlt, Nat.cast_one, pow_one,
      show (1 : ℝ) + (1 / 2) * 3 = 5 / 2 by ring]
    rw [hh, show ((3 : ℝ) + 1) / (3 * (1 - 1 / 2)) = 8 / 3 by norm_num,
      show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le]
    field_simp [hr.ne']; norm_num
  · have hge2 : (2 : ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
    have hge2_real : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hge2
    have hnot_lt_norm : ¬ ‖gridPoint h (fun _ : Fin 1 ↦ k)‖ < |r| := by
      rw [hnorm, abs_of_pos hr, hh, not_lt]; nlinarith
    simp only [hk_ne1, ↓reduceIte, tailWeightMid_def, hnorm, Nat.cast_one, pow_one,
      show (1 : ℝ) + (1 / 2) * 3 = 5 / 2 by ring]
    rw [ite_eq_right_iff.mpr fun h_lt ↦ absurd (hnorm ▸ h_lt) hnot_lt_norm]
    rw [Real.mul_rpow hh0.le (abs_nonneg _), hh,
      Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
      show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hk_cast : (|k| : ℝ) = |(k : ℝ)| := by simp
    rw [hk_cast]; field_simp [hr.ne', h2pos.ne']

private theorem cos_one_sub_ge_sin_sq_half {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 3) :
    2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]; ring
  have hxsq : (x / 2) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
  have hsin_lb : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have hmul : (x / 2) ^ 3 ≤ (9 / 4) * (x / 2) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hsin := Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_lb hsin 2) zero_le_two

private theorem sin_pair_p3_nonpos {δ y : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    pLaplaceVec 3 (Real.sin (δ + y) - Real.sin δ) +
      pLaplaceVec 3 (Real.sin (δ - y) - Real.sin δ) ≤ 0 := by
  let A := Real.sin (δ + y) - Real.sin δ
  let B := Real.sin (δ - y) - Real.sin δ
  have hsum : A + B ≤ 0 := by
    have hsin : A + B = 2 * Real.sin δ * (Real.cos y - 1) := by
      dsimp [A, B]; rw [Real.sin_add, Real.sin_sub]; ring
    rw [hsin]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])).le)
      (sub_nonpos.mpr (Real.cos_le_one y))
  have hJ (t : ℝ) : pLaplaceVec 3 t = |t| * t := by
    rw [pLaplaceVec_def, smul_eq_mul, Real.norm_eq_abs, show (3 : ℝ) - 2 = 1 by norm_num,
      Real.rpow_one]
  change pLaplaceVec 3 A + pLaplaceVec 3 B ≤ 0
  rw [hJ A, hJ B]
  rcases le_or_gt A 0 with hA | hA <;> rcases le_or_gt B 0 with hB | hB
  · rw [abs_of_nonpos hA, abs_of_nonpos hB]; nlinarith
  · rw [abs_of_nonpos hA, abs_of_pos hB]; nlinarith
  · rw [abs_of_pos hA, abs_of_nonpos hB]; nlinarith
  · exfalso; linarith

private theorem sin_pair_p3_term_le {δ y k c_val : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hsin_y : (1 / 3 : ℝ) ≤ Real.sin y) (hcos_lb : c_val ≤ 1 - Real.cos y) (hc0 : 0 ≤ c_val)
    {w : ℝ} (hw : k ≤ w) (hk0 : 0 ≤ k) :
    399 / 100 * δ * c_val * Real.sin y * k ≤
      -(pLaplaceVec 3 (Real.sin (δ + y) - Real.sin δ) +
        pLaplaceVec 3 (Real.sin (δ - y) - Real.sin δ)) * w := by
  have hcos_δ : 999 / 1000 ≤ Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ); nlinarith
  have hsin_δ : 999 / 1000 * δ ≤ Real.sin δ := by
    have := Real.sin_ge_sub_cube (x := δ) hδ0.le; nlinarith [pow_nonneg hδ0.le 2]
  have hsin_add : Real.sin (δ + y) - Real.sin δ =
      Real.sin δ * (Real.cos y - 1) + Real.cos δ * Real.sin y := by rw [Real.sin_add]; ring
  have hsin_sub : Real.sin (δ - y) - Real.sin δ =
      Real.sin δ * (Real.cos y - 1) - Real.cos δ * Real.sin y := by rw [Real.sin_sub]; ring
  have hsinδ_le : Real.sin δ ≤ δ := Real.sin_le hδ0.le
  have hsin_pos : 0 ≤ Real.sin δ :=
    (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_d2])).le
  have hA : 0 ≤ Real.sin (δ + y) - Real.sin δ := by
    rw [hsin_add]
    have h1 : -2 * δ ≤ Real.sin δ * (Real.cos y - 1) := by
      nlinarith [Real.cos_le_one y, Real.neg_one_le_cos y]
    nlinarith
  have hB : Real.sin (δ - y) - Real.sin δ ≤ 0 := by
    rw [hsin_sub]
    have h1 : Real.sin δ * (Real.cos y - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsin_pos (sub_nonpos.mpr (Real.cos_le_one y))
    nlinarith
  have hJ (t : ℝ) : pLaplaceVec 3 t = |t| * t := by
    rw [pLaplaceVec_def, smul_eq_mul, Real.norm_eq_abs, show (3 : ℝ) - 2 = 1 by norm_num,
      Real.rpow_one]
  have heq : -(pLaplaceVec 3 (Real.sin (δ + y) - Real.sin δ) +
        pLaplaceVec 3 (Real.sin (δ - y) - Real.sin δ)) =
      4 * Real.sin δ * Real.cos δ * (1 - Real.cos y) * Real.sin y := by
    rw [hJ, hJ, abs_of_nonneg hA, abs_of_nonpos hB]
    have h1 : (Real.sin (δ + y) - Real.sin δ) * (Real.sin (δ + y) - Real.sin δ) -
        (Real.sin (δ - y) - Real.sin δ) * (Real.sin (δ - y) - Real.sin δ) =
        ((Real.sin (δ + y) - Real.sin δ) + (Real.sin (δ - y) - Real.sin δ)) *
          ((Real.sin (δ + y) - Real.sin δ) - (Real.sin (δ - y) - Real.sin δ)) := by ring
    rw [show -((Real.sin (δ + y) - Real.sin δ) * (Real.sin (δ + y) - Real.sin δ) +
        -(Real.sin (δ - y) - Real.sin δ) * (Real.sin (δ - y) - Real.sin δ)) =
        -((Real.sin (δ + y) - Real.sin δ) * (Real.sin (δ + y) - Real.sin δ) -
          (Real.sin (δ - y) - Real.sin δ) * (Real.sin (δ - y) - Real.sin δ)) by ring, h1,
      Real.sin_add, Real.sin_sub]
    ring
  rw [heq]
  have h4sc : 399 / 100 * δ ≤ 4 * Real.sin δ * Real.cos δ := by nlinarith
  have hcos_y0 : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
  have hcos_δ0 : 0 ≤ Real.cos δ := by linarith
  have hsiny0 : 0 ≤ Real.sin y := by linarith
  have h1 : 399 / 100 * δ * c_val ≤ 4 * Real.sin δ * Real.cos δ * (1 - Real.cos y) :=
    mul_le_mul h4sc hcos_lb hc0 (mul_nonneg (mul_nonneg (by positivity) hsin_pos) hcos_δ0)
  have hprod : 399 / 100 * δ * c_val * Real.sin y ≤
      4 * Real.sin δ * Real.cos δ * (1 - Real.cos y) * Real.sin y :=
    mul_le_mul h1 le_rfl hsiny0
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hsin_pos) hcos_δ0) hcos_y0)
  exact mul_le_mul hprod hw hk0
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hsin_pos) hcos_δ0) hcos_y0)
      hsiny0)

private lemma rpow_div_rpow_ge {c m : ℝ} (hm : 0 < m)
    (hsq : c ^ 2 * m ^ 5 ≤ 8) : c ≤ (2 : ℝ) ^ (3 / 2 : ℝ) / m ^ (5 / 2 : ℝ) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
  have h1 : (c * m ^ (5 / 2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (m ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hm.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num; exact hsq
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

private lemma sin_ge_of_near_pi_div_two {y b a : ℝ} (ha : a ≤ 1 - b ^ 2 / 2)
    (hyb : |y - Real.pi / 2| ≤ b) : a ≤ Real.sin y := by
  rw [← Real.cos_sub_pi_div_two]
  have hsq : (y - Real.pi / 2) ^ 2 ≤ b ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hyb 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := y - Real.pi / 2)]

private lemma near_one_weight_lbs {r : ℝ} (hr_gt : 99 / 100 < r) (hr_lt : r < 1) :
    let h := r / 2
    let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
    (4 / 3 : ℝ) ≤ ω (fun _ ↦ 1) ∧ (1 / 2 : ℝ) ≤ ω (fun _ ↦ 2) ∧
      (18 / 100 : ℝ) ≤ ω (fun _ ↦ 3) ∧ (88 / 1000 : ℝ) ≤ ω (fun _ ↦ 4) := by
  intro h ω
  have hr0 : 0 < r := by linarith
  have hr_pow_ge1 : (1 : ℝ) ≤ r ^ (-(3 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr_lt.le (by norm_num)
  have hr_pow_le1 : r ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr_lt.le (by norm_num)
  have htail (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hsq : c ^ 2 * (m : ℝ) ^ 5 ≤ 8) :
      c ≤ ω (fun _ ↦ (m : ℤ)) := by
    have he := schemeWeightMid_one_half_three_eval hr0 rfl (m : ℤ) (by omega)
    have hne1 : |(m : ℤ)| ≠ 1 := by simp; omega
    simp only [hne1, ↓reduceIte] at he
    dsimp [ω]; rw [he]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hcast : (|(m : ℤ)| : ℝ) = (m : ℝ) := by simp
    rw [hcast]
    exact (rpow_div_rpow_ge hm_pos hsq).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_of_le_one_right (Real.rpow_nonneg hm_pos.le _) hr_pow_le1))
  refine ⟨?_, htail 2 le_rfl (1 / 2) (by norm_num),
    htail 3 (by norm_num) (18 / 100) (by norm_num),
    htail 4 (by norm_num) (88 / 1000) (by norm_num)⟩
  have he := schemeWeightMid_one_half_three_eval hr0 rfl 1 (by norm_num)
  simp only [abs_one, ↓reduceIte] at he; dsimp [ω]; rw [he]; linarith

private lemma near_one_trig_lbs {r : ℝ} (hr_gt : 99 / 100 < r) (hr_lt : r < 1) :
    let h := r / 2
    (474 / 1000 : ℝ) ≤ Real.sin (1 * h) ∧ (823 / 1000 : ℝ) ≤ Real.sin (2 * h) ∧
      (99 / 100 : ℝ) ≤ Real.sin (3 * h) ∧ (90 / 100 : ℝ) ≤ Real.sin (4 * h) ∧
      (119 / 1000 : ℝ) ≤ 1 - Real.cos (1 * h) ∧ (449 / 1000 : ℝ) ≤ 1 - Real.cos (2 * h) ∧
      (90 / 100 : ℝ) ≤ 1 - Real.cos (3 * h) ∧ (135 / 100 : ℝ) ≤ 1 - Real.cos (4 * h) := by
  intro h
  have hcos_lb (y M c_val : ℝ) (hy0 : 0 ≤ y) (hyM : y / 2 ≤ M) (hy3 : y ≤ 3)
      (hc : c_val ≤ 2 * (y / 2 - M ^ 3 / 6) ^ 2) (hpos : 0 ≤ y / 2 - M ^ 3 / 6) :
      c_val ≤ 1 - Real.cos y := by
    have hcb : (y / 2) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by linarith) hyM 3
    have hsq : (y / 2 - M ^ 3 / 6) ^ 2 ≤ (y / 2 - (y / 2) ^ 3 / 6) ^ 2 :=
      pow_le_pow_left₀ hpos (by linarith) 2
    exact hc.trans ((mul_le_mul_of_nonneg_left hsq zero_le_two).trans
      (cos_one_sub_ge_sin_sq_half hy0 hy3))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.sin_ge_sub_cube (x := 1 * h) (by dsimp [h]; linarith)
    have hcb : (1 * h) ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ (by dsimp [h]; linarith)
      (by dsimp [h]; linarith : 1 * h ≤ 1 / 2) 3).trans (by norm_num)
    dsimp [h] at this hcb ⊢; linarith
  · have := Real.sin_ge_sub_cube (x := 2 * h) (by dsimp [h]; linarith)
    have hcb : (2 * h) ^ 3 ≤ 1 := (pow_le_pow_left₀ (by dsimp [h]; linarith)
      (by dsimp [h]; linarith : 2 * h ≤ 1) 3).trans (by norm_num)
    dsimp [h] at this hcb ⊢; linarith
  · exact sin_ge_of_near_pi_div_two (b := 9 / 100) (by norm_num) (abs_le.mpr
      ⟨by dsimp [h]; linarith [Real.pi_lt_d2], by dsimp [h]; linarith [Real.pi_gt_d2]⟩)
  · exact sin_ge_of_near_pi_div_two (b := 43 / 100) (by norm_num) (abs_le.mpr
      ⟨by dsimp [h]; linarith [Real.pi_lt_d2], by dsimp [h]; linarith [Real.pi_gt_d2]⟩)
  · exact hcos_lb (1 * h) (1 / 4) (119 / 1000) (by dsimp [h]; linarith)
      (by dsimp [h]; linarith) (by dsimp [h]; linarith)
      (by dsimp [h]; nlinarith) (by dsimp [h]; linarith)
  · exact hcos_lb (2 * h) (1 / 2) (449 / 1000) (by dsimp [h]; linarith)
      (by dsimp [h]; linarith) (by dsimp [h]; linarith)
      (by dsimp [h]; nlinarith) (by dsimp [h]; linarith)
  · exact hcos_lb (3 * h) (3 / 4) (90 / 100) (by dsimp [h]; linarith)
      (by dsimp [h]; linarith) (by dsimp [h]; linarith)
      (by dsimp [h]; nlinarith) (by dsimp [h]; linarith)
  · exact hcos_lb (4 * h) 1 (135 / 100) (by dsimp [h]; linarith)
      (by dsimp [h]; linarith) (by dsimp [h]; linarith)
      (by dsimp [h]; nlinarith) (by dsimp [h]; linarith)

private theorem not_cfl_verbatim_step1 {r : ℝ} (hr_gt : 99 / 100 < r) (hr_lt : r < 1) :
    let h : ℝ := r / 2
    let τ : ℝ := 99 / 100
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
    let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
    1 - τ * (3 - 1) * (∑' β : {β : Fin 1 → ℤ // β ≠ 0},
      |u₀ (0 + gridPoint h β.1) - u₀ 0| ^ (3 - 2 : ℝ) * ω β.1) < 0 := by
  intro h τ u₀ ω
  have hr0 : 0 < r := by linarith
  have hh_pos : 0 < h := half_pos hr0
  have hω : IsSchemeWeightFamily (d := 1) (1 / 2) 3 h r ω := isSchemeWeightFamily_mid (1 / 2) 3 h r
  have hω_nn : ∀ β : {β : Fin 1 → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg (by norm_num) (by norm_num) hh_pos.le hr0 β.2
  have hω_sum : Summable fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦ ω β.1 :=
    hω.summable (le_refl 1) (by norm_num) (by norm_num) (by norm_num) hh_pos hr0
  obtain ⟨hw1, hw2, hw3, _⟩ := near_one_weight_lbs hr_gt hr_lt
  obtain ⟨hs1, hs2, hs3, _⟩ := near_one_trig_lbs hr_gt hr_lt
  have hsumm : Summable fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦
      |u₀ (0 + gridPoint h β.1) - u₀ 0| ^ (3 - 2 : ℝ) * ω β.1 := by
    refine Summable.of_nonneg_of_le (fun β ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (hω_nn β)) (fun β ↦ ?_) (hω_sum.mul_left 2)
    rw [show (3 - 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ (hω_nn β)
    have hdiff : |Real.sin ((0 + gridPoint h β.1) 0) - Real.sin (0 : ℝ)| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one ((0 + gridPoint h β.1) 0))
        (Real.abs_sin_le_one (0 : ℝ))).trans_eq (by norm_num))
    simpa [u₀] using hdiff
  let el (k : ℤ) (hk : k ≠ 0) : {β : Fin 1 → ℤ // β ≠ 0} :=
    ⟨fun _ ↦ k, fun h0 ↦ hk (congrFun h0 0)⟩
  let f3 : Fin 3 → {β : Fin 1 → ℤ // β ≠ 0} := fun i ↦ el (i.1 + 1 : ℤ) (by positivity)
  have hf3_inj : Function.Injective f3 := fun i j hij ↦
    Fin.ext (Int.ofNat.inj (by simpa [f3, el] using congrFun (congrArg Subtype.val hij) 0))
  have hsum_le3 : (∑ i : Fin 3,
      |u₀ (0 + gridPoint h (f3 i).1) - u₀ 0| ^ (3 - 2 : ℝ) * ω (f3 i).1) ≤
      ∑' β : {β : Fin 1 → ℤ // β ≠ 0},
        |u₀ (0 + gridPoint h β.1) - u₀ 0| ^ (3 - 2 : ℝ) * ω β.1 := by
    rw [← Finset.sum_image (f := fun β ↦ |u₀ (0 + gridPoint h β.1) - u₀ 0| ^ (3 - 2 : ℝ) *
      ω β.1) (s := (Finset.univ : Finset (Fin 3))) (fun i _ j _ hij ↦ hf3_inj hij)]
    exact hsumm.sum_le_tsum _ fun β _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hω_nn β)
  have hterm (k : ℤ) (hk : k ≠ 0) (s_val w_val : ℝ) (hs_pos : 0 ≤ s_val)
      (hs_le : s_val ≤ Real.sin ((k : ℝ) * h)) (hw_le : w_val ≤ ω (el k hk).1) (hw0 : 0 ≤ w_val) :
      s_val * w_val ≤ |u₀ (0 + gridPoint h (el k hk).1) - u₀ 0| ^ (3 - 2 : ℝ) * ω (el k hk).1 := by
    rw [show (3 - 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hu : u₀ (0 + gridPoint h (el k hk).1) - u₀ 0 = Real.sin ((k : ℝ) * h) := by
      dsimp [u₀, el]; simp [mul_comm]
    rw [hu, abs_of_nonneg (hs_pos.trans hs_le)]
    exact mul_le_mul hs_le hw_le hw0 (hs_pos.trans hs_le)
  have ht1 : (474 / 1000 : ℝ) * (4 / 3) ≤
      |u₀ (0 + gridPoint h (f3 0).1) - u₀ 0| ^ (3 - 2 : ℝ) * ω (f3 0).1 :=
    hterm 1 (by norm_num) (474 / 1000) (4 / 3) (by norm_num)
      (by simpa only [Int.cast_one] using hs1) hw1 (by norm_num)
  have ht2 : (823 / 1000 : ℝ) * (1 / 2) ≤
      |u₀ (0 + gridPoint h (f3 1).1) - u₀ 0| ^ (3 - 2 : ℝ) * ω (f3 1).1 :=
    hterm 2 (by norm_num) (823 / 1000) (1 / 2) (by norm_num)
      (by simpa only [Int.cast_ofNat] using hs2) hw2 (by norm_num)
  have ht3 : (99 / 100 : ℝ) * (18 / 100) ≤
      |u₀ (0 + gridPoint h (f3 2).1) - u₀ 0| ^ (3 - 2 : ℝ) * ω (f3 2).1 :=
    hterm 3 (by norm_num) (99 / 100) (18 / 100) (by norm_num)
      (by simpa only [Int.cast_ofNat] using hs3) hw3 (by norm_num)
  rw [Fin.sum_univ_three] at hsum_le3
  have hsum1 := (add_le_add (add_le_add ht1 ht2) ht3).trans hsum_le3
  have hgt : (1 : ℝ) < (474 / 1000 : ℝ) * (4 / 3) + (823 / 1000) * (1 / 2) +
      (99 / 100) * (18 / 100) := by norm_num
  have htsum_gt := hgt.trans_le hsum1
  dsimp [τ]; linarith

private theorem not_cfl_verbatim_step2 {r : ℝ} (hr_gt : 99 / 100 < r) (hr_lt : r < 1) :
    let h : ℝ := r / 2
    let τ : ℝ := 99 / 100
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
    let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
    ∃ z : EuclideanSpace ℝ (Fin 1),
      holderModulus 1 u₀ ‖z - 0‖ <
        |spaceSchemeSol ω 3 h τ 1 u₀ 0 1 z - spaceSchemeSol ω 3 h τ 1 u₀ 0 1 0| := by
  intro h τ u₀ ω
  have hr0 : 0 < r := by linarith
  have hh_pos : 0 < h := half_pos hr0
  have hω : IsSchemeWeightFamily (d := 1) (1 / 2) 3 h r ω := isSchemeWeightFamily_mid (1 / 2) 3 h r
  have hω_nn : ∀ β : {β : Fin 1 → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg (by norm_num) (by norm_num) hh_pos.le hr0 β.2
  have hω_sum : Summable fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦ ω β.1 :=
    hω.summable (le_refl 1) (by norm_num) (by norm_num) (by norm_num) hh_pos hr0
  obtain ⟨hw1, hw2, hw3, hw4⟩ := near_one_weight_lbs hr_gt hr_lt
  obtain ⟨hs1, hs2, hs3, hs4, hc1, hc2, hc3, hc4⟩ := near_one_trig_lbs hr_gt hr_lt
  let δ : ℝ := 1 / 1000
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ)
  refine ⟨z, ?_⟩
  have hsumm_op (x : EuclideanSpace ℝ (Fin 1)) :
      Summable fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦
        pLaplaceVec 3 (u₀ (x + gridPoint h β.1) - u₀ x) * ω β.1 := by
    refine Summable.of_norm_bounded (hω_sum.mul_left 4) fun β ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nn β)]
    refine mul_le_mul_of_nonneg_right ?_ (hω_nn β)
    rw [pLaplaceVec_real_eq, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, abs_mul, abs_abs]
    have hdiff : |Real.sin ((x + gridPoint h β.1) 0) - Real.sin (x 0)| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one ((x + gridPoint h β.1) 0))
        (Real.abs_sin_le_one (x 0))).trans_eq (by norm_num))
    have hdiff' : |u₀ (x + gridPoint h β.1) - u₀ x| ≤ 2 := by simpa [u₀] using hdiff
    nlinarith [abs_nonneg (u₀ (x + gridPoint h β.1) - u₀ x)]
  let eNeg : {β : Fin 1 → ℤ // β ≠ 0} ≃ {β : Fin 1 → ℤ // β ≠ 0} :=
    { toFun := fun β ↦ ⟨-β.1, neg_ne_zero.mpr β.2⟩
      invFun := fun β ↦ ⟨-β.1, neg_ne_zero.mpr β.2⟩
      left_inv := fun β ↦ Subtype.ext (neg_neg _)
      right_inv := fun β ↦ Subtype.ext (neg_neg _) }
  have h0_op : discreteNonlocalOp ω 3 h u₀ 0 = 0 := by
    rw [discreteNonlocalOp_def]
    let f0 : {β : Fin 1 → ℤ // β ≠ 0} → ℝ := fun β ↦
      pLaplaceVec 3 (u₀ (0 + gridPoint h β.1) - u₀ 0) * ω β.1
    have hf0_neg : ∀ β, f0 (eNeg β) = -f0 β := fun β ↦ by
      dsimp [f0, eNeg]
      rw [zero_add, zero_add, gridPoint_neg, (hω.symm_and_nonneg (by norm_num) (by norm_num)
        hh_pos.le hr0 β.2).1]
      simp [u₀, Real.sin_neg, pLaplaceVec_neg]
    have htsum_eq : ∑' β, f0 β = ∑' β, f0 (eNeg β) := (Equiv.tsum_eq eNeg f0).symm
    simp_rw [hf0_neg, tsum_neg] at htsum_eq
    change ∑' β, f0 β = 0; linarith
  have hU0 : spaceSchemeSol ω 3 h τ 1 u₀ 0 1 0 = 0 := by
    have hsucc := spaceSchemeSol_succ ω 3 h τ 1 u₀ 0 0 0
    rw [show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl,
      show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl] at hsucc
    have hfn : spaceSchemeSol ω 3 h τ 1 u₀ 0 0 = u₀ := by
      ext x; exact spaceSchemeSol_zero ω 3 h τ 1 u₀ 0 x
    rw [hsucc, hfn, h0_op]; simp [u₀]
  have hUz_le : spaceSchemeSol ω 3 h τ 1 u₀ 0 1 z ≤ -(108 / 100) * δ := by
    have hsucc := spaceSchemeSol_succ ω 3 h τ 1 u₀ 0 0 z
    rw [show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl,
      show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl] at hsucc
    have hfn : spaceSchemeSol ω 3 h τ 1 u₀ 0 0 = u₀ := by
      ext x; exact spaceSchemeSol_zero ω 3 h τ 1 u₀ 0 x
    rw [hsucc, hfn, discreteNonlocalOp_def]
    let gz : {β : Fin 1 → ℤ // β ≠ 0} → ℝ := fun β ↦
      pLaplaceVec 3 (u₀ (z + gridPoint h β.1) - u₀ z) * ω β.1
    have hsumm_gz : Summable gz := hsumm_op z
    have hsumm_neg : Summable (fun β ↦ gz (eNeg β)) := hsumm_gz.comp_injective eNeg.injective
    have hdouble : 2 * ∑' β, gz β = ∑' β, (gz β + gz (eNeg β)) := by
      have heq : ∑' β, gz (eNeg β) = ∑' β, gz β := Equiv.tsum_eq eNeg gz
      rw [two_mul, hsumm_gz.tsum_add hsumm_neg, heq]
    have hpair_nonpos : ∀ β, 0 ≤ -(gz β + gz (eNeg β)) := fun β ↦ by
      dsimp [gz, eNeg]
      rw [(hω.symm_and_nonneg (by norm_num) (by norm_num) hh_pos.le hr0 β.2).1,
        ← add_mul, ← neg_mul, gridPoint_neg]
      have hz0 : z 0 = δ := rfl
      have hu1 : u₀ (z + gridPoint h β.1) - u₀ z =
          Real.sin (δ + gridPoint h β.1 0) - Real.sin δ := by simp [u₀, hz0]
      have hu2 : u₀ (z + -gridPoint h β.1) - u₀ z =
          Real.sin (δ - gridPoint h β.1 0) - Real.sin δ := by simp [u₀, hz0, sub_eq_add_neg]
      rw [hu1, hu2]
      exact mul_nonneg (neg_nonneg.mpr (sin_pair_p3_nonpos
        (by norm_num [δ]) (by linarith [Real.pi_gt_d2]))) (hω_nn β)
    let el (k : ℤ) (hk : k ≠ 0) : {β : Fin 1 → ℤ // β ≠ 0} :=
      ⟨fun _ ↦ k, fun h0 ↦ hk (congrFun h0 0)⟩
    let f4 : Fin 4 → {β : Fin 1 → ℤ // β ≠ 0} := fun i ↦ el (i.1 + 1 : ℤ) (by positivity)
    let F : Fin 4 ⊕ Fin 4 → {β : Fin 1 → ℤ // β ≠ 0} := Sum.elim f4 (eNeg ∘ f4)
    have hF_inj : Function.Injective F := fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j <;> simp only [F, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply] at hab
      · exact congrArg Sum.inl (Fin.ext (Int.ofNat.inj (by
          simpa [f4, el] using congrFun (congrArg Subtype.val hab) 0)))
      · exfalso; have := congrFun (congrArg Subtype.val hab) 0
        dsimp [f4, eNeg, el] at this; omega
      · exfalso; have := congrFun (congrArg Subtype.val hab) 0
        dsimp [f4, eNeg, el] at this; omega
      · exact congrArg Sum.inr (Fin.ext (Int.ofNat.inj (by
          simpa [f4, el] using congrFun (congrArg Subtype.val (eNeg.injective hab)) 0)))
    have hS_le : (∑ x : Fin 4 ⊕ Fin 4, -(gz (F x) + gz (eNeg (F x)))) ≤
        ∑' β, -(gz β + gz (eNeg β)) := by
      rw [← Finset.sum_image (f := fun β ↦ -(gz β + gz (eNeg β)))
        (s := (Finset.univ : Finset (Fin 4 ⊕ Fin 4))) (fun a _ b _ hab ↦ hF_inj hab)]
      exact (hsumm_gz.add hsumm_neg).neg.sum_le_tsum _ fun β _ ↦ hpair_nonpos β
    have hsum8 : ∑ x : Fin 4 ⊕ Fin 4, -(gz (F x) + gz (eNeg (F x))) =
        2 * ∑ i : Fin 4, -(gz (f4 i) + gz (eNeg (f4 i))) := by
      rw [Fintype.sum_sum_type, two_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hneg2 : eNeg (eNeg (f4 i)) = f4 i := Subtype.ext (neg_neg _)
      simp only [F, Sum.elim_inr, Function.comp_apply]; rw [hneg2, add_comm]
    have hpair_eval (k : ℤ) (hk : k ≠ 0) (c_val s_val w_val : ℝ)
        (hs : s_val ≤ Real.sin ((k : ℝ) * h)) (hs13 : 1 / 3 ≤ s_val)
        (hc : c_val ≤ 1 - Real.cos ((k : ℝ) * h)) (hc0 : 0 ≤ c_val)
        (hw : w_val ≤ ω (el k hk).1) (hw0 : 0 ≤ w_val) :
        399 / 100 * δ * c_val * s_val * w_val ≤ -(gz (el k hk) + gz (eNeg (el k hk))) := by
      have hgz : gz (el k hk) =
          pLaplaceVec 3 (Real.sin (δ + (k : ℝ) * h) - Real.sin δ) * ω (el k hk).1 := by
        have hu : u₀ (z + gridPoint h (el k hk).1) - u₀ z =
            Real.sin (δ + (k : ℝ) * h) - Real.sin δ := by
          change Real.sin ((z + gridPoint h (el k hk).1) 0) - Real.sin (z 0) = _
          rw [PiLp.add_apply, gridPoint_apply, show z 0 = δ from rfl]; dsimp [el]; ring_nf
        change pLaplaceVec 3 (u₀ (z + gridPoint h (el k hk).1) - u₀ z) * ω (el k hk).1 = _
        rw [hu]
      have hgz_neg : gz (eNeg (el k hk)) =
          pLaplaceVec 3 (Real.sin (δ - (k : ℝ) * h) - Real.sin δ) * ω (el k hk).1 := by
        have hu : u₀ (z + gridPoint h (eNeg (el k hk)).1) - u₀ z =
            Real.sin (δ - (k : ℝ) * h) - Real.sin δ := by
          change Real.sin ((z + gridPoint h (eNeg (el k hk)).1) 0) - Real.sin (z 0) = _
          rw [PiLp.add_apply, gridPoint_apply, show z 0 = δ from rfl]
          dsimp [eNeg, el]; push_cast; ring_nf
        change pLaplaceVec 3 (u₀ (z + gridPoint h (eNeg (el k hk)).1) - u₀ z) *
          ω (eNeg (el k hk)).1 = _
        have hsymm : ω (eNeg (el k hk)).1 = ω (el k hk).1 := by
          change ω (-((el k hk).1)) = ω (el k hk).1
          exact (hω.symm_and_nonneg (by norm_num) (by norm_num) hh_pos.le hr0 (el k hk).2).1
        rw [hu, hsymm]
      rw [hgz, hgz_neg, ← add_mul, ← neg_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hw0)
        (sin_pair_p3_term_le (δ := δ) (y := (k : ℝ) * h) (k := w_val) (c_val := c_val)
          (by norm_num [δ]) (by norm_num [δ]) (by linarith) hc hc0 hw hw0)
    have ht1 : (399 / 100 : ℝ) * δ * (119 / 1000) * (474 / 1000) * (4 / 3) ≤
        -(gz (f4 0) + gz (eNeg (f4 0))) :=
      hpair_eval 1 (by norm_num) (119 / 1000) (474 / 1000) (4 / 3)
        (by simpa only [Int.cast_one] using hs1) (by norm_num)
        (by simpa only [Int.cast_one] using hc1) (by norm_num) hw1 (by norm_num)
    have ht2 : (399 / 100 : ℝ) * δ * (449 / 1000) * (823 / 1000) * (1 / 2) ≤
        -(gz (f4 1) + gz (eNeg (f4 1))) :=
      hpair_eval 2 (by norm_num) (449 / 1000) (823 / 1000) (1 / 2)
        (by simpa only [Int.cast_ofNat] using hs2) (by norm_num)
        (by simpa only [Int.cast_ofNat] using hc2) (by norm_num) hw2 (by norm_num)
    have ht3 : (399 / 100 : ℝ) * δ * (90 / 100) * (99 / 100) * (18 / 100) ≤
        -(gz (f4 2) + gz (eNeg (f4 2))) :=
      hpair_eval 3 (by norm_num) (90 / 100) (99 / 100) (18 / 100)
        (by simpa only [Int.cast_ofNat] using hs3) (by norm_num)
        (by simpa only [Int.cast_ofNat] using hc3) (by norm_num) hw3 (by norm_num)
    have ht4 : (399 / 100 : ℝ) * δ * (135 / 100) * (90 / 100) * (88 / 1000) ≤
        -(gz (f4 3) + gz (eNeg (f4 3))) :=
      hpair_eval 4 (by norm_num) (135 / 100) (90 / 100) (88 / 1000)
        (by simpa only [Int.cast_ofNat] using hs4) (by norm_num)
        (by simpa only [Int.cast_ofNat] using hc4) (by norm_num) hw4 (by norm_num)
    have hSpos_lb : 2102 / 1000 * δ ≤ ∑ i : Fin 4, -(gz (f4 i) + gz (eNeg (f4 i))) := by
      rw [Fin.sum_univ_four]
      have hsum4 := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      have hnum : (2102 / 1000 : ℝ) ≤ 399 / 100 * (119 / 1000) * (474 / 1000) * (4 / 3) +
          399 / 100 * (449 / 1000) * (823 / 1000) * (1 / 2) +
          399 / 100 * (90 / 100) * (99 / 100) * (18 / 100) +
          399 / 100 * (135 / 100) * (90 / 100) * (88 / 1000) := by norm_num
      have hnum_δ := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ δ)
      linarith
    have htsum_pair_eq : -(2 * ∑' β, gz β) = ∑' β, -(gz β + gz (eNeg β)) := by
      rw [hdouble, tsum_neg]
    rw [hsum8, ← htsum_pair_eq] at hS_le
    have htsum_gz_ub : ∑' β, gz β ≤ -(2102 / 1000) * δ := by linarith
    have hu_z : u₀ z ≤ δ := by
      change Real.sin (z 0) ≤ δ; rw [show z 0 = δ from rfl]; exact Real.sin_le (by norm_num [δ])
    have htsum_op_eq : (∑' α : {α : Fin 1 → ℤ // α ≠ 0},
        pLaplaceVec 3 (u₀ (z + gridPoint h α.1) - u₀ z) * ω α.1) = ∑' β, gz β := rfl
    rw [htsum_op_eq]
    have hstep : u₀ z + τ * (∑' β, gz β + 0) ≤ -(108 / 100) * δ := by
      have h99 : (99 / 100 : ℝ) * ∑' β, gz β ≤ (99 / 100 : ℝ) * (-(2102 / 1000) * δ) :=
        mul_le_mul_of_nonneg_left htsum_gz_ub (by norm_num)
      have hδ : δ + (99 / 100 : ℝ) * (-(2102 / 1000) * δ) ≤ -(108 / 100) * δ := by
        have hnum : (1 : ℝ) + 99 / 100 * (-(2102 / 1000)) ≤ -(108 / 100) := by norm_num
        linarith [mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ δ)]
      rw [add_zero]
      change u₀ z + (99 / 100 : ℝ) * ∑' β : {β : Fin 1 → ℤ // β ≠ 0}, gz β ≤ -(108 / 100) * δ
      exact (add_le_add hu_z h99).trans hδ
    exact hstep
  have hnorm_z : ‖z - 0‖ = δ := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    have hz0 : z 0 = δ := rfl
    simp [Real.norm_eq_abs, hz0, δ]
  have hdc_le : dataConst 1 u₀ ≤ 1 := by
    have hsup : supNorm u₀ ≤ 1 := by rw [supNorm_def]; exact ciSup_le fun x ↦ Real.abs_sin_le_one _
    have hhw : HolderWith 1 1 u₀ := by
      rw [holderWith_one, lipschitzWith_iff_dist_le_mul]
      intro x y; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact (Real.abs_sin_sub_sin_le _ _).trans (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
    have hsem : holderSeminorm 1 u₀ ≤ 1 := by
      rw [holderSeminorm_def, Real.toNNReal_one]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top
        (hhw.eHolderNorm_le.trans_eq ENNReal.coe_one.symm)).trans_eq rfl
    rw [dataConst_def]; exact max_le hsem hsup
  have hmod_le : holderModulus 1 u₀ ‖z - 0‖ ≤ δ := by
    rw [holderModulus_def, hnorm_z, Real.rpow_one]
    exact mul_le_of_le_one_left (by norm_num [δ]) hdc_le
  rw [hU0, sub_zero]
  rw [sub_zero] at hmod_le ⊢
  have habs : (108 / 100 : ℝ) * δ ≤ |spaceSchemeSol ω 3 h τ 1 u₀ 0 1 z| :=
    (by linarith : (108 / 100 : ℝ) * δ ≤ -spaceSchemeSol ω 3 h τ 1 u₀ 0 1 z).trans (neg_le_abs _)
  have hstrict : δ < (108 / 100 : ℝ) * δ := by norm_num [δ]
  exact hmod_le.trans_lt (hstrict.trans_le habs)

/-- **Counterexample for verbatim `\label{as:cfl}` near `r = 1⁻`:** at `d = 1`, `p = 3`,
`s = 1 / 2`, `a = 1`, `T = 1`, `u₀ x = Real.sin (x 0)`, `f = 0`, `ω = schemeWeightMid`, for every
positive constant `K > 0` (in particular `K = cflConst`), there exist `h, r, τ ∈ (0, 1)`
satisfying `h ≤ (√1 / 2) * r` and the verbatim near-`1` CFL condition `τ ≤ K * r ^ 1 / |log r|`
for which BOTH the positivity/monotonicity step in `\label{lem:equi}` AND the spatial Hölder
stability bound `\eqref{scheme2}` of `\label{lem:equi}` fail. -/
theorem not_cfl_verbatim_near_one :
    ∀ K > (0 : ℝ), ∃ h ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
        h ≤ (Real.sqrt (1 : ℕ) / 2) * r ∧
        τ ≤ K * r ^ (1 : ℝ) / |Real.log r| ∧
        (let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
         let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
         1 - τ * (3 - 1) * (∑' β : {β : Fin 1 → ℤ // β ≠ 0},
           |u₀ (0 + gridPoint h β.1) - u₀ 0| ^ (3 - 2 : ℝ) * ω β.1) < 0 ∧
         ∃ z : EuclideanSpace ℝ (Fin 1),
           holderModulus 1 u₀ ‖z - 0‖ <
             |spaceSchemeSol ω 3 h τ 1 u₀ 0 1 z - spaceSchemeSol ω 3 h τ 1 u₀ 0 1 0|) := by
  intro K hK
  let c : ℝ := min (1 / 1000) (K / 2)
  have hc_pos : 0 < c := lt_min (by norm_num) (half_pos hK)
  have hc_le : c ≤ 1 / 1000 := min_le_left _ _
  have hc_K : c ≤ K / 2 := min_le_right _ _
  let r : ℝ := Real.exp (-c)
  have hr_gt : 99 / 100 < r := by
    have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    dsimp [r]; linarith
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc_pos)
  have hr0 : 0 < r := Real.exp_pos _
  let h : ℝ := r / 2
  let τ : ℝ := 99 / 100
  have hh_mem : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hr0, by dsimp [h]; linarith⟩
  have hτ_mem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhr : h ≤ (Real.sqrt (1 : ℕ) / 2) * r := by
    rw [Nat.cast_one, Real.sqrt_one]; dsimp [h]; linarith
  have hcfl_verb : τ ≤ K * r ^ (1 : ℝ) / |Real.log r| := by
    rw [Real.rpow_one, show |Real.log r| = c by simp [r, abs_of_neg (neg_neg_of_pos hc_pos)]]
    rw [le_div_iff₀ hc_pos]
    have h1 : (99 / 100 : ℝ) * c ≤ (99 / 100 : ℝ) * (K / 2) :=
      mul_le_mul_of_nonneg_left hc_K (by norm_num)
    have h2 : (99 / 100 : ℝ) * (K / 2) ≤ K * (99 / 100) := by nlinarith
    have h3 : K * (99 / 100) ≤ K * r := mul_le_mul_of_nonneg_left hr_gt.le hK.le
    dsimp [τ]; linarith
  exact ⟨h, hh_mem, r, ⟨hr0, hr_lt⟩, τ, hτ_mem, hhr, hcfl_verb,
    not_cfl_verbatim_step1 hr_gt hr_lt, not_cfl_verbatim_step2 hr_gt hr_lt⟩

end NearOneCounterexample

/-! ### Section 4: Spatial Regularity and Stability -/

section SpatialRegularityAndStability

private theorem hasDerivAt_signed_rpow_aux {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (q - 1) * s) (q * |t| ^ (q - 1)) t := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have hlin : (fun s : ℝ ↦ |s| ^ (1 - 1 : ℝ) * s) = id := by ext s; simp
    rw [hlin]; simpa using hasDerivAt_id t
  · have hqm1_pos : 0 < q - 1 := sub_pos.mpr hgt
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ q) := by
        filter_upwards [eventually_lt_nhds ht] with s hs
        rw [abs_of_neg hs, show (-s) ^ (q - 1) * s = -((-s) ^ (q - 1) * (-s)) by ring,
          ← Real.rpow_add_one (neg_pos.mpr hs).ne']; ring_nf
      rw [abs_of_neg ht]
      exact ((((hasDerivAt_id t).neg.rpow_const (p := q)
        (Or.inl (neg_pos.mpr ht).ne')).neg).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)).congr_of_eventuallyEq hev
    · simp only [abs_zero, Real.zero_rpow hqm1_pos.ne', mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (q - 1)) 0 :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr hqm1_pos.le)).continuousAt
      refine (by simpa [hqm1_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ ↦ |h| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [abs_zero, Real.zero_rpow hqm1_pos.ne', zero_mul, sub_zero, smul_eq_mul, zero_add]
      field_simp [hh]
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ q := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        rw [abs_of_pos hs, ← Real.rpow_add_one hs.ne']; ring_nf
      rw [abs_of_pos ht]
      exact (((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne')).congr_deriv
        (by simp only [id_eq]; ring)).congr_of_eventuallyEq hev

private theorem hasDerivAt_pLaplaceVec_real {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (pLaplaceVec p) ((p - 1) * |t| ^ (p - 2)) t := by
  rw [show (pLaplaceVec p : ℝ → ℝ) = fun s : ℝ ↦ |s| ^ ((p - 1) - 1) * s by
    ext s; rw [pLaplaceVec_real_eq, show (p - 1) - 1 = p - 2 by ring]]
  exact (hasDerivAt_signed_rpow_aux (q := p - 1) (by linarith) t).congr_deriv
    (by rw [show (p - 1) - 1 = p - 2 by ring])

/-- Mean-value difference factorization for `pLaplaceVec p` when `2 ≤ p`:
`pLaplaceVec p A - pLaplaceVec p B = (p - 1) * |η| ^ (p - 2) * (A - B)` for some
`η ∈ Set.uIcc A B`. -/
theorem pLaplaceVec_sub_eq_mul_of_mem_uIcc {p : ℝ} (hp : 2 ≤ p) (A B : ℝ) :
    ∃ η ∈ Set.uIcc A B, pLaplaceVec p A - pLaplaceVec p B = (p - 1) * |η| ^ (p - 2) * (A - B) := by
  rcases lt_trichotomy A B with hAB | rfl | hBA
  · obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (pLaplaceVec p)
      (fun t ↦ (p - 1) * |t| ^ (p - 2)) hAB
      (fun t _ ↦ (hasDerivAt_pLaplaceVec_real hp t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_pLaplaceVec_real hp t)
    refine ⟨η, ?_, ?_⟩
    · rw [Set.uIcc_of_le hAB.le]; exact Set.Ioo_subset_Icc_self hη
    · have hne : B - A ≠ 0 := sub_ne_zero.mpr hAB.ne'
      have hmul : pLaplaceVec p B - pLaplaceVec p A = (p - 1) * |η| ^ (p - 2) * (B - A) := by
        calc pLaplaceVec p B - pLaplaceVec p A
            = ((pLaplaceVec p B - pLaplaceVec p A) / (B - A)) * (B - A) :=
              (div_mul_cancel₀ _ hne).symm
          _ = (p - 1) * |η| ^ (p - 2) * (B - A) := by rw [hsl]
      linarith
  · exact ⟨A, Set.left_mem_uIcc, by simp⟩
  · obtain ⟨η, hη, hsl⟩ := exists_hasDerivAt_eq_slope (pLaplaceVec p)
      (fun t ↦ (p - 1) * |t| ^ (p - 2)) hBA
      (fun t _ ↦ (hasDerivAt_pLaplaceVec_real hp t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_pLaplaceVec_real hp t)
    refine ⟨η, ?_, ?_⟩
    · rw [Set.uIcc_of_ge hBA.le]; exact Set.Ioo_subset_Icc_self hη
    · have hne : A - B ≠ 0 := sub_ne_zero.mpr hBA.ne'
      calc pLaplaceVec p A - pLaplaceVec p B
          = ((pLaplaceVec p A - pLaplaceVec p B) / (A - B)) * (A - B) :=
            (div_mul_cancel₀ _ hne).symm
        _ = (p - 1) * |η| ^ (p - 2) * (A - B) := by rw [hsl]

/-- Summability of `discreteNonlocalOp ω p h φ x` for bounded functions `φ` when `1 < p`. -/
theorem summable_discreteNonlocalOp {d : ℕ} {ω : (Fin d → ℤ) → ℝ} {p h : ℝ}
    (hp : 1 < p) (hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1)
    (hω_sum : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ ω β.1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦
      pLaplaceVec p (φ (x + gridPoint h β.1) - φ x) * ω β.1 := by
  refine Summable.of_norm_bounded (hω_sum.mul_left ((2 * M) ^ (p - 1))) fun β ↦ ?_
  rw [norm_mul, norm_pLaplaceVec hp, Real.norm_of_nonneg (hω_nn β), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) (hω_nn β)
  exact (abs_sub _ _).trans (by linarith [hφ (x + gridPoint h β.1), hφ x])

/-- Unit-ball / exterior `tsum` splitting estimate against `weightSumConst` and
`weightMomentScale`. -/
theorem tsum_split_unit_ball_le {d : ℕ} (hd : 1 ≤ d) {s p a h r q : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)))
    (hhr : h ≤ (Real.sqrt d / 2) * r) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) {C_in C_out : ℝ} (hCin0 : 0 ≤ C_in) (hCout0 : 0 ≤ C_out)
    (hq0 : 0 ≤ q) (hq_bd : (∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
        ‖gridPoint h α.1‖ ^ q * ω α.1) ≤ weightSumConst s p d a * weightMomentScale s p q r)
    (h_in : ∀ y, ‖y‖ < 1 → g y ≤ C_in * ‖y‖ ^ q) (h_out : ∀ y, 1 ≤ ‖y‖ → g y ≤ C_out) :
    Summable (fun β : {β : Fin d → ℤ // β ≠ 0} ↦ g (gridPoint h β.1) * ω β.1) ∧
      (∑' β : {β : Fin d → ℤ // β ≠ 0}, g (gridPoint h β.1) * ω β.1) ≤
        C_in * (weightSumConst s p d a * weightMomentScale s p q r) +
          C_out * weightSumConst s p d a := by
  have hp0 : 0 < p := by linarith
  have hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg hs₁ hp0 hh.1.le hr.1 β.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hh.1 hr.1
  have hsumm : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ g (gridPoint h β.1) * ω β.1 := by
    refine Summable.of_nonneg_of_le (fun β ↦ mul_nonneg (hg0 _) (hω_nn β)) (fun β ↦ ?_)
      (hω_sum.mul_left (max C_in C_out))
    refine mul_le_mul_of_nonneg_right ?_ (hω_nn β)
    rcases lt_or_ge ‖gridPoint h β.1‖ 1 with hlt | hge
    · have hr1 : ‖gridPoint h β.1‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg _) hlt.le hq0
      exact (h_in _ hlt).trans (mul_le_of_le_one_right hCin0 hr1 |>.trans (le_max_left _ _))
    · exact (h_out _ hge).trans (le_max_right _ _)
  refine ⟨hsumm, ?_⟩
  let A : Set {β : Fin d → ℤ // β ≠ 0} := {β | ‖gridPoint h β.1‖ < 1}
  have hsplit := hsumm.tsum_subtype_add_tsum_subtype_compl (s := A)
  have hspec := weightSumConst_spec hd hs₀ hs₁ hp ha hh hr hhr hω
  let eIn : A ≃ {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} :=
    { toFun := fun β ↦ ⟨β.1.1, β.1.2, β.2⟩, invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, α.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eOut : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}) ≃
      {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖} :=
    { toFun := fun β ↦ ⟨β.1.1, β.1.2, not_lt.mp β.2⟩,
      invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, not_lt.mpr α.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h_in_sum : (∑' β : A, g (gridPoint h β.1.1) * ω β.1.1) ≤
      C_in * (weightSumConst s p d a * weightMomentScale s p q r) := by
    have hsumm_in : Summable fun β : A ↦ g (gridPoint h β.1.1) * ω β.1.1 :=
      hsumm.subtype (fun β ↦ β ∈ A)
    have hsumm_rhs : Summable fun β : A ↦ C_in * (‖gridPoint h β.1.1‖ ^ q * ω β.1.1) := by
      refine ((hω_sum.subtype (fun β ↦ β ∈ A)).mul_left C_in).of_nonneg_of_le
        (fun β ↦ mul_nonneg hCin0 (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hω_nn β.1)))
        (fun β ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hω_nn β.1)
          (Real.rpow_le_one (norm_nonneg _) β.2.le hq0)) hCin0)
    have h_in_pt : ∀ β : A,
        g (gridPoint h β.1.1) * ω β.1.1 ≤ C_in * (‖gridPoint h β.1.1‖ ^ q * ω β.1.1) :=
      fun β ↦ (mul_le_mul_of_nonneg_right (h_in _ β.2) (hω_nn β.1)).trans_eq (mul_assoc _ _ _)
    refine (hsumm_in.tsum_le_tsum h_in_pt hsumm_rhs).trans ?_
    have h_in_eq : (∑' β : A, ‖gridPoint h β.1.1‖ ^ q * ω β.1.1) =
        ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ q * ω α.1 :=
      Equiv.tsum_eq eIn (fun α ↦ ‖gridPoint h α.1‖ ^ q * ω α.1)
    rw [tsum_mul_left, h_in_eq]
    exact mul_le_mul_of_nonneg_left hq_bd hCin0
  have h_out_sum : (∑' β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}),
        g (gridPoint h β.1.1) * ω β.1.1) ≤ C_out * weightSumConst s p d a := by
    have hsumm_out : Summable fun β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}) ↦
        g (gridPoint h β.1.1) * ω β.1.1 := hsumm.subtype (fun β ↦ β ∈ (Aᶜ : Set _))
    have h_out_pt : ∀ β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}),
        g (gridPoint h β.1.1) * ω β.1.1 ≤ C_out * ω β.1.1 :=
      fun β ↦ mul_le_mul_of_nonneg_right (h_out _ (not_lt.mp β.2)) (hω_nn β.1)
    refine (hsumm_out.tsum_le_tsum h_out_pt
      ((hω_sum.subtype (fun β ↦ β ∈ (Aᶜ : Set _))).mul_left C_out)).trans ?_
    have h_out_eq : (∑' β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}), ω β.1.1) =
        ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1 :=
      Equiv.tsum_eq eOut (fun α ↦ ω α.1)
    rw [tsum_mul_left, h_out_eq]
    exact mul_le_mul_of_nonneg_left hspec.2.1 hCout0
  rw [← hsplit]; exact add_le_add h_in_sum h_out_sum

private theorem cfl_diff_sum_le_half {d : ℕ} (hd : 1 ≤ d) {s p a T h r τ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_bd : ∀ x, |φ x| ≤ dataConst a u₀ + T * dataConst a f)
    (hφ_hold : ∀ x z, |φ x - φ z| ≤ (dataConst a u₀ + T * dataConst a f) * ‖x - z‖ ^ a)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun β : {β : Fin d → ℤ // β ≠ 0} ↦
        |φ (x + gridPoint h β.1) - φ x| ^ (p - 2) * ω β.1) ∧
      τ * (p - 1) * (∑' β : {β : Fin d → ℤ // β ≠ 0},
        |φ (x + gridPoint h β.1) - φ x| ^ (p - 2) * ω β.1) ≤ 1 / 2 := by
  set L : ℝ := dataConst a u₀ + T * dataConst a f
  have hL0 : 0 ≤ L := add_nonneg (dataConst_nonneg a u₀) (mul_nonneg hT (dataConst_nonneg a f))
  have hspec := weightSumConst_spec hd hs₀ hs₁ hp ha hcfl.h_mem hcfl.r_mem hcfl.h_le hω
  have hsplit := tsum_split_unit_ball_le hd hs₀ hs₁ hp ha hcfl.h_mem hcfl.r_mem hcfl.h_le hω
    (g := fun y ↦ |φ (x + y) - φ x| ^ (p - 2)) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (C_in := L ^ (p - 2)) (C_out := (2 * L) ^ (p - 2)) (Real.rpow_nonneg hL0 _)
    (Real.rpow_nonneg (by positivity) _) (mul_nonneg ha.1.le (by linarith)) hspec.2.2.1
    (fun y _ ↦ by
      have hh : |φ (x + y) - φ x| ≤ L * ‖y‖ ^ a := by
        simpa [add_sub_cancel_left] using hφ_hold (x + y) x
      have hrp := Real.rpow_le_rpow (abs_nonneg _) hh (by linarith : 0 ≤ p - 2)
      rwa [Real.mul_rpow hL0 (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)] at hrp)
    (fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hφ_bd (x + y), hφ_bd x])) (by linarith))
  refine ⟨hsplit.1, ?_⟩
  have hS1 := one_le_weightMomentScale hcfl.r_mem s p (a * (p - 2))
  have h1p2 : 1 + (2 : ℝ) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 1) := by
    rw [show (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2 + 1) by ring_nf,
      Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ p - 2)]
  have hS_nn : 0 ≤ weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r :=
    mul_nonneg (weightSumConst_pos s p d a).le (weightMomentScale_nonneg hcfl.r_mem.1.le s p _)
  have htot : (∑' β : {β : Fin d → ℤ // β ≠ 0},
        |φ (x + gridPoint h β.1) - φ x| ^ (p - 2) * ω β.1) ≤
      (2 : ℝ) ^ (p - 1) * L ^ (p - 2) *
        (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) := by
    have h_out : (2 * L) ^ (p - 2) * weightSumConst s p d a ≤
        (2 : ℝ) ^ (p - 2) * L ^ (p - 2) *
          (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) := by
      rw [Real.mul_rpow (by norm_num) hL0]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (weightSumConst_pos s p d a).le hS1)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0 _))
    calc (∑' β : {β : Fin d → ℤ // β ≠ 0}, |φ (x + gridPoint h β.1) - φ x| ^ (p - 2) * ω β.1)
        ≤ L ^ (p - 2) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) +
            (2 * L) ^ (p - 2) * weightSumConst s p d a := hsplit.2
      _ ≤ L ^ (p - 2) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) +
            (2 : ℝ) ^ (p - 2) * L ^ (p - 2) *
              (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) :=
          add_le_add_right h_out _
      _ = (1 + (2 : ℝ) ^ (p - 2)) * L ^ (p - 2) *
            (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) := by ring
      _ ≤ (2 : ℝ) ^ (p - 1) * L ^ (p - 2) *
            (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1p2 (Real.rpow_nonneg hL0 _)) hS_nn
  have hL_le_base : L ^ (p - 2) ≤
      (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2) :=
    Real.rpow_le_rpow hL0 (by linarith [timeStepDerivConst_nonneg s p d a u₀]) (by linarith)
  have hrel := relation_cfl_tau hp ha hT hcfl
  have hp1_nn : 0 ≤ p - 1 := by linarith
  have h_step1 : (p - 1) * (2 : ℝ) ^ (p - 1) * weightSumConst s p d a * L ^ (p - 2) *
      (τ * weightMomentScale s p (a * (p - 2)) r) ≤
      (p - 1) * (2 : ℝ) ^ (p - 1) * weightSumConst s p d a *
        (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2) *
          cflConst s p d a T u₀ f :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL_le_base (mul_nonneg (mul_nonneg hp1_nn
        (Real.rpow_nonneg (by norm_num) _)) (weightSumConst_pos s p d a).le))
      hrel (mul_nonneg hcfl.tau_pos.le (weightMomentScale_nonneg hcfl.r_mem.1.le s p _))
      (mul_nonneg (mul_nonneg (mul_nonneg hp1_nn (Real.rpow_nonneg (by norm_num) _))
        (weightSumConst_pos s p d a).le) (Real.rpow_nonneg
          (by linarith [timeStepDerivConst_nonneg s p d a u₀]) _))
  have h_eq_half : (p - 1) * (2 : ℝ) ^ (p - 1) * weightSumConst s p d a *
      (dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2) *
        cflConst s p d a T u₀ f = 1 / 2 := by
    rw [cflConst_def]
    have hws_ne : weightSumConst s p d a ≠ 0 := (weightSumConst_pos s p d a).ne'
    have hbase_pos :
        0 < dataConst a u₀ + T * dataConst a f + 3 * timeStepDerivConst s p d a u₀ + 1 := by
      linarith [timeStepDerivConst_nonneg s p d a u₀]
    have hpow_ne : (dataConst a u₀ + T * dataConst a f +
        3 * timeStepDerivConst s p d a u₀ + 1) ^ (p - 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hbase_pos _).ne'
    have h2p_eq : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num) _]; ring_nf
    have h2m1_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [h2p_eq]; field_simp [(by linarith : p - 1 ≠ 0), h2m1_ne, hws_ne, hpow_ne]
  refine (mul_le_mul_of_nonneg_left htot (mul_nonneg hcfl.tau_pos.le hp1_nn)).trans ?_
  calc τ * (p - 1) * ((2 : ℝ) ^ (p - 1) * L ^ (p - 2) *
        (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r))
      = (p - 1) * (2 : ℝ) ^ (p - 1) * weightSumConst s p d a * L ^ (p - 2) *
          (τ * weightMomentScale s p (a * (p - 2)) r) := by ring
    _ ≤ 1 / 2 := h_step1.trans_eq h_eq_half

/-- `L^\infty` contraction of one explicit Euler step `φ ↦ φ + τ * discreteNonlocalOp ω p h φ`
on bounded `a`-Hölder pairs satisfying the CFL admissibility conditions. -/
theorem discreteNonlocalOp_sub_contraction {d : ℕ} (hd : 1 ≤ d) {s p a T h r τ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {u₀ v₀ f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcfl₁ : IsCFLAdmissible s p d a T u₀ f h r τ)
    (hcfl₂ : IsCFLAdmissible s p d a T v₀ g h r τ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁_bd : ∀ x, |φ₁ x| ≤ dataConst a u₀ + T * dataConst a f)
    (hφ₁_hold : ∀ x z, |φ₁ x - φ₁ z| ≤ (dataConst a u₀ + T * dataConst a f) * ‖x - z‖ ^ a)
    (hφ₂_bd : ∀ x, |φ₂ x| ≤ dataConst a v₀ + T * dataConst a g)
    (hφ₂_hold : ∀ x z, |φ₂ x - φ₂ z| ≤ (dataConst a v₀ + T * dataConst a g) * ‖x - z‖ ^ a)
    {M : ℝ} (hM : ∀ y, |φ₁ y - φ₂ y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |(φ₁ x - φ₂ x) + τ * (discreteNonlocalOp ω p h φ₁ x - discreteNonlocalOp ω p h φ₂ x)| ≤ M := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg hs₁ hp0 hcfl₁.h_mem.1.le hcfl₁.r_mem.1 β.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hcfl₁.h_mem.1 hcfl₁.r_mem.1
  have hsum1 := summable_discreteNonlocalOp (h := h) hp1 hω_nn hω_sum hφ₁_bd x
  have hsum2 := summable_discreteNonlocalOp (h := h) hp1 hω_nn hω_sum hφ₂_bd x
  have hη : ∀ β : {β : Fin d → ℤ // β ≠ 0}, ∃ η : ℝ,
      η ∈ Set.uIcc (φ₁ (x + gridPoint h β.1) - φ₁ x) (φ₂ (x + gridPoint h β.1) - φ₂ x) ∧
      pLaplaceVec p (φ₁ (x + gridPoint h β.1) - φ₁ x) -
        pLaplaceVec p (φ₂ (x + gridPoint h β.1) - φ₂ x) =
        (p - 1) * |η| ^ (p - 2) *
          ((φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1)) - (φ₁ x - φ₂ x)) := by
    intro β
    obtain ⟨η, hη_mem, heq⟩ := pLaplaceVec_sub_eq_mul_of_mem_uIcc hp.le
      (φ₁ (x + gridPoint h β.1) - φ₁ x) (φ₂ (x + gridPoint h β.1) - φ₂ x)
    exact ⟨η, hη_mem, by rw [heq]; ring⟩
  choose η hη_mem hη_eq using hη
  let c : {β : Fin d → ℤ // β ≠ 0} → ℝ := fun β ↦ τ * (p - 1) * |η β| ^ (p - 2) * ω β.1
  have hc_nn : ∀ β, 0 ≤ c β := fun β ↦ mul_nonneg (mul_nonneg (mul_nonneg hcfl₁.tau_pos.le
    (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)) (hω_nn β)
  have h1 := cfl_diff_sum_le_half hd hs₀ hs₁ hp ha hT hω hcfl₁ hφ₁_bd hφ₁_hold x
  have h2 := cfl_diff_sum_le_half hd hs₀ hs₁ hp ha hT hω hcfl₂ hφ₂_bd hφ₂_hold x
  have hη_pow_le : ∀ β, |η β| ^ (p - 2) ≤
      |φ₁ (x + gridPoint h β.1) - φ₁ x| ^ (p - 2) +
        |φ₂ (x + gridPoint h β.1) - φ₂ x| ^ (p - 2) := fun β ↦ by
    have hmem := hη_mem β; rw [Set.mem_uIcc] at hmem
    let d1 := |φ₁ (x + gridPoint h β.1) - φ₁ x|
    let d2 := |φ₂ (x + gridPoint h β.1) - φ₂ x|
    have habs : |η β| ≤ max d1 d2 := by
      rcases hmem with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact abs_le.mpr
          ⟨by linarith [neg_abs_le (φ₁ (x + gridPoint h β.1) - φ₁ x), le_max_left d1 d2],
            hhi.trans (le_trans (le_abs_self _) (le_max_right _ _))⟩
      · exact abs_le.mpr
          ⟨by linarith [neg_abs_le (φ₂ (x + gridPoint h β.1) - φ₂ x), le_max_right d1 d2],
            hhi.trans (le_trans (le_abs_self _) (le_max_left _ _))⟩
    have hη_le : |η β| ^ (p - 2) ≤ (max d1 d2) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
    rcases le_total d1 d2 with hle | hle
    · rw [max_eq_right hle] at hη_le
      exact hη_le.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [max_eq_left hle] at hη_le
      exact hη_le.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hsumm_rhs : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦
      τ * (p - 1) * (|φ₁ (x + gridPoint h β.1) - φ₁ x| ^ (p - 2) * ω β.1 +
        |φ₂ (x + gridPoint h β.1) - φ₂ x| ^ (p - 2) * ω β.1) :=
    (h1.1.add h2.1).mul_left (τ * (p - 1))
  have hc_le : ∀ β, c β ≤ τ * (p - 1) * (|φ₁ (x + gridPoint h β.1) - φ₁ x| ^ (p - 2) * ω β.1 +
      |φ₂ (x + gridPoint h β.1) - φ₂ x| ^ (p - 2) * ω β.1) := fun β ↦ by
    simpa [c, add_mul, mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hη_pow_le β) (hω_nn β))
      (mul_nonneg hcfl₁.tau_pos.le (by linarith))
  have hsumm_c : Summable c := Summable.of_nonneg_of_le hc_nn hc_le hsumm_rhs
  have hsum_c_le : ∑' β, c β ≤ 1 := by
    refine (hsumm_c.tsum_le_tsum hc_le hsumm_rhs).trans ?_
    rw [tsum_mul_left, h1.1.tsum_add h2.1, mul_add]; linarith [h1.2, h2.2]
  have hsumm_cφ : Summable fun β ↦ c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1)) :=
    Summable.of_norm_bounded (hsumm_c.mul_right M) fun β ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn β)]
      exact mul_le_mul_of_nonneg_left (hM _) (hc_nn β)
  have hop_eq : τ * (discreteNonlocalOp ω p h φ₁ x - discreteNonlocalOp ω p h φ₂ x) =
      (∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1))) -
        (∑' β, c β) * (φ₁ x - φ₂ x) := by
    rw [discreteNonlocalOp_def, discreteNonlocalOp_def, ← hsum1.tsum_sub hsum2, ← tsum_mul_left]
    have hterm_eq : (fun β : {β : Fin d → ℤ // β ≠ 0} ↦ τ *
          ((pLaplaceVec p (φ₁ (x + gridPoint h β.1) - φ₁ x) * ω β.1) -
            pLaplaceVec p (φ₂ (x + gridPoint h β.1) - φ₂ x) * ω β.1)) =
        fun β ↦ c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1)) -
          c β * (φ₁ x - φ₂ x) := by
      ext β; rw [← sub_mul, hη_eq β]; dsimp [c]; ring
    rw [hterm_eq, hsumm_cφ.tsum_sub (hsumm_c.mul_right _), tsum_mul_right]
  rw [hop_eq, show (φ₁ x - φ₂ x) +
      ((∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1))) -
        (∑' β, c β) * (φ₁ x - φ₂ x)) =
      (1 - ∑' β, c β) * (φ₁ x - φ₂ x) +
        ∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1)) by ring]
  have h1c_nn : 0 ≤ 1 - ∑' β, c β := sub_nonneg.mpr hsum_c_le
  have hsum_abs : |∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1))| ≤
      (∑' β, c β) * M := by
    refine (norm_tsum_le_tsum_norm hsumm_cφ.norm).trans ?_
    refine (hsumm_cφ.norm.tsum_le_tsum (fun β ↦ ?_) (hsumm_c.mul_right M)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn β)]
      exact mul_le_mul_of_nonneg_left (hM _) (hc_nn β)
    · rw [tsum_mul_right]
  calc |(1 - ∑' β, c β) * (φ₁ x - φ₂ x) +
        ∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1))|
      ≤ |(1 - ∑' β, c β) * (φ₁ x - φ₂ x)| +
          |∑' β, c β * (φ₁ (x + gridPoint h β.1) - φ₂ (x + gridPoint h β.1))| := abs_add_le _ _
    _ ≤ (1 - ∑' β, c β) * M + (∑' β, c β) * M := by
        rw [abs_mul, abs_of_nonneg h1c_nn]
        exact add_le_add (mul_le_mul_of_nonneg_left (hM x) h1c_nn) hsum_abs
    _ = M := by ring

end SpatialRegularityAndStability

end Papers.arxiv_2303_02502
end
end
