module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.StochasticStep
public import PaperLib.Analysis.Spectral.CompactPositiveScale
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all Papers.arxiv_2309_07779.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Divergence Without Range Condition, Kernel Equivalences, and Examples

This module formalizes Section 4.3 and Section 2 of
`arXiv:2309.07779v5` (*Convergence analysis of online algorithms for vector-valued kernel
regression*, Michael Griebel & Peter Oswald):

1. **Line 1040 discrepancy and sharp concavity repair**: explicit counterexample
   `log_one_sub_gt_neg_log_two_false` at `x = 1 / 2` to `log (1 - x) ≥ -log 2 * x`, together
   with the sharp concavity bound `neg_two_mul_log_two_mul_le_log_one_sub` on `[0, 1 / 2]` and
   the telescoping step-size sum bound `sum_stepParam_le`.
2. **Divergence without `g ∈ Set.range P_ρ`**: expected trajectory
   `expectedTrajectory`, closed-form mode expansion `repr_expectedTrajectory_eq`,
   amplification lower bound `divSumFactor_lower_bound`, and divergence of
   `‖E[u^{(m)}]‖^2` and `E[‖u^{(m)}‖^2]` (`tendsto_norm_sq_expectation_onlineSeq_atTop`,
   `tendsto_expectation_norm_sq_onlineSeq_atTop`).
3. **Kernel boundedness equivalences and Section 2 examples**:
   - Equivalence of `IsBoundedFeature`, `opKernel` bound,
     and `pointCovOp` bound (line 355).
   - Scalar RKHS feature map (`scalarFeatureMap`), integral covariance formula
     `covOp_scalarFeatureMap_apply`, and `ℓ²(ℕ)` CONS representation (`consEll2FeatureMap`).
   - Multiplicative Brownian-bridge / `H_0^1([0, 1])` kernel on `Lp Y 2` (`brownianBridgeFeature`)
     with boundedness `Λ = 1 / 4`, weak measurability, adjoint evaluation formula, and
     `K(ω, θ) = (min ω θ - ω θ) I`.
   - Cesàro averaging recursion (`avgSeq_succ_eq`, line 626).

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 339–356 (`\label{AssR2}`,
and line 355), lines 497–552, lines 625–636 (line 626), and lines 988–1081.

## Formalization notes

At `CA_LearningPaper_Revision_Accepted_final.tex` line 1040, the paper writes
`log (1 - x) ≥ -log 2 * x` for `x = μ_m λ ∈ [0, 1 / 2]`. This fails at `x = 1 / 2`, where
`log (1 - 1 / 2) = -log 2 < -(log 2) / 2`. Concavity of `log` yields the sharp bound
`log (1 - x) ≥ -2 * log 2 * x` (`neg_two_mul_log_two_mul_le_log_one_sub`), under which all
subsequent bounds in Section 4.3 hold after adjusting the multiplicative constant by `2`.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace Interval symmDiff

section ConcavityAndStepSum

/-- Counterexample showing the inequality `log (1 - x) ≥ -log 2 * x` stated at
`CA_LearningPaper_Revision_Accepted_final.tex` line 1040 fails on `[0, 1 / 2]` (at `x = 1 / 2`). -/
theorem log_one_sub_gt_neg_log_two_false :
    ¬ (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), -(Real.log 2 * x) ≤ Real.log (1 - x)) := by
  intro h
  have hhalf := h (1 / 2) ⟨by norm_num, le_rfl⟩
  have h1 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [h1, Real.log_inv] at hhalf
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- Sharp concavity bound on `[0, 1 / 2]`: `-(2 * Real.log 2 * x) ≤ Real.log (1 - x)`. -/
theorem neg_two_mul_log_two_mul_le_log_one_sub :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), -(2 * Real.log 2 * x) ≤ Real.log (1 - x) := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 / 2 := hx.2
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  have harg : (1 - 2 * x) • (1 : ℝ) + (2 * x) • (1 / 2 : ℝ) = 1 - x := by
    simp only [smul_eq_mul]
    ring
  have hlhs : (1 - 2 * x) • Real.log 1 + (2 * x) • Real.log (1 / 2) =
      -(2 * Real.log 2 * x) := by
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hhalf, Real.log_inv]
    ring
  rwa [harg, hlhs] at hconc

private lemma rpow_neg_le_diff_rpow_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (l : ℕ) :
    ((l : ℝ) + 1) ^ (-t) ≤
      ((2 : ℝ) ^ t / (1 - t)) * (((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t)) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (1 - t)
  have ha : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hab : (l : ℝ) + 1 < (l : ℝ) + 2 := by linarith
  have hcont : ContinuousOn φ (Set.Icc ((l : ℝ) + 1) ((l : ℝ) + 2)) := by
    intro x hx
    refine (Real.continuousAt_rpow_const x (1 - t) (Or.inl ?_)).continuousWithinAt
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.Ioo ((l : ℝ) + 1) ((l : ℝ) + 2),
      HasDerivAt φ ((1 - t) * x ^ (-t)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 - t) (Or.inl hx0)
    simpa only [show (1 - t) - 1 = -t by ring] using hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hab hcont hderiv
  have hc0 : 0 < c := ha.trans hc.1
  have hcle : c ≤ 2 * ((l : ℝ) + 1) := by
    have h1 : c < (l : ℝ) + 2 := hc.2
    have h2 : (l : ℝ) + 2 ≤ 2 * ((l : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    exact h1.le.trans h2
  have hrpow : (2 * ((l : ℝ) + 1)) ^ (-t) ≤ c ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos hc0 hcle (by linarith)
  have hsplit : (2 * ((l : ℝ) + 1)) ^ (-t) = (2 : ℝ) ^ (-t) * ((l : ℝ) + 1) ^ (-t) :=
    Real.mul_rpow (by norm_num) ha.le
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hden : ((l : ℝ) + 2) - ((l : ℝ) + 1) = 1 := by ring
  rw [hden, div_one] at hslope
  have hcomb : (1 - t) * ((2 : ℝ) ^ (-t) * ((l : ℝ) + 1) ^ (-t)) ≤
      ((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t) := by
    calc (1 - t) * ((2 : ℝ) ^ (-t) * ((l : ℝ) + 1) ^ (-t))
        ≤ (1 - t) * c ^ (-t) := mul_le_mul_of_nonneg_left (hsplit ▸ hrpow) h1t.le
      _ = ((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t) := hslope
  have hpos2t : 0 ≤ (2 : ℝ) ^ t / (1 - t) :=
    div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t) h1t.le
  have hmul := mul_le_mul_of_nonneg_left hcomb hpos2t
  have h2t : ((2 : ℝ) ^ t / (1 - t)) * ((1 - t) * ((2 : ℝ) ^ (-t) * ((l : ℝ) + 1) ^ (-t))) =
      ((l : ℝ) + 1) ^ (-t) := by
    have h2prod : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc ((2 : ℝ) ^ t / (1 - t)) * ((1 - t) * ((2 : ℝ) ^ (-t) * ((l : ℝ) + 1) ^ (-t)))
        = ((1 - t) / (1 - t)) * ((2 : ℝ) ^ t * (2 : ℝ) ^ (-t)) * ((l : ℝ) + 1) ^ (-t) := by ring
      _ = 1 * 1 * ((l : ℝ) + 1) ^ (-t) := by rw [div_self h1t.ne', h2prod]
      _ = ((l : ℝ) + 1) ^ (-t) := by ring
  linarith

/-- Upper bound for partial sums of the polynomial step-size schedule `stepParam A t` when
`0 ≤ A` and `0 < t < 1`. -/
theorem sum_stepParam_le {A t : ℝ} (hA : 0 ≤ A) (ht0 : 0 < t) (ht1 : t < 1)
    {k m : ℕ} (hkm : k ≤ m) :
    ∑ l ∈ Finset.Ico k m, stepParam A t l ≤
      (A * (2 : ℝ) ^ t / (1 - t)) * (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)) := by
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 - t)
  have hterm : ∀ l : ℕ, stepParam A t l ≤
      (A * (2 : ℝ) ^ t / (1 - t)) * (g (l + 1) - g l) := fun l ↦ by
    have hl : 0 < (l : ℝ) + 1 := by positivity
    have heq : stepParam A t l = A * ((l : ℝ) + 1) ^ (-t) := by
      rw [stepParam_apply, Real.rpow_neg hl.le, div_eq_mul_inv]
    have hg1 : g (l + 1) = ((l : ℝ) + 2) ^ (1 - t) := by
      dsimp only [g]
      push_cast
      ring_nf
    rw [heq, hg1]
    calc A * ((l : ℝ) + 1) ^ (-t)
        ≤ A * (((2 : ℝ) ^ t / (1 - t)) *
            (((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_diff_rpow_one_sub ht0 ht1 l) hA
      _ = (A * (2 : ℝ) ^ t / (1 - t)) * (((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t)) := by
          ring
  have htele : ∑ l ∈ Finset.Ico k m, (g (l + 1) - g l) = g m - g k := by
    rw [Finset.sum_Ico_eq_sub _ hkm, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  calc ∑ l ∈ Finset.Ico k m, stepParam A t l
      ≤ ∑ l ∈ Finset.Ico k m, (A * (2 : ℝ) ^ t / (1 - t)) * (g (l + 1) - g l) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (A * (2 : ℝ) ^ t / (1 - t)) * ∑ l ∈ Finset.Ico k m, (g (l + 1) - g l) :=
        (Finset.mul_sum _ _ _).symm
    _ = (A * (2 : ℝ) ^ t / (1 - t)) * (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)) := by
        rw [htele]

/-- Exponential lower bound on the product `∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam)`
combining the concavity bound on `log (1 - x)` with `sum_stepParam_le`. -/
theorem prod_one_sub_stepParam_ge {A t lam : ℝ} (hA0 : 0 < A) (ht0 : 0 < t) (ht1 : t < 1)
    (hlam0 : 0 ≤ lam) (hAlam : A * lam ≤ 1 / 2) {k m : ℕ} (hkm : k ≤ m) :
    Real.exp (-(2 * Real.log 2 * (A * (2 : ℝ) ^ t / (1 - t)) * lam *
        (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)))) ≤
      ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := by
  have hmem : ∀ l : ℕ, stepParam A t l * lam ∈ Set.Icc (0 : ℝ) (1 / 2) := fun l ↦ by
    refine ⟨mul_nonneg (stepParam_pos hA0 t l).le hlam0, ?_⟩
    exact (mul_le_mul_of_nonneg_right (stepParam_le hA0.le ht0.le l) hlam0).trans hAlam
  have hpos : ∀ l : ℕ, 0 < 1 - stepParam A t l * lam := fun l ↦ by
    linarith [(hmem l).2]
  have hprod : ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) =
      Real.exp (∑ l ∈ Finset.Ico k m, Real.log (1 - stepParam A t l * lam)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    exact (Real.exp_log (hpos l)).symm
  rw [hprod]
  refine Real.exp_le_exp.mpr ?_
  have hlog : -(2 * Real.log 2 * lam) * ∑ l ∈ Finset.Ico k m, stepParam A t l ≤
      ∑ l ∈ Finset.Ico k m, Real.log (1 - stepParam A t l * lam) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hl := neg_two_mul_log_two_mul_le_log_one_sub (stepParam A t l * lam) (hmem l)
    linarith
  have hsum := sum_stepParam_le hA0.le ht0 ht1 hkm
  have hneg : -(2 * Real.log 2 * lam) ≤ 0 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith
  calc -(2 * Real.log 2 * (A * (2 : ℝ) ^ t / (1 - t)) * lam *
          (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)))
      = -(2 * Real.log 2 * lam) *
          ((A * (2 : ℝ) ^ t / (1 - t)) * (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t))) := by
        ring
    _ ≤ -(2 * Real.log 2 * lam) * ∑ l ∈ Finset.Ico k m, stepParam A t l :=
        mul_le_mul_of_nonpos_left hsum hneg
    _ ≤ ∑ l ∈ Finset.Ico k m, Real.log (1 - stepParam A t l * lam) := hlog

end ConcavityAndStepSum

section DivergenceSection43

/-- Expected trajectory `U^{(m)} = E[u^{(m)}]` generated by the deterministic affine recursion
`U^{(m+1)} = α_m (I - μ_m P_ρ) U^{(m)} + α_m μ_m g`. -/
noncomputable def expectedTrajectory {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) [IsFiniteMeasure ρ]
    (A t : ℝ) (u₀ g : V) : ℕ → V
  | 0 => u₀
  | m + 1 =>
      regParam m • ((1 - stepParam A t m • covOp R ρ hmeas hbdd)
        (expectedTrajectory R ρ hmeas hbdd A t u₀ g m)) +
        (regParam m * stepParam A t m) • g

@[simp]
theorem expectedTrajectory_zero {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) [IsFiniteMeasure ρ]
    (A t : ℝ) (u₀ g : V) :
    expectedTrajectory R ρ hmeas hbdd A t u₀ g 0 = u₀ := by
  rw [expectedTrajectory]

@[simp]
theorem expectedTrajectory_succ {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) [IsFiniteMeasure ρ]
    (A t : ℝ) (u₀ g : V) (m : ℕ) :
    expectedTrajectory R ρ hmeas hbdd A t u₀ g (m + 1) =
      regParam m • ((1 - stepParam A t m • covOp R ρ hmeas hbdd)
        (expectedTrajectory R ρ hmeas hbdd A t u₀ g m)) +
        (regParam m * stepParam A t m) • g := by
  rw [expectedTrajectory]

/-- Exact identification `E[u^{(m)}] = expectedTrajectory ... m` by induction via
`integral_onlineSeq_succ`. -/
theorem integral_onlineSeq_eq_expectedTrajectory {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, Measurable (samples k))
    (hs_law : ∀ k : ℕ, HasLaw (samples k) μ P)
    (hs_indep : iIndepFun samples P)
    (A t : ℝ) (u₀ : V) :
    ∀ m : ℕ,
      ∫ ω₀, onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m ∂P =
        expectedTrajectory R μ.fst hmeas hbdd A t u₀ (meanFeatureOutput R μ) m
  | 0 => by
      have heq : (fun ω₀ ↦ onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) 0) =
          fun _ ↦ u₀ := by
        funext ω₀
        exact onlineSeq_zero _ _ _ _ _
      rw [heq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        expectedTrajectory_zero]
  | m + 1 => by
      have ih := integral_onlineSeq_eq_expectedTrajectory hmeas hbdd hy2 hs_meas hs_law hs_indep
        A t u₀ m
      have hsucc := integral_onlineSeq_succ (N := ⊤) hmeas hbdd hy2
        (fun k _ ↦ hs_meas k) (fun k _ ↦ hs_law k)
        (iIndepFun_subtype_of_iIndepFun hs_indep)
        regParam (stepParam A t) u₀ (m := m) le_top
      rw [hsucc, ih, expectedTrajectory_succ]

/-- Damping factor `ε_m(λ) = ∏_{l=0}^{m-1} (1 - μ_l λ)` in the mode expansion. -/
noncomputable def epsFactor (μ_step : ℕ → ℝ) (lam : ℝ) (m : ℕ) : ℝ :=
  ∏ l ∈ Finset.range m, (1 - μ_step l * lam)

@[simp]
theorem epsFactor_zero (μ_step : ℕ → ℝ) (lam : ℝ) : epsFactor μ_step lam 0 = 1 := by
  simp [epsFactor]

@[simp]
theorem epsFactor_succ (μ_step : ℕ → ℝ) (lam : ℝ) (m : ℕ) :
    epsFactor μ_step lam (m + 1) = epsFactor μ_step lam m * (1 - μ_step m * lam) := by
  simp [epsFactor, Finset.prod_range_succ]

theorem epsFactor_pos {μ_step : ℕ → ℝ} {lam : ℝ} (h : ∀ l, μ_step l * lam < 1) (m : ℕ) :
    0 < epsFactor μ_step lam m :=
  Finset.prod_pos fun l _ ↦ sub_pos.mpr (h l)

theorem epsFactor_le_one {μ_step : ℕ → ℝ} {lam : ℝ}
    (h0 : ∀ l, 0 ≤ μ_step l * lam) (h1 : ∀ l, μ_step l * lam ≤ 1) (m : ℕ) :
    epsFactor μ_step lam m ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ ↦ sub_nonneg.mpr (h1 l)) fun l _ ↦ by linarith [h0 l]

/-- Amplification factor `d_m(λ) = ∑_{k=1}^m k μ_{k-1} ∏_{l=k}^{m-1} (1 - μ_l λ)`
(`CA_LearningPaper_Revision_Accepted_final.tex` line 1013). -/
noncomputable def divSumFactor (μ_step : ℕ → ℝ) (lam : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * μ_step (k - 1) * ∏ l ∈ Finset.Ico k m, (1 - μ_step l * lam)

@[simp]
theorem divSumFactor_zero (μ_step : ℕ → ℝ) (lam : ℝ) : divSumFactor μ_step lam 0 = 0 := by
  simp [divSumFactor]

theorem divSumFactor_succ (μ_step : ℕ → ℝ) (lam : ℝ) (m : ℕ) :
    divSumFactor μ_step lam (m + 1) =
      (1 - μ_step m * lam) * divSumFactor μ_step lam m + ((m : ℝ) + 1) * μ_step m := by
  rw [divSumFactor, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
  have htop : ((m + 1 : ℕ) : ℝ) * μ_step (m + 1 - 1) *
      ∏ l ∈ Finset.Ico (m + 1) (m + 1), (1 - μ_step l * lam) = ((m : ℝ) + 1) * μ_step m := by
    simp
  have hrest : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * μ_step (k - 1) *
      ∏ l ∈ Finset.Ico k (m + 1), (1 - μ_step l * lam) =
      (1 - μ_step m * lam) * divSumFactor μ_step lam m := by
    rw [divSumFactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [Finset.prod_Ico_succ_top hkm]
    ring
  rw [htop, hrest]

theorem divSumFactor_nonneg {μ_step : ℕ → ℝ} {lam : ℝ}
    (hμ : ∀ k, 0 ≤ μ_step k) (h1 : ∀ l, μ_step l * lam ≤ 1) (m : ℕ) :
    0 ≤ divSumFactor μ_step lam m := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hμ (k - 1))) ?_
  exact Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (h1 l)

/-- Spectral mode expansion of `expectedTrajectory` along an eigenbasis of `P_ρ`. -/
theorem repr_expectedTrajectory_eq {Ω Y V ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) [IsFiniteMeasure ρ]
    (b : HilbertBasis ι ℝ V) {eigval : ι → ℝ}
    (hTb : ∀ i, covOp R ρ hmeas hbdd (b i) = eigval i • b i)
    (A t : ℝ) (u₀ g : V) (i : ι) :
    ∀ m : ℕ,
      b.repr (expectedTrajectory R ρ hmeas hbdd A t u₀ g m) i =
        (1 / ((m : ℝ) + 1)) *
          (epsFactor (stepParam A t) (eigval i) m * b.repr u₀ i +
            divSumFactor (stepParam A t) (eigval i) m * b.repr g i)
  | 0 => by simp
  | m + 1 => by
      have ih := repr_expectedTrajectory_eq R ρ hmeas hbdd b hTb A t u₀ g i m
      set Pρ := covOp R ρ hmeas hbdd
      set U := expectedTrajectory R ρ hmeas hbdd A t u₀ g m
      have hsymm : (Pρ : V →ₗ[ℝ] V).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (ContinuousLinearMap.nonneg_iff_isPositive.mp
            (isPositive_covOp R ρ hmeas hbdd)).isSelfAdjoint
      have hsymm_eq : ⟪b i, Pρ U⟫ = ⟪Pρ (b i), U⟫ := (hsymm (b i) U).symm
      have hP_repr : b.repr (Pρ U) i = eigval i * b.repr U i := by
        rw [b.repr_apply_apply, hsymm_eq, hTb i, inner_smul_left,
          RCLike.conj_to_real, b.repr_apply_apply]
      have hstep_repr : b.repr ((1 - stepParam A t m • Pρ) U) i =
          (1 - stepParam A t m * eigval i) * b.repr U i := by
        have hsub : (1 - stepParam A t m • Pρ) U = U - stepParam A t m • Pρ U := rfl
        rw [hsub, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hP_repr]
        ring
      rw [expectedTrajectory_succ, map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_smul,
        lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hstep_repr, ih, epsFactor_succ, divSumFactor_succ, regParam_apply]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm1]
      ring

private lemma sub_rpow_one_sub_le_of_lt {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha : 0 < a) (hab : a < b) :
    b ^ (1 - t) - a ^ (1 - t) ≤ (1 - t) * (b - a) * a ^ (-t) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (1 - t)
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    intro x hx
    refine (Real.continuousAt_rpow_const x (1 - t) (Or.inl ?_)).continuousWithinAt
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt φ ((1 - t) * x ^ (-t)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 - t) (Or.inl hx0)
    simpa only [show (1 - t) - 1 = -t by ring] using hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hab hcont hderiv
  have hcle : c ^ (-t) ≤ a ^ (-t) := Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : b ^ (1 - t) - a ^ (1 - t) = (1 - t) * c ^ (-t) * (b - a) := by
    rw [eq_div_iff hba.ne'] at hslope
    linarith
  rw [hdiff]
  calc (1 - t) * c ^ (-t) * (b - a)
      ≤ (1 - t) * a ^ (-t) * (b - a) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle h1t.le) hba.le
    _ = (1 - t) * (b - a) * a ^ (-t) := by ring

/-- Lower bound for `divSumFactor (stepParam A t) lam m` on the active spectral band
`C₁ (m + 1) ^ (t - 1) ≤ lam ≤ Λ` for `m ≥ m₀`. -/
theorem divSumFactor_lower_bound {Λ A t : ℝ} (hΛ : 0 < Λ) (hA0 : 0 < A)
    (hA : A ≤ (2 * Λ)⁻¹) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (C₀ C₁ : ℝ) (m₀ : ℕ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {lam : ℝ} {m : ℕ}, m₀ ≤ m → C₁ * ((m : ℝ) + 1) ^ (t - 1) ≤ lam → lam ≤ Λ →
        C₀ * ((m : ℝ) + 1) * lam⁻¹ ≤ divSumFactor (stepParam A t) lam m := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 * Real.log 2 * (A * (2 : ℝ) ^ t / (1 - t))
  have hC : 0 < C := by positivity
  let C₁ : ℝ := 2 * Real.log 2 / C
  have hC₁ : 0 < C₁ := by positivity
  let C₂ : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / (1 - t))
  have hC₂ : 0 < C₂ := by positivity
  let C₀ : ℝ := A * Real.log 2 * C₂ / (2 * (1 - t) * C)
  have hC₀ : 0 < C₀ := by positivity
  let m₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / (1 - t)))
  refine ⟨C₀, C₁, m₀, hC₀, hC₁, ?_⟩
  intro lam m hm hlam_lo hlam_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlam_pos : 0 < lam := by
    have h1 : 0 < C₁ * ((m : ℝ) + 1) ^ (t - 1) := by positivity
    exact h1.trans_le hlam_lo
  have hAlam : A * lam ≤ 1 / 2 := by
    calc A * lam ≤ (2 * Λ)⁻¹ * Λ :=
          mul_le_mul hA hlam_hi hlam_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [hΛ.ne']
  have hm_rpow : 2 < ((m : ℝ) + 1) ^ (1 - t) := by
    have hceil : (2 : ℝ) ^ (1 / (1 - t)) ≤ (m₀ : ℝ) := Nat.le_ceil _
    have hlt : (2 : ℝ) ^ (1 / (1 - t)) < (m : ℝ) + 1 := by
      have hm_le : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hlt h1t
    have h2 : ((2 : ℝ) ^ (1 / (1 - t))) ^ (1 - t) = 2 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1t.ne', Real.rpow_one]
    rwa [h2] at hpow
  let T : ℝ := ((m : ℝ) + 1) ^ (1 - t) - Real.log 2 / (C * lam)
  have hT_lo : (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 - t) ≤ T := by
    have hpow_eq : ((m : ℝ) + 1) ^ (t - 1) = (((m : ℝ) + 1) ^ (1 - t))⁻¹ := by
      rw [← Real.rpow_neg hm_pos.le]
      congr 1
      ring
    have hmul : 2 * Real.log 2 ≤ C * (lam * ((m : ℝ) + 1) ^ (1 - t)) := by
      have hdiv_le : 2 * Real.log 2 / C ≤ lam * ((m : ℝ) + 1) ^ (1 - t) := by
        calc 2 * Real.log 2 / C = C₁ := rfl
          _ = C₁ * ((m : ℝ) + 1) ^ (t - 1) * ((m : ℝ) + 1) ^ (1 - t) := by
              rw [hpow_eq, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm_pos _).ne', mul_one]
          _ ≤ lam * ((m : ℝ) + 1) ^ (1 - t) :=
              mul_le_mul_of_nonneg_right hlam_lo (Real.rpow_nonneg hm_pos.le _)
      exact (div_le_iff₀' hC).mp hdiv_le
    have hdiv : Real.log 2 / (C * lam) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 - t) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    dsimp only [T]
    linarith
  have h1T : 1 < T := by linarith
  have hTm : T < ((m : ℝ) + 1) ^ (1 - t) := by
    dsimp only [T]
    linarith [show 0 < Real.log 2 / (C * lam) by positivity]
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    norm_num at hm_rpow
  let S : Finset ℕ := (Finset.range m).filter (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - t) < T)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.cast_zero, zero_add, Real.one_rpow]
    exact ⟨hm1, h1T⟩
  let k₀ : ℕ := S.max' ⟨0, h0S⟩
  have hk₀_mem : k₀ ∈ S := S.max'_mem ⟨0, h0S⟩
  have hk₀_lt_m : k₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_lt_T : ((k₀ : ℝ) + 1) ^ (1 - t) < T := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_ge_T : T ≤ ((k₀ : ℝ) + 2) ^ (1 - t) := by
    by_cases htop : k₀ + 1 = m
    · have heq : (k₀ : ℝ) + 2 = (m : ℝ) + 1 := by
        have : ((k₀ + 1 : ℕ) : ℝ) = (m : ℝ) := congrArg Nat.cast htop
        push_cast at this
        linarith
      rw [heq]
      exact hTm.le
    · have hk1_lt : k₀ + 1 < m := lt_of_le_of_ne hk₀_lt_m htop
      by_contra hnot
      have hlt : (((k₀ + 1 : ℕ) : ℝ) + 1) ^ (1 - t) < T := by
        push_cast
        simpa only [add_assoc, one_add_one_eq_two] using not_le.mp hnot
      have hk1_mem : k₀ + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hk1_lt, hlt⟩
      have hle := Finset.le_max' S (k₀ + 1) hk1_mem
      omega
  have hk₀_C2 : C₂ * ((m : ℝ) + 1) ≤ (k₀ : ℝ) + 1 := by
    have hpow_le : (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 - t) ≤ ((k₀ : ℝ) + 2) ^ (1 - t) :=
      hT_lo.trans hk₀_ge_T
    have hinv_pow : ((1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 - t)) ^ (1 / (1 - t)) ≤
        (((k₀ : ℝ) + 2) ^ (1 - t)) ^ (1 / (1 - t)) :=
      Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    have hrhs : (((k₀ : ℝ) + 2) ^ (1 - t)) ^ (1 / (1 - t)) = (k₀ : ℝ) + 2 := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1t.ne', Real.rpow_one]
    have hlhs : ((1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 - t)) ^ (1 / (1 - t)) =
        (1 / 2 : ℝ) ^ (1 / (1 - t)) * ((m : ℝ) + 1) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le, mul_one_div_cancel h1t.ne', Real.rpow_one]
    rw [hlhs, hrhs] at hinv_pow
    have hk2 : (k₀ : ℝ) + 2 ≤ 2 * ((k₀ : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    calc C₂ * ((m : ℝ) + 1)
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / (1 - t)) * ((m : ℝ) + 1)) := by dsimp [C₂]; ring
      _ ≤ (1 / 2 : ℝ) * ((k₀ : ℝ) + 2) := by gcongr
      _ ≤ (k₀ : ℝ) + 1 := by linarith
  have hsub_band : Finset.Icc (k₀ + 1) m ⊆ Finset.Icc 1 m := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have hband_prod : ∀ k ∈ Finset.Icc (k₀ + 1) m,
      1 / 2 ≤ ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := by
    intro k hk
    have hk_ge : k₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hk2_le : (k₀ : ℝ) + 2 ≤ (k : ℝ) + 1 := by
      have : ((k₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      push_cast at this
      linarith
    have hT_k : T ≤ ((k : ℝ) + 1) ^ (1 - t) :=
      hk₀_ge_T.trans (Real.rpow_le_rpow (by positivity) hk2_le h1t.le)
    have hdiff_le : ((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t) ≤ Real.log 2 / (C * lam) := by
      dsimp only [T] at hT_k
      linarith
    have hexp_ge : -Real.log 2 ≤ -C * lam *
        (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ C * lam)
      have hcl : C * lam ≠ 0 := (mul_pos hC hlam_pos).ne'
      rw [mul_div_cancel₀ _ hcl] at hmul
      linarith
    have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := hhalf_eq
      _ ≤ Real.exp (-C * lam * (((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t))) :=
          Real.exp_le_exp.mpr hexp_ge
      _ ≤ ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := by
          simpa only [C, neg_mul] using
            prod_one_sub_stepParam_ge hA0 ht0 ht1 hlam_pos.le hAlam hk_le
  have hband_term : ∀ k ∈ Finset.Icc (k₀ + 1) m,
      (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) ≤
        (k : ℝ) * stepParam A t (k - 1) * ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := by
    intro k hk
    have hk_ge : k₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hk_pred : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hstep_eq : (k : ℝ) * stepParam A t (k - 1) = A * (k : ℝ) ^ (1 - t) := by
      rw [stepParam_apply, hk_pred, mul_div_assoc', mul_comm (k : ℝ) A, ← mul_div_assoc']
      have hpow : (k : ℝ) / (k : ℝ) ^ t = (k : ℝ) ^ (1 - t) := by
        rw [Real.rpow_sub hk_pos, Real.rpow_one]
      rw [hpow]
    have hk_rpow : ((k₀ : ℝ) + 1) ^ (1 - t) ≤ (k : ℝ) ^ (1 - t) := by
      refine Real.rpow_le_rpow (by positivity) ?_ h1t.le
      exact_mod_cast hk_ge
    calc (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t)
        = (A * ((k₀ : ℝ) + 1) ^ (1 - t)) * (1 / 2) := by ring
      _ ≤ (A * (k : ℝ) ^ (1 - t)) * ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_rpow hA0.le) (hband_prod k hk)
            (by norm_num) (by positivity)
      _ = (k : ℝ) * stepParam A t (k - 1) *
            ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := by
          rw [hstep_eq]
  have hsum_ge : (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) * ((m : ℝ) - (k₀ : ℝ)) ≤
      divSumFactor (stepParam A t) lam m := by
    have hnonneg : ∀ k ∈ Finset.Icc 1 m, 0 ≤ (k : ℝ) * stepParam A t (k - 1) *
        ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) := fun k _ ↦ by
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (stepParam_pos hA0 t _).le) ?_
      refine Finset.prod_nonneg fun l _ ↦ ?_
      have hl : stepParam A t l * lam ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (stepParam_le hA0.le ht0.le l) hlam_pos.le).trans hAlam
      linarith
    have hcard : ((Finset.Icc (k₀ + 1) m).card : ℝ) = (m : ℝ) - (k₀ : ℝ) := by
      rw [Nat.card_Icc, show m + 1 - (k₀ + 1) = m - k₀ by omega]
      exact_mod_cast Nat.cast_sub hk₀_lt_m.le
    calc (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) * ((m : ℝ) - (k₀ : ℝ))
        = ∑ _k ∈ Finset.Icc (k₀ + 1) m, (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ k ∈ Finset.Icc (k₀ + 1) m, (k : ℝ) * stepParam A t (k - 1) *
            ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * lam) :=
          Finset.sum_le_sum hband_term
      _ ≤ divSumFactor (stepParam A t) lam m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun k hk _ ↦ hnonneg k hk
  have hk0_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
  have hm_gap : Real.log 2 / (C * (1 - t) * lam) * ((k₀ : ℝ) + 1) ^ t ≤ (m : ℝ) - (k₀ : ℝ) := by
    have hmvt := sub_rpow_one_sub_le_of_lt ht0 ht1 hk0_pos
      (by exact_mod_cast Nat.succ_lt_succ hk₀_lt_m : (k₀ : ℝ) + 1 < (m : ℝ) + 1)
    have hdiff_gt :
        Real.log 2 / (C * lam) < ((m : ℝ) + 1) ^ (1 - t) - ((k₀ : ℝ) + 1) ^ (1 - t) := by
      dsimp only [T] at hk₀_lt_T
      linarith
    have hstep_gap : ((m : ℝ) + 1) - ((k₀ : ℝ) + 1) = (m : ℝ) - (k₀ : ℝ) := by ring
    rw [hstep_gap] at hmvt
    have hineq : Real.log 2 / (C * lam) ≤ (1 - t) * ((m : ℝ) - (k₀ : ℝ)) * ((k₀ : ℝ) + 1) ^ (-t) :=
      hdiff_gt.le.trans hmvt
    have hmul := mul_le_mul_of_nonneg_right hineq
      (div_nonneg (Real.rpow_nonneg hk0_pos.le t) h1t.le)
    have hrhs : (1 - t) * ((m : ℝ) - (k₀ : ℝ)) * ((k₀ : ℝ) + 1) ^ (-t) *
        (((k₀ : ℝ) + 1) ^ t / (1 - t)) = (m : ℝ) - (k₀ : ℝ) := by
      have hpow : ((k₀ : ℝ) + 1) ^ (-t) * ((k₀ : ℝ) + 1) ^ t = 1 := by
        rw [← Real.rpow_add hk0_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 - t) * ((m : ℝ) - (k₀ : ℝ)) * ((k₀ : ℝ) + 1) ^ (-t) *
            (((k₀ : ℝ) + 1) ^ t / (1 - t))
          = ((1 - t) / (1 - t)) * (((k₀ : ℝ) + 1) ^ (-t) * ((k₀ : ℝ) + 1) ^ t) *
              ((m : ℝ) - (k₀ : ℝ)) := by ring
        _ = 1 * 1 * ((m : ℝ) - (k₀ : ℝ)) := by rw [div_self h1t.ne', hpow]
        _ = (m : ℝ) - (k₀ : ℝ) := by ring
    have hlhs : Real.log 2 / (C * lam) * (((k₀ : ℝ) + 1) ^ t / (1 - t)) =
        Real.log 2 / (C * (1 - t) * lam) * ((k₀ : ℝ) + 1) ^ t := by
      field_simp [hC.ne', h1t.ne', hlam_pos.ne']
    linarith
  have hk0_prod : ((k₀ : ℝ) + 1) ^ (1 - t) * ((k₀ : ℝ) + 1) ^ t = (k₀ : ℝ) + 1 := by
    rw [← Real.rpow_add hk0_pos, sub_add_cancel, Real.rpow_one]
  have halg1 : C₀ * ((m : ℝ) + 1) * lam⁻¹ =
      (A * Real.log 2 / (2 * (1 - t) * C * lam)) * (C₂ * ((m : ℝ) + 1)) := by
    dsimp only [C₀]
    field_simp [hC.ne', h1t.ne', hlam_pos.ne']
  have halg2 : (A * Real.log 2 / (2 * (1 - t) * C * lam)) * ((k₀ : ℝ) + 1) =
      (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) *
        (Real.log 2 / (C * (1 - t) * lam) * ((k₀ : ℝ) + 1) ^ t) := by
    calc (A * Real.log 2 / (2 * (1 - t) * C * lam)) * ((k₀ : ℝ) + 1)
        = (A * Real.log 2 / (2 * (1 - t) * C * lam)) *
            (((k₀ : ℝ) + 1) ^ (1 - t) * ((k₀ : ℝ) + 1) ^ t) := by rw [hk0_prod]
      _ = (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) *
            (Real.log 2 / (C * (1 - t) * lam) * ((k₀ : ℝ) + 1) ^ t) := by
          field_simp [hC.ne', h1t.ne', hlam_pos.ne']
  calc C₀ * ((m : ℝ) + 1) * lam⁻¹
      = (A * Real.log 2 / (2 * (1 - t) * C * lam)) * (C₂ * ((m : ℝ) + 1)) := halg1
    _ ≤ (A * Real.log 2 / (2 * (1 - t) * C * lam)) * ((k₀ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hk₀_C2 (by positivity)
    _ = (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) *
          (Real.log 2 / (C * (1 - t) * lam) * ((k₀ : ℝ) + 1) ^ t) := halg2
    _ ≤ (A / 2) * ((k₀ : ℝ) + 1) ^ (1 - t) * ((m : ℝ) - (k₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_gap (by positivity)
    _ ≤ divSumFactor (stepParam A t) lam m := hsum_ge

/-- Divergence of `‖E[u^{(m)}]‖^2` when `g = meanFeatureOutput R μ ∉ Set.range P_ρ`. -/
theorem tendsto_norm_sq_expectation_onlineSeq_atTop {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, Measurable (samples k))
    (hs_law : ∀ k : ℕ, HasLaw (samples k) μ P)
    (hs_indep : iIndepFun samples P)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {A t : ℝ} (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (ht0 : 0 < t) (ht1 : t < 1)
    (u₀ : V)
    (hg : meanFeatureOutput R μ ∉ Set.range (covOp R μ.fst hmeas hbdd)) :
    Tendsto (fun m : ℕ ↦
        ‖∫ ω₀, onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m ∂P‖ ^ 2)
      atTop atTop := by
  let Pρ := covOp R μ.fst hmeas hbdd
  let g := meanFeatureOutput R μ
  have hg0 : g ≠ 0 := fun h0 ↦ hg ⟨0, by simp [g, h0]⟩
  have hnt : Nontrivial V := ⟨⟨g, 0, hg0⟩⟩
  have hΛ : 0 < Λ := pos_bound_of_injective_covOp hinj
  have hpos : 0 ≤ Pρ := isPositive_covOp R μ.fst hmeas hbdd
  obtain ⟨ι, b, eigval, _, heig_pos, heig_norm, hTb, hfin⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have heig_le : ∀ i, eigval i ≤ Λ := fun i ↦
    (heig_norm i).trans (norm_covOp_le R μ.fst hmeas hbdd hΛ.le)
  have hns : ¬ Summable fun i : ι ↦ (eigval i) ^ (-2 : ℝ) * (b.repr g i) ^ 2 :=
    ContinuousLinearMap.not_summable_inv_sq_repr_of_not_mem_range hcomp hpos hinj b heig_pos hTb hg
  obtain ⟨C₀, C₁, m₀, hC₀, hC₁, hd_lb⟩ := divSumFactor_lower_bound hΛ hA0 hA ht0 ht1
  have hU_eq : ∀ m, ∫ ω₀, onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m ∂P =
      expectedTrajectory R μ.fst hmeas hbdd A t u₀ g m :=
    integral_onlineSeq_eq_expectedTrajectory hmeas hbdd hy2 hs_meas hs_law hs_indep A t u₀
  simp_rw [hU_eq]
  rw [tendsto_atTop_atTop]
  intro M
  let f : ι → ℝ := fun i ↦ (eigval i) ^ (-2 : ℝ) * (b.repr g i) ^ 2
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ mul_nonneg (Real.rpow_nonneg (heig_pos i).le _) (sq_nonneg _)
  let target : ℝ := (max M 0 + 1) * (2 / C₀ ^ 2)
  have hT_ex : ∃ T : Finset ι, target < ∑ i ∈ T, f i := by
    by_contra hnot
    push Not at hnot
    exact hns (summable_of_sum_le hf_nn hnot)
  obtain ⟨T, hT_gt⟩ := hT_ex
  have hT_ne : T.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    subst hmt
    have htar : 0 < target := by positivity
    simp only [Finset.sum_empty] at hT_gt
    linarith
  let δ_min : ℝ := T.inf' hT_ne eigval
  have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff hT_ne).mpr fun i _ ↦ heig_pos i
  have hδ_le : ∀ i ∈ T, δ_min ≤ eigval i := fun i hi ↦ Finset.inf'_le eigval hi
  have htend_thresh : Tendsto (fun m : ℕ ↦ C₁ * ((m : ℝ) + 1) ^ (t - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 - t))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr ht1)).comp h1
    have h3 : Tendsto (fun m : ℕ ↦ C₁ * ((m : ℝ) + 1) ^ (-(1 - t))) atTop (𝓝 (C₁ * 0)) :=
      h2.const_mul C₁
    rw [mul_zero] at h3
    exact h3.congr fun m ↦ by congr 2; ring
  have hev_δ : ∀ᶠ m : ℕ in atTop, C₁ * ((m : ℝ) + 1) ^ (t - 1) ≤ δ_min := by
    filter_upwards [htend_thresh.eventually (gt_mem_nhds hδ_pos)] with m hm using hm.le
  have htend_init : Tendsto (fun m : ℕ ↦ ‖u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    simpa only [zero_div] using tendsto_const_nhds.div_atTop h2
  have hev_init : ∀ᶠ m : ℕ in atTop, ‖u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ 1 := by
    filter_upwards [htend_init.eventually (gt_mem_nhds zero_lt_one)] with m hm using hm.le
  obtain ⟨N, hN⟩ :=
    ((eventually_ge_atTop m₀).and (hev_δ.and hev_init)).exists_forall_of_atTop
  refine ⟨N, fun m hmN ↦ ?_⟩
  obtain ⟨hm₀, hthresh, hinit⟩ := hN m hmN
  let U := expectedTrajectory R μ.fst hmeas hbdd A t u₀ g m
  have hhas_U : HasSum (fun i : ι ↦ (b.repr U i) ^ 2) (‖U‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (b.hasSum_inner_mul_inner U U).congr_fun fun i ↦ ?_
    rw [sq, b.repr_apply_apply]
    nth_rw 1 [real_inner_comm]
  have hnorm_U : ‖U‖ ^ 2 = ∑' i : ι, (b.repr U i) ^ 2 := hhas_U.tsum_eq.symm
  have hsum_U : Summable fun i : ι ↦ (b.repr U i) ^ 2 := hhas_U.summable
  have hhas_u0 : HasSum (fun i : ι ↦ (b.repr u₀ i) ^ 2) (‖u₀‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (b.hasSum_inner_mul_inner u₀ u₀).congr_fun fun i ↦ ?_
    rw [sq, b.repr_apply_apply]
    nth_rw 1 [real_inner_comm]
  have hnorm_u0 : ‖u₀‖ ^ 2 = ∑' i : ι, (b.repr u₀ i) ^ 2 := hhas_u0.tsum_eq.symm
  have hsum_u0 : Summable fun i : ι ↦ (b.repr u₀ i) ^ 2 := hhas_u0.summable
  have hT_ge : ∑ i ∈ T, (b.repr U i) ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [hnorm_U]
    exact hsum_U.sum_le_tsum T fun i _ ↦ sq_nonneg _
  have heps_bnd : ∀ i : ι, 0 ≤ epsFactor (stepParam A t) (eigval i) m ∧
      epsFactor (stepParam A t) (eigval i) m ≤ 1 := fun i ↦ by
    have h0 : ∀ l, 0 ≤ stepParam A t l * eigval i := fun l ↦
      mul_nonneg (stepParam_pos hA0 t l).le (heig_pos i).le
    have h1 : ∀ l, stepParam A t l * eigval i ≤ 1 := fun l ↦ by
      have hlam : eigval i ≤ Λ := heig_le i
      calc stepParam A t l * eigval i ≤ A * Λ :=
            mul_le_mul (stepParam_le hA0.le ht0.le l) hlam (heig_pos i).le hA0.le
        _ ≤ (2 * Λ)⁻¹ * Λ := mul_le_mul_of_nonneg_right hA hΛ.le
        _ = 1 / 2 := by field_simp [hΛ.ne']
        _ ≤ 1 := by norm_num
    exact ⟨Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (h1 l), epsFactor_le_one h0 h1 m⟩
  have hterm_lb : ∀ i ∈ T,
      (C₀ ^ 2 / 2) * f i - (b.repr u₀ i) ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ (b.repr U i) ^ 2 := by
    intro i hi
    have hlam_lo : C₁ * ((m : ℝ) + 1) ^ (t - 1) ≤ eigval i := hthresh.trans (hδ_le i hi)
    have hlam_hi : eigval i ≤ Λ := heig_le i
    have hd := hd_lb hm₀ hlam_lo hlam_hi
    have hrep := repr_expectedTrajectory_eq R μ.fst hmeas hbdd b hTb A t u₀ g i m
    set eps := epsFactor (stepParam A t) (eigval i) m
    set d := divSumFactor (stepParam A t) (eigval i) m
    have helem : d ^ 2 * (b.repr g i) ^ 2 / 2 - eps ^ 2 * (b.repr u₀ i) ^ 2 ≤
        (eps * b.repr u₀ i + d * b.repr g i) ^ 2 := by
      linarith [sq_nonneg (eps * b.repr u₀ i + d * b.repr g i / 2)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hd_sq : (C₀ * ((m : ℝ) + 1) * (eigval i)⁻¹) ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (mul_nonneg hC₀.le hm1_pos.le) (inv_nonneg.mpr (heig_pos i).le)) hd 2
    have heps_sq : eps ^ 2 ≤ 1 := by
      have ⟨h0, h1⟩ := heps_bnd i
      nlinarith
    have hinv_sq : ((eigval i)⁻¹) ^ 2 = (eigval i) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (heig_pos i).le, Real.rpow_two, inv_pow]
    have hrep_sq : (b.repr U i) ^ 2 =
        (1 / ((m : ℝ) + 1) ^ 2) * (eps * b.repr u₀ i + d * b.repr g i) ^ 2 := by
      rw [hrep, mul_pow, one_div, inv_pow, ← one_div]
    rw [hrep_sq]
    calc (C₀ ^ 2 / 2) * f i - (b.repr u₀ i) ^ 2 / ((m : ℝ) + 1) ^ 2
        = (1 / ((m : ℝ) + 1) ^ 2) *
            ((C₀ * ((m : ℝ) + 1) * (eigval i)⁻¹) ^ 2 * (b.repr g i) ^ 2 / 2 -
              1 * (b.repr u₀ i) ^ 2) := by
          dsimp only [f]
          rw [← hinv_sq]
          field_simp [hm1_pos.ne']
      _ ≤ (1 / ((m : ℝ) + 1) ^ 2) *
            (d ^ 2 * (b.repr g i) ^ 2 / 2 - eps ^ 2 * (b.repr u₀ i) ^ 2) := by
          gcongr
      _ ≤ (1 / ((m : ℝ) + 1) ^ 2) * (eps * b.repr u₀ i + d * b.repr g i) ^ 2 := by
          gcongr
  have hsum_u0_T : ∑ i ∈ T, (b.repr u₀ i) ^ 2 ≤ ‖u₀‖ ^ 2 := by
    rw [hnorm_u0]
    exact hsum_u0.sum_le_tsum T fun i _ ↦ sq_nonneg _
  have hfinal_lb : (C₀ ^ 2 / 2) * ∑ i ∈ T, f i - ‖u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ ‖U‖ ^ 2 := by
    calc (C₀ ^ 2 / 2) * ∑ i ∈ T, f i - ‖u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2
        ≤ (C₀ ^ 2 / 2) * ∑ i ∈ T, f i - (∑ i ∈ T, (b.repr u₀ i) ^ 2) / ((m : ℝ) + 1) ^ 2 := by
          gcongr
      _ = ∑ i ∈ T, ((C₀ ^ 2 / 2) * f i - (b.repr u₀ i) ^ 2 / ((m : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ i ∈ T, (b.repr U i) ^ 2 := Finset.sum_le_sum hterm_lb
      _ ≤ ‖U‖ ^ 2 := hT_ge
  have htar_eq : (C₀ ^ 2 / 2) * target = max M 0 + 1 := by
    dsimp only [target]
    field_simp [hC₀.ne']
  have hbig : max M 0 + 1 < (C₀ ^ 2 / 2) * ∑ i ∈ T, f i := by
    rw [← htar_eq]
    exact mul_lt_mul_of_pos_left hT_gt (by positivity)
  have hleM : M ≤ max M 0 := le_max_left M 0
  linarith

/-- Divergence of the expected squared norm `E[‖u^{(m)}‖^2]` when `g ∉ Set.range P_ρ`, deduced
from `tendsto_norm_sq_expectation_onlineSeq_atTop` via `integral_norm_le_sqrt_integral_sq`. -/
theorem tendsto_expectation_norm_sq_onlineSeq_atTop {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, Measurable (samples k))
    (hs_law : ∀ k : ℕ, HasLaw (samples k) μ P)
    (hs_indep : iIndepFun samples P)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {A t : ℝ} (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (ht0 : 0 < t) (ht1 : t < 1)
    (u₀ : V)
    (hg : meanFeatureOutput R μ ∉ Set.range (covOp R μ.fst hmeas hbdd)) :
    Tendsto (fun m : ℕ ↦
        ∫ ω₀, ‖onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P)
      atTop atTop := by
  refine tendsto_atTop_mono (fun m ↦ ?_)
    (tendsto_norm_sq_expectation_onlineSeq_atTop hmeas hbdd hy2 hs_meas hs_law hs_indep hcomp
      hinj hA0 hA ht0 ht1 u₀ hg)
  have hmem : MemLp (fun ω₀ ↦ onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m)
      2 P :=
    memLp_onlineSeq (N := ⊤) hmeas hbdd hy2 (fun k _ ↦ hs_meas k) (fun k _ ↦ hs_law k)
      regParam (stepParam A t) u₀ m le_top
  have h1 : ‖∫ ω₀, onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m ∂P‖ ≤
      ∫ ω₀, ‖onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ∂P :=
    norm_integral_le_integral_norm _
  have h2 := integral_norm_le_sqrt_integral_sq hmem
  have h3 : ‖∫ ω₀, onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m ∂P‖ ^ 2 ≤
      (Real.sqrt (∫ ω₀, ‖onlineSeq R regParam (stepParam A t) u₀
        (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  have hnn : 0 ≤ ∫ ω₀, ‖onlineSeq R regParam (stepParam A t) u₀
      (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rwa [Real.sq_sqrt hnn] at h3

end DivergenceSection43

section KernelEquivalenceAndExamples

section KernelEquivalence

variable {Ω Y V : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Equivalence between `IsBoundedFeature` (`\label{AssR2}`, `‖R_ω‖^2 ≤ Λ`) and the operator
kernel bound `‖K(ω, θ)‖ ≤ Λ`. -/
theorem isBoundedFeature_iff_norm_opKernel_le (R : Ω → Y →L[ℝ] V) (Λ : ℝ) :
    IsBoundedFeature R Λ ↔ ∀ ω θ : Ω, ‖opKernel R ω θ‖ ≤ Λ := by
  refine ⟨fun h ω θ ↦ norm_opKernel_le h ω θ, fun h ω ↦ ?_⟩
  have hop : opKernel R ω ω = (R ω).adjoint ∘L R ω := by
    ext y
    exact opKernel_apply R ω ω y
  have heq : ‖opKernel R ω ω‖ = ‖R ω‖ ^ 2 := by
    rw [hop, ContinuousLinearMap.norm_adjoint_comp_self, ← sq]
  rw [← heq]
  exact h ω ω

/-- Equivalence between `IsBoundedFeature` (`\label{AssR2}`, `‖R_ω‖^2 ≤ Λ`) and the pointwise
covariance bound `‖P_ω‖ ≤ Λ` (line 355). -/
theorem isBoundedFeature_iff_norm_pointCovOp_le (R : Ω → Y →L[ℝ] V) (Λ : ℝ) :
    IsBoundedFeature R Λ ↔ ∀ ω : Ω, ‖pointCovOp R ω‖ ≤ Λ := by
  refine ⟨fun h ω ↦ norm_pointCovOp_le h ω, fun h ω ↦ ?_⟩
  have hpc : pointCovOp R ω = R ω ∘L (R ω).adjoint := by
    ext v
    exact pointCovOp_apply R ω v
  have heq : ‖pointCovOp R ω‖ = ‖R ω‖ ^ 2 := by
    rw [hpc]
    conv_lhs =>
      arg 1
      arg 1
      rw [← ContinuousLinearMap.adjoint_adjoint (R ω)]
    rw [ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.adjoint.norm_map, ← sq]
  rw [← heq]
  exact h ω

end KernelEquivalence

section ScalarRKHSExample

/-- Canonical scalar-RKHS feature map `R_ω y = y • k(ω, ·)` (`CA_LearningPaper...` line 501). -/
noncomputable def scalarFeatureMap (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (ω : Ω) : ℝ →L[ℝ] H :=
  RKHS.kerFun H ω

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

@[simp]
theorem scalarFeatureMap_apply (ω : Ω) (y : ℝ) :
    scalarFeatureMap H ω y = y • RKHS.kerFun H ω 1 := by
  rw [scalarFeatureMap, ← map_smul, smul_eq_mul, mul_one]

@[simp]
theorem adjoint_scalarFeatureMap_apply (ω : Ω) (v : H) :
    (scalarFeatureMap H ω).adjoint v = v ω :=
  RKHS.adjoint_kerFun ω v

theorem isBoundedFeature_scalarFeatureMap {Λ : ℝ}
    (hΛ : ∀ ω : Ω, ‖RKHS.kernel H ω ω‖ ≤ Λ) :
    IsBoundedFeature (scalarFeatureMap H) Λ := by
  intro ω
  rw [scalarFeatureMap, ← RKHS.norm_kernel_eq_norm_kerFun_sq]
  exact hΛ ω

theorem isWeaklyMeasurableFeature_scalarFeatureMap_iff [MeasurableSpace Ω] :
    IsWeaklyMeasurableFeature (scalarFeatureMap H) ↔ ∀ v : H, Measurable (fun ω ↦ v ω) := by
  constructor
  · intro h v
    simpa only [scalarFeatureMap, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
      using h 1 v
  · intro h y v
    have heq : (fun ω ↦ ⟪scalarFeatureMap H ω y, v⟫) = fun ω ↦ v ω * y := by
      funext ω
      rw [scalarFeatureMap, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial]
    rw [heq]
    exact (h v).mul_const y

/-- Integral operator representation `(P_ρ v)(ω) = ∫ θ, k(ω, θ) v(θ) dρ(θ)`
(`CA_LearningPaper...` line 505). -/
theorem covOp_scalarFeatureMap_apply [MeasurableSpace Ω] [SeparableSpace H]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature (scalarFeatureMap H))
    (hbdd : IsBoundedFeature (scalarFeatureMap H) Λ) (v : H) (ω : Ω) :
    (covOp (scalarFeatureMap H) ρ hmeas hbdd v) ω = ∫ θ, RKHS.kernel H ω θ 1 * v θ ∂ρ := by
  rw [covOp_apply, ← RKHS.eval_apply ω,
    ← (RKHS.eval H ω).integral_comp_comm (integrable_pointCovOp_apply hmeas hbdd ρ v)]
  refine integral_congr_ae (ae_of_all ρ fun θ ↦ ?_)
  dsimp only
  rw [RKHS.eval_apply, pointCovOp_apply, adjoint_scalarFeatureMap_apply, scalarFeatureMap_apply,
    RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply, mul_comm]

/-- Integral representation `(E(R_ω y))(ω) = ∫ θ, k(ω, θ) f_μ(θ) dρ(θ)` of the mean feature
output in the scalar RKHS setting (`CA_LearningPaper...` line 509). -/
theorem meanFeatureOutput_scalarFeatureMap_apply [MeasurableSpace Ω] [SeparableSpace H]
    {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × ℝ ↦ ‖z.2‖ ^ 2) μ) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature (scalarFeatureMap H))
    (hbdd : IsBoundedFeature (scalarFeatureMap H) Λ) (ω : Ω) :
    (meanFeatureOutput (scalarFeatureMap H) μ) ω =
      ∫ θ : Ω, RKHS.kernel H ω θ 1 * regFn μ θ ∂μ.fst := by
  have hint : Integrable (fun θ : Ω ↦ scalarFeatureMap H θ (regFn μ θ)) μ.fst := by
    have heq : (fun θ : Ω ↦ scalarFeatureMap H θ (regFn μ θ)) =
        fun θ : Ω ↦ regFn μ θ • scalarFeatureMap H θ 1 := by
      funext θ
      rw [scalarFeatureMap_apply, scalarFeatureMap_apply, one_smul]
    rw [heq]
    refine Integrable.mono' (((memLp_regFn hy2).integrable one_le_two).norm.const_mul √Λ)
      ((memLp_regFn hy2).aestronglyMeasurable.smul
        (stronglyMeasurable_feature_apply hmeas 1).aestronglyMeasurable)
      (ae_of_all μ.fst fun θ ↦ ?_)
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : ‖scalarFeatureMap H θ 1‖ ≤ √Λ := by
      simpa only [norm_one, mul_one] using
        ((scalarFeatureMap H θ).le_opNorm 1).trans
          (mul_le_mul_of_nonneg_right (norm_feature_le hbdd θ) (norm_nonneg _))
    exact h1
  rw [← RKHS.eval_apply ω, meanFeatureOutput_eq_integral_regFn hmeas hbdd hy2,
    ← (RKHS.eval H ω).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all μ.fst fun θ ↦ ?_)
  dsimp only
  rw [RKHS.eval_apply, scalarFeatureMap_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    RKHS.kerFun_apply, mul_comm]

end ScalarRKHSExample

section CONSEll2Example

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

/-- CONS `ℓ²(ℕ)` feature representation `R_ω y = (y * φ_i(ω))_{i ∈ ℕ}` for a complete orthonormal
system `φ` in `H` (`CA_LearningPaper...` line 516). -/
noncomputable def consEll2FeatureMap (φ : HilbertBasis ℕ ℝ H) (ω : Ω) :
    ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.toSpanSingleton ℝ (φ.repr (RKHS.kerFun H ω 1))

@[simp]
theorem consEll2FeatureMap_apply_coord (φ : HilbertBasis ℕ ℝ H) (ω : Ω) (y : ℝ) (i : ℕ) :
    (consEll2FeatureMap φ ω y) i = y * (φ i) ω := by
  rw [consEll2FeatureMap, ContinuousLinearMap.toSpanSingleton_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, φ.repr_apply_apply, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

theorem hasSum_adjoint_consEll2FeatureMap (φ : HilbertBasis ℕ ℝ H) (ω : Ω)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun i : ℕ ↦ c i * (φ i) ω) ((consEll2FeatureMap φ ω).adjoint c) := by
  have heq : (consEll2FeatureMap φ ω).adjoint c = ⟪c, φ.repr (RKHS.kerFun H ω 1)⟫ := by
    have h1 : (consEll2FeatureMap φ ω).adjoint c =
        ⟪(consEll2FeatureMap φ ω).adjoint c, (1 : ℝ)⟫ := by
      simp [RCLike.inner_apply]
    rw [h1, ContinuousLinearMap.adjoint_inner_left, consEll2FeatureMap,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, real_inner_comm]
  rw [heq]
  have hsum := lp.hasSum_inner (𝕜 := ℝ) c (φ.repr (RKHS.kerFun H ω 1))
  refine hsum.congr_fun fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, φ.repr_apply_apply, RKHS.inner_kerFun,
    RCLike.inner_apply, conj_trivial, one_mul]
  ring

theorem adjoint_consEll2FeatureMap_eq_tsum (φ : HilbertBasis ℕ ℝ H) (ω : Ω)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    (consEll2FeatureMap φ ω).adjoint c = ∑' i : ℕ, c i * (φ i) ω :=
  (hasSum_adjoint_consEll2FeatureMap φ ω c).tsum_eq.symm

theorem adjoint_consEll2FeatureMap_eq_symm (φ : HilbertBasis ℕ ℝ H) (ω : Ω)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    (consEll2FeatureMap φ ω).adjoint c = (φ.repr.symm c) ω := by
  have h1 : (consEll2FeatureMap φ ω).adjoint c = ⟪c, φ.repr (RKHS.kerFun H ω 1)⟫ := by
    have h : (consEll2FeatureMap φ ω).adjoint c =
        ⟪(consEll2FeatureMap φ ω).adjoint c, (1 : ℝ)⟫ := by
      simp [RCLike.inner_apply]
    rw [h, ContinuousLinearMap.adjoint_inner_left, consEll2FeatureMap,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, real_inner_comm]
  rw [h1, ← φ.repr.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, RKHS.inner_kerFun,
    RCLike.inner_apply, conj_trivial, one_mul]

theorem norm_sq_consEll2FeatureMap (φ : HilbertBasis ℕ ℝ H) (ω : Ω) :
    ‖consEll2FeatureMap φ ω‖ ^ 2 = ‖RKHS.kernel H ω ω‖ := by
  rw [consEll2FeatureMap, ContinuousLinearMap.norm_toSpanSingleton, LinearIsometryEquiv.norm_map,
    RKHS.norm_kernel_eq_norm_kerFun_sq]
  have heq : ‖RKHS.kerFun H ω‖ = ‖RKHS.kerFun H ω 1‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have hy : RKHS.kerFun H ω y = y • RKHS.kerFun H ω 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hy, norm_smul, mul_comm]
    · simpa using (RKHS.kerFun H ω).le_opNorm 1
  rw [heq]

theorem isBoundedFeature_consEll2FeatureMap (φ : HilbertBasis ℕ ℝ H) {Λ : ℝ}
    (hΛ : ∀ ω : Ω, ‖RKHS.kernel H ω ω‖ ≤ Λ) :
    IsBoundedFeature (consEll2FeatureMap φ) Λ := by
  intro ω
  rw [norm_sq_consEll2FeatureMap]
  exact hΛ ω

theorem isWeaklyMeasurableFeature_consEll2FeatureMap [MeasurableSpace Ω]
    (φ : HilbertBasis ℕ ℝ H) (hφ : ∀ i : ℕ, Measurable (fun ω ↦ (φ i) ω)) :
    IsWeaklyMeasurableFeature (consEll2FeatureMap φ) := by
  intro y c
  have heq : (fun ω ↦ ⟪consEll2FeatureMap φ ω y, c⟫) =
      fun ω ↦ y * ∑' i : ℕ, c i * (φ i) ω := by
    funext ω
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_consEll2FeatureMap_eq_tsum,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  have htend : ∀ ω : Ω,
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, c i * (φ i) ω) atTop
        (𝓝 (∑' i : ℕ, c i * (φ i) ω)) := fun ω ↦ by
    rw [← adjoint_consEll2FeatureMap_eq_tsum]
    exact (hasSum_adjoint_consEll2FeatureMap φ ω c).tendsto_sum_nat
  have hmeas_sum : Measurable (fun ω ↦ ∑' i : ℕ, c i * (φ i) ω) := by
    refine measurable_of_tendsto_metrizable (fun N ↦ ?_) (tendsto_pi_nhds.mpr htend)
    exact Finset.measurable_sum _ fun i _ ↦ (hφ i).const_mul (c i)
  exact hmeas_sum.const_mul y

end CONSEll2Example

section BrownianBridgeExample

/-- Any measurable subset of `[0, 1]` has finite restricted Lebesgue measure. -/
theorem volume_restrict_Icc01_ne_top (s : Set ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) s ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ s))
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private lemma volume_restrict_Icc01_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ico a b) = max (b - a) 0 := by
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Ico]
  by_cases hab : a ≤ b
  · have hsub : Set.Ico a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico a b :=
      Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb))
    rw [hsub, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      max_eq_left (sub_nonneg.mpr hab)]
  · have hmt : Set.Ico a b = ∅ := Set.Ico_eq_empty_of_le (not_le.mp hab).le
    rw [hmt, Set.empty_inter, measure_empty, ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr (not_le.mp hab).le)]

private lemma indicatorConstLp_smul {α E : Type*} {m : MeasurableSpace α} {p : ℝ≥0∞}
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℝ) (u : E) :
    indicatorConstLp p hs hμs (c • u) = c • indicatorConstLp p hs hμs u := by
  ext1
  refine (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c • u)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (indicatorConstLp p hs hμs u)).symm
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := u)] with x hx
  rw [Pi.smul_apply, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- Multiplicative Brownian-bridge / `H_0^1([0, 1])` feature map
`R_ω u = (χ_{[0, ω)} - ω) ⊗ u` in `Lp Y 2 (volume.restrict (Set.Icc 0 1))`
(`CA_LearningPaper...` line 530). -/
noncomputable def brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ω : ℝ) : Y →L[ℝ] Lp Y 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        indicatorConstLp (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico
          (volume_restrict_Icc01_ne_top _) u -
          ω • indicatorConstLp 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u
      map_add' := fun u v ↦ by
        rw [← indicatorConstLp_add, ← indicatorConstLp_add, smul_add]
        abel
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, indicatorConstLp_smul, indicatorConstLp_smul, smul_sub,
          smul_comm ω c] }
    (1 + |ω|)
    fun u ↦ by
      have h1 : ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u‖ ≤
          ‖u‖ := by
        refine norm_indicatorConstLp_le.trans ?_
        have hle : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ico 0 ω) ≤ 1 := by
          rw [Measure.real_def, Measure.restrict_apply measurableSet_Ico]
          refine (ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            (measure_mono Set.inter_subset_right)).trans ?_
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        have hsqrt : ((volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ico 0 ω)) ^
            (1 / (2 : ℝ≥0∞).toReal) ≤ 1 := by
          exact Real.rpow_le_one measureReal_nonneg hle (by norm_num)
        exact mul_le_of_le_one_right (norm_nonneg _) hsqrt
      have h2 : ‖ω • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖ ≤ |ω| * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (norm_indicatorConstLp_le.trans ?_) (abs_nonneg _)
        have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
          rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        rw [huniv]
        norm_num
      calc ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u -
              ω • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
                2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖
          ≤ ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u‖ +
            ‖ω • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖ := norm_sub_le _ _
        _ ≤ ‖u‖ + |ω| * ‖u‖ := add_le_add h1 h2
        _ = (1 + |ω|) * ‖u‖ := by ring

theorem brownianBridgeFeature_apply {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ω : ℝ) (u : Y) :
    brownianBridgeFeature ω u =
      indicatorConstLp (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico
        (volume_restrict_Icc01_ne_top _) u -
        ω • indicatorConstLp 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u := by
  rw [brownianBridgeFeature]
  rfl

/-- Exact inner product formula giving the Brownian-bridge scalar kernel `min ω θ - ω θ`
(`CA_LearningPaper...` lines 537–545). -/
theorem inner_brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ω θ : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (u v : Y) :
    ⟪brownianBridgeFeature ω u, brownianBridgeFeature θ v⟫ = (min ω θ - ω * θ) * ⟪u, v⟫ := by
  let μ01 := volume.restrict (Set.Icc (0 : ℝ) 1)
  have h11 : ⟪indicatorConstLp (μ := μ01) (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico
        (volume_restrict_Icc01_ne_top _) u,
      indicatorConstLp (μ := μ01) (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico
        (volume_restrict_Icc01_ne_top _) v⟫ =
      min ω θ * ⟪u, v⟫ := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul, Set.Ico_inter_Ico,
      max_self, volume_restrict_Icc01_real_Ico le_rfl (min_le_of_left_le hω.2), sub_zero,
      max_eq_left (le_min hω.1 hθ.1)]
  have h12 : ⟪indicatorConstLp (μ := μ01) (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico
        (volume_restrict_Icc01_ne_top _) u,
      indicatorConstLp (μ := μ01) 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) v⟫ =
      ω * ⟪u, v⟫ := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul, Set.inter_univ,
      volume_restrict_Icc01_real_Ico le_rfl hω.2, sub_zero, max_eq_left hω.1]
  have h21 : ⟪indicatorConstLp (μ := μ01) 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u,
      indicatorConstLp (μ := μ01) (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico
        (volume_restrict_Icc01_ne_top _) v⟫ =
      θ * ⟪u, v⟫ := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul, Set.univ_inter,
      volume_restrict_Icc01_real_Ico le_rfl hθ.2, sub_zero, max_eq_left hθ.1]
  have h22 : ⟪indicatorConstLp (μ := μ01) 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u,
      indicatorConstLp (μ := μ01) 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) v⟫ =
      ⟪u, v⟫ := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul, Set.inter_univ]
    have huniv : μ01.real Set.univ = 1 := by
      dsimp only [μ01]
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [huniv, one_mul]
  rw [brownianBridgeFeature_apply, brownianBridgeFeature_apply, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    RCLike.conj_to_real]
  dsimp only [μ01] at h11 h12 h21 h22
  rw [h11, h12, h21, h22]
  ring

theorem brownianBridgeKernel_eq (ω θ : ℝ) :
    (θ ≤ ω → min ω θ - ω * θ = (1 - ω) * θ) ∧
      (ω ≤ θ → min ω θ - ω * θ = (1 - θ) * ω) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [min_eq_right h]; ring
  · rw [min_eq_left h]; ring

/-- Operator kernel `K(ω, θ) = (min ω θ - ω θ) I` for `brownianBridgeFeature` on `[0, 1]`
(`CA_LearningPaper...` line 539). -/
theorem opKernel_brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (ω θ : Set.Icc (0 : ℝ) 1) :
    opKernel (fun x : Set.Icc (0 : ℝ) 1 ↦ brownianBridgeFeature (Y := Y) x.1) ω θ =
      (min (ω : ℝ) (θ : ℝ) - (ω : ℝ) * (θ : ℝ)) • ContinuousLinearMap.id ℝ Y := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [opKernel_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_brownianBridgeFeature θ.2 ω.2 u v, min_comm, mul_comm (θ : ℝ) (ω : ℝ),
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real]

/-- Uniform boundedness `‖R_ω‖^2 ≤ 1 / 4` of `brownianBridgeFeature` on `[0, 1]`. -/
theorem isBoundedFeature_brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] :
    IsBoundedFeature (fun x : Set.Icc (0 : ℝ) 1 ↦ brownianBridgeFeature (Y := Y) x.1) (1 / 4) := by
  intro ω
  have hnorm : ‖brownianBridgeFeature (Y := Y) ω.1‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    have hsq : ‖brownianBridgeFeature (Y := Y) ω.1 u‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_brownianBridgeFeature ω.2 ω.2 u u, min_self,
        real_inner_self_eq_norm_sq]
      have hquad : (ω : ℝ) - (ω : ℝ) * (ω : ℝ) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((ω : ℝ) - 1 / 2)]
      calc ((ω : ℝ) - (ω : ℝ) * (ω : ℝ)) * ‖u‖ ^ 2
          ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
        _ = ((1 / 2 : ℝ) * ‖u‖) ^ 2 := by ring
    nlinarith [norm_nonneg (brownianBridgeFeature (Y := Y) ω.1 u), norm_nonneg u]
  exact (pow_le_pow_left₀ (norm_nonneg (brownianBridgeFeature (Y := Y) ω.1)) hnorm 2).trans_eq
    (by norm_num)

/-- Operator-norm continuity of `ω ↦ brownianBridgeFeature ω` on `ℝ`. -/
theorem continuous_brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] :
    Continuous (brownianBridgeFeature (Y := Y)) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, NormedAddCommGroup.tendsto_nhds_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) ((ε / 2) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  rw [Real.norm_eq_abs] at hθ
  have hbound : ‖brownianBridgeFeature (Y := Y) θ - brownianBridgeFeature (Y := Y) ω‖ ≤
      Real.sqrt |θ - ω| + |θ - ω| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hdiff : (brownianBridgeFeature (Y := Y) θ - brownianBridgeFeature (Y := Y) ω) u =
        (indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u -
          indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u) -
          (θ - ω) • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u := by
      simp only [sub_apply, brownianBridgeFeature_apply, sub_smul]
      abel
    have h1 : ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u -
          indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u‖ ≤
        Real.sqrt |θ - ω| * ‖u‖ := by
      rw [← dist_eq_norm, dist_indicatorConstLp_eq_norm]
      refine norm_indicatorConstLp_le.trans ?_
      rw [mul_comm ‖u‖, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg u)
      have hsub : Set.Ico (0 : ℝ) θ ∆ Set.Ico (0 : ℝ) ω ⊆ Set.Ico (min θ ω) (max θ ω) := by
        intro x hx
        rcases le_total θ ω with h | h
        · rw [min_eq_left h, max_eq_right h]
          rw [Set.mem_symmDiff] at hx
          rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exfalso; exact hx2 (Set.Ico_subset_Ico_right h hx1)
          · exact ⟨not_lt.mp fun hlt ↦ hx2 ⟨hx1.1, hlt⟩, hx1.2⟩
        · rw [min_eq_right h, max_eq_left h]
          rw [Set.mem_symmDiff] at hx
          rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exact ⟨not_lt.mp fun hlt ↦ hx2 ⟨hx1.1, hlt⟩, hx1.2⟩
          · exfalso; exact hx2 (Set.Ico_subset_Ico_right h hx1)
      have hmeas_le : (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (Set.Ico (0 : ℝ) θ ∆ Set.Ico (0 : ℝ) ω) ≤
          (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ico (min θ ω) (max θ ω)) := by
        rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono (volume_restrict_Icc01_ne_top _) (measure_mono hsub)
      refine hmeas_le.trans ?_
      rw [Measure.real_def, Measure.restrict_apply measurableSet_Ico]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Ico)).trans ?_
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_sub_comm]
    have h2 : ‖(θ - ω) • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖ ≤ |θ - ω| * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (norm_indicatorConstLp_le.trans ?_) (abs_nonneg _)
      have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      rw [huniv]
      norm_num
    rw [hdiff]
    calc ‖(indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u -
              indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
                (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u) -
            (θ - ω) • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖
        ≤ ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              (s := Set.Ico (0 : ℝ) θ) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u -
              indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
                (s := Set.Ico (0 : ℝ) ω) 2 measurableSet_Ico (volume_restrict_Icc01_ne_top _) u‖ +
          ‖(θ - ω) • indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
              2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u‖ := norm_sub_le _ _
      _ ≤ Real.sqrt |θ - ω| * ‖u‖ + |θ - ω| * ‖u‖ := add_le_add h1 h2
      _ = (Real.sqrt |θ - ω| + |θ - ω|) * ‖u‖ := by ring
  have h1 : |θ - ω| < ε / 2 := hθ.trans_le (min_le_left _ _)
  have h2 : Real.sqrt |θ - ω| < ε / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hθ.trans_le (min_le_right _ _)
  linarith

/-- Weak Borel measurability of `brownianBridgeFeature` on `[0, 1]`. -/
theorem isWeaklyMeasurableFeature_brownianBridgeFeature {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] :
    IsWeaklyMeasurableFeature
      (fun x : Set.Icc (0 : ℝ) 1 ↦ brownianBridgeFeature (Y := Y) x.1) := by
  intro y v
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      ⟪brownianBridgeFeature (Y := Y) x.1 y, v⟫) :=
    ((continuous_brownianBridgeFeature.comp continuous_subtype_val).clm_apply
      continuous_const).inner continuous_const
  exact hcont.measurable

/-- Adjoint action of `brownianBridgeFeature` on elementary tensors `f ⊗ v` in `L²([0, 1], Y)`
(`CA_LearningPaper...` line 535). -/
theorem adjoint_brownianBridgeFeature_compLp {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (v : Y) :
    (brownianBridgeFeature ω).adjoint ((ContinuousLinearMap.toSpanSingleton ℝ v).compLp f) =
      ((∫ t in (0 : ℝ)..ω, f t) - ω * ∫ t in (0 : ℝ)..1, f t) • v := by
  let μ01 := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hcomp_ae : (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f =ᵐ[μ01] fun t ↦ f t • v := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp f] with t ht
    rw [ht, ContinuousLinearMap.toSpanSingleton_apply]
  have hint_set : ∀ (s : Set ℝ) (hs : MeasurableSet s), s ⊆ Set.Icc (0 : ℝ) 1 →
      ∀ u : Y,
        ⟪indicatorConstLp (μ := μ01) 2 hs (volume_restrict_Icc01_ne_top s) u,
          (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f⟫ =
        (∫ t in s, f t ∂volume) * ⟪u, v⟫ := by
    intro s hs hsub u
    rw [MeasureTheory.L2.inner_indicatorConstLp_eq_setIntegral_inner]
    have hcongr : ∫ t in s, ⟪u, ((ContinuousLinearMap.toSpanSingleton ℝ v).compLp f) t⟫ ∂μ01 =
        ∫ t in s, f t * ⟪u, v⟫ ∂μ01 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hcomp_ae] with t ht
      rw [ht, inner_smul_right, mul_comm]
    rw [hcongr, integral_mul_const]
    have hrest : μ01.restrict s = volume.restrict s :=
      Measure.restrict_restrict_of_subset hsub
    rw [hrest]
  have hIco : ∫ t in Set.Ico (0 : ℝ) ω, f t ∂volume = ∫ t in (0 : ℝ)..ω, f t := by
    rw [intervalIntegral.integral_of_le hω.1, integral_Ico_eq_integral_Ioc]
  have hIcc : ∫ t in Set.Icc (0 : ℝ) 1, f t ∂volume = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Icc_eq_integral_Ioc]
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, brownianBridgeFeature_apply,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hA := hint_set (Set.Ico (0 : ℝ) ω) measurableSet_Ico
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hω.2)) u
  have hB : ⟪indicatorConstLp (μ := μ01) 2 MeasurableSet.univ (volume_restrict_Icc01_ne_top _) u,
      (ContinuousLinearMap.toSpanSingleton ℝ v).compLp f⟫ =
      (∫ t in (0 : ℝ)..1, f t) * ⟪u, v⟫ := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_eq_setIntegral_inner]
    have hcongr : ∫ t in Set.univ,
          ⟪u, ((ContinuousLinearMap.toSpanSingleton ℝ v).compLp f) t⟫ ∂μ01 =
        ∫ t in Set.univ, f t * ⟪u, v⟫ ∂μ01 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hcomp_ae] with t ht
      rw [ht, inner_smul_right, mul_comm]
    rw [hcongr, integral_mul_const, Measure.restrict_univ]
    dsimp only [μ01]
    rw [hIcc]
  rw [hA, hB, hIco, inner_smul_left, RCLike.conj_to_real, real_inner_comm v u]
  ring

end BrownianBridgeExample

section CesaroAveraging

/-- Cesàro average `\bar{u}^{(m)} = (m + 1)⁻¹ • ∑_{k=0}^m s_k` (line 626). -/
noncomputable def avgSeq {V : Type*} [AddCommGroup V] [Module ℝ V] (s : ℕ → V) (m : ℕ) : V :=
  ((m : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (m + 1), s k

@[simp]
theorem avgSeq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (s : ℕ → V) :
    avgSeq s 0 = s 0 := by
  simp [avgSeq]

/-- Recursive update form of the Cesàro average (`CA_LearningPaper...` line 633):
`\bar{u}^{(m+1)} = α_m \bar{u}^{(m)} + (1 - α_m) u^{(m+1)}`. -/
theorem avgSeq_succ_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (s : ℕ → V) (m : ℕ) :
    avgSeq s (m + 1) = regParam m • avgSeq s m + oneSubRegParam m • s (m + 1) := by
  rw [avgSeq, avgSeq, regParam_apply, oneSubRegParam_apply, Finset.sum_range_succ, smul_add,
    smul_smul]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (((m : ℝ) + 1) / ((m : ℝ) + 2)) * ((m : ℝ) + 1)⁻¹ = (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    push_cast
    field_simp [hm1]
    ring
  have h2 : (1 / ((m : ℝ) + 2)) = (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    push_cast
    ring
  rw [h1, h2]

end CesaroAveraging

end KernelEquivalenceAndExamples

end Papers.arxiv_2309_07779
