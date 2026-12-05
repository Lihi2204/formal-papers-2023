module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.WeakDependence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Moments.RioInequality
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimality Witness and Discussion Comparisons

Formalizes the Rademacher optimality witness and comparison results with multiparameter martingale
differences, causal Bernoulli fields, and projective weak-dependence criteria under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2306_16403.rademacherMeasure`, `Papers.arxiv_2306_16403.rademacherVar`,
  `Papers.arxiv_2306_16403.subgaussianNorm_rademacherVar`,
  `Papers.arxiv_2306_16403.constRademacherField`, `Papers.arxiv_2306_16403.optPhi`,
  `Papers.arxiv_2306_16403.constRademacherField_centeredSum_subgaussianNorm`
* `Papers.arxiv_2306_16403.marginalSigma`, `Papers.arxiv_2306_16403.weakPastSigma`,
  `Papers.arxiv_2306_16403.strongPastSigma`, `Papers.arxiv_2306_16403.lexPastSigma`,
  `Papers.arxiv_2306_16403.IsWeakMartDiff`, `Papers.arxiv_2306_16403.IsOrthoMartDiff`,
  `Papers.arxiv_2306_16403.IsStrongMartDiff`, `Papers.arxiv_2306_16403.iterCondExpMarginals`,
  `Papers.arxiv_2306_16403.HasCommutingMarginals`,
  `Papers.arxiv_2306_16403.IsWeakMartDiff.toOrthoMartDiff_of_commuting`,
  `Papers.arxiv_2306_16403.exists_strongMartDiff_not_commutingMarginals`,
  `Papers.arxiv_2306_16403.strongMartDiff_lpNorm_rectOne_le`
* `Papers.arxiv_2306_16403.epsPastSigma`, `Papers.arxiv_2306_16403.causalBernoulliField`,
  `Papers.arxiv_2306_16403.coupledCausalBernoulliField`,
  `Papers.arxiv_2306_16403.lpNorm_condExp_causalBernoulliField_le_coupled`
* `Papers.arxiv_2306_16403.lexBallCompl`, `Papers.arxiv_2306_16403.lpNorm_sq_eq_sq_lpNorm`,
  `Papers.arxiv_2306_16403.IsWeakDepBall`, `Papers.arxiv_2306_16403.linfDist`,
  `Papers.arxiv_2306_16403.dedeckerCoeff`, `Papers.arxiv_2306_16403.lexShell`,
  `Papers.arxiv_2306_16403.lexShellCard`, `Papers.arxiv_2306_16403.card_lexShell`,
  `Papers.arxiv_2306_16403.dedeckerCoeff_le_of_isWeakDepBall`,
  `Papers.arxiv_2306_16403.sqrt_sum_dedeckerCoeff_le`,
  `Papers.arxiv_2306_16403.sqrt_sum_dedeckerCoeff_le_rpow`

## Source correspondence

* `\label{rmk:opt_bound_spec}` (`arXiv:2306.16403`): `OptimalityWitness`
* `\label{sec:multip_mart_diff}`, `\label{eq:compar}` (`arXiv:2306.16403`, L621–630):
  `MultiparameterMartingales`
* `\label{sec:bern_rand_fields}` (`arXiv:2306.16403`): `CausalBernoulliFields`
* `\label{eq:proj_depen}` (`arXiv:2306.16403`, L772–833): `ProjectiveCriterion`

## Formalization Notes

* `\label{sec:bern_rand_fields}` (`arXiv:2306.16403`, L744–745): the coupled Bernoulli field
  leaves $\varepsilon_0$ uncoupled even though $\varepsilon_0$ is $\mathcal{F}_0$-measurable;
  coupling all $u \le t_0 - k$ (`coupledCausalBernoulliField`) restores conditional independence.
* `\label{eq:proj_depen}` (`arXiv:2306.16403`, L810): summing over $k <_{\mathrm{lex}} t$ at
  $|k - t| = r \ge 1$ drops the shell-cardinality factor `lexShellCard d r`
  (`((2 * r + 1) ^ d - (2 * r - 1) ^ d) / 2`, equal to `1` for `d = 1` and bounded by
  `d * (3 * r) ^ (d - 1)`); see `sqrt_sum_dedeckerCoeff_le` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

private lemma condExp_ae_zero_of_le {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (h₁₂ : m₁ ≤ m₂)
    (h₂ : m₂ ≤ mΩ) {f : Ω → ℝ} (hf : P[f | m₂] =ᵐ[P] 0) : P[f | m₁] =ᵐ[P] 0 :=
  (condExp_condExp_of_le (μ := P) (f := f) h₁₂ h₂).symm.trans
    ((condExp_congr_ae hf).trans (by rw [condExp_zero]))

/-! ### Rademacher optimality witness -/

section OptimalityWitness

/-- Fair Rademacher probability measure on `Bool`, assigning mass `1/2` to `true` and `false`. -/
noncomputable def rademacherMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
theorem rademacherMeasure_def :
    rademacherMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false :=
  (rfl)
/-- `rademacherMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure := ⟨by
  rw [rademacherMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← one_div]; exact ENNReal.add_halves 1⟩
/-- Integral against `rademacherMeasure` averages the values at `true` and `false`. -/
@[simp] theorem integral_rademacherMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂rademacherMeasure = (f true + f false) / 2 := by
  rw [rademacherMeasure_def, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)

/-- Symmetric Rademacher random variable taking values `1` and `-1` on `Bool`. -/
def rademacherVar (ω : Bool) : ℝ := if ω then 1 else -1
theorem rademacherVar_def (ω : Bool) : rademacherVar ω = if ω then 1 else -1 := (rfl)
@[simp, grind =] theorem rademacherVar_true : rademacherVar true = 1 := (rfl)
@[simp, grind =] theorem rademacherVar_false : rademacherVar false = -1 := (rfl)
@[simp, grind =] theorem abs_rademacherVar (ω : Bool) : |rademacherVar ω| = 1 := by
  cases ω <;> norm_num [rademacherVar_def]
/-- `rademacherVar` has expectation zero under `rademacherMeasure`. -/
theorem integral_rademacherVar : ∫ ω, rademacherVar ω ∂rademacherMeasure = 0 := by
  rw [integral_rademacherMeasure, rademacherVar_true, rademacherVar_false]; ring
/-- `rademacherVar` has sub-Gaussian MGF parameter `1` under `rademacherMeasure`. -/
theorem hasSubgaussianMGF_rademacherVar :
    HasSubgaussianMGF rademacherVar 1 rademacherMeasure := by
  have hmem : ∀ᵐ ω ∂rademacherMeasure, rademacherVar ω ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun ω ↦ by cases ω <;> norm_num [rademacherVar_def]
  exact (show (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) from by ext; norm_num) ▸
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite rademacherVar).aemeasurable hmem integral_rademacherVar
/-- `rademacherVar` is sub-Gaussian under `rademacherMeasure`. -/
theorem isSubgaussian_rademacherVar : IsSubgaussian rademacherVar rademacherMeasure :=
  (isSubgaussian_def _ _).mpr ⟨1, hasSubgaussianMGF_rademacherVar⟩
/-- `rademacherVar` has `subgaussianNorm` at most `1` under `rademacherMeasure`. -/
theorem subgaussianNorm_rademacherVar_le : subgaussianNorm rademacherVar rademacherMeasure ≤ 1 :=
  subgaussianNorm_le_of_hasSubgaussianMGF zero_le_one
    ((Subtype.ext (by norm_num) : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1) ▸
      hasSubgaussianMGF_rademacherVar)
/-- `rademacherVar` has exact `subgaussianNorm` equal to `1` under `rademacherMeasure`. -/
@[simp] theorem subgaussianNorm_rademacherVar :
    subgaussianNorm rademacherVar rademacherMeasure = 1 := by
  refine le_antisymm subgaussianNorm_rademacherVar_le ?_
  have hsq : ∫ ω, rademacherVar ω ^ 2 ∂rademacherMeasure ≤
      subgaussianNorm rademacherVar rademacherMeasure ^ 2 :=
    isSubgaussian_rademacherVar.hasSubgaussianMGF_subgaussianNorm.integral_sq_le
  rw [integral_rademacherMeasure, rademacherVar_true, rademacherVar_false] at hsq
  have hnn := subgaussianNorm_nonneg rademacherVar rademacherMeasure; nlinarith

/-- Constant Rademacher random field on `rectOne (fun _ ↦ n)` with amplitude `n ^ (-α)`. -/
noncomputable def constRademacherField (n d : ℕ) (α : ℝ) (t : Fin d → ℤ) (ω : Bool) : ℝ :=
  if t ∈ rectOne (fun _ ↦ n) then (n : ℝ) ^ (-α) * rademacherVar ω else 0
theorem constRademacherField_def (n d : ℕ) (α : ℝ) (t : Fin d → ℤ) (ω : Bool) :
    constRademacherField n d α t ω =
      if t ∈ rectOne (fun _ ↦ n) then (n : ℝ) ^ (-α) * rademacherVar ω else 0 := (rfl)
@[simp] theorem constRademacherField_apply (n d : ℕ) (α : ℝ) (t : Fin d → ℤ) (ω : Bool) :
    constRademacherField n d α t ω =
      if t ∈ rectOne (fun _ ↦ n) then (n : ℝ) ^ (-α) * rademacherVar ω else 0 := (rfl)
/-- Every site of `constRademacherField` is centered under `rademacherMeasure`. -/
theorem integral_constRademacherField (n d : ℕ) (α : ℝ) (t : Fin d → ℤ) :
    ∫ ω, constRademacherField n d α t ω ∂rademacherMeasure = 0 := by
  by_cases ht : t ∈ rectOne (fun _ ↦ n)
  · simp_rw [constRademacherField_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      integral_const_mul, integral_rademacherVar, mul_zero]
  · simp_rw [constRademacherField_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht, integral_zero]

/-- Decay profile `φ(r) = min 1 (r ^ (-α))` on `(0, ∞)`, extended by `1` on `(-∞, 0]`. -/
noncomputable def optPhi (α r : ℝ) : ℝ := if r ≤ 0 then 1 else min 1 (r ^ (-α))
theorem optPhi_def (α r : ℝ) : optPhi α r = if r ≤ 0 then 1 else min 1 (r ^ (-α)) := (rfl)
@[simp] theorem optPhi_of_nonpos {α r : ℝ} (hr : r ≤ 0) : optPhi α r = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h
@[simp] theorem optPhi_of_pos {α r : ℝ} (hr : 0 < r) : optPhi α r = min 1 (r ^ (-α)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)
theorem optPhi_zero (α : ℝ) : optPhi α 0 = 1 := optPhi_of_nonpos le_rfl
/-- `optPhi α r` is nonnegative for all `α` and `r`. -/
theorem optPhi_nonneg {α r : ℝ} : 0 ≤ optPhi α r := by
  dsimp only [optPhi]; split_ifs with hr
  · exact zero_le_one
  · exact le_min zero_le_one (Real.rpow_nonneg (not_le.mp hr).le _)
/-- `optPhi α` is antitone on `[0, ∞)` whenever `0 ≤ α`. -/
theorem optPhi_antitoneOn {α : ℝ} (hα : 0 ≤ α) : AntitoneOn (optPhi α) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  rcases eq_or_lt_of_le (hr₁ : 0 ≤ r₁) with rfl | hr₁_pos
  · rw [optPhi_zero]; rcases eq_or_lt_of_le (hr₂ : 0 ≤ r₂) with rfl | hr₂_pos
    · rw [optPhi_zero]
    · rw [optPhi_of_pos hr₂_pos]; exact min_le_left _ _
  · rw [optPhi_of_pos hr₁_pos, optPhi_of_pos (hr₁_pos.trans_le h₁₂)]
    exact min_le_min le_rfl (Real.rpow_le_rpow_of_nonpos hr₁_pos h₁₂ (neg_nonpos.mpr hα))

private lemma lpNorm_eq_const_of_norm_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂P, ‖f ω‖ = ‖c‖) : lpNorm f p P = c := by
  rw [← toReal_eLpNorm, eLpNorm_congr_norm_ae hf aestronglyMeasurable_const h, toReal_eLpNorm,
    lpNorm_const (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero P),
    probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma constRademacherField_memLp (n d : ℕ) (α : ℝ) (t : Fin d → ℤ) (p : ℝ≥0∞) :
    MemLp (constRademacherField n d α t) p rademacherMeasure := by
  refine (memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable
    ((n : ℝ) ^ (-α)) (ae_of_all _ fun ω ↦ ?_)).mono_exponent le_top
  rw [Real.norm_eq_abs, constRademacherField_apply]; split_ifs
  · rw [abs_mul, abs_rademacherVar, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [abs_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- `constRademacherField n d α` satisfies `IsWeakDep` with `M = 1` and profile `optPhi α`. -/
theorem constRademacherField_isWeakDep {n d : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsWeakDep (constRademacherField n d α) rademacherMeasure p 1 (optPhi α) := by
  have hmeas : ∀ t, Measurable (constRademacherField n d α t) := fun _ ↦ measurable_of_finite _
  refine ⟨hmeas, fun t ↦ constRademacherField_memLp n d α t p,
    optPhi_antitoneOn hα.le, optPhi_zero α, fun t r hr ↦ ?_⟩
  rw [one_mul]; simp_rw [integral_constRademacherField, sub_zero]
  by_cases ht : t ∈ rectOne (fun _ ↦ n)
  swap
  · rw [lpNorm_congr_ae (g := (0 : Bool → ℝ)) (by
      rw [show constRademacherField n d α t = 0 from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht, condExp_zero]), lpNorm_zero]
    exact optPhi_nonneg
  by_cases hrn : (n : ℝ) ≤ r
  · have hsub_zero : ∀ u ∈ {u : Fin d → ℤ | ∃ i : Fin d, r ≤ (t i : ℝ) - (u i : ℝ)},
        u ∉ (∅ : Set (Fin d → ℤ)) → constRademacherField n d α u = 0 := by
      rintro u ⟨i, hi⟩ _; ext ω
      rw [constRademacherField_apply, ite_eq_right_iff.mpr fun hu ↦ by
        have : (t i : ℝ) ≤ n := by exact_mod_cast ((mem_rectOne.mp ht) i).2
        have : (1 : ℝ) ≤ u i := by exact_mod_cast ((mem_rectOne.mp hu) i).1
        linarith, Pi.zero_apply]
    have hbot : orthantComplSigma (constRademacherField n d α) t r = ⊥ :=
      orthantComplSigma_def _ t r ▸
        le_bot_iff.mp ((fieldSigma_le_of_eq_zero _ hsub_zero).trans_eq (fieldSigma_empty _))
    rw [lpNorm_congr_ae (show _ =ᵐ[rademacherMeasure] (0 : Bool → ℝ) from by
      rw [hbot, condExp_bot]; exact ae_of_all _ fun _ ↦ integral_constRademacherField n d α t),
      lpNorm_zero]; exact optPhi_nonneg
  · have hr_lt : r < (n : ℝ) := lt_of_not_ge hrn
    have hle1 : lpNorm (rademacherMeasure[constRademacherField n d α t |
        orthantComplSigma (constRademacherField n d α) t r]) p rademacherMeasure ≤
        lpNorm (constRademacherField n d α t) p rademacherMeasure := by
      simpa only [integral_constRademacherField, sub_zero] using
        lpNorm_condExp_sub_integral_le (orthantComplSigma_le hmeas t r) hp
          (constRademacherField_memLp n d α t p)
    have hconst : lpNorm (constRademacherField n d α t) p rademacherMeasure = (n : ℝ) ^ (-α) :=
      lpNorm_eq_const_of_norm_ae (hmeas t).aestronglyMeasurable hp
        (Real.rpow_nonneg (Nat.cast_nonneg n) _) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, constRademacherField_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_mul, abs_rademacherVar, mul_one])
    have hn_le1 : (n : ℝ) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hα.le)
    refine (hle1.trans_eq hconst).trans ?_; rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [optPhi_zero]; exact hn_le1
    · rw [optPhi_of_pos hr_pos]
      exact le_min hn_le1 (Real.rpow_le_rpow_of_nonpos hr_pos hr_lt.le (neg_nonpos.mpr hα.le))

private lemma rpow_neg_div_eq {n d : ℕ} [NeZero d] (α : ℝ) :
    (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)) ^ (-α / (d : ℝ)) = (n : ℝ) ^ (-α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [card_rectOne, Finset.prod_const, Finset.card_fin, Nat.cast_pow,
    ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; field_simp [hd_pos.ne']

/-- Pointwise formula for the normalized centered cube sum of `constRademacherField`. -/
theorem constRademacherField_centeredSum_eq {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (α : ℝ) (ω : Bool) :
    ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω =
      ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) * rademacherVar ω := by
  let D : Finset (Fin d → ℤ) := rectOne (fun _ ↦ n)
  have hcard_pos : 0 < D.card := by
    rw [card_rectOne, Finset.prod_const, Finset.card_fin]; exact pow_pos hn d
  have hsum : centeredSum D (constRademacherField n d α) rademacherMeasure ω =
      (D.card : ℝ) * ((n : ℝ) ^ (-α) * rademacherVar ω) := by
    rw [centeredSum_def, Finset.sum_congr rfl fun t ht ↦ by
      rw [integral_constRademacherField, sub_zero, constRademacherField_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h], Finset.sum_const, nsmul_eq_mul]
  rw [show (rectOne (fun _ : Fin d ↦ n)).card = D.card from rfl, hsum, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne'), one_mul, rpow_neg_div_eq α]

/-- Normalized centered cube sum of `constRademacherField` has magnitude `N ^ (-α / d)`. -/
theorem constRademacherField_centeredSum_abs {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (α : ℝ)
    (ω : Bool) :
    |((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω| =
      ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) := by
  rw [constRademacherField_centeredSum_eq hn α ω, abs_mul, abs_rademacherVar, mul_one,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Normalized centered cube sum of `constRademacherField` has exact $L^p$ norm `N ^ (-α / d)`. -/
theorem constRademacherField_centeredSum_lpNorm {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (α : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    lpNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω)
        p rademacherMeasure = ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) :=
  lpNorm_eq_const_of_norm_ae (measurable_of_finite _).aestronglyMeasurable hp
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, constRademacherField_centeredSum_abs hn α ω,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])

/-- Normalized centered cube sum of `constRademacherField` has exact `subgaussianNorm` equal to
`N ^ (-α / d)`. -/
theorem constRademacherField_centeredSum_subgaussianNorm {n d : ℕ} [NeZero d] (hn : 1 ≤ n)
    (α : ℝ) :
    subgaussianNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω)
        rademacherMeasure = ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) := by
  let c : ℝ := ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ))
  rw [show (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω) =
      fun ω ↦ c * rademacherVar ω from funext (constRademacherField_centeredSum_eq hn α),
    subgaussianNorm_const_mul isSubgaussian_rademacherVar c,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), subgaussianNorm_rademacherVar,
    mul_one]

/-- Normalized centered cube sum of `constRademacherField` is sub-Gaussian with
`subgaussianNorm ≤ N ^ (-α / d)`. -/
theorem constRademacherField_centeredSum_subgaussian {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (α : ℝ) :
    IsSubgaussian (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω)
        rademacherMeasure ∧
      subgaussianNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω)
        rademacherMeasure ≤ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) := by
  refine ⟨?_, (constRademacherField_centeredSum_subgaussianNorm hn α).le⟩
  rw [show (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      centeredSum (rectOne (fun _ ↦ n)) (constRademacherField n d α) rademacherMeasure ω) =
      fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-α / (d : ℝ)) * rademacherVar ω from
    funext (constRademacherField_centeredSum_eq hn α)]
  exact isSubgaussian_const_mul isSubgaussian_rademacherVar _

end OptimalityWitness

/-! ### Multiparameter martingale difference fields -/

section MultiparameterMartingales
section PastSigmas
variable {Ω : Type*} {d : ℕ}

/-- Marginal filtration $\mathcal{F}^{(k)}_i := \sigma\{X_t : t_k \le i\}$. -/
@[instance_reducible]
def marginalSigma (X : (Fin d → ℤ) → Ω → ℝ) (k : Fin d) (i : ℤ) : MeasurableSpace Ω :=
  fieldSigma X {t | t k ≤ i}
theorem marginalSigma_def (X : (Fin d → ℤ) → Ω → ℝ) (k : Fin d) (i : ℤ) :
    marginalSigma X k i = fieldSigma X {t | t k ≤ i} := (rfl)
/-- `marginalSigma X k i` is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem marginalSigma_le [mΩ : MeasurableSpace Ω] {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (k : Fin d) (i : ℤ) : marginalSigma X k i ≤ mΩ :=
  fieldSigma_le fun t _ ↦ hX t
/-- `marginalSigma X k` is monotone in the threshold index `i`. -/
theorem marginalSigma_mono (X : (Fin d → ℤ) → Ω → ℝ) (k : Fin d) {i j : ℤ} (hij : i ≤ j) :
    marginalSigma X k i ≤ marginalSigma X k j := fieldSigma_mono X fun _ ht ↦ le_trans ht hij

/-- Weak past $\sigma$-algebra $\mathcal{F}^\wedge_t := \bigwedge_{k} \mathcal{F}^{(k)}_{t_k}$. -/
@[instance_reducible]
def weakPastSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) : MeasurableSpace Ω :=
  ⨅ k : Fin d, marginalSigma X k (t k)
theorem weakPastSigma_def (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) :
    weakPastSigma X t = ⨅ k : Fin d, marginalSigma X k (t k) := (rfl)
/-- `weakPastSigma X t` is contained in each marginal `marginalSigma X k (t k)`. -/
theorem weakPastSigma_le_marginalSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (k : Fin d) :
    weakPastSigma X t ≤ marginalSigma X k (t k) := by
  rw [weakPastSigma_def]; exact iInf_le (fun j ↦ marginalSigma X j (t j)) k
/-- `weakPastSigma X t` is a sub-$\sigma$-algebra of `mΩ` whenever `d ≥ 1`. -/
theorem weakPastSigma_le [mΩ : MeasurableSpace Ω] [NeZero d] {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (t : Fin d → ℤ) : weakPastSigma X t ≤ mΩ :=
  (weakPastSigma_le_marginalSigma X t 0).trans (marginalSigma_le hX 0 (t 0))

/-- Strong past $\sigma$-algebra $\mathcal{F}^\vee_t := \bigvee_{k} \mathcal{F}^{(k)}_{t_k}$. -/
@[instance_reducible]
def strongPastSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) : MeasurableSpace Ω :=
  ⨆ k : Fin d, marginalSigma X k (t k)
theorem strongPastSigma_def (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) :
    strongPastSigma X t = ⨆ k : Fin d, marginalSigma X k (t k) := (rfl)
/-- Each `marginalSigma X k (t k)` is contained in `strongPastSigma X t`. -/
theorem marginalSigma_le_strongPastSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (k : Fin d) :
    marginalSigma X k (t k) ≤ strongPastSigma X t := by
  rw [strongPastSigma_def]; exact le_iSup (fun j ↦ marginalSigma X j (t j)) k
/-- `strongPastSigma X t` is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem strongPastSigma_le [mΩ : MeasurableSpace Ω] {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (t : Fin d → ℤ) : strongPastSigma X t ≤ mΩ := by
  rw [strongPastSigma_def]; exact iSup_le fun k ↦ marginalSigma_le hX k (t k)
/-- The strong past $\sigma$-algebra $\mathcal{F}^\vee_t$ equals $\mathcal{M}_{t, 0}$. -/
theorem strongPastSigma_eq_orthantComplSigma_zero (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) :
    strongPastSigma X t = orthantComplSigma X t 0 := by
  rw [strongPastSigma_def, orthantComplSigma_def, fieldSigma_def]
  refine le_antisymm (iSup_le fun k ↦ ?_)
    (iSup₂_le fun u ⟨k, hk⟩ ↦ le_trans ?_ (le_iSup (fun j ↦ marginalSigma X j (t j)) k))
  · rw [marginalSigma_def, fieldSigma_def]
    exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ⟨k, by
      have : (u k : ℝ) ≤ (t k : ℝ) := by exact_mod_cast hu
      linarith⟩ le_rfl)
  · rw [marginalSigma_def, fieldSigma_def]
    exact le_iSup_of_le u
      (le_iSup_of_le (by exact_mod_cast (show (u k : ℝ) ≤ t k by linarith)) le_rfl)

/-- Strict lexicographical past $\sigma$-algebra $\sigma\{X_u : u <_{\mathrm{lex}} t\}$. -/
@[instance_reducible]
def lexPastSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) : MeasurableSpace Ω :=
  fieldSigma X {u | lexLt u t}
theorem lexPastSigma_def (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) :
    lexPastSigma X t = fieldSigma X {u | lexLt u t} := (rfl)
/-- `lexPastSigma X t` is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem lexPastSigma_le [mΩ : MeasurableSpace Ω] {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (t : Fin d → ℤ) : lexPastSigma X t ≤ mΩ :=
  fieldSigma_le fun u _ ↦ hX u
/-- Every `u <_{lex} t` satisfies `lexPastSigma X t ≤ strongPastSigma X (fun i ↦ t i - 1)`. -/
theorem lexPastSigma_le_strongPastSigma (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) :
    lexPastSigma X t ≤ strongPastSigma X (fun i ↦ t i - 1) := by
  rw [lexPastSigma_def, fieldSigma_def]; refine iSup₂_le fun u hu ↦ ?_
  rcases (lexLt_def u t).mp hu with ⟨i, _, hi⟩
  refine le_trans ?_ (marginalSigma_le_strongPastSigma X (fun k ↦ t k - 1) i)
  rw [marginalSigma_def, fieldSigma_def]
  exact le_iSup_of_le u (le_iSup_of_le (Int.le_sub_one_of_lt hi) le_rfl)
end PastSigmas

section MartDiffPreds
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- Weak martingale difference field: `𝔼[X_t | ℱ^∧_{t'}] = 0` a.e. whenever `t' <_{cw} t`. -/
def IsWeakMartDiff (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t t' : Fin d → ℤ, ltCw t' t → P[X t | weakPastSigma X t'] =ᵐ[P] 0
theorem isWeakMartDiff_def (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    IsWeakMartDiff X P ↔ ∀ t t' : Fin d → ℤ, ltCw t' t → P[X t | weakPastSigma X t'] =ᵐ[P] 0 :=
  Iff.rfl

/-- Ortho-martingale difference field: `𝔼[X_t | ℱ^{(k)}_i] = 0` a.e. whenever `i < t k`. -/
def IsOrthoMartDiff (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (t : Fin d → ℤ) (k : Fin d) (i : ℤ), i < t k → P[X t | marginalSigma X k i] =ᵐ[P] 0
theorem isOrthoMartDiff_def (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    IsOrthoMartDiff X P ↔
      ∀ (t : Fin d → ℤ) (k : Fin d) (i : ℤ), i < t k → P[X t | marginalSigma X k i] =ᵐ[P] 0 :=
  Iff.rfl

/-- Strong martingale difference field: `𝔼[X_t | ℱ^∨_{t'}] = 0` a.e. whenever `t' ≪_{cw} t`. -/
def IsStrongMartDiff (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t t' : Fin d → ℤ, strictLtCw t' t → P[X t | strongPastSigma X t'] =ᵐ[P] 0
theorem isStrongMartDiff_def (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    IsStrongMartDiff X P ↔
      ∀ t t' : Fin d → ℤ, strictLtCw t' t → P[X t | strongPastSigma X t'] =ᵐ[P] 0 := Iff.rfl

/-- Every strong martingale difference field is an ortho-martingale difference field. -/
theorem IsStrongMartDiff.toOrthoMartDiff {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (h : IsStrongMartDiff X P) :
    IsOrthoMartDiff X P := by
  classical
  rw [isOrthoMartDiff_def]; intro t k i hi
  let t' : Fin d → ℤ := fun j ↦ if j = k then i else t j - 1
  have ht' : strictLtCw t' t := (strictLtCw_iff t' t).mpr fun j ↦ by
    dsimp only [t']; split_ifs with hj <;> [exact hj ▸ hi; exact sub_one_lt (t j)]
  have hle : marginalSigma X k i ≤ strongPastSigma X t' := by
    simpa only [t', ite_true] using marginalSigma_le_strongPastSigma X t' k
  exact condExp_ae_zero_of_le hle (strongPastSigma_le hX t')
    ((isStrongMartDiff_def X P).mp h t t' ht')

/-- Every ortho-martingale difference field is a weak martingale difference field. -/
theorem IsOrthoMartDiff.toWeakMartDiff {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (h : IsOrthoMartDiff X P) :
    IsWeakMartDiff X P := by
  rw [isWeakMartDiff_def]; intro t t' ht'
  rcases ((ltCw_def t' t).mp ht').2 with ⟨k, hk⟩
  exact condExp_ae_zero_of_le (weakPastSigma_le_marginalSigma X t' k)
    (marginalSigma_le hX k (t' k)) ((isOrthoMartDiff_def X P).mp h t k (t' k) hk)

/-- Every strong martingale difference field is a weak martingale difference field. -/
theorem IsStrongMartDiff.toWeakMartDiff {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (h : IsStrongMartDiff X P) :
    IsWeakMartDiff X P := (h.toOrthoMartDiff hX).toWeakMartDiff hX

/-- Every strong martingale difference field has zero marginal expectations. -/
theorem IsStrongMartDiff.integral_eq_zero {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (h : IsStrongMartDiff X P)
    (t : Fin d → ℤ) : ∫ ω, X t ω ∂P = 0 := by
  let t' : Fin d → ℤ := fun i ↦ t i - 1
  rw [← integral_condExp (strongPastSigma_le hX t'), integral_congr_ae
    ((isStrongMartDiff_def X P).mp h t t' ((strictLtCw_iff t' t).mpr fun i ↦ sub_one_lt (t i)))]
  simp only [Pi.zero_apply, integral_zero]

/-- Iterated conditional expectation along marginal directions at threshold `t`. -/
noncomputable def iterCondExpMarginals (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω)
    (t : Fin d → ℤ) : List (Fin d) → (Ω → ℝ) → (Ω → ℝ)
  | [], Y => Y
  | k :: ks, Y => P[iterCondExpMarginals X P t ks Y | marginalSigma X k (t k)]
@[simp] theorem iterCondExpMarginals_nil (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω)
    (t : Fin d → ℤ) (Y : Ω → ℝ) : iterCondExpMarginals X P t [] Y = Y := (rfl)
@[simp] theorem iterCondExpMarginals_cons (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω)
    (t : Fin d → ℤ) (k : Fin d) (ks : List (Fin d)) (Y : Ω → ℝ) :
    iterCondExpMarginals X P t (k :: ks) Y =
      P[iterCondExpMarginals X P t ks Y | marginalSigma X k (t k)] := (rfl)

/-- Cairoli–Walsh commuting marginal filtrations `(F4)`: iterated marginal conditioning along any
permutation `σ` agrees a.e. with conditioning on `weakPastSigma X t`. -/
def HasCommutingMarginals (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (t : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (Y : Ω → ℝ), Integrable Y P →
    iterCondExpMarginals X P t (List.ofFn σ) Y =ᵐ[P] P[Y | weakPastSigma X t]
theorem hasCommutingMarginals_def (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    HasCommutingMarginals X P ↔
      ∀ (t : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (Y : Ω → ℝ), Integrable Y P →
        iterCondExpMarginals X P t (List.ofFn σ) Y =ᵐ[P] P[Y | weakPastSigma X t] := Iff.rfl

private lemma iterCondExpMarginals_eq_self_of_forall_ne {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) {t : Fin d → ℤ}
    (ht : Integrable (X t) P) (k : Fin d) (i : ℤ) : ∀ {ks : List (Fin d)}, (∀ j ∈ ks, j ≠ k) →
      iterCondExpMarginals X P (Function.update t k i) ks (X t) =ᵐ[P] X t
  | [], _ => EventuallyEq.rfl
  | j :: ks, hks => by
    rw [iterCondExpMarginals_cons]
    refine (condExp_congr_ae (iterCondExpMarginals_eq_self_of_forall_ne hX ht k i
      fun l hl ↦ hks l (List.mem_cons_of_mem j hl))).trans (EventuallyEq.of_eq ?_)
    have hsm : StronglyMeasurable[marginalSigma X j (Function.update t k i j)] (X t) := by
      rw [Function.update_of_ne (hks j List.mem_cons_self) i t, marginalSigma_def]
      exact stronglyMeasurable_of_mem_fieldSigma X (le_rfl : t j ≤ t j)
    exact condExp_of_stronglyMeasurable (marginalSigma_le hX j _) hsm ht

/-- Under `HasCommutingMarginals`, every integrable weak martingale difference field is an
ortho-martingale difference field. -/
theorem IsWeakMartDiff.toOrthoMartDiff_of_commuting {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (hInt : ∀ t, Integrable (X t) P)
    (hcomm : HasCommutingMarginals X P) (hw : IsWeakMartDiff X P) : IsOrthoMartDiff X P := by
  rw [isOrthoMartDiff_def]; intro t k i hi
  rcases d with _ | d'
  · exact Fin.elim0 k
  · let t' : Fin (d' + 1) → ℤ := Function.update t k i
    have ht' : ltCw t' t := (ltCw_def t' t).mpr ⟨(leCw_iff t' t).mpr fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa only [t', Function.update_self] using hi.le
      · rw [show t' j = t j from Function.update_of_ne hj i t],
      ⟨k, by simpa only [t', Function.update_self] using hi⟩⟩
    let σ : Equiv.Perm (Fin (d' + 1)) := Equiv.swap 0 k
    have hσ0 : σ 0 = k := Equiv.swap_apply_left 0 k
    have htail : ∀ j ∈ List.ofFn (fun l : Fin d' ↦ σ l.succ), j ≠ k := fun j hj ↦ by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hj
      exact fun heq ↦ Fin.succ_ne_zero l (σ.injective (heq.trans hσ0.symm))
    have hiter : iterCondExpMarginals X P t' (List.ofFn σ) (X t) =ᵐ[P]
        P[X t | marginalSigma X k i] := by
      rw [List.ofFn_succ, iterCondExpMarginals_cons, hσ0,
        show t' k = i from Function.update_self k i t]
      exact condExp_congr_ae (iterCondExpMarginals_eq_self_of_forall_ne hX (hInt t) k i htail)
    exact hiter.symm.trans (((hasCommutingMarginals_def X P).mp hcomm t' σ (X t) (hInt t)).trans
      ((isWeakMartDiff_def X P).mp hw t t' ht'))
end MartDiffPreds

private def counterY : Fin 8 → ℝ
  | 0 => -1 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 1
private def counterZ : Fin 8 → ℝ
  | 0 => -1 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 0 | 7 => 1

private lemma isProb_fin8 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 8))) := ⟨by
  simp only [Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat]; exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private lemma condExp_comap_fin8_eq (U f : Fin 8 → ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hsum : ∀ B : Set ℝ, ∑ ω : Fin 8, (U ⁻¹' B).indicator (φ ∘ U) ω =
      ∑ ω : Fin 8, (U ⁻¹' B).indicator f ω) :
    let P : Measure (Fin 8) := Measure.uniformOfFinset Finset.univ
    P[f | MeasurableSpace.comap U inferInstance] =ᵐ[P] φ ∘ U := by
  intro P; have _ := isProb_fin8
  have hm : MeasurableSpace.comap U inferInstance ≤ (inferInstance : MeasurableSpace (Fin 8)) :=
    (measurable_of_finite U).comap_le
  have hgm : @Measurable (Fin 8) ℝ (MeasurableSpace.comap U inferInstance) _ (φ ∘ U) :=
    @Measurable.comp _ _ _ (MeasurableSpace.comap U inferInstance) _ _ φ U hφ
      (@measurable_iff_comap_le _ _ (MeasurableSpace.comap U inferInstance) _ U |>.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) (fun s hs _ ↦ ?_)
    hgm.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hind : ∀ h : Fin 8 → ℝ, ∫ ω in U ⁻¹' B, h ω ∂P =
      (8 : ℝ)⁻¹ * ∑ ω : Fin 8, (U ⁻¹' B).indicator h ω := fun h ↦ by
    rw [← integral_indicator (Set.toFinite _).measurableSet,
      integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]
  rw [hind (φ ∘ U), hind f]; exact congrArg ((8 : ℝ)⁻¹ * ·) (hsum B)

private lemma condExp_comap_fin8_zero (U f : Fin 8 → ℝ)
    (hsum : ∀ B : Set ℝ, 0 = ∑ ω : Fin 8, (U ⁻¹' B).indicator f ω) :
    let P : Measure (Fin 8) := Measure.uniformOfFinset Finset.univ
    P[f | MeasurableSpace.comap U inferInstance] =ᵐ[P] 0 :=
  condExp_comap_fin8_eq U f (fun _ ↦ 0) measurable_const fun B ↦ by
    simpa [Function.comp_def] using hsum B

/-- Strong martingale difference `(iii)` does not imply `HasCommutingMarginals` `(F4)`. -/
theorem exists_strongMartDiff_not_commutingMarginals :
    ∃ (P : Measure (Fin 8)) (_ : IsProbabilityMeasure P) (X : (Fin 2 → ℤ) → Fin 8 → ℝ),
      (∀ t, Measurable (X t)) ∧ (∀ t, Integrable (X t) P) ∧
        IsStrongMartDiff X P ∧ ¬ HasCommutingMarginals X P := by
  classical
  let P : Measure (Fin 8) := Measure.uniformOfFinset Finset.univ
  have hP_prob : IsProbabilityMeasure P := isProb_fin8
  let e10 : Fin 2 → ℤ := ![1, 0]; let e01 : Fin 2 → ℤ := ![0, 1]
  have he_ne : e10 ≠ e01 := fun h ↦ by have := congrFun h 0; norm_num [e10, e01] at this
  let X : (Fin 2 → ℤ) → Fin 8 → ℝ :=
    fun t ↦ if t = e10 then counterY else if t = e01 then counterZ else 0
  have hX10 : X e10 = counterY := by simp [X]
  have hX01 : X e01 = counterZ := by simp [X, he_ne.symm]
  have hae_eq : ∀ {g₁ g₂ : Fin 8 → ℝ}, g₁ =ᵐ[P] g₂ → ∀ ω, g₁ ω = g₂ ω := by
    intro g₁ g₂ h ω; by_contra hne
    have h0 : P {ω} = 0 := measure_mono_null (fun x (hx : x = ω) ↦ hx ▸ hne) h
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω)] at h0; norm_num at h0
  have hYZ : P[counterY | MeasurableSpace.comap counterZ inferInstance] =ᵐ[P] 0 :=
    condExp_comap_fin8_zero counterZ counterY fun B ↦ by
      rw [Fin.sum_univ_eight]
      by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
        by_cases h1 : (1 : ℝ) ∈ B <;> simp only [Set.indicator_apply, Set.mem_preimage,
          counterY, counterZ, hm1, h0, h1, ↓reduceIte] <;> norm_num
  have hZY : P[counterZ | MeasurableSpace.comap counterY inferInstance] =ᵐ[P] 0 :=
    condExp_comap_fin8_zero counterY counterZ fun B ↦ by
      rw [Fin.sum_univ_eight]
      by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
        by_cases h1 : (1 : ℝ) ∈ B <;> simp only [Set.indicator_apply, Set.mem_preimage,
          counterY, counterZ, hm1, h0, h1, ↓reduceIte] <;> norm_num
  have hm_eq : ∀ (k : Fin 2) (e : Fin 2 → ℤ) (U : Fin 8 → ℝ), e k = 0 → X e = U →
      (∀ u : Fin 2 → ℤ, u k ≤ 0 → u ≠ e → X u = 0) →
      marginalSigma X k 0 = MeasurableSpace.comap U inferInstance := fun k e U he0 hXe hzero ↦ by
    rw [marginalSigma_def]; refine le_antisymm ?_ ?_
    · refine (fieldSigma_le_of_eq_zero X (T := {e}) fun u hu hue ↦ hzero u hu hue).trans ?_
      rw [fieldSigma_def]; exact iSup₂_le fun u (hu : u = e) ↦ by rw [hu, hXe]
    · rw [fieldSigma_def, ← hXe]; exact le_iSup_of_le e (le_iSup_of_le he0.le le_rfl)
  have hm0 : marginalSigma X 0 0 = MeasurableSpace.comap counterZ inferInstance :=
    hm_eq 0 e01 counterZ rfl hX01 fun u hu hue ↦ by
      simp [X, show u ≠ e10 from fun h ↦ by rw [h] at hu; norm_num [e10] at hu, hue]
  have hm1 : marginalSigma X 1 0 = MeasurableSpace.comap counterY inferInstance :=
    hm_eq 1 e10 counterY rfl hX10 fun u hu hue ↦ by
      simp [X, hue, show u ≠ e01 from fun h ↦ by rw [h] at hu; norm_num [e01] at hu]
  have hm_neg : ∀ (k : Fin 2) {i : ℤ}, i < 0 → marginalSigma X k i ≤ ⊥ := fun k {i} hi ↦ by
    rw [marginalSigma_def]
    refine (fieldSigma_le_of_eq_zero X (T := ∅) fun u (hu : u k ≤ i) _ ↦ ?_).trans
      (fieldSigma_empty X).le
    have hk10 : 0 ≤ e10 k := by fin_cases k <;> norm_num [e10]
    have hk01 : 0 ≤ e01 k := by fin_cases k <;> norm_num [e01]
    simp [X, show u ≠ e10 from fun h ↦ by subst h; omega,
      show u ≠ e01 from fun h ↦ by subst h; omega]
  refine ⟨P, hP_prob, X, fun _ ↦ measurable_of_finite _, fun _ ↦ Integrable.of_finite, ?_, ?_⟩
  · rw [isStrongMartDiff_def]; intro t t' ht'
    have ht'0 := (strictLtCw_iff t' t).mp ht' 0; have ht'1 := (strictLtCw_iff t' t).mp ht' 1
    by_cases ht10 : t = e10
    · subst ht10; rw [hX10]
      refine condExp_ae_zero_of_le ?_ (measurable_of_finite counterZ).comap_le hYZ
      rw [strongPastSigma_def]; exact iSup_le (Fin.forall_fin_two.mpr
        ⟨(marginalSigma_mono X 0 (by norm_num [e10] at ht'0; omega)).trans hm0.le,
          (hm_neg 1 (by norm_num [e10] at ht'1; omega)).trans bot_le⟩)
    · by_cases ht01 : t = e01
      · subst ht01; rw [hX01]
        refine condExp_ae_zero_of_le ?_ (measurable_of_finite counterY).comap_le hZY
        rw [strongPastSigma_def]; exact iSup_le (Fin.forall_fin_two.mpr
          ⟨(hm_neg 0 (by norm_num [e01] at ht'0; omega)).trans bot_le,
            (marginalSigma_mono X 1 (by norm_num [e01] at ht'1; omega)).trans hm1.le⟩)
      · rw [show X t = 0 by simp [X, ht10, ht01], condExp_zero]
  · intro hcomm
    let W : Fin 8 → ℝ := fun ω ↦ |counterZ ω|
    let gY : Fin 8 → ℝ := fun ω ↦ 1 - |counterY ω| / 3
    let gZY : Fin 8 → ℝ := fun ω ↦ (6 + |counterZ ω|) / 9
    have hWY : P[W | MeasurableSpace.comap counterY inferInstance] =ᵐ[P] gY :=
      condExp_comap_fin8_eq counterY W (fun y ↦ 1 - |y| / 3) (by fun_prop) fun B ↦ by
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
          by_cases h1 : (1 : ℝ) ∈ B <;> simp only [Set.indicator_apply, Set.mem_preimage,
            Function.comp_apply, W, counterY, counterZ, hm1, h0, h1, ↓reduceIte] <;> norm_num
    have hgYZ : P[gY | MeasurableSpace.comap counterZ inferInstance] =ᵐ[P] gZY :=
      condExp_comap_fin8_eq counterZ gY (fun z ↦ (6 + |z|) / 9) (by fun_prop) fun B ↦ by
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
          by_cases h1 : (1 : ℝ) ∈ B <;> simp only [Set.indicator_apply, Set.mem_preimage,
            Function.comp_apply, gY, counterY, counterZ, hm1, h0, h1, ↓reduceIte] <;> norm_num
    have hWZ : P[W | MeasurableSpace.comap counterZ inferInstance] = W := by
      have hmW : @Measurable (Fin 8) ℝ (MeasurableSpace.comap counterZ inferInstance) _ W :=
        @Measurable.comp _ _ _ (MeasurableSpace.comap counterZ inferInstance) _ _ abs counterZ
          measurable_norm
          (@measurable_iff_comap_le _ _ (MeasurableSpace.comap counterZ inferInstance) _ counterZ
            |>.mpr le_rfl)
      exact condExp_of_stronglyMeasurable (measurable_of_finite counterZ).comap_le
        hmW.stronglyMeasurable Integrable.of_finite
    have hc1 := (hasCommutingMarginals_def X P).mp hcomm 0 (Equiv.refl _) W Integrable.of_finite
    have hc2 := (hasCommutingMarginals_def X P).mp hcomm 0 (Equiv.swap 0 1) W Integrable.of_finite
    rw [show List.ofFn (Equiv.refl (Fin 2)) = [0, 1] by decide] at hc1
    simp only [iterCondExpMarginals_cons, iterCondExpMarginals_nil, Pi.zero_apply] at hc1
    rw [hm0, hm1] at hc1
    rw [show List.ofFn (Equiv.swap (0 : Fin 2) 1) = [1, 0] by decide] at hc2
    simp only [iterCondExpMarginals_cons, iterCondExpMarginals_nil, Pi.zero_apply] at hc2
    rw [hm0, hm1, hWZ] at hc2
    have heq4 := hae_eq ((condExp_congr_ae hWY).symm.trans (hc1.trans (hc2.symm.trans hWY))) 4
    rw [hae_eq hgYZ 4] at heq4; norm_num [gZY, gY, counterY, counterZ] at heq4

/-- Strong martingale differences bounded by `M` in $L^p$ coincide with `IsWeakDep` for
`1_{r ≤ 0}`. -/
theorem isStrongMartDiff_iff_isWeakDep_indicator {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {M : ℝ} (hX : ∀ t, Measurable (X t)) (hLp : ∀ t, MemLp (X t) p P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) :
    (IsStrongMartDiff X P ∧ ∀ t, lpNorm (X t) p P ≤ M) ↔
      IsWeakDep X P p M (fun r ↦ if r ≤ 0 then 1 else 0) := by
  have hφ_anti : AntitoneOn (fun r : ℝ ↦ if r ≤ 0 then (1 : ℝ) else 0) (Set.Ici 0) := by
    intro r₁ _ r₂ _ h₁₂; dsimp only; split_ifs with h2 h1
    · exact le_rfl
    · exact absurd (h₁₂.trans h2) h1
    · exact zero_le_one
    · exact le_rfl
  have hφ_zero : (if (0 : ℝ) ≤ 0 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  refine ⟨fun ⟨hsm, hM⟩ ↦ ⟨hX, hLp, hφ_anti, hφ_zero, fun t r hr ↦ ?_⟩, fun hwd ↦ ?_⟩
  · simp_rw [h0 t, sub_zero]; rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [hφ_zero, mul_one]
      simpa only [h0 t, sub_zero] using
        (lpNorm_condExp_sub_integral_le (orthantComplSigma_le hX t 0) hp (hLp t)).trans
          (by simpa only [h0 t, sub_zero] using hM t)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hr_pos (not_lt.mpr h), mul_zero]
      let t' : Fin d → ℤ := fun i ↦ t i - 1
      have hsub : orthantComplSigma X t r ≤ strongPastSigma X t' := by
        rw [orthantComplSigma_def, fieldSigma_def]
        refine iSup₂_le fun u ⟨i, hi⟩ ↦ le_trans ?_ (marginalSigma_le_strongPastSigma X t' i)
        rw [marginalSigma_def, fieldSigma_def]
        exact le_iSup_of_le u (le_iSup_of_le (Int.le_sub_one_of_lt (by
          exact_mod_cast (show (u i : ℝ) < t i by linarith))) le_rfl)
      rw [lpNorm_congr_ae (condExp_ae_zero_of_le hsub (strongPastSigma_le hX t')
        ((isStrongMartDiff_def X P).mp hsm t t'
          ((strictLtCw_iff t' t).mpr fun i ↦ sub_one_lt (t i)))), lpNorm_zero]
  · rw [isStrongMartDiff_def]; refine ⟨fun t t' ht' ↦ ?_, fun t ↦ ?_⟩
    · have hle : strongPastSigma X t' ≤ orthantComplSigma X t 1 := by
        rw [strongPastSigma_def, orthantComplSigma_def, fieldSigma_def]; refine iSup_le fun k ↦ ?_
        rw [marginalSigma_def, fieldSigma_def]
        refine iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ⟨k, by
          have : (u k : ℝ) ≤ (t k : ℝ) - 1 := by
            exact_mod_cast le_trans hu (Int.le_sub_one_of_lt ((strictLtCw_iff t' t).mp ht' k))
          linarith⟩ le_rfl)
      have hce_le : lpNorm (P[X t | strongPastSigma X t']) p P ≤ 0 := by
        simpa only [h0 t, sub_zero, show (if (1 : ℝ) ≤ 0 then (1 : ℝ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h one_pos.not_ge, mul_zero] using
          hwd.condExp_sub_le_of_le hp zero_le_one hle
      exact (eLpNorm_eq_zero_iff (f := _) (zero_lt_one.trans_le hp).ne').mp
        ((ENNReal.toReal_eq_zero_iff _).mp
          (by simpa only [toReal_eLpNorm] using le_antisymm hce_le lpNorm_nonneg)
          |>.resolve_right ((hLp t).condExp hp).eLpNorm_ne_top)
    · simpa only [h0 t, sub_zero] using hwd.centered_lpNorm_le hp t

/-- Rio's $L^p$ ($p \ge 2$) martingale inequality along the lexicographical ordering of
`rectOne (fun _ ↦ n)` for a strong martingale difference field. -/
theorem strongMartDiff_lpNorm_rectOne_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 2 ≤ p)
    (hsm : IsStrongMartDiff X P) (hX : ∀ t, Measurable (X t) ∧ MemLp (X t) (ENNReal.ofReal p) P)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ t ∈ rectOne (fun _ ↦ n), lpNorm (X t) (ENNReal.ofReal p) P ≤ M) :
    lpNorm (centeredSum (rectOne (fun _ ↦ n)) X P) (ENNReal.ofReal p) P ≤
      Real.sqrt (p - 1) * (n : ℝ) ^ ((d : ℝ) / 2) * M := by
  let D : Finset (Fin d → ℤ) := rectOne (fun _ ↦ n)
  have _ : IsTrans (Fin d → ℤ) lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have _ : Std.Antisymm (lexLe (d := d) (α := ℤ)) := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have _ : Std.Total (lexLe (d := d) (α := ℤ)) := ⟨lexLe_total⟩
  let L : List (Fin d → ℤ) := D.sort lexLe
  have hlen : L.length = D.card := Finset.length_sort lexLe
  let u : Fin D.card → Fin d → ℤ := fun k ↦ L[k.1]'(by rw [hlen]; exact k.2)
  have hu_mem : ∀ k, u k ∈ D := fun k ↦ (Finset.mem_sort lexLe).mp (List.getElem_mem _)
  have hu_lt : ∀ {j k : Fin D.card}, j < k → lexLt (u j) (u k) := fun {j k} hjk ↦ by
    have hpw := List.pairwise_iff_getElem.mp (D.pairwise_sort lexLe)
    have hj : j.1 < L.length := by rw [hlen]; exact j.2
    have hk : k.1 < L.length := by rw [hlen]; exact k.2
    exact ((lexLe_def _ _).mp (hpw j.1 k.1 hj hk hjk)).resolve_left
      ((List.nodup_iff_injective_getElem.mp (D.sort_nodup lexLe)).ne
        (Fin.ne_of_val_ne (i := ⟨j.1, hj⟩) (j := ⟨k.1, hk⟩)
          (Fin.val_ne_of_ne (n := D.card) hjk.ne)))
  let m : Fin (D.card + 1) → MeasurableSpace Ω := fun k ↦
    ⨆ (j : Fin D.card) (_ : j.1 < k.1), MeasurableSpace.comap (X (u j)) inferInstance
  have hm_le : ∀ k, m k ≤ mΩ := fun k ↦ iSup₂_le fun j _ ↦ (hX (u j)).1.comap_le
  have hm_mono : Monotone m := fun k₁ k₂ hk ↦
    iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le (lt_of_lt_of_le hj hk) le_rfl)
  have hDm : ∀ k : Fin D.card, StronglyMeasurable[m k.succ] (X (u k)) := fun k ↦ by
    have hle : MeasurableSpace.comap (X (u k)) inferInstance ≤ m k.succ :=
      le_iSup_of_le k (le_iSup_of_le (Nat.lt_succ_self k.1) le_rfl)
    exact (Measurable.of_comap_le hle).stronglyMeasurable
  have hD0 : ∀ k : Fin D.card, P[X (u k) | m k.castSucc] =ᵐ[P] 0 := fun k ↦ by
    have hm_lex : m k.castSucc ≤ lexPastSigma X (u k) := by
      rw [lexPastSigma_def, fieldSigma_def]
      exact iSup₂_le fun j hj ↦
        le_iSup_of_le (u j) (le_iSup_of_le (hu_lt (Fin.mk_lt_mk.mpr hj)) le_rfl)
    exact condExp_ae_zero_of_le (hm_lex.trans (lexPastSigma_le_strongPastSigma X (u k)))
      (strongPastSigma_le (fun t ↦ (hX t).1) _) ((isStrongMartDiff_def X P).mp hsm (u k) _
        ((strictLtCw_iff _ _).mpr fun i ↦ sub_one_lt (u k i)))
  have hrio := ProbabilityTheory.rpow_integral_abs_const_add_sum_le_of_condExp_zero
    hm_le hm_mono (0 : ℝ) hp (fun k ↦ (hX (u k)).2) hDm hD0
  have hsum_cs : ∀ ω, centeredSum D X P ω = ∑ k : Fin D.card, X (u k) ω := fun ω ↦ by
    rw [centeredSum_def, Finset.sum_congr rfl fun t _ ↦ by
      rw [hsm.integral_eq_zero (fun s ↦ (hX s).1) t, sub_zero]]
    refine (Finset.sum_bij (fun k _ ↦ u k) (fun k _ ↦ hu_mem k)
      (fun j _ k _ heq ↦ Fin.ext (congrArg (Fin.val : Fin L.length → ℕ)
        (List.nodup_iff_injective_getElem.mp (D.sort_nodup lexLe)
          (a₁ := ⟨j.1, by rw [hlen]; exact j.2⟩) (a₂ := ⟨k.1, by rw [hlen]; exact k.2⟩) heq)))
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort lexLe).mpr ht)
    exact ⟨⟨idx, hlen ▸ hidx⟩, Finset.mem_univ _, hget⟩
  have hp_pos : 0 < p := by linarith
  have hsq_eq : ∀ f : Ω → ℝ, MemLp f (ENNReal.ofReal p) P →
      (∫ ω, |f ω| ^ p ∂P) ^ (2 / p) = (lpNorm f (ENNReal.ofReal p) P) ^ 2 := fun f hf ↦ by
    rw [show lpNorm f (ENNReal.ofReal p) P = (∫ ω, |f ω| ^ p ∂P) ^ (1 / p) by
      simpa only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, one_div] using
        lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    congr 1; push_cast; ring
  have hcs_sq : (lpNorm (centeredSum D X P) (ENNReal.ofReal p) P) ^ 2 ≤
      (p - 1) * (n : ℝ) ^ d * M ^ 2 := by
    rw [← hsq_eq _ (memLp_centeredSum D fun t _ ↦ (hX t).2)]
    simp_rw [fun ω ↦ show centeredSum D X P ω = 0 + ∑ k : Fin D.card, X (u k) ω by
      rw [zero_add, hsum_cs ω]]
    refine hrio.trans ?_; rw [abs_zero, zero_pow two_ne_zero, zero_add]
    have hsum_le : ∑ k : Fin D.card, (∫ ω, |X (u k) ω| ^ p ∂P) ^ (2 / p) ≤
        (n : ℝ) ^ d * M ^ 2 := by
      simp_rw [hsq_eq _ (hX _).2]
      refine (Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ lpNorm_nonneg (hM (u k) (hu_mem k)) 2).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, D, card_rectOne,
        Finset.prod_const, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans_eq (by ring)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine (Real.sqrt_sq lpNorm_nonneg).symm.trans_le ((Real.sqrt_le_sqrt hcs_sq).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg (by linarith) (pow_nonneg hn_nn d)),
    Real.sqrt_mul (by linarith), Real.sqrt_sq hM_nn, Real.sqrt_eq_rpow ((n : ℝ) ^ d),
    ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_nn]
  congr 3; ring

end MultiparameterMartingales

/-! ### Causal 1D Bernoulli random fields -/

section CausalBernoulliFields

private lemma measurable_pi_eval {Ω ι : Type*} {β : ι → Type*} (m₁ : MeasurableSpace Ω)
    [∀ i, MeasurableSpace (β i)] {f : Ω → ∀ i, β i}
    (hf : ∀ i, Measurable[m₁] (fun ω ↦ f ω i)) : Measurable[m₁] f :=
  @measurable_pi_iff Ω ι β m₁ _ _ |>.mpr hf
private lemma measurable_comp_left {Ω α β : Type*} (m₁ : MeasurableSpace Ω)
    [MeasurableSpace α] [MeasurableSpace β] {g : α → β} {f : Ω → α}
    (hg : Measurable g) (hf : Measurable[m₁] f) : Measurable[m₁] (g ∘ f) :=
  @Measurable.comp Ω α β m₁ _ _ g f hg hf
private lemma measurable_comap_self {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) :
    Measurable[MeasurableSpace.comap f inferInstance] f :=
  @measurable_iff_comap_le Ω α (MeasurableSpace.comap f inferInstance) _ f |>.mpr le_rfl

section EpsAndCausalDefs
variable {Ω E : Type*}

/-- Innovation past $\sigma$-algebra $\mathcal{F}_k := \sigma((\varepsilon_u)_{u \le k})$. -/
@[instance_reducible]
def epsPastSigma [MeasurableSpace E] (ε : ℤ → Ω → E) (k : ℤ) : MeasurableSpace Ω :=
  ⨆ (u : ℤ) (_ : u ≤ k), MeasurableSpace.comap (ε u) inferInstance
theorem epsPastSigma_def [MeasurableSpace E] (ε : ℤ → Ω → E) (k : ℤ) :
    epsPastSigma ε k = ⨆ (u : ℤ) (_ : u ≤ k), MeasurableSpace.comap (ε u) inferInstance := (rfl)
/-- Each coordinate `ε u` with `u ≤ k` is measurable with respect to `epsPastSigma ε k`. -/
theorem measurable_eps_of_le [MeasurableSpace E] (ε : ℤ → Ω → E) {k u : ℤ} (hu : u ≤ k) :
    Measurable[epsPastSigma ε k] (ε u) := by
  rw [epsPastSigma_def]; exact Measurable.of_comap_le (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
/-- `epsPastSigma ε` is monotone in the cutoff index `k`. -/
theorem epsPastSigma_mono [MeasurableSpace E] (ε : ℤ → Ω → E) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    epsPastSigma ε k₁ ≤ epsPastSigma ε k₂ := by
  rw [epsPastSigma_def, epsPastSigma_def]
  exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le (hu.trans hk) le_rfl)
/-- `epsPastSigma ε k` is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem epsPastSigma_le [MeasurableSpace E] [mΩ : MeasurableSpace Ω] {ε : ℤ → Ω → E}
    (hε : ∀ u, Measurable (ε u)) (k : ℤ) : epsPastSigma ε k ≤ mΩ := by
  rw [epsPastSigma_def]; exact iSup₂_le fun u _ ↦ (hε u).comap_le

/-- Causal 1D Bernoulli field `X_t(ω) := g((ε_{t_0 - s}(ω))_{s ∈ ℕ})`. -/
def causalBernoulliField (g : (ℕ → E) → ℝ) (ε : ℤ → Ω → E) (t : Fin 1 → ℤ) (ω : Ω) : ℝ :=
  g (fun s : ℕ ↦ ε (t 0 - s) ω)
theorem causalBernoulliField_def (g : (ℕ → E) → ℝ) (ε : ℤ → Ω → E) (t : Fin 1 → ℤ) (ω : Ω) :
    causalBernoulliField g ε t ω = g (fun s : ℕ ↦ ε (t 0 - s) ω) := (rfl)
@[simp] theorem causalBernoulliField_apply (g : (ℕ → E) → ℝ) (ε : ℤ → Ω → E) (t : Fin 1 → ℤ)
    (ω : Ω) : causalBernoulliField g ε t ω = g (fun s : ℕ ↦ ε (t 0 - s) ω) := (rfl)
/-- Every site of `causalBernoulliField g ε` is measurable when `g` and `ε u` are measurable. -/
theorem measurable_causalBernoulliField [MeasurableSpace E] [MeasurableSpace Ω]
    {g : (ℕ → E) → ℝ} (hg : Measurable g) {ε : ℤ → Ω → E} (hε : ∀ u, Measurable (ε u))
    (t : Fin 1 → ℤ) : Measurable (causalBernoulliField g ε t) :=
  hg.comp (Measurable.of_eval fun s ↦ hε (t 0 - s))
/-- Inclusion $\mathcal{M}_{t, k} \subseteq \mathcal{F}_{t_0 - k}$ for `causalBernoulliField`. -/
theorem orthantComplSigma_causalBernoulliField_le [MeasurableSpace E] {g : (ℕ → E) → ℝ}
    (hg : Measurable g) (ε : ℤ → Ω → E) (t : Fin 1 → ℤ) (k : ℤ) :
    orthantComplSigma (causalBernoulliField g ε) t (k : ℝ) ≤ epsPastSigma ε (t 0 - k) := by
  rw [orthantComplSigma_def, fieldSigma_def]; refine iSup₂_le fun u ⟨i, hi⟩ ↦ ?_
  rw [Subsingleton.elim i 0] at hi
  have huk : u 0 ≤ t 0 - k := by exact_mod_cast (show (u 0 : ℝ) ≤ (t 0 : ℝ) - k by linarith)
  exact (measurable_comp_left (epsPastSigma ε (t 0 - k)) hg
    (measurable_pi_eval (epsPastSigma ε (t 0 - k)) fun s ↦
      measurable_eps_of_le ε (by linarith [Int.natCast_nonneg s]))).comap_le
end EpsAndCausalDefs

section CausalBernoulliBounds
variable {Ω E : Type*} [MeasurableSpace E] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {g : (ℕ → E) → ℝ} {ε ε' : ℤ → Ω → E} {p : ℝ≥0∞}
/-- Conditional-expectation $L^p$ contraction from `orthantComplSigma` to `epsPastSigma`. -/
theorem lpNorm_condExp_orthantCompl_causalBernoulliField_le (hg : Measurable g)
    (hε : ∀ u, Measurable (ε u)) (t : Fin 1 → ℤ) (k : ℤ) (hp : 1 ≤ p)
    (hmem : MemLp (causalBernoulliField g ε t) p P) :
    lpNorm (fun ω ↦ P[causalBernoulliField g ε t |
        orthantComplSigma (causalBernoulliField g ε) t (k : ℝ)] ω -
        ∫ ω', causalBernoulliField g ε t ω' ∂P) p P ≤
      lpNorm (fun ω ↦ P[causalBernoulliField g ε t | epsPastSigma ε (t 0 - k)] ω -
        ∫ ω', causalBernoulliField g ε t ω' ∂P) p P :=
  lpNorm_condExp_sub_integral_le_of_le (m₀ := mΩ)
    (orthantComplSigma_causalBernoulliField_le hg ε t k) (epsPastSigma_le hε (t 0 - k)) hp hmem
/-- Coupling bound on `‖𝔼[X_t | ℱ_{t₀ - k}] - 𝔼[X_t]‖_p` against any `X_coupled`. -/
theorem lpNorm_condExp_epsPast_causalBernoulliField_le (t : Fin 1 → ℤ) (k : ℤ) (hp : 1 ≤ p)
    (hmem : MemLp (causalBernoulliField g ε t) p P) {X_coupled : Ω → ℝ}
    (hc_mem : MemLp X_coupled p P) (hc_ce : P[X_coupled | epsPastSigma ε (t 0 - k)] =ᵐ[P]
      fun _ ↦ ∫ ω', causalBernoulliField g ε t ω' ∂P) :
    lpNorm (fun ω ↦ P[causalBernoulliField g ε t | epsPastSigma ε (t 0 - k)] ω -
        ∫ ω', causalBernoulliField g ε t ω' ∂P) p P ≤
      lpNorm (fun ω ↦ causalBernoulliField g ε t ω - X_coupled ω) p P := by
  have hsub := condExp_sub (hmem.integrable hp) (hc_mem.integrable hp) (epsPastSigma ε (t 0 - k))
  rw [lpNorm_congr_ae (show (fun ω ↦ P[causalBernoulliField g ε t | epsPastSigma ε (t 0 - k)] ω -
      ∫ ω', causalBernoulliField g ε t ω' ∂P) =ᵐ[P]
      P[fun ω ↦ causalBernoulliField g ε t ω - X_coupled ω | epsPastSigma ε (t 0 - k)] from by
    filter_upwards [hc_ce, hsub] with ω h1 h2; rw [← h1]; exact h2.symm)]
  exact (hmem.sub hc_mem).lpNorm_condExp_le_lpNorm hp
/-- Combined causal 1D Bernoulli projective weak-dependence bound against `X_coupled`. -/
theorem lpNorm_condExp_causalBernoulliField_le (hg : Measurable g) (hε : ∀ u, Measurable (ε u))
    (t : Fin 1 → ℤ) (k : ℤ) (hp : 1 ≤ p) (hmem : MemLp (causalBernoulliField g ε t) p P)
    {X_coupled : Ω → ℝ} (hc_mem : MemLp X_coupled p P)
    (hc_ce : P[X_coupled | epsPastSigma ε (t 0 - k)] =ᵐ[P]
      fun _ ↦ ∫ ω', causalBernoulliField g ε t ω' ∂P) :
    lpNorm (fun ω ↦ P[causalBernoulliField g ε t |
        orthantComplSigma (causalBernoulliField g ε) t (k : ℝ)] ω -
        ∫ ω', causalBernoulliField g ε t ω' ∂P) p P ≤
      lpNorm (fun ω ↦ causalBernoulliField g ε t ω - X_coupled ω) p P :=
  (lpNorm_condExp_orthantCompl_causalBernoulliField_le hg hε t k hp hmem).trans
    (lpNorm_condExp_epsPast_causalBernoulliField_le t k hp hmem hc_mem hc_ce)
end CausalBernoulliBounds

/-- Coupled causal 1D Bernoulli field replacing `ε_u` by `ε'_u` for all `u ≤ t_0 - k`. -/
def coupledCausalBernoulliField {Ω E : Type*} (g : (ℕ → E) → ℝ) (ε ε' : ℤ → Ω → E)
    (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) : ℝ :=
  g (fun s : ℕ ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω)
theorem coupledCausalBernoulliField_def {Ω E : Type*} (g : (ℕ → E) → ℝ) (ε ε' : ℤ → Ω → E)
    (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) : coupledCausalBernoulliField g ε ε' k t ω =
      g (fun s : ℕ ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) := (rfl)
@[simp] theorem coupledCausalBernoulliField_apply {Ω E : Type*} (g : (ℕ → E) → ℝ)
    (ε ε' : ℤ → Ω → E) (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) :
    coupledCausalBernoulliField g ε ε' k t ω =
      g (fun s : ℕ ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) := (rfl)

private lemma condExp_indep_real_eq {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ)
    (hm₂ : m₂ ≤ mΩ) {f : Ω → ℝ} (hf : Measurable[m₁] f) (hind : Indep m₁ m₂ P) :
    P[f | m₂] =ᵐ[P] fun _ ↦ ∫ ω', f ω' ∂P := condExp_indep_eq hm₁ hm₂ hf.stronglyMeasurable hind

private lemma measurable_coupledCausal_comap {Ω E : Type*} [MeasurableSpace E]
    {g : (ℕ → E) → ℝ} (hg : Measurable g) (ε ε' : ℤ → Ω → E) (k : ℤ) (t : Fin 1 → ℤ) :
    let η : Bool × ℤ → Ω → E := fun b ↦ if b.1 then ε' b.2 else ε b.2
    let S : Set (Bool × ℤ) := {b | (b.1 = false ∧ t 0 - k < b.2) ∨ (b.1 = true ∧ b.2 ≤ t 0 - k)}
    Measurable[MeasurableSpace.comap (fun ω (b : S) ↦ η b.1 ω) inferInstance]
      (coupledCausalBernoulliField g ε ε' k t) := by
  intro η S; let fS : Ω → S → E := fun ω b ↦ η b.1 ω
  have hpiS := measurable_comap_self fS
  refine measurable_comp_left _ hg (measurable_pi_eval _ fun s ↦ ?_)
  by_cases hs : t 0 - k < t 0 - (s : ℤ)
  · rw [show (fun ω ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) =
        (fun f : S → E ↦ f ⟨(false, t 0 - (s : ℤ)), Or.inl ⟨rfl, hs⟩⟩) ∘ fS from funext fun _ ↦ by
      dsimp [Function.comp_def, fS, η]; simp only [hs, ite_true]]
    exact measurable_comp_left _ (measurable_pi_apply _) hpiS
  · rw [show (fun ω ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) =
        (fun f : S → E ↦ f ⟨(true, t 0 - (s : ℤ)), Or.inr ⟨rfl, not_lt.mp hs⟩⟩) ∘ fS from
      funext fun _ ↦ by dsimp [Function.comp_def, fS, η]; simp only [hs, ite_false]]
    exact measurable_comp_left _ (measurable_pi_apply _) hpiS

section CoupledCausalTheorems
variable {Ω E : Type*} [MeasurableSpace E] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {g : (ℕ → E) → ℝ} {ε ε' : ℤ → Ω → E}
/-- For an i.i.d. pair `(ε, ε')`, `coupledCausalBernoulliField` has the same distribution as
`causalBernoulliField`. -/
theorem identDistrib_coupledCausalBernoulliField (hg : Measurable g) (hε : ∀ u, Measurable (ε u))
    (hε' : ∀ u, Measurable (ε' u))
    (hindep : iIndepFun (fun b : Bool × ℤ ↦ if b.1 then ε' b.2 else ε b.2) P)
    (hident : ∀ u, IdentDistrib (ε' u) (ε u) P P) (t : Fin 1 → ℤ) (k : ℤ) :
    IdentDistrib (coupledCausalBernoulliField g ε ε' k t) (causalBernoulliField g ε t) P P := by
  let seqC : Ω → ℕ → E :=
    fun ω s ↦ if t 0 - k < t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω
  let seqX : Ω → ℕ → E := fun ω s ↦ ε (t 0 - s) ω
  have hseqC_m : Measurable seqC := Measurable.of_eval fun s ↦ by
    dsimp only [seqC]; split_ifs <;> [exact hε _; exact hε' _]
  have hseqX_m : Measurable seqX := Measurable.of_eval fun s ↦ hε (t 0 - s)
  have hindC : iIndepFun (fun s ω ↦ seqC ω s) P :=
    (hindep.precomp (g := fun s : ℕ ↦
      (if t 0 - k < t 0 - (s : ℤ) then false else true, t 0 - (s : ℤ)))
      fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega).congr fun s ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_def, seqC]; by_cases hs : t 0 - k < t 0 - (s : ℤ)
        · simp only [hs, ite_true, Bool.false_eq_true, ite_false]
        · simp only [hs, ite_false, ite_true]
  have hindX : iIndepFun (fun s ω ↦ seqX ω s) P :=
    (hindep.precomp (g := fun s : ℕ ↦ (false, t 0 - (s : ℤ)))
      fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega).congr fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hmap_seq : P.map seqC = P.map seqX := by
    refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ E)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by
        rw [Measure.map_apply hseqC_m MeasurableSet.univ,
          Measure.map_apply hseqX_m MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ])
    intro C hC; obtain ⟨A, T₀, hT₀, rfl⟩ := (mem_measurableCylinders _).mp hC
    have hmC : Measurable (fun ω (i : A) ↦ seqC ω i.1) := Measurable.of_eval fun _ ↦ hseqC_m.eval
    have hmX : Measurable (fun ω (i : A) ↦ seqX ω i.1) := Measurable.of_eval fun _ ↦ hseqX_m.eval
    rw [Measure.map_apply hseqC_m hT₀.cylinder, Measure.map_apply hseqX_m hT₀.cylinder,
      show seqC ⁻¹' cylinder A T₀ = (fun ω (i : A) ↦ seqC ω i.1) ⁻¹' T₀ from rfl,
      show seqX ⁻¹' cylinder A T₀ = (fun ω (i : A) ↦ seqX ω i.1) ⁻¹' T₀ from rfl,
      ← Measure.map_apply hmC hT₀, ← Measure.map_apply hmX hT₀,
      (hindC.precomp Subtype.val_injective).map_fun_eq_pi_map (fun _ ↦ hseqC_m.eval.aemeasurable),
      (hindX.precomp Subtype.val_injective).map_fun_eq_pi_map (fun _ ↦ hseqX_m.eval.aemeasurable)]
    have hpi_eq : Measure.pi (fun i : A ↦ P.map fun ω ↦ seqC ω i.1) =
        Measure.pi (fun i : A ↦ P.map fun ω ↦ seqX ω i.1) :=
      congrArg Measure.pi (funext fun i ↦ by
        dsimp only [seqC, seqX]; split_ifs <;> [rfl; exact (hident (t 0 - (i.1 : ℤ))).map_eq])
    rw [hpi_eq]
  exact ⟨(hg.comp hseqC_m).aemeasurable, (hg.comp hseqX_m).aemeasurable, by
    change P.map (g ∘ seqC) = P.map (g ∘ seqX)
    rw [← Measure.map_map hg hseqC_m, ← Measure.map_map hg hseqX_m, hmap_seq]⟩
/-- Conditional expectation `P[X_coupled | epsPastSigma ε (t 0 - k)] =ᵐ[P] fun _ ↦ 𝔼[X_t]`. -/
theorem condExp_coupledCausalBernoulliField_eq (hg : Measurable g) (hε : ∀ u, Measurable (ε u))
    (hε' : ∀ u, Measurable (ε' u))
    (hindep : iIndepFun (fun b : Bool × ℤ ↦ if b.1 then ε' b.2 else ε b.2) P)
    (hident : ∀ u, IdentDistrib (ε' u) (ε u) P P) (t : Fin 1 → ℤ) (k : ℤ) :
    P[coupledCausalBernoulliField g ε ε' k t | epsPastSigma ε (t 0 - k)] =ᵐ[P]
      fun _ ↦ ∫ ω', causalBernoulliField g ε t ω' ∂P := by
  let η : Bool × ℤ → Ω → E := fun b ↦ if b.1 then ε' b.2 else ε b.2
  have hη : ∀ b, Measurable (η b) := fun ⟨b1, b2⟩ ↦ by cases b1 <;> [exact hε b2; exact hε' b2]
  let S : Set (Bool × ℤ) := {b | (b.1 = false ∧ t 0 - k < b.2) ∨ (b.1 = true ∧ b.2 ≤ t 0 - k)}
  let T : Set (Bool × ℤ) := {b | b.1 = false ∧ b.2 ≤ t 0 - k}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun ⟨_, _⟩ hbS ⟨hb, hu⟩ ↦ by
    rcases hbS with ⟨_, hgt⟩ | ⟨hbt, _⟩
    · exact (not_lt_of_ge hu) hgt
    · exact Bool.false_ne_true (hb.symm.trans hbt)
  have hT_le : epsPastSigma ε (t 0 - k) ≤
      MeasurableSpace.comap (fun ω (b : T) ↦ η b.1 ω) inferInstance := by
    rw [epsPastSigma_def]; refine iSup₂_le fun u hu ↦ ?_
    rw [show ε u = (fun f : T → E ↦ f ⟨(false, u), ⟨rfl, hu⟩⟩) ∘ (fun ω (b : T) ↦ η b.1 ω) from
      funext fun _ ↦ by simp only [Function.comp_def, η, Bool.false_eq_true, ite_false]]
    exact (measurable_comp_left _ (measurable_pi_apply (⟨(false, u), ⟨rfl, hu⟩⟩ : T))
      (measurable_comap_self (fun ω (b : T) ↦ η b.1 ω))).comap_le
  have hce := condExp_indep_real_eq ((Measurable.of_eval fun (b : S) ↦ hη b.1).comap_le)
    (epsPastSigma_le hε (t 0 - k)) (measurable_coupledCausal_comap hg ε ε' k t)
    (indep_of_indep_of_le_right (hindep.indepFun_set S T hST hη) hT_le)
  filter_upwards [hce] with ω hω
  rw [hω, (identDistrib_coupledCausalBernoulliField hg hε hε' hindep hident t k).integral_eq]

/-- Complete causal 1D Bernoulli projective weak-dependence bound against
`coupledCausalBernoulliField`. -/
theorem lpNorm_condExp_causalBernoulliField_le_coupled (hg : Measurable g)
    (hε : ∀ u, Measurable (ε u)) (hε' : ∀ u, Measurable (ε' u))
    (hindep : iIndepFun (fun b : Bool × ℤ ↦ if b.1 then ε' b.2 else ε b.2) P)
    (hident : ∀ u, IdentDistrib (ε' u) (ε u) P P) (t : Fin 1 → ℤ) (k : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hmem : MemLp (causalBernoulliField g ε t) p P) :
    lpNorm (fun ω ↦ P[causalBernoulliField g ε t |
        orthantComplSigma (causalBernoulliField g ε) t (k : ℝ)] ω -
        ∫ ω', causalBernoulliField g ε t ω' ∂P) p P ≤
      lpNorm (fun ω ↦ causalBernoulliField g ε t ω -
        coupledCausalBernoulliField g ε ε' k t ω) p P :=
  lpNorm_condExp_causalBernoulliField_le hg hε t k hp hmem
    ((identDistrib_coupledCausalBernoulliField hg hε hε' hindep hident t k).symm.memLp_snd hmem)
    (condExp_coupledCausalBernoulliField_eq hg hε hε' hindep hident t k)
end CoupledCausalTheorems

end CausalBernoulliFields

/-! ### Projective criterion comparison -/

section ProjectiveCriterion

/-- Lexicographical ball-complement `V_t^r := {u | u <_{lex} t ∧ ∃ i, r ≤ |u_i - t_i|}`. -/
def lexBallCompl {d : ℕ} (t : Fin d → ℤ) (r : ℝ) : Set (Fin d → ℤ) :=
  {u | lexLt u t ∧ ∃ i : Fin d, r ≤ |(u i : ℝ) - (t i : ℝ)|}
theorem lexBallCompl_def {d : ℕ} (t : Fin d → ℤ) (r : ℝ) :
    lexBallCompl t r = {u | lexLt u t ∧ ∃ i : Fin d, r ≤ |(u i : ℝ) - (t i : ℝ)|} := (rfl)
@[simp, grind =] theorem mem_lexBallCompl {d : ℕ} {t u : Fin d → ℤ} {r : ℝ} :
    u ∈ lexBallCompl t r ↔ lexLt u t ∧ ∃ i : Fin d, r ≤ |(u i : ℝ) - (t i : ℝ)| := Iff.rfl
/-- Inclusion $\mathcal{F}_{V_t^r} \subseteq \mathcal{M}'_{t, r}$. -/
theorem fieldSigma_lexBallCompl_le_ballComplSigma {Ω : Type*} {d : ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) (t : Fin d → ℤ) (r : ℝ) :
    fieldSigma X (lexBallCompl t r) ≤ ballComplSigma X t r := by
  rw [ballComplSigma_def]; exact fieldSigma_mono X fun _ hu ↦ hu.2

private lemma holderTriple_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p) (ENNReal.ofReal (p / 2)) where
  inv_add_inv_eq_inv := by
    have hp_pos : 0 < p := by linarith
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p / 2),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hp_pos.le)]
    congr 1; field_simp [hp_pos.ne']; ring

private lemma lpNorm_mul_le_mul_lpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    lpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal (p / 2)) P ≤
      lpNorm f (ENNReal.ofReal p) P * lpNorm g (ENNReal.ofReal p) P := by
  have _ := holderTriple_of_two_le hp
  have he := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal p) (r := ENNReal.ofReal (p / 2))
  exact (by rw [← toReal_eLpNorm]; rfl :
      lpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal (p / 2)) P =
        (eLpNorm (f • g) (ENNReal.ofReal (p / 2)) P).toReal).trans_le
    ((ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) he).trans_eq
      (by rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm]))

/-- Exact marginal squared $L^{p/2}$ norm identity `‖f^2‖_{p/2} = ‖f‖_p^2` for `p ≥ 2`. -/
theorem lpNorm_sq_eq_sq_lpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {p : ℝ} (hp : 2 ≤ p) (hf : MemLp f (ENNReal.ofReal p) P) :
    lpNorm (fun ω ↦ f ω ^ 2) (ENNReal.ofReal (p / 2)) P =
      (lpNorm f (ENNReal.ofReal p) P) ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  rw [show (fun ω ↦ f ω ^ 2) = f ^ 2 from rfl,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp2_pos).ne'
      ENNReal.ofReal_ne_top (hf.aestronglyMeasurable.pow 2),
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp2_pos.le, ENNReal.toReal_ofReal hp_pos.le]
  have hint : ∀ ω, ‖(f ^ 2) ω‖ ^ (p / 2) = ‖f ω‖ ^ p := fun ω ↦ by
    rw [Pi.pow_apply, norm_pow, ← Real.rpow_natCast ‖f ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  simp_rw [hint, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  congr 1; push_cast; ring

/-- Two-sided $\ell_\infty$-ball-complement projective weak dependence $\mathbf{WD}'(p)$. -/
def IsWeakDepBall {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞) (M : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ t, Measurable (X t)) ∧ (∀ t, MemLp (X t) p P) ∧ AntitoneOn φ (Set.Ici 0) ∧ φ 0 = 1 ∧
    ∀ t : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
      lpNorm (fun ω ↦ P[X t | ballComplSigma X t r] ω - ∫ ω', X t ω' ∂P) p P ≤ M * φ r
theorem isWeakDepBall_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞) (M : ℝ) (φ : ℝ → ℝ) :
    IsWeakDepBall X P p M φ ↔
      (∀ t, Measurable (X t)) ∧ (∀ t, MemLp (X t) p P) ∧ AntitoneOn φ (Set.Ici 0) ∧
        φ 0 = 1 ∧ ∀ t : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
          lpNorm (fun ω ↦ P[X t | ballComplSigma X t r] ω - ∫ ω', X t ω' ∂P) p P ≤ M * φ r :=
  Iff.rfl

section WeakDepBallAPI
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω}
  {p : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ}
/-- Sitewise measurability from `IsWeakDepBall`. -/
theorem IsWeakDepBall.measurable (h : IsWeakDepBall X P p M φ) : ∀ t, Measurable (X t) := h.1
/-- Sitewise `MemLp` membership from `IsWeakDepBall`. -/
theorem IsWeakDepBall.memLp (h : IsWeakDepBall X P p M φ) : ∀ t, MemLp (X t) p P := h.2.1
/-- Antitonicity of `φ` on `[0, ∞)` from `IsWeakDepBall`. -/
theorem IsWeakDepBall.phi_antitone (h : IsWeakDepBall X P p M φ) : AntitoneOn φ (Set.Ici 0) :=
  h.2.2.1
/-- Normalization `φ 0 = 1` from `IsWeakDepBall`. -/
theorem IsWeakDepBall.phi_zero (h : IsWeakDepBall X P p M φ) : φ 0 = 1 := h.2.2.2.1
/-- Ball-complement projective $L^p$ bound from `IsWeakDepBall`. -/
theorem IsWeakDepBall.condExp_sub_le (h : IsWeakDepBall X P p M φ) :
    ∀ t : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
      lpNorm (fun ω ↦ P[X t | ballComplSigma X t r] ω - ∫ ω', X t ω' ∂P) p P ≤ M * φ r :=
  h.2.2.2.2
/-- `IsWeakDepBall` implies one-sided orthant-complement weak dependence `IsWeakDep`. -/
theorem IsWeakDepBall.toIsWeakDep [IsProbabilityMeasure P] (hp : 1 ≤ p)
    (h : IsWeakDepBall X P p M φ) : IsWeakDep X P p M φ :=
  isWeakDep_of_ballCompl hp h.measurable h.memLp h.phi_antitone h.phi_zero h.condExp_sub_le
/-- The constant `M` in `IsWeakDepBall` is nonnegative. -/
theorem IsWeakDepBall.M_nonneg (h : IsWeakDepBall X P p M φ) : 0 ≤ M := by
  have h0 := h.condExp_sub_le 0 0 le_rfl; rw [h.phi_zero, mul_one] at h0
  exact lpNorm_nonneg.trans h0
/-- Marginal centered $L^p$ norm bound `‖X_t - 𝔼[X_t]‖_p ≤ M` from `IsWeakDepBall`. -/
theorem IsWeakDepBall.centered_lpNorm_le [NeZero d] [IsProbabilityMeasure P] (hp : 1 ≤ p)
    (h : IsWeakDepBall X P p M φ) (t : Fin d → ℤ) :
    lpNorm (fun ω ↦ X t ω - ∫ ω', X t ω' ∂P) p P ≤ M := (h.toIsWeakDep hp).centered_lpNorm_le hp t
end WeakDepBallAPI

/-- Generalized Hölder bound `‖X_k 𝔼[X_t | ℱ_{V_t^r}]‖_{p/2} ≤ M^2 φ(r)` under `IsWeakDepBall`. -/
theorem lpNorm_mul_condExp_lexBallCompl_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {p M : ℝ}
    (hp : 2 ≤ p) {φ : ℝ → ℝ} (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ)
    (h0 : ∀ u, ∫ ω, X u ω ∂P = 0) (k t : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    lpNorm (fun ω ↦ X k ω * P[X t | fieldSigma X (lexBallCompl t r)] ω)
        (ENNReal.ofReal (p / 2)) P ≤ M ^ 2 * φ r := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hk_norm : lpNorm (X k) (ENNReal.ofReal p) P ≤ M := by
    simpa only [h0 k, sub_zero] using hX.centered_lpNorm_le hp1 k
  have h1 := lpNorm_condExp_sub_integral_le_of_le (m₀ := mΩ)
    (fieldSigma_lexBallCompl_le_ballComplSigma X t r)
    (ballComplSigma_le hX.measurable t r) hp1 (hX.memLp t)
  have h2 := hX.condExp_sub_le t r hr; simp_rw [h0 t, sub_zero] at h1 h2
  exact (lpNorm_mul_le_mul_lpNorm hp (hX.memLp k) ((hX.memLp t).condExp hp1)).trans
    ((mul_le_mul hk_norm (h1.trans h2) lpNorm_nonneg hX.M_nonneg).trans_eq (by ring))

/-- Chebyshev ($\ell_\infty$) distance `sup_i |u_i - t_i|` on `Fin d → ℤ`. -/
def linfDist {d : ℕ} (u t : Fin d → ℤ) : ℕ := Finset.univ.sup fun i ↦ (u i - t i).natAbs
theorem linfDist_def {d : ℕ} (u t : Fin d → ℤ) :
    linfDist u t = Finset.univ.sup fun i ↦ (u i - t i).natAbs := (rfl)
@[simp] theorem linfDist_eq_zero_iff {d : ℕ} {u t : Fin d → ℤ} : linfDist u t = 0 ↔ u = t := by
  rw [linfDist_def, ← Nat.le_zero, Finset.sup_le_iff, funext_iff]
  simp only [Finset.mem_univ, forall_true_left, Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero]

/-- Dedecker's projective criterion coefficient $b_{t, \alpha}(X)$. -/
noncomputable def dedeckerCoeff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (α : ℝ≥0∞) (t : Fin d → ℤ) : ℝ :=
  lpNorm (fun ω ↦ X t ω ^ 2) α P + ∑' k : {u : Fin d → ℤ // lexLt u t},
    lpNorm (fun ω ↦ X k.1 ω * P[X t | fieldSigma X (lexBallCompl t (linfDist k.1 t : ℝ))] ω) α P
theorem dedeckerCoeff_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (α : ℝ≥0∞) (t : Fin d → ℤ) :
    dedeckerCoeff X P α t = lpNorm (fun ω ↦ X t ω ^ 2) α P +
      ∑' k : {u : Fin d → ℤ // lexLt u t}, lpNorm (fun ω ↦
        X k.1 ω * P[X t | fieldSigma X (lexBallCompl t (linfDist k.1 t : ℝ))] ω) α P := (rfl)

/-- For a strong martingale difference field and `p ≥ 2`, `b_{t, p/2}(X) = ‖X_t‖_p^2`. -/
theorem dedeckerCoeff_of_isStrongMartDiff {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {X : (Fin d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 2 ≤ p)
    (hsm : IsStrongMartDiff X P) (hX : ∀ u, Measurable (X u)) {t : Fin d → ℤ}
    (ht : MemLp (X t) (ENNReal.ofReal p) P) :
    dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t = (lpNorm (X t) (ENNReal.ofReal p) P) ^ 2 := by
  rw [dedeckerCoeff_def, lpNorm_sq_eq_sq_lpNorm hp ht]
  have hzero : ∀ k : {u : Fin d → ℤ // lexLt u t},
      lpNorm (fun ω ↦ X k.1 ω * P[X t | fieldSigma X (lexBallCompl t (linfDist k.1 t : ℝ))] ω)
        (ENNReal.ofReal (p / 2)) P = 0 := fun k ↦ by
    have hce := condExp_ae_zero_of_le
      ((fieldSigma_mono X fun u (hu : u ∈ lexBallCompl t (linfDist k.1 t : ℝ)) ↦
        (mem_lexBallCompl.mp hu).1).trans
        (lexPastSigma_def X t ▸ lexPastSigma_le_strongPastSigma X t)) (strongPastSigma_le hX _)
      ((isStrongMartDiff_def X P).mp hsm t _ ((strictLtCw_iff _ _).mpr fun i ↦ sub_one_lt (t i)))
    rw [lpNorm_congr_ae (g := (0 : Ω → ℝ)) (hce.mono fun ω hω ↦ by simp [hω]), lpNorm_zero]
  simp_rw [hzero, tsum_zero, add_zero]

/-- Closed $\ell_\infty$-box `{u | ∀ i, t_i - r ≤ u_i ≤ t_i + r}` in `Fin d → ℤ`. -/
def box {d : ℕ} (t : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (t i - r) (t i + r)
theorem box_def {d : ℕ} (t : Fin d → ℤ) (r : ℕ) :
    box t r = Fintype.piFinset fun i ↦ Finset.Icc (t i - r) (t i + r) := (rfl)
@[simp, grind =] theorem mem_box_iff {d : ℕ} {t u : Fin d → ℤ} {r : ℕ} :
    u ∈ box t r ↔ linfDist u t ≤ r := by
  simp only [box_def, Fintype.mem_piFinset, Finset.mem_Icc, linfDist_def, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]; exact forall_congr' fun _ ↦ by omega
private lemma card_box {d : ℕ} (t : Fin d → ℤ) (r : ℕ) : (box t r).card = (2 * r + 1) ^ d := by
  have hlen : ∀ i : Fin d, (t i + (r : ℤ) + 1 - (t i - (r : ℤ))).toNat = 2 * r + 1 :=
    fun _ ↦ by omega
  simp only [box_def, Fintype.card_piFinset, Int.card_Icc, hlen, Finset.prod_const,
    Finset.card_fin]

/-- Lexicographical $\ell_\infty$-shell `{u ∈ box t r | lexLt u t ∧ linfDist u t = r}`. -/
def lexShell {d : ℕ} (t : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (box t r).filter fun u ↦ lexLt u t ∧ linfDist u t = r
theorem lexShell_def {d : ℕ} (t : Fin d → ℤ) (r : ℕ) :
    lexShell t r = (box t r).filter fun u ↦ lexLt u t ∧ linfDist u t = r := (rfl)
@[simp, grind =] theorem mem_lexShell {d : ℕ} {t u : Fin d → ℤ} {r : ℕ} :
    u ∈ lexShell t r ↔ lexLt u t ∧ linfDist u t = r := by
  rw [lexShell_def, Finset.mem_filter, mem_box_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩

/-- Exact cardinality `((2 * r + 1) ^ d - (2 * r - 1) ^ d) / 2` of `lexShell t r` for `r ≥ 1`. -/
def lexShellCard (d r : ℕ) : ℕ := ((2 * r + 1) ^ d - (2 * r - 1) ^ d) / 2
theorem lexShellCard_def (d r : ℕ) :
    lexShellCard d r = ((2 * r + 1) ^ d - (2 * r - 1) ^ d) / 2 := (rfl)
/-- For `r ≥ 1`, `(lexShell t r).card = lexShellCard d r`. -/
theorem card_lexShell {d : ℕ} (t : Fin d → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (lexShell t r).card = lexShellCard d r := by
  classical
  let S : Finset (Fin d → ℤ) := box t r \ box t (r - 1)
  have hmemS : ∀ u, u ∈ S ↔ linfDist u t = r := fun u ↦ by
    rw [Finset.mem_sdiff, mem_box_iff, mem_box_iff]; omega
  have hS_card : S.card = (2 * r + 1) ^ d - (2 * r - 1) ^ d := by
    rw [Finset.card_sdiff_of_subset (fun u hu ↦ mem_box_iff.mpr ((mem_box_iff.mp hu).trans
      (by omega))), card_box, card_box, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
  have hshell_eq : lexShell t r = S.filter fun u ↦ lexLt u t := by
    ext u; simp only [mem_lexShell, Finset.mem_filter, hmemS, and_comm]
  let refl : (Fin d → ℤ) → Fin d → ℤ := fun u i ↦ 2 * t i - u i
  have hinv : ∀ u, refl (refl u) = u := fun u ↦ funext fun i ↦ by dsimp [refl]; omega
  have hdist : ∀ u, linfDist (refl u) t = linfDist u t := fun u ↦ by
    simp only [linfDist_def, refl]; congr 1; ext i; omega
  have hlex : ∀ u, lexLt u t ↔ lexLt t (refl u) := fun u ↦ by
    simp only [lexLt_def, refl]
    exact exists_congr fun i ↦ and_congr (forall₂_congr fun j _ ↦ by omega) (by omega)
  have hbij : (S.filter fun u ↦ lexLt u t).card = (S.filter fun u ↦ ¬ lexLt u t).card := by
    refine Finset.card_bij (fun u _ ↦ refl u) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ by rw [← hinv u₁, h, hinv u₂]) (fun v hv ↦ ?_)
    · obtain ⟨huS, hult⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(hmemS _).mpr ((hdist u).trans ((hmemS u).mp huS)),
        lexLt_asymm ((hlex u).mp hult)⟩
    · obtain ⟨hvS, hvnlt⟩ := Finset.mem_filter.mp hv
      have hv_ne : v ≠ t := fun h ↦ by
        have h0 := (hmemS v).mp hvS; rw [h, linfDist_eq_zero_iff.mpr rfl] at h0; omega
      exact ⟨refl v, Finset.mem_filter.mpr ⟨(hmemS _).mpr ((hdist v).trans ((hmemS v).mp hvS)),
        (hlex (refl v)).mpr (by
          rw [hinv]; exact ((lexLt_trichotomous v t).resolve_left hvnlt).resolve_left hv_ne)⟩,
        hinv v⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun u ↦ lexLt u t)
  rw [hshell_eq, lexShellCard_def]; omega
/-- In dimension `d = 1`, every shell `r ≥ 1` has cardinality `lexShellCard 1 r = 1`. -/
theorem lexShellCard_one {r : ℕ} (hr : 1 ≤ r) : lexShellCard 1 r = 1 := by
  rw [lexShellCard_def, pow_one, pow_one]; omega
/-- Polynomial upper bound `(lexShellCard d r : ℝ) ≤ d * (3 * r) ^ (d - 1)` for `r ≥ 1`. -/
theorem lexShellCard_le_mul_pow (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (lexShellCard d r : ℝ) ≤ (d : ℝ) * (3 * (r : ℝ)) ^ (d - 1) := by
  let a : ℝ := 2 * (r : ℝ) + 1; let b : ℝ := 2 * (r : ℝ) - 1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2le : (lexShellCard d r : ℝ) * 2 ≤ a ^ d - b ^ d := by
    have hnat : lexShellCard d r * 2 ≤ (2 * r + 1) ^ d - (2 * r - 1) ^ d :=
      Nat.div_mul_le_self _ 2
    have hcast : (((2 * r + 1) ^ d - (2 * r - 1) ^ d : ℕ) : ℝ) = a ^ d - b ^ d := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) d), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
    exact (by exact_mod_cast hnat : (lexShellCard d r : ℝ) * 2 ≤ _).trans_eq hcast
  have hgeom : a ^ d - b ^ d ≤ (d : ℝ) * (3 * (r : ℝ)) ^ (d - 1) * 2 := by
    rw [← geom_sum₂_mul a b d, show a - b = 2 by dsimp [a, b]; ring]
    refine mul_le_mul_of_nonneg_right ((Finset.sum_le_card_nsmul (Finset.range d) _
      ((3 * (r : ℝ)) ^ (d - 1)) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul])) (by norm_num)
    have hi_lt : i < d := Finset.mem_range.mp hi
    have ha3 : a ≤ 3 * (r : ℝ) := by dsimp [a]; linarith
    have hb3 : b ≤ 3 * (r : ℝ) := by dsimp [b]; linarith
    exact (mul_le_mul (pow_le_pow_left₀ (by dsimp [a]; linarith) ha3 i)
      (pow_le_pow_left₀ (by dsimp [b]; linarith) hb3 (d - 1 - i))
      (pow_nonneg (by dsimp [b]; linarith) _) (pow_nonneg (by linarith) _)).trans_eq
      (by rw [← pow_add, show i + (d - 1 - i) = d - 1 by omega])
  linarith

private lemma summable_and_tsum_lexShellCard_le (d : ℕ) {φ : ℝ → ℝ}
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r) :
    Summable (fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (lexShellCard d r : ℝ) * φ r) ∧
      (∑' r : ℕ, if r = 0 then (0 : ℝ) else (lexShellCard d r : ℝ) * φ r) ≤ (d : ℝ) *
        (3 : ℝ) ^ (d - 1) * ∑' r : ℕ, if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r := by
  let g : ℕ → ℝ := fun r ↦ if r = 0 then 0 else (lexShellCard d r : ℝ) * φ r
  let G : ℕ → ℝ := fun r ↦
    ((d : ℝ) * (3 : ℝ) ^ (d - 1)) * (if r = 0 then 0 else (r : ℝ) ^ (d - 1) * φ r)
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ by
    dsimp [g]; split_ifs with hr
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hφ_nn r (Nat.pos_of_ne_zero hr))
  have hg_le : ∀ r, g r ≤ G r := fun r ↦ by
    dsimp [g, G]; split_ifs with hr
    · exact (mul_zero _).symm.le
    · have hr1 := Nat.pos_of_ne_zero hr
      refine (mul_le_mul_of_nonneg_right (lexShellCard_le_mul_pow d hr1)
        (hφ_nn r hr1)).trans_eq ?_; rw [mul_pow]; ring
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le (hsum.mul_left _)
  exact ⟨hg_sum, (hg_sum.tsum_le_tsum hg_le (hsum.mul_left _)).trans_eq tsum_mul_left⟩

section DedeckerBounds
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {X : (Fin d → ℤ) → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {p M : ℝ} {φ : ℝ → ℝ}
/-- Exact shell-cardinality bound on Dedecker's projective coefficient `dedeckerCoeff`. -/
theorem dedeckerCoeff_le_of_isWeakDepBall [NeZero d] (hp : 2 ≤ p)
    (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r)
    (t : Fin d → ℤ) : dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t ≤
      M ^ 2 * (1 + ∑' r : ℕ, if r = 0 then 0 else (lexShellCard d r : ℝ) * φ r) := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hdiag : lpNorm (fun ω ↦ X t ω ^ 2) (ENNReal.ofReal (p / 2)) P ≤ M ^ 2 := by
    rw [lpNorm_sq_eq_sq_lpNorm hp (hX.memLp t)]
    exact pow_le_pow_left₀ lpNorm_nonneg
      (by simpa only [h0 t, sub_zero] using hX.centered_lpNorm_le hp1 t) 2
  let g : ℕ → ℝ := fun r ↦ if r = 0 then 0 else (lexShellCard d r : ℝ) * φ r
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ by
    dsimp [g]; split_ifs with hr
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hφ_nn r (Nat.pos_of_ne_zero hr))
  have hg_sum : Summable g := (summable_and_tsum_lexShellCard_le d hφ_nn hsum).1
  let term : (Fin d → ℤ) → ℝ := fun u ↦
    lpNorm (fun ω ↦ X u ω * P[X t | fieldSigma X (lexBallCompl t (linfDist u t : ℝ))] ω)
      (ENNReal.ofReal (p / 2)) P
  have htsum : (∑' k : {u : Fin d → ℤ // lexLt u t}, term k.1) ≤ M ^ 2 * ∑' r : ℕ, g r := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ lpNorm_nonneg) fun s ↦ ?_
    let s' : Finset (Fin d → ℤ) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let R : Finset ℕ := s'.image fun u ↦ linfDist u t
    rw [show (∑ k ∈ s, term k.1) = ∑ u ∈ s', term u from
      (Finset.sum_map s ⟨Subtype.val, Subtype.val_injective⟩ term).symm,
      ← Finset.sum_fiberwise_of_maps_to (t := R) (g := fun u ↦ linfDist u t)
        (fun u hu ↦ Finset.mem_image_of_mem _ hu)]
    refine (Finset.sum_le_sum fun r hrR ↦ ?_).trans ((Finset.mul_sum R g (M ^ 2)).symm.trans_le
      (mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum R fun r _ ↦ hg_nn r) (sq_nonneg M)))
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hrR
    obtain ⟨⟨u₀, hlex₀⟩, _, rfl⟩ := Finset.mem_map.mp hu₀
    have hr0 : linfDist u₀ t ≠ 0 := fun h ↦ lexLt_irrefl t (linfDist_eq_zero_iff.mp h ▸ hlex₀)
    have hr1 : 1 ≤ linfDist u₀ t := Nat.pos_of_ne_zero hr0
    have hsub : s'.filter (fun u ↦ linfDist u t = linfDist u₀ t) ⊆
        lexShell t (linfDist u₀ t) := fun u hu ↦ by
      obtain ⟨hus', hdist⟩ := Finset.mem_filter.mp hu
      obtain ⟨⟨u, hlex⟩, _, rfl⟩ := Finset.mem_map.mp hus'
      exact mem_lexShell.mpr ⟨hlex, hdist⟩
    refine ((Finset.sum_le_sum fun u hu ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        mul_nonneg (sq_nonneg M) (hφ_nn _ hr1))).trans_eq ?_
    · rw [← (Finset.mem_filter.mp hu).2]
      exact lpNorm_mul_condExp_lexBallCompl_le hp hX h0 u t (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, nsmul_eq_mul, card_lexShell t hr1]
      dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]; ring
  rw [dedeckerCoeff_def]; exact (add_le_add hdiag htsum).trans_eq (by ring)
/-- Polynomial-shell bound on `dedeckerCoeff` under `IsWeakDepBall`. -/
theorem dedeckerCoeff_le_rpow_of_isWeakDepBall [NeZero d] (hp : 2 ≤ p)
    (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r)
    (t : Fin d → ℤ) : dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t ≤
      M ^ 2 * (1 + (d : ℝ) * (3 : ℝ) ^ (d - 1) *
        ∑' r : ℕ, if r = 0 then 0 else (r : ℝ) ^ (d - 1) * φ r) :=
  (dedeckerCoeff_le_of_isWeakDepBall hp hX h0 hφ_nn hsum t).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (summable_and_tsum_lexShellCard_le d hφ_nn hsum).2) (sq_nonneg M))
private lemma sqrt_two_mul_sum_rectOne_le {C : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M)
    {b : (Fin d → ℤ) → ℝ} (hb : ∀ t ∈ rectOne (fun _ ↦ n), b t ≤ M ^ 2 * C) :
    Real.sqrt (2 * p * ∑ t ∈ rectOne (fun _ : Fin d ↦ n), b t) ≤
      M * Real.sqrt (2 * p * ((n : ℝ) ^ d * C)) := by
  have hsum : ∑ t ∈ rectOne (fun _ ↦ n), b t ≤ (n : ℝ) ^ d * (M ^ 2 * C) :=
    (Finset.sum_le_sum hb).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul, card_rectOne,
      Finset.prod_const, Finset.card_fin, Nat.cast_pow])
  have hmul : 2 * p * ∑ t ∈ rectOne (fun _ : Fin d ↦ n), b t ≤
      M ^ 2 * (2 * p * ((n : ℝ) ^ d * C)) :=
    (mul_le_mul_of_nonneg_left hsum (by linarith)).trans_eq (by ring)
  exact (Real.sqrt_le_sqrt hmul).trans_eq (by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM])
/-- Cube right-hand-side bound for Dedecker's projective inequality with `lexShellCard d r`. -/
theorem sqrt_sum_dedeckerCoeff_le [NeZero d] (hp : 2 ≤ p)
    (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r) :
    Real.sqrt (2 * p * ∑ t ∈ rectOne (fun _ : Fin d ↦ n),
        dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t) ≤
      M * Real.sqrt (2 * p * ((n : ℝ) ^ d *
        (1 + ∑' r : ℕ, if r = 0 then 0 else (lexShellCard d r : ℝ) * φ r))) :=
  sqrt_two_mul_sum_rectOne_le (by linarith) hX.M_nonneg
    fun t _ ↦ dedeckerCoeff_le_of_isWeakDepBall hp hX h0 hφ_nn hsum t
/-- Cube right-hand-side bound with polynomial shell bound `d * 3 ^ (d - 1) * r ^ (d - 1)`. -/
theorem sqrt_sum_dedeckerCoeff_le_rpow [NeZero d] (hp : 2 ≤ p)
    (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (d - 1) * φ r) :
    Real.sqrt (2 * p * ∑ t ∈ rectOne (fun _ : Fin d ↦ n),
        dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t) ≤
      M * Real.sqrt (2 * p * ((n : ℝ) ^ d * (1 + (d : ℝ) * (3 : ℝ) ^ (d - 1) *
        ∑' r : ℕ, if r = 0 then 0 else (r : ℝ) ^ (d - 1) * φ r))) :=
  sqrt_two_mul_sum_rectOne_le (by linarith) hX.M_nonneg
    fun t _ ↦ dedeckerCoeff_le_rpow_of_isWeakDepBall hp hX h0 hφ_nn hsum t
end DedeckerBounds

/-- One-dimensional (`d = 1`) specialization of `sqrt_sum_dedeckerCoeff_le`. -/
theorem sqrt_sum_dedeckerCoeff_le_dim_one {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {X : (Fin 1 → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {p M : ℝ} (hp : 2 ≤ p)
    {φ : ℝ → ℝ} (hX : IsWeakDepBall X P (ENNReal.ofReal p) M φ) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0)
    (hφ_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ φ r)
    (hsum : Summable fun r : ℕ ↦ if r = 0 then (0 : ℝ) else φ r) :
    Real.sqrt (2 * p * ∑ t ∈ rectOne (fun _ : Fin 1 ↦ n),
        dedeckerCoeff X P (ENNReal.ofReal (p / 2)) t) ≤
      M * Real.sqrt (2 * p * ((n : ℝ) * (1 + ∑' r : ℕ, if r = 0 then 0 else φ r))) := by
  simpa only [Nat.sub_self, pow_zero, pow_one, one_mul, Nat.cast_one, mul_one] using
    sqrt_sum_dedeckerCoeff_le_rpow (n := n) hp hX h0 hφ_nn
      (by simpa only [Nat.sub_self, pow_zero, one_mul] using hsum)

end ProjectiveCriterion

end Papers.arxiv_2306_16403
