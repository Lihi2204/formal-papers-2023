module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11119.Basic
public import Papers.arxiv_2306_11119.HeisenbergRegular

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Quadratic Weyl Sum and Explicit $C^2$ Regular Window $\chi^{(N)}$

This module formalizes Section 5.2 of Cellarosi and Osman's paper *Bounds for Smooth Theta Sums
with Rational Parameters* (`arXiv:2306.11119`):

- The unweighted (sharp) 1D quadratic Weyl sum `sharpThetaSum N x α β`.
- An explicit quintic Hermite $C^2$ compactly supported window `smoothWindow N` supported on
  `[0, 1 + 1/N]` and equal to `1` on `[1/N, 1]`, realizing `sharpThetaSum` via `thetaSum` and
  `thetaMod` (`\eqref{eq:S_N-and-Theta}`).
- Uniform $L^\infty$, $L^1$, and oscillatory-integral bounds via integration by parts yielding
  order-1 (`O(1)`) and order-2 (`O(N)`) weighted decay of `phiTransform φ (smoothWindow N)`,
  and by interpolation `IsRegularCutoff η (smoothWindow N)` with
  `kappaNorm η (smoothWindow N) ≤ C * N ^ (η - 1)` uniformly for `N ≥ 1` and `η ∈ (1, 2]`
  (`\eqref{kappa_eta_chi_N}`).

## Main declarations

- `sharpThetaSum`, `sharpThetaSum_def`, `sharpThetaSum_eq_sum_nat`.
- `hermite5`, `smoothWindowReal`, `smoothWindow`, `smoothWindow_def`,
  `smoothWindow_support`, `smoothWindow_eq_one`, `continuous_smoothWindow`.
- `thetaSum_smoothWindow_eq_sharpThetaSum`, `thetaMod_smoothWindow_eq_sharpThetaSum`.
- `exists_phiTransform_smoothWindow_order1_bound`,
  `exists_phiTransform_smoothWindow_order2_bound`.
- `isRegularCutoff_smoothWindow`, `exists_kappaNorm_smoothWindow_bound`.

## Source correspondence

- `theta-function-bounds.tex`: Section 5.2 (lines 103–114),
  `\eqref{eq:S_N-and-Theta}` and `\eqref{kappa_eta_chi_N}`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Internal 1D Euclidean and Interval-Integral Bridges -/

private noncomputable def equiv1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma equiv1D_apply_zero (t : ℝ) : equiv1D t 0 = t := rfl

private lemma measurePreserving_equiv1D : MeasurePreserving equiv1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integral_euclidean1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ v : EuclideanSpace ℝ (Fin 1), g v = ∫ t : ℝ, g (equiv1D t) :=
  (measurePreserving_equiv1D.integral_comp equiv1D.measurableEmbedding g).symm

private lemma norm_sq_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : inner ℝ u v = u 0 * v 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private lemma hasDerivAt_eChar_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ eChar (f x))
      (2 * Real.pi * Complex.I * (f' : ℂ) * eChar (f t)) t := by
  have h1 := (hf.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  simpa only [eChar_def, mul_comm (Complex.exp _)] using h1

private lemma continuous_eChar_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ eChar (f x)) := by
  have heq : (fun x ↦ eChar (f x)) =
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (f x : ℂ)) := funext fun x ↦ eChar_def (f x)
  rw [heq]; fun_prop

private lemma integral_eq_of_support_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c d : ℝ} (hc : Continuous f)
    (hsupp : ∀ x, x ≤ c ∨ d ≤ x → f x = 0) (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ x in a..b, f x = ∫ x in c..d, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a c) (hc.intervalIntegrable c b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable c d) (hc.intervalIntegrable d b)]
  have h1 : ∫ x in a..c, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun x hx ↦
        hsupp x (Or.inl (by rw [Set.uIcc_of_le hac] at hx; exact hx.2)),
      intervalIntegral.integral_zero]
  have h2 : ∫ x in d..b, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun x hx ↦
        hsupp x (Or.inr (by rw [Set.uIcc_of_le hdb] at hx; exact hx.1)),
      intervalIntegral.integral_zero]
  rw [h1, h2, zero_add, add_zero]

private lemma integral_nonneg_le_of_support_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hsupp : ∀ x, x ≤ c ∨ d ≤ x → f x = 0) :
    ∫ x in a..b, f x ≤ ∫ x in c..d, f x := by
  set m := min a c
  set M := max b d
  have hma : m ≤ a := min_le_left _ _
  have hbM : b ≤ M := le_max_left _ _
  have heq : ∫ x in m..M, f x = ∫ x in c..d, f x :=
    integral_eq_of_support_Icc hc hsupp (min_le_right _ _) (le_max_right _ _)
  rw [← heq, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable m a) (hc.intervalIntegrable a M),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a b) (hc.intervalIntegrable b M)]
  have h1 : 0 ≤ ∫ x in m..a, f x := intervalIntegral.integral_nonneg hma fun x _ ↦ h0 x
  have h2 : 0 ≤ ∫ x in b..M, f x := intervalIntegral.integral_nonneg hbM fun x _ ↦ h0 x
  linarith

/-! ### Section 1: Sharp Quadratic Weyl Sum -/

/-- The sharp (unweighted) 1D quadratic Weyl sum
`S_N(x; α, β) = ∑_{n=1}^N e(((1/2) n² + β n) x + α n)`. -/
noncomputable def sharpThetaSum (N : ℕ) (x α β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    eChar (((1 / 2) * (n : ℝ) ^ 2 + β * (n : ℝ)) * x + α * (n : ℝ))

/-- Unfolding identity for `sharpThetaSum`. -/
theorem sharpThetaSum_def (N : ℕ) (x α β : ℝ) :
    sharpThetaSum N x α β =
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        eChar (((1 / 2) * (n : ℝ) ^ 2 + β * (n : ℝ)) * x + α * (n : ℝ)) := rfl

/-- Equivalent expression of `sharpThetaSum` indexed over `ℕ`. -/
theorem sharpThetaSum_eq_sum_nat (N : ℕ) (x α β : ℝ) :
    sharpThetaSum N x α β =
      ∑ n ∈ Finset.Icc 1 N,
        eChar (((1 / 2) * (n : ℝ) ^ 2 + β * (n : ℝ)) * x + α * (n : ℝ)) := by
  rw [sharpThetaSum_def]
  refine (Finset.sum_nbij' (fun n : ℕ ↦ (n : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_).symm
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro n _; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro n _; simp

/-! ### Section 2: Quintic Hermite Ramp and Compactly Supported $C^2$ Window -/

/-- The quintic Hermite transition polynomial `10 t³ - 15 t⁴ + 6 t⁵` on `[0, 1]`. -/
def hermite5 (t : ℝ) : ℝ :=
  10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

private def hermite5Deriv (t : ℝ) : ℝ := 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4
private def hermite5Deriv2 (t : ℝ) : ℝ := 60 * t - 180 * t ^ 2 + 120 * t ^ 3

private lemma hermite5_zero : hermite5 0 = 0 := by norm_num [hermite5]
private lemma hermite5_one : hermite5 1 = 1 := by norm_num [hermite5]
private lemma hermite5Deriv_zero : hermite5Deriv 0 = 0 := by norm_num [hermite5Deriv]
private lemma hermite5Deriv_one : hermite5Deriv 1 = 0 := by norm_num [hermite5Deriv]
private lemma hermite5Deriv2_zero : hermite5Deriv2 0 = 0 := by norm_num [hermite5Deriv2]
private lemma hermite5Deriv2_one : hermite5Deriv2 1 = 0 := by norm_num [hermite5Deriv2]
private lemma hermite5_one_sub (t : ℝ) : hermite5 (1 - t) = 1 - hermite5 t := by
  unfold hermite5; ring

private lemma hermite5_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ hermite5 t ∧ hermite5 t ≤ 1 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr h1
  have hge : hermite5 t = t ^ 3 * (1 + 3 * (1 - t) + 6 * (1 - t) ^ 2) := by
    unfold hermite5; ring
  have hle : 1 - hermite5 t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by
    unfold hermite5; ring
  exact ⟨by rw [hge]; positivity, by linarith [show 0 ≤ 1 - hermite5 t by rw [hle]; positivity]⟩

private lemma abs_hermite5Deriv_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |hermite5Deriv t| ≤ 2 := by
  have hfact : hermite5Deriv t = 30 * (t * (1 - t)) ^ 2 := by unfold hermite5Deriv; ring
  rw [hfact, abs_of_nonneg (by positivity)]
  have hprod : 0 ≤ t * (1 - t) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith

private lemma abs_hermite5Deriv2_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |hermite5Deriv2 t| ≤ 6 := by
  set u := 1 - 2 * t
  have hu : u ^ 2 ≤ 1 := by nlinarith
  have hfact : hermite5Deriv2 t = 15 * (u * (1 - u ^ 2)) := by
    unfold hermite5Deriv2; simp only [u]; ring
  have hsq_id : 27 * (u * (1 - u ^ 2)) ^ 2 = 4 - (3 * u ^ 2 - 1) ^ 2 * (4 - 3 * u ^ 2) := by ring
  have hterm : 0 ≤ (3 * u ^ 2 - 1) ^ 2 * (4 - 3 * u ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  exact abs_le_of_sq_le_sq (by rw [hfact]; nlinarith) (by norm_num)

private lemma hasDerivAt_hermite5 (t : ℝ) : HasDerivAt hermite5 (hermite5Deriv t) t := by
  unfold hermite5 hermite5Deriv
  convert (((hasDerivAt_pow 3 t).const_mul 10).sub
    ((hasDerivAt_pow 4 t).const_mul 15)).add ((hasDerivAt_pow 5 t).const_mul 6) using 1
  ring

private lemma hasDerivAt_hermite5Deriv (t : ℝ) :
    HasDerivAt hermite5Deriv (hermite5Deriv2 t) t := by
  unfold hermite5Deriv hermite5Deriv2
  convert (((hasDerivAt_pow 2 t).const_mul 30).sub
    ((hasDerivAt_pow 3 t).const_mul 60)).add ((hasDerivAt_pow 4 t).const_mul 30) using 1
  ring

private lemma continuous_piecewise_unit {q : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hq : Continuous q) (h0 : q 0 = c₀) (h1 : q 1 = c₁) :
    Continuous (fun t : ℝ ↦ if t ≤ 0 then c₀ else if t ≤ 1 then q t else c₁) := by
  have h1c : Continuous (fun t : ℝ ↦ if t ≤ 1 then q t else c₁) :=
    Continuous.if_le hq continuous_const continuous_id continuous_const fun t ht ↦ by rw [ht, h1]
  exact Continuous.if_le continuous_const h1c continuous_id continuous_const fun t ht ↦ by
    rw [ht]; simp [h0]

private lemma hasDerivAt_piecewise_unit {q q' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hq : ∀ t, HasDerivAt q (q' t) t) (h0 : q 0 = c₀) (h1 : q 1 = c₁)
    (h0' : q' 0 = 0) (h1' : q' 1 = 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ if x ≤ 0 then c₀ else if x ≤ 1 then q x else c₁)
      (if t ≤ 0 then 0 else if t ≤ 1 then q' t else 0) t := by
  set f : ℝ → ℝ := fun x ↦ if x ≤ 0 then c₀ else if x ≤ 1 then q x else c₁
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · simp only [ht0.le, ↓reduceIte]
    refine (hasDerivAt_const t c₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with x hx; simp [f, le_of_lt hx]
  · simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) c₀).congr
        (fun x hx ↦ by simp [f, show x ≤ 0 from hx]) (by simp [f])
    have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
      have hq0 : HasDerivWithinAt q (q' 0) (Ici 0) 0 := (hq 0).hasDerivWithinAt
      rw [h0'] at hq0
      refine hq0.congr_of_eventuallyEq ?_ (by simp [f, h0])
      filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with x hx
      by_cases hx0 : x ≤ 0
      · simp [f, le_antisymm hx0 hx.1, h0]
      · simp [f, hx0, hx.2]
    have hu := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · simp only [not_le.mpr ht0, ht1.le, ↓reduceIte]
      refine (hq t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx; simp [f, not_le.mpr hx.1, hx.2.le]
    · simp only [not_le.mpr zero_lt_one, le_rfl, ↓reduceIte, h1']
      have hL : HasDerivWithinAt f 0 (Iic 1) 1 := by
        have hq1 : HasDerivWithinAt q (q' 1) (Iic 1) 1 := (hq 1).hasDerivWithinAt
        rw [h1'] at hq1
        refine hq1.congr_of_eventuallyEq ?_ (by simp [f, h1])
        filter_upwards [Icc_mem_nhdsLE (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
        simp [f, show ¬ x ≤ 0 by linarith [hx.1], hx.2]
      have hR : HasDerivWithinAt f 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const 1 (Ici 1) c₁).congr (fun x hx ↦ ?_) (by simp [f, h1])
        have hx1 : (1 : ℝ) ≤ x := hx
        by_cases hxe : x ≤ 1
        · simp [f, le_antisymm hxe hx1, h1]
        · simp [f, show ¬ x ≤ 0 by linarith, hxe]
      have hu := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · simp only [not_le.mpr ht0, not_le.mpr ht1, ↓reduceIte]
      refine (hasDerivAt_const t c₁).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with x hx
      have hx1 : (1 : ℝ) < x := hx
      simp [f, show ¬ x ≤ 0 by linarith, not_le.mpr hx1]

private noncomputable def unitRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then hermite5 t else 1

private noncomputable def unitRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then hermite5Deriv t else 0

private noncomputable def unitRampDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then hermite5Deriv2 t else 0

private lemma continuous_unitRamp : Continuous unitRamp :=
  continuous_piecewise_unit (by unfold hermite5; fun_prop) hermite5_zero hermite5_one

private lemma continuous_unitRampDeriv : Continuous unitRampDeriv :=
  continuous_piecewise_unit (by unfold hermite5Deriv; fun_prop)
    hermite5Deriv_zero hermite5Deriv_one

private lemma continuous_unitRampDeriv2 : Continuous unitRampDeriv2 :=
  continuous_piecewise_unit (by unfold hermite5Deriv2; fun_prop)
    hermite5Deriv2_zero hermite5Deriv2_one

private lemma hasDerivAt_unitRamp (t : ℝ) : HasDerivAt unitRamp (unitRampDeriv t) t :=
  hasDerivAt_piecewise_unit hasDerivAt_hermite5 hermite5_zero hermite5_one
    hermite5Deriv_zero hermite5Deriv_one t

private lemma hasDerivAt_unitRampDeriv (t : ℝ) :
    HasDerivAt unitRampDeriv (unitRampDeriv2 t) t :=
  hasDerivAt_piecewise_unit hasDerivAt_hermite5Deriv hermite5Deriv_zero hermite5Deriv_one
    hermite5Deriv2_zero hermite5Deriv2_one t

private lemma unitRamp_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) : unitRamp t = 1 := by
  unfold unitRamp
  split_ifs with h0 h1
  · linarith
  · rw [le_antisymm h1 ht, hermite5_one]
  · rfl

private lemma unitRampDeriv_eq_zero_of_not_mem {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    unitRampDeriv t = 0 := by
  unfold unitRampDeriv
  split_ifs with h0 h1
  · rfl
  · rcases ht with h | h
    · exact absurd h h0
    · rw [le_antisymm h1 h, hermite5Deriv_one]
  · rfl

private lemma unitRampDeriv2_eq_zero_of_not_mem {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    unitRampDeriv2 t = 0 := by
  unfold unitRampDeriv2
  split_ifs with h0 h1
  · rfl
  · rcases ht with h | h
    · exact absurd h h0
    · rw [le_antisymm h1 h, hermite5Deriv2_one]
  · rfl

private lemma abs_unitRampDeriv_le (t : ℝ) : |unitRampDeriv t| ≤ 2 := by
  unfold unitRampDeriv
  split_ifs with h0 h1
  · norm_num
  · exact abs_hermite5Deriv_le (le_of_not_ge h0) h1
  · norm_num

private lemma abs_unitRampDeriv2_le (t : ℝ) : |unitRampDeriv2 t| ≤ 6 := by
  unfold unitRampDeriv2
  split_ifs with h0 h1
  · norm_num
  · exact abs_hermite5Deriv2_le (le_of_not_ge h0) h1
  · norm_num

/-- Real-valued $C^2$ compactly supported window `χ^{(N)}` on `ℝ`, supported in `[0, 1 + 1/N]`
and identically equal to `1` on `[1/N, 1]` for `N ≥ 1`. -/
noncomputable def smoothWindowReal (N : ℕ) (v : ℝ) : ℝ :=
  if N = 0 then 0
  else if v ≤ 0 then 0
  else if v ≤ (N : ℝ)⁻¹ then hermite5 ((N : ℝ) * v)
  else if v ≤ 1 then 1
  else if v ≤ 1 + (N : ℝ)⁻¹ then hermite5 ((N : ℝ) * (1 + (N : ℝ)⁻¹ - v))
  else 0

private lemma smoothWindowReal_eq_sub_unitRamp {N : ℕ} (hN : 0 < N) (v : ℝ) :
    smoothWindowReal N v = unitRamp ((N : ℝ) * v) - unitRamp ((N : ℝ) * (v - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  unfold smoothWindowReal
  simp only [hN.ne', ↓reduceIte]
  split_ifs with hv0 hvN hv1 hv1N <;> unfold unitRamp
  · simp [mul_nonpos_of_nonneg_of_nonpos hNpos.le hv0,
      mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith : v - 1 ≤ 0)]
  · simp [not_le.mpr (mul_pos hNpos (lt_of_not_ge hv0)), show (N : ℝ) * v ≤ 1 by nlinarith,
      mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith : v - 1 ≤ 0)]
  · simp [not_le.mpr (mul_pos hNpos (lt_of_not_ge hv0)),
      not_le.mpr (show 1 < (N : ℝ) * v by nlinarith [lt_of_not_ge hvN]),
      mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith : v - 1 ≤ 0)]
  · simp only [not_le.mpr (mul_pos hNpos (lt_of_not_ge hv0)),
      not_le.mpr (show 1 < (N : ℝ) * v by nlinarith [lt_of_not_ge hvN]),
      not_le.mpr (mul_pos hNpos (sub_pos.mpr (lt_of_not_ge hv1))),
      show (N : ℝ) * (v - 1) ≤ 1 by nlinarith, ↓reduceIte]
    rw [show (N : ℝ) * (1 + (N : ℝ)⁻¹ - v) = 1 - (N : ℝ) * (v - 1) by
      field_simp [hNpos.ne']; ring, hermite5_one_sub]
  · simp [not_le.mpr (mul_pos hNpos (lt_of_not_ge hv0)),
      not_le.mpr (show 1 < (N : ℝ) * v by nlinarith [lt_of_not_ge hvN]),
      not_le.mpr (mul_pos hNpos (sub_pos.mpr (lt_of_not_ge hv1))),
      not_le.mpr (show 1 < (N : ℝ) * (v - 1) by nlinarith [lt_of_not_ge hv1N])]

/-- The explicit $C^2$ compactly supported quintic-Hermite window `χ^{(N)} : ℝ¹ → ℂ`, equal to `1`
on `[1/N, 1]` and vanishing outside `(0, 1 + 1/N)`. -/
noncomputable def smoothWindow (N : ℕ) (w : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (smoothWindowReal N (w 0) : ℂ)

/-- Unfolding identity for `smoothWindow`. -/
theorem smoothWindow_def (N : ℕ) (w : EuclideanSpace ℝ (Fin 1)) :
    smoothWindow N w = (smoothWindowReal N (w 0) : ℂ) := rfl

private lemma smoothWindowReal_eq_zero_of_support {N : ℕ} (hN : 0 < N) {v : ℝ}
    (hv : v ≤ 0 ∨ 1 + (N : ℝ)⁻¹ ≤ v) : smoothWindowReal N v = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  rw [smoothWindowReal_eq_sub_unitRamp hN]
  rcases hv with h0 | hge
  · have ha : (N : ℝ) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNpos.le h0
    have hb : (N : ℝ) * (v - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith)
    unfold unitRamp; simp [ha, hb]
  · rw [unitRamp_eq_one_of_ge (by nlinarith [inv_pos.mpr hNpos]),
      unitRamp_eq_one_of_ge (by nlinarith), sub_self]

private lemma smoothWindowReal_eq_one {N : ℕ} (hN : 0 < N) {v : ℝ}
    (hlo : (N : ℝ)⁻¹ ≤ v) (hhi : v ≤ 1) : smoothWindowReal N v = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  rw [smoothWindowReal_eq_sub_unitRamp hN, unitRamp_eq_one_of_ge (by nlinarith)]
  have hb : (N : ℝ) * (v - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith)
  unfold unitRamp; simp [hb]

/-- `smoothWindow N` vanishes outside `(0, 1 + 1/N)`. -/
theorem smoothWindow_support {N : ℕ} (hN : 0 < N) (w : EuclideanSpace ℝ (Fin 1))
    (hw : w 0 ≤ 0 ∨ 1 + (N : ℝ)⁻¹ ≤ w 0) : smoothWindow N w = 0 := by
  rw [smoothWindow_def, smoothWindowReal_eq_zero_of_support hN hw, Complex.ofReal_zero]

/-- `smoothWindow N` equals `1` on `[1/N, 1]`. -/
theorem smoothWindow_eq_one {N : ℕ} (hN : 0 < N) (w : EuclideanSpace ℝ (Fin 1))
    (hlo : (N : ℝ)⁻¹ ≤ w 0) (hhi : w 0 ≤ 1) : smoothWindow N w = 1 := by
  rw [smoothWindow_def, smoothWindowReal_eq_one hN hlo hhi, Complex.ofReal_one]

/-- `smoothWindowReal N` is continuous on `ℝ`. -/
theorem continuous_smoothWindowReal (N : ℕ) : Continuous (smoothWindowReal N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : smoothWindowReal 0 = fun _ ↦ 0 := funext fun v ↦ by simp [smoothWindowReal]
    rw [this]; exact continuous_const
  · rw [show smoothWindowReal N =
        fun v ↦ unitRamp ((N : ℝ) * v) - unitRamp ((N : ℝ) * (v - 1)) from
      funext (smoothWindowReal_eq_sub_unitRamp hN)]
    exact (continuous_unitRamp.comp (continuous_const.mul continuous_id)).sub
      (continuous_unitRamp.comp (continuous_const.mul (continuous_id.sub continuous_const)))

/-- `smoothWindow N` is continuous on `ℝ¹`. -/
theorem continuous_smoothWindow (N : ℕ) : Continuous (smoothWindow N) :=
  Complex.continuous_ofReal.comp
    ((continuous_smoothWindowReal N).comp (PiLp.continuous_apply 2 _ 0))

/-- The smooth theta sum with window `smoothWindow N` coincides with the sharp Weyl sum
`sharpThetaSum N`. -/
theorem thetaSum_smoothWindow_eq_sharpThetaSum {N : ℕ} (hN : 0 < N) (x α β : ℝ) :
    thetaSum (smoothWindow N) N x (WithLp.toLp 2 ![α]) (WithLp.toLp 2 ![β]) =
      sharpThetaSum N x α β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [thetaSum_def, sharpThetaSum_def]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.Icc (1 : ℤ) (N : ℤ))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
    have hcoord : ((N : ℝ)⁻¹ • intVec (e n)) 0 = (N : ℝ)⁻¹ * (n : ℝ) := by simp [e]
    have hlo : (N : ℝ)⁻¹ ≤ ((N : ℝ)⁻¹ • intVec (e n)) 0 := by
      rw [hcoord]; exact le_mul_of_one_le_right (inv_nonneg.mpr hNpos.le) hn1
    have hhi : ((N : ℝ)⁻¹ • intVec (e n)) 0 ≤ 1 := by
      rw [hcoord]; nlinarith [inv_mul_cancel₀ hNpos.ne', inv_nonneg.mpr hNpos.le]
    rw [smoothWindow_eq_one hN _ hlo hhi, one_mul]
    congr 1; rw [norm_sq_fin1, inner_fin1, inner_fin1]; simp [e]
  · intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hcoord : ((N : ℝ)⁻¹ • intVec (e n)) 0 = (N : ℝ)⁻¹ * (n : ℝ) := by simp [e]
    have hzero : smoothWindow N ((N : ℝ)⁻¹ • intVec (e n)) = 0 := by
      apply smoothWindow_support hN; rw [hcoord]
      rcases hn with hlt | hgt
      · left
        have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hNpos.le) hn0
      · right
        have hnN1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : (N : ℤ) + 1 ≤ n)
        nlinarith [inv_mul_cancel₀ hNpos.ne', inv_nonneg.mpr hNpos.le]
    rw [hzero, zero_mul]

/-- Realization of `N^{-1/2} |S_N(x; α, β)|` as the Jacobi theta modulus
`|Θ_{χ^{(N)}}(x + i N⁻², 0; (α + βx, 0))|`. -/
theorem thetaMod_smoothWindow_eq_sharpThetaSum {N : ℕ} (hN : 0 < N) (x α β : ℝ) :
    thetaMod (smoothWindow N) (horocyclePoint x N hN) 0 (WithLp.toLp 2 ![α + β * x], 0) =
      (N : ℝ) ^ (-(1 : ℝ) / 2) * ‖sharpThetaSum N x α β‖ := by
  have hvec : WithLp.toLp 2 ![α] + x • WithLp.toLp 2 ![β] = WithLp.toLp 2 ![α + β * x] := by
    ext i; fin_cases i; simp [mul_comm]
  rw [← hvec, thetaMod_horocycle_eq_thetaSum, thetaSum_smoothWindow_eq_sharpThetaSum hN]
  simp

/-! ### Section 3: $C^2$ Derivatives, $L^\infty$, and $L^1$ Bounds for `smoothWindowReal` -/

private noncomputable def smoothWindowRealDeriv (N : ℕ) (v : ℝ) : ℝ :=
  (N : ℝ) * unitRampDeriv ((N : ℝ) * v) - (N : ℝ) * unitRampDeriv ((N : ℝ) * (v - 1))

private noncomputable def smoothWindowRealDeriv2 (N : ℕ) (v : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * unitRampDeriv2 ((N : ℝ) * v) - (N : ℝ) ^ 2 * unitRampDeriv2 ((N : ℝ) * (v - 1))

private lemma hasDerivAt_smoothWindowReal {N : ℕ} (hN : 0 < N) (v : ℝ) :
    HasDerivAt (smoothWindowReal N) (smoothWindowRealDeriv N v) v := by
  have hfn : smoothWindowReal N =
      (unitRamp ∘ fun x : ℝ ↦ (N : ℝ) * x) - (unitRamp ∘ fun x : ℝ ↦ (N : ℝ) * (x - 1)) :=
    funext (smoothWindowReal_eq_sub_unitRamp hN)
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) v := by
    simpa using (hasDerivAt_id v).const_mul (N : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * (x - 1)) (N : ℝ) v := by
    simpa using ((hasDerivAt_id v).sub_const 1).const_mul (N : ℝ)
  convert ((hasDerivAt_unitRamp ((N : ℝ) * v)).comp v h1).sub
    ((hasDerivAt_unitRamp ((N : ℝ) * (v - 1))).comp v h2) using 1
  unfold smoothWindowRealDeriv; ring

private lemma hasDerivAt_smoothWindowRealDeriv (N : ℕ) (v : ℝ) :
    HasDerivAt (smoothWindowRealDeriv N) (smoothWindowRealDeriv2 N v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) v := by
    simpa using (hasDerivAt_id v).const_mul (N : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * (x - 1)) (N : ℝ) v := by
    simpa using ((hasDerivAt_id v).sub_const 1).const_mul (N : ℝ)
  have hd1 := ((hasDerivAt_unitRampDeriv ((N : ℝ) * v)).comp v h1).const_mul (N : ℝ)
  have hd2 := ((hasDerivAt_unitRampDeriv ((N : ℝ) * (v - 1))).comp v h2).const_mul (N : ℝ)
  have hsub := hd1.sub hd2
  have hfn : smoothWindowRealDeriv N =
      (fun y ↦ (N : ℝ) * (unitRampDeriv ∘ fun x ↦ (N : ℝ) * x) y) -
        fun y ↦ (N : ℝ) * (unitRampDeriv ∘ fun x ↦ (N : ℝ) * (x - 1)) y := rfl
  rw [hfn]
  convert hsub using 1
  unfold smoothWindowRealDeriv2; ring

private lemma continuous_smoothWindowRealDeriv (N : ℕ) : Continuous (smoothWindowRealDeriv N) :=
  (continuous_const.mul (continuous_unitRampDeriv.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul
      (continuous_unitRampDeriv.comp (continuous_const.mul (continuous_id.sub continuous_const))))

private lemma continuous_smoothWindowRealDeriv2 (N : ℕ) :
    Continuous (smoothWindowRealDeriv2 N) :=
  (continuous_const.mul
    (continuous_unitRampDeriv2.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul
      (continuous_unitRampDeriv2.comp (continuous_const.mul (continuous_id.sub continuous_const))))

private lemma smoothWindowReal_eq_zero_of_not_Ioo {N : ℕ} (hN : 0 < N) {v : ℝ}
    (hv : v ≤ 0 ∨ 2 ≤ v) : smoothWindowReal N v = 0 :=
  smoothWindowReal_eq_zero_of_support hN (hv.imp id fun h2 ↦ by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [inv_le_one_of_one_le₀ hN1])

private lemma smoothWindowRealDeriv_eq_zero_of_not_Ioo {N : ℕ} (hN : 0 < N) {v : ℝ}
    (hv : v ≤ 0 ∨ 2 ≤ v) : smoothWindowRealDeriv N v = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold smoothWindowRealDeriv
  rcases hv with h0 | h2
  · rw [unitRampDeriv_eq_zero_of_not_mem (Or.inl (mul_nonpos_of_nonneg_of_nonpos hNpos.le h0)),
      unitRampDeriv_eq_zero_of_not_mem
        (Or.inl (mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith)))]
    ring
  · rw [unitRampDeriv_eq_zero_of_not_mem (Or.inr (by nlinarith)),
      unitRampDeriv_eq_zero_of_not_mem (Or.inr (by nlinarith))]
    ring

private lemma abs_smoothWindowReal_le_one {N : ℕ} (hN : 0 < N) (v : ℝ) :
    |smoothWindowReal N v| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  unfold smoothWindowReal
  simp only [hN.ne', ↓reduceIte]
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hb := hermite5_bounds (t := (N : ℝ) * v)
      (mul_nonneg hNpos.le (le_of_not_ge h1)) (by nlinarith)
    rw [abs_of_nonneg hb.1]; exact hb.2
  · norm_num
  · have hb := hermite5_bounds (t := (N : ℝ) * (1 + (N : ℝ)⁻¹ - v))
      (mul_nonneg hNpos.le (by linarith)) (by nlinarith [lt_of_not_ge h3])
    rw [abs_of_nonneg hb.1]; exact hb.2
  · norm_num

private lemma integral_abs_smoothWindowReal_le {N : ℕ} (hN : 0 < N) :
    ∫ v in (0 : ℝ)..2, |smoothWindowReal N v| ≤ 2 := by
  calc ∫ v in (0 : ℝ)..2, |smoothWindowReal N v|
      ≤ ∫ _v in (0 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_smoothWindowReal N).abs.intervalIntegrable _ _) intervalIntegrable_const
          fun v _ ↦ abs_smoothWindowReal_le_one hN v
    _ = 2 := by simp

private lemma integral_abs_scaled_sub_shifted_le {ψ : ℝ → ℝ} {M : ℝ}
    (hcont : Continuous ψ) (hsupp : ∀ t, t ≤ 0 ∨ 1 ≤ t → ψ t = 0)
    (hbound : ∀ t, |ψ t| ≤ M) {N : ℕ} (hN : 0 < N) :
    ∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * v) - ψ ((N : ℝ) * (v - 1))| ≤ 2 * M / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsupp_abs : ∀ t, t ≤ 0 ∨ 1 ≤ t → |ψ t| = 0 := fun t ht ↦ by simp [hsupp t ht]
  have h01 : ∫ t in (0 : ℝ)..1, |ψ t| ≤ M := by
    calc ∫ t in (0 : ℝ)..1, |ψ t|
        ≤ ∫ _t in (0 : ℝ)..1, M :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ hbound t
      _ = M := by simp
  have h1 : ∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * v)| ≤ M / (N : ℝ) := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ |ψ t|) hNpos.ne', mul_zero, smul_eq_mul,
      integral_eq_of_support_Icc hcont.abs hsupp_abs le_rfl (by linarith), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h01 (inv_nonneg.mpr hNpos.le)
  have h2 : ∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * (v - 1))| ≤ M / (N : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ |ψ ((N : ℝ) * u)|) 1,
      intervalIntegral.integral_comp_mul_left (fun t ↦ |ψ t|) hNpos.ne', smul_eq_mul,
      integral_eq_of_support_Icc hcont.abs hsupp_abs (by linarith) (by linarith), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h01 (inv_nonneg.mpr hNpos.le)
  have hc1 : Continuous fun v : ℝ ↦ |ψ ((N : ℝ) * v)| :=
    (hcont.comp (continuous_const.mul continuous_id)).abs
  have hc2 : Continuous fun v : ℝ ↦ |ψ ((N : ℝ) * (v - 1))| :=
    (hcont.comp (continuous_const.mul (continuous_id.sub continuous_const))).abs
  have hcdiff : Continuous fun v : ℝ ↦ |ψ ((N : ℝ) * v) - ψ ((N : ℝ) * (v - 1))| :=
    ((hcont.comp (continuous_const.mul continuous_id)).sub
      (hcont.comp (continuous_const.mul (continuous_id.sub continuous_const)))).abs
  have hle : ∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * v) - ψ ((N : ℝ) * (v - 1))| ≤
      (∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * v)|) + ∫ v in (0 : ℝ)..2, |ψ ((N : ℝ) * (v - 1))| := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by norm_num) (hcdiff.intervalIntegrable _ _)
      ((hc1.add hc2).intervalIntegrable _ _) fun v _ ↦ abs_sub _ _
  linarith [show M / (N : ℝ) + M / (N : ℝ) = 2 * M / (N : ℝ) by ring]

private lemma integral_abs_smoothWindowRealDeriv_le {N : ℕ} (hN : 0 < N) :
    ∫ v in (0 : ℝ)..2, |smoothWindowRealDeriv N v| ≤ 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : (fun v ↦ |smoothWindowRealDeriv N v|) =
      fun v ↦ (N : ℝ) * |unitRampDeriv ((N : ℝ) * v) - unitRampDeriv ((N : ℝ) * (v - 1))| := by
    ext v; unfold smoothWindowRealDeriv; rw [← mul_sub, abs_mul, abs_of_pos hNpos]
  rw [heq, intervalIntegral.integral_const_mul]
  have h := integral_abs_scaled_sub_shifted_le continuous_unitRampDeriv
    (fun t ht ↦ unitRampDeriv_eq_zero_of_not_mem ht) abs_unitRampDeriv_le hN
  calc (N : ℝ) * ∫ v in (0 : ℝ)..2,
        |unitRampDeriv ((N : ℝ) * v) - unitRampDeriv ((N : ℝ) * (v - 1))|
      ≤ (N : ℝ) * (2 * 2 / (N : ℝ)) := mul_le_mul_of_nonneg_left h hNpos.le
    _ = 4 := by field_simp [hNpos.ne']; norm_num

private lemma integral_abs_smoothWindowRealDeriv2_le {N : ℕ} (hN : 0 < N) :
    ∫ v in (0 : ℝ)..2, |smoothWindowRealDeriv2 N v| ≤ 12 * (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : (fun v ↦ |smoothWindowRealDeriv2 N v|) =
      fun v ↦ (N : ℝ) ^ 2 *
        |unitRampDeriv2 ((N : ℝ) * v) - unitRampDeriv2 ((N : ℝ) * (v - 1))| := by
    ext v; unfold smoothWindowRealDeriv2; rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hNpos)]
  rw [heq, intervalIntegral.integral_const_mul]
  have h := integral_abs_scaled_sub_shifted_le continuous_unitRampDeriv2
    (fun t ht ↦ unitRampDeriv2_eq_zero_of_not_mem ht) abs_unitRampDeriv2_le hN
  calc (N : ℝ) ^ 2 * ∫ v in (0 : ℝ)..2,
        |unitRampDeriv2 ((N : ℝ) * v) - unitRampDeriv2 ((N : ℝ) * (v - 1))|
      ≤ (N : ℝ) ^ 2 * (2 * 6 / (N : ℝ)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 12 * (N : ℝ) := by field_simp [hNpos.ne']; ring

private lemma integral_abs_smoothWindowRealDeriv_shift_le {N : ℕ} (hN : 0 < N) (v₀ a b : ℝ) :
    ∫ t in a..b, |smoothWindowRealDeriv N (t + v₀)| ≤ 4 := by
  rw [intervalIntegral.integral_comp_add_right (fun v ↦ |smoothWindowRealDeriv N v|) v₀]
  exact (integral_nonneg_le_of_support_Icc (continuous_smoothWindowRealDeriv N).abs
    (fun _ ↦ abs_nonneg _)
    (fun v hv ↦ by simp [smoothWindowRealDeriv_eq_zero_of_not_Ioo hN hv])).trans
    (integral_abs_smoothWindowRealDeriv_le hN)

/-! ### Section 4: Oscillatory Integral Bounds for `phiTransform φ (smoothWindow N)` -/

private lemma norm_integral_quadPhase_tail_le {lam r B : ℝ} {h h' : ℝ → ℝ}
    (hlam : lam ≠ 0) (hr : 0 < r) (hrB : r ≤ B)
    (hderiv : ∀ t ∈ Set.uIcc r B, HasDerivAt h (h' t) t)
    (hcont' : ContinuousOn h' (Set.uIcc r B))
    (hB : h B = 0) (hbound : ∀ t ∈ Set.Icc r B, |h t| ≤ 1)
    (hL1 : ∫ t in r..B, |h' t| ≤ 4) :
    ‖∫ t in r..B, eChar (lam * t ^ 2) * (h t : ℂ)‖ ≤ 6 / (4 * Real.pi * |lam| * r) := by
  set α : ℂ := 4 * (Real.pi : ℂ) * Complex.I * (lam : ℂ)
  have hα_norm : ‖α‖ = 4 * Real.pi * |lam| := by
    simp only [α, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hα_pos : 0 < 4 * Real.pi * |lam| := by positivity
  have hα_ne : α ≠ 0 := by rw [← norm_ne_zero_iff, hα_norm]; exact hα_pos.ne'
  set F : ℝ → ℂ := fun t ↦ eChar (lam * t ^ 2)
  set F' : ℝ → ℂ := fun t ↦ α * (t : ℂ) * eChar (lam * t ^ 2)
  set G : ℝ → ℂ := fun t ↦ α⁻¹ * ((h t : ℂ) * (t : ℂ)⁻¹)
  set G' : ℝ → ℂ := fun t ↦ α⁻¹ * ((h' t : ℂ) * (t : ℂ)⁻¹ - (h t : ℂ) * ((t : ℂ) ^ 2)⁻¹)
  have ht_pos : ∀ t ∈ Set.uIcc r B, 0 < t := fun t ht ↦ by
    rw [Set.uIcc_of_le hrB] at ht; linarith [ht.1]
  have hF_deriv : ∀ t ∈ Set.uIcc r B, HasDerivAt F (F' t) t := fun t _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2) (2 * lam * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul lam using 1; ring
    convert hasDerivAt_eChar_comp hq using 1
    simp only [F', α]; push_cast; ring
  have hG_deriv : ∀ t ∈ Set.uIcc r B, HasDerivAt G (G' t) t := fun t ht ↦ by
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
    have hinv : HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) (-((t : ℂ) ^ 2)⁻¹) t := by
      have h := ((hasDerivAt_id t).ofReal_comp).inv htne
      change HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) _ t at h
      simpa [div_eq_mul_inv] using h
    convert (((hderiv t ht).ofReal_comp).mul hinv).const_mul α⁻¹ using 1
    simp only [G']; ring
  have hcont_h : ContinuousOn (fun t : ℝ ↦ (h t : ℂ)) (Set.uIcc r B) :=
    fun t ht ↦ (hderiv t ht).ofReal_comp.continuousAt.continuousWithinAt
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Set.uIcc r B) :=
    ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦
      Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
  have hG'_cont : ContinuousOn G' (Set.uIcc r B) :=
    continuousOn_const.mul
      (((Complex.continuous_ofReal.comp_continuousOn hcont').mul hcont_inv).sub
        (hcont_h.mul (ContinuousOn.inv₀ (Complex.continuous_ofReal.pow 2).continuousOn fun t ht ↦
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'))))
  have hF'_cont : ContinuousOn F' (Set.uIcc r B) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (continuous_eChar_comp (continuous_const.mul (continuous_pow 2)))).continuousOn
  have heq_int : ∫ t in r..B, eChar (lam * t ^ 2) * (h t : ℂ) = ∫ t in r..B, G t * F' t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
      simp only [G, F']; field_simp [hα_ne, htne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hG_deriv hF_deriv
    hG'_cont.intervalIntegrable hF'_cont.intervalIntegrable
  rw [heq_int, hibp, show G B = 0 by simp [G, hB], zero_mul, zero_sub]
  have hnorm_bdy : ‖G r * F r‖ ≤ 1 / (4 * Real.pi * |lam| * r) := by
    have hhr : |h r| ≤ 1 := hbound r ⟨le_rfl, hrB⟩
    rw [norm_mul, norm_eChar, mul_one]
    simp only [G, norm_mul, norm_inv, hα_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc (4 * Real.pi * |lam|)⁻¹ * (|h r| * r⁻¹)
        ≤ (4 * Real.pi * |lam|)⁻¹ * (1 * r⁻¹) := by gcongr
      _ = 1 / (4 * Real.pi * |lam| * r) := by field_simp [hα_pos.ne', hr.ne']
  have hc2 : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc r B) :=
    ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun t ht ↦
      pow_ne_zero 2 (ht_pos t ht).ne'
  have hinv_int : ∫ t in r..B, (t ^ 2)⁻¹ = r⁻¹ - B⁻¹ := by
    have hder : ∀ t ∈ Set.uIcc r B, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (t ^ 2)⁻¹ t := fun t ht ↦ by
      have htne : t ≠ 0 := (ht_pos t ht).ne'
      have h := (hasDerivAt_inv htne).neg
      convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc2.intervalIntegrable]; ring
  have hnorm_rem : ‖∫ t in r..B, G' t * F t‖ ≤ 5 / (4 * Real.pi * |lam| * r) := by
    have hmono : ‖∫ t in r..B, G' t * F t‖ ≤
        ∫ t in r..B, (4 * Real.pi * |lam|)⁻¹ * (|h' t| * r⁻¹ + (t ^ 2)⁻¹) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hrB
        (Eventually.of_forall fun t ht ↦ ?_)
        ((continuousOn_const.mul ((hcont'.abs.mul continuousOn_const).add hc2)).intervalIntegrable)
      have htp : 0 < t := lt_of_lt_of_le hr ht.1.le
      rw [norm_mul, norm_eChar, mul_one]
      simp only [G', norm_mul, norm_inv, hα_norm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα_pos.le)
      have htri := norm_sub_le ((h' t : ℂ) * (t : ℂ)⁻¹) ((h t : ℂ) * ((t : ℂ) ^ 2)⁻¹)
      have h1 : ‖(h' t : ℂ) * (t : ℂ)⁻¹‖ ≤ |h' t| * r⁻¹ := by
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hr ht.1.le) (abs_nonneg _)
      have h2 : ‖(h t : ℂ) * ((t : ℂ) ^ 2)⁻¹‖ ≤ (t ^ 2)⁻¹ := by
        simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos htp]
        have := hbound t ⟨ht.1.le, ht.2⟩
        nlinarith [inv_nonneg.mpr (sq_nonneg t)]
      linarith
    have hrhs : ∫ t in r..B, (4 * Real.pi * |lam|)⁻¹ * (|h' t| * r⁻¹ + (t ^ 2)⁻¹) ≤
        5 / (4 * Real.pi * |lam| * r) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (f := fun t ↦ |h' t| * r⁻¹) (g := fun t ↦ (t ^ 2)⁻¹)
          ((hcont'.abs.mul continuousOn_const).intervalIntegrable) hc2.intervalIntegrable,
        intervalIntegral.integral_mul_const, hinv_int]
      have hBinv : 0 ≤ B⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hr hrB).le
      calc (4 * Real.pi * |lam|)⁻¹ * ((∫ t in r..B, |h' t|) * r⁻¹ + (r⁻¹ - B⁻¹))
          ≤ (4 * Real.pi * |lam|)⁻¹ * (4 * r⁻¹ + r⁻¹) :=
            mul_le_mul_of_nonneg_left (by nlinarith [inv_nonneg.mpr hr.le])
              (inv_nonneg.mpr hα_pos.le)
        _ = 5 / (4 * Real.pi * |lam| * r) := by field_simp [hα_pos.ne', hr.ne']; ring
    exact hmono.trans hrhs
  calc ‖-(G r * F r) - ∫ t in r..B, G' t * F t‖
      ≤ ‖-(G r * F r)‖ + ‖∫ t in r..B, G' t * F t‖ := norm_sub_le _ _
    _ ≤ 1 / (4 * Real.pi * |lam| * r) + 5 / (4 * Real.pi * |lam| * r) := by
        rw [norm_neg]; exact add_le_add hnorm_bdy hnorm_rem
    _ = 6 / (4 * Real.pi * |lam| * r) := by ring

private lemma norm_phiTransform_smoothWindow_eq_intervalIntegral {N : ℕ} (hN : 0 < N)
    {φ : ℝ} (hs : Real.sin φ ≠ 0) (w : EuclideanSpace ℝ (Fin 1)) :
    ‖phiTransform φ (smoothWindow N) w‖ =
      |Real.sin φ| ^ (-(1 : ℝ) / 2) *
        ‖∫ v in (0 : ℝ)..2,
          eChar (((1 / 2) * ((w 0) ^ 2 + v ^ 2) * Real.cos φ - w 0 * v) / Real.sin φ) *
            (smoothWindowReal N v : ℂ)‖ := by
  rw [phiTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs, Nat.cast_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    integral_euclidean1D]
  congr 2
  have hfun :
      (fun v : ℝ ↦
        eChar (((1 / 2) * (‖w‖ ^ 2 + ‖equiv1D v‖ ^ 2) * Real.cos φ -
            inner ℝ w (equiv1D v)) / Real.sin φ) * smoothWindow N (equiv1D v)) =
      fun v : ℝ ↦
        eChar (((1 / 2) * ((w 0) ^ 2 + v ^ 2) * Real.cos φ - w 0 * v) / Real.sin φ) *
          (smoothWindowReal N v : ℂ) := by
    ext v
    rw [norm_sq_fin1 w, norm_sq_fin1 (equiv1D v), inner_fin1 w (equiv1D v), smoothWindow_def,
      equiv1D_apply_zero]
  rw [hfun, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
  rw [smoothWindowReal_eq_zero_of_not_Ioo hN (hv.imp id le_of_lt), Complex.ofReal_zero, mul_zero]

private lemma norm_phiTransform_smoothWindow_le {N : ℕ} (hN : 0 < N)
    (w : EuclideanSpace ℝ (Fin 1)) (φ : ℝ) :
    ‖phiTransform φ (smoothWindow N) w‖ ≤ 8 := by
  by_cases hs : Real.sin φ = 0
  · rw [phiTransform_def]; simp only [hs, ↓reduceIte]
    split_ifs
    · rw [smoothWindow_def, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_smoothWindowReal_le_one hN (w 0)]
    · rw [smoothWindow_def, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_smoothWindowReal_le_one hN ((-w) 0)]
  · set s := Real.sin φ; set c := Real.cos φ; set u := w 0
    have hs_pos : 0 < |s| := abs_pos.mpr hs
    rw [norm_phiTransform_smoothWindow_eq_intervalIntegral hN hs]
    by_cases hs_ge : (1 / 2 : ℝ) ≤ |s|
    · have hfac : |s| ^ (-(1 : ℝ) / 2) ≤ 2 := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (by norm_num : -(1 : ℝ) / 2 ≤ 0)
        have hsq : ((1 / 2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-(1 : ℝ) / 2)]
      have hint :
          ‖∫ v in (0 : ℝ)..2,
            eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) *
              (smoothWindowReal N v : ℂ)‖ ≤ 2 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
          (C := 1) (f := fun v ↦ eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) *
            (smoothWindowReal N v : ℂ)) fun v _ ↦ by
            rw [norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact abs_smoothWindowReal_le_one hN v
        simpa using h
      nlinarith [Real.rpow_nonneg hs_pos.le (-(1 : ℝ) / 2), norm_nonneg
        (∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) *
          (smoothWindowReal N v : ℂ))]
    · push Not at hs_ge
      have hc_ge : (1 / 2 : ℝ) < |c| := by
        have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        have hs2 : s ^ 2 < 1 / 4 := by nlinarith [sq_abs s, abs_nonneg s]
        nlinarith [sq_abs c, abs_nonneg c]
      have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, abs_zero] at hc_ge; linarith
      set lam : ℝ := c / (2 * s); set v₀ : ℝ := u / c
      have hlam_ne : lam ≠ 0 := div_ne_zero hc_ne (mul_ne_zero (by norm_num) hs)
      have hlam_pos : 0 < |lam| := abs_pos.mpr hlam_ne
      set r : ℝ := |lam| ^ (-(1 : ℝ) / 2)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hlam_pos _
      set B : ℝ := |v₀| + 2 + r
      have hrB : r ≤ B := by linarith [abs_nonneg v₀]
      set θ₀ : ℝ := ((1 / 2) * u ^ 2 * c - u ^ 2 / (2 * c)) / s
      set g : ℝ → ℂ := fun t ↦ eChar (lam * t ^ 2) * (smoothWindowReal N (t + v₀) : ℂ)
      have hshift :
          ‖∫ v in (0 : ℝ)..2,
            eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) *
              (smoothWindowReal N v : ℂ)‖ = ‖∫ t in (-B)..B, g t‖ := by
        have hphase : ∀ v : ℝ,
            ((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s = θ₀ + lam * (v - v₀) ^ 2 := fun v ↦ by
          simp only [θ₀, lam, v₀]; field_simp [hs, hc_ne]; ring
        have h1 :
            (∫ v in (0 : ℝ)..2,
              eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) *
                (smoothWindowReal N v : ℂ)) =
            eChar θ₀ * ∫ v in (0 : ℝ)..2,
              eChar (lam * (v - v₀) ^ 2) * (smoothWindowReal N v : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by rw [hphase v, eChar_add, mul_assoc]
        rw [h1, norm_mul, norm_eChar, one_mul]
        have hc_int : Continuous fun v : ℝ ↦
            eChar (lam * (v - v₀) ^ 2) * (smoothWindowReal N v : ℂ) :=
          (continuous_eChar_comp (continuous_const.mul
            ((continuous_id.sub continuous_const).pow 2))).mul
            (Complex.continuous_ofReal.comp (continuous_smoothWindowReal N))
        have h2 : ∫ v in (0 : ℝ)..2, eChar (lam * (v - v₀) ^ 2) * (smoothWindowReal N v : ℂ) =
            ∫ v in (-B + v₀)..(B + v₀),
              eChar (lam * (v - v₀) ^ 2) * (smoothWindowReal N v : ℂ) :=
          (integral_eq_of_support_Icc hc_int
            (fun v hv ↦ by rw [smoothWindowReal_eq_zero_of_not_Ioo hN hv, Complex.ofReal_zero,
              mul_zero])
            (by linarith [le_abs_self v₀]) (by linarith [neg_abs_le v₀])).symm
        rw [h2, ← intervalIntegral.integral_comp_add_right
          (fun v ↦ eChar (lam * (v - v₀) ^ 2) * (smoothWindowReal N v : ℂ)) v₀]
        simp only [g, add_sub_cancel_right]
      have hg_cont : Continuous g :=
        (continuous_eChar_comp (continuous_const.mul (continuous_pow 2))).mul
          (Complex.continuous_ofReal.comp
            ((continuous_smoothWindowReal N).comp (continuous_id.add continuous_const)))
      have hmid : ‖∫ t in (-r)..r, g t‖ ≤ 2 * r := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r)
          (C := 1) (f := g) fun t _ ↦ by
            simp only [g, norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact abs_smoothWindowReal_le_one hN _
        rw [one_mul, sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)] at h; exact h
      have hright : ‖∫ t in r..B, g t‖ ≤ 6 / (4 * Real.pi * |lam| * r) :=
        norm_integral_quadPhase_tail_le hlam_ne hr_pos hrB
          (h' := fun t ↦ smoothWindowRealDeriv N (t + v₀))
          (fun t _ ↦ by
            have hd := (hasDerivAt_smoothWindowReal hN (t + v₀)).comp t
              ((hasDerivAt_id t).add_const v₀)
            simpa only [Function.comp_def, id_eq, mul_one] using hd)
          ((continuous_smoothWindowRealDeriv N).comp
            (continuous_id.add continuous_const)).continuousOn
          (smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inr (by linarith [neg_abs_le v₀])))
          (fun t _ ↦ abs_smoothWindowReal_le_one hN _)
          (integral_abs_smoothWindowRealDeriv_shift_le hN v₀ r B)
      have hleft : ‖∫ t in (-B)..(-r), g t‖ ≤ 6 / (4 * Real.pi * |lam| * r) := by
        have hcomp : ∫ t in (-B)..(-r), g t =
            ∫ t in r..B, eChar (lam * t ^ 2) * (smoothWindowReal N (-t + v₀) : ℂ) := by
          rw [← intervalIntegral.integral_comp_neg (a := r) (b := B) (f := g)]
          exact intervalIntegral.integral_congr fun t _ ↦ by simp only [g, neg_sq]
        rw [hcomp]
        refine norm_integral_quadPhase_tail_le hlam_ne hr_pos hrB
          (h' := fun t ↦ -smoothWindowRealDeriv N (-t + v₀))
          (fun t _ ↦ by
            have hd := (hasDerivAt_smoothWindowReal hN (-t + v₀)).comp t
              ((hasDerivAt_neg t).add_const v₀)
            simpa only [Function.comp_def, mul_neg_one] using hd)
          ((continuous_smoothWindowRealDeriv N).comp
            (continuous_neg.add continuous_const)).neg.continuousOn
          (smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inl (by linarith [le_abs_self v₀])))
          (fun t _ ↦ abs_smoothWindowReal_le_one hN _) ?_
        simp_rw [abs_neg]
        rw [intervalIntegral.integral_comp_neg (a := r) (b := B)
          (f := fun t ↦ |smoothWindowRealDeriv N (t + v₀)|)]
        exact integral_abs_smoothWindowRealDeriv_shift_le hN v₀ (-B) (-r)
      have htail_le : 6 / (4 * Real.pi * |lam| * r) ≤ r := by
        have hlam_r : 1 / (|lam| * r) = r := by
          have h1 : |lam| * r = |lam| ^ ((1 : ℝ) / 2) := by
            nth_rw 1 [← Real.rpow_one |lam|]
            rw [← Real.rpow_add hlam_pos]; congr 1; ring
          rw [h1, one_div, ← Real.rpow_neg hlam_pos.le]; simp only [r, neg_div]
        have heq : 6 / (4 * Real.pi * |lam| * r) =
            (6 / (4 * Real.pi)) * (1 / (|lam| * r)) := by ring
        rw [heq, hlam_r]
        have h6 : 6 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        nlinarith
      have hB_bound : ‖∫ t in (-B)..B, g t‖ ≤ 4 * r := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (-B) (-r)) (hg_cont.intervalIntegrable (-r) B),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (-r) r) (hg_cont.intervalIntegrable r B)]
        have h1 := norm_add_le (∫ t in (-B)..(-r), g t)
          ((∫ t in (-r)..r, g t) + ∫ t in r..B, g t)
        have h2 := norm_add_le (∫ t in (-r)..r, g t) (∫ t in r..B, g t)
        linarith
      have hprod : |s| ^ (-(1 : ℝ) / 2) * r ≤ 2 := by
        have hmul : |s| * |lam| = |c| / 2 := by
          simp only [lam, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          field_simp [hs_pos.ne']
        rw [show |s| ^ (-(1 : ℝ) / 2) * r = (|c| / 2) ^ (-(1 : ℝ) / 2) by
          simp only [r]; rw [← Real.mul_rpow hs_pos.le hlam_pos.le, hmul]]
        have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4)
          (show (1 / 4 : ℝ) ≤ |c| / 2 by linarith) (by norm_num : -(1 : ℝ) / 2 ≤ 0)
        have hsq : ((1 / 4 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (-(1 : ℝ) / 2)]
      rw [hshift]
      calc |s| ^ (-(1 : ℝ) / 2) * ‖∫ t in (-B)..B, g t‖
          ≤ |s| ^ (-(1 : ℝ) / 2) * (4 * r) :=
            mul_le_mul_of_nonneg_left hB_bound (Real.rpow_nonneg hs_pos.le _)
        _ ≤ 8 := by nlinarith

private lemma abs_cos_mul_sub_ge {φ u v : ℝ} (hu : 4 < |u|) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    |u| / 2 ≤ |Real.cos φ * v - u| := by
  have hcv : |Real.cos φ * v| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hv0]
    nlinarith [Real.abs_cos_le_one φ, abs_nonneg (Real.cos φ)]
  have h1 : |u| = |(Real.cos φ * v - u) - Real.cos φ * v| := by
    rw [← abs_neg u]; congr 1; ring
  have h2 := abs_sub (Real.cos φ * v - u) (Real.cos φ * v)
  linarith

private lemma inv_abs_cos_mul_sub_le {φ u v : ℝ} (hu : 4 < |u|) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    |Real.cos φ * v - u|⁻¹ ≤ 2 / |u| := by
  have hdiv := inv_anti₀ (by linarith) (abs_cos_mul_sub_ge (φ := φ) hu hv0 hv2)
  simpa [div_eq_mul_inv] using hdiv

private noncomputable def ibpStep (s c u : ℝ) (g g' : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((s : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    (g' v / ((c * v - u : ℝ) : ℂ) - (c : ℂ) * g v / ((c * v - u : ℝ) : ℂ) ^ 2)

private lemma norm_ibpStep_le {φ u v : ℝ} (hu : 4 < |u|) (hv : v ∈ Set.Icc (0 : ℝ) 2)
    {g g' : ℝ → ℂ} :
    ‖ibpStep (Real.sin φ) (Real.cos φ) u g g' v‖ ≤
      (|Real.sin φ| / (2 * Real.pi)) * ((2 / |u|) * ‖g' v‖ + (1 / |u|) * ‖g v‖) := by
  have hu_pos : 0 < |u| := by linarith
  have hdinv := inv_abs_cos_mul_sub_le (φ := φ) hu hv.1 hv.2
  have hnorm_c0 : ‖(Real.sin φ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ =
      |Real.sin φ| / (2 * Real.pi) := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  simp only [ibpStep, norm_mul, hnorm_c0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri := norm_sub_le (g' v / ((Real.cos φ * v - u : ℝ) : ℂ))
    ((Real.cos φ : ℂ) * g v / ((Real.cos φ * v - u : ℝ) : ℂ) ^ 2)
  have h1 : ‖g' v / ((Real.cos φ * v - u : ℝ) : ℂ)‖ ≤ (2 / |u|) * ‖g' v‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hdinv (norm_nonneg _)
  have h2 : ‖(Real.cos φ : ℂ) * g v / ((Real.cos φ * v - u : ℝ) : ℂ) ^ 2‖ ≤
      (1 / |u|) * ‖g v‖ := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_eq_mul_inv]
    have hsq : (|Real.cos φ * v - u| ^ 2)⁻¹ ≤ 1 / |u| := by
      have h1' : (|Real.cos φ * v - u| ^ 2)⁻¹ ≤ (2 / |u|) ^ 2 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hdinv 2
      have h2' : (2 / |u|) ^ 2 ≤ 1 / |u| := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]; nlinarith
      exact h1'.trans h2'
    calc |Real.cos φ| * ‖g v‖ * (|Real.cos φ * v - u| ^ 2)⁻¹
        ≤ 1 * ‖g v‖ * (1 / |u|) := by
          have := Real.abs_cos_le_one φ; gcongr
      _ = (1 / |u|) * ‖g v‖ := by ring
  linarith

private lemma integral_phase_ibp_step {φ u : ℝ} (hs : Real.sin φ ≠ 0) (hu : 4 < |u|)
    {g g' : ℝ → ℂ} (hg : ∀ v ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt g (g' v) v)
    (hg' : ContinuousOn g' (Set.uIcc (0 : ℝ) 2)) (hg0 : g 0 = 0) (hg2 : g 2 = 0) :
    ∫ v in (0 : ℝ)..2,
        eChar (((1 / 2) * (u ^ 2 + v ^ 2) * Real.cos φ - u * v) / Real.sin φ) * g v =
      - ∫ v in (0 : ℝ)..2,
        eChar (((1 / 2) * (u ^ 2 + v ^ 2) * Real.cos φ - u * v) / Real.sin φ) *
          ibpStep (Real.sin φ) (Real.cos φ) u g g' v := by
  set s := Real.sin φ; set c := Real.cos φ
  set c₀ : ℂ := (s : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  set d : ℝ → ℝ := fun v ↦ c * v - u
  have hd_ne : ∀ v ∈ Set.uIcc (0 : ℝ) 2, (d v : ℂ) ≠ 0 := fun v hv ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
    have hge := abs_cos_mul_sub_ge (φ := φ) hu hv.1 hv.2
    exact Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      simp only [d] at h0; rw [h0, abs_zero] at hge; linarith
  have h2piI_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  set E : ℝ → ℂ := fun v ↦ eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s)
  set E' : ℝ → ℂ := fun v ↦ (2 * (Real.pi : ℂ) * Complex.I * ((d v / s : ℝ) : ℂ)) * E v
  set H : ℝ → ℂ := fun v ↦ c₀ * (g v / (d v : ℂ))
  set H' : ℝ → ℂ := ibpStep s c u g g'
  have hE_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt E (E' v) v := fun v _ ↦ by
    have hpsi : HasDerivAt (fun x : ℝ ↦ ((1 / 2) * (u ^ 2 + x ^ 2) * c - u * x) / s)
        (d v / s) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * (u ^ 2 + x ^ 2) * c - u * x) (c * v - u) v := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2) * (u ^ 2 + x ^ 2) * c) (c * v) v := by
          convert (((hasDerivAt_pow 2 v).const_add (u ^ 2)).const_mul (1 / 2)).mul_const c using 1
          ring
        have hlin : HasDerivAt (fun x : ℝ ↦ u * x) u v := by
          simpa using (hasDerivAt_id v).const_mul u
        exact hsq.sub hlin
      exact h1.div_const s
    exact hasDerivAt_eChar_comp hpsi
  have hH_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt H (H' v) v := fun v hv ↦ by
    have hdv_ne := hd_ne v hv
    have hdd : HasDerivAt (fun x : ℝ ↦ (d x : ℂ)) (c : ℂ) v := by
      have : HasDerivAt d c v := by simpa [d] using ((hasDerivAt_id v).const_mul c).sub_const u
      exact this.ofReal_comp
    convert ((hg v hv).div hdd hdv_ne).const_mul c₀ using 1
    simp only [H', ibpStep, c₀, d]; field_simp [hdv_ne]
  have hcont_g : ContinuousOn g (Set.uIcc (0 : ℝ) 2) :=
    fun v hv ↦ (hg v hv).continuousAt.continuousWithinAt
  have hcont_d : ContinuousOn (fun v : ℝ ↦ (d v : ℂ)) (Set.uIcc (0 : ℝ) 2) :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have hH'_cont : ContinuousOn H' (Set.uIcc (0 : ℝ) 2) :=
    continuousOn_const.mul
      ((hg'.div hcont_d hd_ne).sub
        ((continuousOn_const.mul hcont_g).div (hcont_d.pow 2) fun v hv ↦
          pow_ne_zero 2 (hd_ne v hv)))
  have hE'_cont : ContinuousOn E' (Set.uIcc (0 : ℝ) 2) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_const.mul continuous_id).sub continuous_const).div_const s))).mul
      (continuous_eChar_comp (by fun_prop))).continuousOn
  have heq : ∫ v in (0 : ℝ)..2, E v * g v = ∫ v in (0 : ℝ)..2, H v * E' v :=
    intervalIntegral.integral_congr fun v hv ↦ by
      have hdv_ne := hd_ne v hv
      simp only [H, E', c₀, Complex.ofReal_div]; field_simp [h2piI_ne, hs_c, hdv_ne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_deriv hE_deriv
    hH'_cont.intervalIntegrable hE'_cont.intervalIntegrable
  rw [heq, hibp, show H 2 = 0 by simp [H, hg2], show H 0 = 0 by simp [H, hg0],
    zero_mul, zero_mul, sub_self, zero_sub]
  congr 1; exact intervalIntegral.integral_congr fun v _ ↦ mul_comm _ _

private lemma norm_phiTransform_smoothWindow_decay1 {N : ℕ} (hN : 0 < N)
    {φ : ℝ} (hs : Real.sin φ ≠ 0) {w : EuclideanSpace ℝ (Fin 1)} (hu : 4 < |w 0|) :
    (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * ‖phiTransform φ (smoothWindow N) w‖ ≤ 4 := by
  set s := Real.sin φ; set c := Real.cos φ; set u := w 0
  have hu_pos : 0 < |u| := by linarith
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hibp := integral_phase_ibp_step hs hu
    (g := fun v ↦ (smoothWindowReal N v : ℂ)) (g' := fun v ↦ (smoothWindowRealDeriv N v : ℂ))
    (fun v _ ↦ (hasDerivAt_smoothWindowReal hN v).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_smoothWindowRealDeriv N)).continuousOn
    (by simp [smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inl le_rfl)])
    (by simp [smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inr le_rfl)])
  set g₁ := ibpStep s c u (fun v ↦ (smoothWindowReal N v : ℂ))
    (fun v ↦ (smoothWindowRealDeriv N v : ℂ))
  have hc0 := (continuous_smoothWindowReal N).abs
  have hc1 := (continuous_smoothWindowRealDeriv N).abs
  have hint_g₁ :
      ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₁ v‖ ≤
        (|s| / (2 * Real.pi)) * (10 / |u|) := by
    have hle :
        ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₁ v‖ ≤
          ∫ v in (0 : ℝ)..2, (|s| / (2 * Real.pi)) *
            ((2 / |u|) * |smoothWindowRealDeriv N v| + (1 / |u|) * |smoothWindowReal N v|) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun v hv ↦ ?_)
        ((continuous_const.mul ((continuous_const.mul hc1).add
          (continuous_const.mul hc0))).intervalIntegrable 0 2)
      rw [norm_mul, norm_eChar, one_mul]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        norm_ibpStep_le (φ := φ) hu ⟨hv.1.le, hv.2⟩
          (g := fun v ↦ (smoothWindowReal N v : ℂ))
          (g' := fun v ↦ (smoothWindowRealDeriv N v : ℂ))
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (f := fun v ↦ (2 / |u|) * |smoothWindowRealDeriv N v|)
        (g := fun v ↦ (1 / |u|) * |smoothWindowReal N v|)
        ((continuous_const.mul hc1).intervalIntegrable _ _)
        ((continuous_const.mul hc0).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (integral_abs_smoothWindowRealDeriv_le hN)
      (by positivity : 0 ≤ 2 / |u|)
    have h2 := mul_le_mul_of_nonneg_left (integral_abs_smoothWindowReal_le hN)
      (by positivity : 0 ≤ 1 / |u|)
    linarith [show (2 / |u|) * 4 + (1 / |u|) * 2 = 10 / |u| by ring]
  have hphi_le : ‖phiTransform φ (smoothWindow N) w‖ ≤ 2 / |u| := by
    rw [norm_phiTransform_smoothWindow_eq_intervalIntegral hN hs, hibp, norm_neg]
    have hs_pow : |s| ^ (-(1 : ℝ) / 2) * |s| ≤ 1 := by
      have : |s| ^ (-(1 : ℝ) / 2) * |s| = |s| ^ ((1 : ℝ) / 2) := by
        nth_rw 2 [← Real.rpow_one |s|]; rw [← Real.rpow_add hs_pos]; congr 1; ring
      rw [this]; exact Real.rpow_le_one hs_pos.le (Real.abs_sin_le_one φ) (by norm_num)
    have h10pi : 10 / (2 * Real.pi) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    calc |s| ^ (-(1 : ℝ) / 2) *
          ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₁ v‖
        ≤ |s| ^ (-(1 : ℝ) / 2) * ((|s| / (2 * Real.pi)) * (10 / |u|)) :=
          mul_le_mul_of_nonneg_left hint_g₁ (Real.rpow_nonneg hs_pos.le _)
      _ = (|s| ^ (-(1 : ℝ) / 2) * |s|) * (10 / (2 * Real.pi)) * |u|⁻¹ := by ring
      _ ≤ 1 * 2 * |u|⁻¹ := by gcongr
      _ = 2 / |u| := by rw [one_mul, div_eq_mul_inv]
  have hwt : (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * |u| := by
    rw [norm_sq_fin1]
    have hsq : ((1 + u ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * |u|) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num; nlinarith [sq_abs u]
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + u ^ 2) (1 / 2 : ℝ)]
  calc (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * ‖phiTransform φ (smoothWindow N) w‖
      ≤ (2 * |u|) * (2 / |u|) := mul_le_mul hwt hphi_le (norm_nonneg _) (by positivity)
    _ = 4 := by field_simp [hu_pos.ne']; ring

private lemma norm_phiTransform_smoothWindow_decay2 {N : ℕ} (hN : 0 < N)
    {φ : ℝ} (hs : Real.sin φ ≠ 0) {w : EuclideanSpace ℝ (Fin 1)} (hu : 4 < |w 0|) :
    (1 + ‖w‖ ^ 2) * ‖phiTransform φ (smoothWindow N) w‖ ≤ 156 * (N : ℝ) := by
  set s := Real.sin φ; set c := Real.cos φ; set u := w 0
  set d : ℝ → ℝ := fun v ↦ c * v - u
  set c₀ : ℂ := (s : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  have hu_pos : 0 < |u| := by linarith
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hc_le : |c| ≤ 1 := Real.abs_cos_le_one φ
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnorm_c0 : ‖c₀‖ ≤ |s| := by
    have : ‖c₀‖ = |s| / (2 * Real.pi) := by
      simp only [c₀, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [this, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hd_ne : ∀ v ∈ Set.uIcc (0 : ℝ) 2, (d v : ℂ) ≠ 0 := fun v hv ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
    have hge := abs_cos_mul_sub_ge (φ := φ) hu hv.1 hv.2
    exact Complex.ofReal_ne_zero.mpr fun h0 ↦ by
      simp only [d] at h0; rw [h0, abs_zero] at hge; linarith
  have h0 : (smoothWindowReal N 0 : ℂ) = 0 := by
    rw [smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inl le_rfl), Complex.ofReal_zero]
  have h2 : (smoothWindowReal N 2 : ℂ) = 0 := by
    rw [smoothWindowReal_eq_zero_of_not_Ioo hN (Or.inr le_rfl), Complex.ofReal_zero]
  have h0' : (smoothWindowRealDeriv N 0 : ℂ) = 0 := by
    rw [smoothWindowRealDeriv_eq_zero_of_not_Ioo hN (Or.inl le_rfl), Complex.ofReal_zero]
  have h2' : (smoothWindowRealDeriv N 2 : ℂ) = 0 := by
    rw [smoothWindowRealDeriv_eq_zero_of_not_Ioo hN (Or.inr le_rfl), Complex.ofReal_zero]
  set g₁ := ibpStep s c u (fun v ↦ (smoothWindowReal N v : ℂ))
    (fun v ↦ (smoothWindowRealDeriv N v : ℂ))
  set g₁' : ℝ → ℂ := fun v ↦
    c₀ * ((smoothWindowRealDeriv2 N v : ℂ) / (d v : ℂ) -
      2 * (c : ℂ) * (smoothWindowRealDeriv N v : ℂ) / (d v : ℂ) ^ 2 +
      2 * (c : ℂ) ^ 2 * (smoothWindowReal N v : ℂ) / (d v : ℂ) ^ 3)
  have hg₁_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt g₁ (g₁' v) v := fun v hv ↦ by
    have hdv_ne := hd_ne v hv
    have hdd : HasDerivAt (fun x : ℝ ↦ (d x : ℂ)) (c : ℂ) v := by
      have : HasDerivAt d c v := by simpa [d] using ((hasDerivAt_id v).const_mul c).sub_const u
      exact this.ofReal_comp
    have hd2 : HasDerivAt (fun x : ℝ ↦ (d x : ℂ) ^ 2) (2 * (d v : ℂ) * (c : ℂ)) v := by
      simpa [Function.comp_def, mul_comm, mul_assoc] using (hasDerivAt_pow 2 (d v : ℂ)).comp v hdd
    have hraw := (((hasDerivAt_smoothWindowRealDeriv N v).ofReal_comp.div hdd hdv_ne).sub
      (((hasDerivAt_smoothWindowReal hN v).ofReal_comp.const_mul (c : ℂ)).div hd2
        (pow_ne_zero 2 hdv_ne))).const_mul c₀
    change HasDerivAt (fun x ↦ c₀ * ((smoothWindowRealDeriv N x : ℂ) / (d x : ℂ) -
      (c : ℂ) * (smoothWindowReal N x : ℂ) / (d x : ℂ) ^ 2)) (g₁' v) v
    convert hraw using 1
    simp only [g₁']; field_simp [hdv_ne]; ring
  have hcont_d : ContinuousOn (fun v : ℝ ↦ (d v : ℂ)) (Set.uIcc (0 : ℝ) 2) :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have hg₁'_cont : ContinuousOn g₁' (Set.uIcc (0 : ℝ) 2) :=
    continuousOn_const.mul
      ((((Complex.continuous_ofReal.comp (continuous_smoothWindowRealDeriv2 N)).continuousOn.div
          hcont_d hd_ne).sub
        ((continuousOn_const.mul
          (Complex.continuous_ofReal.comp (continuous_smoothWindowRealDeriv N)).continuousOn).div
          (hcont_d.pow 2) fun v hv ↦ pow_ne_zero 2 (hd_ne v hv))).add
        ((continuousOn_const.mul
          (Complex.continuous_ofReal.comp (continuous_smoothWindowReal N)).continuousOn).div
          (hcont_d.pow 3) fun v hv ↦ pow_ne_zero 3 (hd_ne v hv)))
  have hibp1 := integral_phase_ibp_step hs hu
    (g := fun v ↦ (smoothWindowReal N v : ℂ)) (g' := fun v ↦ (smoothWindowRealDeriv N v : ℂ))
    (fun v _ ↦ (hasDerivAt_smoothWindowReal hN v).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_smoothWindowRealDeriv N)).continuousOn h0 h2
  have hibp2 := integral_phase_ibp_step hs hu hg₁_deriv hg₁'_cont
    (by simp [g₁, ibpStep, h0, h0']) (by simp [g₁, ibpStep, h2, h2'])
  set g₂ := ibpStep s c u g₁ g₁'
  have hg₂_bound : ∀ v ∈ Set.Icc (0 : ℝ) 2,
      ‖g₂ v‖ ≤ (s ^ 2 / u ^ 2) *
        (4 * |smoothWindowRealDeriv2 N v| + 6 * |smoothWindowRealDeriv N v| +
          3 * |smoothWindowReal N v|) := fun v hv ↦ by
    have hdinv := inv_abs_cos_mul_sub_le (φ := φ) hu hv.1 hv.2
    have h1pi : |s| / (2 * Real.pi) ≤ |s| := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have hg₁_le : ‖g₁ v‖ ≤ |s| * ((2 / |u|) * |smoothWindowRealDeriv N v| +
        (1 / |u|) * |smoothWindowReal N v|) := by
      have h := norm_ibpStep_le (φ := φ) hu hv (g := fun v ↦ (smoothWindowReal N v : ℂ))
        (g' := fun v ↦ (smoothWindowRealDeriv N v : ℂ))
      simp only [Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_right h1pi (by positivity))
    have hdinv2 : (|d v| ^ 2)⁻¹ ≤ 1 / |u| :=
      ((inv_pow |d v| 2).symm ▸ pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hdinv 2).trans
        (by rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]; nlinarith)
    have hdinv3 : (|d v| ^ 3)⁻¹ ≤ 1 / (2 * |u|) :=
      ((inv_pow |d v| 3).symm ▸ pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hdinv 3).trans
        (by rw [div_pow, div_le_div_iff₀ (pow_pos hu_pos 3) (by positivity)]
            have : 16 ≤ |u| ^ 2 := by nlinarith
            nlinarith)
    have hg₁'_le : ‖g₁' v‖ ≤ |s| * ((2 / |u|) * |smoothWindowRealDeriv2 N v| +
        (2 / |u|) * |smoothWindowRealDeriv N v| + (1 / |u|) * |smoothWindowReal N v|) := by
      simp only [g₁', norm_mul]
      refine mul_le_mul hnorm_c0 ?_ (norm_nonneg _) (abs_nonneg s)
      have htri1 := norm_add_le
        ((smoothWindowRealDeriv2 N v : ℂ) / (d v : ℂ) -
          2 * (c : ℂ) * (smoothWindowRealDeriv N v : ℂ) / (d v : ℂ) ^ 2)
        (2 * (c : ℂ) ^ 2 * (smoothWindowReal N v : ℂ) / (d v : ℂ) ^ 3)
      have htri2 := norm_sub_le ((smoothWindowRealDeriv2 N v : ℂ) / (d v : ℂ))
        (2 * (c : ℂ) * (smoothWindowRealDeriv N v : ℂ) / (d v : ℂ) ^ 2)
      have ht1 : ‖(smoothWindowRealDeriv2 N v : ℂ) / (d v : ℂ)‖ ≤
          (2 / |u|) * |smoothWindowRealDeriv2 N v| := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hdinv (abs_nonneg _)
      have ht2 : ‖2 * (c : ℂ) * (smoothWindowRealDeriv N v : ℂ) / (d v : ℂ) ^ 2‖ ≤
          (2 / |u|) * |smoothWindowRealDeriv N v| := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, div_eq_mul_inv]
        calc 2 * |c| * |smoothWindowRealDeriv N v| * (|d v| ^ 2)⁻¹
            ≤ 2 * 1 * |smoothWindowRealDeriv N v| * (1 / |u|) := by gcongr
          _ = (2 / |u|) * |smoothWindowRealDeriv N v| := by ring
      have ht3 : ‖2 * (c : ℂ) ^ 2 * (smoothWindowReal N v : ℂ) / (d v : ℂ) ^ 3‖ ≤
          (1 / |u|) * |smoothWindowReal N v| := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, div_eq_mul_inv]
        have hc2 : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
        calc 2 * |c| ^ 2 * |smoothWindowReal N v| * (|d v| ^ 3)⁻¹
            ≤ 2 * 1 * |smoothWindowReal N v| * (1 / (2 * |u|)) := by gcongr
          _ = (1 / |u|) * |smoothWindowReal N v| := by ring
      linarith
    have hstep := norm_ibpStep_le (φ := φ) hu hv (g := g₁) (g' := g₁')
    calc ‖g₂ v‖
        ≤ |s| * ((2 / |u|) * ‖g₁' v‖ + (1 / |u|) * ‖g₁ v‖) :=
          hstep.trans (mul_le_mul_of_nonneg_right h1pi (by positivity))
      _ ≤ |s| * ((2 / |u|) * (|s| * ((2 / |u|) * |smoothWindowRealDeriv2 N v| +
            (2 / |u|) * |smoothWindowRealDeriv N v| + (1 / |u|) * |smoothWindowReal N v|)) +
          (1 / |u|) * (|s| * ((2 / |u|) * |smoothWindowRealDeriv N v| +
            (1 / |u|) * |smoothWindowReal N v|))) := by gcongr
      _ = (s ^ 2 / u ^ 2) * (4 * |smoothWindowRealDeriv2 N v| +
            6 * |smoothWindowRealDeriv N v| + 3 * |smoothWindowReal N v|) := by
          rw [← sq_abs s, ← sq_abs u]; ring
  have hc0 := (continuous_smoothWindowReal N).abs
  have hc1 := (continuous_smoothWindowRealDeriv N).abs
  have hc2 := (continuous_smoothWindowRealDeriv2 N).abs
  have hint_g₂ :
      ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₂ v‖ ≤
        (s ^ 2 / u ^ 2) * (78 * (N : ℝ)) := by
    have hle :
        ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₂ v‖ ≤
          ∫ v in (0 : ℝ)..2, (s ^ 2 / u ^ 2) *
            (4 * |smoothWindowRealDeriv2 N v| + 6 * |smoothWindowRealDeriv N v| +
              3 * |smoothWindowReal N v|) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun v hv ↦ by
          rw [norm_mul, norm_eChar, one_mul]; exact hg₂_bound v ⟨hv.1.le, hv.2⟩)
        ((continuous_const.mul (((continuous_const.mul hc2).add
          (continuous_const.mul hc1)).add (continuous_const.mul hc0))).intervalIntegrable 0 2)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (f := fun v ↦ 4 * |smoothWindowRealDeriv2 N v| + 6 * |smoothWindowRealDeriv N v|)
        (g := fun v ↦ 3 * |smoothWindowReal N v|)
        (((continuous_const.mul hc2).add (continuous_const.mul hc1)).intervalIntegrable _ _)
        ((continuous_const.mul hc0).intervalIntegrable _ _),
      intervalIntegral.integral_add
        (f := fun v ↦ 4 * |smoothWindowRealDeriv2 N v|)
        (g := fun v ↦ 6 * |smoothWindowRealDeriv N v|)
        ((continuous_const.mul hc2).intervalIntegrable _ _)
        ((continuous_const.mul hc1).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [integral_abs_smoothWindowRealDeriv2_le hN,
      integral_abs_smoothWindowRealDeriv_le hN, integral_abs_smoothWindowReal_le hN]
  have hphi_le : ‖phiTransform φ (smoothWindow N) w‖ ≤ 78 * (N : ℝ) / u ^ 2 := by
    rw [norm_phiTransform_smoothWindow_eq_intervalIntegral hN hs, hibp1, hibp2, neg_neg]
    have hs_pow : |s| ^ (-(1 : ℝ) / 2) * s ^ 2 ≤ 1 := by
      rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_add hs_pos,
        show -(1 : ℝ) / 2 + (2 : ℕ) = 3 / 2 by norm_num]
      exact Real.rpow_le_one hs_pos.le (Real.abs_sin_le_one φ) (by norm_num)
    calc |s| ^ (-(1 : ℝ) / 2) *
          ‖∫ v in (0 : ℝ)..2, eChar (((1 / 2) * (u ^ 2 + v ^ 2) * c - u * v) / s) * g₂ v‖
        ≤ |s| ^ (-(1 : ℝ) / 2) * ((s ^ 2 / u ^ 2) * (78 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_g₂ (Real.rpow_nonneg hs_pos.le _)
      _ = (|s| ^ (-(1 : ℝ) / 2) * s ^ 2) * (78 * (N : ℝ) / u ^ 2) := by ring
      _ ≤ 1 * (78 * (N : ℝ) / u ^ 2) := by gcongr
      _ = 78 * (N : ℝ) / u ^ 2 := one_mul _
  have hu_ne : u ≠ 0 := abs_ne_zero.mp hu_pos.ne'
  have hwt : 1 + ‖w‖ ^ 2 ≤ 2 * u ^ 2 := by rw [norm_sq_fin1]; nlinarith [sq_abs u]
  calc (1 + ‖w‖ ^ 2) * ‖phiTransform φ (smoothWindow N) w‖
      ≤ (2 * u ^ 2) * (78 * (N : ℝ) / u ^ 2) :=
        mul_le_mul hwt hphi_le (norm_nonneg _) (by positivity)
    _ = 156 * (N : ℝ) := by field_simp [hu_ne]; ring

private lemma phiTransform_smoothWindow_eq_zero_of_sin_zero {N : ℕ} (hN : 0 < N)
    {φ : ℝ} (hs : Real.sin φ = 0) {w : EuclideanSpace ℝ (Fin 1)} (hu : 2 < |w 0|) :
    phiTransform φ (smoothWindow N) w = 0 := by
  rw [phiTransform_def]; simp only [hs, ↓reduceIte]
  split_ifs
  · rw [smoothWindow_def, smoothWindowReal_eq_zero_of_not_Ioo hN
      (by rcases le_or_gt 0 (w 0) with h | h
          · right; linarith [abs_of_nonneg h]
          · left; linarith), Complex.ofReal_zero]
  · rw [smoothWindow_def, PiLp.neg_apply, smoothWindowReal_eq_zero_of_not_Ioo hN
      (by rcases le_or_gt 0 (w 0) with h | h
          · left; linarith
          · right; linarith [abs_of_neg h]), Complex.ofReal_zero]

private lemma phiTransform_smoothWindow_order1_bound {N : ℕ} (hN : 0 < N)
    (w : EuclideanSpace ℝ (Fin 1)) (φ : ℝ) :
    (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * ‖phiTransform φ (smoothWindow N) w‖ ≤ 40 := by
  by_cases hu : |w 0| ≤ 4
  · have h1 : 1 + ‖w‖ ^ 2 ≤ 17 := by
      rw [norm_sq_fin1]; nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
    have hwt : (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 5 := by
      have hsq : ((1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ≤ 5 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; linarith
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2) (1 / 2 : ℝ)]
    have hphi := norm_phiTransform_smoothWindow_le hN w φ
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2) (1 / 2 : ℝ),
      norm_nonneg (phiTransform φ (smoothWindow N) w)]
  · push Not at hu
    by_cases hs : Real.sin φ = 0
    · rw [phiTransform_smoothWindow_eq_zero_of_sin_zero hN hs (by linarith), norm_zero, mul_zero]
      norm_num
    · linarith [norm_phiTransform_smoothWindow_decay1 hN hs hu]

private lemma phiTransform_smoothWindow_order2_bound {N : ℕ} (hN : 0 < N)
    (w : EuclideanSpace ℝ (Fin 1)) (φ : ℝ) :
    (1 + ‖w‖ ^ 2) * ‖phiTransform φ (smoothWindow N) w‖ ≤ 156 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hu : |w 0| ≤ 4
  · have hwt : 1 + ‖w‖ ^ 2 ≤ 17 := by
      rw [norm_sq_fin1]; nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
    have hphi := norm_phiTransform_smoothWindow_le hN w φ
    nlinarith [norm_nonneg (phiTransform φ (smoothWindow N) w)]
  · push Not at hu
    by_cases hs : Real.sin φ = 0
    · rw [phiTransform_smoothWindow_eq_zero_of_sin_zero hN hs (by linarith), norm_zero, mul_zero]
      positivity
    · exact norm_phiTransform_smoothWindow_decay2 hN hs hu

/-- Uniform order-1 weighted decay bound for `phiTransform φ (smoothWindow N)`. -/
theorem exists_phiTransform_smoothWindow_order1_bound :
    ∃ C₁ > 0, ∀ (N : ℕ), 0 < N → ∀ w φ,
      (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) * ‖phiTransform φ (smoothWindow N) w‖ ≤ C₁ :=
  ⟨40, by norm_num, fun _ hN w φ ↦ phiTransform_smoothWindow_order1_bound hN w φ⟩

/-- Uniform order-2 weighted decay bound for `phiTransform φ (smoothWindow N)`. -/
theorem exists_phiTransform_smoothWindow_order2_bound :
    ∃ C₂ > 0, ∀ (N : ℕ), 0 < N → ∀ w φ,
      (1 + ‖w‖ ^ 2) * ‖phiTransform φ (smoothWindow N) w‖ ≤ C₂ * (N : ℝ) :=
  ⟨156, by norm_num, fun _ hN w φ ↦ phiTransform_smoothWindow_order2_bound hN w φ⟩

/-! ### Section 5: Interpolation for `η ∈ (1, 2]` and `κ_η(χ^{(N)}) ≪ N^{η - 1}` -/

private lemma kappaWeight_smoothWindow_le {N : ℕ} (hN : 0 < N)
    {η : ℝ} (hη : η ∈ Set.Ioc (1 : ℝ) 2) (w : EuclideanSpace ℝ (Fin 1)) (φ : ℝ) :
    (1 + ‖w‖ ^ 2) ^ (η / 2) * ‖phiTransform φ (smoothWindow N) w‖ ≤
      156 * (N : ℝ) ^ (η - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set M := ‖phiTransform φ (smoothWindow N) w‖
  rcases eq_or_lt_of_le (norm_nonneg (phiTransform φ (smoothWindow N) w)) with hM0 | hMpos
  · rw [show M = 0 from hM0.symm, mul_zero]; positivity
  · set A := 1 + ‖w‖ ^ 2
    have hApos : 0 < A := by positivity
    have h1 : A ^ (1 / 2 : ℝ) * M ≤ 156 :=
      (phiTransform_smoothWindow_order1_bound hN w φ).trans (by norm_num)
    have h2 : A * M ≤ 156 * (N : ℝ) := phiTransform_smoothWindow_order2_bound hN w φ
    have h2η : 0 ≤ 2 - η := sub_nonneg.mpr hη.2
    have hη1 : 0 ≤ η - 1 := sub_nonneg.mpr hη.1.le
    have hident :
        A ^ (η / 2) * M = (A ^ (1 / 2 : ℝ) * M) ^ (2 - η) * (A * M) ^ (η - 1) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hApos.le _) hMpos.le,
        Real.mul_rpow hApos.le hMpos.le, ← Real.rpow_mul hApos.le]
      calc A ^ (η / 2) * M
          = A ^ ((1 / 2 : ℝ) * (2 - η) + (η - 1)) * M ^ ((2 - η) + (η - 1)) := by
            rw [show (1 / 2 : ℝ) * (2 - η) + (η - 1) = η / 2 by ring,
              show (2 - η) + (η - 1) = 1 by ring, Real.rpow_one]
        _ = (A ^ ((1 / 2 : ℝ) * (2 - η)) * A ^ (η - 1)) * (M ^ (2 - η) * M ^ (η - 1)) := by
            rw [Real.rpow_add hApos, Real.rpow_add hMpos]
        _ = A ^ ((1 / 2 : ℝ) * (2 - η)) * M ^ (2 - η) * (A ^ (η - 1) * M ^ (η - 1)) := by ring
    rw [hident]
    calc (A ^ (1 / 2 : ℝ) * M) ^ (2 - η) * (A * M) ^ (η - 1)
        ≤ (156 : ℝ) ^ (2 - η) * (156 * (N : ℝ)) ^ (η - 1) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) h1 h2η)
            (Real.rpow_le_rpow (by positivity) h2 hη1) (by positivity) (by positivity)
      _ = ((156 : ℝ) ^ (2 - η) * (156 : ℝ) ^ (η - 1)) * (N : ℝ) ^ (η - 1) := by
          rw [Real.mul_rpow (by norm_num) hNpos.le]; ring
      _ = 156 * (N : ℝ) ^ (η - 1) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 156),
            show (2 - η) + (η - 1) = 1 by ring, Real.rpow_one]

/-- For every `N ≥ 1` and `η ∈ (1, 2]`, the window `smoothWindow N` belongs to `S_η(ℝ¹)`. -/
theorem isRegularCutoff_smoothWindow {N : ℕ} (hN : 0 < N) {η : ℝ}
    (hη : η ∈ Set.Ioc (1 : ℝ) 2) : IsRegularCutoff η (smoothWindow N) := by
  rw [isRegularCutoff_iff]
  refine ⟨continuous_smoothWindow N, ⟨156 * (N : ℝ) ^ (η - 1), ?_⟩⟩
  rintro _ ⟨⟨w, φ⟩, rfl⟩
  rw [kappaWeight_def]
  exact kappaWeight_smoothWindow_le hN hη w φ

/-- Uniform regularity-norm growth bound for the smooth window family: there is a universal
constant `C > 0` such that `κ_η(χ^{(N)}) ≤ C * N^{η - 1}` for all `N ≥ 1` and `η ∈ (1, 2]`. -/
theorem exists_kappaNorm_smoothWindow_bound :
    ∃ C > 0, ∀ (N : ℕ), 0 < N → ∀ η ∈ Set.Ioc (1 : ℝ) 2,
      kappaNorm η (smoothWindow N) ≤ C * (N : ℝ) ^ (η - 1) :=
  ⟨156, by norm_num, fun _ hN _ hη ↦
    kappaNorm_le_of_forall fun w φ ↦ kappaWeight_smoothWindow_le hN hη w φ⟩

end Papers.arxiv_2306_11119
