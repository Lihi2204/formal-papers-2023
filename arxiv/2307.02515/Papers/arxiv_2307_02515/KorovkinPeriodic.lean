module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Second Korovkin Approximation Theorem on Continuous `2π`-Periodic Functions

This module formalizes Section 2 (Lemma 2.6 and Theorem 2.7) of
`main.tex` (`arXiv:2307.02515v1`), establishing quantitative
trigonometric Korovkin bounds on the Banach lattice `C(AddCircle (2 * Real.pi), ℝ)` of continuous
`2π`-periodic real-valued functions and deducing the second Korovkin approximation theorem for
any linear summability method preserving relaxed norm inequalities or relaxed order-inequalities.

## Main declarations

* `Papers.arxiv_2307_02515.periodicOne`, `Papers.arxiv_2307_02515.periodicCos`,
  `Papers.arxiv_2307_02515.periodicSin`: the three trigonometric test functions `1`, `cos`, and
  `sin` in `C(AddCircle (2 * Real.pi), ℝ)`.
* `Papers.arxiv_2307_02515.trigKernel`, `Papers.arxiv_2307_02515.trigKernel_nonneg`,
  `Papers.arxiv_2307_02515.trigKernel_eq_zero_iff`,
  `Papers.arxiv_2307_02515.apply_trigKernel_eq`: the trigonometric Korovkin auxiliary kernel
  `t ↦ (1 - cos (x - t)) / 2 = sin ((x - t) / 2) ^ 2` and its operator expansion.
* `Papers.arxiv_2307_02515.abs_apply_sub_le_korovkin_periodic`,
  `Papers.arxiv_2307_02515.norm_apply_sub_le_korovkin_periodic`: quantitative pointwise and
  uniform-norm Korovkin estimates (Lemma 2.6, with explicit `+ ε` slack and individual absolute
  values).
* `Papers.arxiv_2307_02515.korovkin_periodic_of_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.korovkin_periodic_of_preservesRelaxedOrderInequalities`,
  `Papers.arxiv_2307_02515.korovkin_periodic_iff`: the second Korovkin theorem for
  inequality-preserving and order-inequality-preserving summability methods (Theorem 2.7), together
  with instantiations for uniform norm convergence and `I`-convergence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 2,
lines 303–326, and Section 3 instantiations):
* Trigonometric test functions and auxiliary kernel (lines 303–306): `periodicOne`,
  `periodicCos`, `periodicSin`, `trigKernel`.
* Lemma 2.6 (lines 304–316): `abs_apply_sub_le_korovkin_periodic`,
  `order_sub_le_korovkin_periodic`, `norm_apply_sub_le_korovkin_periodic`.
* Theorem 2.7 (lines 318–325): `korovkin_periodic_of_preservesRelaxedInequalities`,
  `korovkin_periodic_of_preservesRelaxedOrderInequalities`, `korovkin_periodic_iff`.

## Formalization Notes

In `arXiv:2307.02515v1`, Lemma 2.6 states
`|L_n(f)(x) - f(x)| < C |L_n(1)(x) - x + L_n(cos(t))(x) - cos(x) + L_n(sin(t))(x) - sin(x)|`
without an `+ ε` modulus-of-continuity slack, with `x` in place of `1` in `L_n(1)(x) - 1`, and
with a single outer absolute value instead of individual absolute values on the three test-function
errors. Those omissions fail already for `L_n = id` and non-constant `f` (where the right-hand
side is `0` while `|f(x) - f(x)| = 0` cannot satisfy strict `< 0`, and for `L_n f = f + c` with
small perturbation `ε > 0` requires the additive `+ ε` term). Lemma 2.6 is formalized here in its
standard quantitative form with `+ ε` and individual absolute values.
-/

@[expose] public section

namespace Papers.arxiv_2307_02515

open Filter Set
open scoped Topology

local instance instFactPosTwoMulPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Trigonometric Test Functions on `AddCircle (2 * Real.pi)` -/

section TestFunctions

/-- The constant function `1` in `C(AddCircle (2 * Real.pi), ℝ)`. -/
noncomputable def periodicOne : C(AddCircle (2 * Real.pi), ℝ) := 1

/-- Definitional unfolding of `periodicOne`. -/
lemma periodicOne_def : periodicOne = 1 := rfl

/-- Pointwise evaluation of `periodicOne`. -/
@[simp, grind =]
lemma periodicOne_apply (x : AddCircle (2 * Real.pi)) : periodicOne x = 1 := rfl

/-- The `2π`-periodic cosine function lifted to `C(AddCircle (2 * Real.pi), ℝ)`. -/
noncomputable def periodicCos : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨AddCircle.liftIco (2 * Real.pi) 0 Real.cos,
    AddCircle.liftIco_zero_continuous (by simp) Real.continuous_cos.continuousOn⟩

/-- Definitional unfolding of `periodicCos`. -/
lemma periodicCos_def :
    periodicCos =
      ⟨AddCircle.liftIco (2 * Real.pi) 0 Real.cos,
        AddCircle.liftIco_zero_continuous (by simp) Real.continuous_cos.continuousOn⟩ := rfl

/-- Evaluation of `periodicCos` at the quotient image `(t : AddCircle (2 * Real.pi))`. -/
@[simp, grind =]
theorem periodicCos_coe (t : ℝ) : periodicCos (t : AddCircle (2 * Real.pi)) = Real.cos t := by
  obtain ⟨s, hs, hst⟩ := by
    simpa only [mem_image, zero_add] using
      (AddCircle.coe_image_Ico_eq (2 * Real.pi) 0 ▸ mem_univ (t : AddCircle (2 * Real.pi)))
  have hmem : t - s ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hst.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hts : t = s + (k : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hk
    linarith
  rw [← hst, periodicCos_def, ContinuousMap.coe_mk,
    AddCircle.liftIco_zero_coe_apply (p := 2 * Real.pi) (by simpa using hs), hts,
    Real.cos_add_int_mul_two_pi]

/-- The `2π`-periodic sine function lifted to `C(AddCircle (2 * Real.pi), ℝ)`. -/
noncomputable def periodicSin : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨AddCircle.liftIco (2 * Real.pi) 0 Real.sin,
    AddCircle.liftIco_zero_continuous (by simp) Real.continuous_sin.continuousOn⟩

/-- Definitional unfolding of `periodicSin`. -/
lemma periodicSin_def :
    periodicSin =
      ⟨AddCircle.liftIco (2 * Real.pi) 0 Real.sin,
        AddCircle.liftIco_zero_continuous (by simp) Real.continuous_sin.continuousOn⟩ := rfl

/-- Evaluation of `periodicSin` at the quotient image `(t : AddCircle (2 * Real.pi))`. -/
@[simp, grind =]
theorem periodicSin_coe (t : ℝ) : periodicSin (t : AddCircle (2 * Real.pi)) = Real.sin t := by
  obtain ⟨s, hs, hst⟩ := by
    simpa only [mem_image, zero_add] using
      (AddCircle.coe_image_Ico_eq (2 * Real.pi) 0 ▸ mem_univ (t : AddCircle (2 * Real.pi)))
  have hmem : t - s ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hst.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hts : t = s + (k : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hk
    linarith
  rw [← hst, periodicSin_def, ContinuousMap.coe_mk,
    AddCircle.liftIco_zero_coe_apply (p := 2 * Real.pi) (by simpa using hs), hts,
    Real.sin_add_int_mul_two_pi]

/-- Pointwise bound `|periodicCos x| ≤ 1`. -/
theorem abs_periodicCos_le_one (x : AddCircle (2 * Real.pi)) : |periodicCos x| ≤ 1 :=
  Quotient.inductionOn' x fun u ↦ by
    rw [periodicCos_coe]
    exact Real.abs_cos_le_one u

/-- Pointwise bound `|periodicSin x| ≤ 1`. -/
theorem abs_periodicSin_le_one (x : AddCircle (2 * Real.pi)) : |periodicSin x| ≤ 1 :=
  Quotient.inductionOn' x fun u ↦ by
    rw [periodicSin_coe]
    exact Real.abs_sin_le_one u

/-- Pythagorean identity `periodicCos x ^ 2 + periodicSin x ^ 2 = 1` on
`AddCircle (2 * Real.pi)`. -/
theorem periodicCos_sq_add_periodicSin_sq (x : AddCircle (2 * Real.pi)) :
    periodicCos x ^ 2 + periodicSin x ^ 2 = 1 :=
  Quotient.inductionOn' x fun u ↦ by
    rw [periodicCos_coe, periodicSin_coe]
    exact Real.cos_sq_add_sin_sq u

end TestFunctions

/-! ### Trigonometric Auxiliary Kernel -/

section TrigKernel

/-- The auxiliary trigonometric Korovkin test function centered at `x : AddCircle (2 * Real.pi)`:
`trigKernel x t = 1 / 2 - (cos x / 2) * cos t - (sin x / 2) * sin t = sin ((x - t) / 2) ^ 2`. -/
noncomputable def trigKernel (x : AddCircle (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℝ) :=
  (1 / 2 : ℝ) • 1 - (periodicCos x / 2) • periodicCos - (periodicSin x / 2) • periodicSin

/-- Definitional unfolding of `trigKernel`. -/
lemma trigKernel_def (x : AddCircle (2 * Real.pi)) :
    trigKernel x =
      (1 / 2 : ℝ) • 1 - (periodicCos x / 2) • periodicCos - (periodicSin x / 2) • periodicSin :=
  rfl

/-- Pointwise evaluation formula for `trigKernel`. -/
@[simp, grind =]
lemma trigKernel_apply (x t : AddCircle (2 * Real.pi)) :
    trigKernel x t =
      1 / 2 - (periodicCos x / 2) * periodicCos t - (periodicSin x / 2) * periodicSin t := by
  simp [trigKernel_def, smul_eq_mul]

/-- Half-angle sine-squared identity for `trigKernel` on real representatives. -/
theorem trigKernel_coe (u v : ℝ) :
    trigKernel (u : AddCircle (2 * Real.pi)) (v : AddCircle (2 * Real.pi)) =
      Real.sin ((u - v) / 2) ^ 2 := by
  rw [trigKernel_apply, periodicCos_coe, periodicCos_coe, periodicSin_coe, periodicSin_coe]
  have hcos_sub : Real.cos (u - v) = Real.cos u * Real.cos v + Real.sin u * Real.sin v :=
    Real.cos_sub u v
  have hcos_dbl : Real.cos (u - v) = 1 - 2 * Real.sin ((u - v) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((u - v) / 2)
    have hsq := Real.cos_sq_add_sin_sq ((u - v) / 2)
    have h2 : 2 * ((u - v) / 2) = u - v := by ring
    rw [h2] at h
    linarith
  linarith

/-- Nonnegativity of `trigKernel x t` for all `x, t : AddCircle (2 * Real.pi)`. -/
theorem trigKernel_nonneg (x t : AddCircle (2 * Real.pi)) : 0 ≤ trigKernel x t :=
  Quotient.inductionOn₂' x t fun u v ↦ by
    rw [trigKernel_coe]
    exact sq_nonneg _

/-- Exact vanishing characterization `trigKernel x t = 0 ↔ t = x`. -/
theorem trigKernel_eq_zero_iff (x t : AddCircle (2 * Real.pi)) : trigKernel x t = 0 ↔ t = x := by
  refine Quotient.inductionOn₂' x t fun u v ↦ ?_
  rw [trigKernel_coe, sq_eq_zero_iff, Real.sin_eq_zero_iff, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [neg_smul, zsmul_eq_mul]
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith

/-- Diagonal vanishing `trigKernel x x = 0`. -/
theorem trigKernel_self (x : AddCircle (2 * Real.pi)) : trigKernel x x = 0 :=
  (trigKernel_eq_zero_iff x x).mpr rfl

/-- Joint continuity of `(t, x) ↦ trigKernel x t` on the compact torus product. -/
theorem continuous_trigKernel_prod :
    Continuous fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ trigKernel p.2 p.1 := by
  simp only [trigKernel_apply]
  fun_prop

/-- Expansion of `L (trigKernel x) x` in terms of the errors on `1`, `periodicCos`, and
`periodicSin`. -/
theorem apply_trigKernel_eq
    (L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (x : AddCircle (2 * Real.pi)) :
    L (trigKernel x) x =
      (1 / 2) * (L 1 x - 1) - (periodicCos x / 2) * (L periodicCos x - periodicCos x) -
        (periodicSin x / 2) * (L periodicSin x - periodicSin x) := by
  have hlin :
      L (trigKernel x) x =
        (1 / 2) * L 1 x - (periodicCos x / 2) * L periodicCos x -
          (periodicSin x / 2) * L periodicSin x := by
    rw [trigKernel_def, map_sub, map_sub, map_smul, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdiag :
      1 / 2 - (periodicCos x / 2) * periodicCos x - (periodicSin x / 2) * periodicSin x = 0 := by
    simpa [trigKernel_apply] using trigKernel_self x
  linarith

/-- Pointwise bound on `|L (trigKernel x) x|` in terms of the three trigonometric test errors. -/
theorem abs_apply_trigKernel_le
    (L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (x : AddCircle (2 * Real.pi)) :
    |L (trigKernel x) x| ≤
      (1 / 2) *
        (|L 1 x - 1| + |L periodicCos x - periodicCos x| + |L periodicSin x - periodicSin x|) := by
  rw [apply_trigKernel_eq]
  have htri :
      |(1 / 2) * (L 1 x - 1) - (periodicCos x / 2) * (L periodicCos x - periodicCos x) -
          (periodicSin x / 2) * (L periodicSin x - periodicSin x)| ≤
        |(1 / 2) * (L 1 x - 1)| + |(periodicCos x / 2) * (L periodicCos x - periodicCos x)| +
          |(periodicSin x / 2) * (L periodicSin x - periodicSin x)| := by
    calc
      |(1 / 2) * (L 1 x - 1) - (periodicCos x / 2) * (L periodicCos x - periodicCos x) -
          (periodicSin x / 2) * (L periodicSin x - periodicSin x)| ≤
        |(1 / 2) * (L 1 x - 1) - (periodicCos x / 2) * (L periodicCos x - periodicCos x)| +
          |(periodicSin x / 2) * (L periodicSin x - periodicSin x)| := abs_sub _ _
      _ ≤ |(1 / 2) * (L 1 x - 1)| + |(periodicCos x / 2) * (L periodicCos x - periodicCos x)| +
          |(periodicSin x / 2) * (L periodicSin x - periodicSin x)| := by
        gcongr
        exact abs_sub _ _
  have h1 : |(1 / 2) * (L 1 x - 1)| = (1 / 2) * |L 1 x - 1| := by
    rw [abs_mul, abs_of_pos one_half_pos]
  have hcos :
      |(periodicCos x / 2) * (L periodicCos x - periodicCos x)| ≤
        (1 / 2) * |L periodicCos x - periodicCos x| := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_periodicCos_le_one x) zero_le_two) (abs_nonneg _)
  have hsin :
      |(periodicSin x / 2) * (L periodicSin x - periodicSin x)| ≤
        (1 / 2) * |L periodicSin x - periodicSin x| := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_periodicSin_le_one x) zero_le_two) (abs_nonneg _)
  linarith

end TrigKernel

/-! ### Quantitative Trigonometric Korovkin Bounds (Lemma 2.6) -/

section QuantitativeKorovkin

private noncomputable def trigKernelPair
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  trigKernel p.2 p.1

private lemma exists_trigKernel_domination (f : C(AddCircle (2 * Real.pi), ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K > 0, ∀ x t : AddCircle (2 * Real.pi), |f t - f x| ≤ ε / 2 + K * trigKernel x t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  have hS_comp :
      IsCompact {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) | δ ≤ dist p.1 p.2} :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  by_cases hS_ne :
      {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) | δ ≤ dist p.1 p.2}.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hS_comp.exists_isMinOn (f := trigKernelPair) hS_ne continuous_trigKernel_prod.continuousOn
    have hp₀_dist : δ ≤ dist p₀.1 p₀.2 := hp₀_mem
    have hm_nonneg : 0 ≤ trigKernelPair p₀ := trigKernel_nonneg p₀.2 p₀.1
    have hm_ne : trigKernelPair p₀ ≠ 0 := by
      intro hm0
      have hp_eq : p₀.1 = p₀.2 := (trigKernel_eq_zero_iff p₀.2 p₀.1).mp hm0
      rw [hp_eq, dist_self] at hp₀_dist
      linarith
    generalize hm : trigKernelPair p₀ = m at hm_nonneg hm_ne hp₀_min
    have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg hm_ne.symm
    refine ⟨max 1 (2 * ‖f‖ / m), by positivity, fun x t ↦ ?_⟩
    by_cases htx : dist t x < δ
    · have hlt : |f t - f x| < ε / 2 := by
        simpa [Real.dist_eq] using hδ htx
      have hnonneg : 0 ≤ max 1 (2 * ‖f‖ / m) * trigKernel x t :=
        mul_nonneg (by positivity) (trigKernel_nonneg x t)
      linarith
    · have hp_mem :
          (t, x) ∈ {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) | δ ≤ dist p.1 p.2} :=
        not_lt.mp htx
      have hm_le : m ≤ trigKernel x t := by
        have hmin : trigKernelPair p₀ ≤ trigKernelPair (t, x) := hp₀_min hp_mem
        rwa [hm] at hmin
      have hf_osc : |f t - f x| ≤ 2 * ‖f‖ := by
        calc
          |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm t) (f.norm_coe_le_norm x)
          _ = 2 * ‖f‖ := by ring
      have hdiv : 1 ≤ trigKernel x t / m := (one_le_div hm_pos).mpr hm_le
      have hscale : 2 * ‖f‖ ≤ max 1 (2 * ‖f‖ / m) * trigKernel x t := by
        calc
          2 * ‖f‖ = (2 * ‖f‖) * 1 := by ring
          _ ≤ (2 * ‖f‖) * (trigKernel x t / m) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (2 * ‖f‖ / m) * trigKernel x t := by ring
          _ ≤ max 1 (2 * ‖f‖ / m) * trigKernel x t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (trigKernel_nonneg x t)
      linarith
  · refine ⟨1, zero_lt_one, fun x t ↦ ?_⟩
    have htx : dist t x < δ := by
      by_contra hnot
      exact hS_ne ⟨(t, x), not_lt.mp hnot⟩
    have hlt : |f t - f x| < ε / 2 := by
      simpa [Real.dist_eq] using hδ htx
    have hnonneg : 0 ≤ (1 : ℝ) * trigKernel x t := mul_nonneg zero_le_one (trigKernel_nonneg x t)
    linarith

/-- Quantitative pointwise trigonometric Korovkin estimate (Lemma 2.6, pointwise form): for every
`f : C(AddCircle (2 * Real.pi), ℝ)` and `ε > 0`, there exists `C > 0` (independent of `L` and `x`)
such that for every positive linear operator `L` and `x : AddCircle (2 * Real.pi)`,
`|L f x - f x| ≤ ε + C * (|L 1 x - 1| + |L periodicCos x - periodicCos x| +
|L periodicSin x - periodicSin x|)`. -/
theorem abs_apply_sub_le_korovkin_periodic (f : C(AddCircle (2 * Real.pi), ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
        (x : AddCircle (2 * Real.pi)),
        |L f x - f x| ≤
          ε +
            C *
              (|L 1 x - 1| + |L periodicCos x - periodicCos x| +
                |L periodicSin x - periodicSin x|) := by
  obtain ⟨K, hK, hdom⟩ := exists_trigKernel_domination f hε
  refine ⟨ε / 2 + ‖f‖ + K / 2, by positivity, fun L x ↦ ?_⟩
  have hpt :
      |f - f x • (1 : C(AddCircle (2 * Real.pi), ℝ))| ≤ (ε / 2) • 1 + K • trigKernel x :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |f t - f x * 1| ≤ (ε / 2) * 1 + K * trigKernel x t
      simpa using hdom x t
  have hL : |L (f - f x • 1) x| ≤ (ε / 2) * L 1 x + K * L (trigKernel x) x := by
    calc
      |L (f - f x • 1) x| ≤ L ((ε / 2) • 1 + K • trigKernel x) x :=
        (L.abs_apply_le_apply_abs _ x).trans (L.monotone hpt x)
      _ = (ε / 2) * L 1 x + K * L (trigKernel x) x := by
        rw [map_add, map_smul, map_smul]
        simp [smul_eq_mul]
  have hsplit : L f x - f x = f x * (L 1 x - 1) + L (f - f x • 1) x := by
    rw [map_sub, map_smul]
    simp [smul_eq_mul]
    ring
  have hL1 : L 1 x ≤ 1 + |L 1 x - 1| := by
    linarith [le_abs_self (L 1 x - 1)]
  have hLk :
      L (trigKernel x) x ≤
        (1 / 2) *
          (|L 1 x - 1| + |L periodicCos x - periodicCos x| +
            |L periodicSin x - periodicSin x|) :=
    (le_abs_self _).trans (abs_apply_trigKernel_le L x)
  set E : ℝ :=
    |L 1 x - 1| + |L periodicCos x - periodicCos x| + |L periodicSin x - periodicSin x|
  have hE1 : |L 1 x - 1| ≤ E := by
    have ha : 0 ≤ |L periodicCos x - periodicCos x| := abs_nonneg _
    have hb : 0 ≤ |L periodicSin x - periodicSin x| := abs_nonneg _
    linarith
  have hfx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
  calc
    |L f x - f x| ≤ |f x * (L 1 x - 1)| + |L (f - f x • 1) x| := by
      rw [hsplit]
      exact abs_add_le _ _
    _ ≤ ‖f‖ * |L 1 x - 1| + ((ε / 2) * L 1 x + K * L (trigKernel x) x) := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hfx (abs_nonneg _)) hL
    _ ≤ ‖f‖ * E + ((ε / 2) * (1 + E) + K * ((1 / 2) * E)) := by
      gcongr
      linarith
    _ = ε / 2 + (ε / 2 + ‖f‖ + K / 2) * E := by ring
    _ ≤ ε + (ε / 2 + ‖f‖ + K / 2) * E := by linarith

/-- Two-sided order-inequality form of Lemma 2.6 in the Banach lattice
`C(AddCircle (2 * Real.pi), ℝ)`. -/
theorem order_sub_le_korovkin_periodic (f : C(AddCircle (2 * Real.pi), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : C(AddCircle (2 * Real.pi), ℝ)) (C : ℝ),
      ‖u‖ ≤ ε ∧ 0 < C ∧
        ∀ L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ),
          -(u +
              C •
                (|L 1 - 1| + |L periodicCos - periodicCos| +
                  |L periodicSin - periodicSin|)) ≤
              L f - f ∧
            L f - f ≤
              u +
                C •
                  (|L 1 - 1| + |L periodicCos - periodicCos| +
                    |L periodicSin - periodicSin|) := by
  obtain ⟨C, hC, habs⟩ := abs_apply_sub_le_korovkin_periodic f hε
  refine ⟨ε • (1 : C(AddCircle (2 * Real.pi), ℝ)), C, ?_, hC, fun L ↦ ?_⟩
  · rw [ContinuousMap.norm_le _ hε.le]
    intro x
    simp [abs_of_pos hε]
  · have hpt :
        ∀ x : AddCircle (2 * Real.pi),
          |(L f - f) x| ≤
            (ε • (1 : C(AddCircle (2 * Real.pi), ℝ)) +
              C •
                (|L 1 - 1| + |L periodicCos - periodicCos| +
                  |L periodicSin - periodicSin|)) x := by
      intro x
      simpa only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.abs_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using habs L x
    exact ⟨ContinuousMap.le_def.mpr fun x ↦ (abs_le.mp (hpt x)).1,
      ContinuousMap.le_def.mpr fun x ↦ (abs_le.mp (hpt x)).2⟩

/-- Quantitative uniform-norm trigonometric Korovkin estimate (Lemma 2.6, norm form): for every
`f : C(AddCircle (2 * Real.pi), ℝ)` and `ε > 0`, there exists `C > 0` (independent of `L`) such
that for every positive linear operator `L`,
`‖L f - f‖ ≤ ε + C * (‖L 1 - 1‖ + ‖L periodicCos - periodicCos‖ +
‖L periodicSin - periodicSin‖)`. -/
theorem norm_apply_sub_le_korovkin_periodic (f : C(AddCircle (2 * Real.pi), ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0,
      ∀ L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ),
        ‖L f - f‖ ≤
          ε +
            C *
              (‖L 1 - 1‖ + ‖L periodicCos - periodicCos‖ +
                ‖L periodicSin - periodicSin‖) := by
  obtain ⟨C, hC, habs⟩ := abs_apply_sub_le_korovkin_periodic f hε
  refine ⟨C, hC, fun L ↦ ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : |L 1 x - 1| ≤ ‖L 1 - 1‖ := (L 1 - 1).norm_coe_le_norm x
  have hcos : |L periodicCos x - periodicCos x| ≤ ‖L periodicCos - periodicCos‖ :=
    (L periodicCos - periodicCos).norm_coe_le_norm x
  have hsin : |L periodicSin x - periodicSin x| ≤ ‖L periodicSin - periodicSin‖ :=
    (L periodicSin - periodicSin).norm_coe_le_norm x
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 hcos) hsin) hC.le
  linarith [habs L x]

end QuantitativeKorovkin

/-! ### Second Korovkin Theorem for Summability Methods (Theorem 2.7) -/

section KorovkinPeriodicTheorem

/-- Second Korovkin theorem for any summability method preserving relaxed norm inequalities
(Theorem 2.7, inequality-preservation case). -/
theorem korovkin_periodic_of_preservesRelaxedInequalities
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)}
    (hR : R.PreservesRelaxedInequalities)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (h1 : R.ConvergesTo (fun n ↦ L n 1) 1)
    (hsin : R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin)
    (hcos : R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos)
    (f : C(AddCircle (2 * Real.pi), ℝ)) :
    R.ConvergesTo (fun n ↦ L n f) f := by
  refine hR (fun ε hε ↦ ?_) h1 hcos hsin
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_periodic f hε
  exact ⟨C, hC, fun n ↦ hbound (L n)⟩

/-- Second Korovkin theorem for any summability method preserving relaxed order-inequalities
(Theorem 2.7, order-inequality-preservation case). -/
theorem korovkin_periodic_of_preservesRelaxedOrderInequalities
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)}
    (hR : R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (h1 : R.ConvergesTo (fun n ↦ L n 1) 1)
    (hsin : R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin)
    (hcos : R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos)
    (f : C(AddCircle (2 * Real.pi), ℝ)) :
    R.ConvergesTo (fun n ↦ L n f) f := by
  refine hR (fun ε hε ↦ ?_) h1 hcos hsin
  obtain ⟨u, C, hu, hC, hbound⟩ := order_sub_le_korovkin_periodic f hε
  exact ⟨u, C, hu, hC, fun n ↦ hbound (L n)⟩

/-- Theorem 2.7 (Second Korovkin theorem via summability methods): if `R` is a linear summability
method on `C(AddCircle (2 * Real.pi), ℝ)` preserving relaxed norm inequalities or relaxed
order-inequalities, then a sequence `(L_n)` of positive linear operators `R`-converges to the
identity on all of `C(AddCircle (2 * Real.pi), ℝ)` if and only if it `R`-converges on the three
test functions `1`, `sin`, and `cos`. -/
theorem korovkin_periodic_iff
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)}
    (hR : R.PreservesRelaxedInequalities ∨ R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n 1) 1 ∧
        R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos := by
  refine ⟨fun h ↦ ⟨h 1, h periodicSin, h periodicCos⟩, ?_⟩
  rintro ⟨h1, hsin, hcos⟩ f
  rcases hR with hnorm | hord
  · exact korovkin_periodic_of_preservesRelaxedInequalities hnorm L h1 hsin hcos f
  · exact korovkin_periodic_of_preservesRelaxedOrderInequalities hord L h1 hsin hcos f

/-- Classical second Korovkin theorem for ordinary uniform convergence on
`C(AddCircle (2 * Real.pi), ℝ)`. -/
theorem korovkin_periodic_norm
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ), Tendsto (fun n ↦ L n f) atTop (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ L n periodicSin) atTop (𝓝 periodicSin) ∧
        Tendsto (fun n ↦ L n periodicCos) atTop (𝓝 periodicCos) :=
  korovkin_periodic_iff
    (Or.inl (normSummabilityMethod_preservesRelaxedInequalities C(AddCircle (2 * Real.pi), ℝ))) L

/-- Second Korovkin theorem for `I`-convergence on `C(AddCircle (2 * Real.pi), ℝ)` for any proper
ideal `I : Order.Ideal (Set ℕ)`. -/
theorem korovkin_periodic_ideal (I : Order.Ideal (Set ℕ)) [I.IsProper]
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n f) f) ↔
      (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_iff (Or.inl (idealSummabilityMethod_preservesRelaxedInequalities I)) L

end KorovkinPeriodicTheorem

end Papers.arxiv_2307_02515
