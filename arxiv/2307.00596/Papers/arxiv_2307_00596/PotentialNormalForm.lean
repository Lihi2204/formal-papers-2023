module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Normal-Form Existence, Uniqueness, Taylor Series, and Equivalence Classification

Formalization of the Section 2.1 Lemma on existence, uniqueness, Taylor expansion, and scale
reduction of the `\lambda`-normal form for generic-minimum analytic potentials, together with the
equivalence-class characterization by the normalized Taylor invariants `{k_j}_{j \ge 4}` from
Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno, *On the role of the integrable Toda model
in one-dimensional molecular dynamics* (`arXiv:2307.00596v1`), Section 2.1.

## Main declarations

- **Normal-form reduction**: `normalizerTransform_smul_eq_lambdaNormalForm`,
  `isAffinePotentialEquiv_lambdaNormalForm`, `isLambdaNormalForm_lambdaNormalForm`,
  `unique_normalizer_of_isLambdaNormalForm`, `iteratedDeriv_lambdaNormalForm_zero`,
  `analyticAt_lambdaNormalForm`, `hasSum_lambdaNormalForm_sub`.
- **Scale reduction**: `iteratedDeriv_scaleReduced`, `potentialInvariantCoeff_scaleReduced`,
  `lambdaNormalForm_scaleReduced`, `lambdaNormalForm_scaleReduced_printed_eq`.
- **Equivalence-class invariants**: `potentialInvariantCoeff_eq_of_isLocalAffinePotentialEquiv`,
  `isLocalAffinePotentialEquiv_iff_forall_potentialInvariantCoeff_eq`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.1 Lemma: `normalizerTransform_smul_eq_lambdaNormalForm`,
  `isLambdaNormalForm_lambdaNormalForm`, `hasSum_lambdaNormalForm_sub`,
  `potentialInvariantCoeff_scaleReduced`, `lambdaNormalForm_scaleReduced`.
- Section 2.1 Remark (lines 407–410):
  `isLocalAffinePotentialEquiv_iff_forall_potentialInvariantCoeff_eq`.

## Formalization Notes

In `arXiv:2307.00596v1`, Eq. `(9)` omits `\lambda` in the rescaled argument
and `\lambda^2` in the denominator, yielding `lambdaNormalForm 1 g 1` with third derivative `1` at
`0` (`lambdaNormalForm_scaleReduced_printed_eq`); `lambdaNormalForm_scaleReduced` retains `\lambda`
and `\lambda^2`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

section NormalFormProofs

/-- The explicit normalizer acts on `f` to produce `lambdaNormalForm lam f a`. -/
theorem normalizerTransform_smul_eq_lambdaNormalForm (lam : ℝ) (f : ℝ → ℝ) (a : ℝ)
    (hlam : lam ≠ 0) (hf : IsGenericMinimumAt f a) :
    normalizerTransform lam f a hlam hf • f = lambdaNormalForm lam f a := by
  ext ξ
  simp only [affinePotentialTransform_smul_apply, normalizerTransform_scale,
    normalizerTransform_shift, normalizerTransform_argScale, normalizerTransform_argShift,
    lambdaNormalForm_def]
  have harg : lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a * ξ + a =
      a + lam * iteratedDeriv 2 f a * ξ / iteratedDeriv 3 f a := by ring
  rw [harg]
  ring

/-- `f` is globally affine-equivalent to `lambdaNormalForm lam f a`. -/
theorem isAffinePotentialEquiv_lambdaNormalForm (lam : ℝ) (f : ℝ → ℝ) (a : ℝ)
    (hlam : lam ≠ 0) (hf : IsGenericMinimumAt f a) :
    IsAffinePotentialEquiv f (lambdaNormalForm lam f a) :=
  isAffinePotentialEquiv_iff.mpr
    ⟨normalizerTransform lam f a hlam hf,
      normalizerTransform_smul_eq_lambdaNormalForm lam f a hlam hf⟩

/-- `lambdaNormalForm lam f a` satisfies the $\lambda$-normal form conditions at `0`. -/
theorem isLambdaNormalForm_lambdaNormalForm (lam : ℝ) (f : ℝ → ℝ) (a : ℝ)
    (hlam : lam ≠ 0) (hf : IsGenericMinimumAt f a) :
    IsLambdaNormalForm (lambdaNormalForm lam f a) lam := by
  rw [← normalizerTransform_smul_eq_lambdaNormalForm lam f a hlam hf]
  set g := normalizerTransform lam f a hlam hf
  have hg_arg : g.argScale * 0 + g.argShift = a := by simp [g]
  have h2 : iteratedDeriv 2 f a ≠ 0 := hf.iteratedDeriv_two_ne_zero
  have h3 : iteratedDeriv 3 f a ≠ 0 := hf.iteratedDeriv_three_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [g, affinePotentialTransform_smul_apply, normalizerTransform_scale,
      normalizerTransform_shift, normalizerTransform_argScale, normalizerTransform_argShift,
      mul_zero, zero_add]
    field_simp [hlam, h2, h3]; ring
  · rw [deriv_smul_affinePotentialTransform, hg_arg, hf.deriv_eq_zero, mul_zero]
  · rw [iteratedDeriv_smul_affinePotentialTransform (by decide), hg_arg]
    simp only [g, normalizerTransform_scale, normalizerTransform_argScale]
    field_simp [hlam, h2, h3]
  · rw [iteratedDeriv_smul_affinePotentialTransform (by decide), hg_arg]
    simp only [g, normalizerTransform_scale, normalizerTransform_argScale]
    field_simp [hlam, h2, h3]

/-- Uniqueness of the normalizer among affine transformations with `g.argShift = a`. -/
theorem unique_normalizer_of_isLambdaNormalForm {lam : ℝ} (hlam : lam ≠ 0)
    {f : ℝ → ℝ} {a : ℝ} (hf : IsGenericMinimumAt f a)
    {g : AffinePotentialTransform} (hshift : g.argShift = a)
    (hnorm : IsLambdaNormalForm (g • f) lam) :
    g = normalizerTransform lam f a hlam hf := by
  have h2_val : g.scale * g.argScale ^ 2 * iteratedDeriv 2 f a = 1 := by
    have h := hnorm.iteratedDeriv_two_zero
    rwa [iteratedDeriv_smul_affinePotentialTransform (by decide), mul_zero, zero_add, hshift] at h
  have h3_val : g.scale * g.argScale ^ 3 * iteratedDeriv 3 f a = lam := by
    have h := hnorm.iteratedDeriv_three_zero
    rwa [iteratedDeriv_smul_affinePotentialTransform (by decide), mul_zero, zero_add, hshift] at h
  have h0_val : g.scale * f a + g.shift = 0 := by
    have h := hnorm.apply_zero
    rwa [affinePotentialTransform_smul_apply, mul_zero, zero_add, hshift] at h
  have h3ne : iteratedDeriv 3 f a ≠ 0 := hf.iteratedDeriv_three_ne_zero
  have hC : g.argScale = lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a := by
    have hratio : g.argScale * iteratedDeriv 3 f a = lam * iteratedDeriv 2 f a := by
      have hlhs :
          (g.scale * g.argScale ^ 2 * iteratedDeriv 2 f a) * (g.argScale * iteratedDeriv 3 f a) =
            (g.scale * g.argScale ^ 3 * iteratedDeriv 3 f a) * iteratedDeriv 2 f a := by ring
      rw [h2_val, h3_val, one_mul] at hlhs
      exact hlhs
    exact (eq_div_iff h3ne).2 hratio
  have hA : g.scale = (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)⁻¹ := by
    rw [hC] at h2_val
    have hdenom : (lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a) ^ 2 * iteratedDeriv 2 f a =
        lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2 := by ring
    rw [mul_assoc, hdenom] at h2_val
    exact eq_inv_of_mul_eq_one_left h2_val
  have hB : g.shift = -f a / (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2) := by
    have : g.shift = -g.scale * f a := by linarith
    rw [this, hA]
    ring
  ext <;> simp [hA, hB, hC, hshift]

/-- Higher derivatives of `lambdaNormalForm lam f a` at `0` (`j ≥ 2`). -/
theorem iteratedDeriv_lambdaNormalForm_zero {lam : ℝ} (hlam : lam ≠ 0)
    {f : ℝ → ℝ} {a : ℝ} (hf : IsGenericMinimumAt f a) {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j (lambdaNormalForm lam f a) 0 =
      potentialInvariantCoeff f a j * lam ^ (j - 2) := by
  rw [← normalizerTransform_smul_eq_lambdaNormalForm lam f a hlam hf,
    iteratedDeriv_smul_affinePotentialTransform (le_trans (by decide) hj)]
  simp only [normalizerTransform_scale, normalizerTransform_argScale,
    normalizerTransform_argShift, mul_zero, zero_add]
  have h2ne : iteratedDeriv 2 f a ≠ 0 := hf.iteratedDeriv_two_ne_zero
  have h3ne : iteratedDeriv 3 f a ≠ 0 := hf.iteratedDeriv_three_ne_zero
  rw [potentialInvariantCoeff_def]
  have hz2 : (iteratedDeriv 2 f a) ^ ((j : ℤ) - 3) =
      (iteratedDeriv 2 f a) ^ (j : ℤ) * (iteratedDeriv 2 f a)⁻¹ ^ (3 : ℤ) := by
    rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg, inv_zpow]
  have hz3 : (iteratedDeriv 3 f a) ^ ((j : ℤ) - 2) =
      (iteratedDeriv 3 f a) ^ (j : ℤ) * (iteratedDeriv 3 f a)⁻¹ ^ (2 : ℤ) := by
    rw [sub_eq_add_neg, zpow_add₀ h3ne, zpow_neg, inv_zpow]
  have hzlam : lam ^ (j - 2) = lam ^ j * lam⁻¹ ^ 2 := by
    have hadd : j = (j - 2) + 2 := (Nat.sub_add_cancel hj).symm
    conv_rhs => rw [hadd, pow_add]
    field_simp [hlam]
  rw [hz2, hz3, hzlam]
  norm_cast
  have hpow : (lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a) ^ j =
      lam ^ j * iteratedDeriv 2 f a ^ j / iteratedDeriv 3 f a ^ j := by ring
  rw [hpow]
  field_simp [hlam, h2ne, h3ne]

/-- `lambdaNormalForm lam f a` is real-analytic at `0`. -/
theorem analyticAt_lambdaNormalForm (lam : ℝ) {f : ℝ → ℝ} {a : ℝ}
    (hlam : lam ≠ 0) (hf : IsGenericMinimumAt f a) :
    AnalyticAt ℝ (lambdaNormalForm lam f a) 0 := by
  rw [← normalizerTransform_smul_eq_lambdaNormalForm lam f a hlam hf,
    analyticAt_smul_iff (a₁ := a) (by simp)]
  exact hf.analyticAt

/-- Taylor series expansion of `lambdaNormalForm lam f a` around the origin. -/
theorem hasSum_lambdaNormalForm_sub {lam : ℝ} (hlam : lam ≠ 0)
    {f : ℝ → ℝ} {a : ℝ} (hf : IsGenericMinimumAt f a) :
    ∀ᶠ ξ in 𝓝 (0 : ℝ),
      HasSum (fun m : ℕ ↦
        potentialInvariantCoeff f a (m + 4) * lam ^ (m + 2) * ξ ^ (m + 4) /
          ((m + 4).factorial : ℝ))
        (lambdaNormalForm lam f a ξ - (ξ ^ 2 / 2 + lam * ξ ^ 3 / 6)) := by
  have han : AnalyticAt ℝ (lambdaNormalForm lam f a) 0 :=
    analyticAt_lambdaNormalForm lam hlam hf
  have hfps := han.hasFPowerSeriesAt
  have hev := (hasFPowerSeriesAt_iff.mp hfps)
  have hnorm : IsLambdaNormalForm (lambdaNormalForm lam f a) lam :=
    isLambdaNormalForm_lambdaNormalForm lam f a hlam hf
  filter_upwards [hev] with ξ hξ
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hξ
  have hfin : ∑ i ∈ Finset.range 4,
      ξ ^ i * (iteratedDeriv i (lambdaNormalForm lam f a) 0 / (i.factorial : ℝ)) =
      ξ ^ 2 / 2 + lam * ξ ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, iteratedDeriv_zero, hnorm.apply_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, iteratedDeriv_one, hnorm.deriv_zero,
      Nat.factorial_one, hnorm.iteratedDeriv_two_zero, hnorm.iteratedDeriv_three_zero]
    norm_num
    ring
  have hshift : HasSum (fun m : ℕ ↦
      ξ ^ (m + 4) * (iteratedDeriv (m + 4) (lambdaNormalForm lam f a) 0 / ((m + 4).factorial : ℝ)))
      (lambdaNormalForm lam f a ξ - (ξ ^ 2 / 2 + lam * ξ ^ 3 / 6)) := by
    rw [← hfin]
    exact (hasSum_nat_add_iff' 4).mpr hξ
  refine hshift.congr_fun fun m ↦ ?_
  have hd : iteratedDeriv (m + 4) (lambdaNormalForm lam f a) 0 =
      potentialInvariantCoeff f a (m + 4) * lam ^ (m + 2) := by
    simpa [Nat.add_sub_cancel] using
      iteratedDeriv_lambdaNormalForm_zero hlam hf (j := m + 4) (by omega)
  rw [hd]
  ring

/-- Iterated derivative of a scaled potential `r ↦ c * g (r / a)` without extra smoothness
assumptions on `g` (via `TauCeti.iteratedDeriv_comp_mul_left`). -/
theorem iteratedDeriv_scaleReduced (c a : ℝ) (g : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    iteratedDeriv j (fun t ↦ c * g (t / a)) r = c * a⁻¹ ^ j * iteratedDeriv j g (r / a) := by
  have hfun : (fun t : ℝ ↦ c * g (t / a)) = fun t : ℝ ↦ c * g (a⁻¹ * t) := by
    ext t; simp [div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field]
  have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left j a⁻¹ g) r
  simp only [smul_eq_mul] at h
  rw [h, div_eq_inv_mul]
  ring

private lemma potentialInvariantCoeff_scale_helper {u v x y z : ℝ} {j : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (u * v ^ 2 * x) ^ ((j : ℤ) - 3) / (u * v ^ 3 * y) ^ ((j : ℤ) - 2) * (u * v ^ j * z) =
      x ^ ((j : ℤ) - 3) / y ^ ((j : ℤ) - 2) * z := by
  have hz2 : (u * v ^ 2 * x) ^ ((j : ℤ) - 3) =
      u ^ ((j : ℤ) - 3) * v ^ (2 * ((j : ℤ) - 3)) * x ^ ((j : ℤ) - 3) := by
    rw [mul_zpow, mul_zpow, ← zpow_natCast v 2, ← zpow_mul]; ring_nf
  have hz3 : (u * v ^ 3 * y) ^ ((j : ℤ) - 2) =
      u ^ ((j : ℤ) - 2) * v ^ (3 * ((j : ℤ) - 2)) * y ^ ((j : ℤ) - 2) := by
    rw [mul_zpow, mul_zpow, ← zpow_natCast v 3, ← zpow_mul]; ring_nf
  have hu_pow : u ^ ((j : ℤ) - 3) * u / u ^ ((j : ℤ) - 2) = 1 := by
    rw [show (j : ℤ) - 2 = ((j : ℤ) - 3) + 1 by ring, zpow_add₀ hu, zpow_one]; field_simp [hu]
  have hv_pow : v ^ (2 * ((j : ℤ) - 3)) * v ^ j / v ^ (3 * ((j : ℤ) - 2)) = 1 := by
    have hpow : v ^ (2 * ((j : ℤ) - 3)) * v ^ j = v ^ (3 * ((j : ℤ) - 2)) := by
      rw [← zpow_natCast v j, ← zpow_add₀ hv]; congr 1; ring
    rw [hpow, div_self (zpow_ne_zero _ hv)]
  rw [hz2, hz3]
  calc
    u ^ ((j : ℤ) - 3) * v ^ (2 * ((j : ℤ) - 3)) * x ^ ((j : ℤ) - 3) /
        (u ^ ((j : ℤ) - 2) * v ^ (3 * ((j : ℤ) - 2)) * y ^ ((j : ℤ) - 2)) * (u * v ^ j * z)
        = (u ^ ((j : ℤ) - 3) * u / u ^ ((j : ℤ) - 2)) *
          (v ^ (2 * ((j : ℤ) - 3)) * v ^ j / v ^ (3 * ((j : ℤ) - 2))) *
          (x ^ ((j : ℤ) - 3) / y ^ ((j : ℤ) - 2) * z) := by ring
    _ = 1 * 1 * (x ^ ((j : ℤ) - 3) / y ^ ((j : ℤ) - 2) * z) := by rw [hu_pow, hv_pow]
    _ = _ := by ring

/-- Scale invariance of `potentialInvariantCoeff`: the invariant coefficient of `t ↦ c * g (t / a)`
at `a` equals `potentialInvariantCoeff g 1 j` for `c ≠ 0` and `a ≠ 0`. -/
theorem potentialInvariantCoeff_scaleReduced {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (g : ℝ → ℝ) (j : ℕ) :
    potentialInvariantCoeff (fun t ↦ c * g (t / a)) a j = potentialInvariantCoeff g 1 j := by
  simp only [potentialInvariantCoeff_def, iteratedDeriv_scaleReduced, div_self ha]
  exact potentialInvariantCoeff_scale_helper hc (inv_ne_zero ha)

/-- Scale-reduced `\lambda`-normal form of `t ↦ c * g (t / a)` at `a` when `g 1 = -1`. -/
theorem lambdaNormalForm_scaleReduced {lam c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    {g : ℝ → ℝ} (hg1 : g 1 = -1) (ξ : ℝ) :
    lambdaNormalForm lam (fun t ↦ c * g (t / a)) a ξ =
      (g (1 + lam * iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1) + 1) /
        (lam ^ 2 * (iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2) := by
  simp only [lambdaNormalForm_def, iteratedDeriv_scaleReduced, div_self ha, hg1, mul_neg_one]
  have harg : (a + lam * (c * a⁻¹ ^ 2 * iteratedDeriv 2 g 1) * ξ /
      (c * a⁻¹ ^ 3 * iteratedDeriv 3 g 1)) / a =
      1 + lam * iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1 := by
    field_simp [hc, ha]
  have hnum : c * g ((a + lam * (c * a⁻¹ ^ 2 * iteratedDeriv 2 g 1) * ξ /
      (c * a⁻¹ ^ 3 * iteratedDeriv 3 g 1)) / a) - -c =
      c * (g (1 + lam * iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1) + 1) := by
    rw [harg]
    ring
  have hden : lam ^ 2 * (c * a⁻¹ ^ 2 * iteratedDeriv 2 g 1) ^ 3 /
      (c * a⁻¹ ^ 3 * iteratedDeriv 3 g 1) ^ 2 =
      c * (lam ^ 2 * (iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2) := by
    field_simp [hc, ha]
  rw [hnum, hden]
  by_cases hzero : lam ^ 2 * (iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2 = 0
  · simp [hzero]
  · field_simp [hc, hzero]

/-- The `\lambda`-free scale-reduced formula equals `lambdaNormalForm 1 g 1`, and hence has third
derivative `1` at `0` (disagreeing with `lam` whenever `lam ≠ 1`). -/
theorem lambdaNormalForm_scaleReduced_printed_eq {g : ℝ → ℝ} (hg1 : g 1 = -1)
    (hg : IsGenericMinimumAt g 1) :
    (fun ξ ↦ (g (1 + iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1) + 1) /
      ((iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2)) =
      lambdaNormalForm 1 g 1 ∧
      iteratedDeriv 3 (fun ξ ↦ (g (1 + iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1) + 1) /
        ((iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2)) 0 = 1 := by
  have heq : (fun ξ ↦ (g (1 + iteratedDeriv 2 g 1 * ξ / iteratedDeriv 3 g 1) + 1) /
      ((iteratedDeriv 2 g 1) ^ 3 / (iteratedDeriv 3 g 1) ^ 2)) = lambdaNormalForm 1 g 1 := by
    ext ξ
    simp [lambdaNormalForm_def, hg1]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (isLambdaNormalForm_lambdaNormalForm 1 g 1 one_ne_zero hg).iteratedDeriv_three_zero


/-- Invariance of `potentialInvariantCoeff` under `IsLocalAffinePotentialEquiv` (`j ≥ 2`). -/
theorem potentialInvariantCoeff_eq_of_isLocalAffinePotentialEquiv {f₁ f₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (heqv : IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂) {j : ℕ} (hj : 2 ≤ j) :
    potentialInvariantCoeff f₁ a₁ j = potentialInvariantCoeff f₂ a₂ j := by
  rcases isLocalAffinePotentialEquiv_iff.mp heqv with ⟨g, ha, hev⟩
  have hder (k : ℕ) : iteratedDeriv k (g • f₁) a₂ = iteratedDeriv k f₂ a₂ :=
    hev.iteratedDeriv_eq k
  rw [potentialInvariantCoeff_def, potentialInvariantCoeff_def, ← hder 2, ← hder 3, ← hder j,
    iteratedDeriv_smul_affinePotentialTransform (by decide),
    iteratedDeriv_smul_affinePotentialTransform (by decide),
    iteratedDeriv_smul_affinePotentialTransform (le_trans (by decide) hj), ha]
  exact (potentialInvariantCoeff_scale_helper g.scale_pos.ne' g.argScale_ne_zero).symm

/-- Characterization of local affine equivalence classes of generic-minimum analytic potentials by
the sequence `{k_j}_{j ≥ 4}`. -/
theorem isLocalAffinePotentialEquiv_iff_forall_potentialInvariantCoeff_eq
    {f₁ f₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (hf₁ : IsGenericMinimumAt f₁ a₁) (hf₂ : IsGenericMinimumAt f₂ a₂) :
    IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂ ↔
      ∀ j ≥ 4, potentialInvariantCoeff f₁ a₁ j = potentialInvariantCoeff f₂ a₂ j := by
  constructor
  · intro heqv j hj
    exact potentialInvariantCoeff_eq_of_isLocalAffinePotentialEquiv heqv
      (le_trans (by decide) hj)
  · intro hk
    set g₁ := normalizerTransform 1 f₁ a₁ one_ne_zero hf₁
    set g₂ := normalizerTransform 1 f₂ a₂ one_ne_zero hf₂
    have h1 : g₁ • f₁ = lambdaNormalForm 1 f₁ a₁ :=
      normalizerTransform_smul_eq_lambdaNormalForm 1 f₁ a₁ one_ne_zero hf₁
    have h2 : g₂ • f₂ = lambdaNormalForm 1 f₂ a₂ :=
      normalizerTransform_smul_eq_lambdaNormalForm 1 f₂ a₂ one_ne_zero hf₂
    have hnorm1 : IsLambdaNormalForm (lambdaNormalForm 1 f₁ a₁) 1 :=
      isLambdaNormalForm_lambdaNormalForm 1 f₁ a₁ one_ne_zero hf₁
    have hnorm2 : IsLambdaNormalForm (lambdaNormalForm 1 f₂ a₂) 1 :=
      isLambdaNormalForm_lambdaNormalForm 1 f₂ a₂ one_ne_zero hf₂
    have heq_deriv : ∀ n : ℕ,
        iteratedDeriv n (lambdaNormalForm 1 f₁ a₁) 0 =
          iteratedDeriv n (lambdaNormalForm 1 f₂ a₂) 0 := by
      intro n
      match n with
      | 0 => simp [hnorm1.apply_zero, hnorm2.apply_zero]
      | 1 => simp [iteratedDeriv_one, hnorm1.deriv_zero, hnorm2.deriv_zero]
      | 2 => simp [hnorm1.iteratedDeriv_two_zero, hnorm2.iteratedDeriv_two_zero]
      | 3 => simp [hnorm1.iteratedDeriv_three_zero, hnorm2.iteratedDeriv_three_zero]
      | m + 4 =>
        rw [iteratedDeriv_lambdaNormalForm_zero one_ne_zero hf₁ (by omega),
          iteratedDeriv_lambdaNormalForm_zero one_ne_zero hf₂ (by omega),
          hk (m + 4) (by omega)]
    have han1 := analyticAt_lambdaNormalForm 1 one_ne_zero hf₁
    have han2 := analyticAt_lambdaNormalForm 1 one_ne_zero hf₂
    have hfps1 := (hasFPowerSeriesAt_iff.mp han1.hasFPowerSeriesAt)
    have hfps2 := (hasFPowerSeriesAt_iff.mp han2.hasFPowerSeriesAt)
    have hev_norm : lambdaNormalForm 1 f₁ a₁ =ᶠ[𝓝 (0 : ℝ)] lambdaNormalForm 1 f₂ a₂ := by
      filter_upwards [hfps1, hfps2] with ξ hξ₁ hξ₂
      simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hξ₁ hξ₂
      simp_rw [← heq_deriv] at hξ₂
      exact hξ₁.unique hξ₂
    have heqv₁ : IsLocalAffinePotentialEquiv f₁ a₁ (lambdaNormalForm 1 f₁ a₁) 0 :=
      isLocalAffinePotentialEquiv_iff.mpr ⟨g₁, by simp [g₁], by rw [h1]⟩
    have heqv₂ : IsLocalAffinePotentialEquiv (lambdaNormalForm 1 f₂ a₂) 0 f₂ a₂ :=
      isLocalAffinePotentialEquiv_symm
        (isLocalAffinePotentialEquiv_iff.mpr ⟨g₂, by simp [g₂], by rw [h2]⟩)
    exact isLocalAffinePotentialEquiv_trans heqv₁
      (isLocalAffinePotentialEquiv_trans
        (isLocalAffinePotentialEquiv_iff.mpr ⟨1, by simp, by simpa using hev_norm⟩) heqv₂)


end NormalFormProofs

end Papers.arxiv_2307_00596
