module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.TrigMultiFreqSystem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trigonometric Pairing Integral Formulas in Example 1, Case 1

This module formalizes the eight closed-form pairing integral formulas for
$Q_{G_A}(\tilde{a}_i, c_j)$ in Example 1, Case 1 from Section 4 (`\label{SecRepreBothLIExample}`)
of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms, together
with explicit counterexamples for the two printed formula discrepancies.

## Main declarations

* `Papers.«arxiv-2305.04144».pairingQ_ex1BaseLeft_eq`: restriction reduction of
  `pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j)` when
  `[α₁, β₁] ⊆ [α, β]`.
* `Papers.«arxiv-2305.04144».ex1Pairing_sin_cos_ne`,
  `Papers.«arxiv-2305.04144».ex1Pairing_sin_cos_eq`,
  `Papers.«arxiv-2305.04144».ex1Pairing_sin_sin_ne`,
  `Papers.«arxiv-2305.04144».ex1Pairing_sin_sin_eq`,
  `Papers.«arxiv-2305.04144».ex1Pairing_cos_cos_ne`,
  `Papers.«arxiv-2305.04144».ex1Pairing_cos_cos_eq`,
  `Papers.«arxiv-2305.04144».ex1Pairing_cos_sin_ne`,
  `Papers.«arxiv-2305.04144».ex1Pairing_cos_sin_eq`: the eight closed-form Case 1 pairing integral
  formulas over `[α₁, β₁]`.
* `Papers.«arxiv-2305.04144».ex1Pairing_sin_cos_eq_prefactor_counterexample`,
  `Papers.«arxiv-2305.04144».ex1Pairing_cos_sin_ne_product_counterexample`: explicit
  counterexamples for the resonant prefactor discrepancy and the non-resonant `cos · sin` product
  discrepancy.

## Source correspondence

* Section 4, Example 1, Case 1 (`main.tex` lines 1226–1280): `ex1Pairing_sin_cos_ne`,
  `ex1Pairing_sin_cos_eq`, `ex1Pairing_sin_sin_ne`, `ex1Pairing_sin_sin_eq`,
  `ex1Pairing_cos_cos_ne`, `ex1Pairing_cos_cos_eq`, `ex1Pairing_cos_sin_ne`,
  `ex1Pairing_cos_sin_eq`.

## Formalization notes

* Case 1 resonant $\sin \cdot \cos$ and $\cos \cdot \sin$ pairings (`main.tex` lines 1242, 1274):
  the prefactor is $\lambda_t / (4 \pi m_i)$ rather than $\lambda_t / (2 \pi m_i)$
  (`ex1Pairing_sin_cos_eq_prefactor_counterexample`).
* Case 1 non-resonant $\cos \cdot \sin$ pairing (`main.tex` lines 1267–1272): the two summands are
  subtracted (`-`) rather than multiplied (`\cdot`)
  (`ex1Pairing_cos_sin_ne_product_counterexample`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Case 1 pairing integral formulas and counterexamples -/

section ExampleOnePairingFormulas

/-- When `[α₁, β₁] ⊆ [α, β]`, the indicator factor in `ex1TrigBaseLeft` equals `1` on `[α₁, β₁]`,
reducing the pairing `Q_{[α₁, β₁]}(\tilde{a}_i, c_j)` to pure trigonometric functions. -/
theorem pairingQ_ex1BaseLeft_eq {α β α₁ β₁ lamT lamS : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β) (m k : Fin 4 → ℝ) (i j : Fin 4) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      pairingQ volume (Set.Icc α₁ β₁)
        (fun s ↦ if i.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * s / lamT)
          else Real.cos (2 * Real.pi * m i * s / lamT))
        (fun s ↦ if j.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
          else Real.sin (2 * Real.pi * k j * s / lamS)) := by
  rw [ex1TrigRight_def]
  refine pairingQ_congr_ae_left volume (Set.Icc α₁ β₁) ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [ex1TrigBaseLeft_apply, Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ hs), one_mul]

private theorem intervalIntegral_sin_cos_ne {α₁ β₁ a b : ℝ} (hαβ : α₁ ≤ β₁)
    (hab_add : a + b ≠ 0) (hab_sub : a - b ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (a * s)) (fun s ↦ Real.cos (b * s)) =
      Real.sin ((a + b) * (β₁ + α₁) / 2) * Real.sin ((a + b) * (β₁ - α₁) / 2) / (a + b) +
      Real.sin ((a - b) * (β₁ + α₁) / 2) * Real.sin ((a - b) * (β₁ - α₁) / 2) / (a - b) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x ↦ -Real.cos ((a + b) * x) / (2 * (a + b)) -
          Real.cos ((a - b) * x) / (2 * (a - b)))
        (Real.sin (a * s) * Real.cos (b * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (a + b) * x) (a + b) s := by
      simpa using (hasDerivAt_id s).const_mul (a + b)
    have h2 : HasDerivAt (fun x : ℝ ↦ (a - b) * x) (a - b) s := by
      simpa using (hasDerivAt_id s).const_mul (a - b)
    have hc1 : HasDerivAt (fun x : ℝ ↦ Real.cos ((a + b) * x))
        (-Real.sin ((a + b) * s) * (a + b)) s := (Real.hasDerivAt_cos _).comp s h1
    have hc2 : HasDerivAt (fun x : ℝ ↦ Real.cos ((a - b) * x))
        (-Real.sin ((a - b) * s) * (a - b)) s := (Real.hasDerivAt_cos _).comp s h2
    convert (hc1.neg.div_const (2 * (a + b))).sub (hc2.div_const (2 * (a - b))) using 1
    have htrig : Real.sin ((a + b) * s) + Real.sin ((a - b) * s) =
        2 * Real.sin (a * s) * Real.cos (b * s) := by
      rw [show (a + b) * s = a * s + b * s by ring, show (a - b) * s = a * s - b * s by ring,
        Real.sin_add, Real.sin_sub]; ring
    have hd : -(-Real.sin ((a + b) * s) * (a + b)) / (2 * (a + b)) -
        (-Real.sin ((a - b) * s) * (a - b)) / (2 * (a - b)) =
        (Real.sin ((a + b) * s) + Real.sin ((a - b) * s)) / 2 := by
      field_simp [hab_add, hab_sub]; ring
    rw [hd, htrig]; ring
  have hcont : Continuous (fun s : ℝ ↦ Real.sin (a * s) * Real.cos (b * s)) := by fun_prop
  rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable α₁ β₁)]
  have hcsub : ∀ ω : ℝ, Real.cos (ω * α₁) - Real.cos (ω * β₁) =
      2 * Real.sin (ω * (β₁ + α₁) / 2) * Real.sin (ω * (β₁ - α₁) / 2) := fun ω ↦ by
    rw [Real.cos_sub_cos, show (ω * α₁ + ω * β₁) / 2 = ω * (β₁ + α₁) / 2 by ring,
      show (ω * α₁ - ω * β₁) / 2 = -(ω * (β₁ - α₁) / 2) by ring, Real.sin_neg]; ring
  have hre : (-Real.cos ((a + b) * β₁) / (2 * (a + b)) -
        Real.cos ((a - b) * β₁) / (2 * (a - b))) -
      (-Real.cos ((a + b) * α₁) / (2 * (a + b)) -
        Real.cos ((a - b) * α₁) / (2 * (a - b))) =
      (Real.cos ((a + b) * α₁) - Real.cos ((a + b) * β₁)) / (2 * (a + b)) +
      (Real.cos ((a - b) * α₁) - Real.cos ((a - b) * β₁)) / (2 * (a - b)) := by ring
  rw [hre, hcsub (a + b), hcsub (a - b)]; field_simp

private theorem intervalIntegral_sin_cos_eq {α₁ β₁ a : ℝ} (hαβ : α₁ ≤ β₁) (ha : a ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (a * s)) (fun s ↦ Real.cos (a * s)) =
      (Real.sin (a * β₁) ^ 2 - Real.sin (a * α₁) ^ 2) / (2 * a) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ -Real.cos (2 * a * x) / (4 * a))
      (Real.sin (a * s) * Real.cos (a * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * a)
    have hc : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * a * x))
        (-Real.sin (2 * a * s) * (2 * a)) s := (Real.hasDerivAt_cos _).comp s h1
    convert hc.neg.div_const (4 * a) using 1
    rw [show 2 * a * s = 2 * (a * s) by ring, Real.sin_two_mul]; field_simp; ring
  have hcont : Continuous (fun s : ℝ ↦ Real.sin (a * s) * Real.cos (a * s)) := by fun_prop
  rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable α₁ β₁)]
  have hcos : ∀ x : ℝ, Real.cos (2 * a * x) = 1 - 2 * Real.sin (a * x) ^ 2 := fun x ↦ by
    rw [show 2 * a * x = 2 * (a * x) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (a * x)]
  rw [hcos β₁, hcos α₁]; field_simp; ring

private theorem intervalIntegral_sin_sin_ne {α₁ β₁ a b : ℝ} (hαβ : α₁ ≤ β₁)
    (hab_add : a + b ≠ 0) (hab_sub : a - b ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (a * s)) (fun s ↦ Real.sin (b * s)) =
      Real.sin ((a - b) * (β₁ - α₁) / 2) * Real.cos ((a - b) * (β₁ + α₁) / 2) / (a - b) -
      Real.sin ((a + b) * (β₁ - α₁) / 2) * Real.cos ((a + b) * (β₁ + α₁) / 2) / (a + b) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x ↦ Real.sin ((a - b) * x) / (2 * (a - b)) -
          Real.sin ((a + b) * x) / (2 * (a + b)))
        (Real.sin (a * s) * Real.sin (b * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (a - b) * x) (a - b) s := by
      simpa using (hasDerivAt_id s).const_mul (a - b)
    have h2 : HasDerivAt (fun x : ℝ ↦ (a + b) * x) (a + b) s := by
      simpa using (hasDerivAt_id s).const_mul (a + b)
    have hs1 : HasDerivAt (fun x : ℝ ↦ Real.sin ((a - b) * x))
        (Real.cos ((a - b) * s) * (a - b)) s := (Real.hasDerivAt_sin _).comp s h1
    have hs2 : HasDerivAt (fun x : ℝ ↦ Real.sin ((a + b) * x))
        (Real.cos ((a + b) * s) * (a + b)) s := (Real.hasDerivAt_sin _).comp s h2
    convert (hs1.div_const (2 * (a - b))).sub (hs2.div_const (2 * (a + b))) using 1
    have htrig : Real.cos ((a - b) * s) - Real.cos ((a + b) * s) =
        2 * Real.sin (a * s) * Real.sin (b * s) := by
      rw [show (a - b) * s = a * s - b * s by ring, show (a + b) * s = a * s + b * s by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hd : Real.cos ((a - b) * s) * (a - b) / (2 * (a - b)) -
        Real.cos ((a + b) * s) * (a + b) / (2 * (a + b)) =
        (Real.cos ((a - b) * s) - Real.cos ((a + b) * s)) / 2 := by field_simp [hab_sub, hab_add]
    rw [hd, htrig]; ring
  have hcont : Continuous (fun s : ℝ ↦ Real.sin (a * s) * Real.sin (b * s)) := by fun_prop
  rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable α₁ β₁)]
  have hssub : ∀ ω : ℝ, Real.sin (ω * β₁) - Real.sin (ω * α₁) =
      2 * Real.sin (ω * (β₁ - α₁) / 2) * Real.cos (ω * (β₁ + α₁) / 2) := fun ω ↦ by
    rw [Real.sin_sub_sin, show (ω * β₁ - ω * α₁) / 2 = ω * (β₁ - α₁) / 2 by ring,
      show (ω * β₁ + ω * α₁) / 2 = ω * (β₁ + α₁) / 2 by ring]
  have hre : (Real.sin ((a - b) * β₁) / (2 * (a - b)) -
        Real.sin ((a + b) * β₁) / (2 * (a + b))) -
      (Real.sin ((a - b) * α₁) / (2 * (a - b)) -
        Real.sin ((a + b) * α₁) / (2 * (a + b))) =
      (Real.sin ((a - b) * β₁) - Real.sin ((a - b) * α₁)) / (2 * (a - b)) -
      (Real.sin ((a + b) * β₁) - Real.sin ((a + b) * α₁)) / (2 * (a + b)) := by ring
  rw [hre, hssub (a - b), hssub (a + b)]; field_simp

private theorem intervalIntegral_cos_cos_ne {α₁ β₁ a b : ℝ} (hαβ : α₁ ≤ β₁)
    (hab_add : a + b ≠ 0) (hab_sub : a - b ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (a * s)) (fun s ↦ Real.cos (b * s)) =
      Real.sin ((a + b) * (β₁ - α₁) / 2) * Real.cos ((a + b) * (β₁ + α₁) / 2) / (a + b) +
      Real.sin ((a - b) * (β₁ - α₁) / 2) * Real.cos ((a - b) * (β₁ + α₁) / 2) / (a - b) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x ↦ Real.sin ((a + b) * x) / (2 * (a + b)) +
          Real.sin ((a - b) * x) / (2 * (a - b)))
        (Real.cos (a * s) * Real.cos (b * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (a + b) * x) (a + b) s := by
      simpa using (hasDerivAt_id s).const_mul (a + b)
    have h2 : HasDerivAt (fun x : ℝ ↦ (a - b) * x) (a - b) s := by
      simpa using (hasDerivAt_id s).const_mul (a - b)
    have hs1 : HasDerivAt (fun x : ℝ ↦ Real.sin ((a + b) * x))
        (Real.cos ((a + b) * s) * (a + b)) s := (Real.hasDerivAt_sin _).comp s h1
    have hs2 : HasDerivAt (fun x : ℝ ↦ Real.sin ((a - b) * x))
        (Real.cos ((a - b) * s) * (a - b)) s := (Real.hasDerivAt_sin _).comp s h2
    convert (hs1.div_const (2 * (a + b))).add (hs2.div_const (2 * (a - b))) using 1
    have htrig : Real.cos ((a + b) * s) + Real.cos ((a - b) * s) =
        2 * Real.cos (a * s) * Real.cos (b * s) := by
      rw [show (a + b) * s = a * s + b * s by ring, show (a - b) * s = a * s - b * s by ring,
        Real.cos_add, Real.cos_sub]; ring
    have hd : Real.cos ((a + b) * s) * (a + b) / (2 * (a + b)) +
        Real.cos ((a - b) * s) * (a - b) / (2 * (a - b)) =
        (Real.cos ((a + b) * s) + Real.cos ((a - b) * s)) / 2 := by field_simp [hab_add, hab_sub]
    rw [hd, htrig]; ring
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (a * s) * Real.cos (b * s)) := by fun_prop
  rw [pairingQ_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable α₁ β₁)]
  have hssub : ∀ ω : ℝ, Real.sin (ω * β₁) - Real.sin (ω * α₁) =
      2 * Real.sin (ω * (β₁ - α₁) / 2) * Real.cos (ω * (β₁ + α₁) / 2) := fun ω ↦ by
    rw [Real.sin_sub_sin, show (ω * β₁ - ω * α₁) / 2 = ω * (β₁ - α₁) / 2 by ring,
      show (ω * β₁ + ω * α₁) / 2 = ω * (β₁ + α₁) / 2 by ring]
  have hre : (Real.sin ((a + b) * β₁) / (2 * (a + b)) +
        Real.sin ((a - b) * β₁) / (2 * (a - b))) -
      (Real.sin ((a + b) * α₁) / (2 * (a + b)) +
        Real.sin ((a - b) * α₁) / (2 * (a - b))) =
      (Real.sin ((a + b) * β₁) - Real.sin ((a + b) * α₁)) / (2 * (a + b)) +
      (Real.sin ((a - b) * β₁) - Real.sin ((a - b) * α₁)) / (2 * (a - b)) := by ring
  rw [hre, hssub (a + b), hssub (a - b)]; field_simp

private theorem freq_add_ne_zero {lamT lamS mi kj : ℝ} (hne : mi / lamT ≠ -(kj / lamS)) :
    2 * Real.pi * mi / lamT + 2 * Real.pi * kj / lamS ≠ 0 := fun h0 ↦
  hne <| eq_neg_of_add_eq_zero_left <|
    (mul_eq_zero.mp (show 2 * Real.pi * (mi / lamT + kj / lamS) = 0 by linear_combination h0))
      |>.resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private theorem freq_sub_ne_zero {lamT lamS mi kj : ℝ} (hne : mi / lamT ≠ kj / lamS) :
    2 * Real.pi * mi / lamT - 2 * Real.pi * kj / lamS ≠ 0 := fun h0 ↦
  hne <| sub_eq_zero.mp <|
    (mul_eq_zero.mp (show 2 * Real.pi * (mi / lamT - kj / lamS) = 0 by linear_combination h0))
      |>.resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private theorem div_freq_add_eq (x : ℝ) {lamT lamS mi kj : ℝ}
    (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0) :
    x / (2 * Real.pi * mi / lamT + 2 * Real.pi * kj / lamS) =
      lamT * lamS / (2 * Real.pi * (mi * lamS + kj * lamT)) * x := by
  rw [show 2 * Real.pi * mi / lamT + 2 * Real.pi * kj / lamS =
    2 * Real.pi * (mi * lamS + kj * lamT) / (lamT * lamS) by field_simp, div_div_eq_mul_div]; ring

private theorem div_freq_sub_eq (x : ℝ) {lamT lamS mi kj : ℝ}
    (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0) :
    x / (2 * Real.pi * mi / lamT - 2 * Real.pi * kj / lamS) =
      lamT * lamS / (2 * Real.pi * (mi * lamS - kj * lamT)) * x := by
  rw [show 2 * Real.pi * mi / lamT - 2 * Real.pi * kj / lamS =
    2 * Real.pi * (mi * lamS - kj * lamT) / (lamT * lamS) by field_simp, div_div_eq_mul_div]; ring

/-- Non-resonant Case 1 `sin · cos` pairing formula for `i ∈ {0, 2}`, `j ∈ {0, 1}`, and
`m i / lamT ≠ ± k j / lamS`. -/
theorem ex1Pairing_sin_cos_ne {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 = 0) (hj : j.1 < 2)
    (hne1 : m i / lamT ≠ k j / lamS) (hne2 : m i / lamT ≠ -(k j / lamS)) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT * lamS / (2 * Real.pi * (m i * lamS + k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁)) +
      lamT * lamS / (2 * Real.pi * (m i * lamS - k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  rw [show (fun s ↦ Real.sin (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.cos ((2 * Real.pi * k j / lamS) * s) from funext fun s ↦ by congr 1; ring,
    intervalIntegral_sin_cos_ne hαβ (freq_add_ne_zero hne2) (freq_sub_ne_zero hne1),
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁) by ring,
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁) by ring,
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁) by ring,
    div_freq_add_eq _ hlamT hlamS, div_freq_sub_eq _ hlamT hlamS]
  ring

/-- Repaired resonant Case 1 `sin · cos` pairing formula for `i ∈ {0, 2}`, `j ∈ {0, 1}`,
`m i / lamT = k j / lamS`, and `m i ≠ 0`, with prefactor `lamT / (4 * Real.pi * m i)`. -/
theorem ex1Pairing_sin_cos_eq {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 = 0) (hj : j.1 < 2)
    (heq : m i / lamT = k j / lamS) (hmi : m i ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT / (4 * Real.pi * m i) *
        (Real.sin (2 * Real.pi * m i * β₁ / lamT) ^ 2 -
          Real.sin (2 * Real.pi * m i * α₁ / lamT) ^ 2) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  have hω : 2 * Real.pi * m i / lamT ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmi) hlamT
  rw [show (fun s ↦ Real.sin (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k j * s / lamS = 2 * Real.pi * (k j / lamS) * s by ring,
          ← heq]; ring,
    intervalIntegral_sin_cos_eq hαβ hω,
    show 2 * Real.pi * m i / lamT * β₁ = 2 * Real.pi * m i * β₁ / lamT by ring,
    show 2 * Real.pi * m i / lamT * α₁ = 2 * Real.pi * m i * α₁ / lamT by ring]
  have := Real.pi_ne_zero; field_simp; ring

/-- Non-resonant Case 1 `sin · sin` pairing formula for `i ∈ {0, 2}`, `j ∈ {2, 3}`, and
`m i / lamT ≠ ± k j / lamS`. -/
theorem ex1Pairing_sin_sin_ne {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 = 0) (hj : ¬ j.1 < 2)
    (hne1 : m i / lamT ≠ k j / lamS) (hne2 : m i / lamT ≠ -(k j / lamS)) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT * lamS / (2 * Real.pi * (m i * lamS - k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) *
        Real.cos (Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁)) -
      lamT * lamS / (2 * Real.pi * (m i * lamS + k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁)) *
        Real.cos (Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  rw [show (fun s ↦ Real.sin (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.sin (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.sin ((2 * Real.pi * k j / lamS) * s) from funext fun s ↦ by congr 1; ring,
    intervalIntegral_sin_sin_ne hαβ (freq_add_ne_zero hne2) (freq_sub_ne_zero hne1),
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁) by ring,
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁) by ring,
    div_freq_sub_eq _ hlamT hlamS, div_freq_add_eq _ hlamT hlamS]
  ring

/-- Resonant Case 1 `sin · sin` pairing formula for `i ∈ {0, 2}`, `j ∈ {2, 3}`,
`m i / lamT = k j / lamS`, and `m i ≠ 0`. -/
theorem ex1Pairing_sin_sin_eq {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 = 0) (hj : ¬ j.1 < 2)
    (heq : m i / lamT = k j / lamS) (hmi : m i ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      (1 / 2 : ℝ) * (β₁ - α₁) -
      lamT / (4 * Real.pi * m i) *
        Real.sin (2 * Real.pi * (m i / lamT) * (β₁ - α₁)) *
        Real.cos (2 * Real.pi * (m i / lamT) * (β₁ + α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  have hω : 2 * Real.pi * m i / lamT ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmi) hlamT
  rw [show (fun s ↦ Real.sin (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.sin (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k j * s / lamS = 2 * Real.pi * (k j / lamS) * s by ring,
          ← heq]; ring,
    pairingQ_trig_sin_sq hαβ, trigSigma1_def]
  simp only [hω, ↓reduceIte]
  rw [show 2 * Real.pi * m i / lamT * (α₁ + β₁) = 2 * Real.pi * (m i / lamT) * (β₁ + α₁) by ring,
    show 2 * Real.pi * m i / lamT * (β₁ - α₁) = 2 * Real.pi * (m i / lamT) * (β₁ - α₁) by ring,
    div_eq_mul_inv (Real.cos _ * Real.sin _),
    show (2 * (2 * Real.pi * m i / lamT))⁻¹ = lamT / (4 * Real.pi * m i) by field_simp; ring]
  ring

/-- Non-resonant Case 1 `cos · cos` pairing formula for `i ∈ {1, 3}`, `j ∈ {0, 1}`, and
`m i / lamT ≠ ± k j / lamS`. -/
theorem ex1Pairing_cos_cos_ne {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 ≠ 0) (hj : j.1 < 2)
    (hne1 : m i / lamT ≠ k j / lamS) (hne2 : m i / lamT ≠ -(k j / lamS)) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT * lamS / (2 * Real.pi * (m i * lamS + k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁)) *
        Real.cos (Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁)) +
      lamT * lamS / (2 * Real.pi * (m i * lamS - k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) *
        Real.cos (Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  rw [show (fun s ↦ Real.cos (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.cos ((2 * Real.pi * k j / lamS) * s) from funext fun s ↦ by congr 1; ring,
    intervalIntegral_cos_cos_ne hαβ (freq_add_ne_zero hne2) (freq_sub_ne_zero hne1),
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * m i / lamT + 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁) by ring,
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁) by ring,
    div_freq_add_eq _ hlamT hlamS, div_freq_sub_eq _ hlamT hlamS]
  ring

/-- Resonant Case 1 `cos · cos` pairing formula for `i ∈ {1, 3}`, `j ∈ {0, 1}`,
`m i / lamT = k j / lamS`, and `m i ≠ 0`. -/
theorem ex1Pairing_cos_cos_eq {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 ≠ 0) (hj : j.1 < 2)
    (heq : m i / lamT = k j / lamS) (hmi : m i ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      (1 / 2 : ℝ) * (β₁ - α₁) +
      lamT / (4 * Real.pi * m i) *
        Real.sin (2 * Real.pi * (m i / lamT) * (β₁ - α₁)) *
        Real.cos (2 * Real.pi * (m i / lamT) * (β₁ + α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]
  have hω : 2 * Real.pi * m i / lamT ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmi) hlamT
  rw [show (fun s ↦ Real.cos (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k j * s / lamS = 2 * Real.pi * (k j / lamS) * s by ring,
          ← heq]; ring,
    pairingQ_trig_cos_sq hαβ, trigSigma2_def]
  simp only [hω, ↓reduceIte]
  rw [show 2 * Real.pi * m i / lamT * (α₁ + β₁) = 2 * Real.pi * (m i / lamT) * (β₁ + α₁) by ring,
    show 2 * Real.pi * m i / lamT * (β₁ - α₁) = 2 * Real.pi * (m i / lamT) * (β₁ - α₁) by ring,
    div_eq_mul_inv (Real.cos _ * Real.sin _),
    show (2 * (2 * Real.pi * m i / lamT))⁻¹ = lamT / (4 * Real.pi * m i) by field_simp; ring]
  ring

/-- Repaired non-resonant Case 1 `cos · sin` pairing formula for `i ∈ {1, 3}`, `j ∈ {2, 3}`, and
`m i / lamT ≠ ± k j / lamS`, with subtraction `-` between the two terms. -/
theorem ex1Pairing_cos_sin_ne {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 ≠ 0) (hj : ¬ j.1 < 2)
    (hne1 : m i / lamT ≠ k j / lamS) (hne2 : m i / lamT ≠ -(k j / lamS)) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT * lamS / (2 * Real.pi * (m i * lamS + k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁)) *
        Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁)) -
      lamT * lamS / (2 * Real.pi * (m i * lamS - k j * lamT)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁)) *
        Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]; rw [pairingQ_comm]
  have hadd : 2 * Real.pi * k j / lamS + 2 * Real.pi * m i / lamT ≠ 0 := by
    rw [add_comm]; exact freq_add_ne_zero hne2
  have hsub : 2 * Real.pi * k j / lamS - 2 * Real.pi * m i / lamT ≠ 0 :=
    fun h0 ↦ freq_sub_ne_zero hne1 (by linarith)
  have hdiv1 : ∀ x : ℝ, x / (2 * Real.pi * k j / lamS + 2 * Real.pi * m i / lamT) =
      lamT * lamS / (2 * Real.pi * (m i * lamS + k j * lamT)) * x := fun x ↦ by
    rw [add_comm (2 * Real.pi * k j / lamS)]; exact div_freq_add_eq x hlamT hlamS
  have hdiv2 : ∀ x : ℝ, x / (2 * Real.pi * k j / lamS - 2 * Real.pi * m i / lamT) =
      -(lamT * lamS / (2 * Real.pi * (m i * lamS - k j * lamT)) * x) := fun x ↦ by
    rw [show 2 * Real.pi * k j / lamS - 2 * Real.pi * m i / lamT =
      -(2 * Real.pi * m i / lamT - 2 * Real.pi * k j / lamS) by ring, div_neg,
      div_freq_sub_eq x hlamT hlamS]
  rw [show (fun s ↦ Real.sin (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.sin ((2 * Real.pi * k j / lamS) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    intervalIntegral_sin_cos_ne hαβ hadd hsub,
    show (2 * Real.pi * k j / lamS + 2 * Real.pi * m i / lamT) * (β₁ + α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ + α₁) by ring,
    show (2 * Real.pi * k j / lamS + 2 * Real.pi * m i / lamT) * (β₁ - α₁) / 2 =
      Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁) by ring,
    show (2 * Real.pi * k j / lamS - 2 * Real.pi * m i / lamT) * (β₁ + α₁) / 2 =
      -(Real.pi * (m i / lamT - k j / lamS) * (β₁ + α₁)) by ring,
    show (2 * Real.pi * k j / lamS - 2 * Real.pi * m i / lamT) * (β₁ - α₁) / 2 =
      -(Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) by ring,
    Real.sin_neg, Real.sin_neg, hdiv1, hdiv2]
  ring

/-- Repaired resonant Case 1 `cos · sin` pairing formula for `i ∈ {1, 3}`, `j ∈ {2, 3}`,
`m i / lamT = k j / lamS`, and `m i ≠ 0`, with prefactor `lamT / (4 * Real.pi * m i)`. -/
theorem ex1Pairing_cos_sin_eq {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4} (hi : i.1 % 2 ≠ 0) (hj : ¬ j.1 < 2)
    (heq : m i / lamT = k j / lamS) (hmi : m i ≠ 0) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) =
      lamT / (4 * Real.pi * m i) *
        (Real.sin (2 * Real.pi * m i * β₁ / lamT) ^ 2 -
          Real.sin (2 * Real.pi * m i * α₁ / lamT) ^ 2) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]; simp only [hi, hj, ↓reduceIte]; rw [pairingQ_comm]
  have hω : 2 * Real.pi * m i / lamT ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmi) hlamT
  rw [show (fun s ↦ Real.sin (2 * Real.pi * k j * s / lamS)) =
      fun s ↦ Real.sin ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k j * s / lamS = 2 * Real.pi * (k j / lamS) * s by ring,
          ← heq]; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * m i * s / lamT)) =
      fun s ↦ Real.cos ((2 * Real.pi * m i / lamT) * s) from funext fun s ↦ by congr 1; ring,
    intervalIntegral_sin_cos_eq hαβ hω,
    show 2 * Real.pi * m i / lamT * β₁ = 2 * Real.pi * m i * β₁ / lamT by ring,
    show 2 * Real.pi * m i / lamT * α₁ = 2 * Real.pi * m i * α₁ / lamT by ring]
  have := Real.pi_ne_zero; field_simp; ring

/-- Counterexample refuting the prefactor `lamT / (2 * Real.pi * m_i)` in the resonant `sin · cos`
and `cos · sin` Case 1 pairing formulas on `[α₁, β₁] = [0, 1/4]`, `lamT = lamS = 1`,
`m = k = ![1, 1, 1, 1]`. -/
theorem ex1Pairing_sin_cos_eq_prefactor_counterexample :
    let m : Fin 4 → ℝ := ![1, 1, 1, 1]
    pairingQ volume (Set.Icc (0 : ℝ) (1 / 4))
        (ex1TrigBaseLeft 0 (1 / 4) 1 m 0) (ex1TrigRight 1 m 0) ≠
      1 / (2 * Real.pi * m 0) *
        (Real.sin (2 * Real.pi * m 0 * (1 / 4) / 1) ^ 2 -
          Real.sin (2 * Real.pi * m 0 * 0 / 1) ^ 2) ∧
    pairingQ volume (Set.Icc (0 : ℝ) (1 / 4))
        (ex1TrigBaseLeft 0 (1 / 4) 1 m 1) (ex1TrigRight 1 m 2) ≠
      1 / (2 * Real.pi * m 1) *
        (Real.sin (2 * Real.pi * m 1 * (1 / 4) / 1) ^ 2 -
          Real.sin (2 * Real.pi * m 1 * 0 / 1) ^ 2) := by
  dsimp only
  set m : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hm0 : m 0 = 1 := rfl; have hm1 : m 1 = 1 := rfl; have hm2 : m 2 = 1 := rfl
  have h1 := ex1Pairing_sin_cos_eq (α := 0) (β := 1 / 4) (α₁ := 0) (β₁ := 1 / 4)
    (lamT := 1) (lamS := 1) (by norm_num) le_rfl le_rfl one_ne_zero m m (i := 0) (j := 0)
    (by decide) (by decide) rfl (by norm_num [hm0])
  have h2 := ex1Pairing_cos_sin_eq (α := 0) (β := 1 / 4) (α₁ := 0) (β₁ := 1 / 4)
    (lamT := 1) (lamS := 1) (by norm_num) le_rfl le_rfl one_ne_zero m m (i := 1) (j := 2)
    (by decide) (by decide) (by simp [hm1, hm2]) (by norm_num [hm1])
  have hsin : Real.sin (2 * Real.pi * 1 * (1 / 4) / 1) = 1 := by
    rw [show 2 * Real.pi * 1 * (1 / 4) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hpi := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [h1, hm0, hsin, mul_zero, zero_div, Real.sin_zero]
    intro heq; field_simp at heq; norm_num at heq
  · rw [h2, hm1, hsin, mul_zero, zero_div, Real.sin_zero]
    intro heq; field_simp at heq; norm_num at heq

/-- Counterexample refuting multiplication of the two summands in the non-resonant `cos · sin`
Case 1 pairing formula on `[α₁, β₁] = [0, 1/2]`, `lamT = lamS = 1`, `m 1 = 0`, `k 2 = 1`. -/
theorem ex1Pairing_cos_sin_ne_product_counterexample :
    let m : Fin 4 → ℝ := ![1, 0, 2, 3]
    let k : Fin 4 → ℝ := ![4, 5, 1, 6]
    pairingQ volume (Set.Icc (0 : ℝ) (1 / 2))
        (ex1TrigBaseLeft 0 (1 / 2) 1 m 1) (ex1TrigRight 1 k 2) ≠
      (1 * 1 / (2 * Real.pi * (m 1 * 1 + k 2 * 1)) *
        Real.sin (Real.pi * (m 1 / 1 + k 2 / 1) * (1 / 2 + 0)) *
        Real.sin (Real.pi * (m 1 / 1 + k 2 / 1) * (1 / 2 - 0))) *
      (1 * 1 / (2 * Real.pi * (m 1 * 1 - k 2 * 1)) *
        Real.sin (Real.pi * (m 1 / 1 - k 2 / 1) * (1 / 2 + 0)) *
        Real.sin (Real.pi * (m 1 / 1 - k 2 / 1) * (1 / 2 - 0))) := by
  dsimp only
  set m : Fin 4 → ℝ := ![1, 0, 2, 3]; set k : Fin 4 → ℝ := ![4, 5, 1, 6]
  have hm1 : m 1 = 0 := rfl; have hk2 : k 2 = 1 := rfl
  rw [ex1Pairing_cos_sin_ne (α := 0) (β := 1 / 2) (α₁ := 0) (β₁ := 1 / 2)
    (lamT := 1) (lamS := 1) (by norm_num) le_rfl le_rfl one_ne_zero one_ne_zero m k
    (i := 1) (j := 2) (by decide) (by decide) (by norm_num [hm1, hk2]) (by norm_num [hm1, hk2]),
    hm1, hk2,
    show Real.sin (Real.pi * (0 / 1 + 1 / 1) * (1 / 2 + 0)) = 1 by
      rw [show Real.pi * (0 / 1 + 1 / 1) * (1 / 2 + 0) = Real.pi / 2 by ring, Real.sin_pi_div_two],
    show Real.sin (Real.pi * (0 / 1 + 1 / 1) * (1 / 2 - 0)) = 1 by
      rw [show Real.pi * (0 / 1 + 1 / 1) * (1 / 2 - 0) = Real.pi / 2 by ring, Real.sin_pi_div_two],
    show Real.sin (Real.pi * (0 / 1 - 1 / 1) * (1 / 2 + 0)) = -1 by
      rw [show Real.pi * (0 / 1 - 1 / 1) * (1 / 2 + 0) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two],
    show Real.sin (Real.pi * (0 / 1 - 1 / 1) * (1 / 2 - 0)) = -1 by
      rw [show Real.pi * (0 / 1 - 1 / 1) * (1 / 2 - 0) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]]
  intro heq
  have hpi := Real.pi_pos
  have hlhs : 1 * 1 / (2 * Real.pi * (0 * 1 + 1 * 1)) * 1 * 1 -
      1 * 1 / (2 * Real.pi * (0 * 1 - 1 * 1)) * -1 * -1 = 1 / Real.pi := by field_simp; ring
  have hrhs : 1 * 1 / (2 * Real.pi * (0 * 1 + 1 * 1)) * 1 * 1 *
      (1 * 1 / (2 * Real.pi * (0 * 1 - 1 * 1)) * -1 * -1) =
      -(1 / (4 * Real.pi ^ 2)) := by field_simp; ring
  rw [hlhs, hrhs] at heq
  linarith [one_div_pos.mpr hpi, show (0 : ℝ) < 1 / (4 * Real.pi ^ 2) by positivity]

end ExampleOnePairingFormulas

end Papers.arxiv_2305_04144
