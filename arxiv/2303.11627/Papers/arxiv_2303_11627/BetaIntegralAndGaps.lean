module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Integral Transform Asymptotics, Canonical Product Bound, and Eigenvalue Gaps

Formalization of the integral transform `\label{eq7}`, the Lemma 2 canonical product bound
(lines 960, 977), and the Agranovich power-gap lemma (lines 891–914) in Section 3.5 of
M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power
type* (`arXiv:2303.11627v1`).

## Main declarations

- Section 3.5 integral transform: `betaIntegral`, `tendsto_betaIntegral_zero`,
  `tendsto_log_mul_betaIntegral_zero`.
- Lemma 2 canonical product bound: `seqCountingFun`, `seqCountingFun_singularValue_eq`,
  `multipliable_one_add_mul_of_tendsto_seqCountingFun`, `tprod_one_add_mul_le_exp_beta`,
  `tprod_one_add_mul_singularValue_le_exp_beta`.
- Agranovich gap lemma: `exists_frequently_power_gap`, `exists_frequently_power_gap_of_lower_bound`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.5 (lines 803–813): `betaIntegral`, `tendsto_log_mul_betaIntegral_zero`.
- Section 3.5 (lines 891–914): `exists_frequently_power_gap`,
  `exists_frequently_power_gap_of_lower_bound`.
- Section 3.5 (lines 958–960, 975–977): `tprod_one_add_mul_singularValue_le_exp_beta`.

## Formalization Notes

- Section 3.5 (line 902): the MVT lower-bound exponent is printed as $p + 1$ instead of $p - 1$;
  `exists_frequently_power_gap` uses the corrected exponent $p - 1$.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 5. Integral transform asymptotics -/

/-- The integral transform
$\beta(r) = r^{p-\rho}\left(\int_0^r \frac{n(t)}{t^{p+1}}\,dt +
r\int_r^\infty \frac{n(t)}{t^{p+2}}\,dt\right)$ from Section 3.5. -/
noncomputable def betaIntegral (n : ℝ → ℝ) (p : ℕ) (ρ r : ℝ) : ℝ :=
  r ^ ((p : ℝ) - ρ) *
    ((∫ t in Set.Ioc 0 r, n t / t ^ (p + 1)) + r * (∫ t in Set.Ioi r, n t / t ^ (p + 2)))

/-- Unfolding lemma for `betaIntegral`. -/
theorem betaIntegral_def (n : ℝ → ℝ) (p : ℕ) (ρ r : ℝ) :
    betaIntegral n p ρ r =
      r ^ ((p : ℝ) - ρ) *
        ((∫ t in Set.Ioc 0 r, n t / t ^ (p + 1)) +
          r * (∫ t in Set.Ioi r, n t / t ^ (p + 2))) := by rfl

private theorem nonneg_of_mono_zero {n : ℝ → ℝ} {t₀ : ℝ} (hmono : Monotone n)
    (hzero : ∀ t ≤ t₀, n t = 0) (t : ℝ) : 0 ≤ n t := by
  rcases le_or_gt t t₀ with h | h
  · rw [hzero t h]
  · rw [← hzero t₀ le_rfl]; exact hmono h.le

private theorem exists_const_le_rpow_of_tendsto_zero {n : ℝ → ℝ} {ρ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0) (hρ : 0 < ρ)
    (htend : Tendsto (fun r ↦ n r / r ^ ρ) atTop (𝓝 0)) :
    ∃ C > 0, ∀ t > 0, n t ≤ C * t ^ ρ := by
  obtain ⟨R, hR⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let R' := max R t₀; let C := max 1 (n R' / t₀ ^ ρ)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t t₀ with ht1 | ht1
  · rw [hzero t ht1]; positivity
  · rcases le_or_gt t R' with ht2 | ht2
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos ht ρ)).mp
        ((div_le_div₀ (nonneg_of_mono_zero hmono hzero R') (hmono ht2)
          (Real.rpow_pos_of_pos ht₀ ρ) (Real.rpow_le_rpow ht₀.le ht1.le hρ.le)).trans
          (le_max_right _ _))
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos ht ρ)).mp
        ((hR t ((le_max_left _ _).trans ht2.le)).le.trans (le_max_left _ _))

private theorem integrableOn_Ioc_div_pow {n : ℝ → ℝ} {p : ℕ} {t₀ r : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0) :
    IntegrableOn (fun t : ℝ ↦ n t / t ^ (p + 1)) (Set.Ioc 0 r) := by
  refine (integrableOn_const (C := n r / t₀ ^ (p + 1)) (hs := measure_Ioc_lt_top.ne)).mono'
    (hmono.measurable.div (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht.1.le _))]
  rcases le_or_gt t t₀ with h | h
  · rw [hzero t h, zero_div]; exact div_nonneg (nonneg_of_mono_zero hmono hzero r) (by positivity)
  · exact div_le_div₀ (nonneg_of_mono_zero hmono hzero r) (hmono ht.2) (by positivity)
      (pow_le_pow_left₀ ht₀.le h.le _)

private theorem integrableOn_Ioi_div_pow {n : ℝ → ℝ} {p : ℕ} {ρ t₀ r : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hp1 : (p : ℝ) < ρ) (hp2 : ρ < (p : ℝ) + 1) (hr : 0 < r)
    (htend : Tendsto (fun r ↦ n r / r ^ ρ) atTop (𝓝 0)) :
    IntegrableOn (fun t : ℝ ↦ n t / t ^ (p + 2)) (Set.Ioi r) := by
  obtain ⟨C, _, hbd⟩ := exists_const_le_rpow_of_tendsto_zero ht₀ hmono hzero
    (lt_of_le_of_lt (Nat.cast_nonneg p) hp1) htend
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : ρ - ((p : ℝ) + 2) < -1) hr).const_mul C).mono'
    (hmono.measurable.div (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.norm_of_nonneg (div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht0.le _))]
  calc n t / t ^ (p + 2) ≤ C * t ^ ρ / t ^ (p + 2) :=
        div_le_div_of_nonneg_right (hbd t ht0) (pow_nonneg ht0.le _)
    _ = C * t ^ (ρ - ((p : ℝ) + 2)) := by
        rw [mul_div_assoc, Real.rpow_sub ht0, Real.rpow_add ht0, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_add]

private theorem integral_Ioc_rpow_le {a b α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hα : -1 < α) :
    ∫ t in Set.Ioc a b, t ^ α ≤ b ^ (α + 1) / (α + 1) := by
  rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl hα)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha _)) (by linarith)

private theorem tendsto_weight_mul_betaIntegral_zero {n w : ℝ → ℝ} {p : ℕ} {ρ t₀ A : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hp1 : (p : ℝ) < ρ) (hp2 : ρ < (p : ℝ) + 1) (hA : 0 < A)
    (hw_nn : ∀ r ≥ 1, 0 ≤ w r) (hw_mono : MonotoneOn w (Set.Ici 1))
    (hw_sqrt : ∀ r ≥ 1, w r ≤ A * w (Real.sqrt r))
    (hw_rpow : Tendsto (fun r ↦ w r * r ^ (-((ρ - (p : ℝ)) / 2))) atTop (𝓝 0))
    (hntend : Tendsto (fun r ↦ n r / r ^ ρ) atTop (𝓝 0))
    (hwtend : Tendsto (fun r ↦ w r * (n r / r ^ ρ)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ w r * betaIntegral n p ρ r) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_const_le_rpow_of_tendsto_zero ht₀ hmono hzero
    (lt_of_le_of_lt (Nat.cast_nonneg p) hp1) hntend
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := ε / (3 * (A / (ρ - (p : ℝ)) + 1 / ((p : ℝ) + 1 - ρ)))
  have hδ : 0 < δ := by
    have : 0 < A / (ρ - (p : ℝ)) + 1 / ((p : ℝ) + 1 - ρ) :=
      add_pos (div_pos hA (by linarith)) (div_pos zero_lt_one (by linarith))
    positivity
  obtain ⟨R₁, hR₁⟩ := (hwtend.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  have htend2 : Tendsto (fun r ↦ (C / (ρ - (p : ℝ))) * (w r * r ^ (-((ρ - (p : ℝ)) / 2))))
      atTop (𝓝 0) := by
    simpa using hw_rpow.const_mul (C / (ρ - (p : ℝ)))
  obtain ⟨R₂, hR₂⟩ :=
    (htend2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists_forall_of_atTop
  refine ⟨max (max 1 R₁ ^ 2) R₂, fun r hr ↦ ?_⟩
  have hsq : max 1 R₁ ^ 2 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := by nlinarith [le_max_left (1 : ℝ) R₁]
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hsqrt_ge : max 1 R₁ ≤ Real.sqrt r := (Real.le_sqrt (by positivity) hr0.le).mpr hsq
  have hsqrt1 : 1 ≤ Real.sqrt r := (le_max_left _ _).trans hsqrt_ge
  have hsqrtR1 : R₁ ≤ Real.sqrt r := (le_max_right _ _).trans hsqrt_ge
  have hsqrt_le : Real.sqrt r ≤ r := (Real.sqrt_le_left hr0.le).mpr (by nlinarith)
  have hint_Ioc := integrableOn_Ioc_div_pow (p := p) (r := r) ht₀ hmono hzero
  have hint_Ioi := integrableOn_Ioi_div_pow ht₀ hmono hzero hp1 hp2 hr0 hntend
  have hbeta_nn : 0 ≤ betaIntegral n p ρ r := by
    rw [betaIntegral_def]
    exact mul_nonneg (Real.rpow_nonneg hr0.le _) (add_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht.1.le _))
      (mul_nonneg hr0.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg (hr0.trans ht).le _))))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hw_nn r hr1) hbeta_nn), betaIntegral_def]
  have hsplit : ∫ t in Set.Ioc 0 r, n t / t ^ (p + 1) =
      (∫ t in Set.Ioc 0 (Real.sqrt r), n t / t ^ (p + 1)) +
      (∫ t in Set.Ioc (Real.sqrt r) r, n t / t ^ (p + 1)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hsqrt_le))
      (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left (Real.sqrt_nonneg r))),
      Set.Ioc_union_Ioc_eq_Ioc (Real.sqrt_nonneg r) hsqrt_le]
  have hpart1 : w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc 0 (Real.sqrt r), n t / t ^ (p + 1)) ≤
      ε / 3 := by
    have hle : ∫ t in Set.Ioc 0 (Real.sqrt r), n t / t ^ (p + 1) ≤
        ∫ t in Set.Ioc 0 (Real.sqrt r), C * t ^ (ρ - (p : ℝ) - 1) :=
      setIntegral_mono_on (hint_Ioc.mono_set (Set.Ioc_subset_Ioc_right hsqrt_le))
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul C)
        measurableSet_Ioc fun t ht ↦
          (div_le_div_of_nonneg_right (hbd t ht.1) (pow_nonneg ht.1.le _)).trans_eq <| by
            rw [mul_div_assoc, Real.rpow_sub ht.1, Real.rpow_sub ht.1, Real.rpow_natCast,
              Real.rpow_one, div_div, pow_succ]
    have hv : ∫ t in Set.Ioc 0 (Real.sqrt r), C * t ^ (ρ - (p : ℝ) - 1) ≤
        C * (Real.sqrt r) ^ (ρ - (p : ℝ)) / (ρ - (p : ℝ)) := by
      rw [integral_const_mul, mul_div_assoc]
      have hα : -1 < ρ - (p : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_left (by
        simpa [sub_add_cancel] using integral_Ioc_rpow_le le_rfl (Real.sqrt_nonneg r) hα) hC.le
    calc w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc 0 (Real.sqrt r), n t / t ^ (p + 1))
        ≤ w r * r ^ ((p : ℝ) - ρ) * (C * (Real.sqrt r) ^ (ρ - (p : ℝ)) / (ρ - (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (hle.trans hv) (mul_nonneg (hw_nn r hr1) (by positivity))
      _ = (C / (ρ - (p : ℝ))) * (w r * r ^ (-((ρ - (p : ℝ)) / 2))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
          have hc : r ^ ((p : ℝ) - ρ) * r ^ (1 / 2 * (ρ - (p : ℝ))) =
              r ^ (-((ρ - (p : ℝ)) / 2)) := by rw [← Real.rpow_add hr0]; congr 1; ring
          rw [← hc]; ring
      _ ≤ ε / 3 := by simpa using (hR₂ r ((le_max_right _ _).trans hr)).le
  have hpart2 : w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc (Real.sqrt r) r, n t / t ^ (p + 1)) ≤
      A * δ / (ρ - (p : ℝ)) := by
    have hle : ∫ t in Set.Ioc (Real.sqrt r) r, w r * (n t / t ^ (p + 1)) ≤
        ∫ t in Set.Ioc (Real.sqrt r) r, A * δ * t ^ (ρ - (p : ℝ) - 1) :=
      setIntegral_mono_on
        ((hint_Ioc.mono_set (Set.Ioc_subset_Ioc_left (Real.sqrt_nonneg r))).const_mul _)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul (A * δ))
        measurableSet_Ioc fun t ht ↦ by
          have ht1 : 1 ≤ t := hsqrt1.trans ht.1.le; have ht0 : 0 < t := zero_lt_one.trans_le ht1
          have hwr := (hw_sqrt r hr1).trans
            (mul_le_mul_of_nonneg_left (hw_mono hsqrt1 ht1 ht.1.le) hA.le)
          have hwt := (hR₁ t (hsqrtR1.trans ht.1.le)).le
          calc w r * (n t / t ^ (p + 1))
              ≤ (A * w t) * (n t / t ^ (p + 1)) :=
                mul_le_mul_of_nonneg_right hwr
                  (div_nonneg (nonneg_of_mono_zero hmono hzero t) (by positivity))
            _ = A * (w t * (n t / t ^ ρ)) * (t ^ ρ / t ^ (p + 1)) := by
                field_simp [(Real.rpow_pos_of_pos ht0 ρ).ne']
            _ ≤ A * δ * t ^ (ρ - (p : ℝ) - 1) := by
                rw [show t ^ ρ / t ^ (p + 1) = t ^ (ρ - (p : ℝ) - 1) by
                  rw [Real.rpow_sub ht0, Real.rpow_sub ht0, Real.rpow_natCast,
                    Real.rpow_one, div_div, pow_succ]]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hA.le)
                  (Real.rpow_nonneg ht0.le _)
    have hv : ∫ t in Set.Ioc (Real.sqrt r) r, A * δ * t ^ (ρ - (p : ℝ) - 1) ≤
        A * δ * r ^ (ρ - (p : ℝ)) / (ρ - (p : ℝ)) := by
      rw [integral_const_mul, mul_div_assoc]
      have hα : -1 < ρ - (p : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_left (by
        simpa [sub_add_cancel] using
          integral_Ioc_rpow_le (Real.sqrt_nonneg r) hsqrt_le hα) (by positivity)
    calc w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc (Real.sqrt r) r, n t / t ^ (p + 1))
        = r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc (Real.sqrt r) r, w r * (n t / t ^ (p + 1))) := by
          rw [integral_const_mul]; ring
      _ ≤ r ^ ((p : ℝ) - ρ) * (A * δ * r ^ (ρ - (p : ℝ)) / (ρ - (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (hle.trans hv) (Real.rpow_nonneg hr0.le _)
      _ = A * δ / (ρ - (p : ℝ)) := by
          have hc : r ^ ((p : ℝ) - ρ) * r ^ (ρ - (p : ℝ)) = 1 := by rw [← Real.rpow_add hr0]; simp
          rw [show r ^ ((p : ℝ) - ρ) * (A * δ * r ^ (ρ - (p : ℝ)) / (ρ - (p : ℝ))) =
            (A * δ / (ρ - (p : ℝ))) * (r ^ ((p : ℝ) - ρ) * r ^ (ρ - (p : ℝ))) by ring, hc, mul_one]
  have hpart3 : w r * r ^ ((p : ℝ) - ρ) * (r * ∫ t in Set.Ioi r, n t / t ^ (p + 2)) ≤
      δ / ((p : ℝ) + 1 - ρ) := by
    have hle : ∫ t in Set.Ioi r, w r * (n t / t ^ (p + 2)) ≤
        ∫ t in Set.Ioi r, δ * t ^ (ρ - ((p : ℝ) + 2)) :=
      setIntegral_mono_on (hint_Ioi.const_mul _)
        ((integrableOn_Ioi_rpow_of_lt (by linarith) hr0).const_mul δ)
        measurableSet_Ioi fun t ht ↦ by
          have ht1 : 1 ≤ t := hr1.trans ht.le; have ht0 : 0 < t := zero_lt_one.trans_le ht1
          have hwt := (hR₁ t (hsqrtR1.trans (hsqrt_le.trans ht.le))).le
          calc w r * (n t / t ^ (p + 2))
              ≤ w t * (n t / t ^ (p + 2)) := mul_le_mul_of_nonneg_right (hw_mono hr1 ht1 ht.le)
                (div_nonneg (nonneg_of_mono_zero hmono hzero t) (by positivity))
            _ = (w t * (n t / t ^ ρ)) * (t ^ ρ / t ^ (p + 2)) := by
                field_simp [(Real.rpow_pos_of_pos ht0 ρ).ne']
            _ ≤ δ * t ^ (ρ - ((p : ℝ) + 2)) := by
                rw [show t ^ ρ / t ^ (p + 2) = t ^ (ρ - ((p : ℝ) + 2)) by
                  rw [Real.rpow_sub ht0, Real.rpow_add ht0, Real.rpow_natCast,
                    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_add]]
                exact mul_le_mul_of_nonneg_right hwt (Real.rpow_nonneg ht0.le _)
    have hv : ∫ t in Set.Ioi r, δ * t ^ (ρ - ((p : ℝ) + 2)) =
        δ * r ^ (ρ - ((p : ℝ) + 1)) / ((p : ℝ) + 1 - ρ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr0,
        show ρ - ((p : ℝ) + 2) + 1 = ρ - ((p : ℝ) + 1) by ring,
        show ρ - ((p : ℝ) + 1) = -((p : ℝ) + 1 - ρ) by ring, neg_div_neg_eq, mul_div_assoc]
    calc w r * r ^ ((p : ℝ) - ρ) * (r * ∫ t in Set.Ioi r, n t / t ^ (p + 2))
        = r ^ ((p : ℝ) - ρ) * r * (∫ t in Set.Ioi r, w r * (n t / t ^ (p + 2))) := by
          rw [integral_const_mul]; ring
      _ ≤ r ^ ((p : ℝ) - ρ) * r * (δ * r ^ (ρ - ((p : ℝ) + 1)) / ((p : ℝ) + 1 - ρ)) := by
          rw [← hv]; exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = δ / ((p : ℝ) + 1 - ρ) := by
          have hc : r ^ ((p : ℝ) - ρ) * r * r ^ (ρ - ((p : ℝ) + 1)) = 1 := by
            calc r ^ ((p : ℝ) - ρ) * r * r ^ (ρ - ((p : ℝ) + 1))
                = r ^ ((p : ℝ) - ρ) * r ^ (1 : ℝ) * r ^ (ρ - ((p : ℝ) + 1)) := by rw [Real.rpow_one]
              _ = r ^ ((p : ℝ) - ρ + 1 + (ρ - ((p : ℝ) + 1))) := by
                  rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
              _ = 1 := by ring_nf; exact Real.rpow_zero r
          rw [show r ^ ((p : ℝ) - ρ) * r * (δ * r ^ (ρ - ((p : ℝ) + 1)) / ((p : ℝ) + 1 - ρ)) =
            (δ / ((p : ℝ) + 1 - ρ)) * (r ^ ((p : ℝ) - ρ) * r * r ^ (ρ - ((p : ℝ) + 1))) by ring,
            hc, mul_one]
  have hsum23 : A * δ / (ρ - (p : ℝ)) + δ / ((p : ℝ) + 1 - ρ) = ε / 3 := by
    have hden : A / (ρ - (p : ℝ)) + 1 / ((p : ℝ) + 1 - ρ) ≠ 0 :=
      (add_pos (div_pos hA (by linarith)) (div_pos zero_lt_one (by linarith))).ne'
    dsimp only [δ]; field_simp [hden]
  rw [show w r * (r ^ ((p : ℝ) - ρ) * ((∫ t in Set.Ioc 0 r, n t / t ^ (p + 1)) +
    r * (∫ t in Set.Ioi r, n t / t ^ (p + 2)))) =
    w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc 0 (Real.sqrt r), n t / t ^ (p + 1)) +
    w r * r ^ ((p : ℝ) - ρ) * (∫ t in Set.Ioc (Real.sqrt r) r, n t / t ^ (p + 1)) +
    w r * r ^ ((p : ℝ) - ρ) * (r * ∫ t in Set.Ioi r, n t / t ^ (p + 2)) by rw [hsplit]; ring]
  linarith

/-- If $n(r) / r^\rho \to 0$ with $p < \rho < p + 1$, then $\beta(r) \to 0$ as $r \to \infty$. -/
theorem tendsto_betaIntegral_zero {n : ℝ → ℝ} {p : ℕ} {ρ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hp1 : (p : ℝ) < ρ) (hp2 : ρ < (p : ℝ) + 1)
    (htend : Tendsto (fun r ↦ n r / r ^ ρ) atTop (𝓝 0)) :
    Tendsto (betaIntegral n p ρ) atTop (𝓝 0) := by
  simpa using tendsto_weight_mul_betaIntegral_zero (w := fun _ ↦ (1 : ℝ)) (A := 1)
    ht₀ hmono hzero hp1 hp2 zero_lt_one (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by norm_num) (by simpa using tendsto_rpow_neg_atTop (half_pos (sub_pos.mpr hp1)))
    htend (by simpa using htend)

/-- Integral-transform asymptotics (`\label{eq7}`, Section 3.5 line 805):
$\ln r \cdot n(r) / r^\rho \to 0$ implies $\ln r \cdot \beta(r) \to 0$ when $p < \rho < p + 1$. -/
theorem tendsto_log_mul_betaIntegral_zero {n : ℝ → ℝ} {p : ℕ} {ρ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hmono : Monotone n) (hzero : ∀ t ≤ t₀, n t = 0)
    (hp1 : (p : ℝ) < ρ) (hp2 : ρ < (p : ℝ) + 1)
    (htend : Tendsto (fun r ↦ Real.log r * (n r / r ^ ρ)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ Real.log r * betaIntegral n p ρ r) atTop (𝓝 0) := by
  have hntend : Tendsto (fun r ↦ n r / r ^ ρ) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ htend
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact div_nonneg (nonneg_of_mono_zero hmono hzero r) (Real.rpow_nonneg hr.le _)
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
      exact le_mul_of_one_le_left
        (div_nonneg (nonneg_of_mono_zero hmono hzero r)
          (Real.rpow_nonneg ((Real.exp_pos 1).trans_le hr).le _))
        (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr)
  have hlog_rpow : Tendsto (fun r : ℝ ↦ Real.log r * r ^ (-((ρ - (p : ℝ)) / 2))) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (half_pos (sub_pos.mpr hp1))).tendsto_div_nhds_zero).congr'
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [div_eq_mul_inv, Real.rpow_neg hr.le])
  exact tendsto_weight_mul_betaIntegral_zero (w := Real.log) (A := 2)
    ht₀ hmono hzero hp1 hp2 two_pos (fun r hr ↦ Real.log_nonneg hr)
    (fun a ha b _ hab ↦ Real.log_le_log (zero_lt_one.trans_le ha) hab)
    (fun r hr ↦ by rw [Real.log_sqrt (zero_lt_one.trans_le hr).le]; ring_nf; exact le_rfl)
    hlog_rpow hntend htend

/-! ### 6. Canonical product bound (Lemma 2, lines 960 and 977) -/

/-- Counting function $n_s(t) = \#\{i \in \mathbb{N} : t^{-1} < s_i\}$ of a nonnegative sequence. -/
noncomputable def seqCountingFun (s : ℕ → ℝ≥0) (t : ℝ) : ℝ :=
  if 0 < t then ((Set.encard {i : ℕ | t⁻¹ < (s i : ℝ)}).toNat : ℝ) else 0

/-- Unfolding lemma for `seqCountingFun`. -/
theorem seqCountingFun_def (s : ℕ → ℝ≥0) (t : ℝ) :
    seqCountingFun s t =
      if 0 < t then ((Set.encard {i : ℕ | t⁻¹ < (s i : ℝ)}).toNat : ℝ) else 0 := by rfl

/-- For the singular values of an operator $T$, `seqCountingFun T.singularValue = countingFun T`. -/
theorem seqCountingFun_singularValue_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    seqCountingFun T.singularValue = countingFun T := by
  ext r; rw [seqCountingFun_def, countingFun_def, ContinuousLinearMap.singularValueCount_def]

private theorem seqCountingFun_finite {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    {i : ℕ | t⁻¹ < (s i : ℝ)}.Finite := by
  obtain ⟨N, hN⟩ := (hs_tend.eventually (gt_mem_nhds (inv_pos.mpr ht))).exists_forall_of_atTop
  exact (Set.finite_lt_nat N).subset fun i hi ↦ by
    by_contra h; exact (not_le_of_gt hi) (hN i (not_lt.mp h)).le

/-- Monotonicity of `seqCountingFun s` when `s i → 0`. -/
theorem seqCountingFun_mono {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) : Monotone (seqCountingFun s) := by
  intro t₁ t₂ h
  by_cases h1 : 0 < t₁
  · have h2 : 0 < t₂ := h1.trans_le h
    simp only [seqCountingFun, h1, h2, ↓reduceIte]
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat
      (Set.encard_le_encard fun i hi ↦ (inv_anti₀ h1 h).trans_lt hi)
      ((seqCountingFun_finite hs_tend h2).encard_lt_top.ne))
  · simp only [seqCountingFun, h1, ↓reduceIte]; split_ifs <;> positivity

/-- Existence of a threshold `t₀ > 0` below which `seqCountingFun s` vanishes identically. -/
theorem exists_pos_seqCountingFun_eq_zero {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) :
    ∃ t₀ > 0, ∀ t ≤ t₀, seqCountingFun s t = 0 := by
  obtain ⟨M, hM⟩ := hs_tend.bddAbove_range
  have hM0 : 0 ≤ M := (s 0).coe_nonneg.trans (hM ⟨0, rfl⟩)
  refine ⟨(M + 1)⁻¹, by positivity, fun t ht ↦ ?_⟩
  by_cases ht0 : 0 < t
  · simp only [seqCountingFun, ht0, ↓reduceIte]
    have hemp : {i : ℕ | t⁻¹ < (s i : ℝ)} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hM ⟨i, rfl⟩).trans (by
        have h1 : M + 1 ≤ t⁻¹ := (le_inv_comm₀ ht0 (by linarith)).mp ht; linarith)
    simp [hemp]
  · simp [seqCountingFun, ht0]

private theorem lintegral_Ioi_kernel_eq_log {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Set.Ioi a⁻¹, ENNReal.ofReal (r / (t * (t + r))) =
      ENNReal.ofReal (Real.log (1 + r * a)) := by
  let F : ℝ → ℝ := fun t ↦ Real.log t - Real.log (t + r)
  have hderiv : ∀ t ∈ Set.Ici a⁻¹, HasDerivAt F (r / (t * (t + r))) t := fun t ht ↦ by
    have ht0 : 0 < t := (inv_pos.mpr ha).trans_le ht
    have htr : 0 < t + r := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log (x + r))
        (t⁻¹ - (t + r)⁻¹) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log (x + r))
          (t⁻¹ - 1 / (t + r)) t :=
        (Real.hasDerivAt_log ht0.ne').sub (((hasDerivAt_id t).add_const r).log htr.ne')
      simpa only [one_div] using hd
    refine h1.congr_deriv ?_
    field_simp [ht0.ne', htr.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + r / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ -Real.log (1 + r / t)) atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hdiv : 1 + r / t = (t + r) / t := by field_simp
    rw [hdiv, Real.log_div (by linarith) ht.ne']; dsimp only [F]; ring
  have hnn : ∀ t ∈ Set.Ioi a⁻¹, 0 ≤ r / (t * (t + r)) := fun t ht ↦ by
    have ht0 : 0 < t := (inv_pos.mpr ha).trans ht; positivity
  have hval : ∫ t in Set.Ioi a⁻¹, r / (t * (t + r)) = Real.log (1 + r * a) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, zero_sub]
    dsimp only [F]
    rw [show a⁻¹ + r = (1 + r * a) / a by field_simp,
      Real.log_inv, Real.log_div (by positivity) ha.ne']; ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hnn t ht

private theorem lintegral_sum_log_le_beta {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcount : Tendsto (fun t ↦ seqCountingFun s t / t ^ ρ) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∑' i : ℕ, ENNReal.ofReal (Real.log (1 + r * (s i : ℝ))) ≤
      ENNReal.ofReal (betaIntegral (seqCountingFun s) 0 ρ r * r ^ ρ) := by
  let A : ℕ → Set ℝ := fun i ↦ if 0 < s i then Set.Ioi ((s i : ℝ)⁻¹) else ∅
  have hA_meas (i : ℕ) : MeasurableSet (A i) := by
    dsimp only [A]; split_ifs <;> [exact measurableSet_Ioi; exact MeasurableSet.empty]
  let K : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (r / (t * (t + r)))
  have hK_meas : Measurable K :=
    (measurable_const.div (measurable_id.mul (measurable_id.add measurable_const))).ennreal_ofReal
  have hterm (i : ℕ) : ENNReal.ofReal (Real.log (1 + r * (s i : ℝ))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (A i).indicator K t := by
    dsimp only [A]; split_ifs with hi
    · rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (inv_nonneg.mpr (s i).coe_nonneg))]
      exact (lintegral_Ioi_kernel_eq_log hi hr).symm
    · have h0 : (s i : ℝ) = 0 := by exact_mod_cast le_antisymm (not_lt.mp hi) (s i).2
      simp [h0]
  have htonelli : ∑' i : ℕ, ENNReal.ofReal (Real.log (1 + r * (s i : ℝ))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (seqCountingFun s t * (r / (t * (t + r)))) := by
    simp_rw [hterm]
    rw [← lintegral_tsum (fun i ↦ (hK_meas.indicator (hA_meas i)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hind (i : ℕ) : (A i).indicator K t = (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * K t := by
      by_cases h : t ∈ A i <;> simp [h]
    have hmem (i : ℕ) : t ∈ A i ↔ t⁻¹ < (s i : ℝ) := by
      dsimp only [A]; split_ifs with hi
      · exact inv_lt_comm₀ hi ht0
      · have h0 : (s i : ℝ) = 0 := by exact_mod_cast le_antisymm (not_lt.mp hi) (s i).2
        simp [h0, (inv_pos.mpr ht0).not_gt]
    have hfin := seqCountingFun_finite hs_tend ht0
    have hsum_ind : (∑' i : ℕ, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
        ENNReal.ofReal (seqCountingFun s t) := by
      rw [tsum_eq_sum (s := hfin.toFinset) fun i hi ↦ by
        simp [show t ∉ A i from fun h ↦ hi (hfin.mem_toFinset.mpr ((hmem i).mp h))]]
      have hcongr : ∑ i ∈ hfin.toFinset, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
          ∑ _i ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(hmem i).mpr (hfin.mem_toFinset.mp hi)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, seqCountingFun, ite_eq_left ht0,
        ENNReal.ofReal_natCast, hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    simp_rw [hind, ENNReal.tsum_mul_right, hsum_ind]
    rw [ENNReal.ofReal_mul (by simp [seqCountingFun, ht0])]
  rw [htonelli, (Set.Ioc_union_Ioi_eq_Ioi hr.le).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  obtain ⟨t₀, ht₀, hzero⟩ := exists_pos_seqCountingFun_eq_zero hs_tend
  have hmono := seqCountingFun_mono hs_tend
  have hint1 := integrableOn_Ioc_div_pow (p := 0) (r := r) ht₀ hmono hzero
  have hint2 := integrableOn_Ioi_div_pow (p := 0) ht₀ hmono hzero (by simpa using hρ0)
    (by simpa using hρ1) hr hcount
  have hle1 : ∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal (seqCountingFun s t * (r / (t * (t + r)))) ≤
      ENNReal.ofReal (∫ t in Set.Ioc 0 r, seqCountingFun s t / t ^ (0 + 1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht.1.le _))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [zero_add, pow_one, div_eq_mul_inv (seqCountingFun s t)]
    refine mul_le_mul_of_nonneg_left ?_ (nonneg_of_mono_zero hmono hzero t)
    have htr : 0 < t * (t + r) := mul_pos ht.1 (add_pos ht.1 hr)
    rw [div_le_iff₀ htr]
    calc r = t * r * t⁻¹ := by field_simp [ht.1.ne']
      _ ≤ t * (t + r) * t⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ht.1]) ht.1.le)
            (inv_nonneg.mpr ht.1.le)
      _ = t⁻¹ * (t * (t + r)) := by ring
  have hle2 : ∫⁻ t in Set.Ioi r, ENNReal.ofReal (seqCountingFun s t * (r / (t * (t + r)))) ≤
      ENNReal.ofReal (r * ∫ t in Set.Ioi r, seqCountingFun s t / t ^ (0 + 2)) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint2.const_mul r) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hr.le (div_nonneg (nonneg_of_mono_zero hmono hzero t)
        (pow_nonneg (hr.trans ht).le _)))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show r * (seqCountingFun s t / t ^ (0 + 2)) = seqCountingFun s t * (r / t ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hr.le (sq_pos_of_pos (hr.trans ht)) (by nlinarith [hr.trans ht]))
      (nonneg_of_mono_zero hmono hzero t)
  have h1_nn : 0 ≤ ∫ t in Set.Ioc 0 r, seqCountingFun s t / t ^ (0 + 1) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht.1.le _)
  have h2_nn : 0 ≤ r * ∫ t in Set.Ioi r, seqCountingFun s t / t ^ (0 + 2) :=
    mul_nonneg hr.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg (hr.trans ht).le _))
  refine (add_le_add hle1 hle2).trans_eq ?_
  rw [← ENNReal.ofReal_add h1_nn h2_nn, betaIntegral_def]; congr 1
  simp only [Nat.cast_zero, zero_sub]
  rw [mul_assoc, mul_comm _ (r ^ ρ), ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul]

private theorem summable_of_tsum_ofReal_lt_top {f : ℕ → ℝ} (hnn : ∀ i, 0 ≤ f i)
    (hlt : ∑' i : ℕ, ENNReal.ofReal (f i) < ⊤) : Summable f := by
  let g : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hcoe : (fun i : ℕ ↦ (g i : ℝ)) = f := funext fun i ↦ Real.coe_toNNReal (f i) (hnn i)
  rw [← hcoe, ← ENNReal.tsum_coe_ne_top_iff_summable_coe]
  exact hlt.ne

/-- Multipliability of $\prod_{i=0}^\infty (1 + r s_i)$ when $0 < \rho < 1$ and
$n_s(t) / t^\rho \to 0$. -/
theorem multipliable_one_add_mul_of_tendsto_seqCountingFun {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcount : Tendsto (fun t ↦ seqCountingFun s t / t ^ ρ) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Multipliable (fun i : ℕ ↦ 1 + r * (s i : ℝ)) := by
  have hsum := summable_of_tsum_ofReal_lt_top
    (fun i ↦ Real.log_nonneg (by linarith [mul_nonneg hr.le (s i).coe_nonneg]))
    ((lintegral_sum_log_le_beta hs_tend hρ0 hρ1 hcount hr).trans_lt ENNReal.ofReal_lt_top)
  have hprod := hsum.hasSum.rexp
  rw [show (Real.exp ∘ fun i : ℕ ↦ Real.log (1 + r * (s i : ℝ))) =
    fun i : ℕ ↦ 1 + r * (s i : ℝ) from funext fun i ↦
      Real.exp_log (by linarith [mul_nonneg hr.le (s i).coe_nonneg])] at hprod
  exact hprod.multipliable

/-- Lemma 2 canonical product bound (Section 3.5, lines 960 and 977):
$\prod_{i=0}^\infty (1 + r s_i) \le \exp(\beta(r) r^\rho)$ for $r > 0$ when $0 < \rho < 1$ and
$n_s(t) / t^\rho \to 0$. -/
theorem tprod_one_add_mul_le_exp_beta {s : ℕ → ℝ≥0}
    (hs_tend : Tendsto (fun i ↦ (s i : ℝ)) atTop (𝓝 0)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcount : Tendsto (fun t ↦ seqCountingFun s t / t ^ ρ) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∏' i : ℕ, (1 + r * (s i : ℝ)) ≤ Real.exp (betaIntegral (seqCountingFun s) 0 ρ r * r ^ ρ) := by
  have hle_enn := lintegral_sum_log_le_beta hs_tend hρ0 hρ1 hcount hr
  have hnn : ∀ i : ℕ, 0 ≤ Real.log (1 + r * (s i : ℝ)) := fun i ↦
    Real.log_nonneg (by linarith [mul_nonneg hr.le (s i).coe_nonneg])
  have hsum := summable_of_tsum_ofReal_lt_top hnn (hle_enn.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨t₀, _, hzero⟩ := exists_pos_seqCountingFun_eq_zero hs_tend
  have hmono := seqCountingFun_mono hs_tend
  have hbnn : 0 ≤ betaIntegral (seqCountingFun s) 0 ρ r * r ^ ρ := by
    rw [betaIntegral_def]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (add_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg ht.1.le _))
      (mul_nonneg hr.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        div_nonneg (nonneg_of_mono_zero hmono hzero t) (pow_nonneg (hr.trans ht).le _)))))
      (Real.rpow_nonneg hr.le _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at hle_enn
  have htsum_le := (ENNReal.ofReal_le_ofReal_iff hbnn).mp hle_enn
  have hprod := hsum.hasSum.rexp
  rw [show (Real.exp ∘ fun i : ℕ ↦ Real.log (1 + r * (s i : ℝ))) =
    fun i : ℕ ↦ 1 + r * (s i : ℝ) from funext fun i ↦
      Real.exp_log (by linarith [mul_nonneg hr.le (s i).coe_nonneg])] at hprod
  rw [hprod.tprod_eq]; exact Real.exp_le_exp.mpr htsum_le

/-- Specialization of `tprod_one_add_mul_le_exp_beta` to the singular values of a compact operator
$T$ on a complex Hilbert space. -/
theorem tprod_one_add_mul_singularValue_le_exp_beta {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : IsCompactOperator T) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcount : Tendsto (fun t ↦ countingFun T t / t ^ ρ) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∏' i : ℕ, (1 + r * (T.singularValue i : ℝ)) ≤
      Real.exp (betaIntegral (countingFun T) 0 ρ r * r ^ ρ) := by
  have hs_tend : Tendsto (fun i ↦ (T.singularValue i : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hT.tendsto_singularValue
  rw [← seqCountingFun_singularValue_eq T] at hcount ⊢
  exact tprod_one_add_mul_le_exp_beta hs_tend hρ0 hρ1 hcount hr

/-! ### 7. Agranovich power-gap lemma (Section 3.5, lines 891–914) -/

private theorem tendsto_div_add_one_of_tendsto_diff {ξ : ℕ → ℝ} (hnn : ∀ n, 0 ≤ ξ n)
    (hdiff : Tendsto (fun n : ℕ ↦ ξ (n + 1) - ξ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ξ n / (n + 1 : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := ((tendsto_const_nhds (x := ξ N).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).eventually
    (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have htele : ∑ k ∈ Finset.range (n - N), (ξ (N + (k + 1)) - ξ (N + k)) = ξ n - ξ N := by
    have h := Finset.sum_range_sub (fun k ↦ ξ (N + k)) (n - N)
    simpa [Nat.add_sub_of_le hnN] using h
  have hle : ∀ k ∈ Finset.range (n - N), ξ (N + (k + 1)) - ξ (N + k) ≤ ε / 2 := fun k _ ↦ by
    have := hN (N + k) (Nat.le_add_right N k); rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hsum : ∑ k ∈ Finset.range (n - N), (ξ (N + (k + 1)) - ξ (N + k)) ≤
      ((n - N : ℕ) : ℝ) * (ε / 2) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hle
  have hξ_le : ξ n ≤ ξ N + (n + 1 : ℝ) * (ε / 2) := by
    have hcard : ((n - N : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Nat.sub_le n N).trans (Nat.le_succ n)
    linarith [mul_le_mul_of_nonneg_right hcard (half_pos hε).le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hnn n) (by positivity))]
  calc ξ n / (n + 1 : ℝ) ≤ (ξ N + (n + 1 : ℝ) * (ε / 2)) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right hξ_le (by positivity)
    _ = ξ N / (n + 1 : ℝ) + ε / 2 := by rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    _ < ε / 2 + ε / 2 := add_lt_add_left (hM n ((le_max_right _ _).trans hn)) _
    _ = ε := add_halves ε

/-- Agranovich power-gap lemma (Section 3.5, lines 891–914): for $p > 0$ and a positive
non-decreasing sequence $\mu_n$ not satisfying $\mu_n / (n + 1)^p \to 0$, there exists $K > 0$
such that $\mu_{n+1} - \mu_n \ge K \mu_n^{(p-1)/p}$ for infinitely many $n$. -/
theorem exists_frequently_power_gap {p : ℝ} (hp : 0 < p) {μ : ℕ → ℝ}
    (hμ0 : 0 < μ 0) (hmono : Monotone μ)
    (hnot : ¬ Tendsto (fun n : ℕ ↦ μ n / (n + 1 : ℝ) ^ p) atTop (𝓝 0)) :
    ∃ K > 0, ∃ᶠ n in atTop, K * (μ n) ^ ((p - 1) / p) ≤ μ (n + 1) - μ n := by
  by_contra h; push Not at h
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ hμ0.trans_le (hmono n.zero_le)
  have hgap : Tendsto (fun n : ℕ ↦ (μ (n + 1) - μ n) / (μ n) ^ ((p - 1) / p)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (h ε hε).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (μ n) ^ ((p - 1) / p) := Real.rpow_pos_of_pos (hμ_pos n) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ n)))
      hden.le), div_lt_iff₀ hden]
    exact hN n hn
  let ξ : ℕ → ℝ := fun n ↦ (μ n) ^ (1 / p)
  have hξ_pos : ∀ n, 0 < ξ n := fun n ↦ Real.rpow_pos_of_pos (hμ_pos n) _
  have hξ_mono : Monotone ξ := fun m n hmn ↦
    Real.rpow_le_rpow (hμ_pos m).le (hmono hmn) (one_div_nonneg.mpr hp.le)
  have hξ_pow (n : ℕ) : (ξ n) ^ p = μ n := by
    dsimp only [ξ]; rw [← Real.rpow_mul (hμ_pos n).le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hξ_pm1 (n : ℕ) : (ξ n) ^ (p - 1) = (μ n) ^ ((p - 1) / p) := by
    dsimp only [ξ]; rw [← Real.rpow_mul (hμ_pos n).le, one_div_mul_eq_div]
  have hmvt : ∀ n : ℕ, ξ n < ξ (n + 1) →
      ∃ c ∈ Set.Ioo (ξ n) (ξ (n + 1)), p * c ^ (p - 1) * (ξ (n + 1) - ξ n) = μ (n + 1) - μ n := by
    intro n hlt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ p * x ^ (p - 1)) hlt
      (fun x hx ↦ (Real.continuousAt_rpow_const x p
        (Or.inl ((hξ_pos n).trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl ((hξ_pos n).trans hx.1).ne'))
    exact ⟨c, hc, by rw [hmv, hξ_pow, hξ_pow, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']⟩
  have hdiff_tend : Tendsto (fun n : ℕ ↦ ξ (n + 1) - ξ n) atTop (𝓝 0) := by
    rcases le_or_gt 1 p with hp1 | hp1
    · refine squeeze_zero (fun n ↦ sub_nonneg.mpr (hξ_mono (Nat.le_succ n))) (fun n ↦ ?_)
        (by simpa using hgap.const_mul p⁻¹)
      rcases eq_or_lt_of_le (hξ_mono (Nat.le_succ n)) with heq | hlt
      · rw [heq, sub_self]; exact mul_nonneg (inv_nonneg.mpr hp.le)
          (div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ n))) (Real.rpow_nonneg (hμ_pos n).le _))
      · obtain ⟨c, hc, hmv⟩ := hmvt n hlt
        have hstep : p * (μ n) ^ ((p - 1) / p) * (ξ (n + 1) - ξ n) ≤ μ (n + 1) - μ n := by
          rw [← hmv, ← hξ_pm1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hξ_pos n).le hc.1.le (sub_nonneg.mpr hp1)) hp.le)
            (sub_nonneg.mpr hlt.le)
        have hden : 0 < (μ n) ^ ((p - 1) / p) := Real.rpow_pos_of_pos (hμ_pos n) _
        calc ξ (n + 1) - ξ n
            = p⁻¹ * ((p * (μ n) ^ ((p - 1) / p) * (ξ (n + 1) - ξ n)) / (μ n) ^ ((p - 1) / p)) := by
              field_simp [hp.ne', hden.ne']
          _ ≤ p⁻¹ * ((μ (n + 1) - μ n) / (μ n) ^ ((p - 1) / p)) := by gcongr
    · have hratio_sub : Tendsto (fun n : ℕ ↦ (ξ (n + 1) / ξ n) ^ p - 1) atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ sub_nonneg.mpr (Real.one_le_rpow
          ((one_le_div (hξ_pos n)).mpr (hξ_mono (Nat.le_succ n))) hp.le)) (fun n ↦ ?_)
          (by simpa using hgap.div_const (ξ 0))
        rw [show (ξ (n + 1) / ξ n) ^ p - 1 = ((μ (n + 1) - μ n) / (μ n) ^ ((p - 1) / p)) / ξ n by
          rw [Real.div_rpow (hξ_pos _).le (hξ_pos _).le, hξ_pow, hξ_pow, ← hξ_pm1, div_div,
            ← Real.rpow_add_one (hξ_pos n).ne', sub_add_cancel, hξ_pow, sub_div,
            div_self (hμ_pos n).ne']]
        exact div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ n)))
          (Real.rpow_nonneg (hμ_pos n).le _)) (hξ_pos 0) (hξ_mono n.zero_le)
      have hratio : Tendsto (fun n : ℕ ↦ ξ (n + 1) / ξ n) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((ξ (n + 1) / ξ n) ^ p) ^ (1 / p)) atTop
            (𝓝 ((1 : ℝ) ^ (1 / p))) :=
          ((Real.continuousAt_rpow_const (1 : ℝ) (1 / p) (Or.inl one_ne_zero)).tendsto).comp
            (by simpa using hratio_sub.add_const 1)
        simpa [Real.one_rpow] using h1.congr fun n ↦ by
          rw [← Real.rpow_mul (div_nonneg (hξ_pos _).le (hξ_pos _).le),
            mul_one_div_cancel hp.ne', Real.rpow_one]
      have hratio_1mp : Tendsto (fun n : ℕ ↦ (ξ (n + 1) / ξ n) ^ (1 - p)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (ξ (n + 1) / ξ n) ^ (1 - p)) atTop
            (𝓝 ((1 : ℝ) ^ (1 - p))) :=
          ((Real.continuousAt_rpow_const (1 : ℝ) (1 - p) (Or.inl one_ne_zero)).tendsto).comp hratio
        simpa [Real.one_rpow] using h1
      refine squeeze_zero (fun n ↦ sub_nonneg.mpr (hξ_mono (Nat.le_succ n))) (fun n ↦ ?_)
        (by simpa using (hgap.const_mul p⁻¹).mul hratio_1mp)
      rcases eq_or_lt_of_le (hξ_mono (Nat.le_succ n)) with heq | hlt
      · rw [heq, sub_self]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (div_nonneg
          (sub_nonneg.mpr (hmono (Nat.le_succ n))) (Real.rpow_nonneg (hμ_pos n).le _)))
          (Real.rpow_nonneg (div_nonneg (hξ_pos _).le (hξ_pos _).le) _)
      · obtain ⟨c, hc, hmv⟩ := hmvt n hlt
        have hstep : p * (ξ (n + 1)) ^ (p - 1) * (ξ (n + 1) - ξ n) ≤ μ (n + 1) - μ n := by
          rw [← hmv]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ((hξ_pos n).trans hc.1) hc.2.le (by linarith)) hp.le)
            (sub_nonneg.mpr hlt.le)
        have hfac : ((ξ (n + 1)) ^ (p - 1))⁻¹ =
            ((μ n) ^ ((p - 1) / p))⁻¹ * (ξ (n + 1) / ξ n) ^ (1 - p) := by
          rw [← hξ_pm1, Real.div_rpow (hξ_pos _).le (hξ_pos _).le,
            ← Real.rpow_neg (hξ_pos (n + 1)).le, ← Real.rpow_neg (hξ_pos n).le,
            show -(p - 1) = 1 - p by ring]
          field_simp [(Real.rpow_pos_of_pos (hξ_pos n) (1 - p)).ne']
        have hpos1 : 0 < (ξ (n + 1)) ^ (p - 1) := Real.rpow_pos_of_pos (hξ_pos (n + 1)) _
        calc ξ (n + 1) - ξ n
            = p⁻¹ * ((ξ (n + 1)) ^ (p - 1))⁻¹ *
                (p * (ξ (n + 1)) ^ (p - 1) * (ξ (n + 1) - ξ n)) := by
              field_simp [hp.ne', hpos1.ne']
          _ ≤ p⁻¹ * ((ξ (n + 1)) ^ (p - 1))⁻¹ * (μ (n + 1) - μ n) := by gcongr
          _ = p⁻¹ * ((μ (n + 1) - μ n) / (μ n) ^ ((p - 1) / p)) *
                (ξ (n + 1) / ξ n) ^ (1 - p) := by rw [hfac]; ring
  have hμ_tend : Tendsto (fun n : ℕ ↦ μ n / (n + 1 : ℝ) ^ p) atTop (𝓝 0) := by
    have hpow := ((Real.continuous_rpow_const hp.le).tendsto 0).comp
      (tendsto_div_add_one_of_tendsto_diff (fun n ↦ (hξ_pos n).le) hdiff_tend)
    rw [Real.zero_rpow hp.ne'] at hpow
    exact hpow.congr fun n ↦ by dsimp; rw [Real.div_rpow (hξ_pos n).le (by positivity), hξ_pow]
  exact hnot hμ_tend

/-- Corollary of `exists_frequently_power_gap` under $C (n + 1)^p \le \mu_n$ ($C > 0$). -/
theorem exists_frequently_power_gap_of_lower_bound {p : ℝ} (hp : 0 < p) {μ : ℕ → ℝ}
    (hmono : Monotone μ) {C : ℝ} (hC : 0 < C) (hlb : ∀ n : ℕ, C * (n + 1 : ℝ) ^ p ≤ μ n) :
    ∃ K > 0, ∃ᶠ n in atTop, K * (μ n) ^ ((p - 1) / p) ≤ μ (n + 1) - μ n := by
  refine exists_frequently_power_gap hp (lt_of_lt_of_le (by positivity) (hlb 0)) hmono fun ht ↦ ?_
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hC)).exists_forall_of_atTop
  linarith [(le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N + 1) p)).mpr (hlb N),
    hN N le_rfl]

end

end Papers.arxiv_2303_11627
