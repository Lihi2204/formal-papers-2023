module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.Defs
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Truncated Moments, Bounds, and Popoviciu Inequalities

This module formalizes the general moment identity, partial moment upper bounds, Markov-type
even-moment lower bound, generalized Popoviciu inequalities, closed-form variance representation,
and Popoviciu / reverse Popoviciu variance inequalities from Section 2.1 of Roberto Vila,
Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form expression for the variance of
truncated distribution and its uses"* (`arXiv:2303.06839v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06839.integral_sub_rpow_truncatedMeasure_of_le`,
  `Papers.arxiv_2303_06839.integral_sub_rpow_truncatedMeasure`,
  `Papers.arxiv_2303_06839.integral_sub_pow_truncatedMeasure_of_le`,
  `Papers.arxiv_2303_06839.integral_sub_pow_truncatedMeasure`:
  closed-form expression for the $p$-th moment $\mathbb{E}[(X - c)^p]$ of a truncated distribution
  about $c$.
* `Papers.arxiv_2303_06839.integral_sub_pow_truncatedMeasure_le_of_even`,
  `Papers.arxiv_2303_06839.integral_sub_pow_truncatedMeasure_le_of_odd`:
  even- and odd-order upper bounds on $\mathbb{E}[(X - c)^p]$ in terms of `truncatedCdf`.
* `Papers.arxiv_2303_06839.le_integral_sub_pow_truncatedMeasure_of_even_of_le`,
  `Papers.arxiv_2303_06839.le_integral_sub_pow_truncatedMeasure_of_even`:
  Markov-type lower bound on even moments $\mathbb{E}[(X - c)^p]$.
* `Papers.arxiv_2303_06839.bddBelow_image_integral_sub_pow_truncatedMeasure`,
  `Papers.arxiv_2303_06839.sInf_integral_sub_pow_truncatedMeasure_le_of_even`,
  `Papers.arxiv_2303_06839.sInf_integral_sub_pow_truncatedMeasure_le_zero_of_odd`:
  generalized Popoviciu upper bounds on $\inf_{a < c < b} \mathbb{E}[(X - c)^p]$.
* `Papers.arxiv_2303_06839.variance_truncatedMeasure_eq`:
  closed-form expression for the variance of a truncated distribution.
* `Papers.arxiv_2303_06839.variance_truncatedMeasure_le_sq`,
  `Papers.arxiv_2303_06839.le_variance_truncatedMeasure`:
  Popoviciu's variance inequality and its reverse form.

## Source correspondence

* Theorem 2.1 ↔ `integral_sub_rpow_truncatedMeasure`,
  `integral_sub_pow_truncatedMeasure`, `integral_sub_pow_truncatedMeasure_of_le`
* Corollary 2.2 ↔
  `integral_sub_pow_truncatedMeasure_le_of_even`,
  `integral_sub_pow_truncatedMeasure_le_of_odd`
* Proposition 2.3 ↔ `le_integral_sub_pow_truncatedMeasure_of_even`
* Proposition 2.4 ↔
  `sInf_integral_sub_pow_truncatedMeasure_le_of_even`,
  `sInf_integral_sub_pow_truncatedMeasure_le_zero_of_odd`
* Proposition 2.5 ↔ `variance_truncatedMeasure_eq`
* Proposition 2.6 ↔ `variance_truncatedMeasure_le_sq`
* Proposition 2.7 ↔ `le_variance_truncatedMeasure`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_06839

/-! ### Closed-form moment identity (Theorem 2.1) -/

private theorem setIntegral_sub_rpow_Ioc_eq (G : StieltjesFunction ℝ) {a b : ℝ} (c : ℝ) {p : ℝ}
    (hab : a ≤ b) (hp : 0 < p) :
    ∫ x in Set.Ioc a b, (x - c) ^ p ∂G.measure =
      (b - c) ^ p * G b - (a - c) ^ p * G a -
        p * shiftedCdfIntegral G c (a - c) (b - c) p := by
  let μ : Measure ℝ := G.measure.restrict (Set.Ioc a b)
  let ν : Measure ℝ := volume.restrict (Set.Ioo (a - c) (b - c))
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, G.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have habc : a - c ≤ b - c := sub_le_sub_right hab c
  have hpt : ∀ x ∈ Set.Ioc a b,
      (x - c) ^ p = (a - c) ^ p +
        p * ∫ y, (Set.Ioo (a - c) (x - c)).indicator (fun y : ℝ ↦ y ^ (p - 1)) y ∂ν := by
    intro x hx
    have hax : a - c ≤ x - c := sub_le_sub_right hx.1.le c
    have hxb : x - c ≤ b - c := sub_le_sub_right hx.2 c
    have hsub : Set.Ioo (a - c) (x - c) ⊆ Set.Ioo (a - c) (b - c) :=
      Set.Ioo_subset_Ioo_right hxb
    have hint : ∫ y, (Set.Ioo (a - c) (x - c)).indicator (fun y : ℝ ↦ y ^ (p - 1)) y ∂ν =
        ∫ y in (a - c)..(x - c), y ^ (p - 1) := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hax]
    rw [hint, integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
      mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  let K : ℝ × ℝ → ℝ := fun z ↦
    if a - c < z.2 ∧ z.2 < z.1 - c then z.2 ^ (p - 1) else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite ?_ (measurable_snd.pow_const (p - 1)) measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.sub measurable_const))
  have hrpow_ν : Integrable (fun y : ℝ ↦ y ^ (p - 1)) ν := by
    change IntegrableOn (fun y : ℝ ↦ y ^ (p - 1)) (Set.Ioo (a - c) (b - c)) volume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le habc).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hK_int : Integrable K (μ.prod ν) := by
    refine (hrpow_ν.norm.comp_snd μ).mono' hK_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    dsimp [K]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have hK_x : ∀ x ∈ Set.Ioc a b,
      (∫ y, (Set.Ioo (a - c) (x - c)).indicator (fun y : ℝ ↦ y ^ (p - 1)) y ∂ν) =
        ∫ y, K (x, y) ∂ν := by
    intro x _
    congr 1 with y
    simp [K, Set.indicator_apply, Set.mem_Ioo]
  have h_int_x : Integrable (fun x : ℝ ↦ ∫ y, K (x, y) ∂ν) μ := hK_int.integral_prod_left
  have h_lhs : ∫ x, (x - c) ^ p ∂μ =
      (a - c) ^ p * (G b - G a) + p * ∫ x, (∫ y, K (x, y) ∂ν) ∂μ := by
    have hcongr : (fun x : ℝ ↦ (x - c) ^ p) =ᵐ[μ]
        fun x : ℝ ↦ (a - c) ^ p + p * ∫ y, K (x, y) ∂ν := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [hpt x hx, hK_x x hx]
    rw [integral_congr_ae hcongr, integral_add (integrable_const _) (h_int_x.const_mul p),
      integral_const, smul_eq_mul, mul_comm (μ.real Set.univ), integral_const_mul]
    congr 2
    rw [Measure.real, Measure.restrict_apply_univ, ← measureReal_def, measureReal_Ioc_eq hab]
  have h_fubini : ∫ x, (∫ y, K (x, y) ∂ν) ∂μ =
      ∫ y in (a - c)..(b - c), y ^ (p - 1) * (G b - G (y + c)) := by
    rw [← MeasureTheory.integral_prod K hK_int, MeasureTheory.integral_prod_symm K hK_int]
    have h_inner : ∀ y ∈ Set.Ioo (a - c) (b - c),
        ∫ x, K (x, y) ∂μ = y ^ (p - 1) * (G b - G (y + c)) := by
      intro y hy
      have h_ind : ∀ x, K (x, y) =
          (Set.Ioi (y + c)).indicator (fun _ : ℝ ↦ y ^ (p - 1)) x := by
        intro x
        dsimp [K]
        rw [Set.indicator_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          exact h2 (Set.mem_Ioi.mpr (by linarith [h1.2]))
        · exfalso
          exact h1 ⟨hy.1, by linarith [Set.mem_Ioi.mp h2]⟩
        · rfl
      simp_rw [h_ind]
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        integral_const, smul_eq_mul, mul_comm]
      congr 1
      have hinter : Set.Ioi (y + c) ∩ Set.Ioc a b = Set.Ioc (y + c) b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨by linarith [hy.1, h.1], h.2⟩⟩⟩
      rw [Measure.real, Measure.restrict_apply_univ, hinter, ← measureReal_def,
        measureReal_Ioc_eq (by linarith [hy.2])]
    have hcongr : (fun y : ℝ ↦ ∫ x, K (x, y) ∂μ) =ᵐ[ν]
        fun y : ℝ ↦ y ^ (p - 1) * (G b - G (y + c)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using h_inner y hy
    rw [integral_congr_ae hcongr]
    change ∫ y in Set.Ioo (a - c) (b - c), y ^ (p - 1) * (G b - G (y + c)) = _
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le habc]
  have h_expand : ∫ y in (a - c)..(b - c), y ^ (p - 1) * (G b - G (y + c)) =
      (((b - c) ^ p - (a - c) ^ p) / p) * G b - shiftedCdfIntegral G c (a - c) (b - c) p := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (p - 1) * G b) volume (a - c) (b - c) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const (G b)
    have h2 : IntervalIntegrable (fun y : ℝ ↦ y ^ (p - 1) * G (y + c)) volume (a - c) (b - c) :=
      intervalIntegrable_rpow_mul_shifted G c (a - c) (b - c) hp
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
      shiftedCdfIntegral_apply]
  rw [h_lhs, h_fubini, h_expand]
  have hp_ne : p ≠ 0 := hp.ne'
  calc
    (a - c) ^ p * (G b - G a) +
        p * (((b - c) ^ p - (a - c) ^ p) / p * G b -
          shiftedCdfIntegral G c (a - c) (b - c) p) =
      (a - c) ^ p * (G b - G a) +
        p * (((b - c) ^ p - (a - c) ^ p) / p) * G b -
        p * shiftedCdfIntegral G c (a - c) (b - c) p := by ring
    _ = (b - c) ^ p * G b - (a - c) ^ p * G a -
        p * shiftedCdfIntegral G c (a - c) (b - c) p := by
      rw [mul_div_cancel₀ _ hp_ne]
      ring

/-- Closed-form expression for the real-power moment $\mathbb{E}[(X - c)^p]$ of a truncated
distribution for $a \le b$ and $p > 0$. Here `Real.rpow` evaluates negative bases via
$|y|^p \cos(\pi p)$ (the real part of the principal complex power) and agrees with integer powers
for $p \in \mathbb{N}$; when $c \le a$, the base $x - c$ is strictly positive on $(a, b]$. -/
theorem integral_sub_rpow_truncatedMeasure_of_le (G : StieltjesFunction ℝ) {a b : ℝ} (c : ℝ)
    {p : ℝ} (hab : a ≤ b) (hp : 0 < p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b =
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
        p * shiftedCdfIntegral G c (a - c) (b - c) p) / (G b - G a) := by
  rw [integral_truncatedMeasure_eq, setIntegral_sub_rpow_Ioc_eq G c hab hp]

/-- Closed-form expression for the real-power moment $\mathbb{E}[(X - c)^p]$ of a truncated
distribution for $a < c < b$ and $p > 0$ (Theorem 2.1). Uses Mathlib's `Real.rpow` (real part of
the principal complex power on negative bases), agreeing with integer powers for $p \in \mathbb{N}$;
see `integral_sub_pow_truncatedMeasure` for the integer-order moment version. -/
theorem integral_sub_rpow_truncatedMeasure (G : StieltjesFunction ℝ) {a b c p : ℝ}
    (hac : a < c) (hcb : c < b) (hp : 0 < p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b =
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
        p * shiftedCdfIntegral G c (a - c) (b - c) p) / (G b - G a) :=
  integral_sub_rpow_truncatedMeasure_of_le G c (hac.trans hcb).le hp

/-- Closed-form expression for the natural-power moment $\mathbb{E}[(X - c)^p]$ of a truncated
distribution for any $c \in \mathbb{R}$, $a \le b$, and $0 < p$. -/
theorem integral_sub_pow_truncatedMeasure_of_le (G : StieltjesFunction ℝ) {a b : ℝ} (c : ℝ)
    {p : ℕ} (hab : a ≤ b) (hp : 0 < p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b =
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
        (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p) / (G b - G a) := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  simpa only [Real.rpow_natCast, shiftedCdfIntegral_natCast_eq_shiftedCdfNatIntegral G c _ _ hp]
    using integral_sub_rpow_truncatedMeasure_of_le G c hab hp_real

/-- Closed-form expression for the natural-power moment $\mathbb{E}[(X - c)^p]$ of a truncated
distribution for $a < c < b$ and $0 < p$ (Theorem 2.1 for natural exponents). -/
theorem integral_sub_pow_truncatedMeasure (G : StieltjesFunction ℝ) {a b c : ℝ} {p : ℕ}
    (hac : a < c) (hcb : c < b) (hp : 0 < p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b =
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
        (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p) / (G b - G a) :=
  integral_sub_pow_truncatedMeasure_of_le G c (hac.trans hcb).le hp

/-! ### Partial moment upper bounds (Corollary 2.2) -/

/-- For even $p > 0$ and $a < c < b$, the $p$-th moment about $c$ is bounded above by
$(b - c)^p (1 - F_X(c)) + (a - c)^p F_X(c)$ (Corollary 2.2, even case). -/
theorem integral_sub_pow_truncatedMeasure_le_of_even (G : StieltjesFunction ℝ) {a b c : ℝ}
    {p : ℕ} (hac : a < c) (hcb : c < b) (hp : 0 < p) (heven : Even p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b ≤
      (b - c) ^ p * (1 - truncatedCdf G a b c) + (a - c) ^ p * truncatedCdf G a b c := by
  rcases eq_or_lt_of_le (G.mono (hac.trans hcb).le) with hGeq | hGlt
  · have hGc : G c = G a := le_antisymm (hGeq ▸ G.mono hcb.le) (G.mono hac.le)
    rw [truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure,
      truncatedCdf_apply, hGc, sub_self, zero_div, sub_zero, mul_one, mul_zero, add_zero]
    exact pow_nonneg (sub_nonneg.mpr hcb.le) p
  · have hodd1 : Odd (p - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
    have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_sub
    have h_left : (-(a - c) ^ p / (p : ℝ)) * G c ≤ shiftedCdfNatIntegral G c (a - c) 0 p := by
      have hle : ∀ y ∈ Set.Icc (a - c) 0,
          y ^ (p - 1) * G c ≤ y ^ (p - 1) * G (y + c) := by
        intro y hy
        have hypow : y ^ (p - 1) ≤ 0 := hodd1.pow_nonpos hy.2
        have hGy : G (y + c) ≤ G c := G.mono (by linarith [hy.2])
        exact mul_le_mul_of_nonpos_left hGy hypow
      have hint := intervalIntegral.integral_mono_on (by linarith : a - c ≤ 0)
        ((intervalIntegral.intervalIntegrable_pow (p - 1)).mul_const (G c))
        (intervalIntegrable_pow_mul_shifted G c (a - c) 0 p) hle
      rw [intervalIntegral.integral_mul_const, integral_pow, hp_sub, hp_cast,
        zero_pow hp.ne', zero_sub] at hint
      simpa only [shiftedCdfNatIntegral_apply] using hint
    have h_right : ((b - c) ^ p / (p : ℝ)) * G c ≤ shiftedCdfNatIntegral G c 0 (b - c) p := by
      have hle : ∀ y ∈ Set.Icc 0 (b - c),
          y ^ (p - 1) * G c ≤ y ^ (p - 1) * G (y + c) := by
        intro y hy
        have hypow : 0 ≤ y ^ (p - 1) := pow_nonneg hy.1 (p - 1)
        have hGy : G c ≤ G (y + c) := G.mono (by linarith [hy.1])
        exact mul_le_mul_of_nonneg_left hGy hypow
      have hint := intervalIntegral.integral_mono_on (by linarith : 0 ≤ b - c)
        ((intervalIntegral.intervalIntegrable_pow (p - 1)).mul_const (G c))
        (intervalIntegrable_pow_mul_shifted G c 0 (b - c) p) hle
      rw [intervalIntegral.integral_mul_const, integral_pow, hp_sub, hp_cast,
        zero_pow hp.ne', sub_zero] at hint
      simpa only [shiftedCdfNatIntegral_apply] using hint
    have h_sum : ((b - c) ^ p - (a - c) ^ p) * G c ≤
        (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rw [shiftedCdfNatIntegral_add_adjacent]
      have hadd := add_le_add h_left h_right
      have hmul := mul_le_mul_of_nonneg_left hadd hp_pos.le
      calc
        ((b - c) ^ p - (a - c) ^ p) * G c =
            (p : ℝ) * ((-(a - c) ^ p / (p : ℝ)) * G c + ((b - c) ^ p / (p : ℝ)) * G c) := by
          field_simp [hp_pos.ne']
          ring
        _ ≤ (p : ℝ) * (shiftedCdfNatIntegral G c (a - c) 0 p +
              shiftedCdfNatIntegral G c 0 (b - c) p) := hmul
    rw [integral_sub_pow_truncatedMeasure G hac hcb hp, truncatedCdf_apply]
    have hGsub : 0 < G b - G a := sub_pos.mpr hGlt
    calc
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
          (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p) / (G b - G a) ≤
          ((b - c) ^ p * G b - (a - c) ^ p * G a -
            ((b - c) ^ p - (a - c) ^ p) * G c) / (G b - G a) := by
        exact div_le_div_of_nonneg_right (by linarith) hGsub.le
      _ = (b - c) ^ p * (1 - (G c - G a) / (G b - G a)) +
          (a - c) ^ p * ((G c - G a) / (G b - G a)) := by
        field_simp [hGsub.ne']
        ring

/-- For odd $p$ and $a < c < b$, the $p$-th moment about $c$ is bounded above by
$(b - c)^p (1 - F_X(c))$ (Corollary 2.2, odd case). -/
theorem integral_sub_pow_truncatedMeasure_le_of_odd (G : StieltjesFunction ℝ) {a b c : ℝ}
    {p : ℕ} (hac : a < c) (hcb : c < b) (hodd : Odd p) :
    ∫ x, (x - c) ^ p ∂truncatedMeasure G a b ≤
      (b - c) ^ p * (1 - truncatedCdf G a b c) := by
  have hp : 0 < p := Odd.pos hodd
  rcases eq_or_lt_of_le (G.mono (hac.trans hcb).le) with hGeq | hGlt
  · have hGc : G c = G a := le_antisymm (hGeq ▸ G.mono hcb.le) (G.mono hac.le)
    rw [truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure,
      truncatedCdf_apply, hGc, sub_self, zero_div, sub_zero, mul_one]
    exact pow_nonneg (sub_nonneg.mpr hcb.le) p
  · have heven1 : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
    have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_sub
    have h_left : (-(a - c) ^ p / (p : ℝ)) * G a ≤ shiftedCdfNatIntegral G c (a - c) 0 p := by
      have hle : ∀ y ∈ Set.Icc (a - c) 0,
          y ^ (p - 1) * G a ≤ y ^ (p - 1) * G (y + c) := by
        intro y hy
        have hypow : 0 ≤ y ^ (p - 1) := heven1.pow_nonneg y
        have hGy : G a ≤ G (y + c) := G.mono (by linarith [hy.1])
        exact mul_le_mul_of_nonneg_left hGy hypow
      have hint := intervalIntegral.integral_mono_on (by linarith : a - c ≤ 0)
        ((intervalIntegral.intervalIntegrable_pow (p - 1)).mul_const (G a))
        (intervalIntegrable_pow_mul_shifted G c (a - c) 0 p) hle
      rw [intervalIntegral.integral_mul_const, integral_pow, hp_sub, hp_cast,
        zero_pow hp.ne', zero_sub] at hint
      simpa only [shiftedCdfNatIntegral_apply] using hint
    have h_right : ((b - c) ^ p / (p : ℝ)) * G c ≤ shiftedCdfNatIntegral G c 0 (b - c) p := by
      have hle : ∀ y ∈ Set.Icc 0 (b - c),
          y ^ (p - 1) * G c ≤ y ^ (p - 1) * G (y + c) := by
        intro y hy
        have hypow : 0 ≤ y ^ (p - 1) := heven1.pow_nonneg y
        have hGy : G c ≤ G (y + c) := G.mono (by linarith [hy.1])
        exact mul_le_mul_of_nonneg_left hGy hypow
      have hint := intervalIntegral.integral_mono_on (by linarith : 0 ≤ b - c)
        ((intervalIntegral.intervalIntegrable_pow (p - 1)).mul_const (G c))
        (intervalIntegrable_pow_mul_shifted G c 0 (b - c) p) hle
      rw [intervalIntegral.integral_mul_const, integral_pow, hp_sub, hp_cast,
        zero_pow hp.ne', sub_zero] at hint
      simpa only [shiftedCdfNatIntegral_apply] using hint
    have h_sum : (b - c) ^ p * G c - (a - c) ^ p * G a ≤
        (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rw [shiftedCdfNatIntegral_add_adjacent]
      have hadd := add_le_add h_left h_right
      have hmul := mul_le_mul_of_nonneg_left hadd hp_pos.le
      calc
        (b - c) ^ p * G c - (a - c) ^ p * G a =
            (p : ℝ) * ((-(a - c) ^ p / (p : ℝ)) * G a + ((b - c) ^ p / (p : ℝ)) * G c) := by
          field_simp [hp_pos.ne']
          ring
        _ ≤ (p : ℝ) * (shiftedCdfNatIntegral G c (a - c) 0 p +
              shiftedCdfNatIntegral G c 0 (b - c) p) := hmul
    rw [integral_sub_pow_truncatedMeasure G hac hcb hp, truncatedCdf_apply]
    have hGsub : 0 < G b - G a := sub_pos.mpr hGlt
    calc
      ((b - c) ^ p * G b - (a - c) ^ p * G a -
          (p : ℝ) * shiftedCdfNatIntegral G c (a - c) (b - c) p) / (G b - G a) ≤
          ((b - c) ^ p * G b - (a - c) ^ p * G a -
            ((b - c) ^ p * G c - (a - c) ^ p * G a)) / (G b - G a) := by
        exact div_le_div_of_nonneg_right (by linarith) hGsub.le
      _ = (b - c) ^ p * (1 - (G c - G a) / (G b - G a)) := by
        field_simp [hGsub.ne']
        ring

/-! ### Even-moment lower bound (Proposition 2.3) -/

/-- Integrability of `x ↦ (x - c) ^ p` on `(a, b]` against `G.measure`. -/
theorem integrableOn_sub_pow_Ioc (G : StieltjesFunction ℝ) (a b c : ℝ) (p : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x - c) ^ p) (Set.Ioc a b) G.measure := by
  have : IsFiniteMeasure (G.measure.restrict (Set.Ioc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, G.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - c) ^ p)
      (G.measure.restrict (Set.Ioc a b)) :=
    ((continuous_id.sub continuous_const).pow p).aestronglyMeasurable
  let M : ℝ := (max |a - c| |b - c|) ^ p
  refine (integrable_const M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
  rw [abs_le]
  constructor
  · have : -|a - c| ≤ a - c := neg_abs_le _
    linarith [hx.1, le_max_left |a - c| |b - c|]
  · have : b - c ≤ |b - c| := le_abs_self _
    linarith [hx.2, le_max_right |a - c| |b - c|]

/-- Integrability of `x ↦ (x - c) ^ p` with respect to `truncatedMeasure G a b`. -/
theorem integrable_sub_pow_truncatedMeasure (G : StieltjesFunction ℝ) (a b c : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ p) (truncatedMeasure G a b) := by
  rcases le_or_gt (G b) (G a) with hGle | hGlt
  · rw [truncatedMeasure_eq_zero_of_le hGle]
    exact integrable_zero_measure
  · rw [truncatedMeasure_def, ProbabilityTheory.cond]
    exact (integrableOn_sub_pow_Ioc G a b c p).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr (measure_Ioc_pos_of_lt hGlt).ne')

/-- For even $p$ and $a \le c \le t \le b$, the $p$-th moment about $c$ is bounded below by
$(t - c)^p (F_X(b) - F_X(t))$. -/
theorem le_integral_sub_pow_truncatedMeasure_of_even_of_le (G : StieltjesFunction ℝ)
    {a b c t : ℝ} {p : ℕ} (hac : a ≤ c) (hct : c ≤ t) (htb : t ≤ b) (heven : Even p) :
    (t - c) ^ p * (truncatedCdf G a b b - truncatedCdf G a b t) ≤
      ∫ x, (x - c) ^ p ∂truncatedMeasure G a b := by
  have hab : a ≤ b := (hac.trans hct).trans htb
  rcases eq_or_lt_of_le (G.mono hab) with hGeq | hGlt
  · rw [truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure,
      truncatedCdf_apply, truncatedCdf_apply, ← hGeq, sub_self, div_zero, div_zero, sub_self,
      mul_zero]
  · have hGsub : 0 < G b - G a := sub_pos.mpr hGlt
    have hsub : Set.Ioc t b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left (hac.trans hct)
    have hpt : ∀ x ∈ Set.Ioc a b,
        (Set.Ioc t b).indicator (fun _ : ℝ ↦ (t - c) ^ p) x ≤ (x - c) ^ p := by
      intro x hx
      by_cases hxt : x ∈ Set.Ioc t b
      · rw [Set.indicator_of_mem hxt]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hct) (sub_le_sub_right hxt.1.le c) p
      · rw [Set.indicator_of_notMem hxt]
        exact heven.pow_nonneg (x - c)
    have hint_le : ∫ x in Set.Ioc a b,
        (Set.Ioc t b).indicator (fun _ : ℝ ↦ (t - c) ^ p) x ∂G.measure ≤
          ∫ x in Set.Ioc a b, (x - c) ^ p ∂G.measure := by
      refine setIntegral_mono_on ?_ (integrableOn_sub_pow_Ioc G a b c p) measurableSet_Ioc hpt
      have : IsFiniteMeasure (G.measure.restrict (Set.Ioc a b)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, G.measure_Ioc]
        exact ENNReal.ofReal_lt_top
      exact (integrable_const _).indicator measurableSet_Ioc
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub, integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, ← measureReal_def,
      measureReal_Ioc_eq htb, mul_comm] at hint_le
    rw [integral_truncatedMeasure_eq, truncatedCdf_apply, truncatedCdf_apply]
    calc
      (t - c) ^ p * ((G b - G a) / (G b - G a) - (G t - G a) / (G b - G a)) =
          ((t - c) ^ p * (G b - G t)) / (G b - G a) := by ring
      _ ≤ (∫ x in Set.Ioc a b, (x - c) ^ p ∂G.measure) / (G b - G a) :=
        div_le_div_of_nonneg_right hint_le hGsub.le

/-- For even $p$ and $a < c < t < b$, the $p$-th moment about $c$ is bounded below by
$(t - c)^p (F_X(b) - F_X(t))$ (Proposition 2.3). -/
theorem le_integral_sub_pow_truncatedMeasure_of_even (G : StieltjesFunction ℝ)
    {a b c t : ℝ} {p : ℕ} (hac : a < c) (hct : c < t) (htb : t < b) (heven : Even p) :
    (t - c) ^ p * (truncatedCdf G a b b - truncatedCdf G a b t) ≤
      ∫ x, (x - c) ^ p ∂truncatedMeasure G a b :=
  le_integral_sub_pow_truncatedMeasure_of_even_of_le G hac.le hct.le htb.le heven

/-! ### Generalized Popoviciu inequalities (Proposition 2.4) -/

/-- The family of $p$-th moments $\mathbb{E}[(X - c)^p]$ for $c \in (a, b)$ is bounded below. -/
theorem bddBelow_image_integral_sub_pow_truncatedMeasure (G : StieltjesFunction ℝ) (a b : ℝ)
    (p : ℕ) :
    BddBelow ((fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b) := by
  refine ⟨-|b - a| ^ p, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  dsimp only
  have hab : a ≤ b := (hc.1.trans hc.2).le
  rcases eq_or_lt_of_le (G.mono hab) with hGeq | hGlt
  · rw [truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure]
    exact neg_nonpos.mpr (pow_nonneg (abs_nonneg _) p)
  · have hGsub : 0 < G b - G a := sub_pos.mpr hGlt
    have hpt : ∀ x ∈ Set.Ioc a b, -|b - a| ^ p ≤ (x - c) ^ p := by
      intro x hx
      have habs : |x - c| ≤ |b - a| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
        exact ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
      have hpow : |x - c| ^ p ≤ |b - a| ^ p := pow_le_pow_left₀ (abs_nonneg _) habs p
      rw [← abs_pow] at hpow
      exact (neg_le_neg hpow).trans (neg_abs_le _)
    have hint_le : ∫ _ in Set.Ioc a b, (-|b - a| ^ p) ∂G.measure ≤
        ∫ x in Set.Ioc a b, (x - c) ^ p ∂G.measure := by
      have : IsFiniteMeasure (G.measure.restrict (Set.Ioc a b)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, G.measure_Ioc]
        exact ENNReal.ofReal_lt_top
      exact setIntegral_mono_on (integrable_const _) (integrableOn_sub_pow_Ioc G a b c p)
        measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_Ioc_eq hab] at hint_le
    rw [integral_truncatedMeasure_eq]
    calc
      -|b - a| ^ p = ((G b - G a) * -|b - a| ^ p) / (G b - G a) := by
        rw [mul_div_cancel_left₀ _ hGsub.ne']
      _ ≤ (∫ x in Set.Ioc a b, (x - c) ^ p ∂G.measure) / (G b - G a) :=
        div_le_div_of_nonneg_right hint_le hGsub.le

/-- Generalized Popoviciu inequality for even $p > 0$:
$\inf_{a < c < b} \mathbb{E}[(X - c)^p] \le ((b - a) / 2)^p$ (Proposition 2.4, even case). -/
theorem sInf_integral_sub_pow_truncatedMeasure_le_of_even (G : StieltjesFunction ℝ)
    {a b : ℝ} {p : ℕ} (hab : a < b) (hp : 0 < p) (heven : Even p) :
    sInf ((fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b) ≤
      ((b - a) / 2) ^ p := by
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hmem : (∫ x, (x - c) ^ p ∂truncatedMeasure G a b) ∈
      (fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b :=
    Set.mem_image_of_mem _ ⟨hac, hcb⟩
  refine (csInf_le (bddBelow_image_integral_sub_pow_truncatedMeasure G a b p) hmem).trans ?_
  have hbound := integral_sub_pow_truncatedMeasure_le_of_even G hac hcb hp heven
  have hbc : b - c = (b - a) / 2 := by dsimp [c]; ring
  have hac_eq : a - c = -((b - a) / 2) := by dsimp [c]; ring
  rw [hbc, hac_eq, heven.neg_pow] at hbound
  linarith

/-- Generalized Popoviciu inequality for odd $p$:
$\inf_{a < c < b} \mathbb{E}[(X - c)^p] \le 0$ (Proposition 2.4, odd case). -/
theorem sInf_integral_sub_pow_truncatedMeasure_le_zero_of_odd (G : StieltjesFunction ℝ)
    {a b : ℝ} {p : ℕ} (hab : a < b) (hodd : Odd p) :
    sInf ((fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b) ≤ 0 := by
  have hp : 0 < p := Odd.pos hodd
  rcases eq_or_lt_of_le (G.mono hab.le) with hGeq | hGlt
  · let c : ℝ := (a + b) / 2
    have hmem : (∫ x, (x - c) ^ p ∂truncatedMeasure G a b) ∈
        (fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b :=
      Set.mem_image_of_mem _ ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    refine (csInf_le (bddBelow_image_integral_sub_pow_truncatedMeasure G a b p) hmem).trans ?_
    rw [truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure]
  · have h_le : ∀ n : ℕ,
        sInf ((fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b) ≤
          ((b - a) / ((n : ℝ) + 2)) ^ p := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      let c : ℝ := b - (b - a) / ((n : ℝ) + 2)
      have hac : a < c := by
        dsimp [c]
        have : (b - a) / ((n : ℝ) + 2) < b - a :=
          div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hcb : c < b := by
        dsimp [c]
        have : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) hn
        linarith
      have hmem : (∫ x, (x - c) ^ p ∂truncatedMeasure G a b) ∈
          (fun c : ℝ ↦ ∫ x, (x - c) ^ p ∂truncatedMeasure G a b) '' Set.Ioo a b :=
        Set.mem_image_of_mem _ ⟨hac, hcb⟩
      refine (csInf_le (bddBelow_image_integral_sub_pow_truncatedMeasure G a b p) hmem).trans ?_
      refine (integral_sub_pow_truncatedMeasure_le_of_odd G hac hcb hodd).trans ?_
      have hbc : b - c = (b - a) / ((n : ℝ) + 2) := by dsimp [c]; ring
      have hcdf_nonneg : 0 ≤ truncatedCdf G a b c :=
        div_nonneg (sub_nonneg.mpr (G.mono hac.le)) (sub_nonneg.mpr hGlt.le)
      rw [hbc]
      exact mul_le_of_le_one_right (pow_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hn.le) p)
        (by linarith)
    have htend : Tendsto (fun n : ℕ ↦ ((b - a) / ((n : ℝ) + 2)) ^ p) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [zero_pow hp.ne'] using hdiv.pow p
    exact ge_of_tendsto htend (Filter.Eventually.of_forall h_le)

/-! ### Closed-form variance and Popoviciu variance inequalities (Propositions 2.5, 2.6, 2.7) -/

/-- Closed-form expression for the variance of a truncated distribution (Proposition 2.5). -/
theorem variance_truncatedMeasure_eq (G : StieltjesFunction ℝ) {a b : ℝ} (hab : a < b) :
    Var[id; truncatedMeasure G a b] =
      ((b - ∫ x, x ∂truncatedMeasure G a b) ^ 2 * G b -
        (a - ∫ x, x ∂truncatedMeasure G a b) ^ 2 * G a -
        2 * shiftedCdfLinearIntegral G (∫ x, x ∂truncatedMeasure G a b)
          (a - ∫ x, x ∂truncatedMeasure G a b)
          (b - ∫ x, x ∂truncatedMeasure G a b)) / (G b - G a) := by
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
  simpa only [id_eq, Nat.cast_ofNat, shiftedCdfNatIntegral_two_eq_shiftedCdfLinearIntegral] using
    integral_sub_pow_truncatedMeasure_of_le G (∫ x, x ∂truncatedMeasure G a b) hab.le
      (by decide : 0 < 2)

private theorem variance_le_integral_sub_sq_truncatedMeasure (G : StieltjesFunction ℝ)
    {a b : ℝ} (c : ℝ) (hab : a ≤ b) :
    Var[id; truncatedMeasure G a b] ≤ ∫ x, (x - c) ^ 2 ∂truncatedMeasure G a b := by
  rcases eq_or_lt_of_le (G.mono hab) with hGeq | hGlt
  · rw [truncatedMeasure_eq_zero_of_le hGeq.ge, ProbabilityTheory.variance_zero_measure,
      integral_zero_measure]
  · have : IsProbabilityMeasure (truncatedMeasure G a b) :=
      isProbabilityMeasure_truncatedMeasure hGlt
    let m : ℝ := ∫ x, x ∂truncatedMeasure G a b
    have hX_int : Integrable (fun x : ℝ ↦ x) (truncatedMeasure G a b) := by
      simpa using integrable_sub_pow_truncatedMeasure G a b 0 1
    have hX2_int : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (truncatedMeasure G a b) :=
      integrable_sub_pow_truncatedMeasure G a b m 2
    have hsub_int : Integrable (fun x : ℝ ↦ x - m) (truncatedMeasure G a b) :=
      hX_int.sub (integrable_const m)
    have h_zero : ∫ x, (x - m) ∂truncatedMeasure G a b = 0 := by
      rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ, one_smul]
      exact sub_self m
    have hint_eq : ∫ x, (x - c) ^ 2 ∂truncatedMeasure G a b =
        (∫ x, (x - m) ^ 2 ∂truncatedMeasure G a b) + (m - c) ^ 2 := by
      calc
        ∫ x, (x - c) ^ 2 ∂truncatedMeasure G a b =
            ∫ x, ((x - m) ^ 2 + (2 * (m - c) * (x - m) + (m - c) ^ 2))
              ∂truncatedMeasure G a b := by
          congr 1 with x
          ring
        _ = (∫ x, (x - m) ^ 2 ∂truncatedMeasure G a b) +
            ∫ x, (2 * (m - c) * (x - m) + (m - c) ^ 2) ∂truncatedMeasure G a b :=
          integral_add hX2_int ((hsub_int.const_mul _).add (integrable_const _))
        _ = (∫ x, (x - m) ^ 2 ∂truncatedMeasure G a b) +
            ((2 * (m - c)) * (∫ x, (x - m) ∂truncatedMeasure G a b) + (m - c) ^ 2) := by
          rw [integral_add (hsub_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = (∫ x, (x - m) ^ 2 ∂truncatedMeasure G a b) + (m - c) ^ 2 := by
          rw [h_zero, mul_zero, zero_add]
    rw [hint_eq, ProbabilityTheory.variance_eq_integral aemeasurable_id]
    simp only [id_eq, m]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Popoviciu's inequality for the variance of a truncated distribution:
$\mathrm{Var}(X) \le ((b - a) / 2)^2$ (Proposition 2.6). -/
theorem variance_truncatedMeasure_le_sq (G : StieltjesFunction ℝ) {a b : ℝ} (hab : a < b) :
    Var[id; truncatedMeasure G a b] ≤ ((b - a) / 2) ^ 2 := by
  refine (le_csInf ?_ ?_).trans
    (sInf_integral_sub_pow_truncatedMeasure_le_of_even G hab (by decide : 0 < 2) even_two)
  · exact (Set.nonempty_Ioo.mpr hab).image _
  · rintro _ ⟨c, _, rfl⟩
    exact variance_le_integral_sub_sq_truncatedMeasure G c hab.le

/-- Reverse Popoviciu inequality for the variance of a truncated distribution:
$\mathrm{Var}(X) \ge ((b - \mu) / 2)^2 (F_X(b) - F_X((\mu + b) / 2))$ (Proposition 2.7). -/
theorem le_variance_truncatedMeasure (G : StieltjesFunction ℝ) {a b : ℝ} (hab : a < b) :
    ((b - ∫ x, x ∂truncatedMeasure G a b) / 2) ^ 2 *
        (truncatedCdf G a b b -
          truncatedCdf G a b (((∫ x, x ∂truncatedMeasure G a b) + b) / 2)) ≤
      Var[id; truncatedMeasure G a b] := by
  let μ_X : ℝ := ∫ x, x ∂truncatedMeasure G a b
  let t : ℝ := (μ_X + b) / 2
  rcases eq_or_lt_of_le (G.mono hab.le) with hGeq | hGlt
  · rw [truncatedCdf_apply, truncatedCdf_apply, ← hGeq, sub_self, div_zero, div_zero, sub_self,
      mul_zero, ProbabilityTheory.variance_eq_integral aemeasurable_id,
      truncatedMeasure_eq_zero_of_le hGeq.ge, integral_zero_measure]
  · have hGsub : 0 < G b - G a := sub_pos.mpr hGlt
    have hX_int : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc a b) G.measure := by
      simpa using integrableOn_sub_pow_Ioc G a b 0 1
    have : IsFiniteMeasure (G.measure.restrict (Set.Ioc a b)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, G.measure_Ioc]
      exact ENNReal.ofReal_lt_top
    have ha_le_μ : a ≤ μ_X := by
      have hint : ∫ _ in Set.Ioc a b, a ∂G.measure ≤ ∫ x in Set.Ioc a b, x ∂G.measure :=
        setIntegral_mono_on (integrable_const a) hX_int measurableSet_Ioc fun x hx ↦ hx.1.le
      rw [setIntegral_const, smul_eq_mul, measureReal_Ioc_eq hab.le] at hint
      dsimp [μ_X]
      rw [integral_truncatedMeasure_eq]
      calc
        a = ((G b - G a) * a) / (G b - G a) := by rw [mul_div_cancel_left₀ _ hGsub.ne']
        _ ≤ (∫ x in Set.Ioc a b, x ∂G.measure) / (G b - G a) :=
          div_le_div_of_nonneg_right hint hGsub.le
    have hμ_le_b : μ_X ≤ b := by
      have hint : ∫ x in Set.Ioc a b, x ∂G.measure ≤ ∫ _ in Set.Ioc a b, b ∂G.measure :=
        setIntegral_mono_on hX_int (integrable_const b) measurableSet_Ioc fun x hx ↦ hx.2
      rw [setIntegral_const, smul_eq_mul, measureReal_Ioc_eq hab.le] at hint
      dsimp [μ_X]
      rw [integral_truncatedMeasure_eq]
      calc
        (∫ x in Set.Ioc a b, x ∂G.measure) / (G b - G a) ≤
            ((G b - G a) * b) / (G b - G a) :=
          div_le_div_of_nonneg_right hint hGsub.le
        _ = b := mul_div_cancel_left₀ _ hGsub.ne'
    have hμt : μ_X ≤ t := by dsimp [t]; linarith
    have htb : t ≤ b := by dsimp [t]; linarith
    have htc : t - μ_X = (b - μ_X) / 2 := by dsimp [t]; ring
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
    simpa only [id_eq, htc] using
      le_integral_sub_pow_truncatedMeasure_of_even_of_le G ha_le_μ hμt htb even_two

end Papers.arxiv_2303_06839
