module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.CumCopulaExtropy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cumulative Copula Sections, Dual Copula Extropy, and Concordance Orderings

This module continues the formalization of Section 3 of Saha and Kayal (`arXiv:2311.08061v1`),
covering:
1. Horizontal, vertical, and diagonal section extropies (`\label{de3.2}`, Table 3, Remark 3.1,
   `\label{prop3.1}`), including the sharp `1 / 24` lower bound on `Copula.diagExtropy` attained
   at `ProbabilityTheory.Copula.frechetLower` and the non-exchangeable radially symmetric
   counterexample `Copula.radSymNonExchCopula`.
2. Dual copula extropy (`\label{eq3.8}`, `\label{prop3.2}`, Table 4, Example 3.1) and the linear
   moment identity `cumExtropy C = dualExtropy C + (1 / 2) * linearMomentR C - 7 / 24`.
3. Concordance ordering (`\label{de3.3}`, `\label{pro3.3}`, Examples 3.2--3.3, `\label{pro3.4}`):
   monotonicity and strict monotonicity of `Copula.cumExtropy`, failure of the general converse on
   incomparable copulas, and characterization of concordance order on concordance-ordered families.

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.horizExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.diagExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.horizExtropy_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.diagExtropy_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.diagExtropy_frechetLower`,
  `Papers.«arxiv-2311.08061».Copula.one_twenty_fourth_le_diagExtropy`: section extropies and
  sharp diagonal bound.
* `Papers.«arxiv-2311.08061».Copula.cumExtropy_eq_dualExtropy_add_linearMomentR`,
  `Papers.«arxiv-2311.08061».Copula.dualExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.dualExtropy_marshallOlkin`,
  `Papers.«arxiv-2311.08061».Copula.dualExtropy_cuadrasAuge`: dual copula extropy relation and
  closed forms.
* `Papers.«arxiv-2311.08061».Copula.cumExtropy_mono`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_lt_of_lt`,
  `Papers.«arxiv-2311.08061».Copula.le_of_cumExtropy_lt_of_isConcordanceOrdered`,
  `Papers.«arxiv-2311.08061».Copula.le_iff_cumExtropy_le_of_isConcordanceOrdered`: concordance
  ordering monotonicity and characterization on concordance-ordered families.

## Source correspondence

* `\label{de3.2}`, Table 3, Remark 3.1, `\label{prop3.1}`, `\label{eq3.5}` in
  `paper-ss-modified.tex`:
  `Copula.horizExtropy_indep`, `Copula.vertExtropy_indep`, `Copula.diagExtropy_indep`,
  `Copula.horizExtropy_cuadrasAuge`, `Copula.vertExtropy_cuadrasAuge`,
  `Copula.diagExtropy_cuadrasAuge`, `Copula.horizExtropy_eq_vertExtropy_of_swap_eq`,
  `Copula.diagExtropy_frechetLower`, `Copula.one_twenty_fourth_le_diagExtropy`.
* `\label{eq3.8}`, Table 4, `\label{prop3.2}`, Example 3.1 (`\label{eq3.11}`, `\label{eq3.12}`):
  `Copula.cumExtropy_eq_dualExtropy_add_linearMomentR`, `Copula.dualExtropy_indep`,
  `Copula.linearMomentR_marshallOlkin`, `Copula.dualExtropy_marshallOlkin`,
  `Copula.linearMomentR_cuadrasAuge`, `Copula.dualExtropy_cuadrasAuge`.
* `\label{de3.3}`, `\label{pro3.3}`, Examples 3.2--3.3, `\label{pro3.4}`, Table 5:
  `Copula.cumExtropy_mono`, `Copula.cumExtropy_lt_of_lt`, `Copula.cumExtropy_cuadrasAuge_mono`,
  `Copula.exists_cumExtropy_le_and_not_le`, `Copula.exists_cumExtropy_lt_and_not_le`,
  `Copula.le_of_cumExtropy_lt_of_isConcordanceOrdered`,
  `Copula.le_iff_cumExtropy_le_of_isConcordanceOrdered`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### 1. Integration Helpers -/

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_unitInterval_eq_intervalIntegral_dite (f : unitInterval → ℝ) :
    (∫ u : unitInterval, f u) =
      ∫ x in (0 : ℝ)..1, if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0 := by
  have hcongr : (fun u : unitInterval ↦ f u) =
      fun u : unitInterval ↦ if hx : (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 then f ⟨u, hx⟩ else 0 := by
    ext u; simp [u.2]
  rw [hcongr,
    integral_unitInterval_eq_intervalIntegral
      (fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)]

private lemma integral_prod_unitInterval_eq_iterated {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hint : Integrable (fun p : unitInterval × unitInterval ↦ F (p.1, p.2)) volume :=
    integrable_of_continuous_compact
      (hF.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  rw [Measure.volume_eq_prod unitInterval unitInterval] at hint ⊢
  rw [integral_prod _ hint]
  have h1 (x : unitInterval) :
      (∫ y : unitInterval, F (x, y)) = ∫ y in (0 : ℝ)..1, F (x, y) :=
    integral_unitInterval_eq_intervalIntegral (fun y ↦ F (x, y))
  simp_rw [h1]
  exact integral_unitInterval_eq_intervalIntegral (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y))

private lemma integral_prod_unitInterval_mul (f g : unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, f p.1 * g p.2) =
      (∫ u : unitInterval, f u) * (∫ v : unitInterval, g v) := by
  rw [Measure.volume_eq_prod unitInterval unitInterval]
  exact integral_prod_mul f g

private lemma integral_prod_unitInterval_prodMap {f g : unitInterval → unitInterval}
    (hf_me : MeasurableEmbedding f) (hg_me : MeasurableEmbedding g)
    (hf_mp : MeasurePreserving f volume volume) (hg_mp : MeasurePreserving g volume volume)
    (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (f p.1, g p.2)) = ∫ p, F p := by
  have hmp : MeasurePreserving (Prod.map f g) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact hf_mp.prod hg_mp
  exact ((hf_me.prodMap hg_me).integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_poly6_zero_one (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 1
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 1
  have h₄ : IntervalIntegrable (fun t : ℝ ↦ c₄ * t ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₄ * t ^ 4).intervalIntegrable 0 1
  have h₅ : IntervalIntegrable (fun t : ℝ ↦ c₅ * t ^ 5) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₅ * t ^ 5).intervalIntegrable 0 1
  have h₆ : IntervalIntegrable (fun t : ℝ ↦ c₆ * t ^ 6) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₆ * t ^ 6).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅) h₆,
    intervalIntegral.integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅,
    intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
    integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

private lemma integral_poly8_zero_one (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6 +
        c₇ * t ^ 7 + c₈ * t ^ 8)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 + c₇ / 8 + c₈ / 9 := by
  have hp6 : IntervalIntegrable
      (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6
    ).intervalIntegrable 0 1
  have h₇ : IntervalIntegrable (fun t : ℝ ↦ c₇ * t ^ 7) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₇ * t ^ 7).intervalIntegrable 0 1
  have h₈ : IntervalIntegrable (fun t : ℝ ↦ c₈ * t ^ 8) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₈ * t ^ 8).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hp6.add h₇) h₈,
    intervalIntegral.integral_add hp6 h₇,
    integral_poly6_zero_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num; ring

private lemma integral_rpow_nonneg_exp {a b r : ℝ} (hr : 0 ≤ r) :
    (∫ t in a..b, t ^ r) = (b ^ (r + 1) - a ^ (r + 1)) / (r + 1) :=
  integral_rpow (Or.inl (by linarith))

private lemma integral_one_sub_rpow_zero_one {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ r) = 1 / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ r) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hcomp
  rw [hcomp, integral_rpow_nonneg_exp hr, Real.one_rpow, Real.zero_rpow hr1, sub_zero]

private lemma integral_sq_mul_one_sub_rpow_zero_one {q : ℝ} (hq : 0 ≤ q) :
    (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u) ^ q) = 2 / ((q + 1) * (q + 2) * (q + 3)) := by
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have hq2_ne : (q + 1) + 1 ≠ 0 := by linarith
  have hc : ∀ r : ℝ, 0 ≤ r → Continuous (fun u : ℝ ↦ (1 - u) ^ r) :=
    fun r hr ↦ (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hr
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ q) volume 0 1 :=
    (hc q hq).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ 2 * (1 - u) ^ (q + 1)) volume 0 1 :=
    ((hc (q + 1) (by linarith)).intervalIntegrable 0 1).const_mul 2
  have hi3 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (q + 2)) volume 0 1 :=
    (hc (q + 2) (by linarith)).intervalIntegrable 0 1
  have hsplit : (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u) ^ q) =
      ∫ u in (0 : ℝ)..1, (((1 - u) ^ q - 2 * (1 - u) ^ (q + 1)) + (1 - u) ^ (q + 2)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h1 : (1 - u) ^ (q + 1) = (1 - u) ^ q * (1 - u) := Real.rpow_add_one' hu1 hq1_ne
    have h2 : (1 - u) ^ (q + 2) = (1 - u) ^ (q + 1) * (1 - u) := by
      rw [show q + 2 = (q + 1) + 1 by ring]
      exact Real.rpow_add_one' hu1 hq2_ne
    rw [h2, h1]; ring
  rw [hsplit, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_one_sub_rpow_zero_one hq, integral_one_sub_rpow_zero_one (by linarith),
    integral_one_sub_rpow_zero_one (by linarith)]
  have h_eq : q + 1 + 1 = q + 2 := by ring
  have h_eq' : q + 2 + 1 = q + 3 := by ring
  rw [h_eq, h_eq']
  field_simp; ring

private lemma rpow_add_of_nonneg {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hab : 0 < a + b) : x ^ (a + b) = x ^ a * x ^ b := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow hab.ne']
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      rw [Real.zero_rpow hb_pos.ne', mul_zero]
    · rw [Real.zero_rpow ha_pos.ne', zero_mul]
  · exact Real.rpow_add hx_pos a b

/-! ### 5. Section Extropies (Table 3, Remark 3.1, Proposition 3.1) -/

namespace Copula

/-- **Cumulative horizontal section extropy of `indep`** (`= a^2 / 12`). -/
@[simp] theorem horizExtropy_indep (a : unitInterval) :
    horizExtropy ProbabilityTheory.Copula.indep a = (a : ℝ) ^ 2 / 12 := by
  rw [horizExtropy_def]
  have hfun : (fun u : unitInterval ↦
      (horizSection ProbabilityTheory.Copula.indep a u) ^ 2) =
      fun u : unitInterval ↦ (a : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
    ext u; simp only [horizSection_apply, indep_apply]; ring
  rw [hfun, integral_const_mul, integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2),
    integral_pow]
  norm_num; ring

/-- **Cumulative vertical section extropy of `indep`** (`= a^2 / 12`). -/
@[simp] theorem vertExtropy_indep (a : unitInterval) :
    vertExtropy ProbabilityTheory.Copula.indep a = (a : ℝ) ^ 2 / 12 := by
  rw [← horizExtropy_swap, swap_indep, horizExtropy_indep]

/-- **Cumulative diagonal section extropy of `indep`** (`= 1 / 20`). -/
@[simp] theorem diagExtropy_indep : diagExtropy ProbabilityTheory.Copula.indep = 1 / 20 := by
  rw [diagExtropy_def]
  have hfun : (fun u : unitInterval ↦ (ProbabilityTheory.Copula.indep.diagSection u) ^ 2) =
      fun u : unitInterval ↦ (u : ℝ) ^ 4 := by
    ext u; rw [diagSection_indep]; ring
  rw [hfun, integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 4), integral_pow]
  norm_num

/-- **Cumulative horizontal section extropy of `Copula.cuadrasAuge α hα`** (Table 3):
`a^2 / (4 * (3 - 2 * α)) - α * a^(5 - 2 * α) / (6 * (3 - 2 * α))`. -/
theorem horizExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : unitInterval) :
    horizExtropy (cuadrasAuge α hα) a =
      (a : ℝ) ^ 2 / (4 * (3 - 2 * α)) - α * (a : ℝ) ^ (5 - 2 * α) / (6 * (3 - 2 * α)) := by
  have ha0 : 0 ≤ (a : ℝ) := unitInterval.nonneg a
  have ha1 : (a : ℝ) ≤ 1 := unitInterval.le_one a
  have h1a_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h2_2a : 0 ≤ 2 - 2 * α := by linarith [hα.2]
  have h3_2a : 0 < 3 - 2 * α := by linarith [hα.2]
  let g : ℝ → ℝ := fun x ↦
    if hx : x ∈ Set.Icc (0 : ℝ) 1 then (cuadrasAuge α hα ⟨x, hx⟩ a) ^ 2 else 0
  have hi_left : IntervalIntegrable g volume 0 a := by
    refine (((continuous_id.mul (continuous_const (y := (a : ℝ) ^ (1 - α)))).pow
      2).continuousOn.intervalIntegrable_of_Icc ha0).congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le ha0] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ha1⟩
    dsimp [g]; rw [dite_eq_left hx_mem, cuadrasAuge_of_le α hα hx.2]
  have hi_right : IntervalIntegrable g volume a 1 := by
    refine ((ContinuousOn.pow ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1a_nn).mul
      (continuousOn_const (c := (a : ℝ)))) 2).intervalIntegrable_of_Icc ha1).congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le ha1] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hx.1.le, hx.2⟩
    dsimp [g]; rw [dite_eq_left hx_mem, cuadrasAuge_of_ge α hα hx.1.le]
  rw [horizExtropy_def]
  simp_rw [horizSection_apply]
  rw [integral_unitInterval_eq_intervalIntegral_dite (fun u ↦ (cuadrasAuge α hα u a) ^ 2),
    ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have hleft_val : (∫ x in (0 : ℝ)..a, g x) = (a : ℝ) ^ (5 - 2 * α) / 3 := by
    have hcongr : (∫ x in (0 : ℝ)..a, g x) =
        ∫ x in (0 : ℝ)..a, ((a : ℝ) ^ (1 - α)) ^ 2 * x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha0] at hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ha1⟩
      dsimp [g]; rw [dite_eq_left hx_mem, cuadrasAuge_of_le α hα hx.2]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    rw [← Real.rpow_natCast ((a : ℝ) ^ (1 - α)) 2, ← Real.rpow_mul ha0,
      ← Real.rpow_natCast (a : ℝ) 3, ← mul_div_assoc,
      ← rpow_add_of_nonneg ha0 (by positivity) (by positivity) (by positivity)]
    have hexp : (1 - α) * (2 : ℕ) + (3 : ℕ) = 5 - 2 * α := by push_cast; ring
    rw [hexp]
  have hright_val :
      (∫ x in (a : ℝ)..1, g x) = ((a : ℝ) ^ 2 - (a : ℝ) ^ (5 - 2 * α)) / (3 - 2 * α) := by
    have hcongr : (∫ x in (a : ℝ)..1, g x) =
        ∫ x in (a : ℝ)..1, (a : ℝ) ^ 2 * x ^ (2 - 2 * α) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha1] at hx
      have hx_nn : 0 ≤ x := ha0.trans hx.1
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_nn, hx.2⟩
      dsimp [g]; rw [dite_eq_left hx_mem, cuadrasAuge_of_ge α hα hx.1, mul_pow, mul_comm,
        ← Real.rpow_natCast (x ^ (1 - α)) 2, ← Real.rpow_mul hx_nn]
      have hexp : (1 - α) * (2 : ℕ) = 2 - 2 * α := by push_cast; ring
      rw [hexp]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_nonneg_exp h2_2a]
    have h3a : 2 - 2 * α + 1 = 3 - 2 * α := by ring
    rw [h3a, Real.one_rpow, ← Real.rpow_natCast (a : ℝ) 2, ← mul_div_assoc, mul_sub, mul_one,
      ← rpow_add_of_nonneg ha0 (by positivity) h3_2a.le (by positivity)]
    have hexp : (2 : ℕ) + (3 - 2 * α) = 5 - 2 * α := by push_cast; ring
    rw [hexp]
  rw [hleft_val, hright_val]
  field_simp; ring

/-- **Cumulative vertical section extropy of `Copula.cuadrasAuge α hα`** (Table 3). -/
theorem vertExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (a : unitInterval) :
    vertExtropy (cuadrasAuge α hα) a =
      (a : ℝ) ^ 2 / (4 * (3 - 2 * α)) - α * (a : ℝ) ^ (5 - 2 * α) / (6 * (3 - 2 * α)) := by
  rw [← horizExtropy_swap, swap_cuadrasAuge, horizExtropy_cuadrasAuge]

/-- **Cumulative diagonal section extropy of `Copula.cuadrasAuge α hα`**
(`= 1 / (4 * (5 - 2 * α))`). -/
theorem diagExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    diagExtropy (cuadrasAuge α hα) = 1 / (4 * (5 - 2 * α)) := by
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h4_2a : 0 ≤ 4 - 2 * α := by linarith [hα.2]
  have h5_2a : 5 - 2 * α ≠ 0 := by linarith [hα.2]
  rw [diagExtropy_def]
  have hfun : (fun u : unitInterval ↦ ((cuadrasAuge α hα).diagSection u) ^ 2) =
      fun u : unitInterval ↦ (u : ℝ) ^ (4 - 2 * α) := by
    ext u
    have hu0 : 0 ≤ (u : ℝ) := unitInterval.nonneg u
    rw [diagSection_apply, cuadrasAuge_of_le α hα le_rfl, mul_pow,
      ← Real.rpow_natCast (u : ℝ) 2, ← Real.rpow_natCast ((u : ℝ) ^ (1 - α)) 2,
      ← Real.rpow_mul hu0,
      ← rpow_add_of_nonneg hu0 (by positivity) (by positivity) (by positivity)]
    have hexp : (2 : ℕ) + (1 - α) * (2 : ℕ) = 4 - 2 * α := by push_cast; ring
    rw [hexp]
  rw [hfun, integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ (4 - 2 * α)),
    integral_rpow_nonneg_exp h4_2a]
  have h5 : 4 - 2 * α + 1 = 5 - 2 * α := by ring
  rw [h5, Real.one_rpow, Real.zero_rpow h5_2a, sub_zero]
  field_simp

/-- Refutation of Table 3's uncombined horizontal section entries at `α = 1 / 2`, `a = 1 / 2`. -/
theorem horizExtropy_cuadrasAuge_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    horizExtropy (cuadrasAuge (1 / 2) hhalf) a ≠ (a : ℝ) ^ (2 - 2 * (1 / 2 : ℝ)) / 12 ∧
      horizExtropy (cuadrasAuge (1 / 2) hhalf) a ≠
        (a : ℝ) ^ 2 / (4 * (3 - 2 * (1 / 2 : ℝ))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : (a : ℝ) = 1 / 2 := rfl
  rw [horizExtropy_cuadrasAuge (1 / 2) hhalf a, ha]
  have hp4 : (1 / 2 : ℝ) ^ (5 - 2 * (1 / 2 : ℝ)) = 1 / 16 := by norm_num
  have hp1 : (1 / 2 : ℝ) ^ (2 - 2 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hp4, hp1]; constructor <;> norm_num

/-- Refutation of Table 3's printed Cuadras--Augé diagonal extropy `1 / (4 * (3 - α))` at
`α = 1 / 2`. -/
theorem diagExtropy_cuadrasAuge_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    diagExtropy (cuadrasAuge (1 / 2) hhalf) ≠ 1 / (4 * (3 - (1 / 2 : ℝ))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [diagExtropy_cuadrasAuge (1 / 2) hhalf]; norm_num

/-- **Remark 3.1 (Exchangeability criterion)**: if a bivariate copula `C` is exchangeable
(`C.swap = C`), then its horizontal and vertical section extropies coincide at every `a`. -/
theorem horizExtropy_eq_vertExtropy_of_swap_eq {C : Copula} (h : C.swap = C) (a : unitInterval) :
    horizExtropy C a = vertExtropy C a := by
  rw [← horizExtropy_swap, h]

/-- **Counterexample to Remark 3.1**: `Copula.radSymNonExchCopula` is radially symmetric
(`C.survival = C` and `IsRadiallySymmetric C.measure`), yet `horizExtropy` and `vertExtropy`
differ at `a = 1 / 2`. -/
theorem exists_horizExtropy_ne_vertExtropy_radSymNonExchCopula :
    radSymNonExchCopula.survival = radSymNonExchCopula ∧
      IsRadiallySymmetric radSymNonExchCopula.measure ∧
      ∃ a : unitInterval,
        horizExtropy radSymNonExchCopula a ≠ vertExtropy radSymNonExchCopula a := by
  refine ⟨survival_radSymNonExchCopula,
    isRadiallySymmetric_measure_of_survival_eq survival_radSymNonExchCopula, ?_⟩
  let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : (a : ℝ) = 1 / 2 := rfl
  refine ⟨a, ?_⟩
  have hh : horizExtropy radSymNonExchCopula a = 13609 / 645120 := by
    rw [horizExtropy_def]
    simp_rw [horizSection_apply, radSymNonExchCopula_apply]
    rw [integral_unitInterval_eq_intervalIntegral
      (fun x : ℝ ↦ (x * (a : ℝ) + x * (1 - x) * (a : ℝ) * (1 - (a : ℝ)) *
        ((a : ℝ) * (1 - (a : ℝ)) - x * (1 - x))) ^ 2)]
    have hfun : (fun x : ℝ ↦ (x * (a : ℝ) + x * (1 - x) * (a : ℝ) * (1 - (a : ℝ)) *
        ((a : ℝ) * (1 - (a : ℝ)) - x * (1 - x))) ^ 2) =
        fun x ↦ 0 + 0 * x + (81 / 256 : ℝ) * x ^ 2 + (-45 / 128 : ℝ) * x ^ 3 +
          (169 / 256 : ℝ) * x ^ 4 + (-19 / 32 : ℝ) * x ^ 5 + (13 / 32 : ℝ) * x ^ 6 +
          (-1 / 4 : ℝ) * x ^ 7 + (1 / 16 : ℝ) * x ^ 8 := by
      ext x; rw [ha]; ring
    rw [hfun, integral_poly8_zero_one]; norm_num
  have hv : vertExtropy radSymNonExchCopula a = 13273 / 645120 := by
    rw [vertExtropy_def]
    simp_rw [vertSection_apply, radSymNonExchCopula_apply]
    rw [integral_unitInterval_eq_intervalIntegral
      (fun x : ℝ ↦ ((a : ℝ) * x + (a : ℝ) * (1 - (a : ℝ)) * x * (1 - x) *
        (x * (1 - x) - (a : ℝ) * (1 - (a : ℝ)))) ^ 2)]
    have hfun : (fun x : ℝ ↦ ((a : ℝ) * x + (a : ℝ) * (1 - (a : ℝ)) * x * (1 - x) *
        (x * (1 - x) - (a : ℝ) * (1 - (a : ℝ)))) ^ 2) =
        fun x ↦ 0 + 0 * x + (49 / 256 : ℝ) * x ^ 2 + (35 / 128 : ℝ) * x ^ 3 +
          (-87 / 256 : ℝ) * x ^ 4 + (-3 / 32 : ℝ) * x ^ 5 + (13 / 32 : ℝ) * x ^ 6 +
          (-1 / 4 : ℝ) * x ^ 7 + (1 / 16 : ℝ) * x ^ 8 := by
      ext x; rw [ha]; ring
    rw [hfun, integral_poly8_zero_one]; norm_num
  rw [hh, hv]; norm_num

/-- **Diagonal section extropy of `ProbabilityTheory.Copula.frechetLower`** (`= 1 / 24`). -/
@[simp] theorem diagExtropy_frechetLower :
    diagExtropy ProbabilityTheory.Copula.frechetLower = 1 / 24 := by
  rw [diagExtropy_def]
  simp_rw [diagSection_frechetLower]
  rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ (max (2 * x - 1) 0) ^ 2)]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (max (2 * x - 1) 0) ^ 2) volume 0 (1 / 2) :=
    (((continuous_const.mul continuous_id |>.sub continuous_const).max continuous_const).pow
      2).intervalIntegrable 0 (1 / 2)
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (max (2 * x - 1) 0) ^ 2) volume (1 / 2) 1 :=
    (((continuous_const.mul continuous_id |>.sub continuous_const).max continuous_const).pow
      2).intervalIntegrable (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), (max (2 * x - 1) 0) ^ 2) = 0 := by
    have hcongr : (∫ x in (0 : ℝ)..(1 / 2), (max (2 * x - 1) 0) ^ 2) =
        ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [max_eq_right (by linarith [hx.2])]; norm_num
    rw [hcongr]; simp
  have hright : (∫ x in (1 / 2 : ℝ)..1, (max (2 * x - 1) 0) ^ 2) = 1 / 6 := by
    have hcongr : (∫ x in (1 / 2 : ℝ)..1, (max (2 * x - 1) 0) ^ 2) =
        ∫ x in (1 / 2 : ℝ)..1, (1 - 4 * x + 4 * x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [max_eq_left (by linarith [hx.1])]; ring
    have hc0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (1 / 2) 1 :=
      intervalIntegrable_const
    have hc1 : IntervalIntegrable (fun x : ℝ ↦ 4 * x) volume (1 / 2) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 4 * x).intervalIntegrable (1 / 2) 1
    have hc2 : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 2) volume (1 / 2) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 4 * x ^ 2).intervalIntegrable (1 / 2) 1
    rw [hcongr, intervalIntegral.integral_add (hc0.sub hc1) hc2,
      intervalIntegral.integral_sub hc0 hc1, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp only [smul_eq_mul]; norm_num
  rw [hleft, hright]; norm_num

/-- **Sharp lower bound on `Copula.diagExtropy` (`\label{prop3.1}`)**: for every bivariate copula
`C`, `1 / 24 ≤ Copula.diagExtropy C`. -/
theorem one_twenty_fourth_le_diagExtropy (C : Copula) : 1 / 24 ≤ diagExtropy C := by
  rw [← diagExtropy_frechetLower, diagExtropy_def, diagExtropy_def]
  simp_rw [diagSection_apply]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun u ↦ ?_) (by norm_num)
  · exact integrable_of_continuous_compact
      ((ProbabilityTheory.Copula.frechetLower.continuous_uncurry.comp
        (continuous_id.prodMk continuous_id)).pow 2)
  · exact integrable_of_continuous_compact
      ((C.continuous_uncurry.comp (continuous_id.prodMk continuous_id)).pow 2)
  · have hle : ProbabilityTheory.Copula.frechetLower u u ≤ C u u := by
      rw [← diagSection_apply, ← diagSection_apply, diagSection_frechetLower]
      exact max_two_mul_sub_one_le_diagSection C u
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (ProbabilityTheory.Copula.frechetLower.nonneg u u),
        abs_of_nonneg (C.nonneg u u)]
      exact hle)

/-- Refutation of Proposition 3.1's printed `1 / 12` lower bound (`\label{eq3.5}`):
`diagExtropy Copula.indep = 1 / 20 < 1 / 12`. -/
theorem diagExtropy_indep_lt_one_twelfth :
    diagExtropy ProbabilityTheory.Copula.indep < 1 / 12 := by
  rw [diagExtropy_indep]; norm_num

/-! ### 6. Dual Copula Extropy (Proposition 3.2, Table 4, Example 3.1) -/

/-- **Proposition 3.2 (`\label{prop3.2}`)**: identity relating `Copula.cumExtropy`,
`Copula.dualExtropy`, and `Copula.linearMomentR`. -/
theorem cumExtropy_eq_dualExtropy_add_linearMomentR (C : Copula) :
    cumExtropy C = dualExtropy C + (1 / 2 : ℝ) * linearMomentR C - 7 / 24 := by
  have hint_lin : Integrable
      (fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ) + p.2) ^ 2) volume :=
    integrable_of_continuous_compact (by fun_prop)
  have hint_cross : Integrable
      (fun p : unitInterval × unitInterval ↦ 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).mul C.continuous_uncurry)).const_mul 2
  have hint_sq : Integrable
      (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have hlin_val : (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) ^ 2) = 7 / 6 := by
    rw [integral_prod_unitInterval_eq_iterated (F := fun z : ℝ × ℝ ↦ (z.1 + z.2) ^ 2)
      (by fun_prop)]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x + y) ^ 2) =
        (x ^ 2 + x + 1 / 3) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
      fun x ↦ by
      have hfun : (fun y : ℝ ↦ (x + y) ^ 2) =
          fun y ↦ x ^ 2 + (2 * x) * y + 1 * y ^ 2 +
            0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
        ext y; ring
      rw [hfun, integral_poly6_zero_one]; ring
    have hexp : ∀ x : ℝ,
        ((x ^ 2 + x + 1 / 3) + 0 * x + 0 * x ^ 2 + 0 * x ^ 3 +
          0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) =
        (1 / 3 : ℝ) + 1 * x + 1 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 :=
      fun x ↦ by ring
    simp_rw [hinner, hexp, integral_poly6_zero_one]; norm_num
  have hdual_int :
      (∫ p : unitInterval × unitInterval, (C.dual p.1 p.2) ^ 2) =
        ((∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) ^ 2) -
          2 * ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) * C p.1 p.2) +
          ∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2 := by
    have hdual_exp : ∀ p : unitInterval × unitInterval,
        (C.dual p.1 p.2) ^ 2 =
          (((p.1 : ℝ) + p.2) ^ 2 - 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) + (C p.1 p.2) ^ 2 := by
      intro p; rw [dual_apply]; ring
    simp_rw [hdual_exp]
    rw [integral_add
        (f := fun p : unitInterval × unitInterval ↦
          ((p.1 : ℝ) + p.2) ^ 2 - 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2))
        (g := fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2)
        (hint_lin.sub hint_cross) hint_sq,
      integral_sub
        (f := fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ) + p.2) ^ 2)
        (g := fun p : unitInterval × unitInterval ↦ 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2))
        hint_lin hint_cross,
      integral_const_mul]
  rw [cumExtropy_def, dualExtropy_def, hdual_int, hlin_val, ← linearMomentR_def]
  ring

end Copula

/-- Measure-level Proposition 3.2 (`\label{prop3.2}`). -/
theorem cumCopulaExtropy_eq_dualCopulaExtropy_add_linearMomentR (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    cumCopulaExtropy π = dualCopulaExtropy π + (1 / 2 : ℝ) * linearMomentR π - 7 / 24 := by
  rw [cumCopulaExtropy_def, dualCopulaExtropy_def, linearMomentR_def,
    Copula.cumExtropy_eq_dualExtropy_add_linearMomentR]

private lemma marshallOlkin_branch_le {α β u v : ℝ}
    (hβ : 0 < β) (hu0 : 0 < u) (hv0 : 0 ≤ v) (hv : v ≤ u ^ (α / β)) :
    min (u ^ (1 - α) * v) (u * v ^ (1 - β)) = u ^ (1 - α) * v := by
  have hv_pow : v ^ β ≤ u ^ α :=
    (Real.rpow_le_rpow hv0 hv hβ.le).trans_eq
      (by rw [← Real.rpow_mul hu0.le, div_mul_cancel₀ _ hβ.ne'])
  have hmul := mul_le_mul_of_nonneg_left hv_pow
    (mul_nonneg (Real.rpow_nonneg hu0.le (1 - α)) (Real.rpow_nonneg hv0 (1 - β)))
  have hL : u ^ (1 - α) * v ^ (1 - β) * v ^ β = u ^ (1 - α) * v := by
    rw [mul_assoc, ← Real.rpow_add' hv0 (by norm_num : (1 - β) + β ≠ 0),
      sub_add_cancel, Real.rpow_one]
  have hR : u ^ (1 - α) * v ^ (1 - β) * u ^ α = u * v ^ (1 - β) := by
    rw [mul_comm (u ^ (1 - α)) (v ^ (1 - β)), mul_assoc,
      ← Real.rpow_add' hu0.le (by norm_num : (1 - α) + α ≠ 0),
      sub_add_cancel, Real.rpow_one, mul_comm]
  exact min_eq_left (by linarith)

private lemma marshallOlkin_branch_ge {α β u v : ℝ}
    (hβ : 0 < β) (hu0 : 0 < u) (hv0 : 0 ≤ v) (hv : u ^ (α / β) ≤ v) :
    min (u ^ (1 - α) * v) (u * v ^ (1 - β)) = u * v ^ (1 - β) := by
  have hc_nonneg : 0 ≤ u ^ (α / β) := Real.rpow_nonneg hu0.le _
  have hu_pow : u ^ α ≤ v ^ β :=
    (by rw [← Real.rpow_mul hu0.le, div_mul_cancel₀ _ hβ.ne'] :
      u ^ α = (u ^ (α / β)) ^ β).trans_le (Real.rpow_le_rpow hc_nonneg hv hβ.le)
  have hmul := mul_le_mul_of_nonneg_left hu_pow
    (mul_nonneg (Real.rpow_nonneg hu0.le (1 - α)) (Real.rpow_nonneg hv0 (1 - β)))
  have hL : u ^ (1 - α) * v ^ (1 - β) * u ^ α = u * v ^ (1 - β) := by
    rw [mul_comm (u ^ (1 - α)) (v ^ (1 - β)), mul_assoc,
      ← Real.rpow_add' hu0.le (by norm_num : (1 - α) + α ≠ 0),
      sub_add_cancel, Real.rpow_one, mul_comm]
  have hR : u ^ (1 - α) * v ^ (1 - β) * v ^ β = u ^ (1 - α) * v := by
    rw [mul_assoc, ← Real.rpow_add' hv0 (by norm_num : (1 - β) + β ≠ 0),
      sub_add_cancel, Real.rpow_one]
  exact min_eq_right (by linarith)

private lemma marshallOlkin_fst_mul_inner_integral {α β u : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (∫ v in (0 : ℝ)..1, u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) =
      u ^ 2 / (2 - β) + (1 / 2 - 1 / (2 - β)) * u ^ (2 - α + 2 * α / β) := by
  let c : ℝ := u ^ (α / β)
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hu0.le _
  have hc_le_one : c ≤ 1 := Real.rpow_le_one hu0.le hu1 (div_nonneg hα.1 hβ.le)
  have h1b_nn : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hi_left :
      IntervalIntegrable
        (fun v : ℝ ↦ u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) volume 0 c := by
    refine (((continuous_const (y := u)).mul
      ((continuous_const (y := u ^ (1 - α))).mul
        continuous_id)).continuousOn.intervalIntegrable_of_Icc
      hc_nonneg).congr fun v hv ↦ ?_
    rw [Set.uIoc_of_le hc_nonneg] at hv
    dsimp only [Pi.mul_apply, id_eq]
    rw [marshallOlkin_branch_le hβ hu0 hv.1.le hv.2]
  have hi_right :
      IntervalIntegrable
        (fun v : ℝ ↦ u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) volume c 1 := by
    refine (((continuousOn_const (c := u)).mul
      ((continuousOn_const (c := u)).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1b_nn))).intervalIntegrable_of_Icc
      hc_le_one).congr fun v hv ↦ ?_
    rw [Set.uIoc_of_le hc_le_one] at hv
    dsimp only [Pi.mul_apply, id_eq]
    rw [marshallOlkin_branch_ge hβ hu0 (hc_nonneg.trans hv.1.le) hv.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have hleft_val :
      (∫ v in (0 : ℝ)..c, u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) =
        (1 / 2 : ℝ) * u ^ (2 - α + 2 * α / β) := by
    have hcongr :
        (∫ v in (0 : ℝ)..c, u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) =
          ∫ v in (0 : ℝ)..c, (u * u ^ (1 - α)) * v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hc_nonneg] at hv
      rw [marshallOlkin_branch_le hβ hu0 hv.1 hv.2]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    have hu_mul : u * u ^ (1 - α) = u ^ (2 - α) := by
      calc
        u * u ^ (1 - α) = u ^ (1 : ℝ) * u ^ (1 - α) := by rw [Real.rpow_one]
        _ = u ^ (1 + (1 - α)) := (Real.rpow_add hu0 1 (1 - α)).symm
        _ = u ^ (2 - α) := by ring_nf
    dsimp [c]
    rw [hu_mul, ← Real.rpow_natCast (u ^ (α / β)) 2, ← Real.rpow_mul hu0.le]
    have hmul : u ^ (2 - α) * ((u ^ ((α / β) * (2 : ℕ)) - 0 ^ 2) / 2) =
        (1 / 2 : ℝ) * (u ^ (2 - α) * u ^ ((α / β) * (2 : ℕ))) := by ring
    rw [hmul, ← Real.rpow_add hu0]
    have hexp : 2 - α + (α / β) * (2 : ℕ) = 2 - α + 2 * α / β := by push_cast; ring
    rw [hexp]
  have hright_val :
      (∫ v in c..1, u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) =
        u ^ 2 / (2 - β) - (1 / (2 - β)) * u ^ (2 - α + 2 * α / β) := by
    have hcongr :
        (∫ v in c..1, u * min (u ^ (1 - α) * v) (u * v ^ (1 - β))) =
          ∫ v in c..1, u ^ 2 * v ^ (1 - β) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hc_le_one] at hv
      rw [marshallOlkin_branch_ge hβ hu0 (hc_nonneg.trans hv.1) hv.1]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_nonneg_exp h1b_nn]
    have h2b : 1 - β + 1 = 2 - β := by ring
    rw [h2b, Real.one_rpow]
    have hpow_u : u ^ 2 * c ^ (2 - β) = u ^ (2 - α + 2 * α / β) := by
      dsimp [c]
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      congr 1; field_simp; ring
    calc
      u ^ 2 * ((1 - c ^ (2 - β)) / (2 - β))
          = (u ^ 2 - u ^ 2 * c ^ (2 - β)) / (2 - β) := by ring
      _ = u ^ 2 / (2 - β) - (1 / (2 - β)) * u ^ (2 - α + 2 * α / β) := by
          rw [hpow_u]; ring
  rw [hleft_val, hright_val]; ring

private lemma integral_fst_mul_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * Copula.marshallOlkin α β hα hβ p.1 p.2) =
      if α = 0 ∧ β = 0 then 1 / 6
      else (2 * α + 3 * β) / (6 * (2 * α + 3 * β - α * β)) := by
  by_cases h00 : α = 0 ∧ β = 0
  · simp only [h00, Copula.marshallOlkin_zero_zero, indep_apply]
    have hfun : (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * ((p.1 : ℝ) * p.2)) =
        fun p ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by ext p; ring
    rw [hfun, integral_prod_unitInterval_mul (fun u : unitInterval ↦ (u : ℝ) ^ 2)
      (fun v : unitInterval ↦ (v : ℝ)),
      integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2),
      integral_unitInterval_eq_intervalIntegral (fun y : ℝ ↦ y),
      integral_pow, integral_id]
    norm_num
  · simp only [h00, ↓reduceIte]
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · have hα_ne : α ≠ 0 := fun h ↦ h00 ⟨h, rfl⟩
      have h_ind : Copula.marshallOlkin α 0 hα hβ = ProbabilityTheory.Copula.indep := by
        ext u v
        rw [Copula.marshallOlkin_eq_min, indep_apply, sub_zero, Real.rpow_one]
        refine min_eq_right (mul_le_mul_of_nonneg_right ?_ (unitInterval.nonneg v))
        calc
          (u : ℝ) = (u : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (u : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg u) (unitInterval.le_one u)
              (sub_nonneg.mpr hα.2) (sub_le_self 1 hα.1)
      rw [h_ind]
      have hfun : (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) * ProbabilityTheory.Copula.indep p.1 p.2) =
          fun p ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by ext p; simp only [indep_apply]; ring
      rw [hfun, integral_prod_unitInterval_mul (fun u : unitInterval ↦ (u : ℝ) ^ 2)
        (fun v : unitInterval ↦ (v : ℝ)),
        integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2),
        integral_unitInterval_eq_intervalIntegral (fun y : ℝ ↦ y),
        integral_pow, integral_id]
      norm_num; field_simp
    · have h2_b : 0 < 2 - β := by linarith [hβ.2]
      have hq_pos : 0 < 2 - α + 2 * α / β := by
        have hdiv : α ≤ α / β := (le_div_iff₀ hβ_pos).mpr (mul_le_of_le_one_right hα.1 hβ.2)
        rw [mul_div_assoc]; linarith [hα.1, hα.2]
      have hden_pos : 0 < 2 * α + 3 * β - α * β := by
        have hmul : α * β ≤ α := mul_le_of_le_one_right hα.1 hβ.2
        linarith [hα.1]
      have hp_cont : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      have hcont : Continuous
          (fun z : ℝ × ℝ ↦ (Set.projIcc 0 1 zero_le_one z.1 : ℝ) *
            Copula.marshallOlkin α β hα hβ (Set.projIcc 0 1 zero_le_one z.1)
              (Set.projIcc 0 1 zero_le_one z.2)) :=
        (continuous_subtype_val.comp (hp_cont.comp continuous_fst)).mul
          ((Copula.marshallOlkin α β hα hβ).continuous_uncurry.comp (hp_cont.prodMap hp_cont))
      have hrew : (∫ p : unitInterval × unitInterval,
          (p.1 : ℝ) * Copula.marshallOlkin α β hα hβ p.1 p.2) =
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            x * min (x ^ (1 - α) * y) (x * y ^ (1 - β)) := by
        have h1 : (∫ p : unitInterval × unitInterval,
            (p.1 : ℝ) * Copula.marshallOlkin α β hα hβ p.1 p.2) =
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              (Set.projIcc 0 1 zero_le_one x : ℝ) *
                Copula.marshallOlkin α β hα hβ (Set.projIcc 0 1 zero_le_one x)
                  (Set.projIcc 0 1 zero_le_one y) := by
          simpa [Set.projIcc_val] using integral_prod_unitInterval_eq_iterated hcont
        rw [h1]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hy
        rw [Copula.marshallOlkin_eq_min, Set.coe_projIcc, Set.coe_projIcc,
          min_eq_right hx.2, max_eq_right hx.1, min_eq_right hy.2, max_eq_right hy.1]
      rw [hrew]
      have houter_congr :
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            x * min (x ^ (1 - α) * y) (x * y ^ (1 - β))) =
          ∫ x in (0 : ℝ)..1,
            (x ^ 2 / (2 - β) + (1 / 2 - 1 / (2 - β)) * x ^ (2 - α + 2 * α / β)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
        refine hae.mono fun x hx0 hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact marshallOlkin_fst_mul_inner_integral hα hβ_pos hβ.2 hx.1 hx.2
      have hi_sq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / (2 - β)) volume 0 1 :=
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / (2 - β)).intervalIntegrable 0 1)
      have hi_rp : IntervalIntegrable
          (fun x : ℝ ↦ (1 / 2 - 1 / (2 - β)) * x ^ (2 - α + 2 * α / β)) volume 0 1 :=
        (((continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).intervalIntegrable 0 1).const_mul _)
      rw [houter_congr, intervalIntegral.integral_add hi_sq hi_rp,
        intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const_mul,
        integral_rpow_nonneg_exp hq_pos.le, Real.one_rpow,
        Real.zero_rpow (by linarith : 2 - α + 2 * α / β + 1 ≠ 0)]
      have hq1 : 2 - α + 2 * α / β + 1 = (2 * α + 3 * β - α * β) / β := by
        field_simp; ring
      have hden_ne1 : 2 * α + 3 * β - α * β ≠ 0 := hden_pos.ne'
      have hden_ne2 : 2 * α + 3 * β - β * α ≠ 0 := by linarith
      have h2_b_ne : 2 - β ≠ 0 := h2_b.ne'
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      rw [hq1]; norm_num; field_simp; ring

namespace Copula

/-- **Linear-weight copula moment of `indep`** (`= 1 / 3`). -/
@[simp] theorem linearMomentR_indep : linearMomentR ProbabilityTheory.Copula.indep = 1 / 3 := by
  rw [linearMomentR_def]
  have hfun : (fun p : unitInterval × unitInterval ↦
      ((p.1 : ℝ) + p.2) * ProbabilityTheory.Copula.indep p.1 p.2) =
      fun p ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := by
    ext p; simp only [indep_apply]; ring
  rw [hfun,
    integral_add
      (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact (by fun_prop)),
    integral_prod_unitInterval_mul (fun u : unitInterval ↦ (u : ℝ) ^ 2)
      (fun v : unitInterval ↦ (v : ℝ)),
    integral_prod_unitInterval_mul (fun u : unitInterval ↦ (u : ℝ))
      (fun v : unitInterval ↦ (v : ℝ) ^ 2),
    integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2),
    integral_unitInterval_eq_intervalIntegral (fun y : ℝ ↦ y),
    integral_pow, integral_id]
  norm_num

/-- **Dual copula extropy of `indep`** (Table 4, `= 11 / 72`). -/
@[simp] theorem dualExtropy_indep : dualExtropy ProbabilityTheory.Copula.indep = 11 / 72 := by
  have h := cumExtropy_eq_dualExtropy_add_linearMomentR ProbabilityTheory.Copula.indep
  rw [cumExtropy_indep, linearMomentR_indep] at h
  linarith

/-- **Linear-weight copula moment `ℛ` of `Copula.marshallOlkin α β hα hβ`**. -/
theorem linearMomentR_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    linearMomentR (marshallOlkin α β hα hβ) =
      if α = 0 ∧ β = 0 then 1 / 3
      else (2 * α + 3 * β) / (6 * (2 * α + 3 * β - α * β)) +
        (3 * α + 2 * β) / (6 * (3 * α + 2 * β - α * β)) := by
  have hswap : (∫ p : unitInterval × unitInterval, (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) =
      ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * marshallOlkin β α hβ hα p.1 p.2 := by
    have hmp : MeasurePreserving (Prod.swap : unitInterval × unitInterval → _) volume volume := by
      rw [Measure.volume_eq_prod unitInterval unitInterval]; exact Measure.measurePreserving_swap
    have hme : MeasurableEmbedding (Prod.swap : unitInterval × unitInterval → _) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    have h := (hme.integral_map (μ := volume)
      (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) * marshallOlkin β α hβ hα p.1 p.2)).symm.trans
      (by rw [hmp.map_eq])
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans h
    dsimp only [Prod.swap]
    rw [← swap_apply, swap_marshallOlkin]
  have hint1 : Integrable
      (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul
        (marshallOlkin α β hα hβ).continuous_uncurry)
  have hint2 : Integrable
      (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_snd).mul
        (marshallOlkin α β hα hβ).continuous_uncurry)
  have hsplit : (fun p : unitInterval × unitInterval ↦
      ((p.1 : ℝ) + p.2) * marshallOlkin α β hα hβ p.1 p.2) =
      fun p ↦ (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2 +
        (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2 := by ext p; ring
  rw [linearMomentR_def, hsplit, integral_add hint1 hint2, hswap,
    integral_fst_mul_marshallOlkin α β hα hβ, integral_fst_mul_marshallOlkin β α hβ hα]
  split_ifs with h00 h00' h00''
  · norm_num
  · exfalso; exact h00' ⟨h00.2, h00.1⟩
  · exfalso; exact h00 ⟨h00''.2, h00''.1⟩
  · ring

/-- **Dual copula extropy of `Copula.marshallOlkin α β hα hβ`** (Table 4) obtained via Proposition
3.2 (`\label{prop3.2}`). -/
theorem dualExtropy_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    dualExtropy (marshallOlkin α β hα hβ) =
      7 / 24 + cumExtropy (marshallOlkin α β hα hβ) -
        (1 / 2 : ℝ) * linearMomentR (marshallOlkin α β hα hβ) := by
  linarith [cumExtropy_eq_dualExtropy_add_linearMomentR (marshallOlkin α β hα hβ)]

/-- **Linear-weight copula moment `ℛ` of `Copula.cuadrasAuge α hα`** (Example 3.1,
`= 5 / (3 * (5 - α))`). -/
theorem linearMomentR_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    linearMomentR (cuadrasAuge α hα) = 5 / (3 * (5 - α)) := by
  rw [cuadrasAuge_def, linearMomentR_marshallOlkin]
  split_ifs with h0
  · rcases h0 with ⟨rfl, _⟩; norm_num
  · have hα0 : α ≠ 0 := fun h ↦ h0 ⟨h, h⟩
    have h5a : 5 - α ≠ 0 := by linarith [hα.2]
    have hden : 5 * α - α * α ≠ 0 := by
      have : 5 * α - α * α = α * (5 - α) := by ring
      rw [this]; exact mul_ne_zero hα0 h5a
    have hadd : 2 * α + 3 * α - α * α = 5 * α - α * α := by ring
    have hadd' : 3 * α + 2 * α - α * α = 5 * α - α * α := by ring
    rw [hadd, hadd']
    field_simp; ring

/-- **Dual copula extropy of `Copula.cuadrasAuge α hα`** (Example 3.1). -/
theorem dualExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dualExtropy (cuadrasAuge α hα) = 7 / 24 + 1 / (12 * (3 - α)) - 5 / (6 * (5 - α)) := by
  have h := cumExtropy_eq_dualExtropy_add_linearMomentR (cuadrasAuge α hα)
  rw [cumExtropy_cuadrasAuge, linearMomentR_cuadrasAuge] at h
  have h5a : 5 - α ≠ 0 := by linarith [hα.2]
  have h1 : (1 / 2 : ℝ) * (5 / (3 * (5 - α))) = 5 / (6 * (5 - α)) := by field_simp; ring
  linarith

/-- Validation of Proposition 3.2 on the Cuadras–Augé family (Example 3.1). -/
theorem example3_1_cuadrasAuge_consistency (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dualExtropy (cuadrasAuge α hα) + (1 / 2 : ℝ) * linearMomentR (cuadrasAuge α hα) - 7 / 24 =
      cumExtropy (cuadrasAuge α hα) :=
  (cumExtropy_eq_dualExtropy_add_linearMomentR (cuadrasAuge α hα)).symm

/-- Refutation of Table 4's printed Marshall--Olkin dual extropy at `α = β = 1 / 2`. -/
theorem dualExtropy_marshallOlkin_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    dualExtropy (marshallOlkin (1 / 2) (1 / 2) hhalf hhalf) ≠
      (1 / 4 : ℝ) *
        (7 / 6 - (12 - 5 * (1 / 2 : ℝ)) / (3 * (2 - 1 / 2) * (3 - 1 / 2)) -
          1 / (3 * (3 - 2 * (1 / 2)))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hca : marshallOlkin (1 / 2) (1 / 2) hhalf hhalf = cuadrasAuge (1 / 2) hhalf :=
    (cuadrasAuge_def (1 / 2) hhalf).symm
  have heq : dualExtropy (marshallOlkin (1 / 2) (1 / 2) hhalf hhalf) =
      dualExtropy (cuadrasAuge (1 / 2) hhalf) := congrArg dualExtropy hca
  change dualExtropy (marshallOlkin (1 / 2) (1 / 2) hhalf hhalf) ≠ _
  rw [heq, dualExtropy_cuadrasAuge (1 / 2) hhalf]; norm_num

/-- Refutation of `\label{eq3.11}` in Example 3.1 at `α = 1 / 2`. -/
theorem linearMomentR_cuadrasAuge_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    linearMomentR (cuadrasAuge (1 / 2) hhalf) ≠
      (12 - 5 * (1 / 2 : ℝ)) / (6 * (2 - 1 / 2) * (3 - 1 / 2)) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [linearMomentR_cuadrasAuge (1 / 2) hhalf]; norm_num

/-- Refutation of `\label{eq3.12}`'s `J_{C*}` formula in Example 3.1 at `α = 1 / 2`. -/
theorem dualExtropy_cuadrasAuge_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    dualExtropy (cuadrasAuge (1 / 2) hhalf) ≠
      (1 / 4 : ℝ) *
        (7 / 6 - (12 - 5 * (1 / 2 : ℝ)) / (3 * (2 - 1 / 2) * (3 - 1 / 2)) +
          1 / (3 * (3 - 2 * (1 / 2)))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [dualExtropy_cuadrasAuge (1 / 2) hhalf]; norm_num

/-- Refutation of `\label{eq3.12}`'s `J_C = 1 / (12 * (3 - 2 * θ))` typo in Example 3.1 at
`α = 1 / 2`. -/
theorem cumExtropy_cuadrasAuge_ne_printed_ex3_1 :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    cumExtropy (cuadrasAuge (1 / 2) hhalf) ≠ 1 / (12 * (3 - 2 * (1 / 2 : ℝ))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cumExtropy_cuadrasAuge (1 / 2) hhalf]; norm_num

end Copula

/-! ### 7. Concordance Ordering (Proposition 3.3, Examples 3.2–3.3, Proposition 3.4) -/

private lemma integral_unitInterval_prod_pos_of_continuous_nonneg_ne_zero
    {F : ℝ × ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F (x, y))
    {p₀ : unitInterval × unitInterval} (hF_ne0 : F (p₀.1, p₀.2) ≠ 0) :
    0 < ∫ p : unitInterval × unitInterval, F (p.1, p.2) := by
  rw [integral_prod_unitInterval_eq_iterated hF_cont]
  let g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ F (x, y)) hF_cont 0 1
  have hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ hF_nn x hx y hy
  have hy0_pos : 0 < F (p₀.1, p₀.2) :=
    lt_of_le_of_ne (hF_nn p₀.1 p₀.1.2 p₀.2 p₀.2.2) hF_ne0.symm
  have hg_x0 : 0 < g p₀.1 := by
    have hy_cont : Continuous (fun y : ℝ ↦ F (p₀.1, y)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    have hev : ∀ᶠ y in 𝓝 (p₀.2 : ℝ), 0 < F (p₀.1, y) :=
      hy_cont.continuousAt.eventually (lt_mem_nhds hy0_pos)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
    let a : ℝ := max 0 ((p₀.2 : ℝ) - δ / 2)
    let b : ℝ := min 1 ((p₀.2 : ℝ) + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      refine lt_min (max_lt zero_lt_one (by linarith [p₀.2.2.2]))
        (max_lt (by linarith [p₀.2.2.1]) (by linarith))
    have ha0 : 0 ≤ a := le_max_left 0 _
    have hb1 : b ≤ 1 := min_le_left 1 _
    have hsub : 0 < ∫ y in a..b, F (p₀.1, y) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hy_cont.intervalIntegrable a b) (fun y hy ↦ hδ ?_) hab
      rw [Real.dist_eq, abs_lt]
      have hy_lo : (p₀.2 : ℝ) - δ / 2 < y := (le_max_right 0 _).trans_lt hy.1
      have hy_hi : y < (p₀.2 : ℝ) + δ / 2 := hy.2.trans_le (min_le_right 1 _)
      exact ⟨by linarith, by linarith⟩
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ F (p₀.1, y)) volume 0 a :=
      hy_cont.intervalIntegrable 0 a
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ F (p₀.1, y)) volume a b :=
      hy_cont.intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun y : ℝ ↦ F (p₀.1, y)) volume b 1 :=
      hy_cont.intervalIntegrable b 1
    have hsplit : g p₀.1 =
        (∫ y in (0 : ℝ)..a, F (p₀.1, y)) + (∫ y in a..b, F (p₀.1, y)) +
          (∫ y in b..1, F (p₀.1, y)) := by
      calc
        g p₀.1 = (∫ y in (0 : ℝ)..b, F (p₀.1, y)) + (∫ y in b..1, F (p₀.1, y)) :=
          (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
        _ = (∫ y in (0 : ℝ)..a, F (p₀.1, y)) + (∫ y in a..b, F (p₀.1, y)) +
              (∫ y in b..1, F (p₀.1, y)) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1_nn : 0 ≤ ∫ y in (0 : ℝ)..a, F (p₀.1, y) :=
      intervalIntegral.integral_nonneg ha0 fun y hy ↦
        hF_nn p₀.1 p₀.1.2 y ⟨hy.1, hy.2.trans (hab.le.trans hb1)⟩
    have h3_nn : 0 ≤ ∫ y in b..1, F (p₀.1, y) :=
      intervalIntegral.integral_nonneg hb1 fun y hy ↦
        hF_nn p₀.1 p₀.1.2 y ⟨(ha0.trans hab.le).trans hy.1, hy.2⟩
    linarith
  have hev_x : ∀ᶠ x in 𝓝 (p₀.1 : ℝ), 0 < g x :=
    hg_cont.continuousAt.eventually (lt_mem_nhds hg_x0)
  rcases Metric.eventually_nhds_iff.mp hev_x with ⟨δ, hδ_pos, hδ⟩
  let a : ℝ := max 0 ((p₀.1 : ℝ) - δ / 2)
  let b : ℝ := min 1 ((p₀.1 : ℝ) + δ / 2)
  have hab : a < b := by
    dsimp [a, b]
    refine lt_min (max_lt zero_lt_one (by linarith [p₀.1.2.2]))
      (max_lt (by linarith [p₀.1.2.1]) (by linarith))
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hsub : 0 < ∫ x in a..b, g x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hg_cont.intervalIntegrable a b) (fun x hx ↦ hδ ?_) hab
    rw [Real.dist_eq, abs_lt]
    have hx_lo : (p₀.1 : ℝ) - δ / 2 < x := (le_max_right 0 _).trans_lt hx.1
    have hx_hi : x < (p₀.1 : ℝ) + δ / 2 := hx.2.trans_le (min_le_right 1 _)
    exact ⟨by linarith, by linarith⟩
  have hi1 : IntervalIntegrable g volume 0 a := hg_cont.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
  have hi3 : IntervalIntegrable g volume b 1 := hg_cont.intervalIntegrable b 1
  have hsplit : (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) + (∫ x in b..1, g x) := by
    calc
      (∫ x in (0 : ℝ)..1, g x) = (∫ x in (0 : ℝ)..b, g x) + (∫ x in b..1, g x) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      _ = (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) + (∫ x in b..1, g x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1_nn : 0 ≤ ∫ x in (0 : ℝ)..a, g x :=
    intervalIntegral.integral_nonneg ha0 fun x hx ↦
      hg_nn x ⟨hx.1, hx.2.trans (hab.le.trans hb1)⟩
  have h3_nn : 0 ≤ ∫ x in b..1, g x :=
    intervalIntegral.integral_nonneg hb1 fun x hx ↦
      hg_nn x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩
  linarith

namespace Copula

/-- **Proposition 3.3 (`\label{pro3.3}`)**: `Copula.cumExtropy` is monotone with respect to the
concordance order (`C₁ ≤ C₂ → cumExtropy C₁ ≤ cumExtropy C₂`). -/
theorem cumExtropy_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) : cumExtropy C₁ ≤ cumExtropy C₂ := by
  rw [cumExtropy_def, cumExtropy_def]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun p ↦ ?_) (by norm_num)
  · exact integrable_of_continuous_compact (C₁.continuous_uncurry.pow 2)
  · exact integrable_of_continuous_compact (C₂.continuous_uncurry.pow 2)
  · exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (C₁.nonneg p.1 p.2), abs_of_nonneg (C₂.nonneg p.1 p.2)]
      exact h p.1 p.2)

/-- **Strict concordance monotonicity of `Copula.cumExtropy`**: if `C₁ < C₂` in concordance order,
then `cumExtropy C₁ < cumExtropy C₂`. -/
theorem cumExtropy_lt_of_lt {C₁ C₂ : Copula} (h : C₁ < C₂) : cumExtropy C₁ < cumExtropy C₂ := by
  have hle : C₁ ≤ C₂ := h.le
  have hex : ∃ u v : unitInterval, C₁ u v < C₂ u v := by
    by_contra! hall
    exact h.ne (Copula.ext fun u v ↦ le_antisymm (hle u v) (hall u v))
  rcases hex with ⟨u₀, v₀, huv₀⟩
  have hp_cont : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  let F : ℝ × ℝ → ℝ := fun z ↦
    (C₂ (Set.projIcc 0 1 zero_le_one z.1) (Set.projIcc 0 1 zero_le_one z.2)) ^ 2 -
      (C₁ (Set.projIcc 0 1 zero_le_one z.1) (Set.projIcc 0 1 zero_le_one z.2)) ^ 2
  have hF_cont : Continuous F :=
    ((C₂.continuous_uncurry.comp (hp_cont.prodMap hp_cont)).pow 2).sub
      ((C₁.continuous_uncurry.comp (hp_cont.prodMap hp_cont)).pow 2)
  have hF_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F (x, y) := fun x _ y _ ↦ by
    dsimp [F]
    have hsq : (C₁ (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)) ^ 2 ≤
        (C₂ (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (C₁.nonneg _ _), abs_of_nonneg (C₂.nonneg _ _)]
        exact hle _ _)
    linarith
  have hF_ne0 : F ((u₀ : ℝ), (v₀ : ℝ)) ≠ 0 := by
    dsimp [F]
    rw [Set.projIcc_val, Set.projIcc_val]
    have hsq : (C₁ u₀ v₀) ^ 2 < (C₂ u₀ v₀) ^ 2 := by nlinarith [C₁.nonneg u₀ v₀, C₂.nonneg u₀ v₀]
    linarith
  have hpos : 0 < ∫ p : unitInterval × unitInterval, F (p.1, p.2) :=
    integral_unitInterval_prod_pos_of_continuous_nonneg_ne_zero (p₀ := (u₀, v₀))
      hF_cont hF_nn hF_ne0
  have hrew : (fun p : unitInterval × unitInterval ↦ F (p.1, p.2)) =
      fun p ↦ (C₂ p.1 p.2) ^ 2 - (C₁ p.1 p.2) ^ 2 := by
    ext p; dsimp [F]; rw [Set.projIcc_val, Set.projIcc_val]
  have hint1 : Integrable (fun p : unitInterval × unitInterval ↦ (C₁ p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C₁.continuous_uncurry.pow 2)
  have hint2 : Integrable (fun p : unitInterval × unitInterval ↦ (C₂ p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C₂.continuous_uncurry.pow 2)
  rw [hrew, integral_sub hint2 hint1] at hpos
  rw [cumExtropy_def, cumExtropy_def]
  linarith

/-- **Example 3.2**: along the Cuadras–Augé family, `α₁ ≤ α₂` implies
`cumExtropy (cuadrasAuge α₁ h₁) ≤ cumExtropy (cuadrasAuge α₂ h₂)`. -/
theorem cumExtropy_cuadrasAuge_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} (h12 : α₁ ≤ α₂) :
    cumExtropy (cuadrasAuge α₁ h₁) ≤ cumExtropy (cuadrasAuge α₂ h₂) :=
  cumExtropy_mono (cuadrasAuge_mono h12)

/-- Refutation of Table 5's `0.005208` entry at `α = 7 / 10` (`= 5 / 138`). -/
theorem cumExtropy_cuadrasAuge_seven_tenths_ne_table5 :
    let h710 : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    cumExtropy (cuadrasAuge (7 / 10) h710) = 5 / 138 ∧
      cumExtropy (cuadrasAuge (7 / 10) h710) ≠ 5208 / 1000000 := by
  dsimp only
  have h710 : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cumExtropy_cuadrasAuge (7 / 10) h710]; constructor <;> norm_num

/-- For every `α ∈ (0, 1]`, the exact Cuadras--Augé `CCEx` is strictly less than the erroneous
`\label{eq3.12}` formula `1 / (12 * (3 - 2 * α))` used to generate Table 5. -/
theorem cumExtropy_cuadrasAuge_lt_printed_ex3_1 {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    cumExtropy (cuadrasAuge α ⟨hα.1.le, hα.2⟩) < 1 / (12 * (3 - 2 * α)) := by
  rw [cumExtropy_cuadrasAuge α ⟨hα.1.le, hα.2⟩]
  have h3a : 0 < 3 - α := by linarith [hα.2]
  have h32a : 0 < 3 - 2 * α := by linarith [hα.2]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [hα.1]

/-- Refutation of all nine printed Table 5 entries (`α ∈ {0.1, …, 0.9}`): each printed entry
evaluates `\label{eq3.12}` (`1 / (12 * (3 - 2 * α))`, with an extra rounding discrepancy at `0.4`
and a decimal shift at `0.7`) rather than `1 / (12 * (3 - α))`, differing by `> 1 / 1000`. -/
theorem cumExtropy_cuadrasAuge_ne_table5 :
    ∀ (α p : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
      (α, p) ∈ ([(1 / 10, 2976 / 100000), (2 / 10, 3205 / 100000), (3 / 10, 3472 / 100000),
        (4 / 10, 3789 / 100000), (5 / 10, 4167 / 100000), (6 / 10, 4630 / 100000),
        (7 / 10, 5208 / 1000000), (8 / 10, 5952 / 100000), (9 / 10, 6944 / 100000)] :
          List (ℝ × ℝ)) →
      cumExtropy (cuadrasAuge α hα) ≠ p ∧
        1 / 1000 < |cumExtropy (cuadrasAuge α hα) - p| := by
  intro α p hα hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [cumExtropy_cuadrasAuge _ hα]; constructor <;> norm_num

/-- **Example 3.3 (Failure of general converse)**: two incomparable copulas
(`Copula.asymPolyCopula` and its transpose) satisfy `cumExtropy C₁ ≤ cumExtropy C₂` without
`C₁ ≤ C₂`. -/
theorem exists_cumExtropy_le_and_not_le :
    ∃ C₁ C₂ : Copula, cumExtropy C₁ ≤ cumExtropy C₂ ∧ ¬ C₁ ≤ C₂ := by
  refine ⟨asymPolyCopula, asymPolyCopula.swap, ?_, ?_⟩
  · rw [cumExtropy_swap]
  · intro hle
    let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let v : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hpt := hle u v
    simp only [swap_apply, asymPolyCopula_apply, u, v] at hpt
    norm_num at hpt

/-- **Example 3.3 (Strict-inequality failure of general converse)**: there exist copulas `C₁, C₂`
with `cumExtropy C₁ < cumExtropy C₂` yet `¬ C₁ ≤ C₂`. -/
theorem exists_cumExtropy_lt_and_not_le :
    ∃ C₁ C₂ : Copula, cumExtropy C₁ < cumExtropy C₂ ∧ ¬ C₁ ≤ C₂ := by
  let hθ : (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨asymPolyCopula, ProbabilityTheory.Copula.fgm (1 / 4) hθ, ?_, ?_⟩
  · have hasym : cumExtropy asymPolyCopula = 359 / 12600 := by
      rw [cumExtropy_def]
      simp_rw [asymPolyCopula_apply]
      rw [integral_prod_unitInterval_eq_iterated
        (F := fun z : ℝ × ℝ ↦ (z.1 * z.2 * (1 + (1 / 2) * (1 - z.1) ^ 2 * (1 - z.2))) ^ 2)
        (by fun_prop)]
      have hinner : ∀ x : ℝ,
          (∫ y in (0 : ℝ)..1, (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
          0 + 0 * x +
            (1 / 3 + (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2 +
            0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := fun x ↦ by
        let a : ℝ := (1 / 2 : ℝ) * (1 - x) ^ 2
        have hfun : (fun y : ℝ ↦ (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
            fun y ↦ 0 + 0 * y + (x ^ 2 * (1 + a) ^ 2) * y ^ 2 +
              (-2 * x ^ 2 * a * (1 + a)) * y ^ 3 + (x ^ 2 * a ^ 2) * y ^ 4 +
              0 * y ^ 5 + 0 * y ^ 6 := by
          ext y; dsimp only [a]; ring
        rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
      have hexp : ∀ x : ℝ,
          (0 + 0 * x +
            (1 / 3 + (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2 +
            0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) =
          0 + 0 * x + (17 / 40 : ℝ) * x ^ 2 + (-1 / 5 : ℝ) * x ^ 3 +
            (2 / 15 : ℝ) * x ^ 4 + (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := fun x ↦ by ring
      simp_rw [hinner, hexp, integral_poly6_zero_one]; norm_num
    rw [hasym, cumExtropy_fgm]; norm_num
  · intro hle
    let u : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    let v : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    have hpt := hle u v
    simp only [asymPolyCopula_apply, fgm_apply, u, v] at hpt
    norm_num at hpt

/-- **Example 3.3 correction**: the paper's pair `C₁ = indep` and `C₂ = fgm 1` satisfies
`C₁ ≤ C₂` and `cumExtropy C₁ = 1 / 36 < 227 / 7200 = cumExtropy C₂` (both differing from the
printed `1 / 16` and `0.0312499`), so it obeys Proposition 3.3 rather than refuting its converse. -/
theorem example3_3_indep_lt_fgm_one :
    let h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    let C₁ : Copula := ProbabilityTheory.Copula.indep
    let C₂ : Copula := ProbabilityTheory.Copula.fgm 1 h1
    C₁ ≤ C₂ ∧ cumExtropy C₁ = 1 / 36 ∧ cumExtropy C₂ = 227 / 7200 ∧
      cumExtropy C₁ < cumExtropy C₂ ∧ cumExtropy C₁ ≠ 1 / 16 ∧
      cumExtropy C₂ ≠ 312499 / 10000000 := by
  dsimp only
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨indep_le_fgm (by norm_num), cumExtropy_indep, ?_, ?_, ?_, ?_⟩
  · rw [cumExtropy_fgm 1 h1]; norm_num
  · rw [cumExtropy_indep, cumExtropy_fgm 1 h1]; norm_num
  · rw [cumExtropy_indep]; norm_num
  · rw [cumExtropy_fgm 1 h1]; norm_num

/-- **Proposition 3.4 (`\label{pro3.4}`, strict form)**: within any concordance-ordered family
`ℱ`, `cumExtropy C₁ < cumExtropy C₂` implies `C₁ ≤ C₂`. -/
theorem le_of_cumExtropy_lt_of_isConcordanceOrdered {ℱ : Set Copula} (hℱ : IsConcordanceOrdered ℱ)
    {C₁ C₂ : Copula} (hC₁ : C₁ ∈ ℱ) (hC₂ : C₂ ∈ ℱ) (hlt : cumExtropy C₁ < cumExtropy C₂) :
    C₁ ≤ C₂ := by
  rcases isConcordanceOrdered_iff.mp hℱ hC₁ hC₂ with h12 | h21
  · exact h12
  · exact absurd (cumExtropy_mono h21) (not_le.mpr hlt)

/-- **Proposition 3.4 (`\label{pro3.4}`, equivalence form)**: within any concordance-ordered
family `ℱ`, concordance ordering is characterized by cumulative copula extropy:
`C₁ ≤ C₂ ↔ cumExtropy C₁ ≤ cumExtropy C₂`. -/
theorem le_iff_cumExtropy_le_of_isConcordanceOrdered {ℱ : Set Copula} (hℱ : IsConcordanceOrdered ℱ)
    {C₁ C₂ : Copula} (hC₁ : C₁ ∈ ℱ) (hC₂ : C₂ ∈ ℱ) :
    C₁ ≤ C₂ ↔ cumExtropy C₁ ≤ cumExtropy C₂ := by
  refine ⟨cumExtropy_mono, fun hle ↦ ?_⟩
  rcases isConcordanceOrdered_iff.mp hℱ hC₁ hC₂ with h12 | h21
  · exact h12
  · rcases eq_or_lt_of_le h21 with rfl | hlt
    · exact le_rfl
    · exact absurd (cumExtropy_lt_of_lt hlt) (not_lt.mpr hle)

end Copula

end Papers.arxiv_2311_08061

end

end
