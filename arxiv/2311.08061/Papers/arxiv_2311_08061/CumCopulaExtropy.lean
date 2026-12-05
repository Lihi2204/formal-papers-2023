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

public import Papers.arxiv_2311_08061.CopulaExtropy
public import Papers.arxiv_2311_08061.ExtropyDefs
public import Papers.arxiv_2311_08061.SingularFamilies

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cumulative Copula Extropy: Closed Forms and Monotone Transformation Laws

This module formalizes Part I of Section 3 of Saha and Kayal (`arXiv:2311.08061v1`) (with
sections, dual extropy, and concordance orderings formalized in
[CumCopulaSections.lean](CumCopulaSections.lean)), covering:
1. Dimensional sign parity and independent-copula evaluation of multivariate cumulative copula
   extropy (`MultivariateCopula.cumExtropy`).
2. Exact closed-form evaluations of `Copula.cumExtropy` for the independence, extended FGM, FGM,
   iterated FGM, Marshall--Olkin, and Cuadras--Augé copulas, parameter monotonicity and
   non-monotonicity, and refutations of printed Table 2 entries.
3. Monotone and antitone coordinate transformation laws (`\label{th3.1}`) for `cumCopulaExtropy`
   and `cumCopulaExtropyFun` in all four regimes, together with explicit counterexamples to the
   swapped mixed-monotone integrals.

## Main declarations

* `Papers.«arxiv-2311.08061».MultivariateCopula.cumExtropy_even_nonneg`,
  `Papers.«arxiv-2311.08061».MultivariateCopula.cumExtropy_odd_nonpos`,
  `Papers.«arxiv-2311.08061».MultivariateCopula.cumExtropy_indep`: dimensional parity and
  product-copula formula for multivariate cumulative copula extropy.
* `Papers.«arxiv-2311.08061».Copula.cumExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_extendedFgm`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_fgm`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_iteratedFgm`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_marshallOlkin`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_cuadrasAuge`: Table 2 closed-form cumulative
  copula extropies and parameter monotonicity / non-monotonicity results.
* `Papers.«arxiv-2311.08061».cumCopulaExtropy_map_prodMap_of_strictMono`,
  `Papers.«arxiv-2311.08061».cumCopulaExtropy_map_prodMap_of_strictAnti`,
  `Papers.«arxiv-2311.08061».cumCopulaExtropy_map_prodMap_of_strictAnti_strictMono`,
  `Papers.«arxiv-2311.08061».cumCopulaExtropy_map_prodMap_of_strictMono_strictAnti`: Theorem 3.1
  transformation identities and mixed-monotone counterexamples.

## Source correspondence

* `\label{de3.1}`, `\label{eq3.1}`, and the multivariate remark in Section 3 of
  `paper-ss-modified.tex`:
  `MultivariateCopula.cumExtropy_even_nonneg`, `MultivariateCopula.cumExtropy_odd_nonpos`,
  `MultivariateCopula.cumExtropy_indep`.
* `\label{tb1}` (Table 2): `Copula.cumExtropy_indep`, `Copula.cumExtropy_extendedFgm`,
  `Copula.cumExtropy_fgm`, `Copula.cumExtropy_iteratedFgm`, `Copula.cumExtropy_marshallOlkin`,
  `Copula.cumExtropy_cuadrasAuge`.
* `\label{th3.1}`: `cumCopulaExtropy_map_prodMap_of_strictMono`,
  `cumCopulaExtropy_map_prodMap_of_strictAnti`,
  `cumCopulaExtropy_map_prodMap_of_strictAnti_strictMono`,
  `cumCopulaExtropy_map_prodMap_of_strictMono_strictAnti`, and `cumCopulaExtropyFun_comp_*`.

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

/-! ### 2. Multivariate Cumulative Copula Extropy (`\label{de3.1}`) -/

namespace MultivariateCopula

/-- In even dimension `2 * m`, `MultivariateCopula.cumExtropy` is non-negative. -/
theorem cumExtropy_even_nonneg (m : ℕ) (C : MultivariateCopula (2 * m)) :
    0 ≤ cumExtropy C := by
  rw [cumExtropy_def, pow_mul, neg_one_half_sq]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- In odd dimension `2 * m + 1`, `MultivariateCopula.cumExtropy` is non-positive. -/
theorem cumExtropy_odd_nonpos (m : ℕ) (C : MultivariateCopula (2 * m + 1)) :
    cumExtropy C ≤ 0 := by
  have hpow : (-1 / 2 : ℝ) ^ (2 * m + 1) ≤ 0 := by
    rw [pow_succ, pow_mul, neg_one_half_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  rw [cumExtropy_def]
  exact mul_nonpos_of_nonpos_of_nonneg hpow (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Closed-form evaluation of `MultivariateCopula.cumExtropy` for the `k`-dimensional product
copula `MultivariateCopula.indep k`: `(-1 / 2)^k * (1 / 3)^k`. -/
theorem cumExtropy_indep (k : ℕ) :
    cumExtropy (ProbabilityTheory.MultivariateCopula.indep k) =
      (-1 / 2 : ℝ) ^ k * (1 / 3 : ℝ) ^ k := by
  rw [cumExtropy_def]
  congr 1
  have hfun : (fun u : Fin k → unitInterval ↦
      (ProbabilityTheory.MultivariateCopula.indep k u) ^ 2) =
      fun u ↦ ∏ i : Fin k, (u i : ℝ) ^ 2 := by
    ext u
    rw [ProbabilityTheory.MultivariateCopula.indep_apply, Finset.prod_pow]
  rw [hfun, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin k) (x : unitInterval) ↦ (x : ℝ) ^ 2)]
  have h1 : (∫ x : unitInterval, (x : ℝ) ^ 2) = 1 / 3 := by
    rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2), integral_pow]
    norm_num
  simp [h1]

end MultivariateCopula

/-! ### 3. Closed-Form Cumulative Copula Extropies (Table 2) and Non-Monotonicity -/

namespace Copula

/-- **Closed-form CCEx of the independence copula** (`= 1 / 36`). -/
@[simp] theorem cumExtropy_indep : cumExtropy ProbabilityTheory.Copula.indep = 1 / 36 := by
  rw [cumExtropy_def]
  have hfun : (fun p : unitInterval × unitInterval ↦
      (ProbabilityTheory.Copula.indep p.1 p.2) ^ 2) =
      fun p ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by
    ext p; simp only [indep_apply]; ring
  rw [hfun, integral_prod_unitInterval_mul (fun u : unitInterval ↦ (u : ℝ) ^ 2)
    (fun v : unitInterval ↦ (v : ℝ) ^ 2)]
  have h1 : (∫ u : unitInterval, (u : ℝ) ^ 2) = 1 / 3 := by
    rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2), integral_pow]; norm_num
  rw [h1]; norm_num

/-- Refutation of Table 2's printed `1 / 16` value for the independence copula. -/
theorem cumExtropy_indep_ne_one_sixteenth :
    cumExtropy ProbabilityTheory.Copula.indep ≠ 1 / 16 := by
  rw [cumExtropy_indep]; norm_num

end Copula

/-- Measure-level evaluation `cumCopulaExtropy Copula.indep.measure = 1 / 36`. -/
theorem cumCopulaExtropy_measure_indep :
    cumCopulaExtropy ProbabilityTheory.Copula.indep.measure = 1 / 36 := by
  rw [cumCopulaExtropy_def, ProbabilityTheory.Copula.indep.sklarCopula_measure,
    Copula.cumExtropy_indep]

/-- Refutation of Table 2's `1 / 16` value on the canonical independent law on `(0, 1)^2`. -/
theorem cumCopulaExtropy_measure_indep_ne_one_sixteenth :
    cumCopulaExtropy ProbabilityTheory.Copula.indep.measure ≠ 1 / 16 := by
  rw [cumCopulaExtropy_measure_indep]; norm_num

namespace Copula

/-- **Closed-form CCEx of the extended FGM copula** `Copula.extendedFgm p θ hp hθ` for `1 ≤ p`
and `θ ∈ [-1, 1]`. -/
theorem cumExtropy_extendedFgm (p θ : ℝ) (hp : 1 ≤ p) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    cumExtropy (extendedFgm p θ hp hθ) =
      1 / 36 + 2 * θ / ((p + 1) ^ 2 * (p + 2) ^ 2 * (p + 3) ^ 2) +
        θ ^ 2 / (4 * (p + 1) ^ 2 * (2 * p + 1) ^ 2 * (2 * p + 3) ^ 2) := by
  have hp_pos : 0 < p := by linarith
  let f₀ : unitInterval → ℝ := fun u ↦ (u : ℝ) ^ 2
  let f₁ : unitInterval → ℝ := fun u ↦ (u : ℝ) ^ 2 * (1 - (u : ℝ)) ^ p
  let f₂ : unitInterval → ℝ := fun u ↦ (u : ℝ) ^ 2 * (1 - (u : ℝ)) ^ (2 * p)
  have hf₀ : Continuous f₀ := by dsimp [f₀]; fun_prop
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]
    exact (continuous_subtype_val.pow 2).mul
      ((continuous_const.sub continuous_subtype_val).rpow_const fun _ ↦ Or.inr hp_pos.le)
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]
    exact (continuous_subtype_val.pow 2).mul
      ((continuous_const.sub continuous_subtype_val).rpow_const fun _ ↦ Or.inr (by linarith))
  have hi₀ : (∫ u : unitInterval, f₀ u) = 1 / 3 := by
    rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2), integral_pow]; norm_num
  have hi₁ : (∫ u : unitInterval, f₁ u) = 2 / ((p + 1) * (p + 2) * (p + 3)) := by
    rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ p)]
    exact integral_sq_mul_one_sub_rpow_zero_one hp_pos.le
  have hi₂ : (∫ u : unitInterval, f₂ u) = 1 / ((p + 1) * (2 * p + 1) * (2 * p + 3)) := by
    rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ (2 * p)),
      integral_sq_mul_one_sub_rpow_zero_one (by linarith)]
    have h2p2 : 2 * p + 2 = 2 * (p + 1) := by ring
    rw [h2p2]; field_simp
  have hsq : (fun q : unitInterval × unitInterval ↦ (extendedFgm p θ hp hθ q.1 q.2) ^ 2) =
      fun q ↦ (f₀ q.1 * f₀ q.2 + (2 * θ) * (f₁ q.1 * f₁ q.2)) + θ ^ 2 * (f₂ q.1 * f₂ q.2) := by
    ext q
    simp only [extendedFgm_apply, f₀, f₁, f₂]
    have hru : ((1 - (q.1 : ℝ)) ^ p) ^ 2 = (1 - (q.1 : ℝ)) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (unitInterval.one_sub_nonneg q.1)]
      norm_num; rw [mul_comm]
    have hrv : ((1 - (q.2 : ℝ)) ^ p) ^ 2 = (1 - (q.2 : ℝ)) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (unitInterval.one_sub_nonneg q.2)]
      norm_num; rw [mul_comm]
    calc
      ((q.1 : ℝ) * q.2 * (1 + θ * (1 - (q.1 : ℝ)) ^ p * (1 - (q.2 : ℝ)) ^ p)) ^ 2
          = (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 +
              (2 * θ) * ((q.1 : ℝ) ^ 2 * (1 - (q.1 : ℝ)) ^ p *
                ((q.2 : ℝ) ^ 2 * (1 - (q.2 : ℝ)) ^ p)) +
              θ ^ 2 * ((q.1 : ℝ) ^ 2 * ((1 - (q.1 : ℝ)) ^ p) ^ 2 *
                ((q.2 : ℝ) ^ 2 * ((1 - (q.2 : ℝ)) ^ p) ^ 2)) := by ring
      _ = (f₀ q.1 * f₀ q.2 + (2 * θ) * (f₁ q.1 * f₁ q.2)) + θ ^ 2 * (f₂ q.1 * f₂ q.2) := by
          rw [hru, hrv]
  have hint₀ : Integrable (fun q : unitInterval × unitInterval ↦ f₀ q.1 * f₀ q.2) volume :=
    integrable_of_continuous_compact ((hf₀.comp continuous_fst).mul (hf₀.comp continuous_snd))
  have hint₁ :
      Integrable (fun q : unitInterval × unitInterval ↦ (2 * θ) * (f₁ q.1 * f₁ q.2)) volume :=
    (integrable_of_continuous_compact
      ((hf₁.comp continuous_fst).mul (hf₁.comp continuous_snd))).const_mul (2 * θ)
  have hint₀₁ : Integrable
      (fun q : unitInterval × unitInterval ↦ f₀ q.1 * f₀ q.2 + (2 * θ) * (f₁ q.1 * f₁ q.2))
      volume :=
    hint₀.add hint₁
  have hint₂ :
      Integrable (fun q : unitInterval × unitInterval ↦ θ ^ 2 * (f₂ q.1 * f₂ q.2)) volume :=
    (integrable_of_continuous_compact
      ((hf₂.comp continuous_fst).mul (hf₂.comp continuous_snd))).const_mul (θ ^ 2)
  rw [cumExtropy_def, hsq, integral_add hint₀₁ hint₂, integral_add hint₀ hint₁,
    integral_const_mul, integral_const_mul, integral_prod_unitInterval_mul f₀ f₀,
    integral_prod_unitInterval_mul f₁ f₁, integral_prod_unitInterval_mul f₂ f₂,
    hi₀, hi₁, hi₂]
  field_simp; ring

/-- Refutation of Table 2's printed extended FGM formula at `(p, θ) = (1, 1)`. -/
theorem cumExtropy_extendedFgm_one_one_ne_printed :
    cumExtropy (extendedFgm 1 1 le_rfl (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)) ≠
      1 / 36 + (1 : ℝ) / (2 * (1 + 2) ^ 2 * (1 + 3) ^ 2) +
        ((1 : ℝ) ^ 2 / 4) *
          ((1 : ℝ) ^ 2 / ((2 * 1 + 1) * (1 + 1) ^ 2) +
            2 * (2 * (1 : ℝ) ^ 2 + 6 * 1 + 1) / ((1 + 1) * (2 * 1 + 1) * (2 * 1 + 3) ^ 2)) := by
  rw [cumExtropy_extendedFgm]; norm_num

/-- **Closed-form CCEx of the FGM copula** `ProbabilityTheory.Copula.fgm θ hθ` (`p = 1`). -/
theorem cumExtropy_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    cumExtropy (ProbabilityTheory.Copula.fgm θ hθ) =
      (1 / 4 : ℝ) * (1 / 9 + θ / 72 + θ ^ 2 / 900) := by
  rw [← extendedFgm_one θ le_rfl hθ, cumExtropy_extendedFgm]; norm_num; ring

/-- `Copula.cumExtropy` is monotone along the FGM family `θ ∈ [-1, 1]`. -/
theorem monotone_cumExtropy_fgm :
    Monotone
      (fun θ : Set.Icc (-1 : ℝ) 1 ↦ cumExtropy (ProbabilityTheory.Copula.fgm θ.1 θ.2)) := by
  intro θ₁ θ₂ h12
  simp only [cumExtropy_fgm]
  have h1 : -1 ≤ θ₁.1 := θ₁.2.1
  have h2 : -1 ≤ θ₂.1 := θ₂.2.1
  have hdiff : (1 / 4 : ℝ) * (1 / 9 + θ₂.1 / 72 + θ₂.1 ^ 2 / 900) -
      (1 / 4 : ℝ) * (1 / 9 + θ₁.1 / 72 + θ₁.1 ^ 2 / 900) =
      (θ₂.1 - θ₁.1) * (25 + 2 * (θ₁.1 + θ₂.1)) / 7200 := by ring
  have hpos : 0 ≤ (θ₂.1 - θ₁.1) * (25 + 2 * (θ₁.1 + θ₂.1)) / 7200 := by
    refine div_nonneg (mul_nonneg (sub_nonneg.mpr h12) (by linarith)) (by norm_num)
  linarith

/-- `Copula.cumExtropy` is not antitone along the FGM family `θ ∈ [-1, 1]`. -/
theorem not_antitone_cumExtropy_fgm :
    ¬ Antitone
      (fun θ : Set.Icc (-1 : ℝ) 1 ↦ cumExtropy (ProbabilityTheory.Copula.fgm θ.1 θ.2)) := by
  intro hanti
  have hle := @hanti ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1)
  simp only [cumExtropy_fgm] at hle; norm_num at hle

/-- `Copula.cumExtropy` is not monotone in the shape parameter `p ∈ [1, ∞)` of the extended FGM
family at `θ = 1`. -/
theorem not_monotone_cumExtropy_extendedFgm_left :
    ¬ Monotone
      (fun p : Set.Ici (1 : ℝ) ↦
        cumExtropy (extendedFgm p.1 1 p.2 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩))) := by
  intro hmono
  let p₁ : Set.Ici (1 : ℝ) := ⟨1, Set.mem_Ici.mpr le_rfl⟩
  let p₂ : Set.Ici (1 : ℝ) := ⟨2, Set.mem_Ici.mpr (by norm_num)⟩
  have hle :
      cumExtropy
          (extendedFgm p₁.1 1 (Set.mem_Ici.mp p₁.2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)) ≤
        cumExtropy
          (extendedFgm p₂.1 1 (Set.mem_Ici.mp p₂.2)
            (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)) :=
    hmono (Subtype.coe_le_coe.mp (by norm_num : (p₁ : ℝ) ≤ p₂))
  rw [cumExtropy_extendedFgm, cumExtropy_extendedFgm] at hle
  dsimp only [p₁, p₂] at hle
  norm_num at hle

/-- **Closed-form CCEx of the iterated FGM copula** `Copula.iteratedFgm α β hα hβ hαβ`. -/
theorem cumExtropy_iteratedFgm (α β : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hαβ : 0 ≤ 1 + α + β) :
    cumExtropy (iteratedFgm α β hα hβ hαβ) =
      (1 / 4 : ℝ) *
        (1 / 9 + α / 72 + β / 200 + α ^ 2 / 900 + α * β / 1800 + β ^ 2 / 11025) := by
  rw [cumExtropy_def]
  simp_rw [iteratedFgm_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (F := fun z : ℝ × ℝ ↦
      (z.1 * z.2 * (1 + α * (1 - z.1) * (1 - z.2) + β * z.1 * z.2 * (1 - z.1) * (1 - z.2))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        (x * y * (1 + α * (1 - x) * (1 - y) + β * x * y * (1 - x) * (1 - y))) ^ 2) =
      0 + 0 * x +
        (1 / 3 + α / 6 + α ^ 2 / 30) * x ^ 2 +
        (-α / 6 + β / 10 - α ^ 2 / 15 + α * β / 30) * x ^ 3 +
        (-β / 10 + α ^ 2 / 30 - α * β / 15 + β ^ 2 / 105) * x ^ 4 +
        (α * β / 30 - 2 * β ^ 2 / 105) * x ^ 5 +
        (β ^ 2 / 105) * x ^ 6 := fun x ↦ by
    let a : ℝ := α * (1 - x)
    let b : ℝ := β * x * (1 - x)
    have hfun : (fun y : ℝ ↦
        (x * y * (1 + α * (1 - x) * (1 - y) + β * x * y * (1 - x) * (1 - y))) ^ 2) =
        fun y ↦ 0 + 0 * y + (x ^ 2 * (1 + a) ^ 2) * y ^ 2 +
          (x ^ 2 * (2 * (1 + a) * (b - a))) * y ^ 3 +
          (x ^ 2 * ((b - a) ^ 2 - 2 * (1 + a) * b)) * y ^ 4 +
          (x ^ 2 * (-2 * (b - a) * b)) * y ^ 5 +
          (x ^ 2 * b ^ 2) * y ^ 6 := by
      ext y; dsimp only [a, b]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a, b]; ring
  simp_rw [hinner, integral_poly6_zero_one]; ring

/-- Refutation of Table 2's printed `241 α β / 1800` coefficient in the iterated FGM formula at
`(α, β) = (1, 1)`. -/
theorem cumExtropy_iteratedFgm_one_one_ne_printed :
    cumExtropy (iteratedFgm 1 1 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)) ≠
      (1 / 4 : ℝ) *
        (1 / 9 + 1 / 72 + 1 / 200 + 1 ^ 2 / 900 + 241 * 1 * 1 / 1800 + 1 ^ 2 / 11025) := by
  rw [cumExtropy_iteratedFgm]; norm_num

end Copula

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

private lemma marshallOlkin_sq_inner_integral {α β u : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (∫ v in (0 : ℝ)..1, (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) =
      u ^ 2 / (3 - 2 * β) +
        (1 / 3 - 1 / (3 - 2 * β)) * u ^ (2 - 2 * α + 3 * α / β) := by
  let c : ℝ := u ^ (α / β)
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hu0.le _
  have hc_le_one : c ≤ 1 := Real.rpow_le_one hu0.le hu1 (div_nonneg hα.1 hβ.le)
  have h2_2b : 0 ≤ 2 - 2 * β := by linarith
  have hi_left :
      IntervalIntegrable
        (fun v : ℝ ↦ (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) volume 0 c := by
    refine (((continuous_const (y := u ^ (1 - α))).mul continuous_id).pow
      2).continuousOn.intervalIntegrable_of_Icc hc_nonneg |>.congr fun v hv ↦ ?_
    rw [Set.uIoc_of_le hc_nonneg] at hv
    dsimp only [Pi.pow_apply, Pi.mul_apply, id_eq]
    rw [marshallOlkin_branch_le hβ hu0 hv.1.le hv.2]
  have hi_right :
      IntervalIntegrable
        (fun v : ℝ ↦ (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) volume c 1 := by
    refine ((ContinuousOn.pow ((continuousOn_const (c := u)).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hβ1)))
      2).intervalIntegrable_of_Icc hc_le_one).congr fun v hv ↦ ?_
    rw [Set.uIoc_of_le hc_le_one] at hv
    dsimp only [Pi.pow_apply, Pi.mul_apply, id_eq]
    rw [marshallOlkin_branch_ge hβ hu0 (hc_nonneg.trans hv.1.le) hv.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have hleft_val :
      (∫ v in (0 : ℝ)..c, (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) =
        (1 / 3 : ℝ) * u ^ (2 - 2 * α + 3 * α / β) := by
    have hcongr :
        (∫ v in (0 : ℝ)..c, (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) =
          ∫ v in (0 : ℝ)..c, (u ^ (1 - α)) ^ 2 * v ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hc_nonneg] at hv
      rw [marshallOlkin_branch_le hβ hu0 hv.1 hv.2]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    dsimp [c]
    rw [← Real.rpow_natCast (u ^ (1 - α)) 2, ← Real.rpow_mul hu0.le,
      ← Real.rpow_natCast (u ^ (α / β)) 3, ← Real.rpow_mul hu0.le,
      ← mul_div_assoc, ← Real.rpow_add hu0]
    have hexp : (1 - α) * (2 : ℕ) + (α / β) * (3 : ℕ) = 2 - 2 * α + 3 * α / β := by
      push_cast; ring
    rw [hexp]; ring
  have hright_val :
      (∫ v in c..1, (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) =
        u ^ 2 / (3 - 2 * β) - (1 / (3 - 2 * β)) * u ^ (2 - 2 * α + 3 * α / β) := by
    have hcongr :
        (∫ v in c..1, (min (u ^ (1 - α) * v) (u * v ^ (1 - β))) ^ 2) =
          ∫ v in c..1, u ^ 2 * v ^ (2 - 2 * β) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hc_le_one] at hv
      have hv_nn : 0 ≤ v := hc_nonneg.trans hv.1
      rw [marshallOlkin_branch_ge hβ hu0 hv_nn hv.1, mul_pow,
        ← Real.rpow_natCast (v ^ (1 - β)) 2, ← Real.rpow_mul hv_nn]
      have hexp : (1 - β) * (2 : ℕ) = 2 - 2 * β := by push_cast; ring
      rw [hexp]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_nonneg_exp h2_2b]
    have h2b1 : 2 - 2 * β + 1 = 3 - 2 * β := by ring
    rw [h2b1, Real.one_rpow]
    have hpow_u : u ^ 2 * c ^ (3 - 2 * β) = u ^ (2 - 2 * α + 3 * α / β) := by
      dsimp [c]
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      congr 1; field_simp; ring
    calc
      u ^ 2 * ((1 - c ^ (3 - 2 * β)) / (3 - 2 * β))
          = (u ^ 2 - u ^ 2 * c ^ (3 - 2 * β)) / (3 - 2 * β) := by ring
      _ = u ^ 2 / (3 - 2 * β) - (1 / (3 - 2 * β)) * u ^ (2 - 2 * α + 3 * α / β) := by
          rw [hpow_u]; ring
  rw [hleft_val, hright_val]; ring

namespace Copula

/-- **Closed-form CCEx of the Marshall–Olkin copula** `Copula.marshallOlkin α β hα hβ` for
`α, β ∈ [0, 1]`. -/
theorem cumExtropy_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    cumExtropy (marshallOlkin α β hα hβ) =
      if α = 0 ∧ β = 0 then 1 / 36
      else (α + β) / (12 * (3 * α + 3 * β - 2 * α * β)) := by
  by_cases h00 : α = 0 ∧ β = 0
  · simp [h00, marshallOlkin_zero_zero, cumExtropy_indep]
  · simp only [h00, ↓reduceIte]
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · have hα_ne : α ≠ 0 := fun h ↦ h00 ⟨h, rfl⟩
      have h_ind : marshallOlkin α 0 hα hβ = ProbabilityTheory.Copula.indep := by
        ext u v
        rw [marshallOlkin_eq_min, indep_apply, sub_zero, Real.rpow_one]
        refine min_eq_right (mul_le_mul_of_nonneg_right ?_ (unitInterval.nonneg v))
        calc
          (u : ℝ) = (u : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (u : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg u) (unitInterval.le_one u)
              (sub_nonneg.mpr hα.2) (sub_le_self 1 hα.1)
      rw [h_ind, cumExtropy_indep]; field_simp; ring
    · have h3_2b : 0 < 3 - 2 * β := by linarith [hβ.2]
      have hq_pos : 0 < 2 - 2 * α + 3 * α / β := by
        have hdiv : α ≤ α / β := (le_div_iff₀ hβ_pos).mpr (mul_le_of_le_one_right hα.1 hβ.2)
        rw [mul_div_assoc]; linarith [hα.1, hα.2]
      have hden_pos : 0 < 3 * α + 3 * β - 2 * α * β := by
        have hmul : α * β ≤ α := mul_le_of_le_one_right hα.1 hβ.2
        linarith [hα.1]
      have hp_cont : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      have hcont_sq : Continuous
          (fun z : ℝ × ℝ ↦ (marshallOlkin α β hα hβ (Set.projIcc 0 1 zero_le_one z.1)
            (Set.projIcc 0 1 zero_le_one z.2)) ^ 2) :=
        ((marshallOlkin α β hα hβ).continuous_uncurry.comp (hp_cont.prodMap hp_cont)).pow 2
      have hrew : (∫ p : unitInterval × unitInterval, (marshallOlkin α β hα hβ p.1 p.2) ^ 2) =
          ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2 := by
        have h1 : (∫ p : unitInterval × unitInterval, (marshallOlkin α β hα hβ p.1 p.2) ^ 2) =
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              (marshallOlkin α β hα hβ (Set.projIcc 0 1 zero_le_one x)
                (Set.projIcc 0 1 zero_le_one y)) ^ 2 := by
          simpa [Set.projIcc_val] using integral_prod_unitInterval_eq_iterated hcont_sq
        rw [h1]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hy
        rw [marshallOlkin_eq_min, Set.coe_projIcc, Set.coe_projIcc,
          min_eq_right hx.2, max_eq_right hx.1, min_eq_right hy.2, max_eq_right hy.1]
      rw [cumExtropy_def, hrew]
      have houter_congr :
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2) =
          ∫ x in (0 : ℝ)..1,
            (x ^ 2 / (3 - 2 * β) +
              (1 / 3 - 1 / (3 - 2 * β)) * x ^ (2 - 2 * α + 3 * α / β)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
        refine hae.mono fun x hx0 hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact marshallOlkin_sq_inner_integral hα hβ_pos hβ.2 hx.1 hx.2
      have hi_sq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / (3 - 2 * β)) volume 0 1 :=
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / (3 - 2 * β)).intervalIntegrable 0 1)
      have hi_rp : IntervalIntegrable
          (fun x : ℝ ↦ (1 / 3 - 1 / (3 - 2 * β)) * x ^ (2 - 2 * α + 3 * α / β)) volume 0 1 :=
        (((continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).intervalIntegrable 0 1).const_mul _)
      rw [houter_congr, intervalIntegral.integral_add hi_sq hi_rp,
        intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const_mul,
        integral_rpow_nonneg_exp hq_pos.le, Real.one_rpow,
        Real.zero_rpow (by linarith : 2 - 2 * α + 3 * α / β + 1 ≠ 0)]
      have hq1 : 2 - 2 * α + 3 * α / β + 1 = (3 * α + 3 * β - 2 * α * β) / β := by
        field_simp; ring
      have hden_ne1 : 3 * (α + β) - 2 * β * α ≠ 0 := by linarith
      have hden_ne2 : 3 * α + 3 * β - 2 * α * β ≠ 0 := hden_pos.ne'
      have h3_2b_ne : 3 - 2 * β ≠ 0 := h3_2b.ne'
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      rw [hq1]; norm_num; field_simp; ring

/-- **Closed-form CCEx of the Cuadras–Augé copula** `Copula.cuadrasAuge α hα`
(`= 1 / (12 * (3 - α))`). -/
theorem cumExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cumExtropy (cuadrasAuge α hα) = 1 / (12 * (3 - α)) := by
  rw [cuadrasAuge_def, cumExtropy_marshallOlkin]
  split_ifs with h0
  · rcases h0 with ⟨rfl, _⟩; norm_num
  · have hα0 : α ≠ 0 := fun h ↦ h0 ⟨h, h⟩
    have h3a : 3 - α ≠ 0 := by linarith [hα.2]
    have hden2 : (1 + 1) * 3 - α * 2 ≠ 0 := by linarith [hα.2]
    field_simp; ring

/-- Refutation of Table 2's printed negative Marshall--Olkin `CCEx` expressions
`-1 / (6 * (3 - 2 * α))` and `-1 / (6 * (3 - 2 * β))` for all `α, β ∈ [0, 1]`. -/
theorem cumExtropy_marshallOlkin_ne_printed (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    cumExtropy (marshallOlkin α β hα hβ) ≠ -1 / (6 * (3 - 2 * α)) ∧
      cumExtropy (marshallOlkin α β hα hβ) ≠ -1 / (6 * (3 - 2 * β)) := by
  have hnn := cumExtropy_nonneg (marshallOlkin α β hα hβ)
  have ha : -1 / (6 * (3 - 2 * α)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by linarith [hα.2])
  have hb : -1 / (6 * (3 - 2 * β)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by linarith [hβ.2])
  exact ⟨ne_of_gt (lt_of_lt_of_le ha hnn), ne_of_gt (lt_of_lt_of_le hb hnn)⟩

end Copula

/-! ### 4. Monotone Transformation Laws (`\label{th3.1}`) and Mixed-Branch Counterexamples -/

namespace Copula

/-- **CCEx under first-coordinate reflection** `flipFst C`:
`cumExtropy (flipFst C) = (1 / 4) * ∫ (v - C(u, v))^2 du dv`. -/
theorem cumExtropy_flipFst (C : Copula) :
    cumExtropy (flipFst C) =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - C p.1 p.2) ^ 2 := by
  rw [cumExtropy_def]
  congr 1
  have h := integral_prod_unitInterval_prodMap unitInterval.symmMeasurableEquiv.measurableEmbedding
    MeasurableEmbedding.id unitInterval.measurePreserving_symm (MeasurePreserving.id volume)
    (fun p : unitInterval × unitInterval ↦ ((p.2 : ℝ) - C p.1 p.2) ^ 2)
  simpa only [flipFst_apply, unitInterval.symmMeasurableEquiv_apply, id_eq] using h

/-- **CCEx under second-coordinate reflection** `flipSnd C`:
`cumExtropy (flipSnd C) = (1 / 4) * ∫ (u - C(u, v))^2 du dv`. -/
theorem cumExtropy_flipSnd (C : Copula) :
    cumExtropy (flipSnd C) =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - C p.1 p.2) ^ 2 := by
  rw [cumExtropy_def]
  congr 1
  have h := integral_prod_unitInterval_prodMap MeasurableEmbedding.id
    unitInterval.symmMeasurableEquiv.measurableEmbedding (MeasurePreserving.id volume)
    unitInterval.measurePreserving_symm
    (fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ) - C p.1 p.2) ^ 2)
  simpa only [flipSnd_apply, unitInterval.symmMeasurableEquiv_apply, id_eq] using h

end Copula

private lemma cumCopulaExtropyFun_comp_eq_of_map_prodMap_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ_inj : Function.Injective φ)
    (hψ : Measurable ψ) (hψ_inj : Function.Injective ψ)
    (val : ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      [NullSingletonClass π.fst] [NullSingletonClass π.snd], ℝ)
    (heq : ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      [NullSingletonClass π.fst] [NullSingletonClass π.snd],
      @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ hφ_inj hψ)
        (nullSingletonClass_snd_map_prodMap π hφ hψ hψ_inj) = val π) :
    @cumCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ hφ_inj)
      (nullSingletonClass_map_comp_of_injective hY hψ hψ_inj) =
    @val (μ.map fun ω ↦ (X ω, Y ω))
      ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
      (nullSingletonClass_fst_map_prodMk hX hY)
      (nullSingletonClass_snd_map_prodMk hX hY) := by
  let π : Measure (ℝ × ℝ) := μ.map fun ω ↦ (X ω, Y ω)
  let _ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  let _ : NullSingletonClass π.fst := nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass π.snd := nullSingletonClass_snd_map_prodMk hX hY
  let _ : NullSingletonClass (μ.map (φ ∘ X)) :=
    nullSingletonClass_map_comp_of_injective hX hφ hφ_inj
  let _ : NullSingletonClass (μ.map (ψ ∘ Y)) :=
    nullSingletonClass_map_comp_of_injective hY hψ hψ_inj
  have hmap : (μ.map fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω)) = π.map (Prod.map φ ψ) :=
    (AEMeasurable.map_map_of_aemeasurable (hφ.prodMap hψ).aemeasurable (hX.prodMk hY)).symm
  have hcongr :
      @cumCopulaExtropy (μ.map fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω))
        ((Measure.isProbabilityMeasure_map_iff
            ((hφ.comp_aemeasurable hX).prodMk (hψ.comp_aemeasurable hY))).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY))
        (nullSingletonClass_snd_map_prodMk (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY)) =
      @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφ hφ_inj hψ)
        (nullSingletonClass_snd_map_prodMap π hφ hψ hψ_inj) := by
    rw [cumCopulaExtropy_def, cumCopulaExtropy_def]
    congr 1; congr 1
  rw [cumCopulaExtropyFun_def, hcongr, heq π]

/-- **Theorem 3.1 (Case 1, `(StrictMono, StrictMono)`)**: `cumCopulaExtropy` is invariant under
strictly increasing coordinate transformations. -/
theorem cumCopulaExtropy_map_prodMap_of_strictMono (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = cumCopulaExtropy π := by
  rw [cumCopulaExtropy_def, cumCopulaExtropy_def, sklarCopula_map_prodMap π hφ hψ]

/-- **Theorem 3.1 (Case 2, `(StrictAnti, StrictAnti)`)**: strictly decreasing coordinate maps
send `cumCopulaExtropy π` to `survCopulaExtropy π`. -/
theorem cumCopulaExtropy_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) = survCopulaExtropy π := by
  rw [cumCopulaExtropy_def, survCopulaExtropy_def, Copula.survExtropy_def,
    sklarCopula_map_prodMap_of_strictAnti π hφ hψ, survivalCopula_def]

/-- **Theorem 3.1 (Case 3, `(StrictAnti, StrictMono)`)**: strictly decreasing first map and
strictly increasing second map yield `(1 / 4) * ∫ (v - C(u, v))^2 du dv`. -/
theorem cumCopulaExtropy_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - sklarCopula π p.1 p.2) ^ 2 := by
  rw [cumCopulaExtropy_def, sklarCopula_map_prodMap_of_strictAnti_strictMono π hφ hψ,
    Copula.cumExtropy_flipFst]

/-- **Theorem 3.1 (Case 4, `(StrictMono, StrictAnti)`)**: strictly increasing first map and
strictly decreasing second map yield `(1 / 4) * ∫ (u - C(u, v))^2 du dv`. -/
theorem cumCopulaExtropy_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - sklarCopula π p.1 p.2) ^ 2 := by
  rw [cumCopulaExtropy_def, sklarCopula_map_prodMap_of_strictMono_strictAnti π hφ hψ,
    Copula.cumExtropy_flipSnd]

/-- Random-variable form of Theorem 3.1 for `(StrictMono, StrictMono)`. -/
theorem cumCopulaExtropyFun_comp_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @cumCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.monotone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.monotone.measurable hψ.injective) =
    cumCopulaExtropyFun X Y μ hX hY := by
  conv_rhs => rw [cumCopulaExtropyFun_def]
  exact cumCopulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.monotone.measurable hφ.injective
    hψ.monotone.measurable hψ.injective (fun π _ _ _ ↦ cumCopulaExtropy π) fun π _ _ _ ↦
      cumCopulaExtropy_map_prodMap_of_strictMono π hφ hψ

/-- Random-variable form of Theorem 3.1 for `(StrictAnti, StrictAnti)`. -/
theorem cumCopulaExtropyFun_comp_of_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @cumCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.antitone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.antitone.measurable hψ.injective) =
    survCopulaExtropyFun X Y μ hX hY := by
  conv_rhs => rw [survCopulaExtropyFun_def]
  exact cumCopulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.antitone.measurable hφ.injective
    hψ.antitone.measurable hψ.injective (fun π _ _ _ ↦ survCopulaExtropy π) fun π _ _ _ ↦
      cumCopulaExtropy_map_prodMap_of_strictAnti π hφ hψ

/-- Random-variable form of Theorem 3.1 for `(StrictAnti, StrictMono)`. -/
theorem cumCopulaExtropyFun_comp_of_strictAnti_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @cumCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.antitone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.monotone.measurable hψ.injective) =
    (1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval,
        ((p.2 : ℝ) -
          @sklarCopula (μ.map fun ω ↦ (X ω, Y ω))
            ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
            (nullSingletonClass_fst_map_prodMk hX hY)
            (nullSingletonClass_snd_map_prodMk hX hY) p.1 p.2) ^ 2 :=
  cumCopulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.antitone.measurable hφ.injective
    hψ.monotone.measurable hψ.injective
    (fun π _ _ _ ↦
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - sklarCopula π p.1 p.2) ^ 2)
    fun π _ _ _ ↦ cumCopulaExtropy_map_prodMap_of_strictAnti_strictMono π hφ hψ

/-- Random-variable form of Theorem 3.1 for `(StrictMono, StrictAnti)`. -/
theorem cumCopulaExtropyFun_comp_of_strictMono_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @cumCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_injective hX hφ.monotone.measurable hφ.injective)
      (nullSingletonClass_map_comp_of_injective hY hψ.antitone.measurable hψ.injective) =
    (1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval,
        ((p.1 : ℝ) -
          @sklarCopula (μ.map fun ω ↦ (X ω, Y ω))
            ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
            (nullSingletonClass_fst_map_prodMk hX hY)
            (nullSingletonClass_snd_map_prodMk hX hY) p.1 p.2) ^ 2 :=
  cumCopulaExtropyFun_comp_eq_of_map_prodMap_eq hX hY hφ.monotone.measurable hφ.injective
    hψ.antitone.measurable hψ.injective
    (fun π _ _ _ ↦
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - sklarCopula π p.1 p.2) ^ 2)
    fun π _ _ _ ↦ cumCopulaExtropy_map_prodMap_of_strictMono_strictAnti π hφ hψ

private lemma integral_snd_sub_asymPolyCopula_sq :
    ((1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - Copula.asymPolyCopula p.1 p.2) ^ 2) =
      899 / 33600 := by
  simp_rw [Copula.asymPolyCopula_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (F := fun z : ℝ × ℝ ↦ (z.2 - z.1 * z.2 * (1 + (1 / 2) * (1 - z.1) ^ 2 * (1 - z.2))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (y - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
      (1 / 3 : ℝ) + (-3 / 4 : ℝ) * x + (71 / 120 : ℝ) * x ^ 2 + (-17 / 60 : ℝ) * x ^ 3 +
        (2 / 15 : ℝ) * x ^ 4 + (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * (1 - x) ^ 2
    have hfun : (fun y : ℝ ↦ (y - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
        fun y ↦ 0 + 0 * y + ((1 - x * (1 + a)) ^ 2) * y ^ 2 +
          (2 * x * a * (1 - x * (1 + a))) * y ^ 3 +
          (x ^ 2 * a ^ 2) * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  simp_rw [hinner, integral_poly6_zero_one]; norm_num

private lemma integral_fst_sub_asymPolyCopula_sq :
    ((1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - Copula.asymPolyCopula p.1 p.2) ^ 2) =
      683 / 25200 := by
  simp_rw [Copula.asymPolyCopula_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (F := fun z : ℝ × ℝ ↦ (z.1 - z.1 * z.2 * (1 + (1 / 2) * (1 - z.1) ^ 2 * (1 - z.2))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
      0 + 0 * x +
        (1 / 3 - (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2 +
        0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * (1 - x) ^ 2
    have hfun : (fun y : ℝ ↦ (x - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
        fun y ↦ (x ^ 2) + (-2 * x ^ 2 * (1 + a)) * y +
          (x ^ 2 * ((1 + a) ^ 2 + 2 * a)) * y ^ 2 +
          (-2 * x ^ 2 * a * (1 + a)) * y ^ 3 +
          (x ^ 2 * a ^ 2) * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have hexp : ∀ x : ℝ,
      (0 + 0 * x +
        (1 / 3 - (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2 +
        0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6) =
      0 + 0 * x + (31 / 120 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 +
        (-1 / 30 : ℝ) * x ^ 4 + (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := fun x ↦ by ring
  simp_rw [hinner, hexp, integral_poly6_zero_one]; norm_num

/-- **Counterexample to Theorem 3.1's `(StrictAnti, StrictMono)` formula**: on
`π = Copula.asymPolyCopula.measure` with `φ(x) = exp(-x)` and `ψ = id`, `cumCopulaExtropy`
of the pushed-forward law equals `899 / 33600` and differs from the printed
`(1 / 4) * ∫ (u - C(u, v))^2 du dv` (`= 683 / 25200`). -/
theorem cumCopulaExtropy_map_exp_neg_id_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let ψ : ℝ → ℝ := id
    (∀ᵐ z ∂π, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      StrictAnti φ ∧ StrictMono ψ ∧ (∀ x : ℝ, 0 < φ x) ∧
      @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective) measurable_id)
        (nullSingletonClass_snd_map_prodMap π
          (Real.continuous_exp.comp continuous_neg).measurable
          measurable_id Function.injective_id) ≠
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - sklarCopula π p.1 p.2) ^ 2 := by
  let C := Copula.asymPolyCopula
  have hstrict : StrictAnti (fun x : ℝ ↦ Real.exp (-x)) :=
    fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  refine ⟨Copula.ae_mem_Ioo_measure C, Copula.ae_nonneg_measure C, hstrict,
    strictMono_id, fun x ↦ Real.exp_pos (-x), ?_⟩
  rw [cumCopulaExtropy_map_prodMap_of_strictAnti_strictMono C.measure hstrict strictMono_id,
    C.sklarCopula_measure, integral_snd_sub_asymPolyCopula_sq,
    integral_fst_sub_asymPolyCopula_sq]
  norm_num

/-- **Counterexample to Theorem 3.1's `(StrictMono, StrictAnti)` formula**: on
`π = Copula.asymPolyCopula.measure` with `φ = id` and `ψ(y) = exp(-y)`, `cumCopulaExtropy`
of the pushed-forward law equals `683 / 25200` and differs from the printed
`(1 / 4) * ∫ (v - C(u, v))^2 du dv` (`= 899 / 33600`). -/
theorem cumCopulaExtropy_map_id_exp_neg_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := fun y ↦ Real.exp (-y)
    (∀ᵐ z ∂π, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ᵐ z ∂π, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      StrictMono φ ∧ StrictAnti ψ ∧ (∀ y : ℝ, 0 < ψ y) ∧
      @cumCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id
          (Real.continuous_exp.comp continuous_neg).measurable)
        (nullSingletonClass_snd_map_prodMap π measurable_id
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective)) ≠
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - sklarCopula π p.1 p.2) ^ 2 := by
  let C := Copula.asymPolyCopula
  have hstrict : StrictAnti (fun y : ℝ ↦ Real.exp (-y)) :=
    fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  refine ⟨Copula.ae_mem_Ioo_measure C, Copula.ae_nonneg_measure C, strictMono_id,
    hstrict, fun y ↦ Real.exp_pos (-y), ?_⟩
  rw [cumCopulaExtropy_map_prodMap_of_strictMono_strictAnti C.measure strictMono_id hstrict,
    C.sklarCopula_measure, integral_fst_sub_asymPolyCopula_sq,
    integral_snd_sub_asymPolyCopula_sq]
  norm_num

end Papers.arxiv_2311_08061

end

end
