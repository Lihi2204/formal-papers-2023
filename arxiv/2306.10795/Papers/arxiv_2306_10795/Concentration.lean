module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Moments.Basic

/-!
# Concentration and Anti-Concentration Bounds for Random Lemniscates

Formalization of the probabilistic concentration and root-separation foundations from
Subhajit Ghosh, *On the Number of components of random polynomial lemniscates*
(`main.tex`, Section 2): the i.i.d. Berry–Esseen theorem with
exact constant `3`, the uncentered Bennett inequality for sums of square-integrable upper-bounded
independent random variables, and the conditioned root-separation probability lower bound with its
source-errata counterexamples.


## Main declarations

- **Berry–Esseen with exact constant `3`**:
  - `Papers.arxiv_2306_10795.abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le`
  - `Papers.arxiv_2306_10795.sSup_abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le`
  - `Papers.arxiv_2306_10795.exists_berryEsseen_const_three_witness`
- **Uncentered Bennett inequality**:
  - `Papers.arxiv_2306_10795.mgf_sub_integral_le_exp_bennettPhi`
  - `Papers.arxiv_2306_10795.measureReal_sum_sub_integral_ge_le_exp_bennettRate`
  - `Papers.arxiv_2306_10795.measureReal_sum_sub_integral_gt_le_exp_bennettRate`
  - `Papers.arxiv_2306_10795.exists_bennett_uncentered_negative_mean_witness`
- **Root-separation lower bound**:
  - `Papers.arxiv_2306_10795.forall_Ico_lt_norm_sub_iff_lt_inf'`
  - `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_ge`
  - `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_ge_pow`
  - `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_div_ge`
  - `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_div_ge_pow`
  - `Papers.arxiv_2306_10795.cond_real_forall_lt_norm_sub_ge`
  - `Papers.arxiv_2306_10795.cond_real_forall_lt_norm_sub_ge_pow`
  - `Papers.arxiv_2306_10795.cond_real_lt_inf'_norm_sub_ge`
  - `Papers.arxiv_2306_10795.exists_root_separation_witness`
  - `Papers.arxiv_2306_10795.exists_root_separation_erratum_counterexample`
  - `Papers.arxiv_2306_10795.exists_root_separation_zero_prob_guard_witness`

## Source correspondence

- `\label{BE}` (`main.tex`, lines 310–315) —
  `Papers.arxiv_2306_10795.abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2306_10795.sSup_abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le`.
- `\label{Ben}` (`main.tex`, lines 317–326) —
  `Papers.arxiv_2306_10795.measureReal_sum_sub_integral_gt_le_exp_bennettRate`,
  `Papers.arxiv_2306_10795.measureReal_sum_sub_integral_ge_le_exp_bennettRate`.
- `\label{distance between roots}` (`main.tex`, lines 368–385) —
  `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_ge`,
  `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_ge_pow`,
  `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_div_ge`,
  `Papers.arxiv_2306_10795.measureReal_mem_and_forall_lt_norm_sub_div_ge_pow`,
  `Papers.arxiv_2306_10795.cond_real_forall_lt_norm_sub_ge`,
  `Papers.arxiv_2306_10795.cond_real_forall_lt_norm_sub_ge_pow`,
  `Papers.arxiv_2306_10795.cond_real_lt_inf'_norm_sub_ge`.

## Formalization Notes

- In `\label{distance between roots}` (`main.tex`, lines 368–385):
  1. Line 369 omits `f(t) ≤ 1` (and line 371 also requires `0 ≤ f(t)` to pass from exponent
     `n - 1` to `n`). Without `f(t) ≤ 1` (e.g., `f ≡ 3`), `1 - f(t) = -2`, so
     `(1 - f(t)) ^ n = 4 > 1` at `n = 2` (refuting line 371) and `(1 - f(t)) ^ (n - 1) = 4 > 1`
     at `n = 3` (refuting line 383), even for i.i.d. variables supported in the open unit disk;
     see `Papers.arxiv_2306_10795.exists_root_separation_erratum_counterexample`.
  2. Line 371 writes `(1 - f(t)) ^ n` whereas line 383 proves `(1 - f(t)) ^ (n - 1)`; both hold
     when `0 ≤ f(t) ≤ 1`.
  3. Line 371 conditions on `X_1 ∈ B` without assuming `0 < P(X_1 ∈ B)`; under totalized division
     (`0 / 0 = 0`), the conditional bound fails whenever `P(X_1 ∈ B) = 0` and `f(t) < 1`; see
     `Papers.arxiv_2306_10795.exists_root_separation_zero_prob_guard_witness`.
- In `\label{BE}` (`main.tex`, line 311): `1 ≤ n` is needed to rule out `n = 0` (where `/ √0 = 0`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### Helper lemmas for infinite Rademacher witnesses -/

private lemma infinitePi_rademacher_iIndepFun :
    iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j)
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

private lemma infinitePi_rademacher_map_eval (j : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).map
        (fun ω : ℕ → ℝ ↦ ω j) =
      TauCeti.Probability.rademacherMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j

private lemma infinitePi_rademacher_identDistrib (j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure))
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    rw [infinitePi_rademacher_map_eval j, infinitePi_rademacher_map_eval 0]⟩

private lemma infinitePi_rademacher_integrable_comp (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω : ℕ → ℝ ↦ f (ω j))
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) := by
  have h0 : Integrable f
      ((Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).map
        (fun ω : ℕ → ℝ ↦ ω j)) := by
    rw [infinitePi_rademacher_map_eval j]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp h0

private lemma infinitePi_rademacher_integral_comp (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω : ℕ → ℝ, f (ω j)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ u : ℝ, f u ∂TauCeti.Probability.rademacherMeasure := by
  have hm := integral_map
    (μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure))
    (φ := fun ω : ℕ → ℝ ↦ ω j) (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable
  rw [infinitePi_rademacher_map_eval j] at hm
  exact hm.symm

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) :
    P.real s = 1 := by
  have hcomp : P sᶜ = 0 := ae_iff.mp hs
  have hge : 1 ≤ P s := by
    have hu : P Set.univ ≤ P s + P sᶜ :=
      (le_of_eq (by rw [Set.union_compl_self])).trans (measure_union_le s sᶜ)
    rwa [hcomp, add_zero, measure_univ] at hu
  rw [Measure.real, le_antisymm prob_le_one hge, ENNReal.toReal_one]

/-! ### Berry–Esseen theorem with exact constant `3` -/

private lemma integral_sq_mul_exp_neg_le {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-α * t ^ 2) ≤
      (1 / (4 * α)) * Real.sqrt (Real.pi / α) := by
  let F : ℝ → ℝ := fun t ↦ -(t / (2 * α)) * Real.exp (-α * t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt F ((t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / (2 * α))) (-(1 / (2 * α))) t := by
      simpa using ((hasDerivAt_id t).div_const (2 * α)).fun_neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x ^ 2))
        (Real.exp (-α * t ^ 2) * (-α * (2 * t))) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-α)).exp
    convert h1.mul h2 using 1; field_simp [hα.ne']; ring
  have hftoc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  have hint_sub : ∫ t in (0 : ℝ)..T, (t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2) ≤ 0 := by
    rw [hftoc, show F 0 = 0 by simp [F], sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hT (by positivity)))
      (Real.exp_nonneg _)
  have hsplit : ∫ t in (0 : ℝ)..T,
      (t ^ 2 * Real.exp (-α * t ^ 2) - (1 / (2 * α)) * Real.exp (-α * t ^ 2)) =
      (∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-α * t ^ 2)) -
        ∫ t in (0 : ℝ)..T, (1 / (2 * α)) * Real.exp (-α * t ^ 2) :=
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 T)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  rw [show (fun t : ℝ ↦ (t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2)) =
      fun t : ℝ ↦ t ^ 2 * Real.exp (-α * t ^ 2) - (1 / (2 * α)) * Real.exp (-α * t ^ 2) by
    ext t; ring, hsplit, intervalIntegral.integral_const_mul, sub_nonpos] at hint_sub
  have hexp_le_ioi : ∫ t in (0 : ℝ)..T, Real.exp (-α * t ^ 2) ≤ Real.sqrt (Real.pi / α) / 2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact (setIntegral_mono_set (s := Set.Ioc 0 T) (t := Set.Ioi 0)
      (integrable_exp_neg_mul_sq hα).integrableOn
      (Eventually.of_forall fun t ↦ (Real.exp_pos _).le)
      Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq (integral_gaussian_Ioi α)
  exact (hint_sub.trans (mul_le_mul_of_nonneg_left hexp_le_ioi (by positivity))).trans_eq (by ring)

private lemma integral_cube_mul_exp_neg_le {α T : ℝ} (hα : 0 < α) :
    ∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-α * t ^ 2) ≤ 1 / (2 * α ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ -((α * t ^ 2 + 1) / (2 * α ^ 2)) * Real.exp (-α * t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (t ^ 3 * Real.exp (-α * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -((α * x ^ 2 + 1) / (2 * α ^ 2))) (-(t / α)) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ α * x ^ 2 + 1) (α * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul α).add_const 1
      convert (hd.div_const (2 * α ^ 2)).fun_neg using 1; field_simp [hα.ne']
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x ^ 2))
        (Real.exp (-α * t ^ 2) * (-α * (2 * t))) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-α)).exp
    convert h1.mul h2 using 1; field_simp [hα.ne']; ring
  have hftoc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  have hFT : F T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))) (Real.exp_nonneg _)
  rw [hftoc, show F 0 = -(1 / (2 * α ^ 2)) by dsimp only [F]; simp, sub_neg_eq_add]
  linarith

private lemma berryEsseen_const_three_arith {L : ℝ} (hL : 0 ≤ L) :
    (2 / Real.pi) * (L * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
          Real.sqrt (Real.pi / (6 / 25 : ℝ))) +
        1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2)))) +
      24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (7 / (5 * L))) ≤ 3 * L := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt6 : (4.3 : ℝ) < Real.sqrt (6 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsqrt2 : (2.5 : ℝ) < Real.sqrt (2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsq_id : Real.sqrt (Real.pi / (6 / 25 : ℝ)) / Real.pi = 5 / Real.sqrt (6 * Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']; ring
  have hterm1 : (2 / Real.pi) * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
      Real.sqrt (Real.pi / (6 / 25 : ℝ)))) ≤ 41 / 100 := by
    rw [show (2 / Real.pi) * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
          Real.sqrt (Real.pi / (6 / 25 : ℝ)))) =
        (25 / 72 : ℝ) * (Real.sqrt (Real.pi / (6 / 25 : ℝ)) / Real.pi) by ring, hsq_id]
    have hmul : (25 / 72 : ℝ) * (5 / Real.sqrt (6 * Real.pi)) ≤ (25 / 72 : ℝ) * (5 / 4.3) := by
      gcongr
    linarith
  have hterm2 : (2 / Real.pi) * (1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2))) ≤ 24 / 100 := by
    rw [show (2 / Real.pi) * (1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2))) =
        625 / (864 * Real.pi) by ring, div_le_iff₀ (by positivity)]
    linarith
  have hterm3 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (7 / (5 * L))) ≤
      (220 / 100) * L := by
    rcases hL.eq_or_lt with rfl | hL_pos
    · simp
    · rw [show 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (7 / (5 * L))) =
          (120 / (7 * Real.pi * Real.sqrt (2 * Real.pi))) * L by
        field_simp [Real.pi_pos.ne', hL_pos.ne']; ring]
      refine mul_le_mul_of_nonneg_right ?_ hL
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have h12 : (2 / Real.pi) * (L * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
      Real.sqrt (Real.pi / (6 / 25 : ℝ))) + 1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2)))) ≤
      (65 / 100) * L := by
    rw [show (2 / Real.pi) * (L * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
          Real.sqrt (Real.pi / (6 / 25 : ℝ))) + 1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2)))) =
        L * ((2 / Real.pi) * (1 / 6 * ((1 / (4 * (6 / 25 : ℝ))) *
            Real.sqrt (Real.pi / (6 / 25 : ℝ)))) +
          (2 / Real.pi) * (1 / 24 * (1 / (2 * (6 / 25 : ℝ) ^ 2)))) by ring]
    nlinarith
  linarith

private lemma norm_charFun_pow_sub_exp_div_le
    {μY : Measure ℝ} [IsProbabilityMeasure μY] {n : ℕ} (hn : 10 ≤ n)
    {L : ℝ} (hL_pos : 0 < L) (hL_lt : L < 1 / 3) (hinv_sqrt : (Real.sqrt (n : ℝ))⁻¹ ≤ L)
    (hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μY) (hmean : ∫ u : ℝ, u ∂μY = 0)
    (hsq : ∫ u : ℝ, u ^ 2 ∂μY = (n : ℝ)⁻¹) (hcube : ∫ u : ℝ, |u| ^ 3 ∂μY = L / (n : ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 (7 / (5 * L))) :
    ‖(charFun μY t) ^ n - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
      L * (t ^ 2 / 6 + t ^ 3 / 24) * Real.exp (-(6 / 25 : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_ratio : (9 : ℝ) / 10 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv_n_le_L_third : (n : ℝ)⁻¹ ≤ L / 3 := by
    have h1 : (n : ℝ)⁻¹ ≤ L ^ 2 := by
      have hsq' := pow_le_pow_left₀ (inv_nonneg.mpr hsqrt_n_pos.le) hinv_sqrt 2
      rwa [inv_pow, Real.sq_sqrt hn_pos.le] at hsq'
    exact h1.trans (by nlinarith)
  have ht_pos : 0 < t := ht.1
  have htL_le : t * L ≤ 7 / 5 := by
    have h := mul_le_mul_of_nonneg_right ht.2 hL_pos.le
    have hT_eq : (7 / (5 * L)) * L = 7 / 5 := by field_simp [hL_pos.ne']
    linarith
  have htn_le : t ^ 2 / (2 * (n : ℝ)) ≤ 49 / 50 := by
    have ht_sqrt : t / Real.sqrt (n : ℝ) ≤ 7 / 5 :=
      (show t / Real.sqrt (n : ℝ) = t * (Real.sqrt (n : ℝ))⁻¹ from div_eq_mul_inv _ _).symm ▸
        (mul_le_mul_of_nonneg_left hinv_sqrt ht_pos.le).trans htL_le
    have hsq' : (t / Real.sqrt (n : ℝ)) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg ht_pos.le hsqrt_n_pos.le) ht_sqrt 2
    rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq'
    rw [show t ^ 2 / (2 * (n : ℝ)) = (t ^ 2 / (n : ℝ)) / 2 by ring]
    linarith
  have hpoly : charFunTaylorPoly μY 2 t = ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) := by
    rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left, probReal_univ]
    simp only [zero_add, pow_one, show (1 + 1 : ℕ) = 2 from rfl, hmean, hsq]
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hrem : ‖charFun μY t - ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)‖ ≤
      t ^ 3 * L / (6 * (n : ℝ)) := by
    rw [← hpoly]
    have hle := norm_charFun_sub_charFunTaylorPoly_le (n := 2) hint3 t
    simp only [Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero, Nat.reduceMul,
      Nat.cast_ofNat, abs_of_pos ht_pos, hcube] at hle
    exact hle.trans_eq (by ring)
  set M : ℝ := Real.exp (-(4 : ℝ) * t ^ 2 / (15 * (n : ℝ)))
  have hcf_Y_le : ‖charFun μY t‖ ≤ M := by
    have h1 : ‖charFun μY t‖ ≤ ‖((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)‖ +
        ‖charFun μY t - ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)‖ := by
      calc ‖charFun μY t‖ = ‖((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) +
              (charFun μY t - ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hnorm_poly : ‖((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)‖ = 1 - t ^ 2 / (2 * (n : ℝ)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hcubic_le : t ^ 3 * L / (6 * (n : ℝ)) ≤ 7 * t ^ 2 / (30 * (n : ℝ)) := by
      rw [show t ^ 3 * L / (6 * (n : ℝ)) = (t ^ 2 / (n : ℝ)) * (t * L / 6) by ring,
        show 7 * t ^ 2 / (30 * (n : ℝ)) = (t ^ 2 / (n : ℝ)) * ((7 / 5) / 6) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sq_nonneg t) hn_pos.le)
    have hlin : 1 - t ^ 2 / (2 * (n : ℝ)) + t ^ 3 * L / (6 * (n : ℝ)) ≤
        -(4 : ℝ) * t ^ 2 / (15 * (n : ℝ)) + 1 := by
      rw [show t ^ 2 / (2 * (n : ℝ)) = (1 / 2) * (t ^ 2 / (n : ℝ)) by ring,
        show -(4 : ℝ) * t ^ 2 / (15 * (n : ℝ)) = -(4 / 15) * (t ^ 2 / (n : ℝ)) by ring]
      have hcubic' : t ^ 3 * L / (6 * (n : ℝ)) ≤ (7 / 30) * (t ^ 2 / (n : ℝ)) :=
        hcubic_le.trans_eq (by ring)
      linarith
    exact h1.trans (by
      rw [hnorm_poly]
      exact (add_le_add le_rfl hrem).trans (hlin.trans (Real.add_one_le_exp _)))
  let b0 : ℂ := Complex.exp ((-(t ^ 2 / (2 * (n : ℝ))) : ℝ))
  have hb0_le : ‖b0‖ ≤ M := by
    dsimp only [b0, M]
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.exp_le_exp, show -(t ^ 2 / (2 * (n : ℝ))) = -(1 / 2) * (t ^ 2 / (n : ℝ)) by ring,
      show -(4 : ℝ) * t ^ 2 / (15 * (n : ℝ)) = -(4 / 15) * (t ^ 2 / (n : ℝ)) by ring]
    linarith [div_nonneg (sq_nonneg t) hn_pos.le]
  have hdiff_b0 : ‖charFun μY t - b0‖ ≤ (L / (n : ℝ)) * (t ^ 3 / 6 + t ^ 4 / 24) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (charFun μY t)
      ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) b0
    have hexp_err : ‖((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) - b0‖ ≤
        t ^ 4 * L / (24 * (n : ℝ)) := by
      rw [show ((1 - t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) - b0 =
          ((1 - t ^ 2 / (2 * (n : ℝ)) - Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) : ℝ) : ℂ) by
        dsimp only [b0]; rw [← Complex.ofReal_exp, ← Complex.ofReal_sub],
        Complex.norm_real, Real.norm_eq_abs]
      calc |1 - t ^ 2 / (2 * (n : ℝ)) - Real.exp (-(t ^ 2 / (2 * (n : ℝ))))|
          ≤ (t ^ 2 / (2 * (n : ℝ))) ^ 2 / 2 :=
            abs_one_sub_sub_exp_neg_le (div_nonneg (sq_nonneg t) (by positivity))
        _ = (t ^ 4 / (8 * (n : ℝ))) * (n : ℝ)⁻¹ := by ring
        _ ≤ (t ^ 4 / (8 * (n : ℝ))) * (L / 3) :=
            mul_le_mul_of_nonneg_left hinv_n_le_L_third (by positivity)
        _ = t ^ 4 * L / (24 * (n : ℝ)) := by ring
    exact (htri.trans (add_le_add hrem hexp_err)).trans_eq (by ring)
  have hprod_le := norm_prod_sub_prod_le_sum_erase (s := Finset.range n)
    (a := fun _ ↦ charFun μY t) (b := fun _ ↦ b0) (M := fun _ ↦ M)
    (fun _ _ ↦ hcf_Y_le) (fun _ _ ↦ hb0_le)
  have hprod_b : ∏ _j ∈ Finset.range n, b0 = Complex.exp (-(t ^ 2 / 2)) := by
    rw [Finset.prod_const, Finset.card_range]
    dsimp only [b0]; rw [← Complex.exp_nat_mul]; congr 1
    calc (n : ℂ) * ((-(t ^ 2 / (2 * (n : ℝ))) : ℝ) : ℂ)
        = ((((n : ℝ) * -(t ^ 2 / (2 * (n : ℝ))) : ℝ) : ℂ)) := by push_cast; rfl
      _ = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by congr 1; field_simp [hn_pos.ne']
      _ = -(t ^ 2 / 2 : ℂ) := by push_cast; rfl
  have hM_pow : ∀ k ∈ Finset.range n,
      ∏ _j ∈ (Finset.range n).erase k, M ≤ Real.exp (-(6 / 25 : ℝ) * t ^ 2) := fun k hk ↦ by
    rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range]
    dsimp only [M]; rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_one]
    have hstep : ((n : ℝ) - 1) * (-(4 : ℝ) * t ^ 2 / (15 * (n : ℝ))) =
        -((((n : ℝ) - 1) / (n : ℝ)) * (4 / 15) * t ^ 2) := by field_simp [hn_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hn_ratio (by positivity : 0 ≤ (4 / 15 : ℝ) * t ^ 2)
    linarith
  have hsum_le : ∑ k ∈ Finset.range n,
      (∏ _j ∈ (Finset.range n).erase k, M) * ‖charFun μY t - b0‖ ≤
      L * (t ^ 3 / 6 + t ^ 4 / 24) * Real.exp (-(6 / 25 : ℝ) * t ^ 2) := by
    calc ∑ k ∈ Finset.range n, (∏ _j ∈ (Finset.range n).erase k, M) * ‖charFun μY t - b0‖
        ≤ ∑ _k ∈ Finset.range n,
            Real.exp (-(6 / 25 : ℝ) * t ^ 2) * ((L / (n : ℝ)) * (t ^ 3 / 6 + t ^ 4 / 24)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul (hM_pow k hk) hdiff_b0
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = L * (t ^ 3 / 6 + t ^ 4 / 24) * Real.exp (-(6 / 25 : ℝ) * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
  rw [Finset.prod_const, Finset.card_range, hprod_b] at hprod_le
  rw [div_le_iff₀ ht_pos]
  exact (hprod_le.trans hsum_le).trans_eq (by ring)

/-- **i.i.d. Berry–Esseen theorem with explicit constant `3` (pointwise form)**: for mutually
independent, identically distributed real random variables `X` with finite third absolute moment,
mean `0`, and positive variance `σ ^ 2`, and every `n ≥ 1` and `x : ℝ`, the Kolmogorov distance
between the standardized sum `(∑ j ∈ Finset.range n, X j) / (σ * √n)` and the standard normal
distribution `gaussianReal 0 1` at `x` is at most `3 * (∫ |X 0| ^ 3) / (σ ^ 3 * √n)`. -/
theorem abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {σ : ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hσ : 0 < σ) (hvar : ∫ ω, X 0 ω ^ 2 ∂P = σ ^ 2) (hn : 1 ≤ n) (x : ℝ) :
    |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (σ * √(n : ℝ)) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      3 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (σ ^ 3 * √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_pos : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσ hsqrt_n_pos
  set ρ : ℝ := ∫ ω, |X 0 ω| ^ 3 ∂P
  set L : ℝ := ρ / (σ ^ 3 * Real.sqrt (n : ℝ))
  rw [show 3 * ρ / (σ ^ 3 * Real.sqrt (n : ℝ)) = 3 * L by dsimp only [L]; ring]
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω / (σ * Real.sqrt (n : ℝ))
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, Y j ω
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hY_aem : ∀ j : ℕ, AEMeasurable (Y j) P := fun j ↦ (hX_aem j).div_const _
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦ hY_aem j
  have hS_eq : ∀ ω, (∑ j ∈ Finset.range n, X j ω) / (σ * Real.sqrt (n : ℝ)) = S ω :=
    fun ω ↦ Finset.sum_div (Finset.range n) (fun j ↦ X j ω) _
  simp_rw [hS_eq]
  let μS : Measure ℝ := P.map S
  let μY : Measure ℝ := P.map (Y 0)
  have hμS_prob : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hμY_prob : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (hY_aem 0)).mpr inferInstance
  have hcdf_S : P.real {ω | S ω ≤ x} = cdf μS x := (Measure.cdf_map P S hS_aem x).symm
  rw [hcdf_S]
  by_cases hL_large : (1 / 3 : ℝ) ≤ L
  · have habs_le : |cdf μS x - cdf (gaussianReal 0 1) x| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one μS x, cdf_nonneg (gaussianReal 0 1) x],
       by linarith [cdf_nonneg μS x, cdf_le_one (gaussianReal 0 1) x]⟩
    linarith
  have hL_lt : L < 1 / 3 := lt_of_not_ge hL_large
  let μX0 : Measure ℝ := P.map (X 0)
  have hμX0_prob : IsProbabilityMeasure μX0 :=
    (Measure.isProbabilityMeasure_map_iff (hX_aem 0)).mpr inferInstance
  have hσ_cube_le : σ ^ 3 ≤ ρ := by
    have hmom := sqrt_integral_sq_pow_three_le
      ((integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (hX_aem 0)).mpr hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μX0)
    rwa [integral_map (hX_aem 0) (f := fun u : ℝ ↦ u ^ 2) (by fun_prop), hvar,
      Real.sqrt_sq hσ.le,
      integral_map (hX_aem 0) (f := fun u : ℝ ↦ |u| ^ 3) (by fun_prop)] at hmom
  have hinv_sqrt_le : (Real.sqrt (n : ℝ))⁻¹ ≤ L := by
    calc (Real.sqrt (n : ℝ))⁻¹ = 1 / Real.sqrt (n : ℝ) := (one_div (Real.sqrt (n : ℝ))).symm
      _ ≤ (ρ / σ ^ 3) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right ((one_le_div (by positivity)).mpr hσ_cube_le) hsqrt_n_pos.le
      _ = L := by dsimp only [L]; ring
  have hL_pos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hsqrt_n_pos) hinv_sqrt_le
  have hn_ge10 : 10 ≤ n := by
    have hgt3 : 3 < Real.sqrt (n : ℝ) := by
      by_contra! hle
      have h13 : (1 / 3 : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹ :=
        (by norm_num : (1 / 3 : ℝ) = (3 : ℝ)⁻¹) ▸ inv_anti₀ hsqrt_n_pos hle
      linarith [hinv_sqrt_le.trans_lt hL_lt]
    have h9 : (9 : ℝ) < (n : ℝ) := by
      have hsq : (3 : ℝ) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := sq_lt_sq' (by linarith) hgt3
      rwa [Real.sq_sqrt hn_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
    exact_mod_cast (by exact_mod_cast h9 : 9 < n)
  have hident_Y : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hident j).comp (measurable_div_const _)
  have hind_Y : iIndepFun Y P :=
    hind.comp (fun _ u ↦ u / (σ * Real.sqrt (n : ℝ))) (fun _ ↦ measurable_div_const _)
  have hY0_int3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P := by
    rw [show (fun ω ↦ |Y 0 ω| ^ 3) =
        fun ω ↦ ((σ * Real.sqrt (n : ℝ)) ^ 3)⁻¹ * |X 0 ω| ^ 3 by
      ext ω; dsimp only [Y]; rw [abs_div, abs_of_pos hc_pos, div_pow]; ring]
    exact hint3.const_mul _
  have hμY_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μY :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hY_aem 0)).mpr hY0_int3
  have hμY_mean : ∫ u : ℝ, u ∂μY = 0 := by
    rw [integral_map (hY_aem 0) (f := fun u : ℝ ↦ u) (by fun_prop)]
    change ∫ ω, Y 0 ω ∂P = 0
    simp only [Y, integral_div, hmean, zero_div]
  have hμY_sq : ∫ u : ℝ, u ^ 2 ∂μY = (n : ℝ)⁻¹ := by
    rw [integral_map (hY_aem 0) (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)]
    change ∫ ω, Y 0 ω ^ 2 ∂P = (n : ℝ)⁻¹
    rw [show (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ ((σ * Real.sqrt (n : ℝ)) ^ 2)⁻¹ * X 0 ω ^ 2 by
      ext ω; dsimp only [Y]; ring, integral_const_mul, hvar, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
  have hμY_cube : ∫ u : ℝ, |u| ^ 3 ∂μY = L / (n : ℝ) := by
    rw [integral_map (hY_aem 0) (f := fun u : ℝ ↦ |u| ^ 3) (by fun_prop)]
    change ∫ ω, |Y 0 ω| ^ 3 ∂P = L / (n : ℝ)
    rw [show (fun ω ↦ |Y 0 ω| ^ 3) =
        fun ω ↦ ((σ * Real.sqrt (n : ℝ)) ^ 3)⁻¹ * |X 0 ω| ^ 3 by
      ext ω; dsimp only [Y]; rw [abs_div, abs_of_pos hc_pos, div_pow]; ring, integral_const_mul]
    have hsq : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [pow_succ, Real.sq_sqrt hn_pos.le]
    dsimp only [L, ρ]; rw [mul_pow, hsq]; field_simp [hσ.ne', hsqrt_n_pos.ne', hn_pos.ne']
  have hchar_μS : ∀ t : ℝ, charFun μS t = (charFun μY t) ^ n := fun t ↦ by
    have hprod := congrFun ((hind_Y.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ hY_aem j)) t
    rw [Finset.prod_apply] at hprod
    change charFun μS t = ∏ j ∈ Finset.range n, charFun (P.map (Y j)) t at hprod
    rw [hprod]
    exact (Finset.prod_congr rfl fun j _ ↦ by rw [(hident_Y j).map_eq]).trans
      (by simp [Finset.prod_const, Finset.card_range, μY])
  let T : ℝ := 7 / (5 * L)
  have hT_pos : 0 < T := by positivity
  let α : ℝ := 6 / 25
  have hα_pos : 0 < α := by norm_num
  have hbound : ∀ t ∈ Set.Ioc 0 T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        L * (t ^ 2 / 6 + t ^ 3 / 24) * Real.exp (-α * t ^ 2) := fun t ht ↦ by
    rw [hchar_μS t]
    exact norm_charFun_pow_sub_exp_div_le hn_ge10 hL_pos hL_lt hinv_sqrt_le hμY_int3
      hμY_mean hμY_sq hμY_cube ht
  let g_dom (t : ℝ) : ℝ := L * (t ^ 2 / 6 + t ^ 3 / 24) * Real.exp (-α * t ^ 2)
  have hg_cont : Continuous g_dom := by fun_prop
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    refine hg_cont.integrableOn_Ioc.mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hbound t ht
  have hesseen := abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval μS hT_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_Ioc) x
  have hint_le : ∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
      L * (1 / 6 * ((1 / (4 * α)) * Real.sqrt (Real.pi / α)) + 1 / 24 * (1 / (2 * α ^ 2))) := by
    have hmono : ∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hbound
    refine hmono.trans ?_
    rw [show g_dom = fun t : ℝ ↦
        (L / 6) * (t ^ 2 * Real.exp (-α * t ^ 2)) + (L / 24) * (t ^ 3 * Real.exp (-α * t ^ 2))
        by ext t; dsimp only [g_dom]; ring,
      intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _)
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm2 := mul_le_mul_of_nonneg_left (integral_sq_mul_exp_neg_le hα_pos hT_pos.le)
      (by positivity : 0 ≤ L / 6)
    have hm3 := mul_le_mul_of_nonneg_left (integral_cube_mul_exp_neg_le (T := T) hα_pos)
      (by positivity : 0 ≤ L / 24)
    linarith
  exact (hesseen.trans
    (add_le_add (mul_le_mul_of_nonneg_left hint_le (by positivity)) le_rfl)).trans
    (berryEsseen_const_three_arith hL_pos.le)

/-- **i.i.d. Berry–Esseen theorem with explicit constant `3` (Kolmogorov `sSup` form)**: for
mutually independent, identically distributed real random variables `X` with finite third absolute
moment, mean `0`, and positive variance `σ ^ 2`, and every `n ≥ 1`, the Kolmogorov distance
between `(∑ j ∈ Finset.range n, X j) / (σ * √n)` and `gaussianReal 0 1` is at most
`3 * (∫ |X 0| ^ 3) / (σ ^ 3 * √n)`. -/
theorem sSup_abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {σ : ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hσ : 0 < σ) (hvar : ∫ ω, X 0 ω ^ 2 ∂P = σ ^ 2) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (σ * √(n : ℝ)) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤
      3 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (σ ^ 3 * √(n : ℝ)) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le
      hind hident hint3 hmean hσ hvar hn x

/-- Active `[Nontrivial]` non-vacuity witness for the constant-`3` i.i.d. Berry–Esseen theorem:
scaled Rademacher coordinate projections `2 * ω j` on `(ℕ → ℝ, infinitePi rademacherMeasure)`
satisfy every hypothesis with `σ = 2` and satisfy the `3 / √n` Kolmogorov bound for all
`n ≥ 1`. -/
theorem exists_berryEsseen_const_three_witness :
    Nontrivial ℝ ∧ Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧ (∫ ω, X 0 ω ∂P = 0) ∧
        (∫ ω, X 0 ω ^ 2 ∂P = (2 : ℝ) ^ 2) ∧
        ∀ n : ℕ, 1 ≤ n →
          sSup (Set.range fun x : ℝ ↦
              |P.real {ω | (∑ j ∈ Finset.range n, X j ω) / (2 * √(n : ℝ)) ≤ x} -
                cdf (gaussianReal 0 1) x|) ≤
            3 / √(n : ℝ) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ 2 * ω j
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    infinitePi_rademacher_integrable_comp 0 (f := fun u : ℝ ↦ |2 * u| ^ 3) (by fun_prop)
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [show (fun ω : ℕ → ℝ ↦ X 0 ω) = fun ω ↦ 2 * ω 0 from rfl,
      infinitePi_rademacher_integral_comp 0 (f := fun u : ℝ ↦ 2 * u) (by fun_prop),
      TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hvar : ∫ ω, X 0 ω ^ 2 ∂P = (2 : ℝ) ^ 2 := by
    rw [show (fun ω : ℕ → ℝ ↦ X 0 ω ^ 2) = fun ω ↦ (2 * ω 0) ^ 2 from rfl,
      infinitePi_rademacher_integral_comp 0 (f := fun u : ℝ ↦ (2 * u) ^ 2) (by fun_prop),
      TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hcube : ∫ ω, |X 0 ω| ^ 3 ∂P = (2 : ℝ) ^ 3 := by
    rw [show (fun ω : ℕ → ℝ ↦ |X 0 ω| ^ 3) = fun ω ↦ |2 * ω 0| ^ 3 from rfl,
      infinitePi_rademacher_integral_comp 0 (f := fun u : ℝ ↦ |2 * u| ^ 3) (by fun_prop),
      TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hind : iIndepFun X P :=
    infinitePi_rademacher_iIndepFun.comp (fun _ u ↦ 2 * u) (fun _ ↦ measurable_const_mul 2)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    (infinitePi_rademacher_identDistrib j).comp (measurable_const_mul 2)
  refine ⟨inferInstance, inferInstance, P, X, inferInstance, hind, hident, hint3, hmean, hvar,
    fun n hn ↦ ?_⟩
  have hbe := sSup_abs_measureReal_iid_sum_div_sub_cdf_gaussianReal_le hind hident hint3 hmean
    (by norm_num : (0 : ℝ) < 2) hvar hn
  rw [hcube] at hbe
  refine hbe.trans_eq ?_
  have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  field_simp [hne]

/-! ### Uncentered Bennett inequality -/

/-- **Single-variable uncentered Bennett MGF bound**: if `Y ∈ L²(P)` on a probability space
satisfies `Y ≤ b` almost everywhere (`0 < b`), then for all `s ≥ 0`,
`mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) P s ≤ exp ((bennettPhi (s * b) / b ^ 2) * ∫ ω, Y ω ^ 2 ∂P)`.
Note that `Y - ∫ Y` may exceed `b` when `∫ Y < 0`, so the bound uses `∫ Y ^ 2` rather than
requiring `∫ Y = 0`. -/
theorem mgf_sub_integral_le_exp_bennettPhi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {b s : ℝ} (hY : MemLp Y 2 P) (hb_ae : ∀ᵐ ω ∂P, Y ω ≤ b)
    (hb : 0 < b) (hs : 0 ≤ s) :
    mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) P s ≤
      Real.exp ((bennettPhi (s * b) / b ^ 2) * ∫ ω, Y ω ^ 2 ∂P) := by
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  set μY : ℝ := ∫ ω', Y ω' ∂P
  set k : ℝ := bennettPhi (s * b) / b ^ 2
  have hpt : ∀ᵐ ω ∂P, Real.exp (s * Y ω) ≤ 1 + s * Y ω + k * Y ω ^ 2 := by
    filter_upwards [hb_ae] with ω hω using exp_mul_le_one_add_mul_add_bennettPhi hb hs hω
  have hint1 : Integrable (fun ω ↦ 1 + s * Y ω) P := (integrable_const 1).add (hYi.const_mul s)
  have hint : Integrable (fun ω ↦ 1 + s * Y ω + k * Y ω ^ 2) P := hint1.add (hY2.const_mul k)
  have hmgf_Y : mgf Y P s ≤ 1 + s * μY + k * ∫ ω, Y ω ^ 2 ∂P := by
    calc mgf Y P s ≤ ∫ ω, (1 + s * Y ω + k * Y ω ^ 2) ∂P :=
          integral_mono_ae (integrable_exp_mul_of_le s b hs hY.aemeasurable hb_ae) hint hpt
      _ = 1 + s * μY + k * ∫ ω, Y ω ^ 2 ∂P := by
          rw [integral_add hint1 (hY2.const_mul k),
            integral_add (integrable_const 1) (hYi.const_mul s), integral_const_mul,
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hexp_Y : mgf Y P s ≤ Real.exp (s * μY + k * ∫ ω, Y ω ^ 2 ∂P) :=
    hmgf_Y.trans (by linarith [Real.add_one_le_exp (s * μY + k * ∫ ω, Y ω ^ 2 ∂P)])
  rw [show mgf (fun ω ↦ Y ω - μY) P s = mgf Y P s * Real.exp (s * (-μY)) by
    simpa only [sub_eq_add_neg] using mgf_add_const (-μY) (X := Y) (μ := P) (t := s)]
  calc mgf Y P s * Real.exp (s * (-μY))
      ≤ Real.exp (s * μY + k * ∫ ω, Y ω ^ 2 ∂P) * Real.exp (s * (-μY)) :=
        mul_le_mul_of_nonneg_right hexp_Y (Real.exp_nonneg _)
    _ = Real.exp (k * ∫ ω, Y ω ^ 2 ∂P) := by rw [← Real.exp_add]; congr 1; ring

/-- **Uncentered Bennett inequality (weak tail form)**: for mutually independent variables
`Y 0, ..., Y (n - 1)` in `L²(P)` satisfying `Y j ≤ b` almost everywhere (`0 < b`), with
`S = ∑ j ∈ Finset.range n, (Y j - ∫ Y j)` and `ν = ∑ j ∈ Finset.range n, ∫ Y j ^ 2`, every
`t ≥ 0` satisfies `P.real {ω | t ≤ S ω} ≤ exp (-(ν / b ^ 2) * bennettRate (b * t / ν))`
(holding unconditionally even when `n = 0` or `ν = 0`). -/
theorem measureReal_sum_sub_integral_ge_le_exp_bennettRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {n : ℕ} {b t : ℝ}
    (hind : iIndepFun ((Finset.range n).restrict Y) P)
    (hY : ∀ j < n, MemLp (Y j) 2 P) (hb_ae : ∀ j < n, ∀ᵐ ω ∂P, Y j ω ≤ b)
    (hb : 0 < b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ j ∈ Finset.range n, (Y j ω - ∫ ω', Y j ω' ∂P)} ≤
      Real.exp (-((∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P) / b ^ 2) *
        bennettRate (b * t / ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P)) := by
  set ν : ℝ := ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Y j ω - ∫ ω', Y j ω' ∂P
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, Z j ω
  have hν_nonneg : 0 ≤ ν := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hν_nonneg.eq_or_lt with hν0 | hν_pos
  · have hν_zero : ν = 0 := hν0.symm
    rw [hν_zero, zero_div, neg_zero, zero_mul, Real.exp_zero]
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact measureReal_le_one
    · have hae_zero : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, Y j ω = 0 :=
        TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero
          (fun j hj ↦ hY j (Finset.mem_range.mp hj)) hν_zero
      have hsq_zero : ∀ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _).mp
          hν_zero
      have hmean_zero : ∀ j ∈ Finset.range n, ∫ ω, Y j ω ∂P = 0 := fun j hj ↦ by
        have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (Y j ω))
          (hY j (Finset.mem_range.mp hj)).integrable_sq).mp (hsq_zero j hj)
        have hY0 : Y j =ᵐ[P] 0 := by
          filter_upwards [h] with ω hω
          simpa only [Pi.zero_apply, sq_eq_zero_iff] using hω
        simp [integral_congr_ae hY0]
      have hS_zero : ∀ᵐ ω ∂P, S ω = 0 := by
        filter_upwards [hae_zero] with ω hω
        dsimp only [S, Z]; rw [Finset.sum_sub_distrib, Finset.sum_eq_zero hmean_zero, sub_zero, hω]
      have hmeas0 : P.real {ω | t ≤ S ω} = 0 := by
        rw [measureReal_eq_zero_iff]
        exact measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
          (ae_iff.mp hS_zero)
      rw [hmeas0]; exact zero_le_one
  set u : ℝ := b * t / ν
  have hu : 0 ≤ u := by positivity
  set s : ℝ := Real.log (1 + u) / b
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) hb.le
  have hZ_aem : ∀ j ∈ Finset.range n, AEMeasurable (Z j) P := fun j hj ↦
    (hY j (Finset.mem_range.mp hj)).aemeasurable.sub_const _
  have hS_aem : AEMeasurable S P := Finset.aemeasurable_fun_sum (Finset.range n) hZ_aem
  have hZ_le : ∀ j ∈ Finset.range n, ∀ᵐ ω ∂P, Z j ω ≤ b - ∫ ω', Y j ω' ∂P := fun j hj ↦ by
    filter_upwards [hb_ae j (Finset.mem_range.mp hj)] with ω hω using sub_le_sub_right hω _
  have hS_le : ∀ᵐ ω ∂P, S ω ≤ ∑ j ∈ Finset.range n, (b - ∫ ω', Y j ω' ∂P) := by
    filter_upwards [(Filter.eventually_all_finset (Finset.range n)).mpr hZ_le] with ω hω
    exact Finset.sum_le_sum hω
  have hind_Z : iIndepFun (fun j : Finset.range n ↦ Z j.1) P :=
    hind.comp (fun j y ↦ y - ∫ ω', Y j.1 ω' ∂P) (fun _ ↦ measurable_sub_const _)
  have hmgf_prod : mgf S P s = ∏ j ∈ Finset.range n, mgf (Z j) P s := by
    have hS_coe : S = ∑ j : Finset.range n, Z j.1 := by
      ext ω; simpa only [Finset.sum_apply] using
        (Finset.sum_coe_sort (Finset.range n) (fun j ↦ Z j ω)).symm
    rw [hS_coe, ← Finset.prod_coe_sort (Finset.range n) (fun j ↦ mgf (Z j) P s)]
    exact hind_Z.mgf_sum₀ (fun j ↦ hZ_aem j.1 j.2) Finset.univ
  have hmgf_le : mgf S P s ≤ Real.exp ((ν / b ^ 2) * bennettPhi (s * b)) := by
    have hexp_eq : (ν / b ^ 2) * bennettPhi (s * b) =
        ∑ j ∈ Finset.range n, (bennettPhi (s * b) / b ^ 2) * ∫ ω, Y j ω ^ 2 ∂P := by
      dsimp only [ν]; rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmgf_prod, hexp_eq, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j hj ↦
      mgf_sub_integral_le_exp_bennettPhi (hY j (Finset.mem_range.mp hj))
        (hb_ae j (Finset.mem_range.mp hj)) hb hs
  calc P.real {ω | t ≤ S ω}
      ≤ Real.exp (-s * t) * mgf S P s :=
        measure_ge_le_exp_mul_mgf t hs (integrable_exp_mul_of_le s _ hs hS_aem hS_le)
    _ ≤ Real.exp (-s * t) * Real.exp ((ν / b ^ 2) * bennettPhi (s * b)) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-(ν / b ^ 2) * bennettRate u) := by
        rw [← Real.exp_add]; congr 1
        have hsb : s * b = Real.log (1 + u) := div_mul_cancel₀ _ hb.ne'
        have hst : s * t = (ν / b ^ 2) * (Real.log (1 + u) * u) := by
          dsimp only [s, u]; field_simp [hb.ne', hν_pos.ne']
        rw [hsb, neg_mul, hst, ← mul_sub_bennettPhi_log_one_add (u := u) (by linarith)]
        ring

/-- **Uncentered Bennett inequality (strict tail form)**: for mutually independent variables
`Y 0, ..., Y (n - 1)` in `L²(P)` satisfying `Y j ≤ b` almost everywhere (`0 < b`), with
`S = ∑ j ∈ Finset.range n, (Y j - ∫ Y j)` and `ν = ∑ j ∈ Finset.range n, ∫ Y j ^ 2`, every
`t > 0` satisfies `P.real {ω | t < S ω} ≤ exp (-(ν / b ^ 2) * bennettRate (b * t / ν))`. -/
theorem measureReal_sum_sub_integral_gt_le_exp_bennettRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {n : ℕ} {b t : ℝ}
    (hind : iIndepFun ((Finset.range n).restrict Y) P)
    (hY : ∀ j < n, MemLp (Y j) 2 P) (hb_ae : ∀ j < n, ∀ᵐ ω ∂P, Y j ω ≤ b)
    (hb : 0 < b) (ht : 0 < t) :
    P.real {ω | t < ∑ j ∈ Finset.range n, (Y j ω - ∫ ω', Y j ω' ∂P)} ≤
      Real.exp (-((∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P) / b ^ 2) *
        bennettRate (b * t / ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P)) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le) (measure_ne_top _ _)).trans
    (measureReal_sum_sub_integral_ge_le_exp_bennettRate hind hY hb_ae hb ht.le)

/-- Active `[Nontrivial]` non-vacuity and separation witness for the uncentered Bennett inequality:
on `(ℕ → ℝ, infinitePi rademacherMeasure)`, the shifted variables `Y j ω = ω j - 1` have strictly
negative mean `-1`, second moment `2`, satisfy `Y j ≤ 1 / 2` almost everywhere while their centered
versions `Y j - ∫ Y j = ω j` fail `Y j - ∫ Y j ≤ 1 / 2` with probability `1 / 2`, and satisfy the
uncentered Bennett tail bound for all `n : ℕ` and `t > 0`. -/
theorem exists_bennett_uncentered_negative_mean_witness :
    Nontrivial ℝ ∧ Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (Y : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun Y P ∧
        (∀ j : ℕ, MemLp (Y j) 2 P) ∧ (∀ j : ℕ, ∫ ω, Y j ω ∂P = -1) ∧
        (∀ j : ℕ, ∫ ω, Y j ω ^ 2 ∂P = 2) ∧ (∀ j : ℕ, ∀ᵐ ω ∂P, Y j ω ≤ (1 / 2 : ℝ)) ∧
        (∀ j : ℕ, ¬ ∀ᵐ ω ∂P, Y j ω - ∫ ω', Y j ω' ∂P ≤ (1 / 2 : ℝ)) ∧
        ∀ (n : ℕ) {t : ℝ}, 0 < t →
          P.real {ω | t < ∑ j ∈ Finset.range n, (Y j ω - ∫ ω', Y j ω' ∂P)} ≤
            Real.exp (-((∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P) / (1 / 2) ^ 2) *
              bennettRate ((1 / 2) * t / ∑ j ∈ Finset.range n, ∫ ω, Y j ω ^ 2 ∂P)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j - 1
  have hind : iIndepFun Y P :=
    infinitePi_rademacher_iIndepFun.comp (fun _ u ↦ u - 1) (fun _ ↦ measurable_sub_const 1)
  have hmem2 : ∀ j : ℕ, MemLp (Y j) 2 P := fun j ↦
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (infinitePi_rademacher_integrable_comp j (f := fun u : ℝ ↦ (u - 1) ^ 2) (by fun_prop))
  have hmean : ∀ j : ℕ, ∫ ω, Y j ω ∂P = -1 := fun j ↦ by
    rw [show (fun ω : ℕ → ℝ ↦ Y j ω) = fun ω ↦ ω j - 1 from rfl,
      infinitePi_rademacher_integral_comp j (f := fun u : ℝ ↦ u - 1) (by fun_prop),
      TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hsq : ∀ j : ℕ, ∫ ω, Y j ω ^ 2 ∂P = 2 := fun j ↦ by
    rw [show (fun ω : ℕ → ℝ ↦ Y j ω ^ 2) = fun ω ↦ (ω j - 1) ^ 2 from rfl,
      infinitePi_rademacher_integral_comp j (f := fun u : ℝ ↦ (u - 1) ^ 2) (by fun_prop),
      TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hb_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, Y j ω ≤ (1 / 2 : ℝ) := fun j ↦ by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (infinitePi_rademacher_map_eval j)] with ω hω
    rcases hω with h1 | hneg1 <;> [dsimp only [Y]; dsimp only [Y]] <;> linarith
  have hnot_centered_le : ∀ j : ℕ, ¬ ∀ᵐ ω ∂P, Y j ω - ∫ ω', Y j ω' ∂P ≤ (1 / 2 : ℝ) := by
    intro j hle
    have h1 : ∀ᵐ ω ∂P, ω j ≤ (1 / 2 : ℝ) := by
      filter_upwards [hle] with ω hω; dsimp only [Y] at hω; rw [hmean j] at hω; linarith
    have hzero : P {ω : ℕ → ℝ | ω j = 1} = 0 := le_antisymm
      ((measure_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith).trans_eq
        (ae_iff.mp h1)) bot_le
    have hpos : P {ω : ℕ → ℝ | ω j = 1} = 1 / 2 := by
      have hm := Measure.map_apply (μ := P) (measurable_pi_apply j : Measurable fun ω : ℕ → ℝ ↦ ω j)
        (measurableSet_singleton (1 : ℝ))
      rw [infinitePi_rademacher_map_eval j, TauCeti.Probability.rademacherMeasure_singleton] at hm
      rw [show {ω : ℕ → ℝ | ω j = 1} = (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' {1} from rfl, ← hm]; norm_num
    norm_num [hpos] at hzero
  refine ⟨inferInstance, inferInstance, P, Y, inferInstance, hind, hmem2, hmean, hsq, hb_ae,
    hnot_centered_le, fun n t ht ↦ ?_⟩
  exact measureReal_sum_sub_integral_gt_le_exp_bennettRate (hind.restrict (Finset.range n))
    (fun j _ ↦ hmem2 j) (fun j _ ↦ hb_ae j) (by norm_num) ht

/-! ### Root-separation probability lower bound and erratum counterexamples -/

private lemma cond_real_apply_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t : Set Ω} (hs : NullMeasurableSet s P) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, Measure.real,
    Measure.restrict_apply₀' hs, Set.inter_comm t s, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, inv_mul_eq_div]

/-- Equivalence between uniform separation `∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖` and
the minimum separation `t < (Finset.Ico 1 n).inf' ... (fun j ↦ ‖X 0 ω - X j ω‖)` when `2 ≤ n`. -/
theorem forall_Ico_lt_norm_sub_iff_lt_inf'
    {Ω E : Type*} [NormedAddCommGroup E] (X : ℕ → Ω → E) {n : ℕ} (hn : 2 ≤ n)
    (t : ℝ) (ω : Ω) :
    (∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖) ↔
      t < (Finset.Ico 1 n).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
        (fun j ↦ ‖X 0 ω - X j ω‖) :=
  (Finset.lt_inf'_iff ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩).symm

section RootSeparation

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- **Root-separation lower bound (division-free product form, exponent `n - 1`)**: for i.i.d.
random variables `X : ℕ → Ω → E` valued in a second-countable normed group with opens-measurable
σ-algebra, measurable set `B : Set E`, and `f t ≤ 1` satisfying
`∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}`, we have
`P.real {ω | X 0 ω ∈ B} * (1 - f t) ^ (n - 1) ≤
  P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖}`. -/
theorem measureReal_mem_and_forall_lt_norm_sub_ge
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) {f : ℝ → ℝ} {t : ℝ}
    (hf_le : f t ≤ 1) (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    P.real {ω | X 0 ω ∈ B} * (1 - f t) ^ (n - 1) ≤
      P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} := by
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let Y : Ω → (Finset.Ico 1 n → E) := fun ω j ↦ X j.1 ω
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
  let Z : Ω → E × (Finset.Ico 1 n → E) := fun ω ↦ (X 0 ω, Y ω)
  have hZ_aem : AEMeasurable Z P := (hX_aem 0).prodMk hY_aem
  have hind_0Y : X 0 ⟂ᵢ[P] Y :=
    (hind.indepFun_finset₀ {0} (Finset.Ico 1 n) (by simp) hX_aem).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset ℕ))) measurable_id
  have hmap_Z : P.map Z = (P.map (X 0)).prod (P.map Y) :=
    hind_0Y.map_prod_eq_prod_map_map (hX_aem 0) hY_aem
  have hmap_Y : P.map Y = Measure.pi (fun _ : Finset.Ico 1 n ↦ P.map (X 0)) := by
    have hind_sub : iIndepFun (fun j : Finset.Ico 1 n ↦ X j.1) P :=
      hind.precomp Subtype.val_injective
    dsimp only [Y]; rw [hind_sub.map_fun_eq_pi_map (fun j : Finset.Ico 1 n ↦ hX_aem j.1)]
    congr 1; funext j; exact (hident j.1).map_eq
  let S_prod : Set (E × (Finset.Ico 1 n → E)) :=
    {p | p.1 ∈ B ∧ ∀ j : Finset.Ico 1 n, t < ‖p.1 - p.2 j‖}
  have hS_prod : MeasurableSet S_prod := by
    have h2 : MeasurableSet {p : E × (Finset.Ico 1 n → E) |
        ∀ j : Finset.Ico 1 n, t < ‖p.1 - p.2 j‖} := by
      rw [show {p : E × (Finset.Ico 1 n → E) | ∀ j : Finset.Ico 1 n, t < ‖p.1 - p.2 j‖} =
          ⋂ j : Finset.Ico 1 n, {p | t < dist p.1 (p.2 j)} by ext p; simp [dist_eq_norm]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const
        (measurable_fst.dist ((measurable_pi_apply j).comp measurable_snd))
    exact (hB.preimage measurable_fst).inter h2
  have hpre : Z ⁻¹' S_prod =
      {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} := by
    ext ω; simp [Z, Y, S_prod]
  have hZ_meas : P (Z ⁻¹' S_prod) =
      ∫⁻ z : E, (P.map Y) {y : Finset.Ico 1 n → E | (z, y) ∈ S_prod} ∂(P.map (X 0)) := by
    rw [← Measure.map_apply_of_aemeasurable hZ_aem hS_prod, hmap_Z, Measure.prod_apply hS_prod]
    rfl
  have h1f_nn : 0 ≤ 1 - f t := sub_nonneg.mpr hf_le
  have h_integrand : ∀ z : E,
      B.indicator (fun _ ↦ ENNReal.ofReal ((1 - f t) ^ (n - 1))) z ≤
        (P.map Y) {y : Finset.Ico 1 n → E | (z, y) ∈ S_prod} := fun z ↦ by
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      have hfib : {y : Finset.Ico 1 n → E | (z, y) ∈ S_prod} =
          Set.univ.pi (fun _ : Finset.Ico 1 n ↦ {x : E | t < ‖z - x‖}) := by
        ext y; simp [S_prod, hz]
      have hmeas_ball : MeasurableSet {x : E | t < ‖z - x‖} :=
        measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable
      rw [hfib, hmap_Y, Measure.pi_pi (fun _ ↦ P.map (X 0)) (fun _ ↦ {x : E | t < ‖z - x‖}),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico,
        ENNReal.ofReal_pow h1f_nn]
      refine pow_le_pow_left' ?_ (n - 1)
      rw [Measure.map_apply_of_aemeasurable (hX_aem 0) hmeas_ball]
      have hle := ENNReal.ofReal_le_ofReal (hball z hz)
      rwa [ofReal_measureReal] at hle
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hlint_le : (P.map (X 0)) B * ENNReal.ofReal ((1 - f t) ^ (n - 1)) ≤ P (Z ⁻¹' S_prod) :=
    calc (P.map (X 0)) B * ENNReal.ofReal ((1 - f t) ^ (n - 1))
        = ∫⁻ z : E, B.indicator (fun _ ↦ ENNReal.ofReal ((1 - f t) ^ (n - 1))) z
            ∂(P.map (X 0)) := by rw [lintegral_indicator hB, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z : E, (P.map Y) {y : Finset.Ico 1 n → E | (z, y) ∈ S_prod} ∂(P.map (X 0)) :=
          lintegral_mono h_integrand
      _ = P (Z ⁻¹' S_prod) := hZ_meas.symm
  rw [Measure.map_apply_of_aemeasurable (hX_aem 0) hB] at hlint_le
  have htoReal := ENNReal.toReal_mono (measure_ne_top P _) hlint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1f_nn _)] at htoReal
  change P.real {ω | X 0 ω ∈ B} * (1 - f t) ^ (n - 1) ≤ P.real (Z ⁻¹' S_prod) at htoReal
  rwa [← hpre]

/-- **Root-separation lower bound (division-free product form, exponent `n`)**: when
`0 ≤ f t ≤ 1`, `(1 - f t) ^ n ≤ (1 - f t) ^ (n - 1)` holds for all `n : ℕ`, giving
`P.real {ω | X 0 ω ∈ B} * (1 - f t) ^ n ≤
  P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖}`. -/
theorem measureReal_mem_and_forall_lt_norm_sub_ge_pow
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) {f : ℝ → ℝ} {t : ℝ}
    (hf_nn : 0 ≤ f t) (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    P.real {ω | X 0 ω ∈ B} * (1 - f t) ^ n ≤
      P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} :=
  (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hf_le) (sub_le_self _ hf_nn) (Nat.sub_le n 1))
      measureReal_nonneg).trans
    (measureReal_mem_and_forall_lt_norm_sub_ge hind hident hB hf_le hball n)

/-- **Root-separation lower bound (ratio conditional form, exponent `n - 1`)**: under
`0 < P.real {ω | X 0 ω ∈ B}` and `f t ≤ 1`,
`(1 - f t) ^ (n - 1) ≤
  P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} /
    P.real {ω | X 0 ω ∈ B}`. -/
theorem measureReal_mem_and_forall_lt_norm_sub_div_ge
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {f : ℝ → ℝ} {t : ℝ} (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    (1 - f t) ^ (n - 1) ≤
      P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} /
        P.real {ω | X 0 ω ∈ B} := by
  rw [le_div_iff₀ hB_pos, mul_comm]
  exact measureReal_mem_and_forall_lt_norm_sub_ge hind hident hB hf_le hball n

/-- **Root-separation lower bound (ratio conditional form, exponent `n`)**: under
`0 < P.real {ω | X 0 ω ∈ B}` and `0 ≤ f t ≤ 1`,
`(1 - f t) ^ n ≤
  P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} /
    P.real {ω | X 0 ω ∈ B}`. -/
theorem measureReal_mem_and_forall_lt_norm_sub_div_ge_pow
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {f : ℝ → ℝ} {t : ℝ} (hf_nn : 0 ≤ f t) (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    (1 - f t) ^ n ≤
      P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} /
        P.real {ω | X 0 ω ∈ B} := by
  rw [le_div_iff₀ hB_pos, mul_comm]
  exact measureReal_mem_and_forall_lt_norm_sub_ge_pow hind hident hB hf_nn hf_le hball n

/-- **Root-separation lower bound (`ProbabilityTheory.cond` form, exponent `n - 1`)**: under
`0 < P.real {ω | X 0 ω ∈ B}` and `f t ≤ 1`, `(1 - f t) ^ (n - 1)` bounds from below
`(P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖}`. -/
theorem cond_real_forall_lt_norm_sub_ge
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {f : ℝ → ℝ} {t : ℝ} (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    (1 - f t) ^ (n - 1) ≤
      (P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} := by
  rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ B})
    ((hident 0).aemeasurable_fst.nullMeasurable hB)]
  exact measureReal_mem_and_forall_lt_norm_sub_div_ge hind hident hB hB_pos hf_le hball n

/-- **Root-separation lower bound (`ProbabilityTheory.cond` form, exponent `n`)**: under
`0 < P.real {ω | X 0 ω ∈ B}` and `0 ≤ f t ≤ 1`, `(1 - f t) ^ n` bounds from below
`(P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖}`. -/
theorem cond_real_forall_lt_norm_sub_ge_pow
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {f : ℝ → ℝ} {t : ℝ} (hf_nn : 0 ≤ f t) (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) (n : ℕ) :
    (1 - f t) ^ n ≤
      (P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} := by
  rw [cond_real_apply_of_nullMeasurable (s := {ω | X 0 ω ∈ B})
    ((hident 0).aemeasurable_fst.nullMeasurable hB)]
  exact measureReal_mem_and_forall_lt_norm_sub_div_ge_pow hind hident hB hB_pos hf_nn hf_le hball n

/-- **Root-separation lower bound (`Finset.inf'` minimum form)**: when `2 ≤ n`,
`0 < P.real {ω | X 0 ω ∈ B}`, and `0 ≤ f t ≤ 1`, `(1 - f t) ^ n` bounds from below
`(P[|{ω | X 0 ω ∈ B}]).real {ω | t < (Finset.Ico 1 n).inf' ⟨1, ...⟩ (fun j ↦ ‖X 0 ω - X j ω‖)}`. -/
theorem cond_real_lt_inf'_norm_sub_ge
    {X : ℕ → Ω → E} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    {B : Set E} (hB : MeasurableSet B) (hB_pos : 0 < P.real {ω | X 0 ω ∈ B})
    {f : ℝ → ℝ} {t : ℝ} (hf_nn : 0 ≤ f t) (hf_le : f t ≤ 1)
    (hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) {n : ℕ} (hn : 2 ≤ n) :
    (1 - f t) ^ n ≤
      (P[|{ω | X 0 ω ∈ B}]).real
        {ω | t < (Finset.Ico 1 n).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
          (fun j ↦ ‖X 0 ω - X j ω‖)} := by
  have hset : {ω | ∀ j ∈ Finset.Ico 1 n, t < ‖X 0 ω - X j ω‖} =
      {ω | t < (Finset.Ico 1 n).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
        (fun j ↦ ‖X 0 ω - X j ω‖)} := by
    ext ω; exact forall_Ico_lt_norm_sub_iff_lt_inf' X hn t ω
  rw [← hset]
  exact cond_real_forall_lt_norm_sub_ge_pow hind hident hB hB_pos hf_nn hf_le hball n

end RootSeparation

private def halfComplexRademacher (j : ℕ) (ω : ℕ → ℝ) : ℂ :=
  (((1 / 2 : ℝ) * ω j : ℝ) : ℂ)

private lemma halfComplexRademacher_iIndepFun :
    iIndepFun halfComplexRademacher
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) :=
  infinitePi_rademacher_iIndepFun.comp
    (fun _ (u : ℝ) ↦ (((1 / 2 : ℝ) * u : ℝ) : ℂ))
    (fun _ ↦ (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).measurable)

private lemma halfComplexRademacher_identDistrib (j : ℕ) :
    IdentDistrib (halfComplexRademacher j) (halfComplexRademacher 0)
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure))
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) :=
  (infinitePi_rademacher_identDistrib j).comp
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).measurable

private lemma halfComplexRademacher_ae_ball :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)),
      halfComplexRademacher 0 ω ∈ Metric.ball (0 : ℂ) 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (infinitePi_rademacher_map_eval 0)] with ω hω
  simp only [Metric.mem_ball, dist_zero_right, halfComplexRademacher, Complex.norm_real]
  rcases hω with h1 | hneg1 <;> [rw [h1]; rw [hneg1]] <;> norm_num

private lemma halfComplexRademacher_measureReal_gt_ge_half (z : ℂ) :
    (1 / 2 : ℝ) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).real
        {ω | (1 / 4 : ℝ) < ‖z - halfComplexRademacher 0 ω‖} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have h1 : 1 ≤ ‖z - ((1 / 2 : ℝ) : ℂ)‖ + ‖z - ((-1 / 2 : ℝ) : ℂ)‖ := by
    have hdiff : ‖((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ)‖ = 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]; norm_num
    calc (1 : ℝ) = ‖((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ)‖ := hdiff.symm
      _ = ‖(z - ((-1 / 2 : ℝ) : ℂ)) - (z - ((1 / 2 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖z - ((-1 / 2 : ℝ) : ℂ)‖ + ‖z - ((1 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖z - ((1 / 2 : ℝ) : ℂ)‖ + ‖z - ((-1 / 2 : ℝ) : ℂ)‖ := add_comm _ _
  have hmass : ∀ a : ℝ, (a = -1 ∨ a = 1) → P.real {ω : ℕ → ℝ | ω 0 = a} = 1 / 2 := fun a ha ↦ by
    have hm := Measure.map_apply (μ := P) (measurable_pi_apply 0 : Measurable fun ω : ℕ → ℝ ↦ ω 0)
      (measurableSet_singleton a)
    rw [infinitePi_rademacher_map_eval 0, TauCeti.Probability.rademacherMeasure_singleton,
      ite_eq_left_of_eq_true _ _ (eq_true ha)] at hm
    rw [measureReal_def, show {ω : ℕ → ℝ | ω 0 = a} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {a} from rfl,
      ← hm]; norm_num
  rcases le_or_gt (1 / 2 : ℝ) ‖z - ((1 / 2 : ℝ) : ℂ)‖ with hpos | hneg
  · have hsub : {ω : ℕ → ℝ | ω 0 = 1} ⊆ {ω | (1 / 4 : ℝ) < ‖z - halfComplexRademacher 0 ω‖} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, halfComplexRademacher] at hω ⊢
      rw [hω]; norm_num at hpos ⊢; linarith
    exact (hmass 1 (Or.inr rfl)).symm.trans_le (measureReal_mono hsub (measure_ne_top _ _))
  · have hge : (1 / 2 : ℝ) < ‖z - ((-1 / 2 : ℝ) : ℂ)‖ := by linarith
    have hsub : {ω : ℕ → ℝ | ω 0 = -1} ⊆
        {ω | (1 / 4 : ℝ) < ‖z - halfComplexRademacher 0 ω‖} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, halfComplexRademacher] at hω ⊢
      rw [hω]; norm_num at hge ⊢; linarith
    exact (hmass (-1) (Or.inl rfl)).symm.trans_le (measureReal_mono hsub (measure_ne_top _ _))

/-- Active `[Nontrivial]` non-vacuity witness for the root-separation lower bound on `ℂ`:
i.i.d. symmetric atoms `±(1 / 2)` inside the open unit disk `Metric.ball (0 : ℂ) 1` satisfy all
hypotheses of `cond_real_lt_inf'_norm_sub_ge` with `f := fun _ ↦ 1 / 2` and `t = 1 / 4`. -/
theorem exists_root_separation_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℂ) (B : Set ℂ) (f : ℝ → ℝ) (t : ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        MeasurableSet B ∧ B ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ᵐ ω ∂P, X 0 ω ∈ B) ∧ 0 < P.real {ω | X 0 ω ∈ B} ∧
        0 ≤ f t ∧ f t ≤ 1 ∧ (∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) ∧
        ∀ {n : ℕ} (hn : 2 ≤ n),
          (1 - f t) ^ n ≤
            (P[|{ω | X 0 ω ∈ B}]).real
              {ω | t < (Finset.Ico 1 n).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
                (fun j ↦ ‖X 0 ω - X j ω‖)} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let f : ℝ → ℝ := fun _ ↦ 1 / 2
  let t : ℝ := 1 / 4
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hae : ∀ᵐ ω ∂P, halfComplexRademacher 0 ω ∈ B := halfComplexRademacher_ae_ball
  have hB_pos : 0 < P.real {ω | halfComplexRademacher 0 ω ∈ B} := by
    rw [measureReal_eq_one_of_ae hae]; exact zero_lt_one
  have hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - halfComplexRademacher 0 ω‖} := fun z _ ↦
    (by norm_num : (1 : ℝ) - 1 / 2 ≤ 1 / 2).trans (halfComplexRademacher_measureReal_gt_ge_half z)
  refine ⟨inferInstance, P, halfComplexRademacher, B, f, t, inferInstance,
    halfComplexRademacher_iIndepFun, halfComplexRademacher_identDistrib, hB, Set.Subset.rfl, hae,
    hB_pos, by norm_num, by norm_num, hball, fun {n} hn ↦ ?_⟩
  exact cond_real_lt_inf'_norm_sub_ge halfComplexRademacher_iIndepFun
    halfComplexRademacher_identDistrib hB hB_pos (by norm_num) (by norm_num) hball hn

/-- **Source erratum counterexample (`main.tex`, lines 371 & 383)**: without `f t ≤ 1`,
`f := fun _ ↦ 3` trivially satisfies `∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}` for
i.i.d. random variables supported inside the open unit disk `Metric.ball (0 : ℂ) 1` with
`0 < P.real {ω | X 0 ω ∈ B}`, yet `(1 - f t) ^ 2 = 4` exceeds the conditional probability (`≤ 1`)
at `n = 2` (refuting line 371) and `(1 - f t) ^ (3 - 1) = 4` exceeds the conditional probability
(`≤ 1`) at `n = 3` (refuting line 383). -/
theorem exists_root_separation_erratum_counterexample :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℂ) (B : Set ℂ) (f : ℝ → ℝ) (t : ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        MeasurableSet B ∧ B ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ᵐ ω ∂P, X 0 ω ∈ B) ∧ 0 < P.real {ω | X 0 ω ∈ B} ∧
        (∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) ∧
        (P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 2, t < ‖X 0 ω - X j ω‖} <
          (1 - f t) ^ 2 ∧
        (P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 3, t < ‖X 0 ω - X j ω‖} <
          (1 - f t) ^ (3 - 1) := by
  obtain ⟨hnt, P, X, B, _, t, hprob, hind, hident, hB, hsub, hae, hB_pos, -, -, -, _⟩ :=
    exists_root_separation_witness
  let f3 : ℝ → ℝ := fun _ ↦ 3
  refine ⟨hnt, P, X, B, f3, t, hprob, hind, hident, hB, hsub, hae, hB_pos,
    fun z _ ↦ by
      have : 1 - f3 t = -2 := by norm_num [f3]
      linarith [measureReal_nonneg (μ := P) (s := {ω | t < ‖z - X 0 ω‖})],
    by
      have hpow : (1 - f3 t) ^ 2 = 4 := by norm_num [f3]
      linarith [measureReal_le_one (μ := P[|{ω | X 0 ω ∈ B}])
        (s := {ω | ∀ j ∈ Finset.Ico 1 2, t < ‖X 0 ω - X j ω‖})],
    by
      have hpow : (1 - f3 t) ^ (3 - 1) = 4 := by norm_num [f3]
      linarith [measureReal_le_one (μ := P[|{ω | X 0 ω ∈ B}])
        (s := {ω | ∀ j ∈ Finset.Ico 1 3, t < ‖X 0 ω - X j ω‖})]⟩

/-- **Totalized-division guard witness for `main.tex`, line 371**: even when `0 ≤ f t ≤ 1` and
`∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}` hold on `B ⊆ Metric.ball (0 : ℂ) 1`, if
`P.real {ω | X 0 ω ∈ B} = 0` then both the totalized ratio and `ProbabilityTheory.cond` evaluate
to `0 < 1 = (1 - f t) ^ 2`. -/
theorem exists_root_separation_zero_prob_guard_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℂ) (B : Set ℂ) (f : ℝ → ℝ) (t : ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        MeasurableSet B ∧ B ⊆ Metric.ball (0 : ℂ) 1 ∧
        P.real {ω | X 0 ω ∈ B} = 0 ∧
        0 ≤ f t ∧ f t ≤ 1 ∧ (∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - X 0 ω‖}) ∧
        P.real {ω | X 0 ω ∈ B ∧ ∀ j ∈ Finset.Ico 1 2, t < ‖X 0 ω - X j ω‖} /
            P.real {ω | X 0 ω ∈ B} < (1 - f t) ^ 2 ∧
        (P[|{ω | X 0 ω ∈ B}]).real {ω | ∀ j ∈ Finset.Ico 1 2, t < ‖X 0 ω - X j ω‖} <
          (1 - f t) ^ 2 := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let B : Set ℂ := {(0 : ℂ)}
  let f : ℝ → ℝ := fun _ ↦ 0
  let t : ℝ := 1 / 4
  have hB : MeasurableSet B := measurableSet_singleton 0
  have hsub : B ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz; simp only [B, Set.mem_singleton_iff] at hz; subst hz; simp
  have hae_pm : ∀ᵐ ω ∂P, ω 0 = 1 ∨ ω 0 = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (infinitePi_rademacher_map_eval 0)
  have hB0 : P.real {ω | halfComplexRademacher 0 ω ∈ B} = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_pm)
    simp only [Set.mem_ofPred_eq, B, Set.mem_singleton_iff, halfComplexRademacher] at hω
    have hre := congrArg Complex.re hω
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    intro hpm; rcases hpm with h1 | hneg1 <;> linarith
  have hball : ∀ z ∈ B, 1 - f t ≤ P.real {ω | t < ‖z - halfComplexRademacher 0 ω‖} := fun z hz ↦ by
    simp only [B, Set.mem_singleton_iff] at hz; subst hz
    have hsub_ae : ∀ᵐ ω ∂P, t < ‖(0 : ℂ) - halfComplexRademacher 0 ω‖ := by
      filter_upwards [hae_pm] with ω hω
      simp only [halfComplexRademacher, zero_sub, norm_neg, Complex.norm_real]
      rcases hω with h1 | hneg1 <;> [rw [h1]; rw [hneg1]] <;> norm_num [t]
    rw [measureReal_eq_one_of_ae hsub_ae]; norm_num [f]
  have hs : NullMeasurableSet {ω | halfComplexRademacher 0 ω ∈ B} P :=
    (halfComplexRademacher_identDistrib 0).aemeasurable_fst.nullMeasurable hB
  refine ⟨inferInstance, P, halfComplexRademacher, B, f, t, inferInstance,
    halfComplexRademacher_iIndepFun, halfComplexRademacher_identDistrib, hB, hsub, hB0,
    by norm_num [f], by norm_num [f], hball, by rw [hB0, div_zero]; norm_num [f],
    by rw [cond_real_apply_of_nullMeasurable hs, hB0, div_zero]; norm_num [f]⟩

end

end Papers.arxiv_2306_10795
