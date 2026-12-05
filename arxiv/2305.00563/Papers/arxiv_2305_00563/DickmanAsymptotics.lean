module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2305_00563.DickmanConstants
public import Papers.arxiv_2305_00563.FurryPolylog

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Large-$u$ Asymptotics of $P_k(u)$, Auxiliary Functions $F_k(u)$, and Theorem 6

This module formalizes the Laplace-transform asymptotics of the Dickman multiple polylogarithms
$P_k(u)$, the auxiliary function family $F_k(u)$, the integral recursion of Theorem 6, and a
resolution of the line-278 differential-equation discrepancy from Broadhurst--Ohlmeyer,
*Dickman multiple polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):

* elementary logarithmic upper bound $P_k(u) \le (\log \max(u, 1))^k / k!$, integrability of
  $P_k(u) e^{-su}$ on $(0, \infty)$, and the exact Laplace transform
  $\int_0^\infty P_k(u) e^{-su}\,du = E_1(s)^k / (k!\,s)$ for all $k \in \mathbb{N}$ and $s > 0$;
* Soundararajan's asymptotic expansion $P_k(u) = Q_k(u) + o(1)$ as $u \to \infty$
  (Eq. ), proved with quantitative remainder $O(u^{-1/2})$ by induction in weight via
  the $s \to 0^+$ Laplace comparison between $E_1(s)$ and $-\gamma - \log s$, together with the
  explicit weight-$3$ and weight-$4$ asymptotic specializations;
* the auxiliary function family $F_k(u)$ (`auxF`), its continuity on $(k - 1, \infty)$, repaired
  differential recurrence $(u - k) F'_{k + 1}(u) = F_k(u)$ for $u > k$, the integral identity
  $I_{k, n}(u) = \sum_{j=0}^n (-1)^{n-j} P_{k-j}(u - j) F_j(u)$ (Theorem 6, Eq. ),
  and the recursion $F_k(u) = \sum_{j=0}^{k-1} (-1)^{k-j-1} P_{k-j}(u - j) F_j(u)$
  (Eq. );
* counterexamples showing that line 278's printed equation $(u - k) F'_{k + 1}(u) = F_k(u - 1)$
  is incompatible with Eq.  and the proof of Theorem 6 at $k = 1, u = 3$.

## Main declarations

- `Papers.arxiv_2305_00563.furryP_le_log_pow_div_factorial`,
  `Papers.arxiv_2305_00563.integrableOn_furryP_mul_exp_neg`,
  `Papers.arxiv_2305_00563.integral_furryP_mul_exp_neg`: logarithmic growth bound, integrability,
  and exact Laplace transform of $P_k$
- `Papers.arxiv_2305_00563.exists_abs_furryP_sub_dickmanAsympPoly_le`,
  `Papers.arxiv_2305_00563.furryP_asymptotic_expansion`,
  `Papers.arxiv_2305_00563.dickmanAsympPoly_three`,
  `Papers.arxiv_2305_00563.dickmanAsympPoly_four`,
  `Papers.arxiv_2305_00563.furryP_three_asymptotic`,
  `Papers.arxiv_2305_00563.furryP_four_asymptotic`: quantitative $O(u^{-1/2})$ error bound,
  asymptotic expansion Eq. , and weight-$3$/weight-$4$ specializations
- `Papers.arxiv_2305_00563.auxF`, `Papers.arxiv_2305_00563.hasDerivAt_auxF`,
  `Papers.arxiv_2305_00563.mul_deriv_auxF`, `Papers.arxiv_2305_00563.auxIntegralI`,
  `Papers.arxiv_2305_00563.theorem6_auxIntegralI`, `Papers.arxiv_2305_00563.auxF_recursion`:
  auxiliary functions $F_k$, repaired ODE, Theorem 6, and Eq.
- `Papers.arxiv_2305_00563.errata_line278_counterexample`,
  `Papers.arxiv_2305_00563.errata_line278_alt_counterexample`,
  `Papers.arxiv_2305_00563.errata_line278_explicit_solution`: counterexamples resolving the
  line-278 argument shift $F_k(u - 1)$ vs. $F_k(u)$

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Eq.  (lines 186--193): `integral_furryP_mul_exp_neg`,
  `exists_abs_furryP_sub_dickmanAsympPoly_le`, `furryP_asymptotic_expansion`
- Line 218 and weight-$4$ asymptotic: `dickmanAsympPoly_three`, `dickmanAsympPoly_four`,
  `furryP_three_asymptotic`, `furryP_four_asymptotic`
- Lines 276--281 and Eq. : `auxF`, `hasDerivAt_auxF`, `mul_deriv_auxF`,
  `auxF_recursion`, `errata_line278_counterexample`, `errata_line278_alt_counterexample`,
  `errata_line278_explicit_solution`
- Theorem 6, Eq.  (lines 293--304, 464--471): `auxIntegralI`, `theorem6_auxIntegralI`

## Formalization Notes

One statement discrepancy in `whf19.tex` (`arXiv:2305.00563`) is
documented and resolved here with compiling counterexamples:
1. Line 278 states $(u - k) F'_{k + 1}(u) = F_k(u - 1)$ for $u + 1 > k \ge 0$, whereas the
   differential equation used in the proof of Theorem 6 (line 466) and consistent with
   Eq.  is $(u - k) F'_{k + 1}(u) = F_k(u)$ for $u > k \ge 0$; see `mul_deriv_auxF`,
   `errata_line278_counterexample`, `errata_line278_alt_counterexample`, and
   `errata_line278_explicit_solution`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter MeasureTheory Set
open scoped Topology

/-! ### Growth Bound and Exact Laplace Transform of $P_k(u)$ -/

section LaplaceTransform

private lemma measurable_furryP (k : ℕ) : Measurable (furryP k) := by
  cases k with
  | zero =>
    have heq : furryP 0 = fun u : ℝ ↦ if u ∈ Ici (0 : ℝ) then (1 : ℝ) else 0 := by
      ext u; simp [furryP_def]
    exact heq ▸ Measurable.ite measurableSet_Ici measurable_const measurable_const
  | succ m => exact (continuous_furryP (Nat.succ_pos m)).measurable

private lemma continuousOn_furryP_sub_one (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ furryP k (t - 1)) (Ici a) := by
  cases k with
  | zero =>
    exact continuousOn_const.congr fun t (ht : a ≤ t) ↦ furryP_zero_of_nonneg (by linarith)
  | succ m =>
    exact ((continuous_furryP (Nat.succ_pos m)).comp (continuous_id.sub continuous_const))
      |>.continuousOn

/-- Elementary logarithmic growth bound for $P_k(u)$: for every $k \in \mathbb{N}$ and
$u \in \mathbb{R}$, $P_k(u) \le (\log \max(u, 1))^k / k!$. -/
theorem furryP_le_log_pow_div_factorial (k : ℕ) (u : ℝ) :
    furryP k u ≤ Real.log (max u 1) ^ k / (Nat.factorial k : ℝ) := by
  induction k generalizing u with
  | zero =>
    rw [furryP_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    split_ifs <;> norm_num
  | succ k ih =>
    by_cases hu : u ≤ ((k + 1 : ℕ) : ℝ)
    · rw [furryP_of_le (Nat.succ_pos k) hu]
      exact div_nonneg (pow_nonneg (Real.log_nonneg (le_max_right u 1)) _) (Nat.cast_nonneg _)
    · push Not at hu
      have hu' : (k + 1 : ℝ) ≤ u := by exact_mod_cast hu.le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := zero_lt_one.trans_le hk1
      rw [max_eq_left (hk1.trans hu'), furryP_eq_integral k hu']
      have hcont_lhs : ContinuousOn (fun t : ℝ ↦ furryP k (t - 1) / t) (Icc (k + 1 : ℝ) u) :=
        ((continuousOn_furryP_sub_one k hk1).mono Icc_subset_Ici_self).div continuousOn_id
          fun _ ht ↦ (hk_pos.trans_le ht.1).ne'
      have hcont_rhs : ContinuousOn
          (fun t : ℝ ↦ Real.log t ^ k / ((Nat.factorial k : ℝ) * t)) (Icc (k + 1 : ℝ) u) :=
        (((continuousOn_id (s := Icc (k + 1 : ℝ) u)).log
          fun _ ht ↦ (hk_pos.trans_le ht.1).ne').pow k).div
          (continuousOn_const.mul continuousOn_id)
          fun _ ht ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
            (hk_pos.trans_le ht.1).ne'
      have hint_le :
          ∫ t in (k + 1 : ℝ)..u, furryP k (t - 1) / t ≤
            ∫ t in (k + 1 : ℝ)..u, Real.log t ^ k / ((Nat.factorial k : ℝ) * t) := by
        refine intervalIntegral.integral_mono_on hu'
          (by rw [← uIcc_of_le hu'] at hcont_lhs; exact hcont_lhs.intervalIntegrable)
          (by rw [← uIcc_of_le hu'] at hcont_rhs; exact hcont_rhs.intervalIntegrable)
          fun t ht ↦ ?_
        have ht_pos : 0 < t := hk_pos.trans_le ht.1
        have hlog_le : Real.log (max (t - 1) 1) ≤ Real.log t :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
            (max_le (by linarith) (hk1.trans ht.1))
        calc
          furryP k (t - 1) / t
            ≤ (Real.log (max (t - 1) 1) ^ k / (Nat.factorial k : ℝ)) / t :=
              div_le_div_of_nonneg_right (ih (t - 1)) ht_pos.le
          _ = Real.log (max (t - 1) 1) ^ k / ((Nat.factorial k : ℝ) * t) := div_div _ _ _
          _ ≤ Real.log t ^ k / ((Nat.factorial k : ℝ) * t) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Real.log_nonneg (le_max_right _ _)) hlog_le k) (by positivity)
      have hftc :
          ∫ t in (k + 1 : ℝ)..u, Real.log t ^ k / ((Nat.factorial k : ℝ) * t) =
            Real.log u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) -
              Real.log (k + 1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ Real.log t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) (fun t ht ↦ ?_)
          (by rw [← uIcc_of_le hu'] at hcont_rhs; exact hcont_rhs.intervalIntegrable)
        rw [uIcc_of_le hu'] at ht
        have ht_pos : 0 < t := hk_pos.trans_le ht.1
        refine (((Real.hasDerivAt_log ht_pos.ne').pow (k + 1)).div_const _).congr_deriv ?_
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk' : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        field_simp [hfk, hk', ht_pos.ne']
      have hsub_nonneg : 0 ≤ Real.log (k + 1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
        div_nonneg (pow_nonneg (Real.log_nonneg hk1) _) (Nat.cast_nonneg _)
      linarith

private lemma log_max_one_pow_le_abs_log_pow (k : ℕ) (u : ℝ) :
    Real.log (max u 1) ^ k ≤ |Real.log u| ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rcases le_total u 1 with hu | hu
    · rw [max_eq_right hu, Real.log_one, zero_pow (Nat.succ_ne_zero m)]
      exact pow_nonneg (abs_nonneg _) _
    · rw [max_eq_left hu, abs_of_nonneg (Real.log_nonneg hu)]

/-- Lebesgue integrability of $u \mapsto P_k(u) e^{-su}$ on $(0, \infty)$ for every
$k \in \mathbb{N}$ and $s > 0$. -/
theorem integrableOn_furryP_mul_exp_neg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ furryP k u * Real.exp (-s * u)) (Set.Ioi 0) := by
  have hdom : IntegrableOn
      (fun u : ℝ ↦ (Nat.factorial k : ℝ)⁻¹ * ‖Real.log u ^ k * Real.exp (-s * u)‖) (Ioi 0) :=
    (integrableOn_log_pow_mul_exp_neg k hs).norm.const_mul _
  refine hdom.mono'
    ((measurable_furryP k).mul (measurable_const.mul measurable_id).exp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (mul_nonneg (furryP_nonneg k u) (Real.exp_pos _).le),
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc
    furryP k u * Real.exp (-s * u)
      ≤ (Real.log (max u 1) ^ k / (Nat.factorial k : ℝ)) * Real.exp (-s * u) :=
        mul_le_mul_of_nonneg_right (furryP_le_log_pow_div_factorial k u) (Real.exp_pos _).le
    _ ≤ (|Real.log u| ^ k / (Nat.factorial k : ℝ)) * Real.exp (-s * u) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (log_max_one_pow_le_abs_log_pow k u) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ)⁻¹ * (|Real.log u| ^ k * Real.exp (-s * u)) := by ring

private lemma mul_exp_neg_le_div {a u : ℝ} (ha : 0 < a) :
    u * Real.exp (-a * u) ≤ 1 / a := by
  have h1 : a * u ≤ Real.exp (a * u) := by linarith [Real.add_one_le_exp (a * u)]
  have h2 : a * u * Real.exp (-a * u) ≤ 1 := by
    calc
      a * u * Real.exp (-a * u) ≤ Real.exp (a * u) * Real.exp (-a * u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show a * u + -a * u = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀ ha]; linarith

private lemma integrableOn_mul_furryP_mul_exp_neg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * furryP k u * Real.exp (-s * u)) (Ioi 0) := by
  refine ((integrableOn_furryP_mul_exp_neg k (half_pos hs)).const_mul (2 / s)).mono'
    ((measurable_id.mul (measurable_furryP k)).mul
      (measurable_const.mul measurable_id).exp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg hu.le (furryP_nonneg k u)) (Real.exp_pos _).le)]
  have hmul : u * Real.exp (-(s / 2) * u) ≤ 2 / s := by
    simpa [one_div_div] using mul_exp_neg_le_div (u := u) (half_pos hs)
  calc
    u * furryP k u * Real.exp (-s * u)
      = (u * Real.exp (-(s / 2) * u)) * (furryP k u * Real.exp (-(s / 2) * u)) := by
        rw [show Real.exp (-s * u) = Real.exp (-(s / 2) * u) * Real.exp (-(s / 2) * u) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ (2 / s) * (furryP k u * Real.exp (-(s / 2) * u)) :=
        mul_le_mul_of_nonneg_right hmul (mul_nonneg (furryP_nonneg k u) (Real.exp_pos _).le)

private lemma setIntegral_Ioi_eq_Ioi_zero_of_eq_zero {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : ∀ u, u ≤ a → g u = 0) :
    ∫ u in Ioi a, g u = ∫ u in Ioi (0 : ℝ), g u :=
  (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (Ioi_subset_Ioi ha) (Eventually.of_forall fun u hu ↦ hg u (not_lt.mp hu.2))).symm

private lemma hasDerivAt_laplace_furryP (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ), furryP k u * Real.exp (-t * u))
      (-∫ u in Ioi (0 : ℝ), u * furryP k u * Real.exp (-s * u)) s := by
  let F : ℝ → ℝ → ℝ := fun t u ↦ furryP k u * Real.exp (-t * u)
  let F' : ℝ → ℝ → ℝ := fun t u ↦ -(u * furryP k u * Real.exp (-t * u))
  let bound : ℝ → ℝ := fun u ↦ (4 / s) * (furryP k u * Real.exp (-(s / 4) * u))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (s := Ioi (s / 2)) (x₀ := s) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun t ↦
      ((measurable_furryP k).mul (measurable_const.mul measurable_id).exp).aestronglyMeasurable)
    (integrableOn_furryP_mul_exp_neg k hs)
    (((measurable_id.mul (measurable_furryP k)).mul
      (measurable_const.mul measurable_id).exp).neg.aestronglyMeasurable)
    ?_
    ((integrableOn_furryP_mul_exp_neg k (by linarith)).const_mul (4 / s))
    ?_
  · rw [← integral_neg]; exact hdiff.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) t (ht : s / 2 < t)
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hu.le (furryP_nonneg k u)) (Real.exp_pos _).le)]
    have hmul : u * Real.exp (-(s / 4) * u) ≤ 4 / s := by
      simpa [one_div_div] using mul_exp_neg_le_div (u := u) (by linarith : 0 < s / 4)
    calc
      u * furryP k u * Real.exp (-t * u)
        ≤ u * furryP k u * Real.exp (-(s / 2) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (mul_nonneg hu.le (furryP_nonneg k u))
      _ = (u * Real.exp (-(s / 4) * u)) * (furryP k u * Real.exp (-(s / 4) * u)) := by
          rw [show Real.exp (-(s / 2) * u) = Real.exp (-(s / 4) * u) * Real.exp (-(s / 4) * u) by
            rw [← Real.exp_add]; congr 1; ring]; ring
      _ ≤ (4 / s) * (furryP k u * Real.exp (-(s / 4) * u)) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg (furryP_nonneg k u) (Real.exp_pos _).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ t _
    dsimp only [F, F']
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w * u)) (Real.exp (-t * u) * (-u)) t := by
      simpa [mul_comm] using (((hasDerivAt_id' t).neg).mul_const u).exp
    refine (hexp.const_mul (furryP k u)).congr_deriv ?_; ring

private lemma laplace_furryP_succ_ibp (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u)) -
        s * (∫ u in Ioi (0 : ℝ), u * furryP (k + 1) u * Real.exp (-s * u)) +
      Real.exp (-s) * (∫ u in Ioi (0 : ℝ), furryP k u * Real.exp (-s * u)) = 0 := by
  let a : ℝ := (k + 1 : ℝ)
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hint_a1 := (integrableOn_furryP_mul_exp_neg (k + 1) hs).mono_set (Ioi_subset_Ioi ha_pos.le)
  have hint_a2 := ((integrableOn_mul_furryP_mul_exp_neg (k + 1) hs).mono_set
    (Ioi_subset_Ioi ha_pos.le)).const_mul s
  have hint_comb : IntegrableOn
      (fun u : ℝ ↦ (1 - s * u) * furryP (k + 1) u * Real.exp (-s * u)) (Ioi a) :=
    (hint_a1.sub hint_a2).congr_fun (fun u _ ↦ by dsimp; ring) measurableSet_Ioi
  have hlim1 := intervalIntegral_tendsto_integral_Ioi a hint_comb tendsto_id
  have hint_k := (integrableOn_furryP_mul_exp_neg k hs).mono_set
    (Ioi_subset_Ioi (Nat.cast_nonneg k))
  have hlim2 : Tendsto
      (fun R : ℝ ↦ Real.exp (-s) * ∫ v in (k : ℝ)..(R - 1), furryP k v * Real.exp (-s * v)) atTop
      (𝓝 (Real.exp (-s) * ∫ v in Ioi (k : ℝ), furryP k v * Real.exp (-s * v))) :=
    (intervalIntegral_tendsto_integral_Ioi (k : ℝ) hint_k
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).const_mul (Real.exp (-s))
  have hlim_rhs : Tendsto (fun R : ℝ ↦ R * furryP (k + 1) R * Real.exp (-s * R)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun R : ℝ ↦ (Nat.factorial (k + 1) : ℝ)⁻¹ * (s ^ (k + 2))⁻¹ *
        ((s * R) ^ (k + 2) * Real.exp (-(s * R)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 2)).comp
        (tendsto_id.const_mul_atTop hs)).const_mul
          ((Nat.factorial (k + 1) : ℝ)⁻¹ * (s ^ (k + 2))⁻¹)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hR) (furryP_nonneg _ R))
      (Real.exp_pos _).le)]
    have hlog : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR)]
    have hP : furryP (k + 1) R ≤ R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      calc
        furryP (k + 1) R ≤ Real.log (max R 1) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
          furryP_le_log_pow_div_factorial (k + 1) R
        _ = Real.log R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by rw [max_eq_left hR]
        _ ≤ R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg hR) hlog _) (Nat.cast_nonneg _)
    calc
      R * furryP (k + 1) R * Real.exp (-s * R)
        ≤ R * (R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * Real.exp (-s * R) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP (zero_le_one.trans hR)) (Real.exp_pos _).le
      _ = (Nat.factorial (k + 1) : ℝ)⁻¹ * (s ^ (k + 2))⁻¹ *
            ((s * R) ^ (k + 2) * Real.exp (-(s * R))) := by
          rw [mul_pow, neg_mul]; field_simp [hs.ne']; ring
  have hsum_eq :
      (fun R : ℝ ↦
        (∫ u in a..R, (1 - s * u) * furryP (k + 1) u * Real.exp (-s * u)) +
          Real.exp (-s) * ∫ v in (k : ℝ)..(R - 1), furryP k v * Real.exp (-s * v)) =ᶠ[atTop]
        fun R : ℝ ↦ R * furryP (k + 1) R * Real.exp (-s * R) := by
    filter_upwards [eventually_ge_atTop a] with R (hR : a ≤ R)
    have hshift : Real.exp (-s) * ∫ v in (k : ℝ)..(R - 1), furryP k v * Real.exp (-s * v) =
        ∫ u in a..R, furryP k (u - 1) * Real.exp (-s * u) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun v : ℝ ↦ furryP k v * Real.exp (-s * v)) (1 : ℝ) (a := a) (b := R)
      rw [show a - 1 = (k : ℝ) by dsimp [a]; ring] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show Real.exp (-s * u) = Real.exp (-s) * Real.exp (-s * (u - 1)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    have hint1 : IntervalIntegrable
        (fun u : ℝ ↦ (1 - s * u) * furryP (k + 1) u * Real.exp (-s * u)) volume a R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint_comb.mono_set Ioc_subset_Ioi_self)
    have hint2 : IntervalIntegrable
        (fun u : ℝ ↦ furryP k (u - 1) * Real.exp (-s * u)) volume a R := by
      have hcont : ContinuousOn (fun u : ℝ ↦ furryP k (u - 1) * Real.exp (-s * u)) (Icc a R) :=
        ((continuousOn_furryP_sub_one k ha1).mono Icc_subset_Ici_self).mul (by fun_prop)
      rw [← uIcc_of_le hR] at hcont; exact hcont.intervalIntegrable
    rw [hshift, ← intervalIntegral.integral_add hint1 hint2]
    have hcontH : ContinuousOn (fun u : ℝ ↦ u * furryP (k + 1) u * Real.exp (-s * u)) (Icc a R) :=
      (continuous_id.mul (continuous_furryP (Nat.succ_pos k))).continuousOn.mul (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcontH
      (fun u hu ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-s * t))
            ((1 - s * u) * Real.exp (-s * u)) u := by
          have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t))
              (Real.exp (-s * u) * (-s)) u := by
            simpa [mul_comm] using ((hasDerivAt_id' u).const_mul (-s)).exp
          refine ((hasDerivAt_id' u).mul hexp).congr_deriv ?_; ring
        have h2 : HasDerivAt (furryP (k + 1)) (furryP k (u - 1) / u) u := hasDerivAt_furryP k hu.1
        have heq_fun : (fun t : ℝ ↦ t * furryP (k + 1) t * Real.exp (-s * t)) =
            fun t : ℝ ↦ (t * Real.exp (-s * t)) * furryP (k + 1) t := funext fun t ↦ by ring
        rw [heq_fun]
        refine (h1.mul h2).congr_deriv ?_
        field_simp [(ha_pos.trans hu.1).ne'])
      (hint1.add hint2)
    have hHa : a * furryP (k + 1) a * Real.exp (-s * a) = 0 := by
      have : furryP (k + 1) a = 0 := by simpa [a] using furryP_self (k := k + 1) (Nat.succ_pos k)
      rw [this, mul_zero, zero_mul]
    rw [hftc, hHa, sub_zero]
  have hzero := tendsto_nhds_unique (hlim1.add hlim2) (hlim_rhs.congr' hsum_eq.symm)
  have hsplit : ∫ u in Ioi a, (1 - s * u) * furryP (k + 1) u * Real.exp (-s * u) =
      (∫ u in Ioi a, furryP (k + 1) u * Real.exp (-s * u)) -
        s * (∫ u in Ioi a, u * furryP (k + 1) u * Real.exp (-s * u)) := by
    rw [← integral_const_mul, ← integral_sub hint_a1 hint_a2]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have heq1 := setIntegral_Ioi_eq_Ioi_zero_of_eq_zero ha_pos.le
    (g := fun u ↦ furryP (k + 1) u * Real.exp (-s * u))
    fun u hu ↦ by rw [furryP_of_le (Nat.succ_pos k) (by simpa [a] using hu), zero_mul]
  have heq2 := setIntegral_Ioi_eq_Ioi_zero_of_eq_zero ha_pos.le
    (g := fun u ↦ u * furryP (k + 1) u * Real.exp (-s * u))
    fun u hu ↦ by rw [furryP_of_le (Nat.succ_pos k) (by simpa [a] using hu), mul_zero, zero_mul]
  have heq3 : ∫ v in Ioi (k : ℝ), furryP k v * Real.exp (-s * v) =
      ∫ v in Ioi (0 : ℝ), furryP k v * Real.exp (-s * v) := by
    cases k with
    | zero => simp
    | succ m =>
      exact setIntegral_Ioi_eq_Ioi_zero_of_eq_zero (Nat.cast_nonneg _)
        fun v hv ↦ by rw [furryP_of_le (Nat.succ_pos m) hv, zero_mul]
  rwa [hsplit, heq1, heq2, heq3] at hzero

private lemma tendsto_mul_laplace_furryP_succ_atTop (k : ℕ) :
    Tendsto (fun s : ℝ ↦ s * ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u))
      atTop (𝓝 0) := by
  let L1 : ℝ := ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-1 * u)
  have hdom : Tendsto (fun s : ℝ ↦ (Real.exp 1 * L1) * (s ^ 1 * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (Real.exp 1 * L1)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s (hs1 : 1 ≤ s)
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hint_nonneg : 0 ≤ ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (furryP_nonneg _ u) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hs.le hint_nonneg)]
  have hle : ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u) ≤
      Real.exp (-(s - 1)) * L1 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_furryP_mul_exp_neg (k + 1) hs)
      ((integrableOn_furryP_mul_exp_neg (k + 1) one_pos).const_mul _) measurableSet_Ioi
      fun u _ ↦ ?_
    rcases le_or_gt u 1 with hu1 | hu1
    · have hz : furryP (k + 1) u = 0 :=
        furryP_of_le (Nat.succ_pos k) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      simp [hz]
    · have hexp : Real.exp (-s * u) ≤ Real.exp (-(s - 1)) * Real.exp (-1 * u) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc
        furryP (k + 1) u * Real.exp (-s * u)
          ≤ furryP (k + 1) u * (Real.exp (-(s - 1)) * Real.exp (-1 * u)) :=
            mul_le_mul_of_nonneg_left hexp (furryP_nonneg _ u)
        _ = Real.exp (-(s - 1)) * (furryP (k + 1) u * Real.exp (-1 * u)) := by ring
  calc
    s * ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u)
      ≤ s * (Real.exp (-(s - 1)) * L1) := mul_le_mul_of_nonneg_left hle hs.le
    _ = (Real.exp 1 * L1) * (s ^ 1 * Real.exp (-s)) := by
      rw [pow_one, show Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) by
        rw [← Real.exp_add]; congr 1; ring]; ring

private lemma tendsto_expIntegralE1_atTop : Tendsto Real.expIntegralE1 atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s (hs1 : 1 ≤ s)
  have hs : 0 < s := zero_lt_one.trans_le hs1
  rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hs).le]
  exact (Real.expIntegralE1_le_exp_neg_div hs).trans (div_le_self (Real.exp_pos _).le hs1)

/-- Exact Laplace transform of the Dickman multiple polylogarithm $P_k(u)$ on $(0, \infty)$:
for every $k \in \mathbb{N}$ and $s > 0$,
$\int_0^\infty P_k(u) e^{-su}\,du = E_1(s)^k / (k!\,s)$. -/
theorem integral_furryP_mul_exp_neg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), furryP k u * Real.exp (-s * u) =
      Real.expIntegralE1 s ^ k / ((Nat.factorial k : ℝ) * s) := by
  induction k generalizing s with
  | zero =>
    have hcongr : ∫ u in Ioi (0 : ℝ), furryP 0 u * Real.exp (-s * u) =
        ∫ u in Ioi (0 : ℝ), Real.exp ((-s) * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [furryP_zero_of_nonneg hu.le, one_mul]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
    simp [div_neg, neg_div]
  | succ k ih =>
    let D : ℝ → ℝ := fun t ↦
      t * (∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-t * u)) -
        Real.expIntegralE1 t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
    have hD_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt D 0 t := by
      intro t (ht : 0 < t)
      have h1 : HasDerivAt
          (fun w : ℝ ↦ w * ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-w * u))
          (-Real.exp (-t) * ∫ u in Ioi (0 : ℝ), furryP k u * Real.exp (-t * u)) t := by
        refine ((hasDerivAt_id' t).mul (hasDerivAt_laplace_furryP (k + 1) ht)).congr_deriv ?_
        linarith [laplace_furryP_succ_ibp k ht]
      have h2 : HasDerivAt
          (fun w : ℝ ↦ Real.expIntegralE1 w ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (-Real.exp (-t) * (Real.expIntegralE1 t ^ k / ((Nat.factorial k : ℝ) * t))) t := by
        refine (((Real.hasDerivAt_expIntegralE1 ht).pow (k + 1)).div_const _).congr_deriv ?_
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        field_simp [hfk, hk1, ht.ne']
      refine (h1.sub h2).congr_deriv ?_
      rw [ih ht, sub_self]
    have hD_lim : Tendsto D atTop (𝓝 0) := by
      have hE : Tendsto
          (fun t : ℝ ↦ Real.expIntegralE1 t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          atTop (𝓝 0) := by
        have h := (tendsto_expIntegralE1_atTop.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)
        rwa [zero_pow (Nat.succ_ne_zero k), zero_div] at h
      have h := (tendsto_mul_laplace_furryP_succ_atTop k).sub hE
      rwa [sub_zero] at h
    have hD_const : ∀ t ∈ Ioi (0 : ℝ), D t = D s := fun t ht ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun x hx ↦ (hD_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hD_deriv x hx).deriv) ht hs
    have hDs_zero : D s = 0 :=
      tendsto_nhds_unique
        (tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact (hD_const t ht).symm))
        hD_lim
    have hmul : s * ∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u) =
        Real.expIntegralE1 s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
      sub_eq_zero.mp hDs_zero
    have hfk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff (mul_ne_zero hfk1 hs.ne')]
    have hmul' := congrArg (fun x ↦ x * (Nat.factorial (k + 1) : ℝ)) hmul
    rw [div_mul_cancel₀ _ hfk1] at hmul'
    linarith

end LaplaceTransform

/-! ### Soundararajan's Asymptotic Expansion (Eq. ) -/

section AsymptoticExpansion

private lemma continuousOn_dickmanAsympPoly (k : ℕ) :
    ContinuousOn (dickmanAsympPoly k) (Ioi 0) := by
  have hfun : dickmanAsympPoly k = fun u : ℝ ↦
      ∑ j ∈ Finset.range (k + 1),
        dickmanConst (k - j) * Real.log u ^ j / (Nat.factorial j : ℝ) := by
    funext u; exact dickmanAsympPoly_def k u
  rw [hfun]
  exact continuousOn_finsetSum _ fun j _ ↦
    (continuousOn_const.mul
      (((continuousOn_id (s := Ioi (0 : ℝ))).log fun _ ht ↦ ne_of_gt ht).pow j)).div_const _

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rwa [Real.zero_rpow hp.ne'] at h

private lemma rpow_neg_half_le_of_half_le {x u : ℝ} (hu : 0 < u) (hx : u / 2 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
  have hhalf_pos : 0 < u / 2 := half_pos hu
  have hx_pos : 0 < x := hhalf_pos.trans_le hx
  have h1 : x ^ (-(1 / 2 : ℝ)) ≤ (u / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hhalf_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos _)
      (Real.rpow_le_rpow hhalf_pos.le hx (by norm_num))
  have h2 : (u / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hu.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  exact h2 ▸ h1

private lemma log_pow_le_const_mul_rpow_half (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ^ j ≤ (2 * ((j : ℝ) + 1)) ^ j * t ^ (1 / 2 : ℝ) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  set α : ℝ := (2 * ((j : ℝ) + 1))⁻¹
  have hlog : Real.log t ≤ (2 * ((j : ℝ) + 1)) * t ^ α := by
    have h1 : Real.log (t ^ α) ≤ t ^ α :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos α)).trans (by linarith)
    rw [Real.log_rpow ht_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((j : ℝ) + 1))
    rwa [show 2 * ((j : ℝ) + 1) * (α * Real.log t) = Real.log t by
      dsimp [α]; field_simp [show (2 * ((j : ℝ) + 1)) ≠ 0 by positivity]] at hmul
  have hjα : (j : ℝ) * α ≤ 1 / 2 := by
    dsimp [α]; rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((j : ℝ) + 1))]; linarith
  calc
    Real.log t ^ j ≤ ((2 * ((j : ℝ) + 1)) * t ^ α) ^ j :=
      pow_le_pow_left₀ (Real.log_nonneg ht) hlog j
    _ = (2 * ((j : ℝ) + 1)) ^ j * t ^ ((j : ℝ) * α) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht_pos.le, mul_comm α (j : ℝ)]
    _ ≤ (2 * ((j : ℝ) + 1)) ^ j * t ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hjα) (by positivity)

private lemma exists_abs_dickmanAsympPoly_le_rpow_half (m : ℕ) :
    ∃ B > 0, ∀ t : ℝ, 1 ≤ t → |dickmanAsympPoly m t| ≤ B * t ^ (1 / 2 : ℝ) := by
  let B : ℝ := 1 + ∑ j ∈ Finset.range (m + 1),
    |dickmanConst (m - j)| / (Nat.factorial j : ℝ) * (2 * ((j : ℝ) + 1)) ^ j
  refine ⟨B, by positivity, fun t ht ↦ ?_⟩
  have htri : |dickmanAsympPoly m t| ≤
      ∑ j ∈ Finset.range (m + 1),
        |dickmanConst (m - j)| / (Nat.factorial j : ℝ) * Real.log t ^ j := by
    rw [dickmanAsympPoly_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Real.log_nonneg ht), Nat.abs_cast,
      mul_div_right_comm]
  calc
    |dickmanAsympPoly m t|
      ≤ ∑ j ∈ Finset.range (m + 1),
          |dickmanConst (m - j)| / (Nat.factorial j : ℝ) *
            ((2 * ((j : ℝ) + 1)) ^ j * t ^ (1 / 2 : ℝ)) :=
        htri.trans (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (log_pow_le_const_mul_rpow_half j ht) (by positivity))
    _ = (∑ j ∈ Finset.range (m + 1),
          |dickmanConst (m - j)| / (Nat.factorial j : ℝ) * (2 * ((j : ℝ) + 1)) ^ j) *
            t ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ B * t ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg (by linarith) _)

private lemma exists_abs_dickmanAsympPoly_sub_shift_le (k : ℕ) :
    ∃ B > 0, ∀ u : ℝ, 2 ≤ u →
      |dickmanAsympPoly k (u - 1) - dickmanAsympPoly k u| ≤ B * u ^ (-(1 / 2 : ℝ)) := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    simp only [dickmanAsympPoly_def, zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero,
      mul_one, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, abs_zero, one_mul]
    exact Real.rpow_nonneg (by linarith) _
  | succ m =>
    obtain ⟨B, hB, hbound⟩ := exists_abs_dickmanAsympPoly_le_rpow_half m
    refine ⟨B * (2 : ℝ) ^ (1 / 2 : ℝ), by positivity, fun u hu ↦ ?_⟩
    have hcont : ContinuousOn (dickmanAsympPoly (m + 1)) (Icc (u - 1) u) :=
      (continuousOn_dickmanAsympPoly (m + 1)).mono fun t ht ↦ show 0 < t by linarith [ht.1]
    have hdiff : DifferentiableOn ℝ (dickmanAsympPoly (m + 1)) (Ioo (u - 1) u) := fun t ht ↦
      (hasDerivAt_dickmanAsympPoly (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (dickmanAsympPoly (m + 1)) (by linarith)
      hcont hdiff
    have hξ1 : 1 ≤ ξ := by linarith [hξ.1]
    have hξ_pos : 0 < ξ := zero_lt_one.trans_le hξ1
    have hdiff_eq : dickmanAsympPoly (m + 1) u - dickmanAsympPoly (m + 1) (u - 1) =
        dickmanAsympPoly m ξ / ξ := by
      rw [(hasDerivAt_dickmanAsympPoly hξ_pos).deriv,
        show u - (u - 1) = 1 by ring, div_one] at hslope
      exact hslope.symm
    rw [abs_sub_comm, hdiff_eq, abs_div, abs_of_pos hξ_pos]
    have hpow_div : ξ ^ (1 / 2 : ℝ) / ξ = ξ ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hξ_pos]; norm_num
    calc
      |dickmanAsympPoly m ξ| / ξ
        ≤ (B * ξ ^ (1 / 2 : ℝ)) / ξ := div_le_div_of_nonneg_right (hbound ξ hξ1) hξ_pos.le
      _ = B * ξ ^ (-(1 / 2 : ℝ)) := by rw [mul_div_assoc, hpow_div]
      _ ≤ B * ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (rpow_neg_half_le_of_half_le (by linarith) (by linarith [hξ.1])) hB.le
      _ = B * (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by ring

private lemma tendsto_rpow_mul_neg_log_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ ↦ s ^ r * (-Real.log s)) (𝓝[>] 0) (𝓝 0) := by
  have hdom : Tendsto (fun s : ℝ ↦ (2 / r) * s ^ (r / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero (half_pos hr)).const_mul (2 / r)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hlog_nonneg : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2.le)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs.1 r).le hlog_nonneg)]
  have h1 : Real.log ((s⁻¹) ^ (r / 2)) ≤ (s⁻¹) ^ (r / 2) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hs.1) _)).trans (by linarith)
  rw [Real.log_rpow (inv_pos.mpr hs.1), Real.log_inv] at h1
  have hlog_le : -Real.log s ≤ (2 / r) * s ^ (-(r / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / r)
    rwa [show 2 / r * (r / 2 * -Real.log s) = -Real.log s by field_simp [hr.ne'],
      Real.inv_rpow hs.1.le, ← Real.rpow_neg hs.1.le] at hmul
  calc
    s ^ r * (-Real.log s) ≤ s ^ r * ((2 / r) * s ^ (-(r / 2))) :=
      mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hs.1 r).le
    _ = (2 / r) * (s ^ r * s ^ (-(r / 2))) := by ring
    _ = (2 / r) * s ^ (r / 2) := by rw [← Real.rpow_add hs.1, show r + -(r / 2) = r / 2 by ring]

private lemma tendsto_expIntegralE1_pow_sub_log_pow_nhdsGT_zero (k : ℕ) :
    Tendsto
      (fun s : ℝ ↦
        Real.expIntegralE1 s ^ (k + 1) - (-Real.eulerMascheroniConstant - Real.log s) ^ (k + 1))
      (𝓝[>] 0) (𝓝 0) := by
  let a : ℝ → ℝ := Real.expIntegralE1
  let b : ℝ → ℝ := fun s ↦ -Real.eulerMascheroniConstant - Real.log s
  let r : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hsr : Tendsto (fun s : ℝ ↦ s ^ r) (𝓝[>] 0) (𝓝 0) := tendsto_rpow_nhdsGT_zero hr
  have hS_cont : Tendsto (fun s : ℝ ↦ Real.expIntegralSeries (-s)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ Real.expIntegralSeries (-s)) (𝓝[>] 0)
        (𝓝 (Real.expIntegralSeries (-0))) :=
      ((Real.differentiable_expIntegralSeries.continuous.comp continuous_neg).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.expIntegralSeries_zero] using h
  have hslope : Tendsto (fun s : ℝ ↦ (-Real.expIntegralSeries (-s)) / s) (𝓝[>] 0)
      (𝓝 (deriv Real.expIntegralSeries 0)) := by
    have h0 : HasDerivAt Real.expIntegralSeries (deriv Real.expIntegralSeries 0) (-0) := by
      rw [neg_zero]; exact (Real.differentiable_expIntegralSeries 0).hasDerivAt
    have hd : HasDerivAt (fun s : ℝ ↦ -Real.expIntegralSeries (-s))
        (deriv Real.expIntegralSeries 0) 0 := by
      have h := (h0.comp (0 : ℝ) (hasDerivAt_neg 0)).neg
      rw [mul_neg_one, neg_neg] at h
      exact h
    have hsl := hd.tendsto_slope_zero_right
    simp only [zero_add, neg_zero, Real.expIntegralSeries_zero, sub_zero] at hsl
    exact hsl.congr fun s ↦ by rw [smul_eq_mul, div_eq_inv_mul]
  have hsb : Tendsto (fun s : ℝ ↦ s ^ r * b s) (𝓝[>] 0) (𝓝 0) := by
    simpa [b, mul_add, sub_eq_add_neg] using
      (hsr.mul_const (-Real.eulerMascheroniConstant)).add (tendsto_rpow_mul_neg_log_nhdsGT_zero hr)
  have hsa : Tendsto (fun s : ℝ ↦ s ^ r * a s) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ s ^ r * b s - s ^ r * Real.expIntegralSeries (-s))
        (𝓝[>] 0) (𝓝 0) := by simpa using hsb.sub (hsr.mul hS_cont)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [a, b]; rw [Real.expIntegralE1_eq_series hs]; ring
  have hsum : Tendsto
      (fun s : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        s ^ r * (s ^ r * a s) ^ i * (s ^ r * b s) ^ (k - i))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (k + 1)) fun i _ ↦
      (hsr.mul (hsa.pow i)).mul (hsb.pow (k - i))
  have hprod : Tendsto
      (fun s : ℝ ↦ ((-Real.expIntegralSeries (-s)) / s) *
        ∑ i ∈ Finset.range (k + 1), s ^ r * (s ^ r * a s) ^ i * (s ^ r * b s) ^ (k - i))
      (𝓝[>] 0) (𝓝 0) := by simpa using hslope.mul hsum
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hdiff : a s - b s = -Real.expIntegralSeries (-s) := by
    dsimp only [a, b]; rw [Real.expIntegralE1_eq_series hs]; ring
  have hterm : ∀ i ∈ Finset.range (k + 1),
      s ^ r * (s ^ r * a s) ^ i * (s ^ r * b s) ^ (k - i) =
        s * (a s ^ i * b s ^ (k - i)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : s ^ r * (s ^ r) ^ i * (s ^ r) ^ (k - i) = s := by
      have hexp : (s ^ r) ^ (k + 1) = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
        dsimp only [r]
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Real.rpow_one]
      calc
        s ^ r * (s ^ r) ^ i * (s ^ r) ^ (k - i)
          = (s ^ r) ^ (1 + i + (k - i)) := by rw [pow_add, pow_add, pow_one]
        _ = (s ^ r) ^ (k + 1) := by congr 1; omega
        _ = s := hexp
    rw [mul_pow, mul_pow]
    linear_combination (a s ^ i * b s ^ (k - i)) * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hs.ne',
    ← hdiff, mul_comm (a s - b s)]
  simpa only [Nat.add_sub_cancel] using geom_sum₂_mul (a s) (b s) (k + 1)

private lemma tendsto_mul_laplace_of_rpow_bound {f : ℝ → ℝ} {u₀ M : ℝ} (hu₀ : 1 ≤ u₀) (hM : 0 ≤ M)
    (hint1 : IntegrableOn (fun u : ℝ ↦ f u * Real.exp (-1 * u)) (Ioi 0))
    (hint_all : ∀ s > 0, IntegrableOn (fun u : ℝ ↦ f u * Real.exp (-s * u)) (Ioi 0))
    (hbound : ∀ u, u₀ ≤ u → |f u| ≤ M * u ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun s : ℝ ↦ s * ∫ u in Ioi (0 : ℝ), f u * Real.exp (-s * u)) (𝓝[>] 0) (𝓝 0) := by
  have hIoc_int : IntegrableOn (fun u : ℝ ↦ |f u|) (Ioc 0 u₀) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ |f u|) (volume.restrict (Ioc 0 u₀)) :=
      (((hint1.1.mono_set Ioc_subset_Ioi_self).mul
        (measurable_const.mul measurable_id).exp.aestronglyMeasurable).congr
        (Eventually.of_forall fun u ↦ by
          dsimp; rw [mul_assoc, ← Real.exp_add, show (-1 : ℝ) * u + 1 * u = 0 by ring,
            Real.exp_zero, mul_one])).norm
    refine ((hint1.mono_set Ioc_subset_Ioi_self).norm.const_mul (Real.exp u₀)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : 1 ≤ Real.exp u₀ * Real.exp (-1 * u) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hu.2])
    calc
      |f u| = |f u| * 1 := (mul_one _).symm
      _ ≤ |f u| * (Real.exp u₀ * Real.exp (-1 * u)) :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = Real.exp u₀ * (|f u| * Real.exp (-1 * u)) := by ring
  let I₀ : ℝ := ∫ u in Ioc (0 : ℝ) u₀, |f u|
  have hdom : Tendsto (fun s : ℝ ↦ s * I₀ + M * Real.Gamma (1 / 2) * s ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s * I₀) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ ↦ s * I₀) (𝓝[>] 0) (𝓝 (0 * I₀)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          |>.mul_const I₀
      rwa [zero_mul] at h
    simpa using h1.add ((tendsto_rpow_nhdsGT_zero (by norm_num)).const_mul (M * Real.Gamma (1 / 2)))
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hint_s := hint_all s hs
  have hsplit : ∫ u in Ioi (0 : ℝ), f u * Real.exp (-s * u) =
      (∫ u in Ioc (0 : ℝ) u₀, f u * Real.exp (-s * u)) +
        ∫ u in Ioi u₀, f u * Real.exp (-s * u) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ u₀),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_s.mono_set Ioc_subset_Ioi_self)
        (hint_s.mono_set (Ioi_subset_Ioi (by linarith)))]
  have hpart1 : |∫ u in Ioc (0 : ℝ) u₀, f u * Real.exp (-s * u)| ≤ I₀ := by
    calc
      |∫ u in Ioc (0 : ℝ) u₀, f u * Real.exp (-s * u)|
        ≤ ∫ u in Ioc (0 : ℝ) u₀, ‖f u * Real.exp (-s * u)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc (0 : ℝ) u₀, |f u| := by
        refine setIntegral_mono_on (hint_s.mono_set Ioc_subset_Ioi_self).norm hIoc_int
          measurableSet_Ioc fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ))
        (by norm_num) one_pos hs
  have hrpow_val : ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u) =
      Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) (r := s) (by norm_num) hs
    have hcongr : ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u) =
        ∫ u in Ioi (0 : ℝ), u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, neg_mul]
    rw [hcongr, h, one_div, Real.inv_rpow hs.le, mul_comm, ← div_eq_mul_inv]
  have hpart2 : |∫ u in Ioi u₀, f u * Real.exp (-s * u)| ≤
      M * (Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ)) := by
    calc
      |∫ u in Ioi u₀, f u * Real.exp (-s * u)|
        ≤ ∫ u in Ioi u₀, ‖f u * Real.exp (-s * u)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi u₀, M * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u)) := by
        refine setIntegral_mono_on (hint_s.mono_set (Ioi_subset_Ioi (by linarith))).norm
          ((hrpow_int.mono_set (Ioi_subset_Ioi (by linarith))).const_mul M)
          measurableSet_Ioi fun u (hu : u₀ < u) ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound u hu.le) (Real.exp_pos _).le
      _ = M * ∫ u in Ioi u₀, u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u) := integral_const_mul _ _
      _ ≤ M * ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hrpow_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
              mul_nonneg (Real.rpow_pos_of_pos hu _).le (Real.exp_pos _).le)
            (Eventually.of_forall (Ioi_subset_Ioi (by linarith)))) hM
      _ = M * (Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ)) := by rw [hrpow_val]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs, hsplit]
  have hs_div : s * (M * (Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ))) =
      M * Real.Gamma (1 / 2) * s ^ (1 / 2 : ℝ) := by
    have hpow : s / s ^ (1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hs _).ne', ← Real.rpow_add hs]; norm_num
    calc
      s * (M * (Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ)))
        = M * Real.Gamma (1 / 2) * (s / s ^ (1 / 2 : ℝ)) := by ring
      _ = M * Real.Gamma (1 / 2) * s ^ (1 / 2 : ℝ) := by rw [hpow]
  calc
    s * |(∫ u in Ioc (0 : ℝ) u₀, f u * Real.exp (-s * u)) +
        ∫ u in Ioi u₀, f u * Real.exp (-s * u)|
      ≤ s * (|∫ u in Ioc (0 : ℝ) u₀, f u * Real.exp (-s * u)| +
          |∫ u in Ioi u₀, f u * Real.exp (-s * u)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.le
    _ ≤ s * (I₀ + M * (Real.Gamma (1 / 2) / s ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hs.le
    _ = s * I₀ + M * Real.Gamma (1 / 2) * s ^ (1 / 2 : ℝ) := by rw [mul_add, hs_div]

/-- Quantitative $O(u^{-1/2})$ remainder bound for Soundararajan's asymptotic expansion: for every
$k \in \mathbb{N}$ there exists $C > 0$ such that $|P_k(u) - Q_k(u)| \le C u^{-1/2}$ for all
$u \ge 1$. -/
theorem exists_abs_furryP_sub_dickmanAsympPoly_le (k : ℕ) :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u →
      |furryP k u - dickmanAsympPoly k u| ≤ C * u ^ (-(1 / 2 : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    rw [furryP_zero_of_nonneg (zero_le_one.trans hu)]
    simp only [dickmanAsympPoly_def, zero_add, Finset.sum_range_one, Nat.sub_zero,
      dickmanConst_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
      abs_zero, one_mul]
    exact Real.rpow_nonneg (zero_le_one.trans hu) _
  | succ k ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    obtain ⟨B, hB, hshift⟩ := exists_abs_dickmanAsympPoly_sub_shift_le k
    let u₀ : ℝ := (k : ℝ) + 2
    have hu₀_ge : 2 ≤ u₀ := by dsimp [u₀]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu₀_pos : 0 < u₀ := by linarith
    let g : ℝ → ℝ := fun u ↦ furryP (k + 1) u - dickmanAsympPoly (k + 1) u
    let g' : ℝ → ℝ := fun u ↦ (furryP k (u - 1) - dickmanAsympPoly k u) / u
    let M : ℝ := C * (2 : ℝ) ^ (1 / 2 : ℝ) + B
    have hg'_deriv : ∀ u, u₀ ≤ u → HasDerivAt g (g' u) u := fun u hu ↦ by
      have h1 := hasDerivAt_furryP k (by dsimp [u₀] at hu; linarith)
      have h2 := hasDerivAt_dickmanAsympPoly (k := k) (u := u) (by linarith)
      simpa only [g, g', sub_div] using h1.fun_sub h2
    have hg'_bound : ∀ u, u₀ ≤ u → |g' u| ≤ M * u ^ (-(3 / 2 : ℝ)) := fun u hu ↦ by
      have hu2 : 2 ≤ u := hu₀_ge.trans hu
      have hu_pos : 0 < u := by linarith
      have hpow_u : u ^ (-(1 / 2 : ℝ)) / u = u ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; norm_num
      have hanti := rpow_neg_half_le_of_half_le hu_pos (x := u - 1) (by linarith)
      have htri : |furryP k (u - 1) - dickmanAsympPoly k u| ≤ M * u ^ (-(1 / 2 : ℝ)) := by
        calc
          |furryP k (u - 1) - dickmanAsympPoly k u|
            = |(furryP k (u - 1) - dickmanAsympPoly k (u - 1)) +
                (dickmanAsympPoly k (u - 1) - dickmanAsympPoly k u)| := by ring_nf
          _ ≤ |furryP k (u - 1) - dickmanAsympPoly k (u - 1)| +
                |dickmanAsympPoly k (u - 1) - dickmanAsympPoly k u| := abs_add_le _ _
          _ ≤ C * (u - 1) ^ (-(1 / 2 : ℝ)) + B * u ^ (-(1 / 2 : ℝ)) :=
              add_le_add (hIH (u - 1) (by linarith)) (hshift u hu2)
          _ ≤ C * ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) + B * u ^ (-(1 / 2 : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hanti hC.le) le_rfl
          _ = M * u ^ (-(1 / 2 : ℝ)) := by dsimp [M]; ring
      dsimp only [g']
      rw [abs_div, abs_of_pos hu_pos]
      calc
        |furryP k (u - 1) - dickmanAsympPoly k u| / u
          ≤ (M * u ^ (-(1 / 2 : ℝ))) / u := div_le_div_of_nonneg_right htri hu_pos.le
        _ = M * u ^ (-(3 / 2 : ℝ)) := by rw [mul_div_assoc, hpow_u]
    have hg'_cont : ContinuousOn g' (Ici u₀) :=
      ((continuousOn_furryP_sub_one k (by linarith)).sub
        ((continuousOn_dickmanAsympPoly k).mono fun u (hu : u₀ ≤ u) ↦
          show 0 < u by linarith)).div
        continuousOn_id fun u (hu : u₀ ≤ u) ↦ (hu₀_pos.trans_le hu).ne'
    have hg'_int : IntegrableOn g' (Ioi u₀) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hu₀_pos).const_mul M)
        |>.mono' ((hg'_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
      rw [Real.norm_eq_abs]; exact hg'_bound u hu.le
    let c : ℝ := g u₀ + ∫ t in Ioi u₀, g' t
    have htail : ∀ u, u₀ ≤ u → |g u - c| ≤ 2 * M * u ^ (-(1 / 2 : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := hu₀_pos.trans_le hu
      have hftc : g u - g u₀ = ∫ t in Ioc u₀ u, g' t := by
        rw [← intervalIntegral.integral_of_le hu]
        have hc : ContinuousOn g' (uIcc u₀ u) :=
          hg'_cont.mono fun t ht ↦ by rw [uIcc_of_le hu] at ht; exact ht.1
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hg'_deriv t (by rw [uIcc_of_le hu] at ht; exact ht.1))
          hc.intervalIntegrable).symm
      have hsplit : ∫ t in Ioi u₀, g' t =
          (∫ t in Ioc u₀ u, g' t) + ∫ t in Ioi u, g' t := by
        rw [← Ioc_union_Ioi_eq_Ioi hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hg'_int.mono_set Ioc_subset_Ioi_self) (hg'_int.mono_set (Ioi_subset_Ioi hu))]
      rw [show g u - c = -∫ t in Ioi u, g' t by dsimp [c]; linarith, abs_neg]
      calc
        |∫ t in Ioi u, g' t|
          ≤ ∫ t in Ioi u, ‖g' t‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi u, M * t ^ (-(3 / 2 : ℝ)) := by
          refine setIntegral_mono_on (hg'_int.mono_set (Ioi_subset_Ioi hu)).norm
            ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hu_pos).const_mul M)
            measurableSet_Ioi fun t (ht : u < t) ↦ ?_
          rw [Real.norm_eq_abs]; exact hg'_bound t (hu.trans ht.le)
        _ = M * ∫ t in Ioi u, t ^ (-(3 / 2 : ℝ)) := integral_const_mul _ _
        _ = 2 * M * u ^ (-(1 / 2 : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hu_pos]; norm_num; ring
    have hint_gc : ∀ s > 0, IntegrableOn (fun u : ℝ ↦ (g u - c) * Real.exp (-s * u)) (Ioi 0) :=
      fun s hs ↦ (((integrableOn_furryP_mul_exp_neg (k + 1) hs).sub
        (integrableOn_dickmanAsympPoly_mul_exp_neg (k + 1) hs)).sub
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul c)).congr_fun
          (fun u _ ↦ by dsimp [g]; ring) measurableSet_Ioi
    have hlim_zero := tendsto_mul_laplace_of_rpow_bound (by linarith) (by positivity)
      (hint_gc 1 one_pos) hint_gc htail
    have hlim_neg_c : Tendsto
        (fun s : ℝ ↦ s * ∫ u in Ioi (0 : ℝ), (g u - c) * Real.exp (-s * u)) (𝓝[>] 0) (𝓝 (-c)) := by
      have hE := ((tendsto_expIntegralE1_pow_sub_log_pow_nhdsGT_zero k).div_const
        (Nat.factorial (k + 1) : ℝ)).sub_const c
      rw [zero_div, zero_sub] at hE
      refine hE.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h1 := integrableOn_furryP_mul_exp_neg (k + 1) hs
      have h2 := integrableOn_dickmanAsympPoly_mul_exp_neg (k + 1) hs
      have h12 : IntegrableOn
          (fun u : ℝ ↦ furryP (k + 1) u * Real.exp (-s * u) -
            dickmanAsympPoly (k + 1) u * Real.exp (-s * u)) (Ioi 0) := h1.sub h2
      have h3 := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul c
      have heq : ∫ u in Ioi (0 : ℝ), (g u - c) * Real.exp (-s * u) =
          (∫ u in Ioi (0 : ℝ), furryP (k + 1) u * Real.exp (-s * u)) -
            (∫ u in Ioi (0 : ℝ), dickmanAsympPoly (k + 1) u * Real.exp (-s * u)) -
            c * (∫ u in Ioi (0 : ℝ), Real.exp ((-s) * u)) := by
        rw [← integral_const_mul, ← integral_sub h1 h2, ← integral_sub h12 h3]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [g]; ring
      rw [heq, integral_furryP_mul_exp_neg (k + 1) hs,
        integral_dickmanAsympPoly_mul_exp_neg (k + 1) hs,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
      simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
      have hfk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfk1, hs.ne']
    have hc_zero : c = 0 := by linarith [tendsto_nhds_unique hlim_zero hlim_neg_c]
    have hcont_g : ContinuousOn (fun u : ℝ ↦ |g u| * u ^ (1 / 2 : ℝ)) (Icc 1 u₀) :=
      ((continuous_furryP (Nat.succ_pos k)).continuousOn.sub
        ((continuousOn_dickmanAsympPoly (k + 1)).mono fun u hu ↦
          show 0 < u by linarith [hu.1])).abs.mul
        (Real.continuous_rpow_const (by norm_num)).continuousOn
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
    refine ⟨max (max M₀ (2 * M)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu ↦ ?_⟩
    rcases le_or_gt u u₀ with hle | hgt
    · have hu_pos : 0 < u := zero_lt_one.trans_le hu
      have hb := hM₀ u ⟨hu, hle⟩
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hu_pos _).le)] at hb
      have hmul : |g u| ≤ M₀ * u ^ (-(1 / 2 : ℝ)) := by
        calc
          |g u| = (|g u| * u ^ (1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ M₀ * u ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hu_pos _).le
      exact hmul.trans (mul_le_mul_of_nonneg_right
        ((le_max_left M₀ (2 * M)).trans (le_max_left _ 1)) (Real.rpow_pos_of_pos hu_pos _).le)
    · have ht := htail u hgt.le
      rw [hc_zero, sub_zero] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right
        ((le_max_right M₀ (2 * M)).trans (le_max_left _ 1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) _).le)

/-- **Soundararajan's asymptotic expansion**: for every $k \in \mathbb{N}$,
$P_k(u) - \sum_{j = 0}^k D_{k - j} (\log u)^j / j! \to 0$ as $u \to \infty$. -/
theorem furryP_asymptotic_expansion (k : ℕ) :
    Filter.Tendsto (fun u : ℝ ↦ furryP k u - dickmanAsympPoly k u) Filter.atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_furryP_sub_dickmanAsympPoly_le k
  have hdom : Tendsto (fun u : ℝ ↦ C * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  rw [Real.norm_eq_abs]; exact hC u hu

/-- Explicit weight-$3$ asymptotic polynomial:
$Q_3(u) = \frac{1}{3}\zeta_3 - \frac{1}{2}\zeta_2 \log u + \frac{1}{6}(\log u)^3$. -/
theorem dickmanAsympPoly_three (u : ℝ) :
    dickmanAsympPoly 3 u =
      (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
        (1 / 6 : ℝ) * Real.log u ^ 3 := by
  simp only [dickmanAsympPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.sub_zero, Nat.reduceSub, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    dickmanConst_zero, dickmanConst_one, dickmanConst_two, dickmanConst_three]
  ring

/-- Explicit weight-$4$ asymptotic polynomial:
$Q_4(u) = \frac{1}{16}\zeta_4 + \frac{1}{3}\zeta_3 \log u - \frac{1}{4}\zeta_2 (\log u)^2 +
\frac{1}{24}(\log u)^4$. -/
theorem dickmanAsympPoly_four (u : ℝ) :
    dickmanAsympPoly 4 u =
      (1 / 16 : ℝ) * MultipleZeta.polylog 4 1 +
        (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 * Real.log u -
        (1 / 4 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u ^ 2 +
        (1 / 24 : ℝ) * Real.log u ^ 4 := by
  simp only [dickmanAsympPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.sub_zero, Nat.reduceSub, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    dickmanConst_zero, dickmanConst_one, dickmanConst_two, dickmanConst_three, dickmanConst_four]
  ring

/-- Weight-$3$ asymptotic expansion:
$P_3(u) - (\frac{1}{3}\zeta_3 - \frac{1}{2}\zeta_2 \log u + \frac{1}{6}(\log u)^3) \to 0$ as
$u \to \infty$. -/
theorem furryP_three_asymptotic :
    Filter.Tendsto
      (fun u : ℝ ↦
        furryP 3 u -
          ((1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
            (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
            (1 / 6 : ℝ) * Real.log u ^ 3))
      Filter.atTop (𝓝 0) := by
  simpa only [← dickmanAsympPoly_three] using furryP_asymptotic_expansion 3

/-- Weight-$4$ asymptotic expansion:
$P_4(u) - (\frac{1}{16}\zeta_4 + \frac{1}{3}\zeta_3 \log u - \frac{1}{4}\zeta_2 (\log u)^2 +
\frac{1}{24}(\log u)^4) \to 0$ as $u \to \infty$. -/
theorem furryP_four_asymptotic :
    Filter.Tendsto
      (fun u : ℝ ↦
        furryP 4 u -
          ((1 / 16 : ℝ) * MultipleZeta.polylog 4 1 +
            (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 * Real.log u -
            (1 / 4 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u ^ 2 +
            (1 / 24 : ℝ) * Real.log u ^ 4))
      Filter.atTop (𝓝 0) := by
  simpa only [← dickmanAsympPoly_four] using furryP_asymptotic_expansion 4

end AsymptoticExpansion

/-! ### Auxiliary Functions `auxF`, Theorem 6, Eq. , and Line-278 Errata -/

section AuxiliaryFunctionsAndTheorem6

/-- Auxiliary function family $F_k : \mathbb{R} \to \mathbb{R}$ of Broadhurst--Ohlmeyer
(lines 276--281), defined by $F_0(u) = 1$ and
$F_{k + 1}(u) = \int_{k + 1}^u \frac{F_k(t)}{t - k}\,dt$. -/
noncomputable def auxF : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u => ∫ t in (k + 1 : ℝ)..u, auxF k t / (t - (k : ℝ))

/-- Explicit recursive definition of `auxF`. -/
theorem auxF_def (k : ℕ) (u : ℝ) :
    auxF k u = match k with
      | 0 => 1
      | k + 1 => ∫ t in (k + 1 : ℝ)..u, auxF k t / (t - (k : ℝ)) := by
  cases k <;> rfl

/-- At weight $0$, $F_0(u) = 1$ for every $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem auxF_zero (u : ℝ) : auxF 0 u = 1 :=
  rfl

/-- Boundary condition: for every $k \ge 1$, $F_k(k) = 0$. -/
theorem auxF_self {k : ℕ} (hk : 1 ≤ k) : auxF k (k : ℝ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change ∫ t in (m + 1 : ℝ)..((m + 1 : ℕ) : ℝ), auxF m t / (t - (m : ℝ)) = 0
  rw [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_same]

/-- Closed form at weight $1$: for every $u > 0$, $F_1(u) = \log u$. -/
theorem auxF_one_eq_log {u : ℝ} (hu : 0 < u) : auxF 1 u = Real.log u := by
  change ∫ t in ((0 : ℕ) : ℝ) + 1..u, auxF 0 t / (t - (0 : ℕ)) = Real.log u
  have hcongr : (∫ t in ((0 : ℕ) : ℝ) + 1..u, auxF 0 t / (t - (0 : ℕ))) =
      ∫ t in (1 : ℝ)..u, t⁻¹ := by
    rw [Nat.cast_zero, zero_add]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [one_div]
  have h0 : (0 : ℝ) ∉ uIcc 1 u := fun h ↦ by
    rw [mem_uIcc] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  simpa using hcongr.trans (by rw [integral_inv h0, div_one])

/-- Identification at weight $1$: for every $u \ge 1$, $F_1(u) = P_1(u)$. -/
theorem auxF_one_eq_furryP_one {u : ℝ} (hu : 1 ≤ u) : auxF 1 u = furryP 1 u := by
  rw [auxF_one_eq_log (zero_lt_one.trans_le hu), furryP_one_eq_log hu]

private lemma hasDerivAt_auxF_and_continuousOn (k : ℕ) :
    ContinuousOn (auxF k) (Ioi ((k : ℝ) - 1)) ∧
      ∀ u : ℝ, (k : ℝ) < u → HasDerivAt (auxF (k + 1)) (auxF k u / (u - (k : ℝ))) u := by
  induction k with
  | zero =>
    refine ⟨continuousOn_const, fun u hu ↦ ?_⟩
    have hu' : 0 < u := by simpa using hu
    have heq : auxF 1 =ᶠ[𝓝 u] Real.log := by
      filter_upwards [Ioi_mem_nhds hu'] with x hx; exact auxF_one_eq_log hx
    refine ((Real.hasDerivAt_log hu'.ne').congr_of_eventuallyEq heq).congr_deriv ?_
    simp [one_div]
  | succ k ih =>
    have hcont_succ : ContinuousOn (auxF (k + 1)) (Ioi (k : ℝ)) := fun u hu ↦
      (ih.2 u hu).continuousAt.continuousWithinAt
    refine ⟨by simpa using hcont_succ, fun u hu ↦ ?_⟩
    have hf_cont : ContinuousOn
        (fun t : ℝ ↦ auxF (k + 1) t / (t - ((k + 1 : ℕ) : ℝ))) (Ioi ((k + 1 : ℕ) : ℝ)) :=
      (hcont_succ.mono (Ioi_subset_Ioi (by push_cast; linarith))).div
        (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (ne_of_gt ht)
    have hsub : uIcc (((k + 1 : ℕ) : ℝ) + 1) u ⊆ Ioi ((k + 1 : ℕ) : ℝ) := fun _ ht ↦
      (lt_min (by linarith) hu).trans_le ht.1
    exact intervalIntegral.integral_hasDerivAt_right (hf_cont.mono hsub).intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi u hu)
      (hf_cont.continuousAt (Ioi_mem_nhds hu))

/-- Continuity of `auxF k` on $(k - 1, \infty)$ for every $k \in \mathbb{N}$. -/
theorem continuousOn_auxF (k : ℕ) : ContinuousOn (auxF k) (Set.Ioi ((k : ℝ) - 1)) :=
  (hasDerivAt_auxF_and_continuousOn k).1

/-- Derivative of `auxF (k + 1)` on $(k, \infty)$: for every $k \in \mathbb{N}$ and $u > k$,
$F'_{k + 1}(u) = F_k(u) / (u - k)$. -/
theorem hasDerivAt_auxF {k : ℕ} {u : ℝ} (hu : (k : ℝ) < u) :
    HasDerivAt (auxF (k + 1)) (auxF k u / (u - (k : ℝ))) u :=
  (hasDerivAt_auxF_and_continuousOn k).2 u hu

/-- Differential recurrence for `auxF`: for every $k \in \mathbb{N}$ and $u > k$,
$(u - k) F'_{k + 1}(u) = F_k(u)$. -/
theorem mul_deriv_auxF {k : ℕ} {u : ℝ} (hu : (k : ℝ) < u) :
    (u - (k : ℝ)) * deriv (auxF (k + 1)) u = auxF k u := by
  rw [(hasDerivAt_auxF hu).deriv, mul_div_cancel₀ _ (sub_pos.mpr hu).ne']

/-- The auxiliary integral
$I_{k, n}(u) = \int_k^u P_{k - n - 1}(x - n - 1) \frac{F_n(x)}{x - n}\,dx$. -/
noncomputable def auxIntegralI (k n : ℕ) (u : ℝ) : ℝ :=
  ∫ x in (k : ℝ)..u, furryP (k - n - 1) (x - (n : ℝ) - 1) * (auxF n x / (x - (n : ℝ)))

/-- Explicit definition of `auxIntegralI`. -/
theorem auxIntegralI_def (k n : ℕ) (u : ℝ) :
    auxIntegralI k n u =
      ∫ x in (k : ℝ)..u, furryP (k - n - 1) (x - (n : ℝ) - 1) * (auxF n x / (x - (n : ℝ))) :=
  rfl

private lemma continuousOn_auxIntegralI_integrand {k n : ℕ} (hnk : n < k) (u : ℝ) :
    ContinuousOn
      (fun x : ℝ ↦ furryP (k - n - 1) (x - (n : ℝ) - 1) * (auxF n x / (x - (n : ℝ))))
      (Icc (k : ℝ) u) := by
  have hn_lt : (n : ℝ) < (k : ℝ) := by exact_mod_cast hnk
  have hP : ContinuousOn (fun x : ℝ ↦ furryP (k - n - 1) (x - (n : ℝ) - 1)) (Icc (k : ℝ) u) := by
    by_cases hm : k - n - 1 = 0
    · rw [hm]
      refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_
      have hkn : (n : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : n + 1 = k)
      exact furryP_zero_of_nonneg (by linarith [hx.1])
    · exact ((continuous_furryP (Nat.pos_of_ne_zero hm)).comp
        ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn
  have hF : ContinuousOn (fun x : ℝ ↦ auxF n x / (x - (n : ℝ))) (Icc (k : ℝ) u) :=
    ((continuousOn_auxF n).mono fun x hx ↦ show (n : ℝ) - 1 < x by linarith [hx.1]).div
      (continuousOn_id.sub continuousOn_const)
      fun x hx ↦ show x - (n : ℝ) ≠ 0 by linarith [hx.1]
  exact hP.mul hF

private lemma auxIntegralI_step {k n : ℕ} (hnk : n + 1 < k) {u : ℝ} (hu : (k : ℝ) ≤ u) :
    auxIntegralI k (n + 1) u + auxIntegralI k n u =
      furryP (k - n - 1) (u - (n : ℝ) - 1) * auxF (n + 1) u := by
  have hnk' : n < k := Nat.lt_of_succ_lt hnk
  have hn_lt : (n : ℝ) < (k : ℝ) := by exact_mod_cast hnk'
  set m : ℕ := k - n - 2
  have hm1 : k - n - 1 = m + 1 := by omega
  have hm0 : k - (n + 1) - 1 = m := by omega
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ furryP (k - (n + 1) - 1) (x - ((n + 1 : ℕ) : ℝ) - 1) *
        (auxF (n + 1) x / (x - ((n + 1 : ℕ) : ℝ)))) volume (k : ℝ) u := by
    have hc := continuousOn_auxIntegralI_integrand hnk u
    rw [← uIcc_of_le hu] at hc; exact hc.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ furryP (k - n - 1) (x - (n : ℝ) - 1) * (auxF n x / (x - (n : ℝ))))
      volume (k : ℝ) u := by
    have hc := continuousOn_auxIntegralI_integrand hnk' u
    rw [← uIcc_of_le hu] at hc; exact hc.intervalIntegrable
  rw [auxIntegralI_def, auxIntegralI_def, ← intervalIntegral.integral_add hint1 hint2]
  have hcontH : ContinuousOn
      (fun x : ℝ ↦ furryP (k - n - 1) (x - (n : ℝ) - 1) * auxF (n + 1) x) (Icc (k : ℝ) u) := by
    have hP : ContinuousOn (fun x : ℝ ↦ furryP (k - n - 1) (x - (n : ℝ) - 1)) (Icc (k : ℝ) u) := by
      rw [hm1]
      exact ((continuous_furryP (Nat.succ_pos m)).comp
        ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn
    have hF : ContinuousOn (auxF (n + 1)) (Icc (k : ℝ) u) :=
      (continuousOn_auxF (n + 1)).mono fun x hx ↦
        show ((n + 1 : ℕ) : ℝ) - 1 < x by push_cast; linarith [hx.1]
    exact hP.mul hF
  have hkm : (m : ℝ) + 1 = (k : ℝ) - (n : ℝ) - 1 := by
    have hcast : ((m + 1 + n + 1 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast (by omega : m + 1 + n + 1 = k)
    push_cast at hcast; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcontH
    (fun x hx ↦ by
      have hP : HasDerivAt (fun t : ℝ ↦ furryP (k - n - 1) (t - (n : ℝ) - 1))
          (furryP m (x - (n : ℝ) - 1 - 1) / (x - (n : ℝ) - 1)) x := by
        rw [hm1]
        simpa [Function.comp_def] using (hasDerivAt_furryP m (by linarith [hx.1])).comp x
          (((hasDerivAt_id' x).sub_const (n : ℝ)).sub_const 1)
      have hF : HasDerivAt (auxF (n + 1)) (auxF n x / (x - (n : ℝ))) x :=
        hasDerivAt_auxF (hn_lt.trans hx.1)
      refine (hP.mul hF).congr_deriv ?_
      rw [hm0]; push_cast
      rw [show x - ((n : ℝ) + 1) - 1 = x - (n : ℝ) - 1 - 1 by ring,
        show x - ((n : ℝ) + 1) = x - (n : ℝ) - 1 by ring]; ring)
    (hint1.add hint2)
  have hHk : furryP (k - n - 1) ((k : ℝ) - (n : ℝ) - 1) * auxF (n + 1) (k : ℝ) = 0 := by
    rw [hm1, ← hkm, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
      furryP_self (Nat.succ_pos m), zero_mul]
  rw [hftc, hHk, sub_zero]

/-- Integration-by-parts evaluation of the auxiliary integral $I_{k, n}(u)$: for all natural
numbers $n < k$ and every real $u \ge k$,
$I_{k, n}(u) = \sum_{j = 0}^n (-1)^{n - j} P_{k - j}(u - j) F_j(u)$. -/
theorem theorem6_auxIntegralI {k n : ℕ} (hnk : n < k) {u : ℝ} (hu : (k : ℝ) ≤ u) :
    auxIntegralI k n u =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * furryP (k - j) (u - (j : ℝ)) * auxF j u := by
  induction n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [auxIntegralI_def, zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero,
      sub_zero, auxF_zero, one_div, pow_zero, one_mul, mul_one, Nat.add_sub_cancel]
    have hcongr :
        (∫ x in ((m + 1 : ℕ) : ℝ)..u, furryP m (x - 1) * x⁻¹) =
          ∫ x in (m + 1 : ℝ)..u, furryP m (x - 1) / x := by
      push_cast; exact intervalIntegral.integral_congr fun x _ ↦ by rw [div_eq_mul_inv]
    rw [hcongr, ← furryP_eq_integral m (by exact_mod_cast hu)]
  | succ n ih =>
    have hstep := auxIntegralI_step hnk hu
    have hprev := ih (Nat.lt_of_succ_lt hnk)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsum_neg :
        ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n + 1 - j) * furryP (k - j) (u - (j : ℝ)) * auxF j u =
          -∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * furryP (k - j) (u - (j : ℝ)) * auxF j u := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
    rw [hsum_neg, ← hprev, show u - ((n + 1 : ℕ) : ℝ) = u - (n : ℝ) - 1 by push_cast; ring,
      show k - (n + 1) = k - n - 1 by omega]
    linarith

/-- Recursion expressing $F_k(u)$ in terms of $P_{k - j}(u - j)$ and lower-weight $F_j(u)$: for
every $k \ge 1$ and $u \ge k$,
$F_k(u) = \sum_{j = 0}^{k - 1} (-1)^{k - j - 1} P_{k - j}(u - j) F_j(u)$. -/
theorem auxF_recursion {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : (k : ℝ) ≤ u) :
    auxF k u =
      ∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ (k - j - 1) * furryP (k - j) (u - (j : ℝ)) * auxF j u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hthm := theorem6_auxIntegralI (k := m + 1) (n := m) (Nat.lt_succ_self m) hu
  have hI : auxIntegralI (m + 1) m u = auxF (m + 1) u := by
    rw [auxIntegralI_def]
    change (∫ x in ((m + 1 : ℕ) : ℝ)..u,
      furryP (m + 1 - m - 1) (x - (m : ℝ) - 1) * (auxF m x / (x - (m : ℝ)))) =
      ∫ x in (m + 1 : ℝ)..u, auxF m x / (x - (m : ℝ))
    push_cast
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by exact_mod_cast hu)] at hx
    rw [show m + 1 - m - 1 = 0 by omega, furryP_zero_of_nonneg (by linarith [hx.1]), one_mul]
  rw [← hI, hthm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show m + 1 - j - 1 = m - j by omega]

/-- Counterexample showing that the auxiliary family `auxF` satisfying the $P_k$/$F_k$ recursion
and $F_k(k) = 0$ fails the shifted differential equation $(u - k) F'_{k + 1}(u) = F_k(u - 1)$ at
$k = 1, u = 3$ (the right-hand side is $F_1(3) = \log 3$, not $F_1(2) = \log 2$). -/
theorem errata_line278_counterexample :
    ((3 : ℝ) - 1) * deriv (auxF 2) 3 ≠ auxF 1 (3 - 1) := by
  have hlhs : ((3 : ℝ) - 1) * deriv (auxF 2) 3 = Real.log 3 := by
    simpa [auxF_one_eq_log (by norm_num : (0 : ℝ) < 3)] using
      mul_deriv_auxF (k := 1) (u := 3) (by norm_num)
  have hrhs : auxF 1 (3 - 1) = Real.log 2 := by
    rw [show (3 : ℝ) - 1 = 2 by norm_num, auxF_one_eq_log (by norm_num)]
  rw [hlhs, hrhs]
  exact ne_of_gt (Real.log_lt_log (by norm_num) (by norm_num))

/-- Converse counterexample: any function $\widetilde{F}_2$ continuous on $[2, 3]$ solving the
shifted differential equation $(u - 1)\widetilde{F}_2'(u) = F_1(u - 1)$ on $(2, 3)$ with
$\widetilde{F}_2(2) = 0$ fails the $P_k$/$F_k$ recursion at $k = 2, u = 3$. -/
theorem errata_line278_alt_counterexample {F2 : ℝ → ℝ}
    (hcont : ContinuousOn F2 (Set.Icc 2 3)) (hinit : F2 2 = 0)
    (hode : ∀ u ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt F2 (auxF 1 (u - 1) / (u - 1)) u) :
    F2 3 ≠ -furryP 2 3 * auxF 0 3 + furryP 1 (3 - 1) * auxF 1 3 := by
  have hrec : auxF 2 3 = -furryP 2 3 * auxF 0 3 + furryP 1 (3 - 1) * auxF 1 3 := by
    have h := auxF_recursion (k := 2) (by decide) (u := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.reduceSub, Nat.cast_zero, Nat.cast_one, sub_zero, pow_one, pow_zero, one_mul,
      neg_one_mul] at h
    exact h
  rw [← hrec]
  have hcont1 : ContinuousOn (fun t : ℝ ↦ Real.log (t - 1) / (t - 1)) (Icc 2 3) :=
    (((continuousOn_id (s := Icc (2 : ℝ) 3)).sub continuousOn_const).log
      fun t ht ↦ show t - 1 ≠ 0 by linarith [ht.1]).div
      (continuousOn_id.sub continuousOn_const) fun t ht ↦ show t - 1 ≠ 0 by linarith [ht.1]
  have hcont2 : ContinuousOn (fun t : ℝ ↦ Real.log t / (t - 1)) (Icc 2 3) :=
    ((continuousOn_id (s := Icc (2 : ℝ) 3)).log fun t ht ↦ show t ≠ 0 by linarith [ht.1]).div
      (continuousOn_id.sub continuousOn_const) fun t ht ↦ show t - 1 ≠ 0 by linarith [ht.1]
  have hF2_val : F2 3 = ∫ t in (2 : ℝ)..3, Real.log (t - 1) / (t - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (2 : ℝ) ≤ 3)
      hcont
      (fun t ht ↦ by have hd := hode t ht; rwa [auxF_one_eq_log (by linarith [ht.1])] at hd)
      (by rw [← uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hcont1; exact hcont1.intervalIntegrable)
    linarith
  have haux_val : auxF 2 3 = ∫ t in (2 : ℝ)..3, Real.log t / (t - 1) := by
    change ∫ t in ((1 : ℕ) : ℝ) + 1..3, auxF 1 t / (t - (1 : ℕ)) = _
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    rw [Nat.cast_one, auxF_one_eq_log (by linarith [ht.1])]
  have hdiff : auxF 2 3 - F2 3 =
      ∫ t in (2 : ℝ)..3, (Real.log t - Real.log (t - 1)) / (t - 1) := by
    rw [haux_val, hF2_val, ← intervalIntegral.integral_sub
      (by rw [← uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hcont2; exact hcont2.intervalIntegrable)
      (by rw [← uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hcont1; exact hcont1.intervalIntegrable)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpos : 0 < ∫ t in (2 : ℝ)..3, (Real.log t - Real.log (t - 1)) / (t - 1) :=
    intervalIntegral.integral_pos (by norm_num : (2 : ℝ) < 3)
      ((hcont2.sub hcont1).congr fun t _ ↦ by dsimp; ring)
      (fun t ht ↦ div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [ht.1]) (by linarith)))
        (by linarith [ht.1]))
      ⟨5 / 2, ⟨by norm_num, by norm_num⟩,
        div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))) (by norm_num)⟩
  linarith

/-- Concrete instantiation of `errata_line278_alt_counterexample` for the explicit solution
$\widetilde{F}_2(u) = \frac{1}{2} \log(u - 1)^2$ of $(u - 1)\widetilde{F}_2'(u) = F_1(u - 1)$
with $\widetilde{F}_2(2) = 0$. -/
theorem errata_line278_explicit_solution :
    Real.log (3 - 1) ^ 2 / 2 ≠ -furryP 2 3 * auxF 0 3 + furryP 1 (3 - 1) * auxF 1 3 := by
  refine errata_line278_alt_counterexample (F2 := fun u : ℝ ↦ Real.log (u - 1) ^ 2 / 2) ?_ ?_ ?_
  · exact ((((continuousOn_id (s := Icc (2 : ℝ) 3)).sub continuousOn_const).log
      fun t ht ↦ show t - 1 ≠ 0 by linarith [ht.1]).pow 2).div_const 2
  · norm_num
  · intro u hu
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) ((u - 1)⁻¹) u := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hu1.ne').comp u ((hasDerivAt_id' u).sub_const 1)
    refine ((hd.pow 2).div_const 2).congr_deriv ?_
    rw [auxF_one_eq_log hu1, pow_one]
    field_simp [hu1.ne']; push_cast; ring

end AuxiliaryFunctionsAndTheorem6

end Papers.arxiv_2305_00563
