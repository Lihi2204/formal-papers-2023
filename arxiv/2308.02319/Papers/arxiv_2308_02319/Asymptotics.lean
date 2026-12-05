module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import PaperLib.NumberTheory.LSeries.FractionalIntegral
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2308_02319.EllipticBetaIntegral
public import Papers.arxiv_2308_02319.HyperbolaLattice

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Asymptotic Expansion for the Summatory Function of $\varrho(n)$

This module formalizes the asymptotic derivation for the summatory function
$\sum_{1 \le n \le x} \varrho(n)$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), completing the proof of the main asymptotic theorem of Bridges–Bringmann–Franke
(`arXiv:2308.02319`):
$$\sum_{1 \le n \le x} \varrho(n) =
  \frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{4\pi} x^{2/3} + 2^{3/2} \zeta(1/2) \sqrt{x}
  + O(x^{1/3}).$$

## Main declarations

* `Papers.arxiv_2308_02319.abel_summation_hyperbola_sqrt`,
  `Papers.arxiv_2308_02319.abs_hyperbola_sqrt_sum_sub_abel_le`: Abel partial summation for
  $\sum_{1 \le n \le x^{1/3}} \sqrt{n^2 + 8x/n}$.
* `Papers.arxiv_2308_02319.integral_hyperbola_eq_ellipticTailIntegral`,
  `Papers.arxiv_2308_02319.abs_hyperbola_sqrt_sum_sub_elliptic_le`: change of variables into
  `ellipticTailIntegral` and near-zero $F(y)$ expansion.
* `Papers.arxiv_2308_02319.fracpart_integral_split`,
  `Papers.arxiv_2308_02319.abs_hyperbola_sqrt_sum_sub_asymptotic_le`: splitting and bounding the
  fractional-part integral using the integral representation of $\zeta(1/2)$.
* `Papers.arxiv_2308_02319.abs_summatory_varrho_sub_main_le`,
  `Papers.arxiv_2308_02319.summatory_varrho_asymptotic_real`,
  `Papers.arxiv_2308_02319.summatory_varrho_asymptotic`: quantitative and $O(x^{1/3})$ forms of
  the main theorem over $\mathbb{R}$ and $\mathbb{C}$.
* `Papers.arxiv_2308_02319.summatory_varrho_main_term_isEquivalent`: leading-term asymptotic
  equivalence deduced directly from the main theorem.
* `Papers.arxiv_2308_02319.summatory_divisor_asymptotic`: Dirichlet's two-term divisor
  asymptotic for comparison.
-/

public section

namespace Papers.arxiv_2308_02319

open Asymptotics Filter MeasureTheory PaperLib
open scoped Topology

/-! ### Power, derivative, and integrability helpers -/

private lemma rpow_one_third_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x ^ ((1 : ℝ) / 3) :=
  Real.one_le_rpow hx (by norm_num)

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_third_pow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = Real.sqrt x := by
  rw [← Real.rpow_mul hx, Real.sqrt_eq_rpow]
  norm_num

private lemma hasDerivAt_hyperbolaSqrt {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 8 * x / s))
      ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ ↦ 8 * x / s) (-(8 * x / t ^ 2)) t := by
    have hi := (hasDerivAt_inv ht.ne').const_mul (8 * x)
    refine hi.congr_deriv ?_
    ring
  have hsum : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 8 * x / s) (2 * t - 8 * x / t ^ 2) t := by
    simpa [sub_eq_add_neg] using h1.fun_add h2
  have hpos : t ^ 2 + 8 * x / t ≠ 0 := by positivity
  refine (HasDerivAt.sqrt hsum hpos).congr_deriv ?_
  have hs : Real.sqrt (t ^ 2 + 8 * x / t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [ht.ne', hs]
  ring

private lemma continuousOn_sqrt_sq_add_div (x : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8 * x / t)) (Set.Ici 1) := by
  refine Real.continuous_sqrt.comp_continuousOn ((continuous_pow 2).continuousOn.add ?_)
  exact continuousOn_const.div continuous_id.continuousOn fun t ht ↦
    by linarith [Set.mem_Ici.mp ht]

private lemma continuousOn_hyperbolaSqrt_deriv {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ (t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t))
      (Set.Ici 1) := by
  refine ContinuousOn.div ?_ (continuousOn_sqrt_sq_add_div x) fun t ht ↦ ?_
  · refine continuous_id.continuousOn.sub ?_
    exact continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦
      pow_ne_zero 2 (by linarith [Set.mem_Ici.mp ht])
  · have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

private lemma continuousOn_hyperbolaSqrt_main {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t))
      (Set.Ici 1) := by
  refine ContinuousOn.div ?_ (continuousOn_sqrt_sq_add_div x) fun t ht ↦ ?_
  · refine (continuous_pow 2).continuousOn.sub ?_
    exact continuousOn_const.div continuous_id.continuousOn fun t ht ↦
      by linarith [Set.mem_Ici.mp ht]
  · have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

private lemma intervalIntegrable_mul_fract {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t ↦ g t * Int.fract t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine hc.integrableOn_Icc.norm.mono'
    ((hc.aestronglyMeasurable measurableSet_Icc).mul measurable_id.fract.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Int.fract_nonneg t)]
  exact (mul_le_mul_of_nonneg_left (Int.fract_lt_one t).le (abs_nonneg _)).trans_eq (mul_one _)

private lemma sum_Icc_zero_indicator (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k = 0 then (0 : ℝ) else 1)) = (⌊t⌋₊ : ℝ) := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊), Nat.zero_add,
    Finset.sum_insert (by simp)]
  have h1 : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, if k = 0 then (0 : ℝ) else (1 : ℝ)) =
      ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [hk0]
  rw [h1]
  simp

private lemma sum_Icc_zero_mul_indicator (f : ℝ → ℝ) (u : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊u⌋₊, f k * (if k = 0 then (0 : ℝ) else 1)) =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊u⌋₊), Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, mul_zero, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
  simp [hn0]

/-! ### Abel partial summation -/

/-- Abel partial summation identity for the hyperbola square-root sum: for every $x \ge 1$ with
$u = x^{1/3}$,
$\sum_{1 \le n \le u} \sqrt{n^2 + 8x/n} = 3 u \lfloor u \rfloor
  - \int_1^u \frac{t^2 - 4x/t}{\sqrt{t^2 + 8x/t}}\, dt
  + \int_1^u \frac{t - 4x/t^2}{\sqrt{t^2 + 8x/t}} \{t\}\, dt$. -/
theorem abel_summation_hyperbola_sqrt {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n) =
      (⌊x ^ ((1 : ℝ) / 3)⌋₊ : ℝ) * (3 * x ^ ((1 : ℝ) / 3)) -
        (∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
          (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) +
        ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
          ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_cube : u ^ 3 = x := rpow_one_third_cube hx_pos.le
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + 8 * x / t)
  let g : ℝ → ℝ := fun t ↦ (t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)
  have hf_hasDeriv : ∀ t ∈ Set.Icc 1 u, HasDerivAt f (g t) t := fun t ht ↦
    hasDerivAt_hyperbolaSqrt hx_pos (lt_of_lt_of_le zero_lt_one ht.1)
  have hf_diff : ∀ t ∈ Set.Icc 1 u, DifferentiableAt ℝ f t := fun t ht ↦
    (hf_hasDeriv t ht).differentiableAt
  have hg_cont : ContinuousOn g (Set.Icc 1 u) :=
    (continuousOn_hyperbolaSqrt_deriv hx_pos.le).mono fun _ ht ↦ ht.1
  have hf_eqOn : Set.EqOn (deriv f) g (Set.Icc 1 u) := fun t ht ↦ (hf_hasDeriv t ht).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc 1 u) :=
    hg_cont.integrableOn_Icc.congr_fun hf_eqOn.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ c (rfl : c 0 = 0) u hf_diff hf_int
  rw [sum_Icc_zero_mul_indicator f u, sum_Icc_zero_indicator u] at habel
  have hfu : f u = 3 * u := by
    dsimp [f]
    have hrad : u ^ 2 + 8 * x / u = (3 * u) ^ 2 := by
      rw [← hu_cube]; field_simp [hu_pos.ne']; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hmain_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t))
      (Set.Icc 1 u) := (continuousOn_hyperbolaSqrt_main hx_pos.le).mono fun _ ht ↦ ht.1
  have hint_main : IntervalIntegrable
      (fun t : ℝ ↦ (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) volume 1 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu1).mpr hmain_cont.integrableOn_Icc
  have hint_fract : IntervalIntegrable (fun t : ℝ ↦ g t * Int.fract t) volume 1 u :=
    intervalIntegrable_mul_fract hu1 hg_cont
  have hint_eq :
      (∫ t in Set.Ioc 1 u, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
        (∫ t in (1 : ℝ)..u, (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) -
          ∫ t in (1 : ℝ)..u, g t * Int.fract t := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (fun t : ℝ ↦ (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t) - g t * Int.fract t)
        (Set.Ioc 1 u) := by
      intro t ht
      have ht_icc : t ∈ Set.Icc 1 u := Set.Ioc_subset_Icc_self ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_icc.1
      have hfl : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        rw [natCast_floor_eq_intCast_floor ht_pos.le, ← Int.self_sub_floor]; ring
      dsimp only
      rw [hf_eqOn ht_icc, sum_Icc_zero_indicator t, hfl]
      dsimp [g]
      field_simp [ht_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hu1,
      intervalIntegral.integral_sub hint_main hint_fract]
  rw [habel, hfu, hint_eq]
  dsimp [g]
  ring

/-- Quantitative Abel-summation approximation for the hyperbola square-root sum: replacing
$\lfloor x^{1/3} \rfloor$ by $x^{1/3}$ incurs error at most $3 x^{1/3}$ for $x \ge 1$. -/
theorem abs_hyperbola_sqrt_sum_sub_abel_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n) -
        (3 * x ^ ((2 : ℝ) / 3) -
          (∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
            (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) +
          ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
            ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t)| ≤
      3 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg hx0 _
  have hu_sq : u ^ 2 = x ^ ((2 : ℝ) / 3) := rpow_one_third_sq hx0
  rw [abel_summation_hyperbola_sqrt hx]
  have hdiff :
      ((⌊u⌋₊ : ℝ) * (3 * u) -
          (∫ t in (1 : ℝ)..u, (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) +
          ∫ t in (1 : ℝ)..u,
            ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t) -
        (3 * x ^ ((2 : ℝ) / 3) -
          (∫ t in (1 : ℝ)..u, (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)) +
          ∫ t in (1 : ℝ)..u,
            ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t) =
        ((⌊u⌋₊ : ℝ) - u) * (3 * u) := by
    rw [← hu_sq]; ring
  change |(_ - _)| ≤ 3 * u
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * u)]
  have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
  have hu_lt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have habs_fl : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_right habs_fl (by positivity)).trans_eq (one_mul _)

/-! ### Change of variables into `ellipticTailIntegral` -/

/-- Substitution $t = 2 x^{1/3} r$ identifies the smooth Abel-summation integral with the
elliptic tail integral `ellipticTailIntegral (1 / (2 * x ^ (1 / 3)))`. -/
theorem integral_hyperbola_eq_ellipticTailIntegral {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
        (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t) =
      2 * x ^ ((2 : ℝ) / 3) * ellipticTailIntegral (1 / (2 * x ^ ((1 : ℝ) / 3))) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_cube : u ^ 3 = x := rpow_one_third_cube hx0
  have hu_sq : u ^ 2 = x ^ ((2 : ℝ) / 3) := rpow_one_third_sq hx0
  have hy_le : 1 / (2 * u) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [ellipticTailIntegral_eq_intervalIntegral hy_le]
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 - 4 * x / t) / Real.sqrt (t ^ 2 + 8 * x / t)
  have hc1 : 2 * u * (1 / (2 * u)) = 1 := by field_simp [hu_pos.ne']
  have hc2 : 2 * u * (1 / 2) = u := by ring
  have hmul : ∫ t in (1 : ℝ)..u, g t = 2 * u * ∫ r in (1 / (2 * u))..(1 / 2), g (2 * u * r) := by
    have h := (intervalIntegral.mul_integral_comp_mul_left (a := 1 / (2 * u)) (b := 1 / 2)
      (c := 2 * u) (f := g)).symm
    rwa [hc1, hc2] at h
  have hcongr : Set.EqOn (fun r : ℝ ↦ g (2 * u * r)) (fun r : ℝ ↦ u * ellipticIntegrand r)
      (Set.uIcc (1 / (2 * u)) (1 / 2)) := by
    intro r hr
    rw [Set.uIcc_of_le hy_le] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have hrad : (2 * u * r) ^ 2 + 8 * x / (2 * u * r) = (4 * u ^ 2 / r) * (1 + r ^ 3) := by
      rw [← hu_cube]; field_simp [hu_pos.ne', hr_pos.ne']; ring
    have hsqrt_rad : Real.sqrt ((2 * u * r) ^ 2 + 8 * x / (2 * u * r)) =
        (2 * u / Real.sqrt r) * Real.sqrt (1 + r ^ 3) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        show 4 * u ^ 2 = (2 * u) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hr52 : r ^ ((5 : ℝ) / 2) = r ^ 2 * Real.sqrt r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; norm_num
    have hr_neg : r ^ (-(1 : ℝ) / 2) = (Real.sqrt r)⁻¹ := by
      rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hr_pos.le]
    change ((2 * u * r) ^ 2 - 4 * x / (2 * u * r)) /
        Real.sqrt ((2 * u * r) ^ 2 + 8 * x / (2 * u * r)) = u * ellipticIntegrand r
    rw [ellipticIntegrand_apply, hsqrt_rad, hr52, hr_neg, ← hu_cube]
    have hsr : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    have hsq1 : Real.sqrt (1 + r ^ 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    field_simp [hu_pos.ne', hr_pos.ne', hsr, hsq1]
    nlinarith [hsr_sq]
  rw [hmul, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, ← hu_sq]
  ring

/-- Near-zero elliptic-tail expansion of the hyperbola square-root sum: for every $x \ge 1$,
$\bigl|\sum_{1 \le n \le x^{1/3}} \sqrt{n^2 + 8x/n} - ((3 - 2 F(0)) x^{2/3} - 2\sqrt{2x}
  + \int_1^{x^{1/3}} \frac{t - 4x/t^2}{\sqrt{t^2 + 8x/t}} \{t\}\, dt)\bigr| \le 4 x^{1/3}$. -/
theorem abs_hyperbola_sqrt_sum_sub_elliptic_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n) -
        ((3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3) - 2 * Real.sqrt (2 * x) +
          ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
            ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t)| ≤
      4 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_cube : u ^ 3 = x := rpow_one_third_cube hx0
  have hu_sq : u ^ 2 = x ^ ((2 : ℝ) / 3) := rpow_one_third_sq hx0
  set y := 1 / (2 * u)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hF := abs_ellipticTailIntegral_sub_le hy0 hy1
  have hsqrt_term : 2 * x ^ ((2 : ℝ) / 3) * (2 * Real.sqrt y) = 2 * Real.sqrt (2 * x) := by
    have hlhs : 0 ≤ 2 * x ^ ((2 : ℝ) / 3) * (2 * Real.sqrt y) := by positivity
    have hrhs : 0 ≤ 2 * Real.sqrt (2 * x) := by positivity
    rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
    congr 1
    simp only [mul_pow, Real.sq_sqrt hy0, Real.sq_sqrt (by positivity : 0 ≤ 2 * x)]
    rw [← hu_sq, ← hu_cube]
    dsimp [y]
    field_simp [hu_pos.ne']
  have htail_bound :
      |2 * x ^ ((2 : ℝ) / 3) * (ellipticTailIntegral y - ellipticTailIntegral 0 -
          2 * Real.sqrt y)| ≤ u := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hy72 : y ^ ((7 : ℝ) / 2) = y ^ 3 * Real.sqrt y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 3, ← Real.rpow_add (by positivity : 0 < y)]
      norm_num
    have hsy_le : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2 * x ^ ((2 : ℝ) / 3))
    refine hmul.trans ?_
    rw [hy72, ← hu_sq]
    have hstep1 : 2 * u ^ 2 * ((5 / 7) * (y ^ 3 * Real.sqrt y)) ≤
        2 * u ^ 2 * ((5 / 7) * (y ^ 3 * 1)) := by gcongr
    have hstep2 : 2 * u ^ 2 * ((5 / 7) * (y ^ 3 * 1)) = 5 / 28 * u⁻¹ := by
      dsimp [y]; field_simp [hu_pos.ne']; ring
    have hstep3 : 5 / 28 * u⁻¹ ≤ u := by
      have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
      linarith
    exact hstep1.trans (hstep2.trans_le hstep3)
  have habel := abs_hyperbola_sqrt_sum_sub_abel_le hx
  rw [integral_hyperbola_eq_ellipticTailIntegral hx] at habel
  set S := ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)
  set J := ∫ t in (1 : ℝ)..u,
    ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t
  have hsplit : S - ((3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3) -
        2 * Real.sqrt (2 * x) + J) =
      (S - (3 * x ^ ((2 : ℝ) / 3) - 2 * x ^ ((2 : ℝ) / 3) * ellipticTailIntegral y + J)) -
        2 * x ^ ((2 : ℝ) / 3) * (ellipticTailIntegral y - ellipticTailIntegral 0 -
          2 * Real.sqrt y) := by
    linear_combination -hsqrt_term
  change |S - ((3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3) -
    2 * Real.sqrt (2 * x) + J)| ≤ 4 * u
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add habel htail_bound).trans_eq (by ring))

/-! ### Fractional-part integral split and estimates -/

private lemma continuousOn_rpow_three_halves_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2) / Real.sqrt (t ^ 3 + 8 * x)) (Set.Ici 1) := by
  refine ContinuousOn.div ?_ ?_ fun t ht ↦ ?_
  · exact (Real.continuous_rpow_const (by norm_num)).continuousOn
  · exact Real.continuous_sqrt.comp_continuousOn
      ((continuous_pow 3).continuousOn.add continuousOn_const)
  · have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

private lemma continuousOn_inv_rpow_three_halves_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ ↦ (t ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 3 + 8 * x))⁻¹)
      (Set.Ici 1) := by
  refine ContinuousOn.inv₀ ?_ fun t ht ↦ ?_
  · refine (Real.continuous_rpow_const (by norm_num)).continuousOn.mul ?_
    exact Real.continuous_sqrt.comp_continuousOn
      ((continuous_pow 3).continuousOn.add continuousOn_const)
  · have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    exact mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _))
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private lemma continuousOn_inv_rpow_three_halves_mul_sqrt_one_add {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹)
      (Set.Ici 1) := by
  refine ContinuousOn.inv₀ ?_ fun t ht ↦ ?_
  · refine (Real.continuous_rpow_const (by norm_num)).continuousOn.mul ?_
    refine Real.continuous_sqrt.comp_continuousOn ?_
    exact continuousOn_const.add ((continuous_pow 3).continuousOn.div_const (8 * x))
  · have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    exact mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _))
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- Splitting the fractional-part integral over $t \in [1, x^{1/3}]$ into $I_1 - 4 x I_2$. -/
theorem fracpart_integral_split {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
        ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t =
      (∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
          (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x)) -
        4 * x * ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
          Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 3 + 8 * x)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  let f₁ : ℝ → ℝ := fun t ↦ (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x)
  let f₂ : ℝ → ℝ := fun t ↦ Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 3 + 8 * x))
  have hint1 : IntervalIntegrable f₁ volume 1 u := by
    have h := intervalIntegrable_mul_fract hu1
      ((continuousOn_rpow_three_halves_div_sqrt hx0).mono fun _ ht ↦ ht.1)
    refine h.congr (fun t _ ↦ ?_)
    dsimp [f₁]
    ring
  have hint2 : IntervalIntegrable f₂ volume 1 u := by
    have h := intervalIntegrable_mul_fract hu1
      ((continuousOn_inv_rpow_three_halves_mul_sqrt hx0).mono fun _ ht ↦ ht.1)
    refine h.congr (fun t _ ↦ ?_)
    dsimp [f₂]
    ring
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t)
      (fun t : ℝ ↦ f₁ t - (4 * x) * f₂ t) (Set.uIcc 1 u) := by
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hrad : t ^ 2 + 8 * x / t = (t ^ 3 + 8 * x) / t := by
      field_simp [ht_pos.ne']
    have hsqrt_rad : Real.sqrt (t ^ 2 + 8 * x / t) = Real.sqrt (t ^ 3 + 8 * x) / Real.sqrt t := by
      rw [hrad, Real.sqrt_div (by positivity)]
    have ht32 : t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
      calc
        t ^ ((3 : ℝ) / 2) = t ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
        _ = t ^ (1 : ℝ) * t ^ ((1 : ℝ) / 2) := Real.rpow_add ht_pos _ _
        _ = t * Real.sqrt t := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    have hsr : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
    have hsq3 : Real.sqrt (t ^ 3 + 8 * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsr_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    dsimp only [f₁, f₂]
    rw [hsqrt_rad, ht32]
    field_simp [ht_pos.ne', hsr, hsq3]
    rw [hsr_sq]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub hint1 (hint2.const_mul (4 * x)),
    intervalIntegral.integral_const_mul]

private lemma abs_fracpart_first_term_le {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
        (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x)| ≤
      x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x)) volume 1 u := by
    have h := intervalIntegrable_mul_fract hu1
      ((continuousOn_rpow_three_halves_div_sqrt hx0).mono fun _ ht ↦ ht.1)
    refine h.congr (fun t _ ↦ ?_)
    ring
  have hnonneg : 0 ≤ ∫ t in (1 : ℝ)..u,
      (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x) := by
    refine intervalIntegral.integral_nonneg hu1 fun t ht ↦ ?_
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Int.fract_nonneg t))
      (Real.sqrt_nonneg _)
  have hle_one : ∫ t in (1 : ℝ)..u,
      (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x) ≤
      ∫ _ in (1 : ℝ)..u, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hu1 hint intervalIntegrable_const fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hsqrt_pos : 0 < Real.sqrt (t ^ 3 + 8 * x) := Real.sqrt_pos.mpr (by positivity)
    have hpow_le : t ^ ((3 : ℝ) / 2) ≤ Real.sqrt (t ^ 3 + 8 * x) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg ht_pos.le _)]
      apply Real.sqrt_le_sqrt
      have hsq : (t ^ ((3 : ℝ) / 2)) ^ 2 = t ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]
        norm_num
      linarith
    have hnum_le : t ^ ((3 : ℝ) / 2) * Int.fract t ≤ Real.sqrt (t ^ 3 + 8 * x) :=
      calc
        t ^ ((3 : ℝ) / 2) * Int.fract t ≤ t ^ ((3 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Int.fract_lt_one t).le (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ ((3 : ℝ) / 2) := mul_one _
        _ ≤ Real.sqrt (t ^ 3 + 8 * x) := hpow_le
    exact (div_le_one hsqrt_pos).mpr hnum_le
  rw [abs_of_nonneg hnonneg]
  have hconst : ∫ _ in (1 : ℝ)..u, (1 : ℝ) = u - 1 := by simp
  linarith [hle_one, hconst]

private lemma four_mul_fracpart_second_eq {x : ℝ} (hx : 1 ≤ x) :
    4 * x * ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
        Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 3 + 8 * x)) =
      Real.sqrt (2 * x) * ∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
        Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x))) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 3 + 8 * x)))
      (fun t : ℝ ↦ (Real.sqrt (8 * x))⁻¹ *
        (Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))))
      (Set.uIcc 1 u) := by
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    have hrad : t ^ 3 + 8 * x = (8 * x) * (1 + t ^ 3 / (8 * x)) := by
      field_simp [hx_pos.ne']
      ring
    dsimp only
    rw [hrad, Real.sqrt_mul (by positivity)]
    have hsr : Real.sqrt (8 * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hsr]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hlhs : 0 ≤ 4 * x * (Real.sqrt (8 * x))⁻¹ := by positivity
  have hrhs : 0 ≤ Real.sqrt (2 * x) := by positivity
  rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hx_pos.ne']
  ring

private lemma abs_one_sub_inv_sqrt_one_add_le {y : ℝ} (hy : 0 ≤ y) :
    |1 - (Real.sqrt (1 + y))⁻¹| ≤ (1 / 2) * y := by
  set s := Real.sqrt (1 + y)
  have hs1 : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + y)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_sq : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hid : 1 - s⁻¹ = y / (s * (s + 1)) := by
    have hne : s * (s + 1) ≠ 0 := by positivity
    field_simp [hs_pos.ne', hne]
    linarith [hs_sq]
  have hnn : 0 ≤ 1 - s⁻¹ := by rw [hid]; positivity
  rw [abs_of_nonneg hnn, hid]
  have hden : 2 ≤ s * (s + 1) := by nlinarith
  calc
    y / (s * (s + 1)) ≤ y / 2 := div_le_div_of_nonneg_left hy (by norm_num) hden
    _ = (1 / 2) * y := by ring

private lemma integrableOn_fract_div_rpow_Ioi :
    IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ ((3 : ℝ) / 2)) (Set.Ioi (1 : ℝ)) := by
  have hbase := RiemannZeta.integrableOn_fract_rpow_Ioi (σ := 1 / 2) (by norm_num)
  refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := lt_trans zero_lt_one (Set.mem_Ioi.mp ht)
  dsimp only
  rw [show -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg ht_pos.le,
    ← div_eq_mul_inv]

private lemma abs_fracpart_second_sub_Ioi_le {x : ℝ} (hx : 1 ≤ x) :
    |(∫ t in (1 : ℝ)..(x ^ ((1 : ℝ) / 3)),
          Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))) -
        ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2)| ≤
      (33 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set u := x ^ ((1 : ℝ) / 3)
  have hu1 : 1 ≤ u := rpow_one_third_ge_one hx
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hint_pert : IntervalIntegrable
      (fun t : ℝ ↦ Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x))))
      volume 1 u := by
    have h := intervalIntegrable_mul_fract hu1
      ((continuousOn_inv_rpow_three_halves_mul_sqrt_one_add hx_pos).mono fun _ ht ↦ ht.1)
    refine h.congr (fun t _ ↦ ?_)
    ring
  have hint_unpert_Ioc :
      IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ ((3 : ℝ) / 2)) (Set.Ioc 1 u) :=
    integrableOn_fract_div_rpow_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint_unpert_Ioi :
      IntegrableOn (fun t : ℝ ↦ Int.fract t / t ^ ((3 : ℝ) / 2)) (Set.Ioi u) :=
    integrableOn_fract_div_rpow_Ioi.mono_set (Set.Ioi_subset_Ioi hu1)
  have hint_unpert : IntervalIntegrable (fun t : ℝ ↦ Int.fract t / t ^ ((3 : ℝ) / 2))
      volume 1 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu1).mpr hint_unpert_Ioc
  have hunion : ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2) =
      (∫ t in (1 : ℝ)..u, Int.fract t / t ^ ((3 : ℝ) / 2)) +
        ∫ t in Set.Ioi u, Int.fract t / t ^ ((3 : ℝ) / 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu1,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_unpert_Ioc hint_unpert_Ioi,
      ← intervalIntegral.integral_of_le hu1]
  have hpert_eq :
      (∫ t in (1 : ℝ)..u,
          Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))) -
        (∫ t in (1 : ℝ)..u, Int.fract t / t ^ ((3 : ℝ) / 2)) =
        ∫ t in (1 : ℝ)..u, (Int.fract t / t ^ ((3 : ℝ) / 2)) *
          ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1) := by
    rw [← intervalIntegral.integral_sub hint_pert hint_unpert]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hpert_bound :
      |∫ t in (1 : ℝ)..u, (Int.fract t / t ^ ((3 : ℝ) / 2)) *
          ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1)| ≤
        (1 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6) := by
    have hint_diff : IntervalIntegrable
        (fun t : ℝ ↦ (Int.fract t / t ^ ((3 : ℝ) / 2)) *
          ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1)) volume 1 u :=
      (hint_pert.sub hint_unpert).congr (fun t _ ↦ by ring)
    have hnorm_le :
        ‖∫ t in (1 : ℝ)..u, (Int.fract t / t ^ ((3 : ℝ) / 2)) *
            ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1)‖ ≤
          ∫ t in (1 : ℝ)..u,
            ‖(Int.fract t / t ^ ((3 : ℝ) / 2)) * ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu1
    have hmono :
        (∫ t in (1 : ℝ)..u,
            ‖(Int.fract t / t ^ ((3 : ℝ) / 2)) * ((Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1)‖) ≤
          ∫ _ in (1 : ℝ)..u, Real.sqrt x / (16 * x) := by
      refine intervalIntegral.integral_mono_on hu1 hint_diff.norm intervalIntegrable_const
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hpow_pos : 0 < t ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
      have hy_nn : 0 ≤ t ^ 3 / (8 * x) := by positivity
      have h1 : ‖Int.fract t / t ^ ((3 : ℝ) / 2)‖ ≤ (t ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Int.fract_nonneg t),
          abs_of_pos hpow_pos, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hpow_pos.le) (Int.fract_lt_one t).le
      have h2 : ‖(Real.sqrt (1 + t ^ 3 / (8 * x)))⁻¹ - 1‖ ≤ (1 / 2) * (t ^ 3 / (8 * x)) := by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_one_sub_inv_sqrt_one_add_le hy_nn
      have ht3_div : (t ^ ((3 : ℝ) / 2))⁻¹ * ((1 / 2) * (t ^ 3 / (8 * x))) =
          t ^ ((3 : ℝ) / 2) / (16 * x) := by
        have ht3_eq : t ^ 3 = t ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_natCast t 3]; norm_num
        rw [ht3_eq]; field_simp [hpow_pos.ne', hx_pos.ne']; ring
      have htle : t ^ ((3 : ℝ) / 2) ≤ Real.sqrt x :=
        (Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num)).trans_eq
          (rpow_one_third_pow_three_halves hx_pos.le)
      rw [norm_mul]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.mpr hpow_pos.le)).trans
        (ht3_div.symm ▸ div_le_div_of_nonneg_right htle (by positivity))
    have hconst_eval : (∫ _ in (1 : ℝ)..u, Real.sqrt x / (16 * x)) =
        (u - 1) * (Real.sqrt x / (16 * x)) := by simp [smul_eq_mul, mul_div_assoc]
    have hle_exp : (u - 1) * (Real.sqrt x / (16 * x)) ≤ (1 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6) := by
      have h1 : (u - 1) * (Real.sqrt x / (16 * x)) ≤ u * (Real.sqrt x / (16 * x)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : u * (Real.sqrt x / (16 * x)) = (1 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6) := by
        rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 6 = (1 : ℝ) / 3 + 1 / 2 - 1 by norm_num,
          Real.rpow_sub hx_pos, Real.rpow_add hx_pos, Real.rpow_one]
        dsimp [u]; ring
      exact h1.trans_eq h2
    rw [Real.norm_eq_abs] at hnorm_le
    exact (hnorm_le.trans hmono).trans (hconst_eval ▸ hle_exp)
  have htail_bound : |∫ t in Set.Ioi u, Int.fract t / t ^ ((3 : ℝ) / 2)| ≤
      2 * x ^ (-(1 : ℝ) / 6) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) (Set.Ioi u) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hu_pos
    have hnn : 0 ≤ ∫ t in Set.Ioi u, Int.fract t / t ^ ((3 : ℝ) / 2) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        div_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (lt_trans hu_pos ht).le _)
    have hle : ∫ t in Set.Ioi u, Int.fract t / t ^ ((3 : ℝ) / 2) ≤
        ∫ t in Set.Ioi u, t ^ (-(3 : ℝ) / 2) := by
      refine setIntegral_mono_on hint_unpert_Ioi hdom measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans hu_pos ht
      rw [div_eq_mul_inv, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le _))
        (Int.fract_lt_one t).le
    have heval : ∫ t in Set.Ioi u, t ^ (-(3 : ℝ) / 2) = 2 * x ^ (-(1 : ℝ) / 6) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hu_pos,
        show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by norm_num]
      dsimp [u]; rw [← Real.rpow_mul hx_pos.le]; norm_num; ring
    rw [abs_of_nonneg hnn]
    exact hle.trans_eq heval
  have hsplit_diff :
      (∫ t in (1 : ℝ)..u,
          Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))) -
        (∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2)) =
      ((∫ t in (1 : ℝ)..u,
          Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))) -
        (∫ t in (1 : ℝ)..u, Int.fract t / t ^ ((3 : ℝ) / 2))) -
        ∫ t in Set.Ioi u, Int.fract t / t ^ ((3 : ℝ) / 2) := by
    rw [hunion]; ring
  change |(_ - _)| ≤ (33 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6)
  rw [hsplit_diff, hpert_eq]
  exact (abs_sub _ _).trans ((add_le_add hpert_bound htail_bound).trans_eq (by ring))

/-- Full asymptotic expansion of the hyperbola square-root sum after evaluating the
fractional-part integral via $\zeta(1/2)$: for all $x \ge 1$,
$\bigl|\sum_{1 \le n \le x^{1/3}} \sqrt{n^2 + 8x/n}
  - \bigl((3 - 2 F(0)) x^{2/3} + 2^{3/2} \mathrm{Re}(\zeta(1/2)) \sqrt{x}\bigr)\bigr|
  \le 8 x^{1/3}$. -/
theorem abs_hyperbola_sqrt_sum_sub_asymptotic_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n) -
        ((3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3) +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x)| ≤
      8 * x ^ ((1 : ℝ) / 3) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set u := x ^ ((1 : ℝ) / 3)
  set S := ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)
  set J := ∫ t in (1 : ℝ)..u,
    ((t - 4 * x / t ^ 2) / Real.sqrt (t ^ 2 + 8 * x / t)) * Int.fract t
  set I₁ := ∫ t in (1 : ℝ)..u, (t ^ ((3 : ℝ) / 2) * Int.fract t) / Real.sqrt (t ^ 3 + 8 * x)
  set J₂ := ∫ t in (1 : ℝ)..u,
    Int.fract t / (t ^ ((3 : ℝ) / 2) * Real.sqrt (1 + t ^ 3 / (8 * x)))
  set J_inf := ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2)
  have hzeta_int : J_inf = -2 - 2 * (riemannZeta (1 / 2)).re := by
    dsimp [J_inf]; linarith [RiemannZeta.riemannZeta_one_half_re_eq]
  have h2pow : (2 : ℝ) * Real.sqrt (2 * x) = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow 2,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
    ring
  have hconst_mul :
      Real.sqrt (2 * x) * J_inf =
        -2 * Real.sqrt (2 * x) -
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x := by
    rw [hzeta_int]
    calc
      Real.sqrt (2 * x) * (-2 - 2 * (riemannZeta (1 / 2)).re)
          = -2 * Real.sqrt (2 * x) - (riemannZeta (1 / 2)).re * (2 * Real.sqrt (2 * x)) := by ring
      _ = -2 * Real.sqrt (2 * x) -
            (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x := by
          rw [h2pow]; ring
  have hJ2_bound : |Real.sqrt (2 * x) * (J₂ - J_inf)| ≤ 3 * u := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 * x))]
    have hmul := mul_le_mul_of_nonneg_left (abs_fracpart_second_sub_Ioi_le hx)
      (Real.sqrt_nonneg (2 * x))
    refine hmul.trans ?_
    have hsqrt2 : Real.sqrt 2 ≤ 16 / 11 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpow_prod : Real.sqrt (2 * x) * x ^ (-(1 : ℝ) / 6) = Real.sqrt 2 * u := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x, mul_assoc, ← Real.rpow_add hx_pos,
        show (1 : ℝ) / 2 + -(1 : ℝ) / 6 = 1 / 3 by norm_num]
    calc
      Real.sqrt (2 * x) * ((33 / 16 : ℝ) * x ^ (-(1 : ℝ) / 6))
          = (33 / 16 : ℝ) * (Real.sqrt (2 * x) * x ^ (-(1 : ℝ) / 6)) := by ring
      _ = (33 / 16 : ℝ) * Real.sqrt 2 * u := by rw [hpow_prod]; ring
      _ ≤ (33 / 16 : ℝ) * (16 / 11) * u := by gcongr
      _ = 3 * u := by ring
  have hfrac : J = I₁ - Real.sqrt (2 * x) * J₂ := by
    dsimp [J, I₁, J₂]
    rw [fracpart_integral_split hx, four_mul_fracpart_second_eq hx]
  set A := (3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3)
  set Z := (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x
  have hsplit : S - (A + Z) = (S - (A - 2 * Real.sqrt (2 * x) + J)) + I₁ -
      Real.sqrt (2 * x) * (J₂ - J_inf) := by
    have halg : ∀ j' : ℝ, j' = I₁ - Real.sqrt (2 * x) * J₂ →
        Real.sqrt (2 * x) * J_inf = -2 * Real.sqrt (2 * x) - Z →
        S - (A + Z) = (S - (A - 2 * Real.sqrt (2 * x) + j')) + I₁ -
          Real.sqrt (2 * x) * (J₂ - J_inf) := fun j' hj' hc ↦ by linarith
    exact halg J hfrac hconst_mul
  change |S - (A + Z)| ≤ 8 * u
  rw [hsplit]
  have hell : |S - (A - 2 * Real.sqrt (2 * x) + J)| ≤ 4 * u :=
    abs_hyperbola_sqrt_sum_sub_elliptic_le hx
  have htri1 : |(S - (A - 2 * Real.sqrt (2 * x) + J)) + I₁| ≤ 4 * u + u :=
    (abs_add_le _ _).trans (add_le_add hell (abs_fracpart_first_term_le hx))
  exact (abs_sub _ _).trans ((add_le_add htri1 hJ2_bound).trans_eq (by ring))

/-! ### Main theorem and corollaries -/

/-- Quantitative real form of the main asymptotic formula for $\varrho$: for every real $x \ge 1$,
$\Bigl|\sum_{1 \le n \le x} \varrho(n) - \Bigl(\frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{4\pi} x^{2/3}
  + 2^{3/2} \mathrm{Re}(\zeta(1/2)) \sqrt{x}\Bigr)\Bigr| \le 13 x^{1/3}$. -/
theorem abs_summatory_varrho_sub_main_le {x : ℝ} (hx : 1 ≤ x) :
    |(ArithmeticFunction.summatory varrho x : ℝ) -
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
            x ^ ((2 : ℝ) / 3) +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x)| ≤
      13 * x ^ ((1 : ℝ) / 3) := by
  have hlead : -(3 / 2 : ℝ) + (3 - 2 * ellipticTailIntegral 0) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) := by
    rw [ellipticTailIntegral_zero_eq]; ring
  set Sx : ℝ := (ArithmeticFunction.summatory varrho x : ℝ)
  set H := ∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)
  set Z := (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x
  have hdiff : Sx - ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 /
        (4 * Real.pi) * x ^ ((2 : ℝ) / 3) + Z) =
      (Sx - (-(3 / 2) * x ^ ((2 : ℝ) / 3) + H)) +
        (H - ((3 - 2 * ellipticTailIntegral 0) * x ^ ((2 : ℝ) / 3) + Z)) := by
    rw [← hlead]; ring
  change |Sx - ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
    x ^ ((2 : ℝ) / 3) + Z)| ≤ 13 * x ^ ((1 : ℝ) / 3)
  rw [hdiff]
  exact (abs_add_le _ _).trans ((add_le_add (abs_summatory_varrho_sub_hyperbola_sum_le hx)
    (abs_hyperbola_sqrt_sum_sub_asymptotic_le hx)).trans_eq (by ring))

/-- Real-valued $O(x^{1/3})$ asymptotic expansion for the summatory function of $\varrho$:
$\sum_{1 \le n \le x} \varrho(n) = \frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{4\pi} x^{2/3}
  + 2^{3/2} \mathrm{Re}(\zeta(1/2)) \sqrt{x} + O(x^{1/3})$ as $x \to \infty$. -/
theorem summatory_varrho_asymptotic_real :
    (fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℝ) -
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
            x ^ ((2 : ℝ) / 3) +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x))
      =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨13, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact abs_summatory_varrho_sub_main_le hx

/-- Complex-valued main asymptotic theorem for the summatory function of $\varrho$, using
`riemannZeta (1 / 2)` directly via `RiemannZeta.riemannZeta_one_half_im_eq`:
$\sum_{1 \le n \le x} \varrho(n) = \frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{4\pi} x^{2/3}
  + 2^{3/2} \zeta(1/2) \sqrt{x} + O(x^{1/3})$ as $x \to \infty$. -/
theorem summatory_varrho_asymptotic :
    (fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℂ) -
        ((((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
            x ^ ((2 : ℝ) / 3) : ℝ) : ℂ) +
          (((2 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * riemannZeta (1 / 2) *
            ((Real.sqrt x : ℝ) : ℂ)))
      =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) := by
  have hzeta : riemannZeta (1 / 2) = ((riemannZeta (1 / 2)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [one_div] using RiemannZeta.riemannZeta_one_half_im_eq
  have hcongr :
      (fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℂ) -
        ((((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
            x ^ ((2 : ℝ) / 3) : ℝ) : ℂ) +
          (((2 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * riemannZeta (1 / 2) *
            ((Real.sqrt x : ℝ) : ℂ))) =
      fun x : ℝ ↦ (((ArithmeticFunction.summatory varrho x : ℝ) -
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
            x ^ ((2 : ℝ) / 3) +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x) : ℝ) : ℂ) := by
    ext x
    nth_rw 1 [hzeta]
    rw [ArithmeticFunction.summatory_natCoe varrho x,
      ArithmeticFunction.summatory_natCoe varrho x]
    simp only [Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hcongr]
  refine Asymptotics.isBigO_iff.mpr ⟨13, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact abs_summatory_varrho_sub_main_le hx

private lemma isLittleO_rpow_atTop_of_lt {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x : ℝ ↦ x ^ b := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx b).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [neg_sub, Real.rpow_sub hx]

/-- Leading-term asymptotic equivalence for the summatory function of $\varrho$, deduced directly
from the main asymptotic theorem:
$\sum_{1 \le n \le x} \varrho(n) \sim \frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{4\pi} x^{2/3}$
as $x \to \infty$. -/
theorem summatory_varrho_main_term_isEquivalent :
    (fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℝ)) ~[atTop]
      fun x : ℝ ↦
        (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) *
          x ^ ((2 : ℝ) / 3) := by
  set c : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi)
  have hc_pos : 0 < c := by
    have hgam : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have h13 : (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) =o[atTop] fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) := by
    have h := isLittleO_rpow_atTop_of_lt (by norm_num : (1 : ℝ) / 3 < 2 / 3)
    exact h.const_mul_right hc_pos.ne'
  have h12 : (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) =o[atTop] fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) := by
    have h := isLittleO_rpow_atTop_of_lt (by norm_num : (1 : ℝ) / 2 < 2 / 3)
    exact h.const_mul_right hc_pos.ne'
  have herr1 :
      (fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℝ) -
        (c * x ^ ((2 : ℝ) / 3) +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x)) =o[atTop]
        fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) :=
    summatory_varrho_asymptotic_real.trans_isLittleO h13
  have herr2 :
      (fun x : ℝ ↦ (2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re * Real.sqrt x) =o[atTop]
        fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) := by
    have hsqrt : (fun x : ℝ ↦ Real.sqrt x) =o[atTop] fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) := by
      refine h12.congr' ?_ (EventuallyEq.rfl)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
    exact hsqrt.const_mul_left ((2 : ℝ) ^ ((3 : ℝ) / 2) * (riemannZeta (1 / 2)).re)
  have hsub :
      ((fun x : ℝ ↦ (ArithmeticFunction.summatory varrho x : ℝ)) -
        fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3)) =o[atTop] fun x : ℝ ↦ c * x ^ ((2 : ℝ) / 3) := by
    have hadd := herr1.add herr2
    refine hadd.congr_left fun x ↦ ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  exact hsub.isEquivalent

/-- Dirichlet's two-term divisor asymptotic
$\sum_{1 \le n \le x} d(n) = x \log x + (2\gamma - 1)x + O(\sqrt{x})$, specialized from
`ArithmeticFunction.isBigO_summatory_sigma_zero_sub`. -/
theorem summatory_divisor_asymptotic :
    (fun x : ℝ ↦ ((ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) x : ℕ) : ℝ) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x))
      =O[atTop] Real.sqrt :=
  ArithmeticFunction.isBigO_summatory_sigma_zero_sub

end Papers.arxiv_2308_02319
