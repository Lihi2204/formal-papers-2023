module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13188.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Bohr–Rogosinski Inequalities

Formalizes the analytic Bohr–Rogosinski results of Section 3 of Molla Basir Ahamed,
*Generalized Bohr inequalities for certain classes of functions and their applications*,
`arXiv:2308.13188v1`, reusing `Complex.IsUnitDiscSelfMap`, `Complex.taylorCoeffAtZero`,
`Complex.bohrExtremal`, and `Complex.IsDiskSchur.refined_bohr_tail_sign_le` from `PaperLib`,
under standard Lean axioms.

## Main declarations

- Uses canonical `PaperLib` foundations `Complex.IsUnitDiscSelfMap`,
  `Complex.taylorCoeffAtZero`, and `Complex.bohrExtremal`.
- `bohrRogosinskiRadius`, `bohrRogosinskiSqRadius`, `bohr_rogosinski_ineq`,
  `bohr_rogosinski_ineq_sharp`, `bohr_rogosinski_sq_ineq`, `bohr_rogosinski_sq_ineq_sharp`:
  sharp Bohr–Rogosinski inequalities and radii $R_N, R'_N$.
- `lemma_3_2_carlson_pvw_tail`: refined tail inequality with explicit $\mathrm{sgn}(t)$ factor,
  recalled directly from `Complex.IsDiskSchur.refined_bohr_tail_sign_le`.
- `refined_bohr_rogosinski_ineq`, `refined_bohr_rogosinski_ineq_sharp`,
  `refined_bohr_rogosinski_sq_ineq`, `refined_bohr_rogosinski_sq_ineq_sharp`:
  refined Bohr–Rogosinski inequalities with radii $R_N, R'_N$.
- `refinedIndivRadius`, `refinedIndivSqRadius`, `refined_indiv_bohr_ineq`,
  `refined_indiv_bohr_ineq_sharp`, `refined_indiv_bohr_sq_ineq`,
  `refined_indiv_bohr_sq_ineq_sharp`, `refined_indiv_bohr_cubic_typo_counterexample`:
  individual-function refined Bohr–Rogosinski bounds at $N = 1$, sharp radii $r_{a_0} > \sqrt{5}-2$
  and $1/3 < r'_{a_0} < 1/(2+|a_0|)$, and the counterexample to the $1 - |a_0|^3$ cubic print.

## Source correspondence

- `main.tex`: `\label{B-th-33.11}` (lines 507–517),
  `\label{Lemm-1.2}` (lines 519–525), `\label{Th-4.2}` (lines 527–537),
  `\label{Th-4.3}` (lines 539–552).

## Formalization notes

- In `\label{Th-4.3}` (`main.tex:548–550`), the cubic defining $r'_{a_0}$ is printed with leading
  coefficient $1 - |a_0|^3$ (and described as having a unique positive root on $(0, \infty)$)
  rather than the sharp leading coefficient $1 - |a_0|^2$ with unique root in $(0, 1)$. For
  $|a_0| = 1/2$, `refined_indiv_bohr_cubic_typo_counterexample` exhibits a point below the root of
  $(1 - |a_0|^3) r^3 - (1 + 2|a_0|) r^2 - 2r + 1 = 0$ where $B(z) > 1$; `refined_indiv_bohr_sq_ineq`
  and `refined_indiv_bohr_sq_ineq_sharp` establish the repaired sharp statement with $1 - |a_0|^2$.
-/

public section

open Filter Metric Set Topology
open scoped Real BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Extremal Möbius Series Helpers -/

section ExtremalHelpers

private lemma norm_bohrExtremal_neg_real {a r : ℝ} (ha0 : 0 ≤ a) (hr0 : 0 ≤ r) :
    ‖Complex.bohrExtremal a (-(r : ℂ))‖ = (a + r) / (1 + a * r) := by
  rw [Complex.bohrExtremal_apply, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
  have heq : ((a : ℂ) + (r : ℂ)) / (1 + (a : ℂ) * (r : ℂ)) =
      (((a + r) / (1 + a * r) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [heq, Complex.norm_of_nonneg (by positivity)]

private lemma tsum_bohrExtremal_tail_pow {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (N + k)‖ * r ^ (N + k) =
      (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  have har_lt : a * r < 1 := by nlinarith
  have hcongr : (fun k : ℕ ↦
      ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (N + k)‖ * r ^ (N + k)) =
      fun k ↦ ((1 - a ^ 2) * a ^ (N - 1) * r ^ N) * (a * r) ^ k := by
    ext k
    rw [show N + k = (N - 1 + k) + 1 by omega,
      Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0, ha1⟩,
      show (N - 1 + k) + 1 = N + k by omega, pow_add a (N - 1) k, pow_add r N k, mul_pow]
    ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha0 hr0) har_lt, div_eq_mul_inv]

private lemma carlson_pvw_bohrExtremal_eq {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + a) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
              r ^ (2 * (k + 1))) =
      (1 - a ^ 2) * (r / (1 - r)) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have hr2_le : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hlin := Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0, ha1⟩ hr0 hr1
  have hsq := Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs
    (sq_nonneg r) hr2_le
  have hsq_eq :
      (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
        r ^ (2 * (k + 1))) = r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) := by
    rw [tsum_congr fun k ↦ by rw [pow_mul]]
    exact hsq
  rw [hlin, hsq_eq]
  have h1a : 1 + a ≠ 0 := by linarith
  have h1r : 1 - r ≠ 0 := by linarith
  have h1ra : 1 - r * a ≠ 0 := by nlinarith
  have h1ra_p : 1 + r * a ≠ 0 := by nlinarith
  have h1a2r2 : 1 - a ^ 2 * r ^ 2 = (1 - r * a) * (1 + r * a) := by ring
  rw [h1a2r2]
  field_simp [h1a, h1r, h1ra, h1ra_p]
  ring

end ExtremalHelpers

/-! ### Bohr–Rogosinski Radii $R_N$ and $R'_N$ -/

section BohrRogosinskiRadii

private lemma existsUnique_root_Ioo_of_strictMonoOn {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : StrictMonoOn F (Icc 0 1))
    (h0 : F 0 < 0) (h1 : 0 < F 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ F r = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (F 0) (F 1) := ⟨h0.le, h1.le⟩
  obtain ⟨r, hr_icc, hFr⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hr0 : 0 < r := lt_of_le_of_ne hr_icc.1 fun h ↦ by subst h; linarith
  have hr1 : r < 1 := lt_of_le_of_ne hr_icc.2 fun h ↦ by subst h; linarith
  refine ⟨r, ⟨⟨hr0, hr1⟩, hFr⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  have hy_icc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
  rcases lt_trichotomy y r with hlt | rfl | hgt
  · have := hmono hy_icc hr_icc hlt; linarith
  · rfl
  · have := hmono hr_icc hy_icc hgt; linarith

/-- Existence and uniqueness of the Bohr–Rogosinski radius $R_N \in (0, 1)$ solving
$2 (1 + r) r^N - (1 - r)^2 = 0$ for $N \ge 1$. -/
theorem existsUnique_bohrRogosinskiRadius {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ 2 * (1 + r) * r ^ N - (1 - r) ^ 2 = 0 := by
  refine existsUnique_root_Ioo_of_strictMonoOn (by fun_prop) (fun x hx y hy hxy ↦ ?_) ?_ ?_
  · have hxN : x ^ N < y ^ N := pow_lt_pow_left₀ hxy hx.1 (by omega)
    have h1 : 2 * (1 + x) * x ^ N < 2 * (1 + y) * y ^ N := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [zero_pow (by omega : N ≠ 0), mul_zero]
        exact mul_pos (by linarith) (pow_pos hxy N)
      · exact mul_lt_mul (by linarith) hxN.le (pow_pos hx_pos N) (by linarith [hy.1])
    have h2 : (1 - y) ^ 2 < (1 - x) ^ 2 := by nlinarith [hx.2, hy.2]
    linarith
  · simp [zero_pow (by omega : N ≠ 0)]
  · norm_num

/-- The Bohr–Rogosinski radius $R_N \in (0, 1)$ for $N \ge 1$ (defaulting to `0` at $N = 0$). -/
noncomputable def bohrRogosinskiRadius (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then (existsUnique_bohrRogosinskiRadius hN).choose else 0

theorem bohrRogosinskiRadius_def (N : ℕ) :
    bohrRogosinskiRadius N =
      if hN : 1 ≤ N then (existsUnique_bohrRogosinskiRadius hN).choose else 0 := by
  rw [bohrRogosinskiRadius]

theorem bohrRogosinskiRadius_spec {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiRadius N ∈ Ioo (0 : ℝ) 1 ∧
      2 * (1 + bohrRogosinskiRadius N) * bohrRogosinskiRadius N ^ N -
        (1 - bohrRogosinskiRadius N) ^ 2 = 0 := by
  rw [bohrRogosinskiRadius_def, dite_eq_left hN]
  exact (existsUnique_bohrRogosinskiRadius hN).choose_spec.1

theorem bohrRogosinskiRadius_unique {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (heq : 2 * (1 + r) * r ^ N - (1 - r) ^ 2 = 0) :
    r = bohrRogosinskiRadius N := by
  rw [bohrRogosinskiRadius_def, dite_eq_left hN]
  exact (existsUnique_bohrRogosinskiRadius hN).choose_spec.2 r ⟨hr, heq⟩

@[simp]
theorem bohrRogosinskiRadius_one : bohrRogosinskiRadius 1 = Real.sqrt 5 - 2 := by
  symm
  refine bohrRogosinskiRadius_unique (le_refl 1) ⟨?_, ?_⟩ ?_
  · have h4 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have h9 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- Existence and uniqueness of the squared Bohr–Rogosinski radius $R'_N \in (0, 1)$ solving
$(1 + r) r^N - (1 - r)^2 = 0$ for $N \ge 1$. -/
theorem existsUnique_bohrRogosinskiSqRadius {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ (1 + r) * r ^ N - (1 - r) ^ 2 = 0 := by
  refine existsUnique_root_Ioo_of_strictMonoOn (by fun_prop) (fun x hx y hy hxy ↦ ?_) ?_ ?_
  · have hxN : x ^ N < y ^ N := pow_lt_pow_left₀ hxy hx.1 (by omega)
    have h1 : (1 + x) * x ^ N < (1 + y) * y ^ N := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [zero_pow (by omega : N ≠ 0), mul_zero]
        exact mul_pos (by linarith) (pow_pos hxy N)
      · exact mul_lt_mul (by linarith) hxN.le (pow_pos hx_pos N) (by linarith [hy.1])
    have h2 : (1 - y) ^ 2 < (1 - x) ^ 2 := by nlinarith [hx.2, hy.2]
    linarith
  · simp [zero_pow (by omega : N ≠ 0)]
  · norm_num

/-- The squared Bohr–Rogosinski radius $R'_N \in (0, 1)$ for $N \ge 1$ (defaulting to `0` at
$N = 0$). -/
noncomputable def bohrRogosinskiSqRadius (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then (existsUnique_bohrRogosinskiSqRadius hN).choose else 0

theorem bohrRogosinskiSqRadius_def (N : ℕ) :
    bohrRogosinskiSqRadius N =
      if hN : 1 ≤ N then (existsUnique_bohrRogosinskiSqRadius hN).choose else 0 := by
  rw [bohrRogosinskiSqRadius]

theorem bohrRogosinskiSqRadius_spec {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiSqRadius N ∈ Ioo (0 : ℝ) 1 ∧
      (1 + bohrRogosinskiSqRadius N) * bohrRogosinskiSqRadius N ^ N -
        (1 - bohrRogosinskiSqRadius N) ^ 2 = 0 := by
  rw [bohrRogosinskiSqRadius_def, dite_eq_left hN]
  exact (existsUnique_bohrRogosinskiSqRadius hN).choose_spec.1

theorem bohrRogosinskiSqRadius_unique {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (heq : (1 + r) * r ^ N - (1 - r) ^ 2 = 0) :
    r = bohrRogosinskiSqRadius N := by
  rw [bohrRogosinskiSqRadius_def, dite_eq_left hN]
  exact (existsUnique_bohrRogosinskiSqRadius hN).choose_spec.2 r ⟨hr, heq⟩

@[simp]
theorem bohrRogosinskiSqRadius_one : bohrRogosinskiSqRadius 1 = 1 / 3 := by
  symm
  exact bohrRogosinskiSqRadius_unique (le_refl 1) ⟨by norm_num, by norm_num⟩ (by norm_num)

end BohrRogosinskiRadii

/-! ### Analytic Bohr–Rogosinski Theorems (`B-th-33.11`, `Lemm-1.2`, `Th-4.2`) -/

section AnalyticBohrRogosinski

private lemma bohr_rogosinski_extra_nonneg (f : ℂ → ℂ) (N : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let t : ℕ := (N - 1) / 2
    0 ≤ (if 0 < t then (1 : ℝ) else 0) *
        (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) ∧
      0 ≤ (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) := by
  intro t
  exact ⟨mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (div_nonneg (pow_nonneg hr0 N) (by linarith)),
    mul_nonneg (add_nonneg (by positivity) (div_nonneg hr0 (by linarith)))
      (tsum_nonneg fun _ ↦ by positivity)⟩

/-- **Refined squared-tail lemma** (`\label{Lemm-1.2}`, Liu–Liu–Ponnusamy) with explicit
$\mathrm{sgn}(t)$ factor for $t = \lfloor (N - 1)/2 \rfloor$ and $N \ge 1$. -/
theorem lemma_3_2_carlson_pvw_tail {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let t : ℕ := (N - 1) / 2
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * (r ^ N / (1 - r)) := by
  intro t
  have hschur : Complex.IsDiskSchur f :=
    Complex.isDiskSchur_iff.mpr ⟨hf.differentiableOn, fun z hz ↦ (hf.norm_lt_one hz).le⟩
  have hcoeff : ∀ k : ℕ, Complex.taylorCoeffZero f k = Complex.taylorCoeffAtZero f k := fun k ↦ by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffAtZero_def, div_eq_inv_mul]
  have hsign : Real.sign ((t : ℕ) : ℝ) = if 0 < t then (1 : ℝ) else 0 := by
    split_ifs with ht
    · exact Real.sign_of_pos (Nat.cast_pos.mpr ht)
    · have ht0 : t = 0 := by omega
      simp [ht0]
  have hbase := hschur.refined_bohr_tail_sign_le hN ⟨hr0, hr1⟩
  simp only [hcoeff] at hbase
  have h1 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * r ^ (n + N)) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) :=
    tsum_congr fun n ↦ by rw [add_comm n N]
  have h2 : Real.sign ((t : ℕ) : ℝ) *
      (∑ n ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f n‖ ^ 2 * (r ^ N / (1 - r))) =
      (if 0 < t then (1 : ℝ) else 0) *
        (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) := by
    rw [hsign, ← Finset.sum_mul, mul_assoc]
  have h3 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + t + 1)‖ ^ 2 * r ^ (2 * (n + t + 1))) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k)) :=
    tsum_congr fun n ↦ by rw [show n + t + 1 = t + 1 + n by omega]
  rw [h1, h2, h3, mul_div_assoc] at hbase
  exact hbase

private lemma carlson_pvw_series {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * (r / (1 - r)) := by
  have htail := lemma_3_2_carlson_pvw_tail hf (le_refl 1) hr0 hr1
  dsimp only at htail
  have h1 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (1 + k)‖ * r ^ (1 + k)) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) :=
    tsum_congr fun k ↦ by rw [add_comm 1 k]
  have h2 : (∑' k : ℕ,
      ‖Complex.taylorCoeffAtZero f ((1 - 1) / 2 + 1 + k)‖ ^ 2 *
        r ^ (2 * ((1 - 1) / 2 + 1 + k))) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    tsum_congr fun k ↦ by rw [show (1 - 1) / 2 + 1 + k = k + 1 by omega]
  rw [h1, h2, pow_one, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
    zero_mul, zero_mul, add_zero] at htail
  exact htail

/-- **Refined Bohr–Rogosinski inequality, first part**: for $f \in \mathcal{B}$,
$N \ge 1$, $t = \lfloor (N - 1)/2 \rfloor$, and $|z| = r \le R_N$,
$|f(z)| + \sum_{n=N}^\infty |a_n| r^n + \mathrm{sgn}(t) \sum_{n=1}^t |a_n|^2 \frac{r^N}{1-r} +
\left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right) \sum_{n=t+1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem refined_bohr_rogosinski_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ bohrRogosinskiRadius N) :
    let t : ℕ := (N - 1) / 2
    ‖f z‖ + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) ≤ 1 := by
  intro t
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  obtain ⟨hRN_mem, hRN_eq⟩ := bohrRogosinskiRadius_spec hN
  have hr1 : r < 1 := lt_of_le_of_lt hr hRN_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_eq : a = ‖f 0‖ := by simp [a]
  have ha1 : a < 1 := ha_eq ▸ hf.norm_apply_zero_lt_one
  have hmod : ‖f z‖ ≤ (a + r) / (1 + a * r) := by
    have hm := hf.norm_apply_le hz_ball
    rw [hzr, ← ha_eq, add_comm r a, mul_comm r a] at hm
    exact hm
  have htail := lemma_3_2_carlson_pvw_tail hf hN hr0 hr1
  have hpoly : 2 * (1 + r) * r ^ N ≤ (1 - r) ^ 2 := by
    have hmono : 2 * (1 + r) * r ^ N - (1 - r) ^ 2 ≤
        2 * (1 + bohrRogosinskiRadius N) * bohrRogosinskiRadius N ^ N -
          (1 - bohrRogosinskiRadius N) ^ 2 := by
      have hrN : r ^ N ≤ bohrRogosinskiRadius N ^ N := pow_le_pow_left₀ hr0 hr N
      have h1 : 2 * (1 + r) * r ^ N ≤
          2 * (1 + bohrRogosinskiRadius N) * bohrRogosinskiRadius N ^ N :=
        mul_le_mul (by linarith) hrN (pow_nonneg hr0 N) (by linarith [hRN_mem.1])
      have h2 : (1 - bohrRogosinskiRadius N) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith [hRN_mem.2]
      linarith
    linarith
  have h1ar : 0 < 1 + a * r := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : (a + r) / (1 + a * r) + (1 - a ^ 2) * (r ^ N / (1 - r)) ≤ 1 := by
    have ha_prod : (1 + a) * (1 + a * r) ≤ 2 * (1 + r) := by nlinarith
    have hprod : (1 + a) * (1 + a * r) * r ^ N ≤ (1 - r) ^ 2 :=
      (mul_le_mul_of_nonneg_right ha_prod (pow_nonneg hr0 N)).trans hpoly
    have hdiff : 1 - ((a + r) / (1 + a * r) + (1 - a ^ 2) * (r ^ N / (1 - r))) =
        (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) / ((1 + a * r) * (1 - r)) := by
      field_simp [h1ar.ne', h1r.ne']; ring
    have hnn : 0 ≤ 1 - ((a + r) / (1 + a * r) + (1 - a ^ 2) * (r ^ N / (1 - r))) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  linarith

/-- **Classical Bohr–Rogosinski inequality, first part**: for
$f \in \mathcal{B}$, $N \ge 1$, and $|z| = r \le R_N$,
$|f(z)| + \sum_{n=N}^\infty |a_n| r^n \le 1$. -/
theorem bohr_rogosinski_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ bohrRogosinskiRadius N) :
    ‖f z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) ≤ 1 := by
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := lt_of_le_of_lt hr (bohrRogosinskiRadius_spec hN).1.2
  have href := refined_bohr_rogosinski_ineq hf hN hzr hr
  dsimp only at href
  obtain ⟨hnn1, hnn2⟩ := bohr_rogosinski_extra_nonneg f N hr0 hr1
  linarith

/-- **Sharpness of $R_N$ in the first Bohr–Rogosinski inequality**:
for every $N \ge 1$ and $r \in (R_N, 1)$, there exist $f \in \mathcal{B}$ and $z \in \mathbb{D}$
with $|z| = r$ such that $|f(z)| + \sum_{n=N}^\infty |a_n| r^n > 1$. -/
theorem bohr_rogosinski_ineq_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRogosinskiRadius N < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) := by
  obtain ⟨hRN_mem, hRN_eq⟩ := bohrRogosinskiRadius_spec hN
  have hr0 : 0 < r := lt_trans hRN_mem.1 hr_gt
  have hstrict : (1 - r) ^ 2 < 2 * (1 + r) * r ^ N := by
    have hrN : bohrRogosinskiRadius N ^ N < r ^ N :=
      pow_lt_pow_left₀ hr_gt hRN_mem.1.le (by omega)
    have h1 : 2 * (1 + bohrRogosinskiRadius N) * bohrRogosinskiRadius N ^ N <
        2 * (1 + r) * r ^ N :=
      mul_lt_mul (by linarith) hrN.le (pow_pos hRN_mem.1 N) (by linarith)
    have h2 : (1 - r) ^ 2 < (1 - bohrRogosinskiRadius N) ^ 2 := by nlinarith
    linarith
  let G : ℝ → ℝ := fun a ↦ (1 + a) * (1 + a * r) * a ^ (N - 1) * r ^ N - (1 - r) * (1 - a * r)
  have hG_cont : ContinuousAt G 1 := by dsimp [G]; fun_prop
  have hG1 : 0 < G 1 := by
    have : G 1 = 2 * (1 + r) * r ^ N - (1 - r) ^ 2 := by dsimp [G]; rw [one_pow]; ring
    linarith
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < G a :=
    (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hG1)
  obtain ⟨a, ha_pos_G, ha_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  refine ⟨Complex.bohrExtremal a,
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩),
    -(r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr0.le]; exact hr1
  · rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  · rw [norm_bohrExtremal_neg_real ha0.le hr0.le,
      tsum_bohrExtremal_tail_pow ha0.le ha1 hr0.le hr1 hN]
    have h1ar_p : 0 < 1 + a * r := by positivity
    have h1ar_m : 0 < 1 - a * r := by nlinarith
    have hid : (a + r) / (1 + a * r) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
        (1 - a) * G a / ((1 + a * r) * (1 - a * r)) := by
      dsimp [G]; field_simp [h1ar_p.ne', h1ar_m.ne']; ring
    have hgt0 : 0 < (1 - a) * G a / ((1 + a * r) * (1 - a * r)) :=
      div_pos (mul_pos (sub_pos.mpr ha1) ha_pos_G) (mul_pos h1ar_p h1ar_m)
    linarith

/-- **Sharpness of $R_N$ in the first refined Bohr–Rogosinski inequality**. -/
theorem refined_bohr_rogosinski_ineq_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRogosinskiRadius N < r) (hr1 : r < 1) :
    let t : ℕ := (N - 1) / 2
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
      1 < ‖f z‖ + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) := by
  intro t
  obtain ⟨f, hf, z, hz_ball, hzr, hgt⟩ := bohr_rogosinski_ineq_sharp hN hr_gt hr1
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  refine ⟨f, hf, z, hz_ball, hzr, ?_⟩
  obtain ⟨hnn1, hnn2⟩ := bohr_rogosinski_extra_nonneg f N hr0 hr1
  linarith

/-- **Refined Bohr–Rogosinski inequality, second part**: for $f \in \mathcal{B}$,
$N \ge 1$, $t = \lfloor (N - 1)/2 \rfloor$, and $|z| = r \le R'_N$,
$|f(z)|^2 + \sum_{n=N}^\infty |a_n| r^n + \mathrm{sgn}(t) \sum_{n=1}^t |a_n|^2 \frac{r^N}{1-r} +
\left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right) \sum_{n=t+1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem refined_bohr_rogosinski_sq_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ bohrRogosinskiSqRadius N) :
    let t : ℕ := (N - 1) / 2
    ‖f z‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) ≤ 1 := by
  intro t
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  obtain ⟨hRN_mem, hRN_eq⟩ := bohrRogosinskiSqRadius_spec hN
  have hr1 : r < 1 := lt_of_le_of_lt hr hRN_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_eq : a = ‖f 0‖ := by simp [a]
  have ha1 : a < 1 := ha_eq ▸ hf.norm_apply_zero_lt_one
  have hmod_sq : ‖f z‖ ^ 2 ≤ ((a + r) / (1 + a * r)) ^ 2 := by
    have hm := hf.norm_apply_le hz_ball
    rw [hzr, ← ha_eq, add_comm r a, mul_comm r a] at hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have htail := lemma_3_2_carlson_pvw_tail hf hN hr0 hr1
  have hpoly : (1 + r) * r ^ N ≤ (1 - r) ^ 2 := by
    have hmono : (1 + r) * r ^ N - (1 - r) ^ 2 ≤
        (1 + bohrRogosinskiSqRadius N) * bohrRogosinskiSqRadius N ^ N -
          (1 - bohrRogosinskiSqRadius N) ^ 2 := by
      have hrN : r ^ N ≤ bohrRogosinskiSqRadius N ^ N := pow_le_pow_left₀ hr0 hr N
      have h1 : (1 + r) * r ^ N ≤ (1 + bohrRogosinskiSqRadius N) * bohrRogosinskiSqRadius N ^ N :=
        mul_le_mul (by linarith) hrN (pow_nonneg hr0 N) (by linarith [hRN_mem.1])
      have h2 : (1 - bohrRogosinskiSqRadius N) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith [hRN_mem.2]
      linarith
    linarith
  have h1ar : 0 < 1 + a * r := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r ^ N / (1 - r)) ≤ 1 := by
    have har_sq : (1 + a * r) ^ 2 ≤ (1 + r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hprod : (1 + a * r) ^ 2 * r ^ N ≤ (1 - r ^ 2) * (1 - r) := by
      calc (1 + a * r) ^ 2 * r ^ N ≤ (1 + r) ^ 2 * r ^ N :=
            mul_le_mul_of_nonneg_right har_sq (pow_nonneg hr0 N)
        _ = (1 + r) * ((1 + r) * r ^ N) := by ring
        _ ≤ (1 + r) * (1 - r) ^ 2 := mul_le_mul_of_nonneg_left hpoly (by linarith)
        _ = (1 - r ^ 2) * (1 - r) := by ring
    have hdiff : 1 - (((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r ^ N / (1 - r))) =
        (1 - a ^ 2) * ((1 - r ^ 2) * (1 - r) - (1 + a * r) ^ 2 * r ^ N) /
          ((1 + a * r) ^ 2 * (1 - r)) := by
      field_simp [h1ar.ne', h1r.ne']; ring
    have hnn : 0 ≤ 1 - (((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r ^ N / (1 - r))) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
    linarith
  linarith

/-- **Classical Bohr–Rogosinski inequality, second part**: for
$f \in \mathcal{B}$, $N \ge 1$, and $|z| = r \le R'_N$,
$|f(z)|^2 + \sum_{n=N}^\infty |a_n| r^n \le 1$. -/
theorem bohr_rogosinski_sq_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ bohrRogosinskiSqRadius N) :
    ‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) ≤ 1 := by
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := lt_of_le_of_lt hr (bohrRogosinskiSqRadius_spec hN).1.2
  have href := refined_bohr_rogosinski_sq_ineq hf hN hzr hr
  dsimp only at href
  obtain ⟨hnn1, hnn2⟩ := bohr_rogosinski_extra_nonneg f N hr0 hr1
  linarith

/-- **Sharpness of $R'_N$ in the second Bohr–Rogosinski inequality**. -/
theorem bohr_rogosinski_sq_ineq_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRogosinskiSqRadius N < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k) := by
  obtain ⟨hRN_mem, hRN_eq⟩ := bohrRogosinskiSqRadius_spec hN
  have hr0 : 0 < r := lt_trans hRN_mem.1 hr_gt
  have hstrict : (1 - r) ^ 2 < (1 + r) * r ^ N := by
    have hrN : bohrRogosinskiSqRadius N ^ N < r ^ N :=
      pow_lt_pow_left₀ hr_gt hRN_mem.1.le (by omega)
    have h1 : (1 + bohrRogosinskiSqRadius N) * bohrRogosinskiSqRadius N ^ N < (1 + r) * r ^ N :=
      mul_lt_mul (by linarith) hrN.le (pow_pos hRN_mem.1 N) (by linarith)
    have h2 : (1 - r) ^ 2 < (1 - bohrRogosinskiSqRadius N) ^ 2 := by nlinarith
    linarith
  let G : ℝ → ℝ := fun a ↦ (1 + a * r) ^ 2 * a ^ (N - 1) * r ^ N - (1 - r ^ 2) * (1 - a * r)
  have hG_cont : ContinuousAt G 1 := by dsimp [G]; fun_prop
  have hG1 : 0 < G 1 := by
    dsimp [G]
    have : (1 + 1 * r) ^ 2 * 1 ^ (N - 1) * r ^ N - (1 - r ^ 2) * (1 - 1 * r) =
        (1 + r) * ((1 + r) * r ^ N - (1 - r) ^ 2) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < G a :=
    (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hG1)
  obtain ⟨a, ha_pos_G, ha_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  refine ⟨Complex.bohrExtremal a,
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩),
    -(r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr0.le]; exact hr1
  · rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  · rw [norm_bohrExtremal_neg_real ha0.le hr0.le,
      tsum_bohrExtremal_tail_pow ha0.le ha1 hr0.le hr1 hN]
    have h1ar_p : 0 < 1 + a * r := by positivity
    have h1ar_m : 0 < 1 - a * r := by nlinarith
    have hid : ((a + r) / (1 + a * r)) ^ 2 +
        (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
        (1 - a ^ 2) * G a / ((1 + a * r) ^ 2 * (1 - a * r)) := by
      dsimp [G]; field_simp [h1ar_p.ne', h1ar_m.ne']; ring
    have hgt0 : 0 < (1 - a ^ 2) * G a / ((1 + a * r) ^ 2 * (1 - a * r)) :=
      div_pos (mul_pos (by nlinarith) ha_pos_G) (mul_pos (sq_pos_of_pos h1ar_p) h1ar_m)
    linarith

/-- **Sharpness of $R'_N$ in the second refined Bohr–Rogosinski inequality**. -/
theorem refined_bohr_rogosinski_sq_ineq_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRogosinskiSqRadius N < r) (hr1 : r < 1) :
    let t : ℕ := (N - 1) / 2
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (N + k)‖ * r ^ (N + k)) +
        (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t, ‖Complex.taylorCoeffAtZero f k‖ ^ 2) * (r ^ N / (1 - r)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (t + 1 + k)‖ ^ 2 * r ^ (2 * (t + 1 + k))) := by
  intro t
  obtain ⟨f, hf, z, hz_ball, hzr, hgt⟩ := bohr_rogosinski_sq_ineq_sharp hN hr_gt hr1
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  refine ⟨f, hf, z, hz_ball, hzr, ?_⟩
  obtain ⟨hnn1, hnn2⟩ := bohr_rogosinski_extra_nonneg f N hr0 hr1
  linarith

end AnalyticBohrRogosinski

/-! ### Individual-Function Refined Radii $r_{a_0}$ and $r'_{a_0}$ -/

section IndividualRefinedBohrRogosinski

/-- Individual refined Bohr–Rogosinski radius
$r_{a_0} = \frac{2}{3 + a + \sqrt{5}(1 + a)}$ from `\label{Th-4.3}`. -/
noncomputable def refinedIndivRadius (a : ℝ) : ℝ :=
  2 / (3 + a + Real.sqrt 5 * (1 + a))

theorem refinedIndivRadius_def (a : ℝ) :
    refinedIndivRadius a = 2 / (3 + a + Real.sqrt 5 * (1 + a)) := by rw [refinedIndivRadius]

@[simp, grind =]
theorem refinedIndivRadius_apply (a : ℝ) :
    refinedIndivRadius a = 2 / (3 + a + Real.sqrt 5 * (1 + a)) := by rw [refinedIndivRadius]

/-- For every $a \in [0, 1)$, $\sqrt{5} - 2 < r_a < 1$. -/
theorem refinedIndivRadius_gt_sqrt5_sub_two {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.sqrt 5 - 2 < refinedIndivRadius a ∧ refinedIndivRadius a < 1 := by
  rw [refinedIndivRadius_apply]
  have hs5_pos : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_pos : 0 < 3 + a + Real.sqrt 5 * (1 + a) := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hid : 2 - (Real.sqrt 5 - 2) * (3 + a + Real.sqrt 5 * (1 + a)) =
        (1 - a) * (3 - Real.sqrt 5) := by linear_combination -(1 + a) * hsq
    have hpos : 0 < (1 - a) * (3 - Real.sqrt 5) := mul_pos (by linarith) (by linarith)
    linarith
  · rw [div_lt_one hden_pos]; nlinarith

private lemma refinedIndivRadius_quad_eq (a : ℝ) (ha : -1 < a) :
    let r := refinedIndivRadius a
    (1 - r) ^ 2 - (1 + a) * (1 + a * r) * r = 0 := by
  intro r
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1a : 0 < 1 + a := by linarith
  have hden_pos : 0 < 3 + a + Real.sqrt 5 * (1 + a) := by nlinarith
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [r]
  rw [refinedIndivRadius_apply]
  field_simp [hden_pos.ne']
  nlinarith [hsq]

/-- **Individual refined Bohr–Rogosinski inequality, first part**:
for $f \in \mathcal{B}$ and $|z| = r \le r_{|a_0|}$,
$A(z) := |f(z)| + \sum_{n=1}^\infty |a_n| r^n + \left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right)
\sum_{n=1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem refined_indiv_bohr_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ refinedIndivRadius ‖Complex.taylorCoeffAtZero f 0‖) :
    ‖f z‖ + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_eq : a = ‖f 0‖ := by simp [a]
  have ha1 : a < 1 := ha_eq ▸ hf.norm_apply_zero_lt_one
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := lt_of_le_of_lt hr (refinedIndivRadius_gt_sqrt5_sub_two ha0 ha1).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  have hmod : ‖f z‖ ≤ (a + r) / (1 + a * r) := by
    have hm := hf.norm_apply_le hz_ball
    rw [hzr, ← ha_eq, add_comm r a, mul_comm r a] at hm
    exact hm
  have hcpvw := carlson_pvw_series hf hr0 hr1
  set r₀ : ℝ := refinedIndivRadius a
  have hq0 := refinedIndivRadius_quad_eq a (by linarith)
  have hq_nn : 0 ≤ (1 - r) ^ 2 - (1 + a) * (1 + a * r) * r := by
    have h1 : (1 - r₀) ^ 2 ≤ (1 - r) ^ 2 := by
      nlinarith [(refinedIndivRadius_gt_sqrt5_sub_two ha0 ha1).2]
    have h2 : (1 + a) * (1 + a * r) * r ≤ (1 + a) * (1 + a * r₀) * r₀ := by
      have hsub : (1 + a * r) * r ≤ (1 + a * r₀) * r₀ :=
        mul_le_mul (by nlinarith) hr hr0 (by nlinarith [hr0])
      calc (1 + a) * (1 + a * r) * r = (1 + a) * ((1 + a * r) * r) := by ring
        _ ≤ (1 + a) * ((1 + a * r₀) * r₀) := mul_le_mul_of_nonneg_left hsub (by linarith)
        _ = (1 + a) * (1 + a * r₀) * r₀ := by ring
    linarith
  have h1ar : 0 < 1 + a * r := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : 1 - ((a + r) / (1 + a * r) + (1 - a ^ 2) * (r / (1 - r))) =
      (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r) / ((1 + a * r) * (1 - r)) := by
    field_simp [h1ar.ne', h1r.ne']; ring
  have hnn : 0 ≤ 1 - ((a + r) / (1 + a * r) + (1 - a ^ 2) * (r / (1 - r))) := by
    rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) hq_nn) (by positivity)
  linarith

/-- **Sharpness of $r_{a_0}$ for every $a \in [0, 1)$**: for any
$r \in (r_a, 1)$, `Complex.bohrExtremal a` satisfies $|f_a(0)| = a$ and $A(-r) > 1$. -/
theorem refined_indiv_bohr_ineq_sharp {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr_gt : refinedIndivRadius a < r) (hr1 : r < 1) :
    let f := Complex.bohrExtremal a
    Complex.IsUnitDiscSelfMap f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        1 < ‖f z‖ + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  intro f
  have hfB : Complex.IsUnitDiscSelfMap f :=
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hf0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    dsimp only [f]
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0]
  have hr_a_pos : 0 < refinedIndivRadius a := by
    rw [refinedIndivRadius_apply]; positivity
  have hr0 : 0 < r := lt_trans hr_a_pos hr_gt
  refine ⟨hfB, hf0, -(r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr0.le]; exact hr1
  · rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  · rw [hf0]
    dsimp only [f]
    rw [norm_bohrExtremal_neg_real ha0 hr0.le, add_assoc,
      carlson_pvw_bohrExtremal_eq ha0 ha1 hr0.le hr1]
    set r₀ : ℝ := refinedIndivRadius a
    have hq0 := refinedIndivRadius_quad_eq a (by linarith)
    have hq_neg : (1 - r) ^ 2 - (1 + a) * (1 + a * r) * r < 0 := by
      have h1 : (1 - r) ^ 2 < (1 - r₀) ^ 2 := by nlinarith
      have h2 : (1 + a) * (1 + a * r₀) * r₀ < (1 + a) * (1 + a * r) * r := by
        have hsub : (1 + a * r₀) * r₀ < (1 + a * r) * r :=
          mul_lt_mul' (by nlinarith) hr_gt hr_a_pos.le (by positivity)
        calc (1 + a) * (1 + a * r₀) * r₀ = (1 + a) * ((1 + a * r₀) * r₀) := by ring
          _ < (1 + a) * ((1 + a * r) * r) := mul_lt_mul_of_pos_left hsub (by linarith)
          _ = (1 + a) * (1 + a * r) * r := by ring
      linarith
    have h1ar : 0 < 1 + a * r := by positivity
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hdiff : (a + r) / (1 + a * r) + (1 - a ^ 2) * (r / (1 - r)) - 1 =
        (1 - a) * (-((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r)) / ((1 + a * r) * (1 - r)) := by
      field_simp [h1ar.ne', h1r.ne']; ring
    have hpos : 0 < (1 - a) * (-((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r)) /
        ((1 + a * r) * (1 - r)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith

/-- Existence and uniqueness in $(0, 1)$ of the root $r'_{a_0}$ of the repaired cubic
$(1 - a^2) r^3 - (1 + 2 a) r^2 - 2 r + 1 = 0$ for $a \ge 0$. -/
theorem existsUnique_refinedIndivSqRadius {a : ℝ} (ha0 : 0 ≤ a) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1 = 0 := by
  let G : ℝ → ℝ := fun r ↦ -((1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1)
  have hrew : ∀ r : ℝ, G r = r * (1 + a * r) ^ 2 - (1 - r ^ 2) * (1 - r) := fun r ↦ by
    dsimp [G]; ring
  have hex : ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ G r = 0 := by
    refine existsUnique_root_Ioo_of_strictMonoOn (by dsimp [G]; fun_prop)
      (fun x hx y hy hxy ↦ ?_) ?_ ?_
    · rw [hrew x, hrew y]
      have hx0 : 0 ≤ x := hx.1
      have h1 : x * (1 + a * x) ^ 2 < y * (1 + a * y) ^ 2 := by
        have hsq : (1 + a * x) ^ 2 ≤ (1 + a * y) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 2
        exact mul_lt_mul hxy hsq (by positivity) hy.1
      have hx2_le1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      have hxy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy.le 2
      have h2 : (1 - y ^ 2) * (1 - y) ≤ (1 - x ^ 2) * (1 - x) :=
        mul_le_mul (by linarith) (by linarith) (by linarith [hy.2]) (by linarith)
      linarith
    · dsimp [G]; norm_num
    · dsimp [G]; nlinarith [sq_nonneg a]
  obtain ⟨r, ⟨hr_mem, hGr⟩, huniq⟩ := hex
  refine ⟨r, ⟨hr_mem, by dsimp [G] at hGr; linarith⟩, fun y ⟨hy_mem, hPy⟩ ↦
    huniq y ⟨hy_mem, by dsimp [G]; linarith⟩⟩

/-- The individual squared Bohr–Rogosinski radius $r'_a \in (0, 1)$ for $a \in [0, 1)$
(defaulting to `1 / 3` outside $[0, 1)$). -/
noncomputable def refinedIndivSqRadius (a : ℝ) : ℝ :=
  if ha : 0 ≤ a ∧ a < 1 then (existsUnique_refinedIndivSqRadius ha.1).choose else 1 / 3

theorem refinedIndivSqRadius_def (a : ℝ) :
    refinedIndivSqRadius a =
      if ha : 0 ≤ a ∧ a < 1 then (existsUnique_refinedIndivSqRadius ha.1).choose
      else 1 / 3 := by rw [refinedIndivSqRadius]

theorem refinedIndivSqRadius_spec {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    refinedIndivSqRadius a ∈ Ioo (0 : ℝ) 1 ∧
      (1 - a ^ 2) * refinedIndivSqRadius a ^ 3 -
        (1 + 2 * a) * refinedIndivSqRadius a ^ 2 - 2 * refinedIndivSqRadius a + 1 = 0 := by
  rw [refinedIndivSqRadius_def, dite_eq_left ⟨ha0, ha1⟩]
  exact (existsUnique_refinedIndivSqRadius ha0).choose_spec.1

/-- Strict two-sided bounds $1 / 3 < r'_{a_0} < 1 / (2 + a)$ for every $a \in [0, 1)$. -/
theorem refinedIndivSqRadius_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    1 / 3 < refinedIndivSqRadius a ∧ refinedIndivSqRadius a < 1 / (2 + a) := by
  obtain ⟨hr_mem, hr_eq⟩ := refinedIndivSqRadius_spec ha0 ha1
  set r₀ : ℝ := refinedIndivSqRadius a
  let P : ℝ → ℝ := fun r ↦ (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1
  have hP_anti : ∀ {x y : ℝ}, 0 ≤ x → y ≤ 1 → x ≤ y → P y ≤ P x := by
    intro x y hx0 hy1 hxy
    have hx_rew : P x = (1 - x ^ 2) * (1 - x) - x * (1 + a * x) ^ 2 := by dsimp [P]; ring
    have hy_rew : P y = (1 - y ^ 2) * (1 - y) - y * (1 + a * y) ^ 2 := by dsimp [P]; ring
    rw [hx_rew, hy_rew]
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 (hxy.trans hy1)
    have hxy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy 2
    have h1 : (1 - y ^ 2) * (1 - y) ≤ (1 - x ^ 2) * (1 - x) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : x * (1 + a * x) ^ 2 ≤ y * (1 + a * y) ^ 2 :=
      mul_le_mul hxy (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
        (by positivity) (by linarith)
    linarith
  have hP_third : 0 < P (1 / 3) := by
    have : P (1 / 3) = (1 - a) * (7 + a) / 27 := by dsimp [P]; ring
    rw [this]; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have h2a_pos : 0 < 2 + a := by linarith
  have hP_upper : P (1 / (2 + a)) < 0 := by
    have : P (1 / (2 + a)) = -((1 - a) * (1 + a) ^ 2) / (2 + a) ^ 3 := by
      dsimp [P]; field_simp [h2a_pos.ne']; ring
    rw [this]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) (by positivity)))
      (by positivity)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have := hP_anti hr_mem.1.le (by norm_num) hle
    linarith [show P r₀ = 0 from hr_eq]
  · by_contra hge; push Not at hge
    have hle1 : 1 / (2 + a) ≤ 1 := by rw [div_le_one h2a_pos]; linarith
    have := hP_anti (by positivity) hr_mem.2.le hge
    linarith [show P r₀ = 0 from hr_eq]

/-- **Individual refined Bohr–Rogosinski inequality, second part** (`\label{Th-4.3}`, repaired):
for $f \in \mathcal{B}$ and $|z| = r \le r'_{|a_0|}$,
$B(z) := |f(z)|^2 + \sum_{n=1}^\infty |a_n| r^n + \left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right)
\sum_{n=1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem refined_indiv_bohr_sq_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r)
    (hr : r ≤ refinedIndivSqRadius ‖Complex.taylorCoeffAtZero f 0‖) :
    ‖f z‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha_eq : a = ‖f 0‖ := by simp [a]
  have ha1 : a < 1 := ha_eq ▸ hf.norm_apply_zero_lt_one
  obtain ⟨hr₀_mem, hr₀_eq⟩ := refinedIndivSqRadius_spec ha0 ha1
  set r₀ : ℝ := refinedIndivSqRadius a
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := lt_of_le_of_lt hr hr₀_mem.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  have hmod_sq : ‖f z‖ ^ 2 ≤ ((a + r) / (1 + a * r)) ^ 2 := by
    have hm := hf.norm_apply_le hz_ball
    rw [hzr, ← ha_eq, add_comm r a, mul_comm r a] at hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hcpvw := carlson_pvw_series hf hr0 hr1
  have hP_nn : 0 ≤ (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1 := by
    have hrew1 : (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1 =
        (1 - r ^ 2) * (1 - r) - r * (1 + a * r) ^ 2 := by ring
    have hrew0 : (1 - a ^ 2) * r₀ ^ 3 - (1 + 2 * a) * r₀ ^ 2 - 2 * r₀ + 1 =
        (1 - r₀ ^ 2) * (1 - r₀) - r₀ * (1 + a * r₀) ^ 2 := by ring
    have hr2_le : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hr2_1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1.le
    have h1 : (1 - r₀ ^ 2) * (1 - r₀) ≤ (1 - r ^ 2) * (1 - r) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [hr₀_mem.2]) (by linarith)
    have h2 : r * (1 + a * r) ^ 2 ≤ r₀ * (1 + a * r₀) ^ 2 :=
      mul_le_mul hr (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
        (by positivity) hr₀_mem.1.le
    linarith
  have h1ar : 0 < 1 + a * r := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : 1 - (((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r / (1 - r))) =
      (1 - a ^ 2) * ((1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1) /
        ((1 + a * r) ^ 2 * (1 - r)) := by
    field_simp [h1ar.ne', h1r.ne']; ring
  have hnn : 0 ≤ 1 - (((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r / (1 - r))) := by
    rw [hdiff]; exact div_nonneg (mul_nonneg (by nlinarith) hP_nn) (by positivity)
  linarith

/-- **Sharpness of $r'_a$ for every $a \in [0, 1)$**: for any
$r \in (r'_a, 1)$, `Complex.bohrExtremal a` satisfies $|f_a(0)| = a$ and $B(-r) > 1$. -/
theorem refined_indiv_bohr_sq_ineq_sharp {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr_gt : refinedIndivSqRadius a < r) (hr1 : r < 1) :
    let f := Complex.bohrExtremal a
    Complex.IsUnitDiscSelfMap f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        1 < ‖f z‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) := by
  intro f
  have hfB : Complex.IsUnitDiscSelfMap f :=
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hf0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    dsimp only [f]
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0]
  obtain ⟨hr₀_mem, hr₀_eq⟩ := refinedIndivSqRadius_spec ha0 ha1
  set r₀ : ℝ := refinedIndivSqRadius a
  have hr0 : 0 < r := lt_trans hr₀_mem.1 hr_gt
  refine ⟨hfB, hf0, -(r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr0.le]; exact hr1
  · rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  · rw [hf0]
    dsimp only [f]
    rw [norm_bohrExtremal_neg_real ha0 hr0.le, add_assoc,
      carlson_pvw_bohrExtremal_eq ha0 ha1 hr0.le hr1]
    have hP_neg : (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1 < 0 := by
      have hrew1 : (1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1 =
          (1 - r ^ 2) * (1 - r) - r * (1 + a * r) ^ 2 := by ring
      have hrew0 : (1 - a ^ 2) * r₀ ^ 3 - (1 + 2 * a) * r₀ ^ 2 - 2 * r₀ + 1 =
          (1 - r₀ ^ 2) * (1 - r₀) - r₀ * (1 + a * r₀) ^ 2 := by ring
      have hr2_gt : r₀ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr_gt hr₀_mem.1.le two_ne_zero
      have hr0_sq_lt1 : r₀ ^ 2 < 1 := pow_lt_one₀ hr₀_mem.1.le hr₀_mem.2 two_ne_zero
      have h1 : (1 - r ^ 2) * (1 - r) < (1 - r₀ ^ 2) * (1 - r₀) :=
        mul_lt_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 : r₀ * (1 + a * r₀) ^ 2 ≤ r * (1 + a * r) ^ 2 := by
        have h1ar0 : 0 ≤ 1 + a * r₀ := by nlinarith [hr₀_mem.1]
        exact mul_le_mul hr_gt.le (pow_le_pow_left₀ h1ar0 (by nlinarith) 2)
          (sq_nonneg _) hr0.le
      linarith
    have h1ar : 0 < 1 + a * r := by positivity
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hdiff : ((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r / (1 - r)) - 1 =
        (1 - a ^ 2) * (-((1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1)) /
          ((1 + a * r) ^ 2 * (1 - r)) := by
      field_simp [h1ar.ne', h1r.ne']; ring
    have hpos : 0 < (1 - a ^ 2) * (-((1 - a ^ 2) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1)) /
        ((1 + a * r) ^ 2 * (1 - r)) :=
      div_pos (mul_pos (by nlinarith) (by linarith)) (by positivity)
    linarith

/-- **Counterexample to the $1 - |a_0|^3$ cubic typo in `\label{Th-4.3}` (`main.tex:550`)**:
there exist $f \in \mathcal{B}$, a unique root $r_{\mathrm{lit}} \in (0, 1)$ of
$(1 - |a_0|^3) r^3 - (1 + 2|a_0|) r^2 - 2r + 1 = 0$, and $z \in \mathbb{D}$ with
$|z| = r < r_{\mathrm{lit}}$ for which $B(z) > 1$. -/
theorem refined_indiv_bohr_cubic_typo_counterexample :
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
      ∃ r_lit ∈ Ioo (0 : ℝ) 1,
        (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 3) * r_lit ^ 3 -
            (1 + 2 * ‖Complex.taylorCoeffAtZero f 0‖) * r_lit ^ 2 - 2 * r_lit + 1 = 0 ∧
          ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ < r_lit ∧
            1 < ‖f z‖ ^ 2 +
                (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) +
              (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
                (∑' k : ℕ,
                  ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) := by
  let a : ℝ := 1 / 2
  let f : ℂ → ℂ := Complex.bohrExtremal a
  have hfB : Complex.IsUnitDiscSelfMap f :=
    Complex.isUnitDiscSelfMap_bohrExtremal (by dsimp [a]; norm_num)
  have hf0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    dsimp only [f]
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero,
      Complex.norm_of_nonneg (by dsimp [a]; norm_num)]
  let Q : ℝ → ℝ := fun r ↦ (1 - a ^ 3) * r ^ 3 - (1 + 2 * a) * r ^ 2 - 2 * r + 1
  let r : ℝ := 379 / 1000
  have hQr : 0 < Q r := by dsimp [Q, a, r]; norm_num
  have hQ1 : Q 1 < 0 := by dsimp [Q, a]; norm_num
  have hcont : ContinuousOn (fun x ↦ -Q x) (Icc r 1) := by dsimp [Q]; fun_prop
  have hmem0 : (0 : ℝ) ∈ Icc (-Q r) (-Q 1) := ⟨by linarith, by linarith⟩
  obtain ⟨r_lit, hr_icc, hnegQ⟩ := intermediate_value_Icc (by dsimp [r]; norm_num) hcont hmem0
  have hQ_zero : Q r_lit = 0 := neg_eq_zero.mp hnegQ
  have hr_lt_lit : r < r_lit := lt_of_le_of_ne hr_icc.1 fun h ↦ by subst h; linarith
  have hlit_lt_one : r_lit < 1 := lt_of_le_of_ne hr_icc.2 fun h ↦ by subst h; linarith
  refine ⟨f, hfB, r_lit, ⟨lt_trans (by dsimp [r]; norm_num) hr_lt_lit, hlit_lt_one⟩, ?_,
    -(r : ℂ), ?_, ?_, ?_⟩
  · rwa [hf0]
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg (by dsimp [r]; norm_num)]
    dsimp [r]; norm_num
  · rw [norm_neg, Complex.norm_of_nonneg (by dsimp [r]; norm_num)]; exact hr_lt_lit
  · have hzr : ‖-(r : ℂ)‖ = r := by
      rw [norm_neg, Complex.norm_of_nonneg (by dsimp [r]; norm_num)]
    have ha0 : 0 ≤ a := by dsimp [a]; norm_num
    have ha1 : a < 1 := by dsimp [a]; norm_num
    have hr0 : 0 ≤ r := by dsimp [r]; norm_num
    have hr1 : r < 1 := by dsimp [r]; norm_num
    rw [hzr, hf0]
    dsimp only [f]
    rw [norm_bohrExtremal_neg_real ha0 hr0, add_assoc,
      carlson_pvw_bohrExtremal_eq ha0 ha1 hr0 hr1]
    dsimp [a, r]; norm_num

end IndividualRefinedBohrRogosinski

end Papers.arxiv_2308_13188
