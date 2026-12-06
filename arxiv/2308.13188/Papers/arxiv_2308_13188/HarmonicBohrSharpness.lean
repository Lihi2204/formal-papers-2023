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
public import Papers.arxiv_2308_13188.HarmonicBohr
public import Papers.arxiv_2308_13188.HarmonicSeriesBohr
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2308_13188.HarmonicBounds

/-!
# Sharpness and Non-Sharpness Analysis for Harmonic Bohr Inequalities

Completes the full sharpness and non-sharpness classification for Theorem 3.5,
Corollaries 3.1–3.3, Theorem 3.6, and Corollaries 3.4–3.5 of Molla Basir
Ahamed, *Generalized Bohr inequalities for certain classes of functions and their applications*,
`arXiv:2308.13188v1`, under standard Lean axioms.

## Source correspondence

- `main.tex`: Section 3 (Theorem 3.5, Corollaries 3.1–3.3, Theorem 3.6, and Corollaries 3.4–3.5,
  lines 596–715, 735–805).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Shared Auxiliary Estimates for $\tilde{G}^0_{\mathcal{H}}(\beta)$ -/

section Helpers

private lemma harmonic_coeff_sum_one {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) :
    ‖Complex.taylorCoeffAtZero h 1‖ + ‖Complex.taylorCoeffAtZero g 1‖ = 1 := by
  have hf_h0 := (inClassGtilde0_iff.mp hf).1
  have hh1 := (inClassH_iff.mp (inClassH0_iff.mp hf_h0).1).2.2
  have hg1 := (inClassH0_iff.mp hf_h0).2
  rw [Complex.taylorCoeffAtZero_one, Complex.taylorCoeffAtZero_one, hh1, hg1, norm_one, norm_zero,
    add_zero]

private lemma harmonic_coeff_sum_le_of_ge_one {β : ℝ} (hβ_half : β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - β) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmonic_coeff_sum_one hf]; linarith
  · exact harmonic_coeff_sum_le hf hn2

private lemma norm_harmEval_pow_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) {z : ℂ} {r : ℝ}
    (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖harmEval h g z‖ ^ m ≤ (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hzr hr1
  have h1β : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  have hg_up := (harmonic_growth_bounds hf hz_ball).2
  have hdiv : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 + r) / (1 - r) :=
    div_le_div₀ (by positivity) (by linarith) h1r (by linarith)
  have hfac_nn : 0 ≤ β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖)) :=
    add_nonneg hβ0 (mul_nonneg h1β (div_nonneg (by positivity) (by linarith)))
  have hstep := mul_le_mul hzr (add_le_add_right (mul_le_mul_of_nonneg_left hdiv h1β) β)
    hfac_nn hr0
  linarith

private lemma tsum_le_geom {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hle : ∀ k, f k ≤ a * q ^ k) : (∑' k, f k) ≤ a / (1 - q) := by
  refine Real.tsum_le_of_sum_range_le hf fun K ↦ ?_
  have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left a
  exact (Finset.sum_le_sum fun k _ ↦ hle k).trans ((hs.sum_le_tsum (Finset.range K)
    fun _ _ ↦ by positivity).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
      ← div_eq_mul_inv]))

private lemma tsum_le_add_geom {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {a q : ℝ} (ha : 0 ≤ a)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hle : ∀ j, f (j + 1) ≤ a * q ^ j) :
    (∑' k, f k) ≤ f 0 + a / (1 - q) := by
  refine Real.tsum_le_of_sum_range_le hf fun K ↦ ?_
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (hf 0) (div_nonneg ha (sub_pos.mpr hq1).le)
  | succ M =>
    rw [Finset.sum_range_succ']
    have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left a
    have ht := (Finset.sum_le_sum fun j _ ↦ hle j).trans ((hs.sum_le_tsum (Finset.range M)
      fun _ _ ↦ by positivity).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1,
        ← div_eq_mul_inv]))
    linarith

private lemma tsum_const_mul_pow_add {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑' k : ℕ, c * r ^ (M + k)) = c * r ^ M / (1 - r) := by
  simp_rw [pow_add r M, ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
    ← div_eq_mul_inv]

private lemma tsum_const_mul_pow_two_add {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑' k : ℕ, c * r ^ (2 * (M + k))) = c * r ^ (2 * M) / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  simp_rw [show ∀ k, 2 * (M + k) = 2 * M + 2 * k by omega, pow_add, pow_mul r 2, ← mul_assoc,
    tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2, ← div_eq_mul_inv]

private lemma summable_pow_mul_geom_add_two (p : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ p * r ^ (k + 2) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) 2).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p hr)

private lemma summable_succ_mul_geom_add_two {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) * r ^ (k + 2) :=
  (((summable_pow_mul_geom_add_two 1 hr).congr fun _ ↦ by rw [pow_one]).add
    ((summable_nat_add_iff (f := fun n : ℕ ↦ r ^ n) 2).mpr
      (summable_geometric_of_norm_lt_one hr))).congr fun _ ↦ by push_cast; ring

private lemma harmonic_tail_seq_tsum_le {β : ℝ} (hβ1 : β < 1) {ψ : ℕ → ℝ}
    (hψ_nn : ∀ k, 0 ≤ ψ k) (hsumm : Summable ψ) {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) :
    (∑' k : ℕ,
        (‖Complex.taylorCoeffAtZero h (k + 2)‖ + ‖Complex.taylorCoeffAtZero g (k + 2)‖) *
          ψ k) ≤
      2 * (1 - β) * ∑' k : ℕ, ψ k := by
  have h1β : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (by positivity) (hψ_nn k)) fun K ↦
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (harmonic_coeff_sum_le hf (by omega)) (hψ_nn k)).trans
      ((hsumm.mul_left (2 * (1 - β))).sum_le_tsum (Finset.range K)
        fun k _ ↦ mul_nonneg (by positivity) (hψ_nn k))

end Helpers

/-! ### Generalized Harmonic Bohr–Rogosinski Inequality and Sharpness Classification -/

section GeneralHarmonicSharpness

private noncomputable def n1Slack (μ lam β : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  if N = 1 then (1 - 2 * β) * r
  else if N = 2 then lam * (1 + r / (1 - r)) * ((4 * (1 - β) ^ 2 - 1) * r ^ 2)
  else μ * (4 * (1 - β) ^ 2 - 1) * (r ^ N / (1 - r))

private lemma n1Slack_eq_zero_of_inactive {μ lam β : ℝ} {N : ℕ}
    (h : 2 ≤ N ∧ (μ = 0 ∨ N ≤ 2) ∧ (lam = 0 ∨ 3 ≤ N)) (r : ℝ) : n1Slack μ lam β N r = 0 := by
  dsimp [n1Slack]; rcases h with ⟨hN2, hμ0 | hNle2, hlam0 | hN3⟩ <;> split_ifs <;>
    simp_all <;> omega

private lemma n1Slack_nonneg {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hβ : β ≤ 1 / 2)
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ n1Slack μ lam β N r := by
  have h12 : 0 ≤ 1 - 2 * β := by linarith
  have h4β : 0 ≤ 4 * (1 - β) ^ 2 - 1 := by nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  dsimp [n1Slack]; split_ifs <;> positivity

private lemma n1Slack_pos {μ lam β : ℝ} (hβ : β < 1 / 2) {N : ℕ}
    (hn1 : N = 1 ∨ (N = 2 ∧ 0 < lam) ∨ (3 ≤ N ∧ 0 < μ)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < n1Slack μ lam β N r := by
  have h12 : 0 < 1 - 2 * β := by linarith
  have h4β : 0 < 4 * (1 - β) ^ 2 - 1 := by nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  dsimp [n1Slack]; rcases hn1 with rfl | ⟨rfl, hlam_pos⟩ | ⟨hN3, hμ_pos⟩
  · simp only [↓reduceIte]; positivity
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]; positivity
  · simp only [show N ≠ 1 by omega, show N ≠ 2 by omega, ↓reduceIte]; positivity

private lemma n1Slack_mono {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hβ : β ≤ 1 / 2) (N : ℕ)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    n1Slack μ lam β N x ≤ n1Slack μ lam β N y := by
  have h12 : 0 ≤ 1 - 2 * β := by linarith
  have h4β : 0 ≤ 4 * (1 - β) ^ 2 - 1 := by nlinarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have h1x : 0 < 1 - x := sub_pos.mpr (hxy.trans_lt hy1)
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  dsimp [n1Slack]; split_ifs
  · exact mul_le_mul_of_nonneg_left hxy h12
  · have h1 : 1 + x / (1 - x) ≤ 1 + y / (1 - y) :=
      add_le_add_right (div_le_div₀ hy0 hxy h1y (by linarith)) 1
    have h2 : (4 * (1 - β) ^ 2 - 1) * x ^ 2 ≤ (4 * (1 - β) ^ 2 - 1) * y ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy 2) h4β
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hlam) h2 (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (pow_nonneg hy0 N) (pow_le_pow_left₀ hx0 hxy N) h1y (by linarith))
      (mul_nonneg hμ h4β)

private lemma harmonicBohrS_le_harmonicGenEq_sub_n1Slack_add_beta {μ lam β : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (h_act : (2 ≤ N ∧ (μ = 0 ∨ N ≤ 2) ∧ (lam = 0 ∨ 3 ≤ N)) ∨ β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) {z : ℂ} {r : ℝ}
    (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicBohrS h g μ lam m N r z ≤ harmonicGenEq μ lam β m N r - n1Slack μ lam β N r + β := by
  have h1β : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  rw [harmonicBohrS_def, harmonicGenEq_def]; dsimp only [n1Slack]
  set t : ℕ := (N - 1) / 2
  have ha1b1 := harmonic_coeff_sum_one hf
  have hb1 := norm_harmEval_pow_le hβ0 hβ1 m hf hzr hr0 hr1
  rcases lt_trichotomy N 2 with hN_lt | rfl | hN3
  · obtain rfl : N = 1 := by omega
    have hβ_half : β ≤ 1 / 2 := h_act.resolve_left (by omega)
    have h2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (1 + k)‖) * r ^ (1 + k)) ≤
        r + 2 * (1 - β) * r ^ 2 / (1 - r) := by
      have hts := tsum_le_add_geom (f := fun k ↦ (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (1 + k)‖) * r ^ (1 + k)) (fun _ ↦ by positivity)
        (a := 2 * (1 - β) * r ^ 2) (by positivity) hr0 hr1 fun j ↦ by
          rw [show 1 + (j + 1) = 2 + j by omega, pow_add]
          exact (mul_le_mul_of_nonneg_right (harmonic_coeff_sum_le hf (by omega))
            (by positivity)).trans_eq (by ring)
      rw [add_zero, pow_one, ha1b1, one_mul] at hts; exact hts
    have h4 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (0 + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (0 + 1 + k)‖) ^ 2 * r ^ (2 * (0 + 1 + k))) ≤
        4 * (1 - β) ^ 2 * r ^ 2 / (1 - r ^ 2) := by
      refine tsum_le_geom (fun _ ↦ by positivity) (by positivity) (sq_nonneg r) hr2_lt fun k ↦ ?_
      have hc := pow_le_pow_left₀ (by positivity)
        (harmonic_coeff_sum_le_of_ge_one hβ_half hf (n := 0 + 1 + k) (by omega)) 2
      rw [show 2 * (0 + 1 + k) = 2 + 2 * k by omega, pow_add, pow_mul r 2 k]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    have hmul4 : lam * (1 + r / (1 - r)) *
          (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (0 + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero g (0 + 1 + k)‖) ^ 2 * r ^ (2 * (0 + 1 + k))) ≤
        (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ 2 / (1 - r ^ 2)) :=
      (mul_le_mul_of_nonneg_left h4
        (mul_nonneg hlam (by positivity : 0 ≤ 1 + r / (1 - r)))).trans_eq (by ring)
    have hid : 2 * (1 - β) * r / (1 - r) - (1 - 2 * β) * r =
        r + 2 * (1 - β) * r ^ 2 / (1 - r) := by field_simp [h1r.ne']; ring
    have ht0 : t = 0 := rfl
    simp only [ht0, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, zero_div, add_zero, zero_add,
      pow_one] at hb1 h2 hmul4 ⊢
    linarith
  · have h2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (2 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (2 + k)‖) * r ^ (2 + k)) ≤
        2 * (1 - β) * r ^ 2 / (1 - r) :=
      tsum_le_geom (fun _ ↦ by positivity) (by positivity) hr0 hr1 fun k ↦ by
        rw [pow_add r 2 k]
        exact (mul_le_mul_of_nonneg_right (harmonic_coeff_sum_le hf (by omega))
          (by positivity)).trans_eq (by ring)
    have h4 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (0 + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (0 + 1 + k)‖) ^ 2 * r ^ (2 * (0 + 1 + k))) ≤
        r ^ 2 + (2 * (1 - β)) ^ 2 * r ^ 4 / (1 - r ^ 2) := by
      have hts := tsum_le_add_geom (f := fun k ↦ (‖Complex.taylorCoeffAtZero h (0 + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (0 + 1 + k)‖) ^ 2 * r ^ (2 * (0 + 1 + k)))
        (fun _ ↦ by positivity) (a := (2 * (1 - β)) ^ 2 * r ^ 4) (by positivity) (sq_nonneg r)
        hr2_lt fun j ↦ by
          have hc := pow_le_pow_left₀ (by positivity)
            (harmonic_coeff_sum_le hf (n := 0 + 1 + (j + 1)) (by omega)) 2
          rw [show 2 * (0 + 1 + (j + 1)) = 4 + 2 * j by omega, pow_add, pow_mul r 2 j]
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
      rw [add_zero, zero_add, mul_one, ha1b1, one_pow, one_mul] at hts; exact hts
    have hmul4 : lam * (1 + r / (1 - r)) *
          (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (0 + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero g (0 + 1 + k)‖) ^ 2 * r ^ (2 * (0 + 1 + k))) ≤
        (1 + r / (1 - r)) * (lam * r ^ 2 + 4 * lam * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2)) :=
      (mul_le_mul_of_nonneg_left h4
        (mul_nonneg hlam (by positivity : 0 ≤ 1 + r / (1 - r)))).trans_eq (by ring)
    have hid : (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ 2 / (1 - r ^ 2)) -
        lam * (1 + r / (1 - r)) * ((4 * (1 - β) ^ 2 - 1) * r ^ 2) =
        (1 + r / (1 - r)) * (lam * r ^ 2 + 4 * lam * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2)) := by
      field_simp [h1r2.ne']; ring
    have ht0 : t = 0 := rfl
    simp only [ht0, lt_self_iff_false, ↓reduceIte, OfNat.ofNat_ne_one, mul_zero, zero_mul, zero_div,
      add_zero, zero_add] at hb1 h2 hmul4 ⊢
    linarith
  · have ht1 : 1 ≤ t := by dsimp [t]; omega
    have h2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
          ‖Complex.taylorCoeffAtZero g (N + k)‖) * r ^ (N + k)) ≤
        2 * (1 - β) * r ^ N / (1 - r) :=
      tsum_le_geom (fun _ ↦ by positivity) (by positivity) hr0 hr1 fun k ↦ by
        rw [pow_add r N k]
        exact (mul_le_mul_of_nonneg_right (harmonic_coeff_sum_le hf (by omega))
          (by positivity)).trans_eq (by ring)
    have h4 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) ≤
        (2 * (1 - β)) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2) := by
      refine tsum_le_geom (fun _ ↦ by positivity) (by positivity) (sq_nonneg r) hr2_lt fun k ↦ ?_
      have hc := pow_le_pow_left₀ (by positivity) (harmonic_coeff_sum_le hf (n := t + 1 + k)
        (by omega)) 2
      rw [show 2 * (t + 1 + k) = (2 * t + 2) + 2 * k by omega, pow_add, pow_mul r 2 k]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    have hmul4 : lam * (1 + r / (1 - r)) *
          (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) ≤
        (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) :=
      (mul_le_mul_of_nonneg_left h4
        (mul_nonneg hlam (by positivity : 0 ≤ 1 + r / (1 - r)))).trans_eq (by ring)
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩
    have hsum_t : ∑ k ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2 ≤
        1 + 4 * (1 - β) ^ 2 * ((t - 1 : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ h1_mem, ha1b1, one_pow]
      have htail : ∑ k ∈ (Finset.Icc 1 t).erase 1,
            (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2 ≤
          ∑ _k ∈ (Finset.Icc 1 t).erase 1, (2 * (1 - β)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (by positivity) ?_ 2
        have hk_er := Finset.mem_erase.mp hk
        have hk_icc := Finset.mem_Icc.mp hk_er.2
        exact harmonic_coeff_sum_le hf (by omega)
      rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, Nat.card_Icc,
        Nat.add_sub_cancel_right, nsmul_eq_mul] at htail
      linarith
    have hmul3 : μ * (∑ k ∈ Finset.Icc 1 t,
            (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2) *
          (r ^ N / (1 - r)) ≤
        (μ * r ^ N + 4 * μ * (1 - β) ^ 2 * r ^ N * ((t - 1 : ℕ) : ℝ)) / (1 - r) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_t hμ)
        (div_nonneg (pow_nonneg hr0 N) h1r.le)).trans_eq (by ring)
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast (by omega : t - 1 + 1 = t)
    have hid : 4 * μ * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) -
        μ * (4 * (1 - β) ^ 2 - 1) * (r ^ N / (1 - r)) =
        (μ * r ^ N + 4 * μ * (1 - β) ^ 2 * r ^ N * ((t - 1 : ℕ) : ℝ)) / (1 - r) := by
      rw [← hcast]; field_simp [h1r.ne']; ring
    simp only [show N ≠ 1 by omega, show N ≠ 2 by omega, ↓reduceIte, show 0 < t by omega, mul_one]
      at hmul3 ⊢
    linarith

private lemma extremalHarmonicH_coeff_sum_eq {β : ℝ} (hβ1 : β < 1) {n : ℕ}
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ β = 1 / 2)) :
    ‖Complex.taylorCoeffAtZero (extremalHarmonicH β) n‖ +
      ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) n‖ = 2 * (1 - β) := by
  have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) n = 0 :=
    (Complex.taylorCoeffAtZero_const 0 n).trans (ite_self _)
  rw [taylorCoeff_extremalHarmonicH, h0, norm_zero, add_zero]
  rcases hn with hn2 | ⟨hn1, rfl⟩
  · simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte,
      Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * (1 - β))]
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp only [one_ne_zero, ↓reduceIte, norm_one]; norm_num
    · simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]; norm_num

private lemma extremalHarmonicH_harmonicBohrS_eq {μ lam β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (h_act : (2 ≤ N ∧ (μ = 0 ∨ N ≤ 2) ∧ (lam = 0 ∨ 3 ≤ N)) ∨ β = 1 / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicBohrS (extremalHarmonicH β) 0 μ lam m N r (r : ℂ) =
      harmonicGenEq μ lam β m N r + β := by
  rw [harmonicBohrS_def, harmonicGenEq_def]; dsimp only
  set t : ℕ := (N - 1) / 2
  have hb1 : ‖harmEval (extremalHarmonicH β) 0 (r : ℂ)‖ ^ m =
      (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m := by
    rw [norm_extremalHarmonic_pos_real hβ0 hβ1 hr0 hr1]; congr 1; ring
  have hb2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (N + k)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k)‖) * r ^ (N + k)) =
      2 * (1 - β) * r ^ N / (1 - r) := by
    have hce : ∀ k, ‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (N + k)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k)‖ = 2 * (1 - β) := by
      intro k
      refine extremalHarmonicH_coeff_sum_eq hβ1 ?_
      rcases h_act with ⟨hN2, _, _⟩ | rfl
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, rfl⟩
    simp_rw [hce]; exact tsum_const_mul_pow_add hr0 hr1 N
  have hb3 : μ * (if 0 < t then (1 : ℝ) else 0) *
        (∑ k ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) k‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) k‖) ^ 2) *
        (r ^ N / (1 - r)) =
      4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) := by
    rcases h_act with ⟨_, hμ_or, _⟩ | rfl
    · rcases hμ_or with rfl | hN2
      · simp
      · have ht0 : t = 0 := by dsimp [t]; omega
        simp [ht0]
    · have hsum_t : ∑ k ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffAtZero (extremalHarmonicH (1 / 2)) k‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) k‖) ^ 2 =
          4 * (1 - 1 / 2 : ℝ) ^ 2 * (t : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 t,
              (‖Complex.taylorCoeffAtZero (extremalHarmonicH (1 / 2)) k‖ +
                ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) k‖) ^ 2
            = ∑ _k ∈ Finset.Icc 1 t, (2 * (1 - 1 / 2 : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [extremalHarmonicH_coeff_sum_eq hβ1 (Or.inr ⟨(Finset.mem_Icc.mp hk).1, rfl⟩)]
          _ = 4 * (1 - 1 / 2 : ℝ) ^ 2 * (t : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]; ring
      rw [hsum_t]; ring
  have hb4 : lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (t + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) =
      (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) := by
    by_cases hlam0 : lam = 0
    · simp [hlam0]
    · have hce : ∀ k, (‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (t + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (t + 1 + k)‖) ^ 2 = 4 * (1 - β) ^ 2 :=
          fun k ↦ by
        have hce1 : ‖Complex.taylorCoeffAtZero (extremalHarmonicH β) (t + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (t + 1 + k)‖ = 2 * (1 - β) := by
          refine extremalHarmonicH_coeff_sum_eq hβ1 ?_
          rcases h_act with ⟨_, _, hlam_or⟩ | rfl
          · have hN3 := hlam_or.resolve_left hlam0
            have ht1 : 1 ≤ t := by dsimp [t]; omega
            exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, rfl⟩
        rw [hce1]; ring
      simp_rw [hce, tsum_const_mul_pow_two_add hr0 hr1 (t + 1),
        show 2 * (t + 1) = 2 * t + 2 by omega]
      ring
  rw [hb1, hb2, hb3, hb4]; ring

private lemma continuousAt_harmonicGenEq {μ lam β : ℝ} {m N : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ContinuousAt (harmonicGenEq μ lam β m N) r := by
  have h1r : 1 - r ≠ 0 := by linarith
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have heq : harmonicGenEq μ lam β m N = fun x ↦
      let t : ℕ := (N - 1) / 2
      (β * x + (1 - β) * ((1 + x) / (1 - x)) * x) ^ m +
        2 * (1 - β) * x ^ N / (1 - x) +
        4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * x ^ N * (t : ℝ) / (1 - x) +
        (1 + x / (1 - x)) * (4 * lam * (1 - β) ^ 2 * x ^ (2 * t + 2) / (1 - x ^ 2)) - β :=
    funext (harmonicGenEq_def μ lam β m N)
  rw [heq]; fun_prop (disch := assumption)

/-- **Extended generalized harmonic Bohr–Rogosinski inequality when $n = 1$ is inactive**
(Theorem 3.5, `main.tex:596–601`) for all $0 < \beta < 1$. -/
theorem harmonic_general_bohr_ineq_of_n1_inactive {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (hμ_or : μ = 0 ∨ N ≤ 2) (hlam_or : lam = 0 ∨ 3 ≤ N)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius μ lam β m N) :
    harmonicBohrS h g μ lam m N r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec hμ hlam hβ0 hβ1 hm (N := N) (by omega)
  have hr1 : r < 1 := lt_of_le_of_lt hr hR_mem.2
  have hS := harmonicBohrS_le_harmonicGenEq_sub_n1Slack_add_beta hμ hlam hβ0.le hβ1 m (by omega)
    (Or.inl ⟨hN, hμ_or, hlam_or⟩) hf hzr hr0 hr1
  rw [n1Slack_eq_zero_of_inactive ⟨hN, hμ_or, hlam_or⟩] at hS
  have hmono := (harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) (N :=
    N) (by omega)).monotoneOn
    ⟨hr0, hr1⟩ ⟨hR_mem.1.le, hR_mem.2⟩ hr
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  linarith

/-- **Sharpness of `harmonicGenRadius μ lam β m N` in Theorem 3.5**
for $\frac{1}{3} \le \beta < 1$ whenever $n = 1$ is inactive or $\beta = 1/2$. -/
theorem harmonic_general_bohr_sharp {μ lam β r : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (h_act : (2 ≤ N ∧ (μ = 0 ∨ N ≤ 2) ∧ (lam = 0 ∨ 3 ≤ N)) ∨ β = 1 / 2)
    (hr_gt : harmonicGenRadius μ lam β m N < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          harmonicBohrS h 0 μ lam m N r z := by
  intro h; have hβ0 : 0 < β := by linarith
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec hμ hlam hβ0 hβ1 hm hN
  obtain ⟨_, hnc, hbd_eq⟩ := extremalHarmonic_boundaryDist_eq_beta hβ_ge hβ1
  have hr0 : 0 < r := lt_trans hR_mem.1 hr_gt
  refine ⟨extremalHarmonicH_inClassGtilde0 hβ1, hnc, (r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
  · exact Complex.norm_of_nonneg hr0.le
  · rw [hbd_eq, extremalHarmonicH_harmonicBohrS_eq hβ0.le hβ1 m hN h_act hr0.le hr1]
    have hs := harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) hN
      ⟨hR_mem.1.le, hR_mem.2⟩ ⟨hr0.le, hr1⟩ hr_gt
    linarith [hR_eq]

/-- **Non-sharpness of `harmonicGenRadius μ lam β m N` for $0 < \beta < 1/3$** via the Koebe
gap $\rho(\beta) > \beta$. -/
theorem harmonic_general_bohr_not_sharp_lt_third {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ R' ∈ Ioo (harmonicGenRadius μ lam β m N) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          harmonicBohrS h g μ lam m N r z ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have hβ1 : β < 1 := by linarith
  obtain ⟨ρ, hρ_gt, hkoebe⟩ := harmonic_boundaryDist_gt_beta_of_lt_third hβ0.le hβ_lt
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec hμ hlam hβ0 hβ1 hm hN
  set R₀ := harmonicGenRadius μ lam β m N
  have hcont : ContinuousAt (fun r ↦ harmonicGenEq μ lam β m N r + β) R₀ :=
    (continuousAt_harmonicGenEq (μ := μ) (lam := lam) (β := β) (m := m) (N := N)
      hR_mem.1.le hR_mem.2).add continuousAt_const
  have hev : ∀ᶠ r in 𝓝[>] R₀, harmonicGenEq μ lam β m N r + β < ρ :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith [hR_eq]))
  obtain ⟨R', hFR', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hR_mem.2)).exists
  refine ⟨R', hR'_mem, fun h g hf hnc r hr z hzr ↦ ?_⟩
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR'_mem.2
  have hS := harmonicBohrS_le_harmonicGenEq_sub_n1Slack_add_beta hμ hlam hβ0.le hβ1 m hN
    (Or.inr (by linarith)) hf hzr hr.1 hr1
  have hsnn := n1Slack_nonneg hμ hlam (by linarith : β ≤ 1 / 2) N hr.1 hr1
  have hmono := (harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) hN).monotoneOn
    ⟨hr.1, hr1⟩ ⟨(lt_trans hR_mem.1 hR'_mem.1).le, hR'_mem.2⟩ hr.2
  have hbd := (hkoebe h g hf).2 hnc
  linarith

/-- **Non-sharpness of `harmonicGenRadius μ lam β m N` for $0 < \beta < 1/2$ when $n = 1$ is
active** ($N = 1$, $N = 2$ with $\lambda > 0$, or $N \ge 3$ with $\mu > 0$). -/
theorem harmonic_general_bohr_not_sharp_n1_active {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ_half : β < 1 / 2) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hn1 : N = 1 ∨ (N = 2 ∧ 0 < lam) ∨ (3 ≤ N ∧ 0 < μ)) :
    ∃ R' ∈ Ioo (harmonicGenRadius μ lam β m N) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          harmonicBohrS h g μ lam m N r z ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have hβ1 : β < 1 := by linarith
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec hμ hlam hβ0 hβ1 hm hN
  set R₀ := harmonicGenRadius μ lam β m N
  have hδ : 0 < n1Slack μ lam β N R₀ := n1Slack_pos hβ_half hn1 hR_mem.1 hR_mem.2
  have hcont : ContinuousAt (harmonicGenEq μ lam β m N) R₀ :=
    continuousAt_harmonicGenEq hR_mem.1.le hR_mem.2
  have hev : ∀ᶠ r in 𝓝[>] R₀, harmonicGenEq μ lam β m N r < n1Slack μ lam β N R₀ :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith [hR_eq]))
  obtain ⟨R', hFR', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hR_mem.2)).exists
  refine ⟨R', hR'_mem, fun h g hf hnc r hr z hzr ↦ ?_⟩
  rcases le_or_gt r R₀ with hr_le | hr_gt
  · exact harmonic_general_bohr_ineq lam hμ hlam hβ0 hβ_half.le hm hN hf hnc hzr hr.1 hr_le
  · have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR'_mem.2
    have hS := harmonicBohrS_le_harmonicGenEq_sub_n1Slack_add_beta hμ hlam hβ0.le hβ1 m hN
      (Or.inr hβ_half.le) hf hzr hr.1 hr1
    have hmono := (harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) hN).monotoneOn
      ⟨hr.1, hr1⟩ ⟨(lt_trans hR_mem.1 hR'_mem.1).le, hR'_mem.2⟩ hr.2
    have hslack := n1Slack_mono hμ hlam hβ_half.le N hR_mem.1.le hr_gt.le hr1
    have hbd := beta_le_boundaryDist hβ0.le hf hnc
    linarith

end GeneralHarmonicSharpness

/-! ### Sharpness and Non-Sharpness for Corollaries 3.1–3.3 -/

section Corollaries37To39

private lemma n1_active_one_one {N : ℕ} (hN : 1 ≤ N) :
    N = 1 ∨ (N = 2 ∧ (0 : ℝ) < 1) ∨ (3 ≤ N ∧ (0 : ℝ) < 1) := by
  rcases lt_trichotomy N 2 with _ | rfl | _
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨rfl, zero_lt_one⟩)
  · exact Or.inr (Or.inr ⟨by omega, zero_lt_one⟩)

/-- **Non-sharpness of Corollary 3.1 for $0 < \beta < 1/3$** (`main.tex:611`). -/
theorem harmonic_cor_3_7_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ R' ∈ Ioo (harmonicGenRadius 0 0 β m N) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          ‖harmEval h g z‖ ^ m +
              (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
                ‖Complex.taylorCoeffAtZero g (N + k)‖) * r ^ (N + k)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨R', hR'_mem, hmain⟩ :=
    harmonic_general_bohr_not_sharp_lt_third le_rfl le_rfl hβ0 hβ_lt hm hN
  refine ⟨R', hR'_mem, fun h g hf hnc r hr z hzr ↦ ?_⟩
  simpa [harmonicBohrS_def] using hmain h g hf hnc r hr z hzr

/-- **Non-sharpness of Corollary 3.1 at $N = 1$ for $0 < \beta < 1/2$** (`main.tex:611`). -/
theorem harmonic_cor_3_7_not_sharp_n1 {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ R' ∈ Ioo (harmonicGenRadius 0 0 β m 1) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          ‖harmEval h g z‖ ^ m +
              (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
                ‖Complex.taylorCoeffAtZero g (1 + k)‖) * r ^ (1 + k)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨R', hR'_mem, hmain⟩ :=
    harmonic_general_bohr_not_sharp_n1_active le_rfl le_rfl hβ0 hβ_half hm (le_refl 1) (Or.inl rfl)
  refine ⟨R', hR'_mem, fun h g hf hnc r hr z hzr ↦ ?_⟩
  simpa [harmonicBohrS_def] using hmain h g hf hnc r hr z hzr

/-- **Sharpness of Corollary 3.2, first part** at $\beta = 1/2$ (`main.tex:622`). -/
theorem harmonic_cor_3_8_first_sharp {r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hr_gt : harmonicGenRadius 1 1 (1 / 2) 1 N < r) (hr1 : r < 1) :
    let h := extremalHarmonicH (1 / 2)
    InClassGtilde0 (1 / 2) h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          harmonicBohrS h 0 1 1 1 N r z :=
  harmonic_general_bohr_sharp zero_le_one zero_le_one (by norm_num) (by norm_num)
    (le_refl 1) hN (Or.inr rfl) hr_gt hr1

/-- **Non-sharpness of Corollary 3.2, first part, for $0 < \beta < 1/2$** (`main.tex:622`). -/
theorem harmonic_cor_3_8_first_not_sharp_lt_half {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ R' ∈ Ioo (harmonicGenRadius 1 1 β 1 N) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          harmonicBohrS h g 1 1 1 N r z ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_not_sharp_n1_active zero_le_one zero_le_one hβ0 hβ_half (le_refl 1) hN
    (n1_active_one_one hN)

/-- **Sharpness of Corollary 3.2, second part** at $\beta = 1/2$ (`main.tex:629`). -/
theorem harmonic_cor_3_8_second_sharp {r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hr_gt : harmonicGenRadius 1 1 (1 / 2) 2 N < r) (hr1 : r < 1) :
    let h := extremalHarmonicH (1 / 2)
    InClassGtilde0 (1 / 2) h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          harmonicBohrS h 0 1 1 2 N r z :=
  harmonic_general_bohr_sharp zero_le_one zero_le_one (by norm_num) (by norm_num)
    (by omega) hN (Or.inr rfl) hr_gt hr1

/-- **Non-sharpness of Corollary 3.2, second part, for $0 < \beta < 1/2$** (`main.tex:629`). -/
theorem harmonic_cor_3_8_second_not_sharp_lt_half {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ R' ∈ Ioo (harmonicGenRadius 1 1 β 2 N) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          harmonicBohrS h g 1 1 2 N r z ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_not_sharp_n1_active zero_le_one zero_le_one hβ0 hβ_half (by omega) hN
    (n1_active_one_one hN)

/-- **Sharpness of Corollary 3.3, first part** at $\beta = 1/2$ (`main.tex:639`). -/
theorem harmonic_cor_3_9_first_sharp (r : ℝ)
    (hr_gt : harmonicGenRadius 0 1 (1 / 2) 1 1 < r) (hr1 : r < 1) :
    let h := extremalHarmonicH (1 / 2)
    InClassGtilde0 (1 / 2) h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          harmonicBohrS h 0 0 1 1 1 r z :=
  harmonic_general_bohr_sharp le_rfl zero_le_one (by norm_num) (by norm_num)
    (le_refl 1) (le_refl 1) (Or.inr rfl) hr_gt hr1

/-- **Sharpness of Corollary 3.3, second part** at $\beta = 1/2$ (`main.tex:647`). -/
theorem harmonic_cor_3_9_second_sharp (r : ℝ)
    (hr_gt : harmonicGenRadius 0 1 (1 / 2) 2 1 < r) (hr1 : r < 1) :
    let h := extremalHarmonicH (1 / 2)
    InClassGtilde0 (1 / 2) h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          harmonicBohrS h 0 0 1 2 1 r z :=
  harmonic_general_bohr_sharp le_rfl zero_le_one (by norm_num) (by norm_num)
    (by omega) (le_refl 1) (Or.inr rfl) hr_gt hr1

end Corollaries37To39

/-! ### Koebe Non-Sharpness on $(0, 1/3)$ for Theorem 3.6 and Corollaries 3.4–3.5 -/

section SeriesBohrNonSharpness

/-- **Uniform Koebe non-sharpness in Theorem 3.6 for $0 < \beta < 1/3$**:
every non-surjective $f \in \tilde{G}^0_{\mathcal{H}}(\beta)$ satisfies
$d(f(0), \partial f(\mathbb{D})) \ge \rho(\beta) > \beta$, so $R_\beta$ improves strictly. -/
theorem harmonic_seq_bohr_not_sharp_lt_third {φ : ℕ → ℝ → ℝ} {β R : ℝ}
    (hβ0 : 0 < β) (hβ_lt : β < 1 / 3)
    (hφ_nn : ∀ n : ℕ, 1 ≤ n → ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ φ n r)
    (hsumm : ∀ r ∈ Ico (0 : ℝ) 1, Summable fun k : ℕ ↦ φ (k + 2) r)
    (hcont_F : ContinuousOn (harmonicSeqEq φ β) (Ico (0 : ℝ) 1))
    (hsmono_F : StrictMonoOn (harmonicSeqEq φ β) (Ico (0 : ℝ) 1))
    (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hFR : harmonicSeqEq φ β R = 0) :
    ∃ R' ∈ Ioo R 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r * φ 1 r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * φ (k + 2) r) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨ρ, hρ_gt, hkoebe⟩ := harmonic_boundaryDist_gt_beta_of_lt_third hβ0.le hβ_lt
  have hF_cont : ContinuousAt (fun r ↦ harmonicSeqEq φ β r + β) R :=
    (hcont_F.continuousAt (Ico_mem_nhds hR_mem.1 hR_mem.2)).add continuousAt_const
  have hev : ∀ᶠ r in 𝓝[>] R, harmonicSeqEq φ β r + β < ρ :=
    (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith [hFR]))
  obtain ⟨R', hFR', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hR_mem.2)).exists
  refine ⟨R', hR'_mem, fun h g hf hnc r hr ↦ ?_⟩
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hR'_mem.2⟩
  have hR'_ico : R' ∈ Ico (0 : ℝ) 1 := ⟨(lt_trans hR_mem.1 hR'_mem.1).le, hR'_mem.2⟩
  have hts_le := harmonic_tail_seq_tsum_le (by linarith)
    (fun k ↦ hφ_nn (k + 2) (by omega) r hr_ico) (hsumm r hr_ico) hf
  have hFr_le := hsmono_F.monotoneOn hr_ico hR'_ico hr.2
  rw [harmonicSeqEq_def] at hFr_le
  have hbd := (hkoebe h g hf).2 hnc
  linarith

private lemma harmonic_power_series_not_sharp_lt_third (c : ℕ → ℝ) (hc_nn : ∀ k : ℕ, 0 ≤ c k)
    {β R : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3)
    {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Ico (0 : ℝ) 1))
    (hS_eq : ∀ {r : ℝ}, ‖r‖ < 1 → (∑' k : ℕ, c k * r ^ (k + 2)) = S r)
    (hsumm : ∀ {r : ℝ}, ‖r‖ < 1 → Summable fun k : ℕ ↦ c k * r ^ (k + 2))
    (hR_mem : R ∈ Ioo (0 : ℝ) 1) (hR_eq : R + 2 * (1 - β) * S R - β = 0) :
    ∃ R' ∈ Ioo R 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * c k * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨ρ, hρ_gt, hkoebe⟩ := harmonic_boundaryDist_gt_beta_of_lt_third hβ0.le hβ_lt
  have hF_cont : ContinuousAt (fun r ↦ r + 2 * (1 - β) * S r) R :=
    continuousAt_id.add
      (continuousAt_const.mul (hS_cont.continuousAt (Ico_mem_nhds hR_mem.1 hR_mem.2)))
  have hev : ∀ᶠ r in 𝓝[>] R, r + 2 * (1 - β) * S r < ρ :=
    (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith [hR_eq]))
  obtain ⟨R', hFR', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hR_mem.2)).exists
  refine ⟨R', hR'_mem, fun h g hf hnc r hr ↦ ?_⟩
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR'_mem.2
  have hr_n : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr1
  have hR'_n : ‖R'‖ < 1 := by
    rw [Real.norm_of_nonneg (lt_trans hR_mem.1 hR'_mem.1).le]; exact hR'_mem.2
  have hS_le : S r ≤ S R' := by
    rw [← hS_eq hr_n, ← hS_eq hR'_n]
    exact (hsumm hr_n).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 (k + 2)) (hc_nn k))
      (hsumm hR'_n)
  have hts_le := harmonic_tail_seq_tsum_le (by linarith)
    (fun k ↦ mul_nonneg (hc_nn k) (pow_nonneg hr.1 _)) (hsumm hr_n) hf
  simp_rw [← mul_assoc] at hts_le
  rw [hS_eq hr_n] at hts_le
  have hbd := (hkoebe h g hf).2 hnc
  nlinarith [hr.2, hβ0]

private lemma continuousOn_div_one_sub_pow {num : ℝ → ℝ} (hnum : Continuous num) (k : ℕ) :
    ContinuousOn (fun r ↦ num r / (1 - r) ^ k) (Ico (0 : ℝ) 1) := fun _ hx ↦
  ContinuousAt.continuousWithinAt (hnum.continuousAt.div
    ((continuous_const.sub continuous_id).pow k).continuousAt (pow_ne_zero k (by linarith [hx.2])))

/-- **Non-sharpness of $R_1(\beta)$ in Corollary 3.4 for $0 < \beta < 1/3$** (`main.tex:689`). -/
theorem harmonic_cor_3_13_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) :
    ∃ R' ∈ Ioo (harmonicR1Radius β) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR1Radius_spec hβ0 (by linarith)
  exact harmonic_power_series_not_sharp_lt_third (fun k ↦ ((k + 3 : ℕ) : ℝ))
    (fun _ ↦ by positivity) hβ0 hβ_lt (continuousOn_div_one_sub_pow (by fun_prop) 2)
    (fun {r} hr ↦ tsum_succ_mul_pow_from_two hr) (fun {r} hr ↦ summable_succ_mul_geom_add_two hr)
    hR_mem hR_eq

/-- **Non-sharpness of $R_2(\beta)$ in Corollary 3.5(i) for $0 < \beta < 1/3$**
(`main.tex:703`). -/
theorem harmonic_cor_3_14_i_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) :
    ∃ R' ∈ Ioo (harmonicR2Radius β) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * ((k + 2 : ℕ) : ℝ) * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR2Radius_spec hβ0 (by linarith)
  exact harmonic_power_series_not_sharp_lt_third (fun k ↦ ((k + 2 : ℕ) : ℝ))
    (fun _ ↦ by positivity) hβ0 hβ_lt (continuousOn_div_one_sub_pow (by fun_prop) 2)
    (fun {r} hr ↦ tsum_mul_pow_from_two hr)
    (fun {r} hr ↦ (summable_pow_mul_geom_add_two 1 hr).congr fun _ ↦ by rw [pow_one])
    hR_mem hR_eq

/-- **Non-sharpness of $R_3(\beta)$ in Corollary 3.5(ii) for $0 < \beta < 1/3$**
(`main.tex:708`). -/
theorem harmonic_cor_3_14_ii_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) :
    ∃ R' ∈ Ioo (harmonicR3Radius β) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * ((k + 2 : ℕ) : ℝ) ^ 2 * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR3Radius_spec hβ0 (by linarith)
  exact harmonic_power_series_not_sharp_lt_third (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2)
    (fun _ ↦ by positivity) hβ0 hβ_lt (continuousOn_div_one_sub_pow (by fun_prop) 3)
    (fun {r} hr ↦ tsum_sq_mul_pow_from_two hr) (fun {r} hr ↦ summable_pow_mul_geom_add_two 2 hr)
    hR_mem hR_eq

/-- **Non-sharpness of $R_4(\beta)$ in Corollary 3.5(iii) for $0 < \beta < 1/3$**
(`main.tex:713`). -/
theorem harmonic_cor_3_14_iii_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) :
    ∃ R' ∈ Ioo (harmonicR4Radius β) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (k + 2)‖) * ((k + 2 : ℕ) : ℝ) ^ 3 * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hR_mem, hR_eq⟩ := harmonicR4Radius_spec hβ0 (by linarith)
  exact harmonic_power_series_not_sharp_lt_third (fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 3)
    (fun _ ↦ by positivity) hβ0 hβ_lt (continuousOn_div_one_sub_pow (by fun_prop) 4)
    (fun {r} hr ↦ tsum_cube_mul_pow_from_two hr) (fun {r} hr ↦ summable_pow_mul_geom_add_two 3 hr)
    hR_mem hR_eq

/-- **Root non-existence at $\beta = 0$ in Corollary 3.5(i)–(iii)** (`main.tex:697`):
at $\beta = 0$, none of the defining equations for $R_2, R_3, R_4$ have a root in $(0, 1)$. -/
theorem harmonic_cor_3_14_no_root_beta_zero :
    (¬ ∃ r ∈ Ioo (0 : ℝ) 1,
      r + 2 * (1 - (0 : ℝ)) * ((2 - r) * r ^ 2 / (1 - r) ^ 2) - 0 = 0) ∧
    (¬ ∃ r ∈ Ioo (0 : ℝ) 1,
      r + 2 * (1 - (0 : ℝ)) * ((4 - 3 * r + r ^ 2) * r ^ 2 / (1 - r) ^ 3) - 0 = 0) ∧
    (¬ ∃ r ∈ Ioo (0 : ℝ) 1,
      r + 2 * (1 - (0 : ℝ)) *
        ((8 - 5 * r + 4 * r ^ 2 - r ^ 3) * r ^ 2 / (1 - r) ^ 4) - 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr, heq⟩
    have h1 : 0 < (2 - r) * r ^ 2 / (1 - r) ^ 2 :=
      div_pos (mul_pos (by linarith [hr.2]) (sq_pos_of_pos hr.1))
        (sq_pos_of_pos (by linarith [hr.2]))
    linarith [hr.1]
  · rintro ⟨r, hr, heq⟩
    have hpoly : 0 < 4 - 3 * r + r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1 : 0 < (4 - 3 * r + r ^ 2) * r ^ 2 / (1 - r) ^ 3 :=
      div_pos (mul_pos hpoly (sq_pos_of_pos hr.1)) (pow_pos (by linarith [hr.2]) 3)
    linarith [hr.1]
  · rintro ⟨r, hr, heq⟩
    have hpoly : 0 < 8 - 5 * r + 4 * r ^ 2 - r ^ 3 := by nlinarith [hr.1, hr.2]
    have h1 : 0 < (8 - 5 * r + 4 * r ^ 2 - r ^ 3) * r ^ 2 / (1 - r) ^ 4 :=
      div_pos (mul_pos hpoly (sq_pos_of_pos hr.1)) (pow_pos (by linarith [hr.2]) 4)
    linarith [hr.1]

end SeriesBohrNonSharpness

end Papers.arxiv_2308_13188
