module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton D. Baranov, Ilgiz R. Kayumov, Diana
   M. Khammatova, Ramis Sh. Khasyanov, "Weissler and Bernoulli type inequalities in Bergman
   spaces", arXiv:2302.05522 (v1), https://arxiv.org/abs/2302.05522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05522.RadialBergman

import Papers.arxiv_2302_05522.RadialBergmanParseval
import Papers.arxiv_2302_05522.ConvolutionInequality
import Papers.arxiv_2302_05522.BernoulliInequality

/-!
# Monotonically Decreasing Counterexamples to the Exponential Weissler Inequality

Constructs monotonically decreasing radial Bergman weights on $[0, 1)$ refuting the exponential
Weissler-type inequality $\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$ at $q = 2$
and on an open interval $(1, 1 + \varepsilon)$ (Theorem 1.3), including both
the piecewise weight $w^*$ and a $C^\infty$-smooth $L^1([0, 1))$-integrable polynomial weight.

## Main declarations

* **Piecewise antitone counterexample $w^*$**:
  - `Papers.arxiv_2302_05522.starCounterWeight`,
    `Papers.arxiv_2302_05522.antitoneOn_starCounterWeight_Ioo`,
    `Papers.arxiv_2302_05522.bergmanMoment_starCounterWeight`,
    `Papers.arxiv_2302_05522.isBergmanWeight_starCounterWeight`,
    `Papers.arxiv_2302_05522.not_integrableOn_starCounterWeight`,
    `Papers.arxiv_2302_05522.not_weissler_exp_starCounterWeight`:
    piecewise antitone weight $w^*$ on $(0, 1)$, its closed-form moments
    $h_n = \frac{1 + 2^{-n}}{2(1 + n)}$, non-integrability of $w^*$ without the radial factor
    $\rho$, and failure of the exponential contraction at $q = 2$ and on $(1, 1 + \varepsilon)$.
* **Smooth integrable antitone counterexample**:
  - `Papers.arxiv_2302_05522.smoothCounterWeight`,
    `Papers.arxiv_2302_05522.contDiff_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.antitoneOn_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.integrableOn_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.bergmanMoment_smoothCounterWeight_even`,
    `Papers.arxiv_2302_05522.isSummableBergmanWeight_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.isBergmanWeight_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.not_weissler_exp_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.exists_antitone_bergmanWeight_not_weissler_exp`:
    $C^\infty$-smooth $L^1([0, 1))$ antitone radial Bergman weight refuting the exponential
    Weissler-type inequality at $q = 2$ and near $q = 1^+$.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 1 (`\label{counter}`, existence of antitone counterexample):
    `Papers.arxiv_2302_05522.exists_antitone_bergmanWeight_not_weissler_exp`,
    `Papers.arxiv_2302_05522.not_weissler_exp_smoothCounterWeight`.
  - Section 4 (`\label{sec4}`, proof of `\label{counter}`):
    `Papers.arxiv_2302_05522.starCounterWeight`,
    `Papers.arxiv_2302_05522.bergmanMoment_starCounterWeight`,
    `Papers.arxiv_2302_05522.not_weissler_exp_starCounterWeight`,
    `Papers.arxiv_2302_05522.smoothCounterWeight`,
    `Papers.arxiv_2302_05522.not_weissler_exp_smoothCounterWeight`,
    `Papers.arxiv_2302_05522.exists_antitone_bergmanWeight_not_weissler_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05522

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

/-! ### Section 3: Monotonically Decreasing Counterexample Weights -/

section CounterexampleWeights

private lemma summable_and_tsum_inv_factorial_sq_shift_four :
    (Summable fun k : ℕ ↦ (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2)) ∧
      ∑' k : ℕ, (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2) ≤ 1 / 288 := by
  have hfac_ge : ∀ k : ℕ, 24 * 2 ^ k ≤ (k + 4).factorial := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.factorial_succ, pow_succ]
      calc
        24 * (2 ^ k * 2) = 2 * (24 * 2 ^ k) := by ring
        _ ≤ (k + 4 + 1) * (k + 4).factorial := Nat.mul_le_mul (by omega) ih
  have hterm_le : ∀ k : ℕ,
      (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2) ≤ (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hcast : (24 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 4).factorial : ℝ) := by exact_mod_cast hfac_ge k
    have hsq : (576 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 4).factorial : ℝ) ^ 2 := by
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hsq1 : ((24 : ℝ) * (2 : ℝ) ^ k) ^ 2 ≤ ((k + 4).factorial : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcast 2
      nlinarith
    have hrew : (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / (576 * (2 : ℝ) ^ k) := by
      rw [one_div_pow]; field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
  have hgeom : Summable fun k : ℕ ↦ (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 576 : ℝ)
  have hsumm : Summable fun k : ℕ ↦ (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom
  refine ⟨hsumm, ?_⟩
  calc
    ∑' k : ℕ, (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2)
      ≤ ∑' k : ℕ, (1 / 576 : ℝ) * (1 / 2 : ℝ) ^ k := hsumm.tsum_le_tsum hterm_le hgeom
    _ = (1 / 576 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (1 / 576 : ℝ) * (1 - 1 / 2)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 288 := by norm_num

private lemma not_weissler_exp_of_norm_rpow_gt {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {q : ℝ} (hq : 0 < q)
    (hgt : (bernoulliSeries w 1) ^ q < bernoulliSeries w q) :
    ¬ (weightedBergmanNorm (2 * q) w (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
        weightedBergmanNorm 2 w Complex.exp) := by
  intro hle
  have h2q_pos : 0 < 2 * q := by positivity
  have hrpow := Real.rpow_le_rpow (weightedBergmanNorm_nonneg _ _ _) hle h2q_pos.le
  rw [hw.weightedBergmanNorm_radialDilation_exp_rpow hq,
    Real.rpow_mul (weightedBergmanNorm_nonneg _ _ _), Real.rpow_two,
    hw.weightedBergmanNorm_exp_two_sq, ← bernoulliSeries_eq, ← bernoulliSeries_one_eq] at hrpow
  linarith

private lemma not_weissler_exp_of_partial_sum_bounds {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {B : ℝ}
    (hB_ub : ∑ n ∈ Finset.range 4, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) +
      bergmanMoment w 8 / 288 ≤ B)
    (hB_deriv : B * ((B - 1) - (B - 1) ^ 2 / 2 + (B - 1) ^ 3 / 3) <
      ∑ n ∈ Finset.range 4, (n : ℝ) * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2))
    (hB_two : B ^ 2 <
      ∑ n ∈ Finset.range 4, (2 : ℝ) ^ n * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) :
    ¬ (weightedBergmanNorm (2 * (2 : ℝ)) w
          (radialDilation (1 / Real.sqrt (2 : ℝ)) Complex.exp) ≤
        weightedBergmanNorm 2 w Complex.exp) ∧
    ∃ ε > 0, ∀ q ∈ Ioo (1 : ℝ) (1 + ε),
      ¬ (weightedBergmanNorm (2 * q) w
            (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
          weightedBergmanNorm 2 w Complex.exp) := by
  have hsumm0 : Summable fun n : ℕ ↦ bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff0_bound hw) 1).congr fun n ↦ by ring
  have hS1_gt_one : 1 < bernoulliSeries w 1 := by
    rw [bernoulliSeries_one_eq]
    exact hw.one_lt_tsum_moment_div_factorial_sq
  have hS1_le_B : bernoulliSeries w 1 ≤ B := by
    rw [bernoulliSeries_one_eq, ← hsumm0.sum_add_tsum_nat_add 4]
    obtain ⟨hsumm_inv, htsum_inv⟩ := summable_and_tsum_inv_factorial_sq_shift_four
    have hsumm_shift :
        Summable fun k : ℕ ↦ bergmanMoment w (2 * (k + 4)) / (((k + 4).factorial : ℝ) ^ 2) :=
      Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg (hw.bergmanMoment_pos _).le (sq_nonneg _))
        (fun k ↦ div_le_div_of_nonneg_right (hw.bergmanMoment_le_one _) (sq_nonneg _))
        hsumm_inv
    have htail_le :
        ∑' k : ℕ, bergmanMoment w (2 * (k + 4)) / (((k + 4).factorial : ℝ) ^ 2) ≤
          bergmanMoment w 8 / 288 := by
      calc
        ∑' k : ℕ, bergmanMoment w (2 * (k + 4)) / (((k + 4).factorial : ℝ) ^ 2)
          ≤ ∑' k : ℕ, bergmanMoment w 8 * (1 / (((k + 4).factorial : ℝ) ^ 2)) := by
            refine hsumm_shift.tsum_le_tsum (fun k ↦ ?_) (hsumm_inv.mul_left (bergmanMoment w 8))
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (hw.bergmanMoment_antitone (by omega)) (sq_nonneg _)
        _ = bergmanMoment w 8 * ∑' k : ℕ, (1 : ℝ) / (((k + 4).factorial : ℝ) ^ 2) := tsum_mul_left
        _ ≤ bergmanMoment w 8 * (1 / 288) :=
            mul_le_mul_of_nonneg_left htsum_inv (hw.bergmanMoment_pos 8).le
        _ = bergmanMoment w 8 / 288 := by ring
    linarith
  have hS1_pos : 0 < bernoulliSeries w 1 := zero_lt_one.trans hS1_gt_one
  have hB_gt_one : 1 < B := hS1_gt_one.trans_le hS1_le_B
  refine ⟨?_, ?_⟩
  · refine not_weissler_exp_of_norm_rpow_gt hw two_pos ?_
    rw [Real.rpow_two]
    have hsumm2 : Summable fun n : ℕ ↦
        (2 : ℝ) ^ n * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) :=
      (summable_mul_pow_of_abs_le_inv_factorial (coeff0_bound hw) 2).congr fun n ↦ by ring
    have hpart2 : ∑ n ∈ Finset.range 4,
        (2 : ℝ) ^ n * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) ≤
        bernoulliSeries w 2 := by
      have hle := hsumm2.sum_le_tsum (Finset.range 4) fun n _ ↦
        div_nonneg (mul_nonneg (pow_nonneg zero_le_two n) (hw.bergmanMoment_pos (2 * n)).le)
          (sq_nonneg _)
      rw [bernoulliSeries_def]
      exact hle.trans_eq (tsum_congr fun _ ↦ by ring)
    have hsq_le : bernoulliSeries w 1 ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ hS1_pos.le hS1_le_B 2
    linarith
  · let ψ : ℝ → ℝ := fun q ↦ bernoulliSeries w q - (bernoulliSeries w 1) ^ q
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    have hψ_deriv : HasDerivAt ψ
        (bernoulliSeriesDeriv1 w 1 - bernoulliSeries w 1 * Real.log (bernoulliSeries w 1)) 1 := by
      have hd1 := hasDerivAt_bernoulliSeries hw 1
      have hd2 := (Real.hasStrictDerivAt_const_rpow hS1_pos 1).hasDerivAt
      rw [Real.rpow_one] at hd2
      exact hd1.sub hd2
    have hsumm_n : Summable fun n : ℕ ↦
        (n : ℝ) * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hw.bergmanMoment_pos (2 * n)).le)
          (sq_nonneg _))
        (fun n ↦ ?_) (Real.summable_pow_div_factorial 1)
      rcases n with _ | k
      · simp
      · have hfac : (((k + 1).factorial : ℝ) ^ 2) =
            ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) * (k.factorial : ℝ) ^ 2) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
        have h1 : ((k + 1 : ℕ) : ℝ) * bergmanMoment w (2 * (k + 1)) /
            (((k + 1).factorial : ℝ) ^ 2) =
            bergmanMoment w (2 * (k + 1)) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ^ 2) := by
          rw [hfac]; field_simp
        rw [h1, one_pow]
        calc
          bergmanMoment w (2 * (k + 1)) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ^ 2)
            ≤ 1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (hw.bergmanMoment_le_one _) (by positivity)
          _ ≤ 1 / ((k + 1).factorial : ℝ) := by
              have hfac' : ((k + 1).factorial : ℝ) ≤
                  ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ^ 2 := by
                rw [Nat.factorial_succ, Nat.cast_mul]
                have hkf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
                exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) hfac'
    have hS1_deriv_eq : bernoulliSeriesDeriv1 w 1 =
        ∑' n : ℕ, (n : ℝ) * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) := by
      rw [hsumm_n.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
      rw [bernoulliSeriesDeriv1_def]
      refine tsum_congr fun k ↦ ?_
      have hfac : (((k + 1).factorial : ℝ) ^ 2) =
          ((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hfac]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast at hk1_ne ⊢
      field_simp [hk1_ne, hkf_ne]
      ring
    have hpart_n : ∑ n ∈ Finset.range 4,
        (n : ℝ) * bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) ≤
        bernoulliSeriesDeriv1 w 1 := by
      rw [hS1_deriv_eq]
      exact hsumm_n.sum_le_tsum (Finset.range 4) fun n _ ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hw.bergmanMoment_pos (2 * n)).le) (sq_nonneg _)
    have hlog_pos : 0 < Real.log (bernoulliSeries w 1) := Real.log_pos hS1_gt_one
    have hlog_le_cubic : Real.log (bernoulliSeries w 1) ≤
        (B - 1) - (B - 1) ^ 2 / 2 + (B - 1) ^ 3 / 3 := by
      calc
        Real.log (bernoulliSeries w 1) ≤ Real.log B := Real.log_le_log hS1_pos hS1_le_B
        _ = Real.log (1 + (B - 1)) := by ring_nf
        _ ≤ (B - 1) - (B - 1) ^ 2 / 2 + (B - 1) ^ 3 / 3 :=
            log_one_add_le_cubic (by linarith)
    have hprod_le : bernoulliSeries w 1 * Real.log (bernoulliSeries w 1) ≤
        B * ((B - 1) - (B - 1) ^ 2 / 2 + (B - 1) ^ 3 / 3) :=
      mul_le_mul hS1_le_B hlog_le_cubic hlog_pos.le (by linarith)
    let L : ℝ := bernoulliSeriesDeriv1 w 1 - bernoulliSeries w 1 * Real.log (bernoulliSeries w 1)
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have htend := hψ_deriv.tendsto_slope_zero
    have hev : {t : ℝ | t⁻¹ • (ψ (1 + t) - ψ 1) ∈ Ioi (L / 2)} ∈ 𝓝[≠] (0 : ℝ) :=
      htend (Ioi_mem_nhds (by linarith))
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    refine ⟨ε, hε_pos, fun q hq ↦ ?_⟩
    have ht_pos : 0 < q - 1 := sub_pos.mpr hq.1
    have ht_lt : q - 1 < ε := by linarith [hq.2]
    have hmem : q - 1 ∈ ball (0 : ℝ) ε ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]; exact ht_lt
      · simp [ht_pos.ne']
    have hsl := hε hmem
    simp only [Set.mem_ofPred_eq, mem_Ioi, hψ1, sub_zero, smul_eq_mul,
      show 1 + (q - 1) = q by ring] at hsl
    have hψq_pos : 0 < ψ q := by
      have hmul := mul_lt_mul_of_pos_left hsl ht_pos
      rw [mul_inv_cancel_left₀ ht_pos.ne'] at hmul
      exact (mul_pos ht_pos (half_pos hL_pos)).trans hmul
    exact not_weissler_exp_of_norm_rpow_gt hw (zero_lt_one.trans hq.1) (sub_pos.mp hψq_pos)

/-- Piecewise radial weight $w^*(\rho) = 3 / (2\rho)$ for $\rho \le 1/2$ and $1 / (2\rho)$ for
$\rho > 1/2$, monotonically decreasing on $(0, 1)$ and refuting the exponential Weissler-type
contraction. -/
def starCounterWeight (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then 3 / (2 * ρ) else 1 / (2 * ρ)

/-- Definitional unfolding of `Papers.arxiv_2302_05522.starCounterWeight`. -/
theorem starCounterWeight_def (ρ : ℝ) :
    starCounterWeight ρ = if ρ ≤ 1 / 2 then 3 / (2 * ρ) else 1 / (2 * ρ) := by
  rw [starCounterWeight]

@[simp, grind =]
theorem starCounterWeight_apply (ρ : ℝ) :
    starCounterWeight ρ = if ρ ≤ 1 / 2 then 3 / (2 * ρ) else 1 / (2 * ρ) := by
  rw [starCounterWeight]

/-- `Papers.arxiv_2302_05522.starCounterWeight` is antitone (monotonically decreasing) on
`(0, 1)`. -/
theorem antitoneOn_starCounterWeight_Ioo :
    AntitoneOn starCounterWeight (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [starCounterWeight_def, starCounterWeight_def]
  have ha_pos : 0 < 2 * a := by linarith [ha.1]
  have hb_pos : 0 < 2 * b := by linarith [hb.1]
  split_ifs with hb2 ha2
  · exact div_le_div_of_nonneg_left (by norm_num) ha_pos (by linarith)
  · exfalso; linarith
  · calc
      1 / (2 * b) ≤ 1 / (2 * a) := div_le_div_of_nonneg_left zero_le_one ha_pos (by linarith)
      _ ≤ 3 / (2 * a) := div_le_div_of_nonneg_right (by norm_num) ha_pos.le
  · exact div_le_div_of_nonneg_left zero_le_one ha_pos (by linarith)

private lemma integrableOn_pow_mul_starCounterWeight (n : ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n + 1) * starCounterWeight ρ) (Ioo (0 : ℝ) 1) volume ∧
      bergmanMoment starCounterWeight n = (1 + (2 : ℝ) ^ (-(n : ℤ))) / (2 * (1 + (n : ℝ))) := by
  let g : ℝ → ℝ := fun ρ ↦ (1 / 2 : ℝ) * ρ ^ n + (Iic (1 / 2 : ℝ)).indicator (fun u ↦ u ^ n) ρ
  have hg_eq : ∀ ρ ∈ Ioo (0 : ℝ) 1, ρ ^ (n + 1) * starCounterWeight ρ = g ρ := fun ρ hρ ↦ by
    dsimp only [g]
    rw [starCounterWeight_def, pow_succ]
    have hρ_ne : ρ ≠ 0 := hρ.1.ne'
    split_ifs with hle
    · rw [indicator_of_mem (mem_Iic.mpr hle)]
      field_simp [hρ_ne]; ring
    · rw [indicator_of_notMem (by simpa [mem_Iic] using hle)]
      field_simp [hρ_ne]; ring
  have hg1_int : IntegrableOn (fun ρ : ℝ ↦ (1 / 2 : ℝ) * ρ ^ n) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_const.mul (continuous_pow n)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hg2_int : IntegrableOn ((Iic (1 / 2 : ℝ)).indicator (fun u : ℝ ↦ u ^ n))
      (Ioo (0 : ℝ) 1) volume :=
    (((continuous_pow n).integrableOn_Icc).mono_set Ioo_subset_Icc_self).indicator
      measurableSet_Iic
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n + 1) * starCounterWeight ρ)
      (Ioo (0 : ℝ) 1) volume :=
    (hg1_int.add hg2_int).congr_fun (fun ρ hρ ↦ (hg_eq ρ hρ).symm) measurableSet_Ioo
  refine ⟨hint, ?_⟩
  rw [bergmanMoment_def, setIntegral_congr_fun measurableSet_Ioo hg_eq,
    integral_add hg1_int hg2_int]
  have hint1 : ∫ ρ in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * ρ ^ n =
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  have hset_inter : Ioo (0 : ℝ) 1 ∩ Iic (1 / 2 : ℝ) = Ioc (0 : ℝ) (1 / 2) := by
    ext ρ; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨⟨h0, _⟩, h2⟩ ↦ ⟨h0, h2⟩, fun ⟨h0, h2⟩ ↦ ⟨⟨h0, by linarith⟩, h2⟩⟩
  have hint2 : ∫ ρ in Ioo (0 : ℝ) 1, (Iic (1 / 2 : ℝ)).indicator (fun u : ℝ ↦ u ^ n) ρ =
      (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) := by
    rw [setIntegral_indicator measurableSet_Iic, hset_inter,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
  rw [hint1, hint2, zpow_neg, zpow_natCast, pow_succ, one_div (2 : ℝ), inv_pow]
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1n_ne : 1 + (n : ℝ) ≠ 0 := by positivity
  field_simp [hn1_ne, h1n_ne]
  ring

/-- Closed-form radial moment formula $h_n = \frac{1 + 2^{-n}}{2(1 + n)}$ for
`Papers.arxiv_2302_05522.starCounterWeight`. -/
theorem bergmanMoment_starCounterWeight (n : ℕ) :
    bergmanMoment starCounterWeight n = (1 + (2 : ℝ) ^ (-(n : ℤ))) / (2 * (1 + (n : ℝ))) :=
  (integrableOn_pow_mul_starCounterWeight n).2

/-- `Papers.arxiv_2302_05522.starCounterWeight` is a normalized radial Bergman weight. -/
theorem isBergmanWeight_starCounterWeight : IsBergmanWeight starCounterWeight := by
  rw [isBergmanWeight_iff]
  refine ⟨fun ρ hρ ↦ ?_, ?_, ?_⟩
  · rw [starCounterWeight_def]
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith [hρ.1])
  · simpa using (integrableOn_pow_mul_starCounterWeight 0).1
  · rw [bergmanMoment_starCounterWeight 0]
    norm_num

/-- `Papers.arxiv_2302_05522.starCounterWeight` is not Lebesgue integrable on `(0, 1)`,
motivating the smooth $L^1([0, 1))$ realization `smoothCounterWeight`. -/
theorem not_integrableOn_starCounterWeight :
    ¬ IntegrableOn starCounterWeight (Ioo (0 : ℝ) 1) volume := by
  intro hint
  have hmeas : AEStronglyMeasurable (fun ρ : ℝ ↦ (2 * ρ)⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (measurable_const.mul measurable_id).inv.aestronglyMeasurable
  have hdom : IntegrableOn (fun ρ : ℝ ↦ (2 * ρ)⁻¹) (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' hint hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have h2ρ : 0 < 2 * ρ := by linarith [hρ.1]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h2ρ.le), starCounterWeight_def, ← one_div]
    split_ifs
    · exact div_le_div_of_nonneg_right (by norm_num) h2ρ.le
    · exact le_rfl
  have hinv_int : IntervalIntegrable (fun ρ : ℝ ↦ ρ⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.congr_fun (hdom.const_mul (2 : ℝ)) (fun ρ _ ↦ ?_) measurableSet_Ioo
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [intervalIntegrable_inv_iff] at hinv_int
  rcases hinv_int with h01 | hnot
  · norm_num at h01
  · exact hnot left_mem_uIcc

/-- `Papers.arxiv_2302_05522.starCounterWeight` violates the exponential Weissler-type
Bergman-norm inequality $\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w^*)} \le \|\exp\|_{A^2(w^*)}$ at $q = 2$
and for all $q \in (1, 1 + \varepsilon)$ for some $\varepsilon > 0$. -/
theorem not_weissler_exp_starCounterWeight :
    ¬ (weightedBergmanNorm (2 * (2 : ℝ)) starCounterWeight
          (radialDilation (1 / Real.sqrt (2 : ℝ)) Complex.exp) ≤
        weightedBergmanNorm 2 starCounterWeight Complex.exp) ∧
    ∃ ε > 0, ∀ q ∈ Ioo (1 : ℝ) (1 + ε),
      ¬ (weightedBergmanNorm (2 * q) starCounterWeight
            (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
          weightedBergmanNorm 2 starCounterWeight Complex.exp) := by
  refine not_weissler_exp_of_partial_sum_bounds isBergmanWeight_starCounterWeight
    (B := (619 / 500 : ℝ)) ?_ ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bergmanMoment_starCounterWeight]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bergmanMoment_starCounterWeight]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bergmanMoment_starCounterWeight]
    norm_num

/-- Smooth bounded monotonically decreasing radial Bergman weight
$w(\rho) = \frac{22}{61}\bigl(50(1 - \rho^2)^{10} + 1\bigr)$ on $[0, 1)$, providing a smooth
$L^1([0, 1))$ realization of the counterexample to the exponential Weissler-type inequality. -/
def smoothCounterWeight (ρ : ℝ) : ℝ :=
  (22 / 61 : ℝ) * (50 * (1 - ρ ^ 2) ^ 10 + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_05522.smoothCounterWeight`. -/
theorem smoothCounterWeight_def (ρ : ℝ) :
    smoothCounterWeight ρ = (22 / 61 : ℝ) * (50 * (1 - ρ ^ 2) ^ 10 + 1) := by
  rw [smoothCounterWeight]

@[simp, grind =]
theorem smoothCounterWeight_apply (ρ : ℝ) :
    smoothCounterWeight ρ = (22 / 61 : ℝ) * (50 * (1 - ρ ^ 2) ^ 10 + 1) := by
  rw [smoothCounterWeight]

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` is $C^\infty$-smooth on all of `ℝ`. -/
theorem contDiff_smoothCounterWeight : ContDiff ℝ ∞ smoothCounterWeight := by
  rw [show smoothCounterWeight = fun ρ : ℝ ↦ (22 / 61 : ℝ) * (50 * (1 - ρ ^ 2) ^ 10 + 1) from
    funext smoothCounterWeight_def]
  exact contDiff_const.mul
    ((contDiff_const.mul ((contDiff_const.sub (contDiff_id.pow 2)).pow 10)).add contDiff_const)

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` is antitone (monotonically decreasing) on
`[0, 1)`. -/
theorem antitoneOn_smoothCounterWeight :
    AntitoneOn smoothCounterWeight (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [smoothCounterWeight_def, smoothCounterWeight_def]
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hab_sq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1 hab 2
  have hpow : (1 - b ^ 2) ^ 10 ≤ (1 - a ^ 2) ^ 10 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 10
  linarith

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` is Lebesgue integrable on `[0, 1)`. -/
theorem integrableOn_smoothCounterWeight :
    IntegrableOn smoothCounterWeight (Ico (0 : ℝ) 1) volume :=
  (contDiff_smoothCounterWeight.continuous.integrableOn_Icc).mono_set Ico_subset_Icc_self

private lemma intervalIntegral_pow_odd_mul_one_sub_sq_pow (k : ℕ) :
    ∀ n : ℕ, ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ k =
      (n.factorial : ℝ) * (k.factorial : ℝ) / (2 * ((n + k + 1).factorial : ℝ)) := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      Nat.add_zero, Nat.factorial_zero, Nat.cast_one, Nat.factorial_succ]
    push_cast
    have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n_ne : 2 * (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hn_ne, hn1_ne, h2n_ne]
    ring
  | succ k ih =>
    intro n
    let H : ℝ → ℝ := fun ρ ↦
      (1 - ρ ^ 2) ^ (k + 1) * (ρ ^ (2 * n + 2) / (2 * ((n : ℝ) + 1)))
    let f₁ : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ (k + 1)
    let f₂ : ℝ → ℝ := fun ρ ↦
      (((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) * (ρ ^ (2 * (n + 1) + 1) * (1 - ρ ^ 2) ^ k)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hH_deriv : ∀ ρ ∈ uIcc (0 : ℝ) 1, HasDerivAt H (f₁ ρ - f₂ ρ) ρ := fun ρ _ ↦ by
      have hu : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (1 - ρ ^ 2) ^ k * (-(2 * ρ))) ρ := by
        refine ((hasDerivAt_pow (k + 1) (1 - ρ ^ 2)).comp ρ
          ((hasDerivAt_pow 2 ρ).const_sub 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; ring
      have hv : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n + 2) / (2 * ((n : ℝ) + 1)))
          (ρ ^ (2 * n + 1)) ρ := by
        refine ((hasDerivAt_pow (2 * n + 2) ρ).div_const (2 * ((n : ℝ) + 1))).congr_deriv ?_
        push_cast
        field_simp [hn1_ne]
      refine (hu.mul hv).congr_deriv ?_
      dsimp [f₁, f₂]
      rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega, pow_succ]
      push_cast
      field_simp [hn1_ne]
      ring
    have hf₁_int : IntervalIntegrable f₁ volume 0 1 :=
      ((continuous_pow _).mul ((continuous_const.sub (continuous_pow 2)).pow _)).intervalIntegrable
        0 1
    have hf₂_int : IntervalIntegrable f₂ volume 0 1 :=
      (continuous_const.mul ((continuous_pow _).mul
        ((continuous_const.sub (continuous_pow 2)).pow _))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hf₁_int.sub hf₂_int)
    have hH1 : H 1 = 0 := by simp [H]
    have hH0 : H 0 = 0 := by simp [H]
    rw [hH1, hH0, sub_zero, intervalIntegral.integral_sub hf₁_int hf₂_int] at hftc
    have heq : ∫ ρ in (0 : ℝ)..1, f₁ ρ = ∫ ρ in (0 : ℝ)..1, f₂ ρ := sub_eq_zero.mp hftc
    dsimp [f₁, f₂] at heq
    rw [heq, intervalIntegral.integral_const_mul, ih (n + 1)]
    have hfac_n : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_k : ((k + 1).factorial : ℝ) = (((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [show n + 1 + k + 1 = n + (k + 1) + 1 by omega, hfac_n, hfac_k]
    have hden_ne : (((n + (k + 1) + 1).factorial : ℝ)) ≠ 0 := by positivity
    field_simp [hn1_ne, hden_ne]

/-- Exact formula for even radial moments of `Papers.arxiv_2302_05522.smoothCounterWeight`:
$h_{2n} = \frac{22}{61}\left(\frac{50\, n!\, 10!}{2\,(n + 11)!} + \frac{1}{2(n + 1)}\right)$. -/
theorem bergmanMoment_smoothCounterWeight_even (n : ℕ) :
    bergmanMoment smoothCounterWeight (2 * n) =
      (22 / 61 : ℝ) *
        (50 * (n.factorial : ℝ) * ((10 : ℕ).factorial : ℝ) / (2 * ((n + 11).factorial : ℝ)) +
          1 / (2 * ((n : ℝ) + 1))) := by
  rw [bergmanMoment_eq_intervalIntegral]
  have hcongr : ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1) * smoothCounterWeight ρ =
      (22 / 61 : ℝ) *
        (50 * (∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ 10) +
          (∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ 0)) := by
    have hi1 : IntervalIntegrable
        (fun ρ : ℝ ↦ (50 : ℝ) * (ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ 10)) volume 0 1 :=
      (continuous_const.mul ((continuous_pow _).mul
        ((continuous_const.sub (continuous_pow 2)).pow 10))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun ρ : ℝ ↦ ρ ^ (2 * n + 1) * (1 - ρ ^ 2) ^ 0) volume 0 1 :=
      ((continuous_pow _).mul
        ((continuous_const.sub (continuous_pow 2)).pow 0)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul 50, ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_const_mul (22 / 61 : ℝ)]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    rw [smoothCounterWeight_def]; ring
  rw [hcongr, intervalIntegral_pow_odd_mul_one_sub_sq_pow 10 n,
    intervalIntegral_pow_odd_mul_one_sub_sq_pow 0 n]
  simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ]
  push_cast
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  congr 2
  · ring
  · field_simp [hn_ne, hn1_ne]

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` is a summable radial Bergman weight. -/
theorem isSummableBergmanWeight_smoothCounterWeight :
    IsSummableBergmanWeight smoothCounterWeight := by
  refine isSummableBergmanWeight_iff.mpr ⟨fun ρ hρ ↦ ?_, integrableOn_smoothCounterWeight, ?_⟩
  · rw [smoothCounterWeight_def]
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    have hpow : 0 ≤ (1 - ρ ^ 2) ^ 10 := pow_nonneg (by linarith) 10
    linarith
  · have h0 := bergmanMoment_smoothCounterWeight_even 0
    rw [show 2 * 0 = 0 by rfl, show 0 + 11 = 11 by rfl,
      show (11 : ℕ).factorial = 11 * (10 : ℕ).factorial by rfl] at h0
    rw [h0, Nat.factorial_zero]
    push_cast
    have h10_ne : ((10 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h10_ne]
    norm_num

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` is a normalized radial Bergman weight. -/
theorem isBergmanWeight_smoothCounterWeight : IsBergmanWeight smoothCounterWeight :=
  isSummableBergmanWeight_smoothCounterWeight.isBergmanWeight

private lemma bergmanMoment_smoothCounterWeight_small :
    bergmanMoment smoothCounterWeight 0 = 1 ∧
      bergmanMoment smoothCounterWeight 2 = 29 / 183 ∧
      bergmanMoment smoothCounterWeight 4 = 56 / 793 ∧
      bergmanMoment smoothCounterWeight 6 = 1051 / 22204 ∧
      bergmanMoment smoothCounterWeight 8 = 3053 / 83265 := by
  have h10_ne : ((10 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  refine ⟨isBergmanWeight_smoothCounterWeight.bergmanMoment_zero, ?_, ?_, ?_, ?_⟩
  · have h := bergmanMoment_smoothCounterWeight_even 1
    rw [show 2 * 1 = 2 by rfl, show 1 + 11 = 12 by rfl,
      show (12 : ℕ).factorial = 12 * (10 : ℕ).factorial * 11 by rfl, Nat.factorial_one] at h
    rw [h]; push_cast; field_simp [h10_ne]; norm_num
  · have h := bergmanMoment_smoothCounterWeight_even 2
    rw [show 2 * 2 = 4 by rfl, show 2 + 11 = 13 by rfl,
      show (13 : ℕ).factorial = 13 * 12 * 11 * (10 : ℕ).factorial by rfl, Nat.factorial_two] at h
    rw [h]; push_cast; field_simp [h10_ne]; norm_num
  · have h := bergmanMoment_smoothCounterWeight_even 3
    rw [show 2 * 3 = 6 by rfl, show 3 + 11 = 14 by rfl,
      show (14 : ℕ).factorial = 14 * 13 * 12 * 11 * (10 : ℕ).factorial by rfl,
      show (3 : ℕ).factorial = 6 by rfl] at h
    rw [h]; push_cast; field_simp [h10_ne]; norm_num
  · have h := bergmanMoment_smoothCounterWeight_even 4
    rw [show 2 * 4 = 8 by rfl, show 4 + 11 = 15 by rfl,
      show (15 : ℕ).factorial = 15 * 14 * 13 * 12 * 11 * (10 : ℕ).factorial by rfl,
      show (4 : ℕ).factorial = 24 by rfl] at h
    rw [h]; push_cast; field_simp [h10_ne]; norm_num

/-- `Papers.arxiv_2302_05522.smoothCounterWeight` violates the exponential Weissler-type
Bergman-norm inequality $\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$ at $q = 2$
and for all $q \in (1, 1 + \varepsilon)$ for some $\varepsilon > 0$. -/
theorem not_weissler_exp_smoothCounterWeight :
    ¬ (weightedBergmanNorm (2 * (2 : ℝ)) smoothCounterWeight
          (radialDilation (1 / Real.sqrt (2 : ℝ)) Complex.exp) ≤
        weightedBergmanNorm 2 smoothCounterWeight Complex.exp) ∧
    ∃ ε > 0, ∀ q ∈ Ioo (1 : ℝ) (1 + ε),
      ¬ (weightedBergmanNorm (2 * q) smoothCounterWeight
            (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
          weightedBergmanNorm 2 smoothCounterWeight Complex.exp) := by
  obtain ⟨hm0, hm2, hm4, hm6, hm8⟩ := bergmanMoment_smoothCounterWeight_small
  refine not_weissler_exp_of_partial_sum_bounds isBergmanWeight_smoothCounterWeight
    (B := (59 / 50 : ℝ)) ?_ ?_ ?_
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
      show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl, hm0, hm2, hm4, hm6, hm8]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
      show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl, hm0, hm2, hm4, hm6]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
      show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl, hm0, hm2, hm4, hm6]
    norm_num

/-- **Existence of a monotonically decreasing radial Bergman weight violating the exponential
Weissler-type inequality** (Theorem 1.3): there exists a $C^\infty$-smooth summable antitone
radial Bergman weight `w` on `[0, 1)` for which
$\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$ fails at $q = 2$ as well as for every
$q \in (1, 1 + \varepsilon)$ for some $\varepsilon > 0$. -/
theorem exists_antitone_bergmanWeight_not_weissler_exp :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ IsSummableBergmanWeight w ∧ IsBergmanWeight w ∧
      AntitoneOn w (Ico (0 : ℝ) 1) ∧ IntegrableOn w (Ico (0 : ℝ) 1) volume ∧
      ¬ (weightedBergmanNorm (2 * (2 : ℝ)) w
            (radialDilation (1 / Real.sqrt (2 : ℝ)) Complex.exp) ≤
          weightedBergmanNorm 2 w Complex.exp) ∧
      ∃ ε > 0, ∀ q ∈ Ioo (1 : ℝ) (1 + ε),
        ¬ (weightedBergmanNorm (2 * q) w
              (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
            weightedBergmanNorm 2 w Complex.exp) :=
  ⟨smoothCounterWeight, contDiff_smoothCounterWeight, isSummableBergmanWeight_smoothCounterWeight,
    isBergmanWeight_smoothCounterWeight, antitoneOn_smoothCounterWeight,
    integrableOn_smoothCounterWeight, not_weissler_exp_smoothCounterWeight.1,
    not_weissler_exp_smoothCounterWeight.2⟩

end CounterexampleWeights

end Papers.arxiv_2302_05522

end
