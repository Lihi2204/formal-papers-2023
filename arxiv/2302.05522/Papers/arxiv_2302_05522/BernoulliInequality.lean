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
public import Papers.arxiv_2302_05522.ConcreteBergmanWeights

import Papers.arxiv_2302_05522.RadialBergmanParseval
import Papers.arxiv_2302_05522.ConvolutionInequality

/-!
# Logarithmic Moment Bound and Bernoulli-Type Inequalities in Bergman Spaces

Establishes the logarithmic moment inequality, the Bernoulli-type inequality
$\sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n} \le
  \left(\sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2}\right)^q$ ($q \ge 1$) and its Bergman-norm
counterpart $\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$ for radial Bergman weights
satisfying the strong three-term moment recurrence (see `Papers.arxiv_2302_05522.Counterexample`
for monotonically decreasing counterexamples).

## Main declarations

* **Consequences of the strong moment recurrence and logarithmic moment bound**:
  - `Papers.arxiv_2302_05522.weakcond_of_strong_moment_cond`: deduction of the two-step moment
    ratio inequality from the strong moment recurrence.
  - `Papers.arxiv_2302_05522.bergmanMoment_four_le`: fourth-moment bound
    $h_4 \le \frac{2 h_2^2}{h_2 + 1}$.
  - `Papers.arxiv_2302_05522.bergmanMoment_even_succ_div_le_mul_log`: logarithmic moment estimate
    $\frac{h_{2(n + 1)}}{n + 1} \le h_{2n} \log\left(\sum_{k=0}^\infty \frac{h_{2k}}{(k!)^2}\right)$
    for $n \ge 1$.
* **Bernoulli-type moment series, inequality, and exponential Bergman norm contraction**:
  - `Papers.arxiv_2302_05522.bernoulliSeries`,
    `Papers.arxiv_2302_05522.bernoulliSeriesDeriv1`,
    `Papers.arxiv_2302_05522.hasDerivAt_bernoulliSeries`:
    moment generating series $\sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n}$ and its derivative.
  - `Papers.arxiv_2302_05522.bernoulli_bergman_moment_lt_of_one_lt`,
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_inequality`:
    strict ($q > 1$) and non-strict ($q \ge 1$) Bernoulli-type moment inequalities.
  - `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_le`: Bergman-norm contraction
    $\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$ for $q \ge 1$.
  - `Papers.arxiv_2302_05522.bernoulli_bergman_moment_classicalBergmanWeight`,
    `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_classicalBergmanWeight_le`,
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_powerBergmanWeight`,
    `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_powerBergmanWeight_le`:
    concrete instantiations for classical weights $w_\alpha$ ($\alpha > 1$) and power weights
    $(m + 2)\rho^m$ ($m \ge 0$).
  - `Papers.arxiv_2302_05522.theorem_1_2_nonvacuous`: joint non-vacuity witness on
    `powerBergmanWeight 1` at $q = 3 / 2$.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 1:
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_inequality`,
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_lt_of_one_lt`,
    `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_le`,
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_classicalBergmanWeight`,
    `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_classicalBergmanWeight_le`.
  - Section 3:
    `Papers.arxiv_2302_05522.weakcond_of_strong_moment_cond`,
    `Papers.arxiv_2302_05522.bergmanMoment_four_le`,
    `Papers.arxiv_2302_05522.bergmanMoment_even_succ_div_le_mul_log`.
  - Section 4 (`\label{sec4}`, proof of `\label{mainth}` and power-weight remark):
    `Papers.arxiv_2302_05522.bernoulli_bergman_moment_powerBergmanWeight`,
    `Papers.arxiv_2302_05522.weightedBergmanNorm_radialDilation_exp_powerBergmanWeight_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05522

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

/-! ### Section 1: Consequences of Strong Moment Recurrence and Logarithmic Moment Bound -/

section MomentBounds

/-- If a radial Bergman weight `w` satisfies the strong three-term moment inequality for all
`m ≥ 1`, then it satisfies the two-step moment ratio inequality
`h_{2m} / h_{2(m - 1)} ≥ (m / (m + 1)) * (h_{2(m + 1)} / h_{2m})` for every `m ≥ 1`. -/
theorem weakcond_of_strong_moment_cond {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {m : ℕ} (hm : 1 ≤ m) :
    bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
      (m : ℝ) / ((m : ℝ) + 1) *
        (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)) := by
  have hm_cond := hcond m hm
  have hnonneg : 0 ≤ bergmanMoment w (2 * (m + 1)) /
      (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) :=
    div_nonneg (hw.bergmanMoment_pos (2 * (m + 1))).le
      (mul_nonneg (by positivity) (hw.bergmanMoment_pos (2 * (m - 1))).le)
  linarith

/-- For a radial Bergman weight `w` satisfying the strong three-term moment inequality, the fourth
moment is bounded above by $2 h_2^2 / (h_2 + 1)$. -/
theorem bergmanMoment_four_le {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m))) :
    bergmanMoment w 4 ≤ 2 * bergmanMoment w 2 ^ 2 / (bergmanMoment w 2 + 1) := by
  have h1 := hcond 1 le_rfl
  simp only [mul_one, Nat.sub_self, mul_zero, Nat.cast_one,
    show 2 * (1 + 1) = 4 by rfl, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  rw [hw.bergmanMoment_zero, div_one, mul_one] at h1
  have h2_pos : 0 < bergmanMoment w 2 := hw.bergmanMoment_pos 2
  have h2_add_pos : 0 < bergmanMoment w 2 + 1 := by linarith
  rw [le_div_iff₀ h2_add_pos]
  have hmul : bergmanMoment w 4 * (bergmanMoment w 2 + 1) =
      2 * bergmanMoment w 2 *
        (bergmanMoment w 4 / 2 + 1 / 2 * (bergmanMoment w 4 / bergmanMoment w 2)) := by
    field_simp [h2_pos.ne']
  rw [hmul]
  calc
    2 * bergmanMoment w 2 *
        (bergmanMoment w 4 / 2 + 1 / 2 * (bergmanMoment w 4 / bergmanMoment w 2))
      ≤ 2 * bergmanMoment w 2 * bergmanMoment w 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * bergmanMoment w 2 ^ 2 := by ring

/-- Under the strong three-term moment inequality on a radial Bergman weight `w`, every `n ≥ 1`
satisfies
$\frac{h_{2(n + 1)}}{n + 1} \le h_{2n} \log\left(\sum_{k=0}^\infty \frac{h_{2k}}{(k!)^2}\right)$. -/
theorem bergmanMoment_even_succ_div_le_mul_log {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ n ≥ 1,
      bergmanMoment w (2 * n) / bergmanMoment w (2 * (n - 1)) ≥
        bergmanMoment w (2 * (n + 1)) / (((n : ℝ) + 1) * bergmanMoment w (2 * (n - 1))) +
          (n : ℝ) / ((n : ℝ) + 1) *
            (bergmanMoment w (2 * (n + 1)) / bergmanMoment w (2 * n)))
    {n : ℕ} (hn : 1 ≤ n) :
    bergmanMoment w (2 * (n + 1)) / ((n : ℝ) + 1) ≤
      bergmanMoment w (2 * n) *
        Real.log (∑' k : ℕ, bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  let S : ℝ := ∑' k : ℕ, bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2)
  change bergmanMoment w (2 * (n + 1)) / ((n : ℝ) + 1) ≤ bergmanMoment w (2 * n) * Real.log S
  refine Nat.le_induction ?_ ?_ n hn
  · simp only [mul_one, Nat.cast_one, show 2 * (1 + 1) = 4 by rfl,
      show (1 : ℝ) + 1 = 2 by norm_num]
    have h2_pos : 0 < bergmanMoment w 2 := hw.bergmanMoment_pos 2
    have hsumm_S : Summable fun k : ℕ ↦ bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2) :=
      (hw.summable_pow_div_factorial_sq_mul_moment 1).congr fun k ↦ by ring
    have hhas_bessel := hasSum_pow_div_factorial_sq_besselI_zero h2_pos.le
    have hbessel_le_S : Real.besselI 0 (2 * Real.sqrt (bergmanMoment w 2)) ≤ S := by
      rw [← tsum_pow_div_factorial_sq_eq_besselI_zero h2_pos.le]
      exact hhas_bessel.summable.tsum_le_tsum
        (fun k ↦ div_le_div_of_nonneg_right (hw.bergmanMoment_two_pow_le k) (sq_nonneg _))
        hsumm_S
    have hbessel_pos : 0 < Real.besselI 0 (2 * Real.sqrt (bergmanMoment w 2)) :=
      Real.besselI_zero_left_pos _
    have hlog_le :
        bergmanMoment w 2 / (bergmanMoment w 2 + 1) ≤ Real.log S :=
      (div_add_one_le_log_besselI_zero_two_mul_sqrt h2_pos.le).trans
        (Real.log_le_log hbessel_pos hbessel_le_S)
    have h4 := bergmanMoment_four_le hw hcond
    calc
      bergmanMoment w 4 / 2
        ≤ (2 * bergmanMoment w 2 ^ 2 / (bergmanMoment w 2 + 1)) / 2 :=
          div_le_div_of_nonneg_right h4 zero_le_two
      _ = bergmanMoment w 2 * (bergmanMoment w 2 / (bergmanMoment w 2 + 1)) := by ring
      _ ≤ bergmanMoment w 2 * Real.log S :=
          mul_le_mul_of_nonneg_left hlog_le h2_pos.le
  · intro k hk ih
    have hw_weak := weakcond_of_strong_moment_cond hw hcond (m := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hw_weak
    have hk_pos : 0 < bergmanMoment w (2 * k) := hw.bergmanMoment_pos (2 * k)
    have hk1_pos : 0 < bergmanMoment w (2 * (k + 1)) := hw.bergmanMoment_pos (2 * (k + 1))
    have hstep1 :
        bergmanMoment w (2 * (k + 1 + 1)) / (((k + 1 : ℕ) : ℝ) + 1) ≤
          (bergmanMoment w (2 * (k + 1)) / bergmanMoment w (2 * k)) *
            (bergmanMoment w (2 * (k + 1)) / ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hw_weak
        (div_nonneg hk1_pos.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
      have hlhs :
          (bergmanMoment w (2 * (k + 1)) / ((k : ℝ) + 1)) *
              (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) *
                (bergmanMoment w (2 * (k + 1 + 1)) / bergmanMoment w (2 * (k + 1)))) =
            bergmanMoment w (2 * (k + 1 + 1)) / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        field_simp [hk1_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0),
          (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]
      rw [hlhs] at hmul
      linarith [show (bergmanMoment w (2 * (k + 1)) / ((k : ℝ) + 1)) *
          (bergmanMoment w (2 * (k + 1)) / bergmanMoment w (2 * k)) =
        (bergmanMoment w (2 * (k + 1)) / bergmanMoment w (2 * k)) *
          (bergmanMoment w (2 * (k + 1)) / ((k : ℝ) + 1)) by ring]
    calc
      bergmanMoment w (2 * (k + 1 + 1)) / (((k + 1 : ℕ) : ℝ) + 1)
        ≤ (bergmanMoment w (2 * (k + 1)) / bergmanMoment w (2 * k)) *
            (bergmanMoment w (2 * (k + 1)) / ((k : ℝ) + 1)) := hstep1
      _ ≤ (bergmanMoment w (2 * (k + 1)) / bergmanMoment w (2 * k)) *
            (bergmanMoment w (2 * k) * Real.log S) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hk1_pos.le hk_pos.le)
      _ = bergmanMoment w (2 * (k + 1)) * Real.log S := by
          field_simp [hk_pos.ne']

end MomentBounds

/-! ### Section 2: Bernoulli-Type Moment Inequality and Exponential Bergman Norm Contraction -/

section BernoulliMomentInequality

/-- Power series with coefficients dominated by `1 / n!` are summable everywhere on `ℝ`. -/
theorem summable_mul_pow_of_abs_le_inv_factorial {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 1 / (n.factorial : ℝ)) (q : ℝ) :
    Summable fun n : ℕ ↦ c n * q ^ n := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |c n| * |q| ^ n ≤ (1 / (n.factorial : ℝ)) * |q| ^ n :=
      mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg q) n)
    _ = |q| ^ n / (n.factorial : ℝ) := by ring

private lemma hasDerivAt_tsum_mul_pow {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 1 / (n.factorial : ℝ)) (q : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * q ^ n) q := by
  let R : ℝ := |q| + 1
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun n z ↦ c n * z ^ n
  let g' : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n + 1, z => ((n + 1 : ℕ) : ℝ) * c (n + 1) * z ^ n
  let u : ℕ → ℝ
    | 0 => 0
    | n + 1 => R ^ n / (n.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial R
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    rcases n with _ | n
    · dsimp [g, g']
      simpa using hasDerivAt_const y (c 0)
    · dsimp [g, g']
      exact ((hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))).congr_deriv
        (by simp only [Nat.add_sub_cancel]; ring)
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rcases n with _ | n
    · simp [g', u]
    · dsimp only [g', u]
      have hy_le : |y| ≤ R := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hfac :
          ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1).factorial : ℝ)) = 1 / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
        have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne, hn1_ne]
      calc
        ((n + 1 : ℕ) : ℝ) * |c (n + 1)| * |y| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1).factorial : ℝ)) * R ^ n := by
            gcongr
            exact hc (n + 1)
        _ = R ^ n / (n.factorial : ℝ) := by rw [hfac]; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have hq_mem : q ∈ Ioo (-R) R := by
    refine ⟨?_, ?_⟩ <;> dsimp [R] <;> linarith [neg_abs_le q, le_abs_self q]
  have hg0 : Summable fun n : ℕ ↦ g n 0 :=
    summable_mul_pow_of_abs_le_inv_factorial hc 0
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' h0_mem hg0 hq_mem
  have hsumm_g' : Summable fun n : ℕ ↦ g' n q :=
    Summable.of_norm_bounded hu fun n ↦ hg' n q hq_mem
  refine hd.congr_deriv ?_
  rw [hsumm_g'.tsum_eq_zero_add]
  simp [g']

/-- The Bernoulli-type moment generating series
$F(q) = \sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2} q^n$ of a radial Bergman weight `w`. -/
def bernoulliSeries (w : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) * q ^ n

/-- Definitional unfolding of `bernoulliSeries`. -/
theorem bernoulliSeries_def (w : ℝ → ℝ) (q : ℝ) :
    bernoulliSeries w q =
      ∑' n : ℕ, (bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) * q ^ n := by
  rw [bernoulliSeries]

/-- Termwise first derivative
$F'(q) = \sum_{n=0}^\infty \frac{h_{2(n+1)}}{(n!)^2 (n + 1)} q^n$ of `bernoulliSeries w`. -/
def bernoulliSeriesDeriv1 (w : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (bergmanMoment w (2 * (n + 1)) /
    ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1))) * q ^ n

/-- Definitional unfolding of `bernoulliSeriesDeriv1`. -/
theorem bernoulliSeriesDeriv1_def (w : ℝ → ℝ) (q : ℝ) :
    bernoulliSeriesDeriv1 w q =
      ∑' n : ℕ, (bergmanMoment w (2 * (n + 1)) /
        ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1))) * q ^ n := by
  rw [bernoulliSeriesDeriv1]

private def bernoulliSeriesDeriv2 (w : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (bergmanMoment w (2 * (n + 2)) /
    ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) * q ^ n

/-- Rewriting `bernoulliSeries w q` in the form `∑' n, q ^ n / (n!)^2 * h_{2n}`. -/
theorem bernoulliSeries_eq (w : ℝ → ℝ) (q : ℝ) :
    bernoulliSeries w q =
      ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) :=
  tsum_congr fun _ ↦ by ring

/-- Evaluation of `bernoulliSeries w` at `q = 1`. -/
theorem bernoulliSeries_one_eq (w : ℝ → ℝ) :
    bernoulliSeries w 1 =
      ∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) :=
  tsum_congr fun _ ↦ by ring

private lemma moment_div_le_inv_factorial {w : ℝ → ℝ} (hw : IsBergmanWeight w) {m n : ℕ}
    {d : ℝ} (hd : (n.factorial : ℝ) ≤ d) :
    |bergmanMoment w m / d| ≤ 1 / (n.factorial : ℝ) := by
  have hd_pos : 0 < d := (Nat.cast_pos.mpr (Nat.factorial_pos n)).trans_le hd
  rw [abs_of_nonneg (div_nonneg (hw.bergmanMoment_pos m).le hd_pos.le)]
  exact (div_le_div_of_nonneg_right (hw.bergmanMoment_le_one m) hd_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hd)

/-- Factorial coefficient bound `|h_{2n} / (n!)^2| ≤ 1 / n!` for any radial Bergman weight. -/
theorem coeff0_bound {w : ℝ → ℝ} (hw : IsBergmanWeight w) (n : ℕ) :
    |bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)| ≤ 1 / (n.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact moment_div_le_inv_factorial hw (by nlinarith)

private lemma coeff1_bound {w : ℝ → ℝ} (hw : IsBergmanWeight w) (n : ℕ) :
    |bergmanMoment w (2 * (n + 1)) / ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1))| ≤
      1 / (n.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact moment_div_le_inv_factorial hw (by nlinarith)

private lemma coeff2_bound {w : ℝ → ℝ} (hw : IsBergmanWeight w) (n : ℕ) :
    |bergmanMoment w (2 * (n + 2)) /
      ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))| ≤
      1 / (n.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hsq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
  have h12 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine moment_div_le_inv_factorial hw ?_
  calc
    (n.factorial : ℝ) = (n.factorial : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n.factorial : ℝ) ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        mul_le_mul hsq h12 zero_le_one (sq_nonneg _)
    _ = (n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by ring

/-- `bernoulliSeries w` is differentiable everywhere on `ℝ` with derivative
`bernoulliSeriesDeriv1 w`. -/
theorem hasDerivAt_bernoulliSeries {w : ℝ → ℝ} (hw : IsBergmanWeight w) (q : ℝ) :
    HasDerivAt (bernoulliSeries w) (bernoulliSeriesDeriv1 w q) q := by
  refine (hasDerivAt_tsum_mul_pow (coeff0_bound hw) q).congr_deriv ?_
  dsimp [bernoulliSeriesDeriv1]
  refine tsum_congr fun n ↦ ?_
  have hfac : (((n + 1).factorial : ℝ) ^ 2) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * (n.factorial : ℝ) ^ 2 := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [hfac]
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast at hn1_ne ⊢
  field_simp [hn1_ne, hnf_ne]

private lemma hasDerivAt_bernoulliSeriesDeriv1 {w : ℝ → ℝ} (hw : IsBergmanWeight w) (q : ℝ) :
    HasDerivAt (bernoulliSeriesDeriv1 w) (bernoulliSeriesDeriv2 w q) q := by
  refine (hasDerivAt_tsum_mul_pow (coeff1_bound hw) q).congr_deriv ?_
  dsimp [bernoulliSeriesDeriv2]
  refine tsum_congr fun n ↦ ?_
  have hfac : (((n + 1).factorial : ℝ) ^ 2) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * (n.factorial : ℝ) ^ 2 := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [hfac, show 2 * (n + 1 + 1) = 2 * (n + 2) by ring]
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  field_simp [hn1_ne, hn2_ne, hnf_ne]

private lemma one_le_bernoulliSeries_of_nonneg {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ bernoulliSeries w q := by
  have hsumm := summable_mul_pow_of_abs_le_inv_factorial (coeff0_bound hw) q
  have hle := hsumm.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦
    mul_nonneg (div_nonneg (hw.bergmanMoment_pos (2 * n)).le (sq_nonneg _)) (pow_nonneg hq n)
  simpa [bernoulliSeries, hw.bergmanMoment_zero] using hle

private lemma bernoulliSeriesDeriv2_mul_le_sq {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {q : ℝ} (hq : 0 ≤ q) :
    bernoulliSeriesDeriv2 w q * bernoulliSeries w q ≤ bernoulliSeriesDeriv1 w q ^ 2 := by
  let a : ℕ → ℝ := fun k ↦
    (bergmanMoment w (2 * (k + 2)) /
      ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) * q ^ k
  let b : ℕ → ℝ := fun k ↦
    (bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2)) * q ^ k
  let d : ℕ → ℝ := fun k ↦
    (bergmanMoment w (2 * (k + 1)) /
      ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1))) * q ^ k
  have ha_norm : Summable fun k : ℕ ↦ ‖a k‖ :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff2_bound hw) q).norm
  have hb_norm : Summable fun k : ℕ ↦ ‖b k‖ :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff0_bound hw) q).norm
  have hd_norm : Summable fun k : ℕ ↦ ‖d k‖ :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff1_bound hw) q).norm
  change (∑' k, a k) * (∑' k, b k) ≤ (∑' k, d k) ^ 2
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hd_norm hd_norm]
  refine (summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm).of_norm.tsum_le_tsum
    (fun n ↦ ?_)
    (summable_norm_sum_mul_range_of_summable_norm hd_norm hd_norm).of_norm
  have hconv := sum_div_factorial_sq_mul_succ_le
    (g := fun m ↦ bergmanMoment w (2 * m))
    (fun m ↦ hw.bergmanMoment_pos (2 * m))
    (fun m hm ↦ weakcond_of_strong_moment_cond hw hcond hm) n
  have hL : ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
      (∑ k ∈ Finset.range (n + 1),
        bergmanMoment w (2 * (n - k)) * bergmanMoment w (2 * (k + 2)) /
          (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
            ((k : ℝ) + 1) * ((k : ℝ) + 2))) * q ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
    dsimp [a, b]
    have hpow : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [mul_mul_mul_comm, hpow, div_mul_div_comm]
    congr 1
    ring_nf
  have hR : ∑ k ∈ Finset.range (n + 1), d k * d (n - k) =
      (∑ k ∈ Finset.range (n + 1),
        bergmanMoment w (2 * (n - k + 1)) * bergmanMoment w (2 * (k + 1)) /
          (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
            ((n - k : ℝ) + 1) * ((k : ℝ) + 1))) * q ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
    dsimp [d]
    have hpow : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [Nat.cast_sub hle, mul_mul_mul_comm, hpow, div_mul_div_comm]
    congr 1
    ring_nf
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right hconv (pow_nonneg hq n)

private lemma bernoulli_deriv_at_one_neg {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m))) :
    bernoulliSeriesDeriv1 w 1 -
      bernoulliSeries w 1 * Real.log (bernoulliSeries w 1) < 0 := by
  let S : ℝ := ∑' k : ℕ, bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2)
  have hS_eq : bernoulliSeries w 1 = S := bernoulliSeries_one_eq w
  rw [hS_eq]
  have hsumm1 : Summable fun n : ℕ ↦
      bergmanMoment w (2 * (n + 1)) / ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1)) :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff1_bound hw) 1).congr fun n ↦ by ring
  have hsumm0 : Summable fun n : ℕ ↦ bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) :=
    (summable_mul_pow_of_abs_le_inv_factorial (coeff0_bound hw) 1).congr fun n ↦ by ring
  have hd1_eq : bernoulliSeriesDeriv1 w 1 =
      ∑' n : ℕ, bergmanMoment w (2 * (n + 1)) / ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1)) :=
    tsum_congr fun _ ↦ by ring
  rw [hd1_eq]
  let term : ℕ → ℝ := fun n ↦
    (1 / ((n.factorial : ℝ) ^ 2)) *
      (bergmanMoment w (2 * (n + 1)) / ((n : ℝ) + 1) - bergmanMoment w (2 * n) * Real.log S)
  have hterm_eq : ∀ n : ℕ,
      bergmanMoment w (2 * (n + 1)) / ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1)) -
        bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) * Real.log S = term n := fun n ↦ by
    dsimp only [term]
    rw [mul_sub, one_div_mul_eq_div, div_div]
    ring
  have hsumm_term : Summable term :=
    (hsumm1.sub (hsumm0.mul_right (Real.log S))).congr hterm_eq
  have hdiff_eq :
      (∑' n : ℕ, bergmanMoment w (2 * (n + 1)) / ((n.factorial : ℝ) ^ 2 * ((n : ℝ) + 1))) -
        S * Real.log S = ∑' n : ℕ, term n := by
    dsimp [S]
    rw [← hsumm0.tsum_mul_right (Real.log S), ← hsumm1.tsum_sub (hsumm0.mul_right (Real.log S))]
    exact tsum_congr hterm_eq
  rw [hdiff_eq, ← hsumm_term.sum_add_tsum_nat_add 2]
  have htail_nonpos : ∑' k : ℕ, term (k + 2) ≤ 0 := by
    refine tsum_nonpos fun k ↦ ?_
    dsimp [term]
    have hlem := bergmanMoment_even_succ_div_le_mul_log hw hcond (n := k + 2) (by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hhead_eq : ∑ n ∈ Finset.range 2, term n =
      bergmanMoment w 2 + bergmanMoment w 4 / 2 - (1 + bergmanMoment w 2) * Real.log S := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [term]
    rw [show 2 * 0 = 0 by rfl, hw.bergmanMoment_zero]
    norm_num
    ring
  have hS_lower : 1 + bergmanMoment w 2 + bergmanMoment w 4 / 4 ≤ S := by
    have hle := hsumm0.sum_le_tsum (Finset.range 3) fun n _ ↦
      div_nonneg (hw.bergmanMoment_pos (2 * n)).le (sq_nonneg _)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hle
    simp only [mul_zero, hw.bergmanMoment_zero, Nat.factorial_zero, Nat.cast_one, one_pow,
      div_one, mul_one, Nat.factorial_one, show 2 * 2 = 4 by rfl, Nat.factorial_two,
      Nat.cast_ofNat] at hle
    linarith
  have h2_pos : 0 < bergmanMoment w 2 := hw.bergmanMoment_pos 2
  have h4_pos : 0 < bergmanMoment w 4 := hw.bergmanMoment_pos 4
  have hlog_lower : Real.log (1 + bergmanMoment w 2 + bergmanMoment w 4 / 4) ≤ Real.log S :=
    Real.log_le_log (by positivity) hS_lower
  have hhead_le : ∑ n ∈ Finset.range 2, term n ≤
      bergmanMoment w 2 + bergmanMoment w 4 / 2 -
        (1 + bergmanMoment w 2) *
          Real.log (1 + bergmanMoment w 2 + bergmanMoment w 4 / 4) := by
    rw [hhead_eq]
    have hmul := mul_le_mul_of_nonneg_left hlog_lower (by positivity : 0 ≤ 1 + bergmanMoment w 2)
    linarith
  have h4_le : bergmanMoment w 4 ≤ 2 * bergmanMoment w 2 ^ 2 / (1 + bergmanMoment w 2) := by
    simpa [add_comm] using bergmanMoment_four_le hw hcond
  have hneg := add_half_sub_one_add_mul_log_neg h2_pos h4_pos.le h4_le
  linarith

private lemma strictAntiOn_bernoulliLogDiff {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m))) :
    StrictAntiOn
      (fun q : ℝ ↦ Real.log (bernoulliSeries w q) - q * Real.log (bernoulliSeries w 1))
      (Ici (1 : ℝ)) := by
  let φ : ℝ → ℝ := fun q ↦ Real.log (bernoulliSeries w q) - q * Real.log (bernoulliSeries w 1)
  let φ' : ℝ → ℝ := fun q ↦
    bernoulliSeriesDeriv1 w q / bernoulliSeries w q - Real.log (bernoulliSeries w 1)
  have hφ_deriv : ∀ q ∈ Ici (0 : ℝ), HasDerivAt φ (φ' q) q := fun q hq ↦ by
    have hF_pos : 0 < bernoulliSeries w q :=
      lt_of_lt_of_le zero_lt_one (one_le_bernoulliSeries_of_nonneg hw (mem_Ici.mp hq))
    have hdlog := (hasDerivAt_bernoulliSeries hw q).log hF_pos.ne'
    have hdlin := (hasDerivAt_id q).mul_const (Real.log (bernoulliSeries w 1))
    exact (hdlog.sub hdlin).congr_deriv (by dsimp [φ']; ring)
  have hφ'_deriv : ∀ q ∈ Ici (0 : ℝ),
      HasDerivAt φ'
        ((bernoulliSeriesDeriv2 w q * bernoulliSeries w q - bernoulliSeriesDeriv1 w q ^ 2) /
          bernoulliSeries w q ^ 2) q := fun q hq ↦ by
    have hF_pos : 0 < bernoulliSeries w q :=
      lt_of_lt_of_le zero_lt_one (one_le_bernoulliSeries_of_nonneg hw (mem_Ici.mp hq))
    have hquot := (hasDerivAt_bernoulliSeriesDeriv1 hw q).div
      (hasDerivAt_bernoulliSeries hw q) hF_pos.ne'
    exact (hquot.sub_const (Real.log (bernoulliSeries w 1))).congr_deriv (by ring)
  have hφ'_anti : AntitoneOn φ' (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun q hq ↦ (hφ'_deriv q hq).continuousAt.continuousWithinAt)
      (fun q hq ↦ (hφ'_deriv q (interior_subset hq)).differentiableAt.differentiableWithinAt)
      fun q hq ↦ ?_
    rw [interior_Ici, mem_Ioi] at hq
    rw [(hφ'_deriv q hq.le).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (bernoulliSeriesDeriv2_mul_le_sq hw hcond hq.le)) (sq_nonneg _)
  have hφ'1_neg : φ' 1 < 0 := by
    dsimp [φ']
    have hF1_pos : 0 < bernoulliSeries w 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_bernoulliSeries_of_nonneg hw zero_le_one)
    have hnum_neg := bernoulli_deriv_at_one_neg hw hcond
    have hrw : bernoulliSeriesDeriv1 w 1 / bernoulliSeries w 1 - Real.log (bernoulliSeries w 1) =
        (bernoulliSeriesDeriv1 w 1 - bernoulliSeries w 1 * Real.log (bernoulliSeries w 1)) /
          bernoulliSeries w 1 := by
      field_simp [hF1_pos.ne']
    rw [hrw]
    exact div_neg_of_neg_of_pos hnum_neg hF1_pos
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun q hq ↦ (hφ_deriv q (zero_le_one.trans (mem_Ici.mp hq))).continuousAt.continuousWithinAt)
    fun q hq ↦ ?_
  rw [interior_Ici, mem_Ioi] at hq
  rw [(hφ_deriv q (zero_le_one.trans hq.le)).deriv]
  exact (hφ'_anti (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hq.le)) hq.le).trans_lt
    hφ'1_neg

/-- **Strict Bernoulli-type moment inequality**: for a radial Bergman weight `w` satisfying the
strong three-term moment recurrence and every exponent `1 < q`,
$\sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n} <
  \left(\sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2}\right)^q$. -/
theorem bernoulli_bergman_moment_lt_of_one_lt {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {q : ℝ} (hq : 1 < q) :
    ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) <
      (∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) ^ q := by
  rw [← bernoulliSeries_eq, ← bernoulliSeries_one_eq]
  have hlt := strictAntiOn_bernoulliLogDiff hw hcond (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq.le) hq
  simp only [one_mul, sub_self] at hlt
  have hFq_pos : 0 < bernoulliSeries w q :=
    lt_of_lt_of_le zero_lt_one (one_le_bernoulliSeries_of_nonneg hw (zero_le_one.trans hq.le))
  have hF1_pos : 0 < bernoulliSeries w 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_bernoulliSeries_of_nonneg hw zero_le_one)
  have hlog_lt : Real.log (bernoulliSeries w q) < Real.log (bernoulliSeries w 1 ^ q) := by
    rw [Real.log_rpow hF1_pos]; linarith
  exact (Real.log_lt_log_iff hFq_pos (Real.rpow_pos_of_pos hF1_pos q)).mp hlog_lt

/-- **Bernoulli-type moment inequality**: for a radial Bergman weight `w` satisfying the strong
three-term moment recurrence and every exponent `1 ≤ q`,
$\sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n} \le
  \left(\sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2}\right)^q$. -/
theorem bernoulli_bergman_moment_inequality {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {q : ℝ} (hq : 1 ≤ q) :
    ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) ≤
      (∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simp [div_eq_mul_inv, mul_comm]
  · exact (bernoulli_bergman_moment_lt_of_one_lt hw hcond hq).le

/-- **Exponential Weissler-type Bergman-norm contraction**: if a radial Bergman weight `w`
satisfies the strong three-term moment recurrence, then for every `1 ≤ q`,
$\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)} \le \|\exp\|_{A^2(w)}$. -/
theorem weightedBergmanNorm_radialDilation_exp_le {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) / (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {q : ℝ} (hq : 1 ≤ q) :
    weightedBergmanNorm (2 * q) w (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
      weightedBergmanNorm 2 w Complex.exp := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h2q_pos : 0 < 2 * q := by positivity
  rw [← Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _ _ _)
    (weightedBergmanNorm_nonneg _ _ _) h2q_pos,
    hw.weightedBergmanNorm_radialDilation_exp_rpow hq_pos,
    Real.rpow_mul (weightedBergmanNorm_nonneg _ _ _), Real.rpow_two,
    hw.weightedBergmanNorm_exp_two_sq]
  exact bernoulli_bergman_moment_inequality hw hcond hq

/-- Bernoulli-type moment inequality instantiated on classical Bergman weights
`classicalBergmanWeight α` (`1 < α`, `1 ≤ q`). -/
theorem bernoulli_bergman_moment_classicalBergmanWeight {α : ℝ} (hα : 1 < α)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) *
        bergmanMoment (classicalBergmanWeight α) (2 * n) ≤
      (∑' n : ℕ,
        bergmanMoment (classicalBergmanWeight α) (2 * n) / ((n.factorial : ℝ) ^ 2)) ^ q :=
  bernoulli_bergman_moment_inequality (isBergmanWeight_classicalBergmanWeight hα)
    (fun _ hm ↦ (classicalBergmanWeight_moment_identity hα hm).le) hq

/-- Exponential Weissler-type Bergman-norm contraction instantiated on classical Bergman weights
`classicalBergmanWeight α` (`1 < α`, `1 ≤ q`). -/
theorem weightedBergmanNorm_radialDilation_exp_classicalBergmanWeight_le
    {α : ℝ} (hα : 1 < α) {q : ℝ} (hq : 1 ≤ q) :
    weightedBergmanNorm (2 * q) (classicalBergmanWeight α)
        (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
      weightedBergmanNorm 2 (classicalBergmanWeight α) Complex.exp :=
  weightedBergmanNorm_radialDilation_exp_le (isBergmanWeight_classicalBergmanWeight hα)
    (fun _ hm ↦ (classicalBergmanWeight_moment_identity hα hm).le) hq

/-- Bernoulli-type moment inequality instantiated on power Bergman weights
`powerBergmanWeight m` (`0 ≤ m`, `1 ≤ q`). -/
theorem bernoulli_bergman_moment_powerBergmanWeight {m : ℝ} (hm : 0 ≤ m)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) *
        bergmanMoment (powerBergmanWeight m) (2 * n) ≤
      (∑' n : ℕ,
        bergmanMoment (powerBergmanWeight m) (2 * n) / ((n.factorial : ℝ) ^ 2)) ^ q :=
  bernoulli_bergman_moment_inequality (isBergmanWeight_powerBergmanWeight hm)
    (fun _ hk ↦ powerBergmanWeight_moment_cond hm hk) hq

/-- Exponential Weissler-type Bergman-norm contraction instantiated on power Bergman weights
`powerBergmanWeight m` (`0 ≤ m`, `1 ≤ q`). -/
theorem weightedBergmanNorm_radialDilation_exp_powerBergmanWeight_le
    {m : ℝ} (hm : 0 ≤ m) {q : ℝ} (hq : 1 ≤ q) :
    weightedBergmanNorm (2 * q) (powerBergmanWeight m)
        (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
      weightedBergmanNorm 2 (powerBergmanWeight m) Complex.exp :=
  weightedBergmanNorm_radialDilation_exp_le (isBergmanWeight_powerBergmanWeight hm)
    (fun _ hk ↦ powerBergmanWeight_moment_cond hm hk) hq

/-- Joint non-vacuity witness for Lemma 3.2 (`bergmanMoment_even_succ_div_le_mul_log`) and
Theorem 1.2 (`bernoulli_bergman_moment_lt_of_one_lt`, `bernoulli_bergman_moment_inequality`, and
`weightedBergmanNorm_radialDilation_exp_le`): the power weight `w = powerBergmanWeight 1` and
exponent `q = 3 / 2` jointly satisfy `IsSummableBergmanWeight w`, `IsBergmanWeight w`, the
strong three-term moment recurrence, the logarithmic moment inequality for all `n ≥ 1`, the strict
Bernoulli moment inequality, and the exponential Bergman-norm contraction. -/
theorem theorem_1_2_nonvacuous :
    let w : ℝ → ℝ := powerBergmanWeight 1
    let q : ℝ := 3 / 2
    IsSummableBergmanWeight w ∧
      IsBergmanWeight w ∧
      (∀ m ≥ 1,
        bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
          bergmanMoment w (2 * (m + 1)) /
              (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
            (m : ℝ) / ((m : ℝ) + 1) *
              (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m))) ∧
      (∀ n ≥ 1,
        bergmanMoment w (2 * (n + 1)) / ((n : ℝ) + 1) ≤
          bergmanMoment w (2 * n) *
            Real.log (∑' k : ℕ, bergmanMoment w (2 * k) / ((k.factorial : ℝ) ^ 2))) ∧
      (∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) <
        (∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2)) ^ q) ∧
      (weightedBergmanNorm (2 * q) w (radialDilation (1 / Real.sqrt q) Complex.exp) ≤
        weightedBergmanNorm 2 w Complex.exp) := by
  intro w q
  have hw_sum : IsSummableBergmanWeight w :=
    isSummableBergmanWeight_powerBergmanWeight zero_le_one
  have hw : IsBergmanWeight w := hw_sum.isBergmanWeight
  have hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        bergmanMoment w (2 * (m + 1)) /
            (((m : ℝ) + 1) * bergmanMoment w (2 * (m - 1))) +
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)) :=
    fun _ hm ↦ powerBergmanWeight_moment_cond zero_le_one hm
  exact ⟨hw_sum, hw, hcond,
    fun _ hn ↦ bergmanMoment_even_succ_div_le_mul_log hw hcond hn,
    bernoulli_bergman_moment_lt_of_one_lt hw hcond (by norm_num : (1 : ℝ) < q),
    weightedBergmanNorm_radialDilation_exp_le hw hcond (by norm_num : (1 : ℝ) ≤ q)⟩

end BernoulliMomentInequality

end Papers.arxiv_2302_05522

end
