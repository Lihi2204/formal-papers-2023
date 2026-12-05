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
# Even-Exponent Weissler Inequalities on Weighted Bergman Spaces

Proves the sharp even-exponent Weissler-type hypercontractive inequality between the radial
weighted Bergman spaces $A^2(w)$ and $A^{2n}(w)$ ($n \ge 1$) on the unit disc under the two-step
moment ratio condition
$$\frac{h_{2m}}{h_{2(m - 1)}} \ge \frac{m}{m + 1} \frac{h_{2(m + 1)}}{h_{2m}} \qquad (m \ge 1),$$
establishes sharpness of the dilation radius $r = 1 / \sqrt{n}$ via the linear test family
$f_\varepsilon(z) = 1 + \varepsilon z$, and instantiates the characterization on the classical
weights $w_\alpha(r) = 2(\alpha - 1)(1 - r^2)^{\alpha - 2}$ ($\alpha > 1$) and the power weights
$w(\rho) = (m + 2)\rho^m$ ($m \ge 0$).

## Main declarations

* `Papers.arxiv_2302_05522.weissler_bergman_even_le`,
  `Papers.arxiv_2302_05522.weissler_bergman_even_circleAverage_bound`:
  sufficiency of $0 \le r \le 1 / \sqrt{n}$ for contractivity
  $\|f_r\|_{A^{2n}(w)} \le \|f\|_{A^2(w)}$ and the explicit polar circle-average inequality at
  $r = 1 / \sqrt{n}$.
* `Papers.arxiv_2302_05522.mul_sq_le_one_of_weightedBergmanNorm_radialDilation_le`:
  necessity $n r^2 \le 1$ of the contractive dilation radius for any normalized radial Bergman
  weight $w$.
* `Papers.arxiv_2302_05522.weissler_bergman_even_iff`,
  `Papers.arxiv_2302_05522.weissler_bergman_even_eLpNorm_iff`,
  `Papers.arxiv_2302_05522.weissler_bergman_even_pos_iff`:
  necessary and sufficient characterization $r \le 1 / \sqrt{n} \le 1$ for
  $\|f_r\|_{A^{2n}(w)} \le \|f\|_{A^2(w)}$ across all $f \in A^2(w)$, in norm and `eLpNorm` forms.
* `Papers.arxiv_2302_05522.weissler_classicalBergmanWeight_even_iff`,
  `Papers.arxiv_2302_05522.weissler_powerBergmanWeight_even_iff`:
  specializations to classical Bergman weights $w_\alpha$ ($\alpha > 1$) and power weights
  $(m + 2)\rho^m$ ($m \ge 0$).
* `Papers.arxiv_2302_05522.theorem_1_1_nonvacuous`:
  unconditional joint-hypothesis non-vacuity witness for Theorem 1.1 on
  `classicalBergmanWeight 2`, $n = 2$, $r = 1 / \sqrt{2}$, and $f(z) = 1 + z$.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 1:
    `Papers.arxiv_2302_05522.weissler_bergman_even_iff`,
    `Papers.arxiv_2302_05522.weissler_bergman_even_eLpNorm_iff`,
    `Papers.arxiv_2302_05522.weissler_bergman_even_pos_iff`,
    `Papers.arxiv_2302_05522.weissler_classicalBergmanWeight_even_iff`,
    `Papers.arxiv_2302_05522.theorem_1_1_nonvacuous`.
  - Section 2:
    `Papers.arxiv_2302_05522.weissler_bergman_even_le`,
    `Papers.arxiv_2302_05522.weissler_bergman_even_circleAverage_bound`,
    `Papers.arxiv_2302_05522.mul_sq_le_one_of_weightedBergmanNorm_radialDilation_le`,
    `Papers.arxiv_2302_05522.weissler_classicalBergmanWeight_even_iff`.
  - Section 4 (power weights $(m + 2)\rho^m$):
    `Papers.arxiv_2302_05522.weissler_powerBergmanWeight_even_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05522

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Auxiliary $A^{2n}(w)$ Power Identities and Cauchy Products -/

section Helpers

private lemma eLpNorm_even_eq_rpow {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    eLpNorm f (ENNReal.ofReal (2 * (n : ℝ))) (radialBergmanMeasure w) =
      eLpNorm (fun z ↦ f z ^ n) (ENNReal.ofReal 2) (radialBergmanMeasure w) ^
        (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have haesm1 : AEStronglyMeasurable f (radialBergmanMeasure w) :=
    aestronglyMeasurable_radialBergmanMeasure_of_continuousOn hf_diff.continuousOn
  have haesm2 : AEStronglyMeasurable (fun z ↦ f z ^ n) (radialBergmanMeasure w) :=
    aestronglyMeasurable_radialBergmanMeasure_of_continuousOn (hf_diff.pow n).continuousOn
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr h2n_pos).ne' ENNReal.ofReal_ne_top haesm1,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top haesm2,
    ENNReal.toReal_ofReal h2n_pos.le, ENNReal.toReal_ofReal zero_le_two,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (1 / (n : ℝ)) = 1 / (2 * (n : ℝ)) by ring]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (n : ℝ) 2]

private lemma weightedBergmanNorm_even_eq_rpow {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    weightedBergmanNorm (2 * (n : ℝ)) w f =
      weightedBergmanNorm 2 w (fun z ↦ f z ^ n) ^ (1 / (n : ℝ)) := by
  rw [weightedBergmanNorm_def, weightedBergmanNorm_def, eLpNorm_even_eq_rpow hf_diff hn,
    ENNReal.toReal_rpow]

private lemma weightedBergmanNorm_even_pow {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    weightedBergmanNorm (2 * (n : ℝ)) w f ^ n =
      weightedBergmanNorm 2 w (fun z ↦ f z ^ n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [weightedBergmanNorm_even_eq_rpow hf_diff hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (weightedBergmanNorm_nonneg _ _ _), one_div_mul_cancel hn_ne,
    Real.rpow_one]

private lemma weightedBergmanNorm_even_pow_two_mul {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    weightedBergmanNorm (2 * (n : ℝ)) w f ^ (2 * n) =
      weightedBergmanNorm 2 w (fun z ↦ f z ^ n) ^ 2 := by
  rw [mul_comm 2 n, pow_mul, weightedBergmanNorm_even_pow hf_diff hn]

private lemma memWeightedBergman_even_of_pow {w : ℝ → ℝ} {f : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hpow : MemWeightedBergman 2 w (fun z ↦ f z ^ n)) :
    MemWeightedBergman (2 * (n : ℝ)) w f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [memWeightedBergman_iff, memLp_iff]
  refine ⟨by positivity, hf_diff, ?_⟩
  rw [eLpNorm_even_eq_rpow hf_diff hn]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hpow.memLp.eLpNorm_lt_top.ne

private lemma sum_prod_antidiagonalTuple_succ (c : ℕ → ℝ) (n k : ℕ) :
    ∑ j ∈ Finset.Nat.antidiagonalTuple (n + 1) k, ∏ i, c (j i) =
      ∑ m ∈ Finset.range (k + 1),
        c m * ∑ j ∈ Finset.Nat.antidiagonalTuple n (k - m), ∏ i, c (j i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (Finset.range (k + 1))
    (fun m ↦ Finset.Nat.antidiagonalTuple n (k - m)) (fun m t ↦ c m * ∏ i, c (t i))]
  refine Finset.sum_bij' (fun j _ ↦ ⟨j 0, Fin.tail j⟩) (fun x _ ↦ Fin.cons x.1 x.2)
    (fun j hj ↦ ?_) (fun x hx ↦ ?_) (fun j _ ↦ Fin.cons_self_tail j)
    (fun x _ ↦ by rcases x with ⟨m, t⟩; ext <;> simp) (fun _ _ ↦ Fin.prod_univ_succ _)
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hj
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range_succ_iff.mpr (by dsimp; omega),
      Finset.Nat.mem_antidiagonalTuple.mpr (by dsimp [Fin.tail]; omega)⟩
  · rcases Finset.mem_sigma.mp hx with ⟨hm, ht⟩
    rw [Finset.mem_range_succ_iff] at hm
    rw [Finset.Nat.mem_antidiagonalTuple] at ht ⊢
    rw [Fin.sum_cons, ht]; omega

private lemma hasSum_sum_prod_antidiagonalTuple {c : ℕ → ℝ} (hc_nn : ∀ m, 0 ≤ c m)
    (hc_sum : Summable c) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, c (j i))
      ((∑' m : ℕ, c m) ^ n) := by
  have hc_norm : Summable (fun m ↦ ‖c m‖) :=
    hc_sum.congr fun m ↦ (Real.norm_of_nonneg (hc_nn m)).symm
  induction n with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun k ↦ ?_
    rcases k with _ | k <;> simp
  | succ n ih =>
    have hB_nn : ∀ k, 0 ≤ ∑ j ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, c (j i) :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hc_nn _
    have hB_norm : Summable (fun k ↦ ‖∑ j ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, c (j i)‖) :=
      ih.summable.congr fun k ↦ (Real.norm_of_nonneg (hB_nn k)).symm
    have hmul := hasSum_sum_range_mul_of_summable_norm hc_norm hB_norm
    rw [ih.tsum_eq, ← pow_succ'] at hmul
    exact hmul.congr_fun (sum_prod_antidiagonalTuple_succ c n)

end Helpers

/-! ### Section 2: Sufficiency and Polar Circle-Average Form -/

section Sufficiency

private lemma diskTaylorCoeff_radialDilation_pow_bound {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt (n : ℝ))
    {f : ℂ → ℂ} (hdil_diff : DifferentiableOn ℂ (radialDilation r f) (ball (0 : ℂ) 1))
    (k : ℕ) :
    ‖diskTaylorCoeff (fun z ↦ radialDilation r f z ^ n) k‖ ^ 2 * bergmanMoment w (2 * k) ≤
      ∑ j ∈ Finset.Nat.antidiagonalTuple n k,
        ∏ i, (‖diskTaylorCoeff f (j i)‖ ^ 2 * bergmanMoment w (2 * j i)) := by
  let s := Finset.Nat.antidiagonalTuple n k
  let a : ℕ → ℝ := fun m ↦ ‖diskTaylorCoeff f m‖
  let H : ℕ → ℝ := fun m ↦ bergmanMoment w (2 * m)
  have hH0 : H 0 = 1 := by simpa [H] using hw.bergmanMoment_zero
  have hH_pos : ∀ m, 0 < H m := fun m ↦ hw.bergmanMoment_pos (2 * m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htc : diskTaylorCoeff (fun z ↦ radialDilation r f z ^ n) k =
      (r : ℂ) ^ k * ∑ j ∈ s, ∏ i, diskTaylorCoeff f (j i) := by
    rw [diskTaylorCoeff_pow hdil_diff n k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [diskTaylorCoeff_radialDilation]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.mp hj]
  have hnorm_le : ‖diskTaylorCoeff (fun z ↦ radialDilation r f z ^ n) k‖ ^ 2 ≤
      r ^ (2 * k) * (∑ j ∈ s, ∏ i, a (j i)) ^ 2 := by
    rw [htc, norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm k 2]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pow_nonneg hr0 _)
    exact (norm_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq (norm_prod _ _))
  have hcs : (∑ j ∈ s, ∏ i, a (j i)) ^ 2 ≤
      (∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i))) * (∑ j ∈ s, (∏ i, H (j i))⁻¹) := by
    let u : (Fin n → ℕ) → ℝ := fun j ↦ (∏ i, a (j i)) * Real.sqrt (∏ i, H (j i))
    let v : (Fin n → ℕ) → ℝ := fun j ↦ (Real.sqrt (∏ i, H (j i)))⁻¹
    have huv : ∀ j ∈ s, ∏ i, a (j i) = u j * v j := fun j _ ↦ by
      dsimp only [u, v]
      have hp : 0 < ∏ i, H (j i) := Finset.prod_pos fun i _ ↦ hH_pos (j i)
      rw [mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hp).ne']
    have hu_sq : ∀ j ∈ s, u j ^ 2 = ∏ i, (a (j i) ^ 2 * H (j i)) := fun j _ ↦ by
      dsimp only [u]
      have hp : 0 ≤ ∏ i, H (j i) := Finset.prod_nonneg fun i _ ↦ (hH_pos (j i)).le
      rw [mul_pow, Real.sq_sqrt hp, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hv_sq : ∀ j ∈ s, v j ^ 2 = (∏ i, H (j i))⁻¹ := fun j _ ↦ by
      dsimp only [v]
      have hp : 0 ≤ ∏ i, H (j i) := Finset.prod_nonneg fun i _ ↦ (hH_pos (j i)).le
      rw [inv_pow, Real.sq_sqrt hp]
    calc
      (∑ j ∈ s, ∏ i, a (j i)) ^ 2 = (∑ j ∈ s, u j * v j) ^ 2 := by
        rw [Finset.sum_congr rfl huv]
      _ ≤ (∑ j ∈ s, u j ^ 2) * (∑ j ∈ s, v j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s u v
      _ = (∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i))) * (∑ j ∈ s, (∏ i, H (j i))⁻¹) := by
        rw [Finset.sum_congr rfl hu_sq, Finset.sum_congr rfl hv_sq]
  have hmult : ∑ j ∈ s, (∏ i, H (j i))⁻¹ ≤ (n : ℝ) ^ k / H k :=
    sum_inv_prod_antidiagonalTuple_le (g := H) hH0 hH_pos hcond n k
  have hr_pow : r ^ (2 * k) * (n : ℝ) ^ k ≤ 1 := by
    have hr_sq : r ^ 2 ≤ (n : ℝ)⁻¹ := by
      calc
        r ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
        _ = (n : ℝ)⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
    calc
      r ^ (2 * k) * (n : ℝ) ^ k = (r ^ 2) ^ k * (n : ℝ) ^ k := by rw [pow_mul]
      _ ≤ ((n : ℝ)⁻¹) ^ k * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) hr_sq k) (by positivity)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hn_pos.ne')]
  have hsum_nn : 0 ≤ ∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (hH_pos _).le
  calc
    ‖diskTaylorCoeff (fun z ↦ radialDilation r f z ^ n) k‖ ^ 2 * H k
      ≤ r ^ (2 * k) * (∑ j ∈ s, ∏ i, a (j i)) ^ 2 * H k :=
        mul_le_mul_of_nonneg_right hnorm_le (hH_pos k).le
    _ ≤ r ^ (2 * k) *
          ((∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i))) * ((n : ℝ) ^ k / H k)) * H k := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hmult hsum_nn))
            (pow_nonneg hr0 _)) (hH_pos k).le
    _ = (r ^ (2 * k) * (n : ℝ) ^ k) * ∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i)) := by
        have hHk_ne : H k ≠ 0 := (hH_pos k).ne'
        field_simp [hHk_ne]
    _ ≤ 1 * ∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i)) :=
        mul_le_mul_of_nonneg_right hr_pow hsum_nn
    _ = ∑ j ∈ s, ∏ i, (a (j i) ^ 2 * H (j i)) := one_mul _

/-- **Even-exponent Weissler sufficiency**: for a radial Bergman weight $w$ whose even moments
satisfy $h_{2m} / h_{2(m - 1)} \ge \frac{m}{m + 1} (h_{2(m + 1)} / h_{2m})$ for all $m \ge 1$,
every $n \ge 1$, $0 \le r \le 1 / \sqrt{n}$, and $f \in A^2(w)$ satisfy $f_r \in A^{2n}(w)$ and
$\|f_r\|_{A^{2n}(w)} \le \|f\|_{A^2(w)}$. -/
theorem weissler_bergman_even_le {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt (n : ℝ))
    {f : ℂ → ℂ} (hf : MemWeightedBergman 2 w f) :
    MemWeightedBergman (2 * (n : ℝ)) w (radialDilation r f) ∧
      weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ≤ weightedBergmanNorm 2 w f := by
  have h1_le_sqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hr1 : r ≤ 1 := hr.trans (div_le_one_of_le₀ h1_le_sqrt (Real.sqrt_nonneg _))
  have hdil_diff : DifferentiableOn ℂ (radialDilation r f) (ball (0 : ℂ) 1) :=
    differentiableOn_radialDilation hr0 hr1 hf.differentiableOn
  let g : ℂ → ℂ := fun z ↦ radialDilation r f z ^ n
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hdil_diff.pow n
  let c : ℕ → ℝ := fun m ↦ ‖diskTaylorCoeff f m‖ ^ 2 * bergmanMoment w (2 * m)
  have hc_nn : ∀ m, 0 ≤ c m :=
    fun m ↦ mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * m)).le
  have hc_sum : Summable c := (hw.memWeightedBergman_two_iff_summable hf.differentiableOn).mp hf
  have hB_hasSum := hasSum_sum_prod_antidiagonalTuple hc_nn hc_sum n
  have hg_term_nn : ∀ k, 0 ≤ ‖diskTaylorCoeff g k‖ ^ 2 * bergmanMoment w (2 * k) :=
    fun k ↦ mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * k)).le
  have hg_term_le : ∀ k,
      ‖diskTaylorCoeff g k‖ ^ 2 * bergmanMoment w (2 * k) ≤
        ∑ j ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, c (j i) :=
    diskTaylorCoeff_radialDilation_pow_bound hw hcond hn hr0 hr hdil_diff
  have hg_sum : Summable (fun k ↦ ‖diskTaylorCoeff g k‖ ^ 2 * bergmanMoment w (2 * k)) :=
    Summable.of_nonneg_of_le hg_term_nn hg_term_le hB_hasSum.summable
  have hg_mem : MemWeightedBergman 2 w g :=
    (hw.memWeightedBergman_two_iff_summable hg_diff).mpr hg_sum
  have hdil_mem : MemWeightedBergman (2 * (n : ℝ)) w (radialDilation r f) :=
    memWeightedBergman_even_of_pow hn hdil_diff hg_mem
  refine ⟨hdil_mem, ?_⟩
  have hsq_le : weightedBergmanNorm 2 w g ^ 2 ≤ (weightedBergmanNorm 2 w f ^ 2) ^ n := by
    rw [hw.weightedBergmanNorm_two_sq_eq_tsum hg_mem,
      hw.weightedBergmanNorm_two_sq_eq_tsum hf, ← hB_hasSum.tsum_eq]
    exact hg_sum.tsum_le_tsum hg_term_le hB_hasSum.summable
  have hpow2n :
      weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ^ (2 * n) ≤
        weightedBergmanNorm 2 w f ^ (2 * n) := by
    rw [weightedBergmanNorm_even_pow_two_mul hdil_diff hn,
      show weightedBergmanNorm 2 w f ^ (2 * n) = (weightedBergmanNorm 2 w f ^ 2) ^ n by
        rw [pow_mul]]
    exact hsq_le
  exact le_of_pow_le_pow_left₀ (by omega : 2 * n ≠ 0) (weightedBergmanNorm_nonneg _ _ _) hpow2n

/-- **Polar circle-average Weissler inequality**: under the two-step moment ratio condition on a
radial Bergman weight $w$, every $n \ge 1$ and $f \in A^2(w)$ satisfy the polar circle-average
bound at dilation radius $r = 1 / \sqrt{n}$. -/
theorem weissler_bergman_even_circleAverage_bound {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (hf : MemWeightedBergman 2 w f) :
    ∫ ρ in Ioo (0 : ℝ) 1,
        ρ * w ρ * Real.circleAverage (fun z ↦ ‖f (z / Real.sqrt (n : ℝ)) ^ n‖ ^ 2) 0 ρ ≤
      (∫ ρ in Ioo (0 : ℝ) 1, ρ * w ρ * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ) ^ n := by
  let r : ℝ := 1 / Real.sqrt (n : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have h1_le_sqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hr1 : r ≤ 1 := div_le_one_of_le₀ h1_le_sqrt (Real.sqrt_nonneg _)
  have hdil_le := (weissler_bergman_even_le hw hcond hn hr0 le_rfl hf).2
  let g : ℂ → ℂ := fun z ↦ f (z / Real.sqrt (n : ℝ)) ^ n
  have hg_eq : g = fun z ↦ radialDilation r f z ^ n := by
    ext z
    dsimp only [g, r]
    rw [radialDilation_apply, ofReal_div, ofReal_one, one_div_mul_eq_div]
  have hdil_diff : DifferentiableOn ℂ (radialDilation r f) (ball (0 : ℂ) 1) :=
    differentiableOn_radialDilation hr0 hr1 hf.differentiableOn
  let c : ℕ → ℝ := fun m ↦ ‖diskTaylorCoeff f m‖ ^ 2 * bergmanMoment w (2 * m)
  have hc_nn : ∀ m, 0 ≤ c m :=
    fun m ↦ mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * m)).le
  have hc_sum : Summable c := (hw.memWeightedBergman_two_iff_summable hf.differentiableOn).mp hf
  have hB_hasSum := hasSum_sum_prod_antidiagonalTuple hc_nn hc_sum n
  have hg_sum : Summable
      (fun k ↦ ‖diskTaylorCoeff (fun z ↦ radialDilation r f z ^ n) k‖ ^ 2 *
        bergmanMoment w (2 * k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * k)).le)
      (diskTaylorCoeff_radialDilation_pow_bound hw hcond hn hr0 le_rfl hdil_diff)
      hB_hasSum.summable
  have hg_mem : MemWeightedBergman 2 w g := by
    rw [hg_eq]
    exact (hw.memWeightedBergman_two_iff_summable (hdil_diff.pow n)).mpr hg_sum
  have hlhs : weightedBergmanNorm 2 w g ^ 2 =
      ∫ ρ in Ioo (0 : ℝ) 1,
        ρ * w ρ * Real.circleAverage (fun z ↦ ‖f (z / Real.sqrt (n : ℝ)) ^ n‖ ^ 2) 0 ρ := by
    simpa only [Real.rpow_two] using hg_mem.weightedBergmanNorm_rpow_eq_circleAverage hw
  have hrhs : weightedBergmanNorm 2 w f ^ 2 =
      ∫ ρ in Ioo (0 : ℝ) 1, ρ * w ρ * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ := by
    simpa only [Real.rpow_two] using hf.weightedBergmanNorm_rpow_eq_circleAverage hw
  rw [← hlhs, ← hrhs, hg_eq, ← weightedBergmanNorm_even_pow_two_mul hdil_diff hn, ← pow_mul]
  exact pow_le_pow_left₀ (weightedBergmanNorm_nonneg _ _ _) hdil_le (2 * n)

end Sufficiency

/-! ### Section 3: Sharpness and Necessity via $f_\varepsilon(z) = 1 + \varepsilon z$ -/

section Necessity

private lemma iteratedDeriv_one_add_mul_pow (c : ℂ) :
    ∀ (k m : ℕ),
      iteratedDeriv k (fun z : ℂ ↦ (1 + c * z) ^ m) 0 = (m.descFactorial k : ℂ) * c ^ k
  | 0, m => by simp
  | k + 1, 0 => by
    rw [iteratedDeriv_succ']
    simp
  | k + 1, m + 1 => by
    have hd : deriv (fun z : ℂ ↦ (1 + c * z) ^ (m + 1)) =
        fun z ↦ (((m + 1 : ℕ) : ℂ) * c) * (1 + c * z) ^ m := by
      ext z
      exact (((((hasDerivAt_id' z).const_mul c).const_add 1).fun_pow (m + 1)).congr_deriv
        (by simp; ring)).deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
      iteratedDeriv_one_add_mul_pow c k m, Nat.succ_descFactorial_succ, pow_succ]
    push_cast
    ring

private lemma diskTaylorCoeff_one_add_mul_pow (c : ℂ) (m k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ (1 + c * z) ^ m) k = (m.choose k : ℂ) * c ^ k := by
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [diskTaylorCoeff_def, iteratedDeriv_one_add_mul_pow,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [hk_ne]

private lemma weightedBergmanNorm_one_add_mul_pow_two_sq {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (t : ℝ) (m : ℕ) :
    weightedBergmanNorm 2 w (fun z : ℂ ↦ (1 + (t : ℂ) * z) ^ m) ^ 2 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) ^ 2 * t ^ (2 * j) * bergmanMoment w (2 * j) := by
  have hent : Differentiable ℂ (fun z : ℂ ↦ (1 + (t : ℂ) * z) ^ m) :=
    ((differentiable_const (1 : ℂ)).add
      ((differentiable_const (t : ℂ)).mul differentiable_id)).pow m
  have hmem : MemWeightedBergman 2 w (fun z : ℂ ↦ (1 + (t : ℂ) * z) ^ m) :=
    hw.memWeightedBergman_of_continuousOn_closedBall two_pos
      hent.differentiableOn hent.continuous.continuousOn
  rw [hw.weightedBergmanNorm_two_sq_eq_tsum hmem,
    tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diskTaylorCoeff_one_add_mul_pow, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, sq_abs,
      ← pow_mul]
  · rw [Finset.mem_range, not_lt] at hk
    rw [diskTaylorCoeff_one_add_mul_pow, Nat.choose_eq_zero_of_lt hk]
    simp

/-- **Sharpness of the Weissler dilation radius**: if $\|f_r\|_{A^{2n}(w)} \le \|f\|_{A^2(w)}$ holds
for all $f \in A^2(w)$ for a radial Bergman weight $w$ and an integer $n \ge 1$, then
$n r^2 \le 1$. -/
theorem mul_sq_le_one_of_weightedBergmanNorm_radialDilation_le {w : ℝ → ℝ}
    (hw : IsBergmanWeight w) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (h : ∀ f : ℂ → ℂ, MemWeightedBergman 2 w f →
      weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ≤ weightedBergmanNorm 2 w f) :
    (n : ℝ) * r ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm2_pos : 0 < bergmanMoment w 2 := hw.bergmanMoment_pos 2
  have hbound : ∀ t ∈ Ioi (0 : ℝ), (n : ℝ) ^ 2 * r ^ 2 ≤ t⁻¹ * ((1 + t) ^ n - 1) := by
    intro t ht
    rw [mem_Ioi] at ht
    let ε : ℝ := Real.sqrt (t / bergmanMoment w 2)
    have hε_sq : ε ^ 2 * bergmanMoment w 2 = t := by
      dsimp only [ε]
      rw [Real.sq_sqrt (div_nonneg ht.le hm2_pos.le), div_mul_cancel₀ _ hm2_pos.ne']
    let f_ε : ℂ → ℂ := fun z ↦ 1 + (ε : ℂ) * z
    have hf_ent : Differentiable ℂ f_ε :=
      (differentiable_const (1 : ℂ)).add ((differentiable_const (ε : ℂ)).mul differentiable_id)
    have hdil_ent : Differentiable ℂ (radialDilation r f_ε) := by
      rw [radialDilation_def]
      exact hf_ent.comp ((differentiable_const (r : ℂ)).mul differentiable_id)
    have hf_mem : MemWeightedBergman 2 w f_ε :=
      hw.memWeightedBergman_of_continuousOn_closedBall two_pos
        hf_ent.differentiableOn hf_ent.continuous.continuousOn
    have hpow_le :
        weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f_ε) ^ (2 * n) ≤
          weightedBergmanNorm 2 w f_ε ^ (2 * n) :=
      pow_le_pow_left₀ (weightedBergmanNorm_nonneg _ _ _) (h f_ε hf_mem) (2 * n)
    have hrhs : weightedBergmanNorm 2 w f_ε ^ (2 * n) = (1 + t) ^ n := by
      have h1 := weightedBergmanNorm_one_add_mul_pow_two_sq hw ε 1
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.choose_zero_right, Nat.cast_one, one_pow, mul_zero, pow_zero, mul_one,
        hw.bergmanMoment_zero, Nat.choose_self, one_mul] at h1
      rw [pow_mul, show f_ε = fun z : ℂ ↦ 1 + (ε : ℂ) * z from rfl, h1, hε_sq]
    have hdil_pow : (fun z : ℂ ↦ radialDilation r f_ε z ^ n) =
        fun z : ℂ ↦ (1 + ((ε * r : ℝ) : ℂ) * z) ^ n := by
      ext z
      dsimp only [f_ε]
      rw [radialDilation_apply, ofReal_mul, mul_assoc]
    have hlhs_eq :
        weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f_ε) ^ (2 * n) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) ^ 2 * (ε * r) ^ (2 * j) * bergmanMoment w (2 * j) := by
      rw [weightedBergmanNorm_even_pow_two_mul hdil_ent.differentiableOn hn, hdil_pow,
        weightedBergmanNorm_one_add_mul_pow_two_sq hw (ε * r) n]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hlhs_ge :
        1 + (n : ℝ) ^ 2 * r ^ 2 * t ≤
          weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f_ε) ^ (2 * n) := by
      rw [hlhs_eq]
      have hle_sum :
          ∑ j ∈ ({0, 1} : Finset ℕ),
              (n.choose j : ℝ) ^ 2 * (ε * r) ^ (2 * j) * bergmanMoment w (2 * j) ≤
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) ^ 2 * (ε * r) ^ (2 * j) * bergmanMoment w (2 * j) :=
        by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_
          rw [pow_mul]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) j))
            (hw.bergmanMoment_pos (2 * j)).le
      rw [Finset.sum_pair zero_ne_one] at hle_sum
      simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_zero, pow_zero, mul_one,
        hw.bergmanMoment_zero, Nat.choose_one_right] at hle_sum
      have hterm1 : (n : ℝ) ^ 2 * (ε * r) ^ 2 * bergmanMoment w 2 =
          (n : ℝ) ^ 2 * r ^ 2 * t := by
        calc
          (n : ℝ) ^ 2 * (ε * r) ^ 2 * bergmanMoment w 2 =
              (n : ℝ) ^ 2 * r ^ 2 * (ε ^ 2 * bergmanMoment w 2) := by ring
          _ = (n : ℝ) ^ 2 * r ^ 2 * t := by rw [hε_sq]
      linarith
    have hineq : 1 + (n : ℝ) ^ 2 * r ^ 2 * t ≤ (1 + t) ^ n := hlhs_ge.trans (hpow_le.trans_eq hrhs)
    rw [le_inv_mul_iff₀ ht]
    linarith
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ n) (n : ℝ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow n
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + t) ^ n - 1)) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    refine hs.congr fun t ↦ ?_
    simp [smul_eq_mul]
  have hn2 : (n : ℝ) ^ 2 * r ^ 2 ≤ (n : ℝ) :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)
  nlinarith

private lemma radius_bounds_of_mul_sq_le_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hmul : (n : ℝ) * r ^ 2 ≤ 1) :
    r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_le_sqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hr_sq : r ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, le_div_iff₀ hn_pos, mul_comm]
    exact hmul
  have habs : |r| ≤ 1 / Real.sqrt (n : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hr_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsq
  exact ⟨(le_abs_self r).trans habs, div_le_one_of_le₀ h1_le_sqrt (Real.sqrt_nonneg _)⟩

end Necessity

/-! ### Section 4: Even-Exponent Weissler Characterizations and Concrete Weights -/

section Characterizations

/-- **Even-exponent Weissler theorem on weighted Bergman spaces**: for a radial Bergman weight $w$
satisfying $h_{2m} / h_{2(m - 1)} \ge \frac{m}{m + 1} (h_{2(m + 1)} / h_{2m})$ for all $m \ge 1$,
an integer $n \ge 1$, and a radius $r \ge 0$, the radial dilation $f_r$ maps $A^2(w)$
contractively into $A^{2n}(w)$ if and only if $r \le 1 / \sqrt{n} \le 1$. -/
theorem weissler_bergman_even_iff {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (∀ f : ℂ → ℂ, MemWeightedBergman 2 w f →
      MemWeightedBergman (2 * (n : ℝ)) w (radialDilation r f) ∧
        weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ≤
          weightedBergmanNorm 2 w f) ↔
      r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 := by
  refine ⟨fun hall ↦ radius_bounds_of_mul_sq_le_one hn
    (mul_sq_le_one_of_weightedBergmanNorm_radialDilation_le hw hn fun f hf ↦ (hall f hf).2),
    fun ⟨hr_le, _⟩ f hf ↦ weissler_bergman_even_le hw hcond hn hr hr_le hf⟩

/-- **Extended-norm (`eLpNorm`) form of the even-exponent Weissler theorem**: for a radial Bergman
weight $w$ satisfying the two-step moment ratio condition, $n \ge 1$, and $r \ge 0$, the `[0, ∞]`
inequality `eLpNorm (radialDilation r f) (ENNReal.ofReal (2 * n)) (radialBergmanMeasure w) ≤
eLpNorm f 2 (radialBergmanMeasure w)` holds for every $f \in A^2(w)$ if and only if
$r \le 1 / \sqrt{n} \le 1$. -/
theorem weissler_bergman_even_eLpNorm_iff {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (∀ f : ℂ → ℂ, MemWeightedBergman 2 w f →
      eLpNorm (radialDilation r f) (ENNReal.ofReal (2 * (n : ℝ))) (radialBergmanMeasure w) ≤
        eLpNorm f 2 (radialBergmanMeasure w)) ↔
      r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 := by
  refine ⟨fun hall ↦ radius_bounds_of_mul_sq_le_one hn
    (mul_sq_le_one_of_weightedBergmanNorm_radialDilation_le hw hn fun f hf ↦ ?_),
    fun ⟨hr_le, _⟩ f hf ↦ ?_⟩
  · have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hfin : eLpNorm f 2 (radialBergmanMeasure w) ≠ ⊤ := by
      rw [← h2]
      exact hf.memLp.eLpNorm_lt_top.ne
    rw [weightedBergmanNorm_def, weightedBergmanNorm_def, h2]
    exact ENNReal.toReal_mono hfin (hall f hf)
  · obtain ⟨hdil, hle⟩ := weissler_bergman_even_le hw hcond hn hr hr_le hf
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [← h2, ← ENNReal.ofReal_toReal hdil.memLp.eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_toReal hf.memLp.eLpNorm_lt_top.ne,
      ← weightedBergmanNorm_def, ← weightedBergmanNorm_def]
    exact ENNReal.ofReal_le_ofReal hle

/-- **Strictly positive radius specialization of the even-exponent Weissler theorem**: for a radial
Bergman weight $w$ satisfying the two-step moment ratio condition, $n \ge 1$, and $r > 0$,
contractivity $\|f_r\|_{A^{2n}(w)} \le \|f\|_{A^2(w)}$ holds for all $f \in A^2(w)$ if and only if
$r \le 1 / \sqrt{n} \le 1$. -/
theorem weissler_bergman_even_pos_iff {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)))
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (∀ f : ℂ → ℂ, MemWeightedBergman 2 w f →
      MemWeightedBergman (2 * (n : ℝ)) w (radialDilation r f) ∧
        weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ≤
          weightedBergmanNorm 2 w f) ↔
      r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 :=
  weissler_bergman_even_iff hw hcond hn hr.le

/-- **Even-exponent Weissler theorem for classical Bergman weights $w_\alpha$**: for $\alpha > 1$,
$n \ge 1$, and $r \ge 0$, the radial dilation $f_r$ maps $A^2(w_\alpha)$ contractively into
$A^{2n}(w_\alpha)$ if and only if $r \le 1 / \sqrt{n} \le 1$. -/
theorem weissler_classicalBergmanWeight_even_iff {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 ≤ r) :
    (∀ f : ℂ → ℂ, MemWeightedBergman 2 (classicalBergmanWeight α) f →
      MemWeightedBergman (2 * (n : ℝ)) (classicalBergmanWeight α) (radialDilation r f) ∧
        weightedBergmanNorm (2 * (n : ℝ)) (classicalBergmanWeight α) (radialDilation r f) ≤
          weightedBergmanNorm 2 (classicalBergmanWeight α) f) ↔
      r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 :=
  weissler_bergman_even_iff (isBergmanWeight_classicalBergmanWeight hα)
    (fun _ hm ↦ classicalBergmanWeight_moment_weakcond hα hm) hn hr

/-- **Even-exponent Weissler theorem for power Bergman weights $(m + 2)\rho^m$**: for $m \ge 0$,
$n \ge 1$, and $r \ge 0$, the radial dilation $f_r$ maps $A^2(w)$ contractively into $A^{2n}(w)$
for $w(\rho) = (m + 2)\rho^m$ if and only if $r \le 1 / \sqrt{n} \le 1$. -/
theorem weissler_powerBergmanWeight_even_iff {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 ≤ r) :
    (∀ f : ℂ → ℂ, MemWeightedBergman 2 (powerBergmanWeight m) f →
      MemWeightedBergman (2 * (n : ℝ)) (powerBergmanWeight m) (radialDilation r f) ∧
        weightedBergmanNorm (2 * (n : ℝ)) (powerBergmanWeight m) (radialDilation r f) ≤
          weightedBergmanNorm 2 (powerBergmanWeight m) f) ↔
      r ≤ 1 / Real.sqrt (n : ℝ) ∧ 1 / Real.sqrt (n : ℝ) ≤ 1 := by
  have hw := isBergmanWeight_powerBergmanWeight hm
  refine weissler_bergman_even_iff hw (fun k hk ↦ ?_) hn hr
  have hcond_strong := powerBergmanWeight_moment_cond hm hk
  have hterm_nn : 0 ≤ bergmanMoment (powerBergmanWeight m) (2 * (k + 1)) /
      (((k : ℝ) + 1) * bergmanMoment (powerBergmanWeight m) (2 * (k - 1))) :=
    div_nonneg (hw.bergmanMoment_pos (2 * (k + 1))).le
      (mul_nonneg (by positivity) (hw.bergmanMoment_pos (2 * (k - 1))).le)
  linarith

/-- Non-vacuity witness for Theorem 1.1 (`weissler_bergman_even_le` and
`weissler_bergman_even_iff`): the unweighted Bergman weight `w = classicalBergmanWeight 2`,
exponent `n = 2`, dilation radius `r = 1 / √2`, and non-constant holomorphic function
`f z = 1 + z` jointly satisfy `IsSummableBergmanWeight w`, `IsBergmanWeight w`, the two-step
moment ratio condition, `f ∈ A^2(w)`, `f 0 ≠ f (1 / 2)`, and the $A^{2n}(w)$ contraction
bound. -/
theorem theorem_1_1_nonvacuous :
    let w : ℝ → ℝ := classicalBergmanWeight 2
    let n : ℕ := 2
    let r : ℝ := 1 / Real.sqrt 2
    let f : ℂ → ℂ := fun z : ℂ ↦ 1 + z
    IsSummableBergmanWeight w ∧
      IsBergmanWeight w ∧
      (∀ m ≥ 1,
        bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
          (m : ℝ) / ((m : ℝ) + 1) *
            (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m))) ∧
      MemWeightedBergman 2 w f ∧
      f 0 ≠ f (1 / 2) ∧
      MemWeightedBergman (2 * (n : ℝ)) w (radialDilation r f) ∧
      weightedBergmanNorm (2 * (n : ℝ)) w (radialDilation r f) ≤
        weightedBergmanNorm 2 w f := by
  intro w n r f
  have hw_sum : IsSummableBergmanWeight w :=
    isSummableBergmanWeight_classicalBergmanWeight one_lt_two
  have hw : IsBergmanWeight w := hw_sum.isBergmanWeight
  have hcond : ∀ m ≥ 1,
      bergmanMoment w (2 * m) / bergmanMoment w (2 * (m - 1)) ≥
        (m : ℝ) / ((m : ℝ) + 1) *
          (bergmanMoment w (2 * (m + 1)) / bergmanMoment w (2 * m)) :=
    fun _ hm ↦ classicalBergmanWeight_moment_weakcond one_lt_two hm
  have hf_ent : Differentiable ℂ f := (differentiable_const (1 : ℂ)).add differentiable_id
  have hf : MemWeightedBergman 2 w f :=
    hw.memWeightedBergman_of_continuousOn_closedBall two_pos
      hf_ent.differentiableOn hf_ent.continuous.continuousOn
  have hne : f 0 ≠ f (1 / 2) := by
    dsimp only [f]
    norm_num
  have hweissler := weissler_bergman_even_le hw hcond (by decide : 1 ≤ n)
    (by positivity : 0 ≤ r) (by simp [r, n]) hf
  exact ⟨hw_sum, hw, hcond, hf, hne, hweissler⟩

end Characterizations

end Papers.arxiv_2302_05522

end
