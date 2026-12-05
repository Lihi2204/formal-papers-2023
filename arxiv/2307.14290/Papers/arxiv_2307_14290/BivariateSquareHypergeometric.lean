module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v1), https://arxiv.org/abs/2307.14290v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2307_14290.BivariateSquareExample

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Bivariate CIGF Example 6.3: ${}_3F_2(-1)$ Hypergeometric Expansion and Printed Discrepancies

Formalizes the full ${}_3F_2(-1)$ hypergeometric representation of Example 6.3 (`paper_arXiv.tex`,
lines 1540–1547) on `squareLinearPdfMeasure` ($f(x, y) = x + y$ on $[0, 1]^2$) under standard Lean
axioms, together with rigorous counterexamples refuting the printed fifth parameters in both
${}_3F_2(-1)$ terms:

- **Negative-argument Euler–Beta transform**:
  `integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg` and
  `integral_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg`, expressing
  $\int_0^1 y^{d-1}(1-y)^{e-1}{}_2F_1(a,b;c;-y)\,\mathrm{d}y$ via
  `ProbabilityTheory.beta d e * Hypergeometric.generalized ![a, b, d] ![c, d + e] (-1)`.
- **Inner double-integral evaluation and full series**:
  `squareLinearHypergeometricTerm`, `integral_Ioo_squareLinear_inner_eq_hypergeometric`,
  `hasSum_bivariateCigf_squareLinearPdfMeasure_hypergeometric` ($\alpha > -2/3$, $\beta > -2/3$),
  and `tendsto_sum_bivariateCigf_squareLinearPdfMeasure_hypergeometric` ($\alpha > -2/3$,
  $\beta > -1$, $\alpha + 2\beta + 2 > 0$, with $2\alpha \notin \mathbb{Z}$).
- **Printed ${}_3F_2(-1)$ discrepancy witnesses**:
  `erratum_example63_printed_first_3F2_ne` refutes the printed fifth parameter $-\alpha + \beta + 2$
  (`paper_arXiv.tex:1543`, vs. true $\alpha + \beta + 2$) at $(\alpha, \beta) = (1/3, 0)$ by
  showing `bivariateCigf squareLinearPdfMeasure (1 / 3) 0 < printedSum`, and
  `erratum_example63_printed_second_3F2_ne` refutes the printed fifth parameter
  $3\alpha + \beta + 3$ (`paper_arXiv.tex:1545`, vs. true $3\alpha + \beta + k + 3$) at
  $(\alpha, \beta, k) = (1/3, 1, 1)$ ($41/33 \neq 71/55$).

## Main declarations

- `Papers.arxiv_2307_14290.integral_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg`
- `Papers.arxiv_2307_14290.squareLinearHypergeometricTerm`
- `Papers.arxiv_2307_14290.integral_Ioo_squareLinear_inner_eq_hypergeometric`
- `Papers.arxiv_2307_14290.hasSum_bivariateCigf_squareLinearPdfMeasure_hypergeometric`
- `Papers.arxiv_2307_14290.tendsto_sum_bivariateCigf_squareLinearPdfMeasure_hypergeometric`
- `Papers.arxiv_2307_14290.printedSquareLinearHypergeometricTerm`
- `Papers.arxiv_2307_14290.erratum_example63_printed_first_3F2_ne`
- `Papers.arxiv_2307_14290.erratum_example63_printed_second_3F2_ne`

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v1`),
lines 1540–1547 (Example 6.3).

## Source notes

Lines 1543 and 1545 of `paper_arXiv.tex` print $-\alpha + \beta + 2$ in place of
$\alpha + \beta + 2$ in the first ${}_3F_2$ and $3\alpha + \beta + 3$ in place of
$3\alpha + \beta + k + 3$ in the second ${}_3F_2$ (see `Papers/arxiv_2307_14290/README.md`,
`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Nat Topology

namespace Papers.arxiv_2307_14290

/-! ### 1. Negative-Argument Euler–Beta Integral Transform into ${}_3F_2(-1)$ -/

section NegativeEulerBeta

private lemma isEquivalent_hgCoeff_mul_beta {a b c d e : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c + k ≠ 0)
    (hd : 0 < d) (he : 0 < e) :
    (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d + n) e)
      ~[atTop]
      fun n : ℕ ↦
        (Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)) *
          (n : ℝ) ^ (a + b - c - e - 1) := by
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Real.Gamma_ne_zero ha
  have hGb := Real.Gamma_ne_zero hb
  have hGc := Real.Gamma_ne_zero hc'
  have hnum := ((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (d - 1))
  have hden := ((Real.isEquivalent_Gamma_natCast_add_one_add 0).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1))).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (d + e - 1))
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
    Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b))).mul (hnum.div hden)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGcn_ne : Real.Gamma (c + n) ≠ 0 :=
      Real.Gamma_ne_zero fun k hk ↦ hc (n + k) (by push_cast; linear_combination hk)
    have hGden_ne : Real.Gamma (d + e + n) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : 0 < d + e + n)).ne'
    have hfac : Real.Gamma ((n : ℝ) + 1 + 0) = (n ! : ℝ) := by
      rw [add_zero, Real.Gamma_nat_eq_factorial]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have ha_arg : (n : ℝ) + 1 + (a - 1) = a + n := by ring
    have hb_arg : (n : ℝ) + 1 + (b - 1) = b + n := by ring
    have hd_arg : (n : ℝ) + 1 + (d - 1) = d + n := by ring
    have hc_arg : (n : ℝ) + 1 + (c - 1) = c + n := by ring
    have hde_arg : (n : ℝ) + 1 + (d + e - 1) = d + e + n := by ring
    have hdne_arg : d + (n : ℝ) + e = d + e + n := by ring
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [hfac, ha_arg, hb_arg, hd_arg, hc_arg, hde_arg,
      ordinaryHypergeometricCoefficient, ProbabilityTheory.beta,
      ← Real.Gamma_add_nat_div_Gamma_eq a ha, ← Real.Gamma_add_nat_div_Gamma_eq b hb,
      ← Real.Gamma_add_nat_div_Gamma_eq c hc', hdne_arg]
    field_simp [hGa, hGb, hGc, hGcn_ne, hGden_ne, hn_ne]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfac_cancel : (n : ℝ) ^ (a - 1) * (n ! : ℝ) * ((n : ℝ) ^ (b - 1) * (n ! : ℝ)) *
        ((n : ℝ) ^ (d - 1) * (n ! : ℝ)) /
        ((n ! : ℝ) * ((n : ℝ) ^ (c - 1) * (n ! : ℝ)) *
          ((n : ℝ) ^ (d + e - 1) * (n ! : ℝ))) =
        (n : ℝ) ^ (a - 1) * (n : ℝ) ^ (b - 1) * (n : ℝ) ^ (d - 1) /
          ((n : ℝ) ^ (c - 1) * (n : ℝ) ^ (d + e - 1)) := by
      field_simp [hfac]
    have hexp : a - 1 + (b - 1) + (d - 1) - (c - 1 + (d + e - 1)) = a + b - c - e - 1 := by ring
    simp only [Pi.mul_apply, Pi.div_apply, Real.rpow_zero, one_mul]
    congr 1
    rw [hfac_cancel, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      ← Real.rpow_sub hn_pos, hexp]

private lemma summable_abs_hgCoeff_mul_beta {a b c d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    Summable (fun n : ℕ ↦
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · have hvan : ∃ k : ℕ, ∀ n : ℕ, k < n → ordinaryHypergeometricCoefficient a b c n = 0 := by
      rcases hab with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, fun n hn ↦ by
          have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn
          simp [ordinaryHypergeometricCoefficient, hk, h0]⟩
      · exact ⟨k, fun n hn ↦ by
          have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn
          simp [ordinaryHypergeometricCoefficient, hk, h0]⟩
    obtain ⟨k, hk⟩ := hvan
    refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ ?_
    rw [hk n (by rw [Finset.mem_range, not_lt] at hn; omega), abs_zero, zero_mul]
  push Not at hab
  have hsum := (Real.summable_nat_rpow.mpr (by linarith : a + b - c - e - 1 < -1)).mul_left
    |Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)|
  have hbig := (isEquivalent_hgCoeff_mul_beta hab.1 hab.2 hc hd he).isBigO.norm_left.norm_right
  have hbig' : (fun n : ℕ ↦
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e)
      =O[atTop] fun n : ℕ ↦
        |Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)| *
          (n : ℝ) ^ (a + b - c - e - 1) := by
    refine hbig.congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.beta_pos (by positivity) he).le]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact summable_of_isBigO_nat hsum hbig'

private lemma beta_add_nat_eq_mul_pochhammer {d e : ℝ} (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ProbabilityTheory.beta (d + n) e =
      ProbabilityTheory.beta d e *
        ((ascPochhammer ℝ n).eval d / (ascPochhammer ℝ n).eval (d + e)) := by
  have hde : 0 < d + e := add_pos hd he
  have hGd := (Real.Gamma_pos_of_pos hd).ne'
  have hGde := (Real.Gamma_pos_of_pos hde).ne'
  have hpde : (ascPochhammer ℝ n).eval (d + e) ≠ 0 := (ascPochhammer_pos n (d + e) hde).ne'
  have hGdn : Real.Gamma (d + n) = (ascPochhammer ℝ n).eval d * Real.Gamma d :=
    (div_eq_iff hGd).mp (Real.Gamma_add_nat_div_Gamma_eq (n := n) d
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGden : Real.Gamma (d + e + n) = (ascPochhammer ℝ n).eval (d + e) * Real.Gamma (d + e) :=
    (div_eq_iff hGde).mp (Real.Gamma_add_nat_div_Gamma_eq (n := n) (d + e)
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdne : d + (n : ℝ) + e = d + e + n := by ring
  simp only [ProbabilityTheory.beta]
  rw [hdne, hGdn, hGden]
  field_simp [hGd, hGde, hpde]

private lemma hgCoeff_neg_mul_beta_eq_generalizedCoeff
    (a b c : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    (-1 : ℝ) ^ n * ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d + n) e =
      ProbabilityTheory.beta d e *
        Hypergeometric.generalizedCoeff ![a, b, d] ![c, d + e] (-1) n := by
  rw [beta_add_nat_eq_mul_pochhammer hd he n, ordinaryHypergeometricCoefficient,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, div_eq_mul_inv, mul_inv]
  ring

private lemma integrableOn_beta_hg_neg_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    IntegrableOn
      (fun y : ℝ ↦
        y ^ (d - 1) * (1 - y) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hIoo : IntegrableOn (fun y : ℝ ↦ y ^ (d + n - 1) * (1 - y) ^ (e - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, he⟩
  refine MeasureTheory.IntegrableOn.congr_fun
    (hIoo.const_mul ((-1 : ℝ) ^ n * ordinaryHypergeometricCoefficient a b c n)) ?_
    measurableSet_Ioo
  intro y hy
  dsimp only
  have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
  rw [neg_eq_neg_one_mul y, mul_pow, ← Real.rpow_natCast y n, hexp, Real.rpow_add hy.1]
  ring

private lemma integral_Ioo_beta_hg_neg_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ∫ y in Set.Ioo (0 : ℝ) 1,
        y ^ (d - 1) * (1 - y) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n) =
      (-1 : ℝ) ^ n * ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d +
        n) e := by
  have hcongr : ∫ y in Set.Ioo (0 : ℝ) 1,
      y ^ (d - 1) * (1 - y) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n) =
      ∫ y in Set.Ioo (0 : ℝ) 1,
        ((-1 : ℝ) ^ n * ordinaryHypergeometricCoefficient a b c n) *
          (y ^ (d + n - 1) * (1 - y) ^ (e - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
    rw [neg_eq_neg_one_mul y, mul_pow, ← Real.rpow_natCast y n, hexp, Real.rpow_add hy.1]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < d + n) he]

private lemma integral_Ioo_norm_beta_hg_neg_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ∫ y in Set.Ioo (0 : ℝ) 1,
        ‖y ^ (d - 1) * (1 - y) ^ (e - 1) *
          (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n)‖ =
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e := by
  have hcongr : ∫ y in Set.Ioo (0 : ℝ) 1,
      ‖y ^ (d - 1) * (1 - y) ^ (e - 1) *
        (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n)‖ =
      ∫ y in Set.Ioo (0 : ℝ) 1,
        |ordinaryHypergeometricCoefficient a b c n| * (y ^ (d + n - 1) * (1 - y) ^ (e - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 ≤ y ^ (d - 1) := Real.rpow_nonneg hy.1.le _
    have h1y0 : 0 ≤ (1 - y) ^ (e - 1) := Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _
    have hyn0 : 0 ≤ y ^ n := pow_nonneg hy.1.le n
    have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg h1y0,
      abs_pow, abs_neg, abs_of_nonneg hy.1.le, ← Real.rpow_natCast y n, hexp, Real.rpow_add hy.1]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < d + n) he]

/-- Integrability on $(0, 1)$ of the negative-argument Euler–Beta kernel
$y^{d - 1} (1 - y)^{e - 1} \, {}_2F_1(a, b; c; -y)$ for $d > 0$, $e > 0$, $c \notin \mathbb{Z}_0^-$,
and $c + e - a - b > 0$. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
    {a b c d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    IntegrableOn
      (fun y : ℝ ↦ y ^ (d - 1) * (1 - y) ^ (e - 1) * ordinaryHypergeometric a b c (-y))
      (Set.Ioo (0 : ℝ) 1) volume := by
  let g : ℝ → ℝ := fun y ↦ y ^ (d - 1) * (1 - y) ^ (e - 1) * ordinaryHypergeometric a b c (-y)
  let f : ℕ → ℝ → ℝ := fun n y ↦
    y ^ (d - 1) * (1 - y) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n)
  have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · intro y hy
        exact (Real.continuousAt_rpow_const y (d - 1) (Or.inl hy.1.ne')).continuousWithinAt
      · intro y hy
        exact ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (sub_pos.mpr hy.2).ne')).continuousWithinAt
    · refine ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).continuousOn.comp
        continuousOn_neg fun y hy ↦ ?_)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hy.1]
      exact hy.2
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioo
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ y in Set.Ioo (0 : ℝ) 1, ‖f n y‖) := by
    refine (summable_abs_hgCoeff_mul_beta hd he hc hceab).congr fun n ↦ ?_
    exact (integral_Ioo_norm_beta_hg_neg_term a b c hd he n).symm
  have hfin_int : HasFiniteIntegral g (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [HasFiniteIntegral]
    have h_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖g y‖ₑ ≤ ∑' n : ℕ, ‖f n y‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy_norm : ‖-y‖ < 1 := by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos hy.1]; exact hy.2
      have hts : g y = ∑' n : ℕ, f n y := by
        dsimp only [g, f]
        rw [← (hasSum_ordinaryHypergeometric a b c hy_norm).tsum_eq, tsum_mul_left]
      rw [hts]
      exact eNorm_tsum_le_tsum_eNorm
    have hf_meas : ∀ n : ℕ,
        AEMeasurable (fun y ↦ ‖f n y‖ₑ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      fun n ↦ (integrableOn_beta_hg_neg_term a b c hd he n).1.eNorm
    have h_enorm : (∑' n : ℕ, ∫⁻ y in Set.Ioo (0 : ℝ) 1, ‖f n y‖ₑ) < ⊤ := by
      have h_eq : (fun n : ℕ ↦ ∫⁻ y in Set.Ioo (0 : ℝ) 1, ‖f n y‖ₑ) =
          fun n : ℕ ↦ ENNReal.ofReal (∫ y in Set.Ioo (0 : ℝ) 1, ‖f n y‖) := by
        ext n
        exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          (integrableOn_beta_hg_neg_term a b c hd he n)).symm
      rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_lt_top
    exact (lintegral_mono_ae h_ae).trans_lt (by rwa [lintegral_tsum hf_meas])
  exact ⟨hg_meas, hfin_int⟩

/-- Negative-argument Euler–Beta integral transform of ${}_2F_1$ into ${}_3F_2(-1)$:
for $d > 0$, $e > 0$, $c \notin \mathbb{Z}_0^-$, and $c + e - a - b > 0$,
$\int_0^1 y^{d - 1}(1 - y)^{e - 1} {}_2F_1(a, b; c; -y)\,\mathrm{d}y =
B(d, e) \, {}_3F_2(a, b, d; c, d + e; -1)$. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
    {a b c d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    ∫ y in Set.Ioo (0 : ℝ) 1,
        y ^ (d - 1) * (1 - y) ^ (e - 1) * ordinaryHypergeometric a b c (-y) =
      ProbabilityTheory.beta d e * Hypergeometric.generalized ![a, b, d] ![c, d + e] (-1 : ℝ) := by
  let f : ℕ → ℝ → ℝ := fun n y ↦
    y ^ (d - 1) * (1 - y) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * (-y) ^ n)
  have hf_int : ∀ n : ℕ, Integrable (f n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrableOn_beta_hg_neg_term a b c hd he
  have hf_sum : Summable (fun n : ℕ ↦ ∫ y in Set.Ioo (0 : ℝ) 1, ‖f n y‖) := by
    refine (summable_abs_hgCoeff_mul_beta hd he hc hceab).congr fun n ↦ ?_
    exact (integral_Ioo_norm_beta_hg_neg_term a b c hd he n).symm
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hf_sum
  have hlhs : ∫ y in Set.Ioo (0 : ℝ) 1,
      y ^ (d - 1) * (1 - y) ^ (e - 1) * ordinaryHypergeometric a b c (-y) =
      ∫ y in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, f n y := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy_norm : ‖-y‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hy.1]; exact hy.2
    dsimp only [f]
    rw [← (hasSum_ordinaryHypergeometric a b c hy_norm).tsum_eq, tsum_mul_left]
  rw [hlhs, ← htsum, Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [integral_Ioo_beta_hg_neg_term a b c hd he n,
    hgCoeff_neg_mul_beta_eq_generalizedCoeff a b c hd he n]

end NegativeEulerBeta

/-! ### 2. Full ${}_3F_2(-1)$ Hypergeometric Series for Example 6.3 -/

section Example63Hypergeometric

/-- Repaired $k$-th ${}_3F_2(-1)$ series term of $G_{(X,Y)}(\alpha, \beta)$ for
`squareLinearPdfMeasure` (Example 6.3, `paper_arXiv.tex:1540-1547`). -/
noncomputable def squareLinearHypergeometricTerm (α β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
    ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
        ProbabilityTheory.beta (α + 1) (β + 1) *
        Hypergeometric.generalized
          ![-α - k, -1 - 2 * α - β - k, α + 1] ![-2 * α - k, α + β + 2] (-1 : ℝ) +
      (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
        ProbabilityTheory.beta (3 * α + k + 2) (β + 1) *
        Hypergeometric.generalized
          ![α + 1, -β, 3 * α + k + 2] ![2 + 2 * α + k, 3 * α + β + k + 3] (-1 : ℝ))

/-- Definitional expansion of `squareLinearHypergeometricTerm`. -/
theorem squareLinearHypergeometricTerm_def (α β : ℝ) (k : ℕ) :
    squareLinearHypergeometricTerm α β k =
      (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
        ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
            ProbabilityTheory.beta (α + 1) (β + 1) *
            Hypergeometric.generalized
              ![-α - k, -1 - 2 * α - β - k, α + 1] ![-2 * α - k, α + β + 2] (-1 : ℝ) +
          (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
            ProbabilityTheory.beta (3 * α + k + 2) (β + 1) *
            Hypergeometric.generalized
              ![α + 1, -β, 3 * α + k + 2] ![2 + 2 * α + k, 3 * α + β + k + 3] (-1 : ℝ)) := by
  rfl

private lemma integrableOn_unitSquareInterior_squareLinear_kernel {α β : ℝ}
    (hα : -(2 / 3 : ℝ) < α) (hβ : -1 < β) (k : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
      unitSquareInterior volume := by
  let α' : ℝ := min α (3 * α / 2)
  have hα' : -1 < α' := lt_min (by linarith) (by linarith)
  have h1d : IntegrableOn (fun t : ℝ ↦ t ^ ((α' + 1) - 1) * (1 - t) ^ ((β + 1) - 1))
      (Set.Ioo (0 : ℝ) 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦
        (2 : ℝ) ^ (α + (k : ℝ)) *
          ((p.1 ^ ((α' + 1) - 1) * (1 - p.1) ^ ((β + 1) - 1)) *
            (p.2 ^ ((α' + 1) - 1) * (1 - p.2) ^ ((β + 1) - 1))))
      unitSquareInterior := by
    rw [IntegrableOn, unitSquareInterior_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (h1d.mul_prod h1d).const_mul _
  have hm_dom : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
      (volume.restrict unitSquareInterior) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ p.1 ^ α := measurable_fst.pow_const α
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (1 - p.1) ^ β :=
      (measurable_const.sub measurable_fst).pow_const β
    have hm3 : Measurable fun p : ℝ × ℝ ↦ p.2 ^ α := measurable_snd.pow_const α
    have hm4 : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) ^ β :=
      (measurable_const.sub measurable_snd).pow_const β
    have hm5 : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (α + (k : ℝ)) :=
      (measurable_fst.add measurable_snd).pow_const (α + (k : ℝ))
    exact (((((hm1.mul hm2).mul hm3).mul hm4).mul hm5)).aemeasurable.aestronglyMeasurable.restrict
  have hmeas_q : MeasurableSet unitSquareInterior := by
    rw [unitSquareInterior_def]
    exact measurableSet_Ioo.prod measurableSet_Ioo
  refine hint_prod.mono' hm_dom ?_
  filter_upwards [ae_restrict_mem hmeas_q] with p hp
  rw [unitSquareInterior_def, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hp
  have hp11 : 0 < p.1 := hp.1.1
  have hp21 : 0 < p.2 := hp.2.1
  have hs_pos : 0 < p.1 + p.2 := add_pos hp11 hp21
  have h1x_pos : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
  have h1y_pos : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
  have hpos_val : 0 ≤ p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β *
      (p.1 + p.2) ^ (α + (k : ℝ)) := by
    positivity
  rw [Real.norm_of_nonneg hpos_val, add_sub_cancel_right, add_sub_cancel_right,
    Real.rpow_add hs_pos, Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast]
  have hk_pow : (p.1 + p.2) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ hs_pos.le (by linarith [hp.1.2, hp.2.2]) k
  have h1x_nn : 0 ≤ (1 - p.1) ^ β := Real.rpow_nonneg h1x_pos.le _
  have h1y_nn : 0 ≤ (1 - p.2) ^ β := Real.rpow_nonneg h1y_pos.le _
  rcases le_or_gt 0 α with hα0 | hα0
  · have hα'_eq : α' = α := min_eq_left (by linarith)
    have hsum_le : (p.1 + p.2) ^ α ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow hs_pos.le (by linarith [hp.1.2, hp.2.2]) hα0
    have h_s : (p.1 + p.2) ^ α * (p.1 + p.2) ^ k ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ k :=
      mul_le_mul hsum_le hk_pow (pow_nonneg hs_pos.le k) (by positivity)
    rw [hα'_eq]
    calc p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * ((p.1 + p.2) ^ α * (p.1 + p.2) ^ k)
        ≤ p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * ((2 : ℝ) ^ α * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_s (by positivity)
      _ = (2 : ℝ) ^ α * (2 : ℝ) ^ k * ((p.1 ^ α * (1 - p.1) ^ β) * (p.2 ^ α * (1 - p.2) ^ β)) :=
          by ring
  · have hα'_eq : α' = 3 * α / 2 := min_eq_right (by linarith)
    have hamgm : 2 * Real.sqrt (p.1 * p.2) ≤ p.1 + p.2 := by
      have hsq : 0 ≤ (Real.sqrt p.1 - Real.sqrt p.2) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hp.1.1.le]
      nlinarith [Real.sq_sqrt hp.1.1.le, Real.sq_sqrt hp.2.1.le]
    have hsum_le : (p.1 + p.2) ^ α ≤ (2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) := by
      have hdiv2 : (1 / 2 : ℝ) * α = α / 2 := by ring
      calc (p.1 + p.2) ^ α
          ≤ (2 * Real.sqrt (p.1 * p.2)) ^ α :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hp.1.1 hp.2.1))) hamgm hα0.le
        _ = (2 : ℝ) ^ α * ((p.1 * p.2) ^ (1 / 2 : ℝ)) ^ α := by
            rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
        _ = (2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) := by
            rw [← Real.rpow_mul (mul_nonneg hp.1.1.le hp.2.1.le), hdiv2,
              Real.mul_rpow hp.1.1.le hp.2.1.le]
    have h_s : (p.1 + p.2) ^ α * (p.1 + p.2) ^ k ≤
        (2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) * (2 : ℝ) ^ k :=
      mul_le_mul hsum_le hk_pow (pow_nonneg hs_pos.le k) (by positivity)
    have hp1_pow : p.1 ^ α * p.1 ^ (α / 2) = p.1 ^ (3 * α / 2) := by
      rw [← Real.rpow_add hp.1.1]; congr 1; ring
    have hp2_pow : p.2 ^ α * p.2 ^ (α / 2) = p.2 ^ (3 * α / 2) := by
      rw [← Real.rpow_add hp.2.1]; congr 1; ring
    rw [hα'_eq]
    calc p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * ((p.1 + p.2) ^ α * (p.1 + p.2) ^ k)
        ≤ p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β *
            ((2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_s (by positivity)
      _ = (2 : ℝ) ^ α * (2 : ℝ) ^ k *
            (((p.1 ^ α * p.1 ^ (α / 2)) * (1 - p.1) ^ β) *
              ((p.2 ^ α * p.2 ^ (α / 2)) * (1 - p.2) ^ β)) := by ring
      _ = (2 : ℝ) ^ α * (2 : ℝ) ^ k *
            ((p.1 ^ (3 * α / 2) * (1 - p.1) ^ β) * (p.2 ^ (3 * α / 2) * (1 - p.2) ^ β)) := by
          rw [hp1_pow, hp2_pow]

private lemma integral_Ioo_squareLinear_slice {α β : ℝ} (k : ℕ)
    (hα : -(2 / 3 : ℝ) < α) (hβ : -1 < β) (h2α : ∀ m : ℤ, 2 * α ≠ m)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ α * (1 - x) ^ β * (x + y) ^ (α + (k : ℝ)) =
      (Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
          ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y) +
        (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
          (y ^ (2 * α + k + 1) *
            ordinaryHypergeometric (α + 1) (-β) (2 + 2 * α + k) (-y)) := by
  have hy1_pos : 0 < 1 + y := by linarith [hy.1]
  have hz_mem : 1 / (1 + y) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos one_pos hy1_pos, ?_⟩
    rw [div_lt_one hy1_pos]
    linarith [hy.1]
  have hz_abs : |1 / (1 + y)| < 1 := by
    rw [abs_of_pos hz_mem.1]; exact hz_mem.2
  have h1y_sub : 1 - 1 / (1 + y) = y / (1 + y) := by
    field_simp [hy1_pos.ne']
    ring
  have hw_lo : -1 < y / (1 + y) :=
    lt_trans (by norm_num) (div_pos hy.1 hy1_pos)
  have hw_hi : y / (1 + y) < 1 / 2 := by
    rw [div_lt_div_iff₀ hy1_pos zero_lt_two]
    linarith [hy.2]
  have h1w_eq : 1 - y / (1 + y) = (1 + y)⁻¹ := by
    field_simp [hy1_pos.ne']
    ring
  have hw_mob : (y / (1 + y)) / (y / (1 + y) - 1) = -y := by
    have hden : y / (1 + y) - 1 ≠ 0 := by
      rw [div_sub_one hy1_pos.ne']
      exact div_ne_zero (by linarith) hy1_pos.ne'
    field_simp [hy1_pos.ne', hden]
    ring
  have hsub_x : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ α * (1 - x) ^ β * (x + y) ^ (α + (k : ℝ)) =
      (1 + y) ^ (α + (k : ℝ)) *
        ∫ u in (0 : ℝ)..1,
          u ^ ((β + 1) - 1) * (1 - u) ^ ((α + β + 2) - (β + 1) - 1) *
            (1 - (1 / (1 + y)) * u) ^ (-(-α - k)) := by
    have hsub_comp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ x ^ α * (1 - x) ^ β * (x + y) ^ (α + (k : ℝ))) 1 (a := 0) (b := 1)
    norm_num at hsub_comp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← hsub_comp, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1uy_pos : 0 < 1 - (1 / (1 + y)) * u := by
      rw [one_div, inv_mul_eq_div, sub_pos, div_lt_one hy1_pos]
      linarith [hu.2, hy.1]
    have hxy_eq : (1 - u) + y = (1 + y) * (1 - (1 / (1 + y)) * u) := by
      field_simp [hy1_pos.ne']
      ring
    rw [hxy_eq, Real.mul_rpow hy1_pos.le h1uy_pos.le]
    have hneg : α + (k : ℝ) = -(-α - k) := by ring
    have hβ1 : β = (β + 1) - 1 := by ring
    have hα1 : α = (α + β + 2) - (β + 1) - 1 := by ring
    conv_rhs => rw [← hneg, ← hβ1, ← hα1]
    ring
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (-α - k) (a := β + 1)
    (c := α + β + 2) (x := 1 / (1 + y)) (by linarith) (by linarith) hz_abs
  have hGβ1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGα1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGαβ2 : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hca_eq : α + β + 2 - (β + 1) = α + 1 := by ring
  rw [hca_eq] at heuler
  have hint_euler : ∫ u in (0 : ℝ)..1,
      u ^ ((β + 1) - 1) * (1 - u) ^ ((α + β + 2) - (β + 1) - 1) *
        (1 - (1 / (1 + y)) * u) ^ (-(-α - k)) =
      (Real.Gamma (β + 1) * Real.Gamma (α + 1) / Real.Gamma (α + β + 2)) *
        ordinaryHypergeometric (-α - k) (β + 1) (α + β + 2) (1 / (1 + y)) := by
    have hInt_congr :
        ∫ u in (0 : ℝ)..1,
            u ^ ((β + 1) - 1) * (1 - u) ^ ((α + β + 2) - (β + 1) - 1) *
              (1 - (1 / (1 + y)) * u) ^ (-(-α - k)) =
          ∫ t in (0 : ℝ)..1,
            t ^ ((β + 1) - 1) * (1 - t) ^ ((α + 1) - 1) *
              (1 - (1 / (1 + y)) * t) ^ (-(-α - k)) := by
      rw [hca_eq]
    rw [hInt_congr, ordinaryHypergeometric_symm (-α - k) (β + 1) (α + β + 2), heuler]
    field_simp [hGβ1, hGα1, hGαβ2]
  have hc1 : ∀ n : ℕ, (α + β + 2) + (n : ℝ) ≠ 0 := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hc1ab : ∀ m : ℤ, (α + β + 2) - (-α - k) - (β + 1) ≠ m := fun m hm ↦ by
    have h2αm : 2 * α = ((m - (k : ℤ) - 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact h2α _ h2αm
  have hconn := Real.ordinaryHypergeometric_connection_one_sub hc1 hc1ab hz_mem
  rw [h1y_sub] at hconn
  have hc_pf1 : ∀ n : ℕ, (-2 * α - k) + (n : ℝ) ≠ 0 := fun n hn ↦ by
    have h2αn : 2 * α = (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact h2α _ h2αn
  have hc_pf2 : ∀ n : ℕ, (2 * α + k + 2) + (n : ℝ) ≠ 0 := fun n hn ↦
    h2α (-((n : ℤ) + (k : ℤ) + 2)) (by push_cast; linarith)
  have hpf1 := Real.ordinaryHypergeometric_pfaff_transform (-α - k) (β + 1) hc_pf1 hw_lo hw_hi
  rw [h1w_eq, hw_mob, Real.inv_rpow hy1_pos.le, ← Real.rpow_neg hy1_pos.le, neg_neg] at hpf1
  have hpf2 := Real.ordinaryHypergeometric_pfaff_transform (α + 1) (2 * α + β + k + 2)
    hc_pf2 hw_lo hw_hi
  rw [ordinaryHypergeometric_symm (α + 1) (2 * α + β + k + 2), h1w_eq, hw_mob,
    Real.inv_rpow hy1_pos.le, ← Real.rpow_neg hy1_pos.le, neg_neg] at hpf2
  have hrew1 : (-α - k) + (β + 1) - (α + β + 2) + 1 = -2 * α - k := by ring
  have hrew2 : (α + β + 2) - (-α - k) - (β + 1) = 2 * α + k + 1 := by ring
  have hrew3 : (α + β + 2) - (-α - k) = 2 * α + β + k + 2 := by ring
  have hrew4 : (α + β + 2) - (β + 1) = α + 1 := by ring
  have hrew5 : (-2 * α - k) - (β + 1) = -1 - 2 * α - β - k := by ring
  have hrew6 : (2 * α + k + 2) - (2 * α + β + k + 2) = -β := by ring
  have hrew7 : 2 * α + k + 1 + 1 = 2 * α + k + 2 := by ring
  have hrew8 : (-α - k) + (β + 1) - (α + β + 2) = -2 * α - k - 1 := by ring
  have hrew9 : 2 + 2 * α + β + k = 2 * α + β + k + 2 := by ring
  have hrew10 : 2 + 2 * α + k = 2 * α + k + 2 := by ring
  rw [hrew1, hrew2, hrew3, hrew4, hrew7, hrew8] at hconn
  rw [hrew5] at hpf1
  rw [hrew6] at hpf2
  rw [hconn, hpf1, hpf2] at hint_euler
  rw [hsub_x, hint_euler]
  have hpow1 : (1 + y) ^ (α + (k : ℝ)) * (1 + y) ^ (-α - k) = 1 := by
    rw [← Real.rpow_add hy1_pos, show α + (k : ℝ) + (-α - k) = 0 by ring, Real.rpow_zero]
  have hpow2 : (1 + y) ^ (α + (k : ℝ)) *
      ((y / (1 + y)) ^ (2 * α + k + 1) * (1 + y) ^ (α + 1)) = y ^ (2 * α + k + 1) := by
    rw [Real.div_rpow hy.1.le hy1_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hy1_pos.le]
    calc (1 + y) ^ (α + (k : ℝ)) *
          (y ^ (2 * α + k + 1) * (1 + y) ^ (-(2 * α + k + 1)) * (1 + y) ^ (α + 1))
        = y ^ (2 * α + k + 1) *
            (((1 + y) ^ (α + (k : ℝ)) * (1 + y) ^ (-(2 * α + k + 1))) * (1 + y) ^ (α + 1)) := by
          ring
      _ = y ^ (2 * α + k + 1) *
            (1 + y) ^ ((α + (k : ℝ) + -(2 * α + k + 1)) + (α + 1)) := by
          rw [← Real.rpow_add hy1_pos, ← Real.rpow_add hy1_pos]
      _ = y ^ (2 * α + k + 1) := by
          rw [show (α + (k : ℝ) + -(2 * α + k + 1)) + (α + 1) = 0 by ring,
            Real.rpow_zero, mul_one]
  rw [hrew9, hrew10]
  calc (1 + y) ^ (α + (k : ℝ)) *
        ((Real.Gamma (β + 1) * Real.Gamma (α + 1) / Real.Gamma (α + β + 2)) *
          ((Real.Gamma (α + β + 2) * Real.Gamma (2 * α + k + 1) /
              (Real.Gamma (2 * α + β + k + 2) * Real.Gamma (α + 1))) *
            ((1 + y) ^ (-α - k) *
              ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y)) +
            (y / (1 + y)) ^ (2 * α + k + 1) *
              (Real.Gamma (α + β + 2) * Real.Gamma (-2 * α - k - 1) /
                (Real.Gamma (-α - k) * Real.Gamma (β + 1))) *
              ((1 + y) ^ (α + 1) *
                ordinaryHypergeometric (α + 1) (-β) (2 * α + k + 2) (-y))))
      = ((Real.Gamma (β + 1) * Real.Gamma (α + 1) / Real.Gamma (α + β + 2)) *
            (Real.Gamma (α + β + 2) * Real.Gamma (2 * α + k + 1) /
              (Real.Gamma (2 * α + β + k + 2) * Real.Gamma (α + 1)))) *
          (((1 + y) ^ (α + (k : ℝ)) * (1 + y) ^ (-α - k)) *
            ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y)) +
        ((Real.Gamma (β + 1) * Real.Gamma (α + 1) / Real.Gamma (α + β + 2)) *
            (Real.Gamma (α + β + 2) * Real.Gamma (-2 * α - k - 1) /
              (Real.Gamma (-α - k) * Real.Gamma (β + 1)))) *
          (((1 + y) ^ (α + (k : ℝ)) * ((y / (1 + y)) ^ (2 * α + k + 1) * (1 + y) ^ (α + 1))) *
            ordinaryHypergeometric (α + 1) (-β) (2 * α + k + 2) (-y)) := by ring
    _ = _ := by
        rw [hpow1, one_mul, hpow2]
        congr 1
        · congr 1; field_simp [hGα1, hGαβ2]
        · congr 1; field_simp [hGβ1, hGαβ2]

/-- Exact ${}_3F_2(-1)$ evaluation of the $k$-th double integral in Example 6.3
(`paper_arXiv.tex:1540-1547`) for $\alpha > -2/3$, $\beta > -1$, $2\alpha \notin \mathbb{Z}$,
and $\alpha + 2\beta + 2k + 2 > 0$. -/
theorem integral_Ioo_squareLinear_inner_eq_hypergeometric {α β : ℝ} (k : ℕ)
    (hα : -(2 / 3 : ℝ) < α) (hβ : -1 < β) (h2α : ∀ m : ℤ, 2 * α ≠ m)
    (hαβ : 0 < α + 2 * β + 2 * (k : ℝ) + 2) :
    (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
        ∫ p in unitSquareInterior,
          p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)) =
      squareLinearHypergeometricTerm α β k := by
  have hαβk : 0 < α + 2 * β + (k : ℝ) + 2 := by
    rcases k with _ | k'
    · simpa using hαβ
    · have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
      linarith
  have hc1 : ∀ n : ℕ, (-2 * α - k) + (n : ℝ) ≠ 0 := fun n hn ↦
    h2α ((n : ℤ) - (k : ℤ)) (by push_cast; linarith)
  have hc2 : ∀ n : ℕ, (2 + 2 * α + k) + (n : ℝ) ≠ 0 := fun n hn ↦
    h2α (-((n : ℤ) + (k : ℤ) + 2)) (by push_cast; linarith)
  have hhint : IntegrableOn
      (fun p : ℝ × ℝ ↦
        p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [← unitSquareInterior_def]
    exact integrableOn_unitSquareInterior_squareLinear_kernel hα hβ k
  have hfubini :
      ∫ p in unitSquareInterior,
          p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)) =
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ α * (1 - y) ^ β *
          ∫ x in Set.Ioo (0 : ℝ) 1, x ^ α * (1 - x) ^ β * (x + y) ^ (α + (k : ℝ)) := by
    rw [unitSquareInterior_def, Measure.volume_eq_prod, setIntegral_prod _ hhint]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    dsimp only
    rw [add_comm y x]
    ring
  have hslice_eq :
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ α * (1 - y) ^ β *
          ∫ x in Set.Ioo (0 : ℝ) 1, x ^ α * (1 - x) ^ β * (x + y) ^ (α + (k : ℝ)) =
        ∫ y in Set.Ioo (0 : ℝ) 1,
          ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
              (y ^ ((α + 1) - 1) * (1 - y) ^ ((β + 1) - 1) *
                ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y)) +
            (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
              (y ^ ((3 * α + k + 2) - 1) * (1 - y) ^ ((β + 1) - 1) *
                ordinaryHypergeometric (α + 1) (-β) (2 + 2 * α + k) (-y))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [integral_Ioo_squareLinear_slice k hα hβ h2α hy]
    have hy_a : y ^ α = y ^ ((α + 1) - 1) := by rw [add_sub_cancel_right]
    have hy_b : (1 - y) ^ β = (1 - y) ^ ((β + 1) - 1) := by rw [add_sub_cancel_right]
    have hy3 : y ^ α * y ^ (2 * α + k + 1) = y ^ ((3 * α + k + 2) - 1) := by
      rw [← Real.rpow_add hy.1]
      congr 1; ring
    calc y ^ α * (1 - y) ^ β *
          ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
              ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y) +
            (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
              (y ^ (2 * α + k + 1) *
                ordinaryHypergeometric (α + 1) (-β) (2 + 2 * α + k) (-y)))
        = (Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
            (y ^ α * (1 - y) ^ β *
              ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y)) +
          (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
            ((y ^ α * y ^ (2 * α + k + 1)) * (1 - y) ^ β *
              ordinaryHypergeometric (α + 1) (-β) (2 + 2 * α + k) (-y)) := by ring
      _ = _ := by rw [hy3, hy_a, hy_b]
  have hint1 : IntegrableOn
      (fun y : ℝ ↦ y ^ ((α + 1) - 1) * (1 - y) ^ ((β + 1) - 1) *
        ordinaryHypergeometric (-α - k) (-1 - 2 * α - β - k) (-2 * α - k) (-y))
      (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
      (by linarith) (by linarith) hc1 (by linarith)
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ y ^ ((3 * α + k + 2) - 1) * (1 - y) ^ ((β + 1) - 1) *
        ordinaryHypergeometric (α + 1) (-β) (2 + 2 * α + k) (-y))
      (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) hc2 (by linarith)
  have hev1 := integral_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
    (a := -α - k) (b := -1 - 2 * α - β - k) (c := -2 * α - k) (d := α + 1) (e := β + 1)
    (by linarith) (by linarith) hc1 (by linarith)
  have hev2 := integral_Ioo_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_neg
    (a := α + 1) (b := -β) (c := 2 + 2 * α + k) (d := 3 * α + k + 2) (e := β + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) hc2 (by linarith)
  have hsum12 : (α + 1) + (β + 1) = α + β + 2 := by ring
  have hsum34 : (3 * α + k + 2) + (β + 1) = 3 * α + β + k + 3 := by ring
  rw [hsum12] at hev1
  rw [hsum34] at hev2
  rw [hfubini, hslice_eq,
    integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul, hev1, hev2, squareLinearHypergeometricTerm_def]
  ring

/-- Unconditional ${}_3F_2(-1)$ `HasSum` expansion of `bivariateCigf squareLinearPdfMeasure α β`
for $\alpha > -2/3$, $\beta > -2/3$, and $2\alpha \notin \mathbb{Z}$ (Example 6.3). -/
theorem hasSum_bivariateCigf_squareLinearPdfMeasure_hypergeometric {α β : ℝ}
    (hα : -(2 / 3 : ℝ) < α) (hβ : -(2 / 3 : ℝ) < β) (h2α : ∀ m : ℤ, 2 * α ≠ m) :
    HasSum (squareLinearHypergeometricTerm α β) (bivariateCigf squareLinearPdfMeasure α β) := by
  refine (hasSum_bivariateCigf_squareLinearPdfMeasure hα hβ).congr_fun fun k ↦ ?_
  exact (integral_Ioo_squareLinear_inner_eq_hypergeometric k hα (by linarith) h2α
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).symm

/-- Partial-sum convergence of the ${}_3F_2(-1)$ expansion of
`bivariateCigf squareLinearPdfMeasure α β` on $\alpha > -2/3$, $\beta > -1$,
$\alpha + 2\beta + 2 > 0$, and $2\alpha \notin \mathbb{Z}$ (Example 6.3). -/
theorem tendsto_sum_bivariateCigf_squareLinearPdfMeasure_hypergeometric {α β : ℝ}
    (hα : -(2 / 3 : ℝ) < α) (hβ : -1 < β) (h2α : ∀ m : ℤ, 2 * α ≠ m)
    (hαβ : 0 < α + 2 * β + 2) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, squareLinearHypergeometricTerm α β k)
      atTop (𝓝 (bivariateCigf squareLinearPdfMeasure α β)) := by
  refine (tendsto_sum_bivariateCigf_squareLinearPdfMeasure hα hβ).congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_Ioo_squareLinear_inner_eq_hypergeometric k hα hβ h2α
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

end Example63Hypergeometric

/-! ### 3. Counterexamples Refuting the Printed ${}_3F_2(-1)$ Parameters (`paper_arXiv.tex:1543,
  1545`) -/

section Printed3F2Errata

/-- Printed $k$-th hypergeometric series term from Example 6.3
(`paper_arXiv.tex:1541-1546`), containing `-α + β + 2` in place
of `α + β + 2` in the first ${}_3F_2$ and `3 * α + β + 3` in place of `3 * α + β + k + 3` in the
second ${}_3F_2$. -/
noncomputable def printedSquareLinearHypergeometricTerm (α β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
    ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
        ProbabilityTheory.beta (α + 1) (β + 1) *
        Hypergeometric.generalized
          ![-α - k, -1 - 2 * α - β - k, α + 1] ![-2 * α - k, -α + β + 2] (-1 : ℝ) +
      (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
        ProbabilityTheory.beta (3 * α + k + 2) (β + 1) *
        Hypergeometric.generalized
          ![α + 1, -β, 3 * α + k + 2] ![2 + 2 * α + k, 3 * α + β + 3] (-1 : ℝ))

/-- Definitional expansion of `printedSquareLinearHypergeometricTerm`. -/
theorem printedSquareLinearHypergeometricTerm_def (α β : ℝ) (k : ℕ) :
    printedSquareLinearHypergeometricTerm α β k =
      (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
        ((Real.Gamma (β + 1) * Real.Gamma (2 * α + k + 1) / Real.Gamma (2 + 2 * α + β + k)) *
            ProbabilityTheory.beta (α + 1) (β + 1) *
            Hypergeometric.generalized
              ![-α - k, -1 - 2 * α - β - k, α + 1] ![-2 * α - k, -α + β + 2] (-1 : ℝ) +
          (Real.Gamma (α + 1) * Real.Gamma (-2 * α - k - 1) / Real.Gamma (-α - k)) *
            ProbabilityTheory.beta (3 * α + k + 2) (β + 1) *
            Hypergeometric.generalized
              ![α + 1, -β, 3 * α + k + 2] ![2 + 2 * α + k, 3 * α + β + 3] (-1 : ℝ)) := by
  rfl

private lemma alternating_range_even_bounds {a : ℕ → ℝ}
    (ha_anti : ∀ k, a (k + 1) ≤ a k) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ≤ a 0 - a (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ]
    rw [heven, hodd, one_mul, neg_one_mul]
    have h1 := ha_anti (2 * m)
    have h2 := ha_anti (2 * m + 1)
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma alternating_tsum_bounds {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_anti : ∀ k, a (k + 1) ≤ a k)
    (hs : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) :
    a 0 - a 1 ≤ (∑' k : ℕ, (-1 : ℝ) ^ k * a k) ∧
      (∑' k : ℕ, (-1 : ℝ) ^ k * a k) ≤ a 0 := by
  have ht0 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k)
      atTop (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k * a k)) :=
    hs.hasSum.tendsto_sum_nat.comp
      (tendsto_natCast_atTop_iff.mp (by
        have h : Tendsto (fun m : ℕ ↦ (2 : ℝ) * m) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
        simpa using h))
  have ht : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k)
      atTop (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k * a k)) :=
    ht0.comp (tendsto_add_atTop_nat 1)
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun m ↦ ?_, ?_⟩
  · have hsplit :
        ∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k =
          (a 0 - a 1) + ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a (k + 2) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_mul, pow_one, neg_one_mul]
      have hcongr : ∑ x ∈ Finset.range (2 * m), (-1 : ℝ) ^ (2 + x) * a (2 + x) =
          ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a (k + 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, add_comm 2 k]
      rw [hcongr]
      ring
    have ha2_anti : ∀ k, (fun j ↦ a (j + 2)) (k + 1) ≤ (fun j ↦ a (j + 2)) k :=
      fun k ↦ ha_anti (k + 2)
    have htail := (@alternating_range_even_bounds (fun j ↦ a (j + 2)) ha2_anti m).1
    linarith [hsplit, htail]
  · exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds fun m ↦
      (alternating_range_even_bounds ha_anti (m + 1)).2.trans
        (sub_le_self _ (ha_nn (2 * (m + 1))))

private lemma three_two_pochhammer_ne_zero {b₂ : ℝ} (hb₂ : 0 < b₂) (k : ℕ) (j : Fin 2) :
    (ascPochhammer ℝ (k + 1)).eval ((![-(2 / 3 : ℝ), b₂] : Fin 2 → ℝ) j) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨n, _, hn⟩
  fin_cases j
  · change (n : ℝ) = -(-(2 / 3 : ℝ)) at hn
    have hn3 : (3 * (n : ℤ) : ℤ) = 2 := by
      exact_mod_cast (by linarith : (3 : ℝ) * n = 2)
    omega
  · change (n : ℝ) = -b₂ at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma summable_three_two_neg_one_of_pos {b₂ : ℝ} (hb₂ : 0 < b₂) :
    Summable (Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
      ![-(2 / 3 : ℝ), b₂] (-1 : ℝ)) := by
  let a : Fin 3 → ℝ := ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
  let b : Fin 2 → ℝ := ![-(2 / 3 : ℝ), b₂]
  have hnb : Hypergeometric.NonResonantLower (Complex.ofReal ∘ b) := by
    intro j m hm
    fin_cases j
    · have h0C : ((-(2 / 3 : ℝ) + (m : ℝ) : ℝ) : ℂ) = 0 := by
        simpa [b] using hm
      have h0 : -(2 / 3 : ℝ) + (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0C
      have hm3 : (3 * (m : ℤ) : ℤ) = 2 := by
        exact_mod_cast (by linarith : (3 : ℝ) * m = 2)
      omega
    · have h0C : ((b₂ + (m : ℝ) : ℝ) : ℂ) = 0 := by
        simpa [b] using hm
      have h0 : b₂ + (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0C
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hre : 0 < ((∑ j : Fin 2, (Complex.ofReal ∘ b) j) -
      ∑ i : Fin 3, (Complex.ofReal ∘ a) i).re := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Function.comp_apply, Complex.sub_re,
      Complex.add_re, Complex.ofReal_re, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hsC := Hypergeometric.summable_norm_generalizedCoeff_one (by decide : 3 = 2 + 1)
    (Complex.ofReal ∘ a) hnb hre
  refine Summable.of_norm ?_
  refine hsC.congr fun k ↦ ?_
  have hmap : ((Hypergeometric.generalizedCoeff a b 1 k : ℝ) : ℂ) =
      Hypergeometric.generalizedCoeff (Complex.ofReal ∘ a) (Complex.ofReal ∘ b) 1 k := by
    simpa only [Complex.coe_algebraMap, map_one] using
      Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b 1 k
  rw [← hmap, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Hypergeometric.generalizedCoeff_eq_mul_pow a b (-1 : ℝ) k, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, mul_one]

private lemma three_two_tail_terms_nonneg_antitone {b₂ : ℝ} (hb₂ : 5 / 3 ≤ b₂) :
    let t := Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
      ![-(2 / 3 : ℝ), b₂] (-1 : ℝ)
    (∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ m * t (m + 2)) ∧
      (∀ m : ℕ, (-1 : ℝ) ^ (m + 1) * t (m + 3) ≤ (-1 : ℝ) ^ m * t (m + 2)) := by
  intro t
  let a : Fin 3 → ℝ := ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
  let b : Fin 2 → ℝ := ![-(2 / 3 : ℝ), b₂]
  have hb₂_pos : 0 < b₂ := by linarith
  have hb_poch : ∀ k : ℕ, ∀ j : Fin 2, (ascPochhammer ℝ (k + 1)).eval (b j) ≠ 0 :=
    three_two_pochhammer_ne_zero hb₂_pos
  have ht2 : 0 ≤ t 2 := by
    have ht0 : t 0 = 1 := Hypergeometric.generalizedCoeff_zero _ _ _
    have hfac1 : ((0 + 1 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    have hfac2 : ((1 + 1 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    have ht1 : t 1 = 10 / (9 * b₂) := by
      change Hypergeometric.generalizedCoeff a b (-1) 1 = 10 / (9 * b₂)
      rw [Hypergeometric.generalizedCoeff_succ a b (-1) 0 hfac1 (hb_poch 0),
        Hypergeometric.generalizedCoeff_zero]
      simp only [Fin.prod_univ_three, Fin.prod_univ_two, a, b, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Nat.cast_zero, add_zero]
      field_simp [hb₂_pos.ne']
      ring
    have ht2_eq : t 2 = (140 : ℝ) / (81 * b₂ * (b₂ + 1)) := by
      change Hypergeometric.generalizedCoeff a b (-1) 2 = _
      rw [Hypergeometric.generalizedCoeff_succ a b (-1) 1 hfac2 (hb_poch 1)]
      change _ * t 1 = _
      rw [ht1]
      simp only [Fin.prod_univ_three, Fin.prod_univ_two, a, b, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_one]
      field_simp [hb₂_pos.ne', (by linarith : b₂ + 1 ≠ 0)]
      ring
    rw [ht2_eq]
    positivity
  have hstep : ∀ m : ℕ, (-1 : ℝ) ^ (m + 1) * t (m + 3) =
      ((((-1 / 3 + (m + 2 : ℝ)) * (-5 / 3 + (m + 2 : ℝ)) * (4 / 3 + (m + 2 : ℝ))) /
        ((m + 3 : ℝ) * ((-2 / 3 + (m + 2 : ℝ)) * (b₂ + (m + 2 : ℝ))))) *
        ((-1 : ℝ) ^ m * t (m + 2))) := by
    intro m
    have hfac : (((m + 2) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsuc := Hypergeometric.generalizedCoeff_succ a b (-1) (m + 2) hfac (hb_poch (m + 2))
    change (-1 : ℝ) ^ (m + 1) * t ((m + 2) + 1) = _
    rw [show t ((m + 2) + 1) = Hypergeometric.generalizedCoeff a b (-1) ((m + 2) + 1) from rfl,
      hsuc, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_add, Nat.cast_ofNat]
    rw [pow_succ]
    change _ = _ * ((-1 : ℝ) ^ m * Hypergeometric.generalizedCoeff a b (-1) (m + 2))
    ring
  have hratio_bounds : ∀ m : ℕ,
      0 ≤ ((-1 / 3 + (m + 2 : ℝ)) * (-5 / 3 + (m + 2 : ℝ)) * (4 / 3 + (m + 2 : ℝ))) /
          ((m + 3 : ℝ) * ((-2 / 3 + (m + 2 : ℝ)) * (b₂ + (m + 2 : ℝ)))) ∧
        ((-1 / 3 + (m + 2 : ℝ)) * (-5 / 3 + (m + 2 : ℝ)) * (4 / 3 + (m + 2 : ℝ))) /
          ((m + 3 : ℝ) * ((-2 / 3 + (m + 2 : ℝ)) * (b₂ + (m + 2 : ℝ)))) ≤ 1 := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ha1_pos : 0 < -1 / 3 + (m + 2 : ℝ) := by linarith
    have ha2_pos : 0 < -5 / 3 + (m + 2 : ℝ) := by linarith
    have ha3_pos : 0 < 4 / 3 + (m + 2 : ℝ) := by linarith
    have hb0_pos : 0 < (m + 3 : ℝ) := by linarith
    have hb1_pos : 0 < -2 / 3 + (m + 2 : ℝ) := by linarith
    have hb2_pos : 0 < b₂ + (m + 2 : ℝ) := by linarith
    have hden_pos : 0 < (m + 3 : ℝ) * ((-2 / 3 + (m + 2 : ℝ)) * (b₂ + (m + 2 : ℝ))) :=
      mul_pos hb0_pos (mul_pos hb1_pos hb2_pos)
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg ha1_pos.le ha2_pos.le) ha3_pos.le) hden_pos.le, ?_⟩
    rw [div_le_one hden_pos, mul_assoc]
    exact mul_le_mul (by linarith)
      (mul_le_mul (by linarith) (by linarith) ha3_pos.le hb1_pos.le)
      (mul_nonneg ha2_pos.le ha3_pos.le) hb0_pos.le
  have hnn : ∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ m * t (m + 2) := fun m ↦ by
    induction m with
    | zero => simpa using ht2
    | succ m ih =>
      rw [hstep m]
      exact mul_nonneg (hratio_bounds m).1 ih
  refine ⟨hnn, fun m ↦ ?_⟩
  rw [hstep m]
  exact mul_le_of_le_one_left (hnn m) (hratio_bounds m).2

/-- Counterexample refuting the printed first ${}_3F_2(-1)$ fifth parameter $-\alpha + \beta + 2$
(`paper_arXiv.tex:1543`, vs. true $\alpha + \beta + 2$) at $(\alpha, \beta) = (1 / 3, 0)$:
both series reduce to their $k = 0$ term and the second ${}_3F_2(-1)$ factor equals $1$, yet the
true CIGF equals `squareLinearHypergeometricTerm (1 / 3) 0 0` and is strictly smaller than the
printed formula `printedSquareLinearHypergeometricTerm (1 / 3) 0 0`. -/
theorem erratum_example63_printed_first_3F2_ne :
    bivariateCigf squareLinearPdfMeasure (1 / 3) 0 =
        squareLinearHypergeometricTerm (1 / 3) 0 0 ∧
      HasSum (printedSquareLinearHypergeometricTerm (1 / 3) 0)
        (printedSquareLinearHypergeometricTerm (1 / 3) 0 0) ∧
      bivariateCigf squareLinearPdfMeasure (1 / 3) 0 <
        printedSquareLinearHypergeometricTerm (1 / 3) 0 0 := by
  have h2α : ∀ m : ℤ, 2 * (1 / 3 : ℝ) ≠ m := fun m hm ↦ by
    have hm3 : (3 * m : ℤ) = 2 := by exact_mod_cast (by linarith : (3 : ℝ) * m = 2)
    omega
  have hsum_rep := hasSum_bivariateCigf_squareLinearPdfMeasure_hypergeometric
    (α := (1 / 3 : ℝ)) (β := (0 : ℝ)) (by norm_num) (by norm_num) h2α
  have hrep_eq : bivariateCigf squareLinearPdfMeasure (1 / 3) 0 =
      squareLinearHypergeometricTerm (1 / 3) 0 0 := by
    rw [← hsum_rep.tsum_eq, tsum_eq_single 0]
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    simp [squareLinearHypergeometricTerm_def]
  have hprt_sum : HasSum (printedSquareLinearHypergeometricTerm (1 / 3) 0)
      (printedSquareLinearHypergeometricTerm (1 / 3) 0 0) := by
    refine hasSum_single 0 fun k hk ↦ ?_
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    simp [printedSquareLinearHypergeometricTerm_def]
  have hsecond1 : Hypergeometric.generalized
      ![(1 / 3 : ℝ) + 1, -0, 3 * (1 / 3) + (0 : ℕ) + 2]
      ![2 + 2 * (1 / 3) + (0 : ℕ), 3 * (1 / 3) + 0 + (0 : ℕ) + 3] (-1 : ℝ) = 1 :=
    Hypergeometric.generalized_eq_one_of_upper_zero _ (-1 : ℝ) (i₀ := 1) (by simp)
  have hsecond2 : Hypergeometric.generalized
      ![(1 / 3 : ℝ) + 1, -0, 3 * (1 / 3) + (0 : ℕ) + 2]
      ![2 + 2 * (1 / 3) + (0 : ℕ), 3 * (1 / 3) + 0 + 3] (-1 : ℝ) = 1 :=
    Hypergeometric.generalized_eq_one_of_upper_zero _ (-1 : ℝ) (i₀ := 1) (by simp)
  have hrep_le : Hypergeometric.generalized
      ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
      ![-2 * (1 / 3) - (0 : ℕ), 1 / 3 + 0 + 2] (-1 : ℝ) ≤ 107 / 63 := by
    have hpar1 : (![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1] :
        Fin 3 → ℝ) = ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3] := by
      funext i; fin_cases i <;> norm_num
    have hpar2 : (![-2 * (1 / 3 : ℝ) - (0 : ℕ), 1 / 3 + 0 + 2] : Fin 2 → ℝ) =
        ![-(2 / 3 : ℝ), 7 / 3] := by
      funext j; fin_cases j <;> norm_num
    rw [hpar1, hpar2, Hypergeometric.generalized_def]
    let t := Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
      ![-(2 / 3 : ℝ), 7 / 3] (-1 : ℝ)
    have hsumm : Summable t := summable_three_two_neg_one_of_pos (by norm_num)
    have htsum_eq : ∑' n : ℕ, t n = t 0 + t 1 + ∑' m : ℕ, t (m + 2) := by
      rw [← hsumm.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have ht_tail := three_two_tail_terms_nonneg_antitone (b₂ := 7 / 3) (by norm_num)
    have hsumm_tail : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t (m + 2))) := by
      refine (hsumm.comp_injective (add_left_injective 2)).congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    have hbd := (alternating_tsum_bounds ht_tail.1 ht_tail.2 hsumm_tail).2
    have htail_eq : (∑' m : ℕ, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t (m + 2))) =
        ∑' m : ℕ, t (m + 2) := by
      refine tsum_congr fun m ↦ ?_
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    rw [htail_eq] at hbd
    have ht0 : t 0 = 1 := Hypergeometric.generalizedCoeff_zero _ _ _
    have h12 : t 1 = 10 / 21 ∧ t 2 = 2 / 9 := by
      have hb_poch : ∀ k : ℕ, ∀ j : Fin 2,
          (ascPochhammer ℝ (k + 1)).eval ((![-(2 / 3 : ℝ), 7 / 3] : Fin 2 → ℝ) j) ≠ 0 :=
        three_two_pochhammer_ne_zero (b₂ := 7 / 3) (by norm_num)
      have ht1 : t 1 = 10 / 21 := by
        change Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
          ![-(2 / 3 : ℝ), 7 / 3] (-1 : ℝ) 1 = 10 / 21
        rw [Hypergeometric.generalizedCoeff_succ _ _ (-1) 0 (by norm_num) (hb_poch 0),
          Hypergeometric.generalizedCoeff_zero, Fin.prod_univ_three, Fin.prod_univ_two]
        norm_num
      have ht2 : t 2 = 2 / 9 := by
        change Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
          ![-(2 / 3 : ℝ), 7 / 3] (-1 : ℝ) 2 = 2 / 9
        rw [Hypergeometric.generalizedCoeff_succ _ _ (-1) 1 (by norm_num) (hb_poch 1)]
        change _ * t 1 = 2 / 9
        rw [ht1, Fin.prod_univ_three, Fin.prod_univ_two]
        norm_num
      exact ⟨ht1, ht2⟩
    have h_a0 : ((-1 : ℝ) ^ 0 * t (0 + 2)) = 2 / 9 := by simp [h12.2]
    linarith [htsum_eq, hbd, ht0, h12.1, h_a0]
  have hprt_ge : 7151 / 3564 ≤ Hypergeometric.generalized
      ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
      ![-2 * (1 / 3) - (0 : ℕ), -(1 / 3) + 0 + 2] (-1 : ℝ) := by
    have hpar1 : (![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1] :
        Fin 3 → ℝ) = ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3] := by
      funext i; fin_cases i <;> norm_num
    have hpar2 : (![-2 * (1 / 3 : ℝ) - (0 : ℕ), -(1 / 3) + 0 + 2] : Fin 2 → ℝ) =
        ![-(2 / 3 : ℝ), 5 / 3] := by
      funext j; fin_cases j <;> norm_num
    rw [hpar1, hpar2, Hypergeometric.generalized_def]
    let t := Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
      ![-(2 / 3 : ℝ), 5 / 3] (-1 : ℝ)
    have hsumm : Summable t := summable_three_two_neg_one_of_pos (by norm_num)
    have htsum_eq : ∑' n : ℕ, t n = t 0 + t 1 + ∑' m : ℕ, t (m + 2) := by
      rw [← hsumm.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have ht_tail := three_two_tail_terms_nonneg_antitone (b₂ := 5 / 3) (by norm_num)
    have hsumm_tail : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t (m + 2))) := by
      refine (hsumm.comp_injective (add_left_injective 2)).congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    have hbd := (alternating_tsum_bounds ht_tail.1 ht_tail.2 hsumm_tail).1
    have htail_eq : (∑' m : ℕ, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t (m + 2))) =
        ∑' m : ℕ, t (m + 2) := by
      refine tsum_congr fun m ↦ ?_
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    rw [htail_eq] at hbd
    have ht0 : t 0 = 1 := Hypergeometric.generalizedCoeff_zero _ _ _
    have h123 : t 1 = 2 / 3 ∧ t 2 = 7 / 18 ∧ t 3 = -(175 / 3564) := by
      have hb_poch : ∀ k : ℕ, ∀ j : Fin 2,
          (ascPochhammer ℝ (k + 1)).eval ((![-(2 / 3 : ℝ), 5 / 3] : Fin 2 → ℝ) j) ≠ 0 :=
        three_two_pochhammer_ne_zero (b₂ := 5 / 3) (by norm_num)
      have ht1 : t 1 = 2 / 3 := by
        change Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
          ![-(2 / 3 : ℝ), 5 / 3] (-1 : ℝ) 1 = 2 / 3
        rw [Hypergeometric.generalizedCoeff_succ _ _ (-1) 0 (by norm_num) (hb_poch 0),
          Hypergeometric.generalizedCoeff_zero, Fin.prod_univ_three, Fin.prod_univ_two]
        norm_num
      have ht2 : t 2 = 7 / 18 := by
        change Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
          ![-(2 / 3 : ℝ), 5 / 3] (-1 : ℝ) 2 = 7 / 18
        rw [Hypergeometric.generalizedCoeff_succ _ _ (-1) 1 (by norm_num) (hb_poch 1)]
        change _ * t 1 = 7 / 18
        rw [ht1, Fin.prod_univ_three, Fin.prod_univ_two]
        norm_num
      have ht3 : t 3 = -(175 / 3564) := by
        change Hypergeometric.generalizedCoeff ![-(1 / 3 : ℝ), -(5 / 3), 4 / 3]
          ![-(2 / 3 : ℝ), 5 / 3] (-1 : ℝ) 3 = -(175 / 3564)
        rw [Hypergeometric.generalizedCoeff_succ _ _ (-1) 2 (by norm_num) (hb_poch 2)]
        change _ * t 2 = -(175 / 3564)
        rw [ht2, Fin.prod_univ_three, Fin.prod_univ_two]
        norm_num
      exact ⟨ht1, ht2, ht3⟩
    have h_a01 : ((-1 : ℝ) ^ 0 * t (0 + 2)) - ((-1 : ℝ) ^ 1 * t (1 + 2)) =
        7 / 18 - 175 / 3564 := by
      simp [h123.2.1, h123.2.2]
    linarith [htsum_eq, hbd, ht0, h123.1, h_a01]
  have hF_lt :
      Hypergeometric.generalized
          ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
          ![-2 * (1 / 3) - (0 : ℕ), 1 / 3 + 0 + 2] (-1 : ℝ) <
        Hypergeometric.generalized
          ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
          ![-2 * (1 / 3) - (0 : ℕ), -(1 / 3) + 0 + 2] (-1 : ℝ) := by
    linarith
  have hpref_pos : 0 < (1 / 2 : ℝ) ^ ((1 / 3 : ℝ) + (0 : ℕ)) * Ring.choose (0 : ℝ) 0 *
      ((Real.Gamma (0 + 1) * Real.Gamma (2 * (1 / 3) + (0 : ℕ) + 1) /
          Real.Gamma (2 + 2 * (1 / 3) + 0 + (0 : ℕ))) *
        ProbabilityTheory.beta (1 / 3 + 1) (0 + 1)) := by
    simp only [Nat.cast_zero, add_zero, Ring.choose_zero_right, mul_one]
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num)))
        (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)))
  have hdiff_pos : 0 < printedSquareLinearHypergeometricTerm (1 / 3) 0 0 -
      squareLinearHypergeometricTerm (1 / 3) 0 0 := by
    rw [printedSquareLinearHypergeometricTerm_def, squareLinearHypergeometricTerm_def,
      hsecond1, hsecond2]
    have hsub_eq :
        (1 / 2 : ℝ) ^ ((1 / 3 : ℝ) + (0 : ℕ)) * Ring.choose (0 : ℝ) 0 *
            ((Real.Gamma (0 + 1) * Real.Gamma (2 * (1 / 3) + (0 : ℕ) + 1) /
                Real.Gamma (2 + 2 * (1 / 3) + 0 + (0 : ℕ))) *
              ProbabilityTheory.beta (1 / 3 + 1) (0 + 1) *
              Hypergeometric.generalized
                ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
                ![-2 * (1 / 3) - (0 : ℕ), -(1 / 3) + 0 + 2] (-1 : ℝ) +
              (Real.Gamma (1 / 3 + 1) * Real.Gamma (-2 * (1 / 3) - (0 : ℕ) - 1) /
                  Real.Gamma (-(1 / 3) - (0 : ℕ))) *
                ProbabilityTheory.beta (3 * (1 / 3) + (0 : ℕ) + 2) (0 + 1) * 1) -
          (1 / 2 : ℝ) ^ ((1 / 3 : ℝ) + (0 : ℕ)) * Ring.choose (0 : ℝ) 0 *
            ((Real.Gamma (0 + 1) * Real.Gamma (2 * (1 / 3) + (0 : ℕ) + 1) /
                Real.Gamma (2 + 2 * (1 / 3) + 0 + (0 : ℕ))) *
              ProbabilityTheory.beta (1 / 3 + 1) (0 + 1) *
              Hypergeometric.generalized
                ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
                ![-2 * (1 / 3) - (0 : ℕ), 1 / 3 + 0 + 2] (-1 : ℝ) +
              (Real.Gamma (1 / 3 + 1) * Real.Gamma (-2 * (1 / 3) - (0 : ℕ) - 1) /
                  Real.Gamma (-(1 / 3) - (0 : ℕ))) *
                ProbabilityTheory.beta (3 * (1 / 3) + (0 : ℕ) + 2) (0 + 1) * 1) =
          (1 / 2 : ℝ) ^ ((1 / 3 : ℝ) + (0 : ℕ)) * Ring.choose (0 : ℝ) 0 *
            ((Real.Gamma (0 + 1) * Real.Gamma (2 * (1 / 3) + (0 : ℕ) + 1) /
                Real.Gamma (2 + 2 * (1 / 3) + 0 + (0 : ℕ))) *
              ProbabilityTheory.beta (1 / 3 + 1) (0 + 1)) *
            (Hypergeometric.generalized
                ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
                ![-2 * (1 / 3) - (0 : ℕ), -(1 / 3) + 0 + 2] (-1 : ℝ) -
              Hypergeometric.generalized
                ![-(1 / 3 : ℝ) - (0 : ℕ), -1 - 2 * (1 / 3) - 0 - (0 : ℕ), 1 / 3 + 1]
                ![-2 * (1 / 3) - (0 : ℕ), 1 / 3 + 0 + 2] (-1 : ℝ)) := by
      ring
    rw [hsub_eq]
    exact mul_pos hpref_pos (sub_pos.mpr hF_lt)
  exact ⟨hrep_eq, hprt_sum, hrep_eq ▸ sub_pos.mp hdiff_pos⟩

/-- Counterexample refuting the printed second ${}_3F_2(-1)$ fifth parameter $3\alpha + \beta + 3$
(`paper_arXiv.tex:1545`, missing $+ k$ vs. true $3\alpha + \beta + k + 3$) at
$(\alpha, \beta, k) = (1 / 3, 1, 1)$: because $-\beta = -1$, both ${}_3F_2(-1)$ series terminate
at degree $1$ and evaluate to $41/33 \neq 71/55$. -/
theorem erratum_example63_printed_second_3F2_ne :
    Hypergeometric.generalized
        ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
        ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + (1 : ℕ) + 3] (-1 : ℝ) = 41 / 33 ∧
      Hypergeometric.generalized
        ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
        ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + 3] (-1 : ℝ) = 71 / 55 ∧
      Hypergeometric.generalized
          ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
          ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + (1 : ℕ) + 3] (-1 : ℝ) ≠
        Hypergeometric.generalized
          ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
          ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + 3] (-1 : ℝ) := by
  have h1 : Hypergeometric.generalized
      ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
      ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + (1 : ℕ) + 3] (-1 : ℝ) = 41 / 33 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 1) _ (-1 : ℝ)
        (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three, Fin.prod_univ_two]
    norm_num
  have h2 : Hypergeometric.generalized
      ![(1 / 3 : ℝ) + 1, -1, 3 * (1 / 3) + (1 : ℕ) + 2]
      ![2 + 2 * (1 / 3) + (1 : ℕ), 3 * (1 / 3) + 1 + 3] (-1 : ℝ) = 71 / 55 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 1) _ (-1 : ℝ)
        (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three, Fin.prod_univ_two]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Printed3F2Errata

end Papers.arxiv_2307_14290
