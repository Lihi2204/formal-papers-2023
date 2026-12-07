module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.Bivariate
public import Papers.arxiv_2307_14290.BivariateSquareExample
public import Papers.arxiv_2307_14290.Defs
public import Papers.arxiv_2307_14290.Distributions
public import Papers.arxiv_2307_14290.ErlangExamples
public import Papers.arxiv_2307_14290.GeneralizedGini
public import Papers.arxiv_2307_14290.Inequalities
public import Papers.arxiv_2307_14290.Reliability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Statement Refutations and Counterexamples

Formalizes rigorous, `sorry`-free counterexamples and refutations on genuine probability measures
(under standard Lean axioms only) for statement discrepancies confirmed in
`paper_arXiv.tex` (`arXiv:2307.14290v2`):

1. **Example 2.1 (`paper_arXiv.tex:337`)**: $D_X$ for $\mathrm{Erlang}(2, \lambda)$ is
   $(-1/2, \infty) \times (0, \infty)$, not $\{(\alpha, \beta) : \beta \in \mathbb{R} \setminus
   \mathbb{Z}_0^-\}$.
2. **Table 2, Row 3 (`paper_arXiv.tex:721`)**: $D_{X,\theta}$ for $\mathrm{Power}(\theta)$ is
   $(-1, 1/\theta)$, not $(-1/\theta, 1/\theta)$.
3. **Table 2, Row 5 (`paper_arXiv.tex:725`)**: $G_X(\alpha, \beta)$ for $\mathrm{Laplace}(0,
   \lambda)$ has factor $\lambda$ (not $\lambda/2$) and second Beta term $B(1/2; \beta, \alpha + 1)$
   (not $B(1/2; \alpha + 1, \beta)$).
4. **Section 5 dispersive-order display (`paper_arXiv.tex:1264`)**: dispersive order requires
   $F^{-1}(v) - F^{-1}(u) \le G^{-1}(v) - G^{-1}(u)$, not $\ge$.
5. **Section 5 weighted $\mathbf{q}$-Gini affine properties (`paper_arXiv.tex:1342–1343`)**:
   Properties 1–2 fail when $T$ is held fixed even with non-empty support intersection $\Delta \ne
   \emptyset$ (and positive scaling has factor $1$, not $\gamma$, even when both $X$ and $T$ are
   scaled).
6. **Theorems 5.2–5.3 (`paper_arXiv.tex:1347–1399`)**:
   - No probability measure on $\mathbb{R}$ admits a globally monotone or globally antitone
     nonnegative density (`not_exists_monotone_prob_density`, `not_exists_antitone_prob_density`).
   - Theorem 5.2(ii) fails if $f_T$ is assumed decreasing only on $\mathrm{supp}(T)$ rather than
     across $(\mathcal{S}_X \cup \mathcal{S}_Y) \cap (-\infty, r)$.
   - Combining Theorem 5.2's same-support clause with dispersive order and monotone/antitone $f_T$
     on the support collapses ($\mu = \nu$ on bounded support or $\nu_T(\mathcal{S}_X) = 0$ and
     $\hat{G}_X = \hat{G}_Y = 0$ on unbounded support: `erratum_theorem52_i_sameSupport_collapse`,
     `erratum_theorem52_ii_sameSupport_collapse`).
   - **Key refutation of Theorem 5.3(ii)**: $X \le_d Y$ with $r_X = r_Y < \infty$ implies
     $R_{k,n}^Y \le R_{k,n}^X$ (`stressStrengthReliability_le_of_dispersiveLe_upper`), NOT
     $R_{k,n}^X \le R_{k,n}^Y$, refuted both for common support $(-\infty, 0)$ with strictly
     decreasing $f_T$ on its support and for bounded supports satisfying all hypotheses of
     Theorem 5.2(ii).
7. **Example 6.3 (`paper_arXiv.tex:1550`)**: $D_{(X,Y)}$ for $f(x, y) = x + y$ on $[0, 1]^2$ is
   $(-2/3, \infty) \times (-1, \infty)$, not $(\mathbb{R} \setminus \mathbb{Z}_0^-)^2$.
8. **Propositions 2.1–2.3 and Remark 2.4 (`paper_arXiv.tex:471–612`)**: Pointwise membership
   $(0, 1) \in D_X$ (resp. $(1, 0) \in D_X$) does NOT suffice for differentiating
   $\beta \mapsto G_X(0, \beta)$ (resp. $\alpha \mapsto G_X(\alpha, 0)$) at $1$, justifying the
   sharp interior-margin condition $(0, 1 - \varepsilon) \in D_X$ (resp. $(1 - \varepsilon, 0) \in
   D_X$) for some $\varepsilon > 0$. Witnessed by `tailCubeLogMeasure` ($\overline{F}(x) =
   \frac{e}{x (\log x)^3}$ on $[e, \infty)$) and its reflection `tailCubeLogMeasure.map Neg.neg`.
9. **Corollary 3.1(ii) (`paper_arXiv.tex:801–804`)**: For any law supported on $(0, +\infty)$,
   $D_X \cap (\mathbb{R}^-)^2 = \emptyset$, witnessed on $\mathrm{Exp}(1)$
   (`erratum_cor31_ii_exp_not_mem_cigfDomain`).

## Source correspondence

Counterexamples correspond 1-to-1 to `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`
and `## Refuted Key Results`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### 1. Example 2.1: Erlang(2, r) domain counterexamples -/

section Example21Discrepancy

/-- Source `paper_arXiv.tex:337` claims `D_X = {(α, β) : β ∈ ℝ \ ℤ_0^-}` for `Erlang(2, r)`,
yet `(-1, 1) ∉ cigfDomain (erlang2Measure 1)` despite `1 ∉ ℤ_0^-`. -/
theorem erratum_example21_erlang2_neg_alpha :
    ((-1 : ℝ), (1 : ℝ)) ∉ cigfDomain (erlang2Measure 1) :=
  not_mem_cigfDomain_erlang2Measure_of_le_neg_half zero_lt_one (by norm_num)

/-- Source `paper_arXiv.tex:337` fails for `(1, -1/2)` despite `-1/2 ∉ ℤ_0^-`. -/
theorem erratum_example21_erlang2_neg_beta :
    ((1 : ℝ), -(1 / 2 : ℝ)) ∉ cigfDomain (erlang2Measure 1) :=
  not_mem_cigfDomain_erlang2Measure_of_nonpos zero_lt_one (by norm_num)

/-- Non-vacuity witness for the sharp domain `(-1/2, ∞) × (0, ∞)` of `Erlang(2, 1)`. -/
theorem example21_erlang2_nonvacuity :
    ((1 : ℝ), (1 : ℝ)) ∈ cigfDomain (erlang2Measure 1) :=
  (mem_cigfDomain_erlang2Measure_iff zero_lt_one).mpr ⟨by norm_num, by norm_num⟩

end Example21Discrepancy

/-! ### 2. Table 2, Row 3: Power(θ) odds-function domain counterexamples -/

section Table2PowerDiscrepancy

/-- Source `paper_arXiv.tex:721` claims `D_{X,θ} = (-1/θ, 1/θ)` for `Power(θ)`, yet for `θ = 1/2`
we have `-3/2 ∈ (-2, 2)` while
`(-3/2 : ℝ) ∉ oddsCigfDomain (ProbabilityTheory.betaMeasure (1 / 2) 1)`. -/
theorem erratum_table2_power_oddsDomain_falsifies_overclaim :
    -(3 / 2 : ℝ) ∈ Set.Ioo (-(1 / (1 / 2 : ℝ))) (1 / (1 / 2 : ℝ)) ∧
      -(3 / 2 : ℝ) ∉ oddsCigfDomain (ProbabilityTheory.betaMeasure (1 / 2) 1) := by
  rw [oddsCigfDomain_powerMeasure (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ⟨⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.1]⟩

/-- For `θ = 2`, source `paper_arXiv.tex:721` claims `D_{X,θ} = (-1/2, 1/2)`, yet
`-3/4 ∉ (-1/2, 1/2)` while
`(-3/4 : ℝ) ∈ oddsCigfDomain (ProbabilityTheory.betaMeasure 2 1)`. -/
theorem erratum_table2_power_oddsDomain_falsifies_underclaim :
    -(3 / 4 : ℝ) ∉ Set.Ioo (-(1 / (2 : ℝ))) (1 / (2 : ℝ)) ∧
      -(3 / 4 : ℝ) ∈ oddsCigfDomain (ProbabilityTheory.betaMeasure 2 1) := by
  rw [oddsCigfDomain_powerMeasure (by norm_num : (0 : ℝ) < 2)]
  exact ⟨fun h ↦ by linarith [h.1], ⟨by norm_num, by norm_num⟩⟩

end Table2PowerDiscrepancy

/-! ### 3. Table 2, Row 5: Laplace(0, λ) CIGF formula counterexamples -/

section Table2LaplaceDiscrepancy

private lemma incompleteBeta_half_nat_eq {a b : ℕ} {P : ℝ → ℝ}
    (hP : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt P (t ^ a * (1 - t) ^ b) t) :
    incompleteBeta (1 / 2) ((a : ℝ) + 1) ((b : ℝ) + 1) = P (1 / 2) - P 0 := by
  rw [incompleteBeta_def, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [Real.rpow_natCast]

/-- Source `paper_arXiv.tex:725` claims
`G_X(α, β) = (λ/2)(B(1/2; α, β+1) + B(1/2; α+1, β))` for `Laplace(0, λ)`. At `(λ, α, β) =
(1, 1, 1)`, exact evaluation gives `3 / 4` whereas the printed formula gives `1 / 4`. -/
theorem erratum_table2_laplace_factor_half :
    cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 1 = 3 / 4 ∧
      (1 / 2 : ℝ) * (incompleteBeta (1 / 2) 1 (1 + 1) + incompleteBeta (1 / 2) (1 + 1) 1) =
        1 / 4 ∧
      cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 1 ≠
        (1 / 2 : ℝ) * (incompleteBeta (1 / 2) 1 (1 + 1) + incompleteBeta (1 / 2) (1 + 1) 1) := by
  have h12 : incompleteBeta (1 / 2) 1 2 = 3 / 8 := by
    have h := incompleteBeta_half_nat_eq (a := 0) (b := 1) (P := fun x : ℝ ↦ x - x ^ 2 / 2)
      fun t _ ↦ ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by simp only [pow_zero, pow_one, one_mul]; ring)
    norm_num at h ⊢; exact h
  have h21 : incompleteBeta (1 / 2) 2 1 = 1 / 8 := by
    have h := incompleteBeta_half_nat_eq (a := 1) (b := 0) (P := fun x : ℝ ↦ x ^ 2 / 2)
      fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv
        (by simp only [pow_one, pow_zero, mul_one]; ring)
    norm_num at h ⊢; exact h
  have h1 : cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 1 = 3 / 4 := by
    rw [cigf_laplaceMeasure zero_lt_one zero_lt_one zero_lt_one]
    norm_num [h12]
  have h2 : (1 / 2 : ℝ) *
      (incompleteBeta (1 / 2) 1 (1 + 1) + incompleteBeta (1 / 2) (1 + 1) 1) = 1 / 4 := by
    norm_num [h12, h21]
  refine ⟨h1, h2, by linarith⟩

/-- At `(λ, α, β) = (1, 1, 3)`, both the printed factor `λ / 2` and the swapped second Beta
argument `B(1/2; α + 1, β)` in `paper_arXiv.tex:725` fail against
`cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 3`: exact `25 / 96` vs. `7 / 24` (unhalved
swapped) and `7 / 48` (printed). -/
theorem erratum_table2_laplace_swapped_args :
    cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 3 = 25 / 96 ∧
      cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 3 ≠
        (1 / 2 : ℝ) * (incompleteBeta (1 / 2) 1 (3 + 1) + incompleteBeta (1 / 2) (1 + 1) 3) ∧
      cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 3 ≠
        (1 : ℝ) * (incompleteBeta (1 / 2) 1 (3 + 1) + incompleteBeta (1 / 2) (1 + 1) 3) := by
  have h14 : incompleteBeta (1 / 2) 1 4 = 15 / 64 := by
    have h := incompleteBeta_half_nat_eq (a := 0) (b := 3) (P := fun x : ℝ ↦ -(1 - x) ^ 4 / 4)
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        exact ((((hasDerivAt_pow 4 (1 - t)).comp t h1).fun_neg).div_const 4).congr_deriv
          (by simp only [pow_zero, one_mul]; ring)
    norm_num at h ⊢; exact h
  have h32 : incompleteBeta (1 / 2) 3 2 = 5 / 192 := by
    have h := incompleteBeta_half_nat_eq (a := 2) (b := 1) (P := fun x : ℝ ↦ x ^ 3 / 3 - x ^ 4 / 4)
      fun t _ ↦ (((hasDerivAt_pow 3 t).div_const 3).fun_sub
        ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv (by simp only [pow_one]; ring)
    norm_num at h ⊢; exact h
  have h23 : incompleteBeta (1 / 2) 2 3 = 11 / 192 := by
    have h := incompleteBeta_half_nat_eq (a := 1) (b := 2)
      (P := fun x : ℝ ↦ x ^ 2 / 2 - 2 * x ^ 3 / 3 + x ^ 4 / 4) fun t _ ↦
        ((((hasDerivAt_pow 2 t).div_const 2).fun_sub
          (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).fun_add
          ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv (by simp only [pow_one]; ring)
    norm_num at h ⊢; exact h
  have h_exact : cigf (TauCeti.Probability.laplaceMeasure 0 1) 1 3 = 25 / 96 := by
    rw [cigf_laplaceMeasure zero_lt_one zero_lt_one (by norm_num)]
    norm_num [h14, h32]
  have h_swap :
      incompleteBeta (1 / 2) 1 (3 + 1) + incompleteBeta (1 / 2) (1 + 1) 3 = 7 / 24 := by
    norm_num [h14, h23]
  refine ⟨h_exact, ?_, ?_⟩
  · rw [h_exact, h_swap]; norm_num
  · rw [h_exact, h_swap]; norm_num

end Table2LaplaceDiscrepancy

/-! ### 4. Section 5: Dispersive order inequality sign (`paper_arXiv.tex:1264`) -/

section DispersiveSignDiscrepancy

/-- Source `paper_arXiv.tex:1264` reverses the quantile-increment inequality in the dispersive
order (`≥` instead of `≤`). For `Unif(0, 1) ≤_d Unif(0, 2)` at `u = 1/4, v = 3/4`,
`F⁻¹(v) - F⁻¹(u) = 1/2 < 1 = G⁻¹(v) - G⁻¹(u)`. -/
theorem erratum_dispersiveOrder_reversed_inequality :
    DispersiveLe (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 2) ∧
      (TauCeti.Probability.uniformMeasure 0 1).quantile (3 / 4) -
        (TauCeti.Probability.uniformMeasure 0 1).quantile (1 / 4) <
      (TauCeti.Probability.uniformMeasure 0 2).quantile (3 / 4) -
        (TauCeti.Probability.uniformMeasure 0 2).quantile (1 / 4) := by
  refine ⟨dispersiveLe_iff.mpr fun p q hp hpq hq ↦ ?_, ?_⟩
  · rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_one ⟨hp, hpq.trans hq⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_two ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_two ⟨hp, hpq.trans hq⟩]
    nlinarith
  · rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_one ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_two ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure zero_lt_two ⟨by norm_num, by norm_num⟩]
    norm_num

end DispersiveSignDiscrepancy

/-! ### 5. Section 5: Weighted q-Gini affine-property counterexamples (`paper_arXiv.tex:1342`) -/

section WeightedQGiniAffineDiscrepancy

private lemma weightedQGini_uniform_left_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < 1) (hb1 : 1 ≤ b) :
    weightedQGini (TauCeti.Probability.uniformMeasure a b)
      (TauCeti.Probability.uniformMeasure 0 1) id id =
      ∫ x in a..1, ((x - a) / (b - a)) * (1 - (x - a) / (b - a)) := by
  have hab' : a < b := hab.trans_le hb1
  have hinter : supportInterval (TauCeti.Probability.uniformMeasure a b) ∩
      supportInterval (TauCeti.Probability.uniformMeasure 0 1) = Set.Ioo a 1 := by
    rw [supportInterval_uniformMeasure hab', supportInterval_uniformMeasure zero_lt_one]
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.2⟩,
      fun ⟨hax, hx1⟩ ↦ ⟨⟨hax, hx1.trans_le hb1⟩, ⟨ha0.trans_lt hax, hx1⟩⟩⟩
  let f : ℝ → ℝ := fun x ↦ ((x - a) / (b - a)) * (1 - (x - a) / (b - a))
  have hcongr : EqOn
      (fun y ↦ distortedCdf (TauCeti.Probability.uniformMeasure a b) id y *
        distortedSurvivalFun (TauCeti.Probability.uniformMeasure a b) id y)
      f (Set.Ioo a 1) := fun x hx ↦ by
    simp only [f, distortedCdf_apply, distortedSurvivalFun_apply, id_eq, survivalFun_def,
      TauCeti.Probability.cdf_uniformMeasure hab',
      ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr (hx.2.trans_le hb1))]
  rw [weightedQGini_def, hinter, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_indicator measurableSet_Ioo,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left ha0)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]

private lemma weightedQGini_uniform_zero_one_id :
    weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 6 := by
  rw [weightedQGini_uniform_left_eq le_rfl zero_lt_one le_rfl]
  have hcongr : EqOn (fun x : ℝ ↦ ((x - 0) / (1 - 0)) * (1 - (x - 0) / (1 - 0)))
      (fun x : ℝ ↦ x * (1 - x)) (Set.uIcc 0 1) := fun x _ ↦ by ring
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3)
      (x * (1 - x)) x := fun x _ ↦
    (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by push_cast; ring)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Source `paper_arXiv.tex:1342–1343` claims weighted `q`-Gini satisfies Properties 1–2 of
Theorem 5.1. With fixed `T ~ Unif(0, 1)` and `X ~ Unif(0, 1)`, shifting `X` by `δ = 1/2` gives
non-empty support intersection `Δ = (1/2, 1)` (`paper_arXiv.tex:1340`), yet
`weightedQGini (μ.map (· + 1 / 2)) ν id id = 1/12 ≠ 1/6 = weightedQGini μ ν id id`. -/
theorem erratum_weightedQGini_shift_fails :
    (supportInterval ((TauCeti.Probability.uniformMeasure 0 1).map (· + 1 / 2)) ∩
        supportInterval (TauCeti.Probability.uniformMeasure 0 1)).Nonempty ∧
      weightedQGini ((TauCeti.Probability.uniformMeasure 0 1).map (· + 1 / 2))
        (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 12 ∧
      weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 6 ∧
      weightedQGini ((TauCeti.Probability.uniformMeasure 0 1).map (· + 1 / 2))
        (TauCeti.Probability.uniformMeasure 0 1) id id ≠
        weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
          (TauCeti.Probability.uniformMeasure 0 1) id id := by
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (· + 1 / 2) =
      TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2) := by
    have heq := TauCeti.Probability.map_uniformMeasure_affine (a := (1 / 2 : ℝ)) (b := 3 / 2)
      (by norm_num)
    convert heq using 2
    ext x; ring
  have hne : (supportInterval (TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2)) ∩
      supportInterval (TauCeti.Probability.uniformMeasure 0 1)).Nonempty := by
    rw [supportInterval_uniformMeasure (by norm_num : (1 / 2 : ℝ) < 3 / 2),
      supportInterval_uniformMeasure zero_lt_one]
    exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have h112 : weightedQGini (TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2))
      (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 12 := by
    rw [weightedQGini_uniform_left_eq (by norm_num) (by norm_num) (by norm_num)]
    have hcongr : EqOn (fun x : ℝ ↦ ((x - 1 / 2) / (3 / 2 - 1 / 2)) *
        (1 - (x - 1 / 2) / (3 / 2 - 1 / 2)))
        (fun x : ℝ ↦ (x - 1 / 2) * (3 / 2 - x)) (Set.uIcc (1 / 2) 1) := fun x _ ↦ by ring
    have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 - t ^ 3 / 3 - 3 / 4 * t) ((x - 1 / 2) * (3 / 2 - x)) x :=
      fun x _ ↦ (((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)).sub
        ((hasDerivAt_id' x).const_mul (3 / 4))).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]
    norm_num
  have h16 := weightedQGini_uniform_zero_one_id
  rw [hmap]
  exact ⟨hne, h112, h16, by linarith⟩

/-- With fixed `T ~ Unif(0, 1)` and `X ~ Unif(0, 1)`, scaling `X` by `2` gives
`weightedQGini (μ.map (2 * ·)) ν id id = 1/6 ≠ 1/3 = 2 * weightedQGini μ ν id id`. -/
theorem erratum_weightedQGini_scale_fixed_T_fails :
    weightedQGini ((TauCeti.Probability.uniformMeasure 0 1).map (2 * ·))
      (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 6 ∧
      2 * weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 3 ∧
      weightedQGini ((TauCeti.Probability.uniformMeasure 0 1).map (2 * ·))
        (TauCeti.Probability.uniformMeasure 0 1) id id ≠
        2 * weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
          (TauCeti.Probability.uniformMeasure 0 1) id id := by
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (2 * ·) =
      TauCeti.Probability.uniformMeasure 0 2 := by
    have heq := TauCeti.Probability.map_uniformMeasure_affine (a := (0 : ℝ)) (b := 2) zero_lt_two
    convert heq using 2
    ext x; ring
  have hval : weightedQGini (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 0 1) id id = 1 / 6 := by
    rw [weightedQGini_uniform_left_eq le_rfl zero_lt_one (by norm_num)]
    have hcongr : EqOn (fun x : ℝ ↦ ((x - 0) / (2 - 0)) * (1 - (x - 0) / (2 - 0)))
        (fun x : ℝ ↦ (x / 2) * (1 - x / 2)) (Set.uIcc 0 1) := fun x _ ↦ by ring
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4 - t ^ 3 / 12)
        ((x / 2) * (1 - x / 2)) x := fun x _ ↦
      (((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 12)).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have h16 := weightedQGini_uniform_zero_one_id
  rw [hmap]
  exact ⟨hval, by linarith, by linarith⟩

/-- Even under simultaneous positive scaling `(γ * ·)` of both `X` and `T`, `weightedQGini` is
scale-invariant (no factor `γ`), so `weightedQGini (μ.map (2 * ·)) (ν.map (2 * ·)) id id = 1/6 ≠
2 * weightedQGini μ ν id id = 1/3`. -/
theorem erratum_weightedQGini_scale_both_no_gamma :
    weightedQGini ((TauCeti.Probability.uniformMeasure 0 1).map (2 * ·))
      ((TauCeti.Probability.uniformMeasure 0 1).map (2 * ·)) id id ≠
      2 * weightedQGini (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) id id := by
  have h_unif_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [weightedQGini_map_const_mul_both _ _ zero_lt_two, weightedQGini_uniform_zero_one_id]
  norm_num

end WeightedQGiniAffineDiscrepancy

/-! ### 6. Section 5: Theorems 5.2–5.3 density scope and refutation of Theorem 5.3(ii) -/

section Theorems52And53Discrepancies

private lemma eq_zero_of_exists_Ioc_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hν : ν = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) {c : ℝ} (hc_nn : 0 ≤ c)
    (hIoc : 0 < c → ∃ a b : ℝ, b - a = 2 / c ∧ ∀ s ∈ Set.Ioc a b, c ≤ f s) : c = 0 := by
  by_contra hne
  have hc_pos : 0 < c := hc_nn.lt_of_ne' hne
  obtain ⟨a, b, hab, hle⟩ := hIoc hc_pos
  have h1 : ENNReal.ofReal c * volume (Set.Ioc a b) ≤ 1 := by
    calc ENNReal.ofReal c * volume (Set.Ioc a b)
        = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (f s) :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal (hle s hs)
      _ = ν (Set.Ioc a b) := by rw [hν, withDensity_apply _ measurableSet_Ioc]
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [Real.volume_Ioc, hab, ← ENNReal.ofReal_mul hc_nn, mul_div_cancel₀ _ hc_pos.ne'] at h1
  exact (show (1 : ℝ≥0∞) < ENNReal.ofReal 2 by norm_num).not_ge h1

/-- No probability measure on `ℝ` admits an everywhere-monotone nonnegative density on `ℝ`, so
the literal global hypothesis "`f_T(t)` is increasing in `t`" in Theorems 5.2(i) and 5.3(i)
cannot hold without support restriction (`MonotoneOn f_T S`). -/
theorem not_exists_monotone_prob_density :
    ¬ ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure ν ∧
      ν = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      (∀ t, 0 ≤ f t) ∧ Monotone f := by
  rintro ⟨ν, f, hν, hdens, hf_nn, hf_mono⟩
  have : IsProbabilityMeasure ν := hν
  have hf_zero : ∀ t, f t = 0 := fun t ↦ eq_zero_of_exists_Ioc_le hdens (hf_nn t) fun _ ↦
    ⟨t, t + 2 / f t, by ring, fun _ hs ↦ hf_mono hs.1.le⟩
  have h0 : ν Set.univ = 0 := by
    rw [hdens, withDensity_apply _ MeasurableSet.univ]
    simp only [hf_zero, ENNReal.ofReal_zero, lintegral_zero]
  exact one_ne_zero (hν.measure_univ.symm.trans h0)

/-- No probability measure on `ℝ` admits an everywhere-antitone nonnegative density on `ℝ`, so
the literal global hypothesis "`f_T(t)` is decreasing in `t`" in Theorems 5.2(ii) and 5.3(ii)
cannot hold without support restriction (`AntitoneOn f_T S`). -/
theorem not_exists_antitone_prob_density :
    ¬ ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure ν ∧
      ν = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      (∀ t, 0 ≤ f t) ∧ Antitone f := by
  rintro ⟨ν, f, hν, hdens, hf_nn, hf_anti⟩
  have : IsProbabilityMeasure ν := hν
  have hf_zero : ∀ t, f t = 0 := fun t ↦ eq_zero_of_exists_Ioc_le hdens (hf_nn t) fun _ ↦
    ⟨t - 2 / f t, t, by ring, fun _ hs ↦ hf_anti hs.2⟩
  have h0 : ν Set.univ = 0 := by
    rw [hdens, withDensity_apply _ MeasurableSet.univ]
    simp only [hf_zero, ENNReal.ofReal_zero, lintegral_zero]
  exact one_ne_zero (hν.measure_univ.symm.trans h0)

private noncomputable def negExpMeasure (r : ℝ) : Measure ℝ :=
  (expMeasure r).map Neg.neg

private lemma isProbabilityMeasure_negExpMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (negExpMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

private lemma cdf_negExpMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (negExpMeasure r) x = if x < 0 then Real.exp (r * x) else 1 := by
  have : IsProbabilityMeasure (negExpMeasure r) := isProbabilityMeasure_negExpMeasure hr
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [cdf_eq_real, measureReal_def, negExpMeasure,
    Measure.map_apply measurable_neg measurableSet_Iic,
    show Neg.neg ⁻¹' Set.Iic x = Set.Ici (-x) by ext y; simp,
    measure_congr (Ioi_ae_eq_Ici' (measure_singleton (-x))).symm, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi]
  split_ifs with hx
  · rw [survivalFun_expMeasure_of_nonneg hr (neg_nonneg.mpr hx.le)]
    congr 1; ring
  · rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hx_pos
    · simp [survivalFun_expMeasure_of_nonneg hr le_rfl]
    · exact survivalFun_expMeasure_of_neg hr (neg_lt_zero.mpr hx_pos)

private lemma survivalFun_negExpMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    survivalFun (negExpMeasure r) x = if x < 0 then 1 - Real.exp (r * x) else 0 := by
  rw [survivalFun_def, cdf_negExpMeasure hr]
  split_ifs <;> ring

private lemma supportInterval_negExpMeasure {r : ℝ} (hr : 0 < r) :
    supportInterval (negExpMeasure r) = Set.Iio 0 := by
  ext x
  simp only [mem_supportInterval_iff, cdf_negExpMeasure hr, survivalFun_negExpMeasure hr,
    Set.mem_Iio]
  split_ifs with hx
  · simp [hx, Real.exp_pos, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hr hx)]
  · simp [hx]

private lemma upperSupport_negExpMeasure {r : ℝ} (hr : 0 < r) :
    upperSupport (negExpMeasure r) = (0 : EReal) := by
  refine le_antisymm (upperSupport_def _ ▸ iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (by
    by_contra! hpos
    have hx2 := x.2
    rw [survivalFun_negExpMeasure hr, ite_eq_right (not_lt.mpr hpos.le)] at hx2
    exact lt_irrefl 0 hx2)) (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  obtain ⟨a, hca, ha0⟩ := EReal.exists_between_coe_real hc
  exact hca.le.trans (lowerSupport_le_and_le_upperSupport_of_mem (by
    rw [supportInterval_negExpMeasure hr]
    exact EReal.coe_lt_coe_iff.mp (ha0.trans_eq EReal.coe_zero))).2

private lemma quantile_negExpMeasure {r u : ℝ} (hr : 0 < r) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (negExpMeasure r).quantile u = Real.log u / r := by
  have : IsProbabilityMeasure (negExpMeasure r) := isProbabilityMeasure_negExpMeasure hr
  have hcdf_eq : cdf (negExpMeasure r) (Real.log u / r) = u := by
    rw [cdf_negExpMeasure hr,
      ite_eq_left (div_neg_of_neg_of_pos (Real.log_neg hu.1 hu.2) hr),
      mul_div_cancel₀ _ hr.ne', Real.exp_log hu.1]
  have hmono : StrictMonoOn (cdf (negExpMeasure r)) (cdf (negExpMeasure r) ⁻¹' Set.Ioo 0 1) := by
    intro x hx y hy hxy
    have hxn : x < 0 := by
      by_contra h
      rw [Set.mem_preimage, cdf_negExpMeasure hr, ite_eq_right h] at hx
      linarith [hx.2]
    have hyn : y < 0 := by
      by_contra h
      rw [Set.mem_preimage, cdf_negExpMeasure hr, ite_eq_right h] at hy
      linarith [hy.2]
    rw [cdf_negExpMeasure hr, cdf_negExpMeasure hr, ite_eq_left hxn, ite_eq_left hyn]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hr)
  exact Measure.quantile_eq_of_cdf_eq (negExpMeasure r) hmono hcdf_eq hu

private lemma dispersiveLe_negExpMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : r₂ ≤ r₁) : DispersiveLe (negExpMeasure r₁) (negExpMeasure r₂) := by
  refine dispersiveLe_iff.mpr fun p q hp hpq hq ↦ ?_
  rw [quantile_negExpMeasure hr₁ ⟨hp.trans hpq, hq⟩, quantile_negExpMeasure hr₁ ⟨hp, hpq.trans hq⟩,
    quantile_negExpMeasure hr₂ ⟨hp.trans hpq, hq⟩, quantile_negExpMeasure hr₂ ⟨hp, hpq.trans hq⟩]
  have hlog_pos : 0 < Real.log q - Real.log p :=
    sub_pos.mpr (Real.log_lt_log hp hpq)
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_left hlog_pos.le hr₂ hle

private lemma isProbabilityMeasure_withDensity_Ioc_err {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Set.Ioc a b, 0 ≤ g t) (hint : IntegrableOn g (Set.Ioc a b))
    (h1 : ∫ t in a..b, g t = 1) :
    IsProbabilityMeasure (volume.withDensity fun t ↦
      ENNReal.ofReal (if t ∈ Set.Ioc a b then g t else 0)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    show (fun t ↦ ENNReal.ofReal (if t ∈ Set.Ioc a b then g t else 0)) =
      (Set.Ioc a b).indicator fun t ↦ ENNReal.ofReal (g t) by
      ext t; split_ifs with ht <;> simp [ht],
    lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn),
    ← intervalIntegral.integral_of_le hab, h1, ENNReal.ofReal_one]⟩

private lemma upperSupport_uniformMeasure_err {a b : ℝ} (hab : a < b) :
    upperSupport (TauCeti.Probability.uniformMeasure a b) = (b : EReal) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [upperSupport_eq_iSup_support]
  exact le_antisymm (iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr
      ((Set.ext_iff.mp (TauCeti.Probability.support_uniformMeasure hab) z.1).mp z.2).2)
    (le_iSup (fun z : (TauCeti.Probability.uniformMeasure a b).support ↦ (z.1 : EReal))
      ⟨b, (TauCeti.Probability.support_uniformMeasure hab).symm ▸ ⟨hab.le, le_rfl⟩⟩)

private lemma integrableOn_distorted_id_err (μ ν : Measure ℝ) [IsFiniteMeasure ν] (s : Set ℝ) :
    IntegrableOn (fun x ↦ distortedCdf μ id x * distortedSurvivalFun μ id x) s ν := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ distortedCdf μ id x * distortedSurvivalFun μ id x) ν := by
    simp only [distortedCdf_apply, distortedSurvivalFun_apply, id_eq]
    exact ((monotone_cdf μ).measurable.mul (measurable_survivalFun μ)).aestronglyMeasurable
  refine (Integrable.of_bound hmeas 1 (.of_forall fun x ↦ ?_)).integrableOn
  simp only [distortedCdf_apply, distortedSurvivalFun_apply, id_eq]
  rw [Real.norm_of_nonneg (mul_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x))]
  exact (mul_le_of_le_one_left (survivalFun_nonneg μ x) (cdf_le_one μ x)).trans
    (survivalFun_le_one μ x)

/-- Why the union-support monotonicity domain `S ⊇ (supp(X) ∪ supp(Y)) ∩ (-∞, r)` in
`weightedQGini_le_of_dispersiveLe_upper` (Theorem 5.2(ii)) is indispensable: for `X = -Exp(20)`
and `Y = -Exp(1)` (same support `(-∞, 0)`, `X ≤_d Y`), choosing `f_T(t) = -800 t` on `(-1/20, 0]`
(`0` elsewhere) makes `f_T` strictly decreasing on its own support `(-1/20, 0]`, yet
`weightedQGini Y ν_T id id ≤ 1/20 < 1/12 ≤ weightedQGini X ν_T id id`. -/
theorem erratum_theorem52_ii_fails_if_antitone_only_on_T_support :
    ∃ (μ ν ν_T : Measure ℝ) (f_T : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ν_T ∧
      ν_T = volume.withDensity (fun t ↦ ENNReal.ofReal (f_T t)) ∧ (∀ t, 0 ≤ f_T t) ∧
      StrictAntiOn f_T (Set.Ioc (-(1 / 20 : ℝ)) 0) ∧
      supportInterval μ = Set.Iio 0 ∧ supportInterval ν = Set.Iio 0 ∧
      upperSupport μ = (0 : EReal) ∧ upperSupport ν = (0 : EReal) ∧
      DispersiveLe μ ν ∧
      weightedQGini ν ν_T id id < weightedQGini μ ν_T id id := by
  let μ := negExpMeasure 20
  let ν := negExpMeasure 1
  let f_T : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (-(1 / 20 : ℝ)) 0 then -800 * t else 0
  let ν_T := volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)
  have hμ := isProbabilityMeasure_negExpMeasure (by norm_num : (0 : ℝ) < 20)
  have hν := isProbabilityMeasure_negExpMeasure zero_lt_one
  have hfT_nn : ∀ t, 0 ≤ f_T t := fun t ↦ by
    dsimp [f_T]; split_ifs with ht <;> [linarith [ht.2]; rfl]
  have hνT_prob : IsProbabilityMeasure ν_T :=
    isProbabilityMeasure_withDensity_Ioc_err (a := -(1 / 20 : ℝ)) (b := 0) (by norm_num)
      (g := fun t : ℝ ↦ -800 * t) (fun _ ht ↦ mul_nonneg_of_nonpos_of_nonpos (by norm_num) ht.2)
      (continuous_id.const_mul (-800)).integrableOn_Ioc
      (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul (-400)).congr_deriv (by ring))
          (Continuous.intervalIntegrable (by fun_prop) (-(1 / 20 : ℝ)) 0)]
          norm_num)
  have hfT_anti : StrictAntiOn f_T (Set.Ioc (-(1 / 20 : ℝ)) 0) := fun s hs t ht hst ↦ by
    dsimp [f_T]; rw [ite_eq_left hs, ite_eq_left ht]; linarith
  have hdisp : DispersiveLe μ ν :=
    dispersiveLe_negExpMeasure (by norm_num) zero_lt_one (by norm_num)
  have h_nu_le : weightedQGini ν ν_T id id ≤ 1 / 20 := by
    rw [weightedQGini_def, supportInterval_negExpMeasure zero_lt_one]
    have hdom_compl : IntegrableOn (fun _ : ℝ ↦ (1 / 20 : ℝ))
        (Set.Iio 0 ∩ supportInterval ν_T) ν_T := integrableOn_const
    have hpt : ∀ x ∈ Set.Iio (0 : ℝ) ∩ supportInterval ν_T,
        x ∈ Set.Ioc (-(1 / 20 : ℝ)) 0 →
        distortedCdf ν id x * distortedSurvivalFun ν id x ≤ 1 / 20 := fun x hx hIoc ↦ by
      dsimp only [ν]
      simp only [distortedCdf_apply, distortedSurvivalFun_apply, id_eq,
        survivalFun_negExpMeasure zero_lt_one, cdf_negExpMeasure zero_lt_one,
        ite_eq_left (Set.mem_Iio.mp hx.1), one_mul]
      have hexp_ge : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
      have h1 : Real.exp x * (1 - Real.exp x) ≤ 1 * (1 - Real.exp x) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (Set.mem_Iio.mp hx.1).le)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (Set.mem_Iio.mp hx.1).le))
      linarith [hIoc.1]
    have hnull_outside : ν_T (Set.Ioc (-(1 / 20 : ℝ)) 0)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_Ioc.compl,
        setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc.compl
          fun t ht ↦ by dsimp [f_T]; rw [ite_eq_right ht, ENNReal.ofReal_zero],
        lintegral_zero]
    have h_ae : ∀ᵐ x ∂(ν_T.restrict (Set.Iio 0 ∩ supportInterval ν_T)),
        distortedCdf ν id x * distortedSurvivalFun ν id x ≤ (1 / 20 : ℝ) := by
      filter_upwards
        [ae_restrict_mem ((measurableSet_Iio).inter (measurableSet_supportInterval ν_T)),
         ae_restrict_of_ae (ae_iff.mpr hnull_outside)] with x hx1 hx2
      exact hpt x hx1 hx2
    have hreal_le : ν_T.real (Set.Iio 0 ∩ supportInterval ν_T) ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans measure_univ.le)
    calc ∫ x in Set.Iio 0 ∩ supportInterval ν_T,
          distortedCdf ν id x * distortedSurvivalFun ν id x ∂ν_T
        ≤ ∫ _ in Set.Iio 0 ∩ supportInterval ν_T, (1 / 20 : ℝ) ∂ν_T :=
          integral_mono_ae (integrableOn_distorted_id_err ν ν_T _) hdom_compl h_ae
      _ = ν_T.real (Set.Iio 0 ∩ supportInterval ν_T) * (1 / 20 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right hreal_le (by norm_num)
      _ = 1 / 20 := one_mul _
  have h_mu_ge : 1 / 12 ≤ weightedQGini μ ν_T id id := by
    rw [weightedQGini_def, supportInterval_negExpMeasure (by norm_num : (0 : ℝ) < 20)]
    let B : Set ℝ := Set.Ioo (-(1 / 20 : ℝ)) (-(1 / 40 : ℝ))
    have hB_meas : MeasurableSet B := measurableSet_Ioo
    have hIoo_pos : ∀ {a b : ℝ}, -(1 / 20 : ℝ) ≤ a → a < b → b ≤ 0 →
        0 < ν_T (Set.Ioo a b) := fun {a b} ha hab hb ↦ by
      let m := (a + b) / 2
      have hm : m = (a + b) / 2 := rfl
      have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (-800 * m) * volume (Set.Ioc a m) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith [hm])).ne'
          (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (by linarith [hm])).ne')
      refine hc.trans_le ((setLIntegral_const _ _).symm.trans_le ?_)
      rw [withDensity_apply _ measurableSet_Ioo]
      refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (lintegral_mono_set fun t ht ↦ ⟨ht.1, ht.2.trans_lt (by linarith [hm])⟩)
      dsimp [f_T]
      rw [ite_eq_left ⟨ha.trans_lt ht.1, ht.2.trans (by linarith [hm])⟩]; linarith [ht.2, hm]
    have hB_sub : B ⊆ Set.Iio 0 ∩ supportInterval ν_T := fun x hx ↦ ⟨hx.2.trans (by norm_num),
      mem_supportInterval_iff.mpr ⟨by
        rw [cdf_eq_real, measureReal_def]
        exact ENNReal.toReal_pos ((hIoo_pos (a := -(1 / 20 : ℝ)) (b := x) le_rfl hx.1
          (hx.2.le.trans (by norm_num))).trans_le
          (measure_mono fun t ht ↦ ht.2.le)).ne' (measure_ne_top _ _), by
        rw [survivalFun_eq_measureReal_Ioi, measureReal_def]
        exact ENNReal.toReal_pos
          ((hIoo_pos (a := x) (b := 0) hx.1.le (hx.2.trans (by norm_num)) le_rfl).trans_le
            (measure_mono fun t ht ↦ ht.1)).ne' (measure_ne_top _ _)⟩⟩
    have hnuT_B : ν_T.real B = 3 / 4 := by
      have hcongr : EqOn f_T (fun t : ℝ ↦ -800 * t) B := fun t ht ↦ by
        dsimp [f_T]; rw [ite_eq_left ⟨ht.1, ht.2.le.trans (by norm_num)⟩]
      have hintB : IntegrableOn f_T B :=
        (((continuous_id.const_mul (-800)).intervalIntegrable (-(1 / 20 : ℝ))
          (-(1 / 40 : ℝ))).1.mono_set Set.Ioo_subset_Ioc_self).congr_fun hcongr.symm hB_meas
      rw [measureReal_def, withDensity_apply _ hB_meas,
        ← ofReal_integral_eq_lintegral_ofReal hintB
          (ae_restrict_of_forall_mem hB_meas fun t _ ↦ hfT_nn t),
        ENNReal.toReal_ofReal (setIntegral_nonneg hB_meas fun t _ ↦ hfT_nn t),
        setIntegral_congr_fun hB_meas hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hd : ∀ t ∈ Set.uIcc (-(1 / 20 : ℝ)) (-(1 / 40 : ℝ)),
          HasDerivAt (fun x : ℝ ↦ -400 * x ^ 2) (-800 * t) t := fun t _ ↦
        ((hasDerivAt_pow 2 t).const_mul (-400)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) (-(1 / 20 : ℝ)) (-(1 / 40 : ℝ)))]
      norm_num
    have hpt_low : ∀ x ∈ B, (1 / 9 : ℝ) ≤ distortedCdf μ id x * distortedSurvivalFun μ id x := by
      intro x hx
      have hx0 : x < 0 := hx.2.trans (by norm_num)
      dsimp only [μ]
      simp only [distortedCdf_apply, distortedSurvivalFun_apply, id_eq,
        cdf_negExpMeasure (by norm_num : (0 : ℝ) < 20),
        survivalFun_negExpMeasure (by norm_num : (0 : ℝ) < 20), ite_eq_left hx0]
      have he_lo : (1 / 3 : ℝ) ≤ Real.exp (20 * x) := by
        rw [one_div, inv_le_comm₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
        exact (Real.exp_le_exp.mpr (by linarith [hx.1])).trans
          (Real.exp_one_lt_d9.le.trans (by norm_num))
      have he_hi : Real.exp (20 * x) ≤ 2 / 3 := by
        rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num,
          le_inv_comm₀ (Real.exp_pos _) (by norm_num), ← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(20 * x)), hx.2]
      nlinarith
    have hnn_mu : ∀ x, 0 ≤ distortedCdf μ id x * distortedSurvivalFun μ id x := fun x ↦ by
      simp only [distortedCdf_apply, distortedSurvivalFun_apply, id_eq]
      exact mul_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x)
    calc (1 / 12 : ℝ) = (3 / 4 : ℝ) * (1 / 9 : ℝ) := by norm_num
      _ = ∫ _ in B, (1 / 9 : ℝ) ∂ν_T := by rw [setIntegral_const, smul_eq_mul, hnuT_B]
      _ ≤ ∫ x in B, distortedCdf μ id x * distortedSurvivalFun μ id x ∂ν_T :=
          setIntegral_mono_on integrableOn_const (integrableOn_distorted_id_err μ ν_T B)
            hB_meas hpt_low
      _ ≤ ∫ x in Set.Iio 0 ∩ supportInterval ν_T,
            distortedCdf μ id x * distortedSurvivalFun μ id x ∂ν_T :=
          setIntegral_mono_set (integrableOn_distorted_id_err μ ν_T _)
            (.of_forall hnn_mu) (Filter.Eventually.of_forall hB_sub)
  exact ⟨μ, ν, ν_T, f_T, hμ, hν, hνT_prob, rfl, hfT_nn, hfT_anti,
    supportInterval_negExpMeasure (by norm_num), supportInterval_negExpMeasure zero_lt_one,
    upperSupport_negExpMeasure (by norm_num), upperSupport_negExpMeasure zero_lt_one,
    hdisp, lt_of_le_of_lt h_nu_le (lt_of_lt_of_le (by norm_num) h_mu_ge)⟩

private lemma upperSupport_le_of_supportInterval_subset {μ ν : Measure ℝ}
    (hne : (supportInterval μ).Nonempty) (hsub : supportInterval μ ⊆ supportInterval ν) :
    upperSupport μ ≤ upperSupport ν := by
  rcases hne with ⟨x₀, hx₀⟩
  refine upperSupport_def μ ▸ iSup_le fun y ↦ ?_
  rcases le_or_gt y.1 x₀ with hyx | hxy
  · exact (EReal.coe_le_coe_iff.mpr hyx).trans
      (lowerSupport_le_and_le_upperSupport_of_mem (hsub hx₀)).2
  · exact (lowerSupport_le_and_le_upperSupport_of_mem (hsub (mem_supportInterval_iff.mpr
      ⟨(mem_supportInterval_iff.mp hx₀).1.trans_le (monotone_cdf μ hxy.le), y.2⟩))).2

private lemma lowerSupport_le_of_supportInterval_subset {μ ν : Measure ℝ}
    (hne : (supportInterval ν).Nonempty) (hsub : supportInterval ν ⊆ supportInterval μ) :
    lowerSupport μ ≤ lowerSupport ν := by
  rcases hne with ⟨x₀, hx₀⟩
  refine lowerSupport_def ν ▸ le_iInf fun y ↦ ?_
  rcases le_or_gt x₀ y.1 with hxy | hyx
  · exact (lowerSupport_le_and_le_upperSupport_of_mem (hsub hx₀)).1.trans
      (EReal.coe_le_coe_iff.mpr hxy)
  · exact (lowerSupport_le_and_le_upperSupport_of_mem (hsub (mem_supportInterval_iff.mpr
      ⟨y.2, (mem_supportInterval_iff.mp hx₀).2.trans_le
        (antitone_survivalFun ν hyx.le)⟩))).1

private lemma collapse_right_of_null {μ ν ν_T : Measure ℝ}
    (hsupp : supportInterval μ = supportInterval ν) (h0 : ν_T (supportInterval μ) = 0) :
    μ = ν ∨ (ν_T (supportInterval μ) = 0 ∧
      ∀ q₁ q₂ : ℝ → ℝ, weightedQGini μ ν_T q₁ q₂ = 0 ∧ weightedQGini ν ν_T q₁ q₂ = 0) :=
  Or.inr ⟨h0, fun _ _ ↦ by
    simp only [weightedQGini_def]
    exact ⟨setIntegral_measure_zero _ (measure_mono_null Set.inter_subset_left h0),
      setIntegral_measure_zero _ (measure_mono_null Set.inter_subset_left (hsupp ▸ h0))⟩⟩

private lemma collapse_right_of_density_eq_zero {μ ν ν_T : Measure ℝ} {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t))
    (hsupp : supportInterval μ = supportInterval ν)
    (hf0 : ∀ t ∈ supportInterval μ, f_T t = 0) :
    μ = ν ∨ (ν_T (supportInterval μ) = 0 ∧
      ∀ q₁ q₂ : ℝ → ℝ, weightedQGini μ ν_T q₁ q₂ = 0 ∧ weightedQGini ν ν_T q₁ q₂ = 0) :=
  collapse_right_of_null hsupp (by
    rw [hνT, withDensity_apply _ (measurableSet_supportInterval μ),
      setLIntegral_congr_fun (measurableSet_supportInterval μ)
        fun t ht ↦ by rw [hf0 t ht, ENNReal.ofReal_zero],
      lintegral_zero])

/-- Same-support collapse for Theorem 5.2(i): under all standing and local hypotheses together
with `supportInterval μ = supportInterval ν` and `MonotoneOn f_T (supportInterval μ)`, either
`μ = ν` (bounded support) or `ν_T (supportInterval μ) = 0` and all `weightedQGini` values
vanish (empty or unbounded support). -/
theorem erratum_theorem52_i_sameSupport_collapse {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (hfT_nn : ∀ t, 0 ≤ f_T t)
    {l : ℝ} (hlμ : lowerSupport μ = (l : EReal)) (hlν : lowerSupport ν = (l : EReal))
    (hsupp : supportInterval μ = supportInterval ν)
    (hfT_mono : MonotoneOn f_T (supportInterval μ)) (hdisp : DispersiveLe μ ν) :
    μ = ν ∨ (ν_T (supportInterval μ) = 0 ∧
      ∀ q₁ q₂ : ℝ → ℝ, weightedQGini μ ν_T q₁ q₂ = 0 ∧ weightedQGini ν ν_T q₁ q₂ = 0) := by
  by_cases hne : (supportInterval μ).Nonempty
  · by_cases htop : upperSupport μ = ⊤
    · refine collapse_right_of_density_eq_zero hνT hsupp fun t ht ↦
        eq_zero_of_exists_Ioc_le hνT (hfT_nn t) fun _ ↦ ⟨t, t + 2 / f_T t, by ring,
          fun s hs ↦ hfT_mono ht (mem_supportInterval_of_lowerSupport_lt_lt_upperSupport
            ((lowerSupport_le_and_le_upperSupport_of_mem ht).1.trans_lt
              (EReal.coe_lt_coe_iff.mpr hs.1)) (htop ▸ EReal.coe_lt_top s)) hs.1.le⟩
    · exact Or.inl (eq_of_dispersiveLe_of_support_bounds_eq (hlμ.trans hlν.symm)
        (hlμ ▸ EReal.coe_ne_bot l) (le_antisymm
          (upperSupport_le_of_supportInterval_subset hne hsupp.subset)
          (upperSupport_le_of_supportInterval_subset (hsupp ▸ hne) hsupp.symm.subset)) htop hdisp)
  · exact collapse_right_of_null hsupp (by rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty])

/-- Same-support collapse for Theorem 5.2(ii): under all standing and local hypotheses together
with `supportInterval μ = supportInterval ν` and `AntitoneOn f_T (supportInterval μ)`, either
`μ = ν` (bounded support) or `ν_T (supportInterval μ) = 0` and all `weightedQGini` values
vanish (empty or unbounded support). -/
theorem erratum_theorem52_ii_sameSupport_collapse {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (hfT_nn : ∀ t, 0 ≤ f_T t)
    {r : ℝ} (hrμ : upperSupport μ = (r : EReal)) (hrν : upperSupport ν = (r : EReal))
    (hsupp : supportInterval μ = supportInterval ν)
    (hfT_anti : AntitoneOn f_T (supportInterval μ)) (hdisp : DispersiveLe μ ν) :
    μ = ν ∨ (ν_T (supportInterval μ) = 0 ∧
      ∀ q₁ q₂ : ℝ → ℝ, weightedQGini μ ν_T q₁ q₂ = 0 ∧ weightedQGini ν ν_T q₁ q₂ = 0) := by
  by_cases hne : (supportInterval μ).Nonempty
  · by_cases hbot : lowerSupport μ = ⊥
    · refine collapse_right_of_density_eq_zero hνT hsupp fun t ht ↦
        eq_zero_of_exists_Ioc_le hνT (hfT_nn t) fun _ ↦ ⟨t - 2 / f_T t, t, by ring,
          fun s hs ↦ hs.2.eq_or_lt.elim (fun hst ↦ by rw [hst]) fun hst ↦
            hfT_anti (mem_supportInterval_of_lowerSupport_lt_lt_upperSupport
              (hbot ▸ EReal.bot_lt_coe s) ((EReal.coe_lt_coe_iff.mpr hst).trans_le
                (lowerSupport_le_and_le_upperSupport_of_mem ht).2)) ht hs.2⟩
    · exact Or.inl (eq_of_dispersiveLe_of_support_bounds_eq (le_antisymm
          (lowerSupport_le_of_supportInterval_subset (hsupp ▸ hne) hsupp.symm.subset)
          (lowerSupport_le_of_supportInterval_subset hne hsupp.subset))
        hbot (hrμ.trans hrν.symm) (hrμ ▸ EReal.coe_ne_top r) hdisp)
  · exact collapse_right_of_null hsupp (by rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty])

/-- **Key refutation of Theorem 5.3(ii)** (`paper_arXiv.tex:1386–1399`) on a common
support `(-∞, 0)` with strictly decreasing stress PDF `f_T(t) = -2t` on `(-1, 0]` (`0`
elsewhere): for `X = -Exp(2)`, `Y = -Exp(1)`, all joint hypotheses hold (`r_X = r_Y = 0 < ∞`,
`X ≤_d Y`, `X ≠_d Y`, `f_T` antitone on `(-1, +∞)` and strictly antitone on `(-1, 0]`), yet
`R_{1,1}^Y < R_{1,1}^X`. -/
theorem refutation_theorem53_ii_same_support :
    ∃ (μ ν ν_T : Measure ℝ) (f_T : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ν_T ∧
      ν_T = volume.withDensity (fun t ↦ ENNReal.ofReal (f_T t)) ∧ (∀ t, 0 ≤ f_T t) ∧
      StrictAntiOn f_T (Set.Ioc (-1 : ℝ) 0) ∧ AntitoneOn f_T (Set.Ioi (-1 : ℝ)) ∧
      supportInterval μ = Set.Iio 0 ∧ supportInterval ν = Set.Iio 0 ∧
      upperSupport μ = (0 : EReal) ∧ upperSupport ν = (0 : EReal) ∧
      DispersiveLe μ ν ∧ μ ≠ ν ∧
      stressStrengthReliability 1 1 ν ν_T < stressStrengthReliability 1 1 μ ν_T := by
  let μ := negExpMeasure 2
  let ν := negExpMeasure 1
  let f_T : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (-1 : ℝ) 0 then -2 * t else 0
  let ν_T := volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)
  have hμ := isProbabilityMeasure_negExpMeasure zero_lt_two
  have hν := isProbabilityMeasure_negExpMeasure zero_lt_one
  have hfT_nn : ∀ t, 0 ≤ f_T t := fun t ↦ by
    dsimp [f_T]; split_ifs with ht <;> [linarith [ht.2]; rfl]
  have hνT_prob : IsProbabilityMeasure ν_T :=
    isProbabilityMeasure_withDensity_Ioc_err (a := (-1 : ℝ)) (b := 0) (by norm_num)
      (g := fun t : ℝ ↦ -2 * t) (fun _ ht ↦ mul_nonneg_of_nonpos_of_nonpos (by norm_num) ht.2)
      (continuous_id.const_mul (-2)).integrableOn_Ioc
      (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring))
          (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
          norm_num)
  have hfT_strict : StrictAntiOn f_T (Set.Ioc (-1 : ℝ) 0) := fun s hs t ht hst ↦ by
    dsimp [f_T]; rw [ite_eq_left hs, ite_eq_left ht]; linarith
  have hfT_anti : AntitoneOn f_T (Set.Ioi (-1 : ℝ)) := fun s hs t _ hst ↦ by
    dsimp [f_T]
    by_cases h1 : s ∈ Set.Ioc (-1 : ℝ) 0 <;> by_cases h2 : t ∈ Set.Ioc (-1 : ℝ) 0
    · simp only [h1, h2, ite_true]; linarith
    · simp only [h1, h2, ite_true, ite_false]; linarith [h1.2]
    · exact absurd ⟨hs, hst.trans h2.2⟩ h1
    · simp only [h1, h2, ite_false, le_rfl]
  have hdisp : DispersiveLe μ ν := dispersiveLe_negExpMeasure zero_lt_two zero_lt_one (by norm_num)
  have hne : μ ≠ ν := fun h ↦ by
    have hc := congrArg (fun η ↦ cdf η (-1)) h
    rw [cdf_negExpMeasure zero_lt_two, cdf_negExpMeasure zero_lt_one,
      ite_eq_left (by norm_num : (-1 : ℝ) < 0), ite_eq_left (by norm_num : (-1 : ℝ) < 0)] at hc
    exact (Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) * -1 < 1 * -1)).ne hc
  have hR_diff : 0 < stressStrengthReliability 1 1 μ ν_T -
      stressStrengthReliability 1 1 ν ν_T := by
    have hR_eq : ∀ η : Measure ℝ, stressStrengthReliability 1 1 η ν_T =
        ∫ t, survivalFun η t ∂ν_T := fun η ↦ by
      rw [stressStrengthReliability_def]; simp [Finset.Icc_self]
    have hint : ∀ η : Measure ℝ, Integrable (survivalFun η) ν_T := fun η ↦
      Integrable.of_bound (measurable_survivalFun η).aestronglyMeasurable 1 (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (survivalFun_nonneg η t)]; exact survivalFun_le_one η t)
    rw [hR_eq μ, hR_eq ν, ← integral_sub (hint μ) (hint ν)]
    have hf_meas : Measurable (fun t ↦ ENNReal.ofReal (f_T t)) :=
      (Measurable.ite measurableSet_Ioc (measurable_const.mul measurable_id)
        measurable_const).ennreal_ofReal
    have hdiff_ae :
        (fun t ↦ (ENNReal.ofReal (f_T t)).toReal • (survivalFun μ t - survivalFun ν t))
          =ᵐ[volume]
        (Set.Ioo (-1 : ℝ) 0).indicator (fun t ↦ (Real.exp t - Real.exp (2 * t)) * (-2 * t)) := by
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)] with t ht0
      rw [ENNReal.toReal_ofReal (hfT_nn t), smul_eq_mul]
      by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 0
      · rw [Set.indicator_of_mem ht, survivalFun_negExpMeasure zero_lt_two,
          survivalFun_negExpMeasure zero_lt_one, ite_eq_left ht.2, ite_eq_left ht.2, one_mul]
        dsimp [f_T]; rw [ite_eq_left ⟨ht.1, ht.2.le⟩]; ring
      · rw [Set.indicator_of_notMem ht]
        dsimp [f_T]; rw [ite_eq_right fun h ↦ ht ⟨h.1, h.2.lt_of_ne ht0⟩, zero_mul]
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae hdiff_ae, integral_indicator measurableSet_Ioo]
    have hcont : Continuous (fun t : ℝ ↦ (Real.exp t - Real.exp (2 * t)) * (-2 * t)) := by fun_prop
    have hint_oo : IntegrableOn
        (fun t : ℝ ↦ (Real.exp t - Real.exp (2 * t)) * (-2 * t)) (Set.Ioo (-1) 0) :=
      (hcont.intervalIntegrable (-1) 0).1.mono_set Set.Ioo_subset_Ioc_self
    have hpos_on : ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
        0 < (Real.exp t - Real.exp (2 * t)) * (-2 * t) := fun t ht ↦
      mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [ht.2]))) (by linarith [ht.2])
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht ↦ (hpos_on t ht).le) hint_oo).mpr ?_
    rw [Set.inter_eq_right.mpr fun t ht ↦ (hpos_on t ht).ne']; simp
  exact ⟨μ, ν, ν_T, f_T, hμ, hν, hνT_prob, rfl, hfT_nn, hfT_strict, hfT_anti,
    supportInterval_negExpMeasure zero_lt_two, supportInterval_negExpMeasure zero_lt_one,
    upperSupport_negExpMeasure zero_lt_two, upperSupport_negExpMeasure zero_lt_one,
    hdisp, hne, sub_pos.mp hR_diff⟩

/-- **Refutation of Theorem 5.3(ii)** (`paper_arXiv.tex:1386–1399`) on bounded
supports satisfying **every** hypothesis of Theorem 5.2(ii)
(`weightedQGini_le_of_dispersiveLe_upper`): for `X ~ Unif(-1, 0)`, `Y ~ Unif(-2, 0)`, and stress
`T` with PDF `f_T(t) = -t/2` on `(-2, 0]`, all joint hypotheses hold (`r_X = r_Y = 0 < ∞`,
`X ≤_d Y`, `f_T` strictly decreasing across the entire union support `(-2, 0]` and antitone on
`(-2, +∞)`, and Theorem 5.2(ii) holds for `id`), yet `R_{1,1}^Y = 2/3 < 11/12 = R_{1,1}^X`
(Theorem 5.3(ii)'s proof erroneously applies Theorem 5.2 with `q_1(u) = u^{n-j}`, which fails
`q_1(0) = 0` at `j = n`). -/
theorem refutation_theorem53_ii_bounded_support_with_theorem52_hypotheses :
    ∃ (μ ν ν_T : Measure ℝ) (f_T : ℝ → ℝ) (S : Set ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ν_T ∧
      ν_T = volume.withDensity (fun t ↦ ENNReal.ofReal (f_T t)) ∧ (∀ t, 0 ≤ f_T t) ∧
      StrictAntiOn f_T (Set.Ioc (-2 : ℝ) 0) ∧ AntitoneOn f_T S ∧
      (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio 0 ⊆ S ∧
      upperSupport μ = (0 : EReal) ∧ upperSupport ν = (0 : EReal) ∧
      DispersiveLe μ ν ∧
      weightedQGini μ ν_T id id ≤ weightedQGini ν ν_T id id ∧
      stressStrengthReliability 1 1 ν ν_T = 2 / 3 ∧
      stressStrengthReliability 1 1 μ ν_T = 11 / 12 ∧
      stressStrengthReliability 1 1 ν ν_T < stressStrengthReliability 1 1 μ ν_T := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 0
  let ν := TauCeti.Probability.uniformMeasure (-2) 0
  let f_T : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (-2 : ℝ) 0 then -t / 2 else 0
  let ν_T := volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)
  have hμ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 0)
  have hν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-2 : ℝ) < 0)
  have hfT_nn : ∀ t, 0 ≤ f_T t := fun t ↦ by
    dsimp [f_T]; split_ifs with ht <;> [linarith [ht.2]; rfl]
  have hfT_meas : Measurable (fun t ↦ ENNReal.ofReal (f_T t)) :=
    (Measurable.ite measurableSet_Ioc (measurable_id.neg.div_const 2)
      measurable_const).ennreal_ofReal
  have hνT_prob : IsProbabilityMeasure ν_T :=
    isProbabilityMeasure_withDensity_Ioc_err (a := (-2 : ℝ)) (b := 0) (by norm_num)
      (g := fun t : ℝ ↦ -t / 2)
      (fun _ ht ↦ div_nonneg (neg_nonneg.mpr ht.2) (by norm_num))
      (continuous_id.neg.div_const 2).integrableOn_Ioc
      (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (((hasDerivAt_pow 2 t).neg).div_const 4).congr_deriv (by ring))
          (Continuous.intervalIntegrable (by fun_prop) (-2) 0)]
          norm_num)
  have hfT_strict : StrictAntiOn f_T (Set.Ioc (-2 : ℝ) 0) := fun s hs t ht hst ↦ by
    dsimp [f_T]; rw [ite_eq_left hs, ite_eq_left ht]; linarith
  have hfT_anti : AntitoneOn f_T (Set.Ioc (-2 : ℝ) 0) := hfT_strict.antitoneOn
  have hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio 0 ⊆ Set.Ioc (-2 : ℝ) 0 := by
    rintro x ⟨h1 | h2, hx0⟩
    · rw [supportInterval_uniformMeasure (by norm_num : (-1 : ℝ) < 0)] at h1
      exact ⟨by linarith [h1.1], hx0.le⟩
    · rw [supportInterval_uniformMeasure (by norm_num : (-2 : ℝ) < 0)] at h2
      exact ⟨h2.1, hx0.le⟩
  have hrμ : upperSupport μ = (0 : EReal) :=
    (upperSupport_uniformMeasure_err (by norm_num : (-1 : ℝ) < 0)).trans EReal.coe_zero
  have hrν : upperSupport ν = (0 : EReal) :=
    (upperSupport_uniformMeasure_err (by norm_num : (-2 : ℝ) < 0)).trans EReal.coe_zero
  have hdisp : DispersiveLe μ ν := dispersiveLe_iff.mpr fun p q hp hpq hq ↦ by
    rw [TauCeti.Probability.quantile_uniformMeasure (by norm_num : (-1 : ℝ) < 0) ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num : (-1 : ℝ) < 0) ⟨hp, hpq.trans hq⟩,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num : (-2 : ℝ) < 0) ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num : (-2 : ℝ) < 0) ⟨hp, hpq.trans hq⟩]
    nlinarith
  have hqGini_le : weightedQGini μ ν_T id id ≤ weightedQGini ν ν_T id id :=
    weightedQGini_le_of_dispersiveLe_upper rfl hfT_nn hrμ hrν hS_sub hfT_anti hdisp
      monotoneOn_id rfl rfl monotoneOn_id rfl rfl
      ((weightedQGiniDomain_iff _ _ _ _).mpr (integrableOn_distorted_id_err ν ν_T _))
  have hR_eq : ∀ η : Measure ℝ,
      stressStrengthReliability 1 1 η ν_T =
        ∫ t in (-2 : ℝ)..0, survivalFun η t * (-t / 2) := fun η ↦ by
    rw [stressStrengthReliability_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
      pow_one, Nat.sub_self, pow_zero, mul_one]
    rw [integral_withDensity_eq_integral_toReal_smul hfT_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hfT_nn t), smul_eq_mul]
    by_cases ht : t ∈ Set.Ioc (-2 : ℝ) 0
    · rw [Set.indicator_of_mem ht]; dsimp [f_T]; rw [ite_eq_left ht]; ring
    · rw [Set.indicator_of_notMem ht]; dsimp [f_T]; rw [ite_eq_right ht, zero_mul]
  have hRν : stressStrengthReliability 1 1 ν ν_T = 2 / 3 := by
    rw [hR_eq ν]
    have hcongr : Set.EqOn (fun t ↦ survivalFun ν t * (-t / 2)) (fun t ↦ t ^ 2 / 4)
        (Set.uIcc (-2) 0) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
      dsimp only
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-2 : ℝ) < 0)]
      split_ifs with h1 h2
      · have h2' : t = -2 := le_antisymm h1 ht.1; subst h2'; norm_num
      · have h0' : t = 0 := le_antisymm ht.2 h2; subst h0'; norm_num
      · ring
    have hd : ∀ t ∈ Set.uIcc (-2 : ℝ) 0, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 12) (t ^ 2 / 4) t :=
      fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 12).congr_deriv (by ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) (-2) 0)]
    norm_num
  have hRμ : stressStrengthReliability 1 1 μ ν_T = 11 / 12 := by
    rw [hR_eq μ]
    have hint_part : IntervalIntegrable (fun t ↦ survivalFun μ t * (-t / 2)) volume (-2) 0 := by
      refine IntervalIntegrable.mono_fun'
        ((continuous_id.neg.div_const 2).abs.intervalIntegrable (-2) 0)
        (((measurable_survivalFun μ).mul (measurable_id.neg.div_const 2)).aestronglyMeasurable)
        (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (survivalFun_nonneg μ t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (survivalFun_le_one μ t)
    have hint1 := hint_part.mono_set (c := -2) (d := -1) (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))
    have hint2 := hint_part.mono_set (c := -1) (d := 0) (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))
    have hcongr1 : Set.EqOn (fun t ↦ survivalFun μ t * (-t / 2)) (fun t ↦ -t / 2)
        (Set.uIcc (-2) (-1)) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
      dsimp only
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 0),
        ite_eq_left ht.2, sub_zero, one_mul]
    have hcongr2 : Set.EqOn (fun t ↦ survivalFun μ t * (-t / 2)) (fun t ↦ t ^ 2 / 2)
        (Set.uIcc (-1) 0) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
      dsimp only
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 0)]
      split_ifs with h1 h2
      · have h1' : t = -1 := le_antisymm h1 ht.1; subst h1'; norm_num
      · have h0' : t = 0 := le_antisymm ht.2 h2; subst h0'; norm_num
      · ring
    have hd1 : ∀ t ∈ Set.uIcc (-2 : ℝ) (-1), HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-t / 2) t :=
      fun t _ ↦ (((hasDerivAt_pow 2 t).neg).div_const 4).congr_deriv (by ring)
    have hd2 : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t :=
      fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_congr hcongr2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (Continuous.intervalIntegrable (by fun_prop) (-2) (-1)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
    norm_num
  exact ⟨μ, ν, ν_T, f_T, Set.Ioc (-2) 0, hμ, hν, hνT_prob, rfl, hfT_nn, hfT_strict, hfT_anti,
    hS_sub, hrμ, hrν, hdisp, hqGini_le, hRν, hRμ, by linarith⟩

end Theorems52And53Discrepancies

/-! ### 7. Section 6, Example 6.3: Bivariate domain counterexamples (`paper_arXiv.tex:1550`) -/

section Example63Discrepancy

/-- Source `paper_arXiv.tex:1550` claims `D_{(X,Y)} = {(α, β) : α, β ∈ ℝ \ ℤ_0^-}` for
Example 6.3 (`f(x, y) = x + y` on `[0, 1]^2`), falsely excluding `(0, 0)` and negative exponents
with `-2/3 < α, -1 < β`. In fact `(0, 0)` and `(-1/2, -1/2)` lie in
`bivariateCigfDomain squareLinearPdfMeasure`. -/
theorem erratum_example63_interior_points_in_domain :
    ((0 : ℝ), (0 : ℝ)) ∈ bivariateCigfDomain squareLinearPdfMeasure ∧
      (-(1 / 2 : ℝ), -(1 / 2 : ℝ)) ∈ bivariateCigfDomain squareLinearPdfMeasure := by
  rw [bivariateCigfDomain_squareLinearPdfMeasure]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Conversely, `(-3/4, 1)` satisfies `-3/4, 1 ∈ ℝ \ ℤ_0^-`, yet lies outside the true
convergence domain `bivariateCigfDomain squareLinearPdfMeasure` (`α ≤ -2/3` diverges at
`(0, 0)`). -/
theorem erratum_example63_nonpos_int_compl_not_in_domain :
    (-(3 / 4 : ℝ), (1 : ℝ)) ∉ bivariateCigfDomain squareLinearPdfMeasure := by
  rw [bivariateCigfDomain_squareLinearPdfMeasure]
  intro h
  norm_num at h

end Example63Discrepancy

/-! ### 8. Section 2: Interior-margin necessity for Propositions 2.1–2.3 and Remark 2.4 -/

section Prop21BoundaryDiscrepancy

private lemma exp_one_gt_one : (1 : ℝ) < Real.exp 1 :=
  (by norm_num : (1 : ℝ) < 2).trans Real.exp_one_gt_two

private noncomputable def tailCubeLogSurv (x : ℝ) : ℝ :=
  if x ≤ Real.exp 1 then 1 else Real.exp 1 / (x * Real.log x ^ 3)

private lemma tailCubeLogSurv_strictAntiOn_Ici :
    StrictAntiOn (fun x : ℝ ↦ Real.exp 1 / (x * Real.log x ^ 3)) (Set.Ici (Real.exp 1)) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := zero_lt_one.trans (exp_one_gt_one.trans_le hx)
  have hlx : 0 < Real.log x := Real.log_pos (exp_one_gt_one.trans_le hx)
  have hden : x * Real.log x ^ 3 < y * Real.log y ^ 3 :=
    mul_lt_mul'' hxy (pow_lt_pow_left₀ (Real.log_lt_log hx0 hxy) hlx.le (by norm_num))
      hx0.le (pow_nonneg hlx.le 3)
  exact div_lt_div_of_pos_left (Real.exp_pos 1) (mul_pos hx0 (pow_pos hlx 3)) hden

private lemma tailCubeLogSurv_antitone : Antitone tailCubeLogSurv := by
  intro x y hxy
  have h1 : Real.exp 1 / (Real.exp 1 * Real.log (Real.exp 1) ^ 3) = 1 := by
    rw [Real.log_exp]; simp [(Real.exp_pos 1).ne']
  by_cases hx : x ≤ Real.exp 1
  · rw [show tailCubeLogSurv x = 1 from by simp [tailCubeLogSurv, hx]]
    by_cases hy : y ≤ Real.exp 1
    · simp [tailCubeLogSurv, hy]
    · have hy' : Real.exp 1 < y := not_le.mp hy
      rw [show tailCubeLogSurv y = Real.exp 1 / (y * Real.log y ^ 3) from
        by simp [tailCubeLogSurv, hy]]
      exact (tailCubeLogSurv_strictAntiOn_Ici le_rfl hy'.le hy').le.trans_eq h1
  · have hx' : Real.exp 1 < x := not_le.mp hx
    have hy' : Real.exp 1 < y := hx'.trans_le hxy
    simp only [tailCubeLogSurv, not_le.mpr hx', not_le.mpr hy', ↓reduceIte]
    exact tailCubeLogSurv_strictAntiOn_Ici.antitoneOn hx'.le hy'.le hxy

private lemma continuous_tailCubeLogSurv : Continuous tailCubeLogSurv := by
  have hcont_ge : ContinuousOn (fun x : ℝ ↦ Real.exp 1 / (x * Real.log x ^ 3))
      (Set.Ici (Real.exp 1)) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_id.mul ((continuousOn_id.log ?_).pow 3)) ?_
    · exact fun x hx ↦ (zero_lt_one.trans (exp_one_gt_one.trans_le hx)).ne'
    · intro x hx
      have hx1 : 1 < x := exp_one_gt_one.trans_le hx
      exact mul_ne_zero (zero_lt_one.trans hx1).ne' (pow_ne_zero 3 (Real.log_pos hx1).ne')
  refine continuous_if_le continuous_id continuous_const continuousOn_const hcont_ge ?_
  intro x hx
  rw [hx, Real.log_exp]
  simp [(Real.exp_pos 1).ne']

private lemma tendsto_tailCubeLogSurv_atTop : Tendsto tailCubeLogSurv atTop (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ ↦ x * Real.log x ^ 3) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀
      ((Filter.tendsto_pow_atTop (by decide)).comp Real.tendsto_log_atTop)
  refine ((tendsto_const_nhds (x := Real.exp 1)).div_atTop hden).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  simp [tailCubeLogSurv, not_le.mpr hx]

private noncomputable def tailCubeLogStieltjes : StieltjesFunction ℝ where
  toFun x := 1 - tailCubeLogSurv x
  mono' _ _ hxy := sub_le_sub_left (tailCubeLogSurv_antitone hxy) 1
  right_continuous' _ := (continuous_const.sub continuous_tailCubeLogSurv).continuousWithinAt

private lemma tendsto_tailCubeLogStieltjes_atBot :
    Tendsto tailCubeLogStieltjes atBot (𝓝 0) := by
  have ht : Tendsto tailCubeLogSurv atBot (𝓝 1) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_le_atBot (Real.exp 1)] with x hx; simp [tailCubeLogSurv, hx])
  simpa [tailCubeLogStieltjes] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

private lemma tendsto_tailCubeLogStieltjes_atTop :
    Tendsto tailCubeLogStieltjes atTop (𝓝 1) := by
  simpa [tailCubeLogStieltjes] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_tailCubeLogSurv_atTop

/-- Heavy-tailed probability measure on `(e, ∞)` with survival function
$\overline{F}(x) = \frac{e}{x (\log x)^3}$ for $x \ge e$ and $1$ for $x \le e$. -/
noncomputable def tailCubeLogMeasure : Measure ℝ :=
  tailCubeLogStieltjes.measure

/-- `tailCubeLogMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureTailCubeLogMeasure :
    IsProbabilityMeasure tailCubeLogMeasure := ⟨by
  rw [tailCubeLogMeasure, tailCubeLogStieltjes.measure_univ
    tendsto_tailCubeLogStieltjes_atBot tendsto_tailCubeLogStieltjes_atTop, sub_zero,
    ENNReal.ofReal_one]⟩

/-- Explicit CDF of `tailCubeLogMeasure`: `0` on `(-∞, e]` and `1 - e / (x (log x)^3)` on
`(e, ∞)`. -/
theorem cdf_tailCubeLogMeasure (x : ℝ) :
    cdf tailCubeLogMeasure x =
      if x ≤ Real.exp 1 then 0 else 1 - Real.exp 1 / (x * Real.log x ^ 3) := by
  rw [tailCubeLogMeasure, ProbabilityTheory.cdf_measure_stieltjesFunction _
    tendsto_tailCubeLogStieltjes_atBot tendsto_tailCubeLogStieltjes_atTop]
  change 1 - tailCubeLogSurv x = _
  dsimp [tailCubeLogSurv]
  split_ifs <;> ring

/-- Explicit survival function of `tailCubeLogMeasure`: `1` on `(-∞, e]` and
`e / (x (log x)^3)` on `(e, ∞)`. -/
theorem survivalFun_tailCubeLogMeasure (x : ℝ) :
    survivalFun tailCubeLogMeasure x =
      if x ≤ Real.exp 1 then 1 else Real.exp 1 / (x * Real.log x ^ 3) := by
  rw [survivalFun_def, cdf_tailCubeLogMeasure x]
  split_ifs <;> ring

private lemma nullSingletonClass_tailCubeLogMeasure : NullSingletonClass tailCubeLogMeasure := by
  have heq : (cdf tailCubeLogMeasure : ℝ → ℝ) = fun x ↦ 1 - tailCubeLogSurv x :=
    funext fun x ↦ by rw [cdf_tailCubeLogMeasure x]; dsimp [tailCubeLogSurv]; split_ifs <;> ring
  have hcont : Continuous (cdf tailCubeLogMeasure) := by
    rw [heq]
    exact continuous_const.sub continuous_tailCubeLogSurv
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff tailCubeLogMeasure x).mp hcont.continuousAt⟩

/-- Active support locus of `tailCubeLogMeasure` is `(e, ∞)`. -/
theorem supportInterval_tailCubeLogMeasure :
    supportInterval tailCubeLogMeasure = Set.Ioi (Real.exp 1) := by
  ext x
  simp only [mem_supportInterval_iff, cdf_tailCubeLogMeasure, survivalFun_tailCubeLogMeasure,
    Set.mem_Ioi]
  split_ifs with hx
  · simp [not_lt.mpr hx]
  · have hx' : Real.exp 1 < x := not_le.mp hx
    have hx1 : 1 < x := exp_one_gt_one.trans hx'
    have h1 : Real.exp 1 / (Real.exp 1 * Real.log (Real.exp 1) ^ 3) = 1 := by
      rw [Real.log_exp]; simp [(Real.exp_pos 1).ne']
    have hs_lt : Real.exp 1 / (x * Real.log x ^ 3) < 1 :=
      (tailCubeLogSurv_strictAntiOn_Ici le_rfl hx'.le hx').trans_eq h1
    have hs_pos : 0 < Real.exp 1 / (x * Real.log x ^ 3) :=
      div_pos (Real.exp_pos 1) (mul_pos (zero_lt_one.trans hx1) (pow_pos (Real.log_pos hx1) 3))
    simp [hx', sub_pos.mpr hs_lt, hs_pos]

private lemma tailCubeLog_integral_formula :
    IntegrableOn (fun x : ℝ ↦ Real.exp 1 / (x * Real.log x ^ 3)) (Set.Ioi (Real.exp 1)) ∧
      ∫ x in Set.Ioi (Real.exp 1), Real.exp 1 / (x * Real.log x ^ 3) = Real.exp 1 / 2 := by
  let g : ℝ → ℝ := fun x ↦ -(Real.exp 1 / 2) * (Real.log x) ^ (-2 : ℤ)
  have hg_cont : ContinuousWithinAt g (Set.Ici (Real.exp 1)) (Real.exp 1) :=
    (continuousAt_const.mul (ContinuousAt.zpow₀ (Real.continuousAt_log (Real.exp_pos 1).ne')
      (-2) (Or.inl (by rw [Real.log_exp]; exact one_ne_zero)))).continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioi (Real.exp 1),
      HasDerivAt g (Real.exp 1 / (x * Real.log x ^ 3)) x := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans (exp_one_gt_one.trans hx)
    have hlx : Real.log x ≠ 0 := (Real.log_pos (exp_one_gt_one.trans hx)).ne'
    refine (((hasDerivAt_zpow (-2 : ℤ) (Real.log x) (Or.inl hlx)).comp x
      (Real.hasDerivAt_log hx0.ne')).const_mul (-(Real.exp 1 / 2))).congr_deriv ?_
    rw [show (-2 - 1 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    push_cast; field_simp [hx0.ne', hlx]
  have hg_nonneg : ∀ x ∈ Set.Ioi (Real.exp 1), 0 ≤ Real.exp 1 / (x * Real.log x ^ 3) :=
    fun x hx ↦ div_nonneg (Real.exp_pos 1).le (mul_nonneg
      (zero_lt_one.trans (exp_one_gt_one.trans hx)).le
      (pow_nonneg (Real.log_pos (exp_one_gt_one.trans hx)).le 3))
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have ht_inv : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (-2 : ℤ)) atTop (𝓝 0) :=
      ((Filter.tendsto_pow_atTop (n := 2) (by decide)).comp
        Real.tendsto_log_atTop).inv_tendsto_atTop.congr
        fun x ↦ by change (Real.log x ^ 2)⁻¹ = _; rw [← zpow_natCast, ← zpow_neg]; norm_num
    simpa [g] using (tendsto_const_nhds (x := -(Real.exp 1 / 2))).mul ht_inv
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg_nonneg hg_tend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nonneg hg_tend]
  simp [g, Real.log_exp]

/-- `((0 : ℝ), (1 : ℝ))` belongs to `cigfDomain tailCubeLogMeasure`, with
`cigf tailCubeLogMeasure 0 1 = e / 2`. -/
theorem mem_cigfDomain_tailCubeLogMeasure_zero_one :
    ((0 : ℝ), (1 : ℝ)) ∈ cigfDomain tailCubeLogMeasure := by
  rw [mem_cigfDomain_iff, supportInterval_tailCubeLogMeasure]
  refine tailCubeLog_integral_formula.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [Real.rpow_zero, one_mul, Real.rpow_one, survivalFun_tailCubeLogMeasure,
    ite_eq_right (not_le.mpr hx)]

/-- Exact evaluation `cigf tailCubeLogMeasure 0 1 = Real.exp 1 / 2`. -/
theorem cigf_tailCubeLogMeasure_zero_one :
    cigf tailCubeLogMeasure 0 1 = Real.exp 1 / 2 := by
  rw [cigf_def, supportInterval_tailCubeLogMeasure, setIntegral_congr_fun measurableSet_Ioi
    (g := fun x ↦ Real.exp 1 / (x * Real.log x ^ 3))
    (fun x hx ↦ by dsimp only; rw [Real.rpow_zero, one_mul, Real.rpow_one,
      survivalFun_tailCubeLogMeasure, ite_eq_right (not_le.mpr hx)])]
  exact tailCubeLog_integral_formula.2

/-- The cumulative residual entropy of `tailCubeLogMeasure` is finite and strictly positive. -/
theorem cumResEntropy_tailCubeLogMeasure_pos :
    0 < InformationTheory.cumulativeResidualEntropy tailCubeLogMeasure := by
  have hint_log2 : IntegrableOn (fun x : ℝ ↦ (x * Real.log x ^ 2)⁻¹) (Set.Ioi (Real.exp 1)) := by
    let g : ℝ → ℝ := fun x ↦ -(Real.log x)⁻¹
    have hgc : ContinuousWithinAt g (Set.Ici (Real.exp 1)) (Real.exp 1) :=
      ((Real.continuousAt_log (Real.exp_pos 1).ne').inv₀
        (by rw [Real.log_exp]; exact one_ne_zero)).neg.continuousWithinAt
    have hgd : ∀ x ∈ Set.Ioi (Real.exp 1), HasDerivAt g (x * Real.log x ^ 2)⁻¹ x := fun x hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans (exp_one_gt_one.trans hx)
      have hlx : Real.log x ≠ 0 := (Real.log_pos (exp_one_gt_one.trans hx)).ne'
      refine ((hasDerivAt_inv hlx).comp x (Real.hasDerivAt_log hx0.ne')).neg.congr_deriv ?_
      field_simp [hx0.ne', hlx]
    exact integrableOn_Ioi_deriv_of_nonneg hgc hgd
      (fun x hx ↦ inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans (exp_one_gt_one.trans hx)).le
        (sq_nonneg _)))
      (by simpa [g] using Real.tendsto_log_atTop.inv_tendsto_atTop.neg)
  rw [← genCumResEntropy_one, genCumResEntropy_def, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, supportInterval_tailCubeLogMeasure]
  simp only [pow_one]
  have hdom : IntegrableOn
      (fun x ↦ survivalFun tailCubeLogMeasure x * (-Real.log (survivalFun tailCubeLogMeasure x)))
      (Set.Ioi (Real.exp 1)) := by
    refine (hint_log2.const_mul (4 * Real.exp 1)).mono'
      ((measurable_survivalFun tailCubeLogMeasure).mul
        (measurable_survivalFun tailCubeLogMeasure).log.neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval (supportInterval_tailCubeLogMeasure ▸ hx)
    have hx1 : 1 < x := exp_one_gt_one.trans hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have hs_eq : survivalFun tailCubeLogMeasure x = Real.exp 1 / (x * Real.log x ^ 3) := by
      rw [survivalFun_tailCubeLogMeasure, ite_eq_right (not_le.mpr hx)]
    have hlog_s : -Real.log (survivalFun tailCubeLogMeasure x) =
        Real.log x + 3 * Real.log (Real.log x) - 1 := by
      rw [hs_eq, Real.log_div (Real.exp_pos 1).ne' (mul_ne_zero hx0.ne' (pow_ne_zero 3 hlx.ne')),
        Real.log_exp, Real.log_mul hx0.ne' (pow_ne_zero 3 hlx.ne'), Real.log_pow]
      ring
    have hbound : -Real.log (survivalFun tailCubeLogMeasure x) ≤ 4 * Real.log x := by
      linarith [hlog_s, Real.log_le_sub_one_of_pos hlx]
    rw [Real.norm_of_nonneg (mul_nonneg hs.1.le (neg_nonneg.mpr (Real.log_neg hs.1 hs.2).le))]
    calc survivalFun tailCubeLogMeasure x * (-Real.log (survivalFun tailCubeLogMeasure x))
        ≤ survivalFun tailCubeLogMeasure x * (4 * Real.log x) :=
          mul_le_mul_of_nonneg_left hbound hs.1.le
      _ = 4 * Real.exp 1 * (x * Real.log x ^ 2)⁻¹ := by
          rw [hs_eq]; field_simp [hx0.ne', hlx.ne']
  have hpos_on : ∀ x ∈ Set.Ioi (Real.exp 1),
      0 < survivalFun tailCubeLogMeasure x * (-Real.log (survivalFun tailCubeLogMeasure x)) := by
    intro x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval (supportInterval_tailCubeLogMeasure ▸ hx)
    exact mul_pos hs.1 (neg_pos.mpr (Real.log_neg hs.1 hs.2))
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpos_on x hx).le) hdom).mpr ?_
  rw [Set.inter_eq_right.mpr fun x hx ↦ (hpos_on x hx).ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- For every `β < 1`, `((0 : ℝ), β)` lies outside `cigfDomain tailCubeLogMeasure`: for `β ≤ 0`
the integrand is `≥ 1` on `(e, ∞)`, and for `0 < β < 1` it eventually dominates `x⁻¹`. -/
theorem not_mem_cigfDomain_tailCubeLogMeasure_of_lt_one {β : ℝ} (hβ : β < 1) :
    ((0 : ℝ), β) ∉ cigfDomain tailCubeLogMeasure := by
  rw [mem_cigfDomain_iff, supportInterval_tailCubeLogMeasure]
  intro hint
  rcases le_or_gt β 0 with hβ0 | _
  · have h_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (Real.exp 1)) := by
      refine hint.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hs :=
        survivalFun_mem_Ioo_of_mem_supportInterval (supportInterval_tailCubeLogMeasure ▸ hx)
      rw [Real.norm_eq_abs, abs_one, Real.rpow_zero, one_mul]
      exact (Real.rpow_zero _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hβ0)
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := Real.exp 1) (s := 0) (by norm_num)
      (by simpa only [Real.rpow_zero] using h_one)
  · have htend : Tendsto (fun x : ℝ ↦ x ^ (1 - β) / Real.log x ^ (3 * β)) atTop atTop := by
      have h0 := (isLittleO_log_rpow_rpow_atTop (3 * β) (sub_pos.mpr hβ)).tendsto_div_nhds_zero
      refine (tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩).inv_tendsto_nhdsGT_zero.congr fun _ ↦ inv_div _ _
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hx) _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    obtain ⟨M, hM⟩ := (htend.eventually_ge_atTop (Real.exp 1 ^ β)⁻¹).exists_forall_of_atTop
    have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi (max (Real.exp 1) M)) := by
      refine (hint.mono_set (Set.Ioi_subset_Ioi (le_max_left _ _))).mono'
        measurable_inv.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_gt_e : Real.exp 1 < x := (le_max_left _ _).trans_lt hx
      have hx_pos : 0 < x := zero_lt_one.trans (exp_one_gt_one.trans hx_gt_e)
      have hlx_pos : 0 < Real.log x := Real.log_pos (exp_one_gt_one.trans hx_gt_e)
      have hMx := hM x ((le_max_right _ _).trans hx.le)
      have hs_eq : survivalFun tailCubeLogMeasure x = Real.exp 1 / (x * Real.log x ^ 3) := by
        rw [survivalFun_tailCubeLogMeasure, ite_eq_right (not_le.mpr hx_gt_e)]
      have hpow_eq : survivalFun tailCubeLogMeasure x ^ β =
          Real.exp 1 ^ β / (x ^ β * Real.log x ^ (3 * β)) := by
        rw [hs_eq, Real.div_rpow (Real.exp_pos 1).le
            (mul_pos hx_pos (pow_pos hlx_pos 3)).le,
          Real.mul_rpow hx_pos.le (pow_nonneg hlx_pos.le 3), ← Real.rpow_natCast (Real.log x) 3,
          ← Real.rpow_mul hlx_pos.le]
        ring_nf
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), Real.rpow_zero, one_mul, hpow_eq,
        le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx_pos β)
          (Real.rpow_pos_of_pos hlx_pos (3 * β)))]
      have hpos_r : 0 < Real.log x ^ (3 * β) := Real.rpow_pos_of_pos hlx_pos (3 * β)
      rw [show x⁻¹ * (x ^ β * Real.log x ^ (3 * β)) = Real.log x ^ (3 * β) / x ^ (1 - β) by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]; field_simp [hx_pos.ne'],
        div_le_iff₀ (Real.rpow_pos_of_pos hx_pos (1 - β))]
      calc Real.log x ^ (3 * β)
          = Real.exp 1 ^ β * ((Real.exp 1 ^ β)⁻¹ * Real.log x ^ (3 * β)) := by
            field_simp [(Real.rpow_pos_of_pos (Real.exp_pos 1) β).ne']
        _ ≤ Real.exp 1 ^ β * ((x ^ (1 - β) / Real.log x ^ (3 * β)) * Real.log x ^ (3 * β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMx hpos_r.le)
              (Real.rpow_nonneg (Real.exp_pos 1).le β)
        _ = Real.exp 1 ^ β * x ^ (1 - β) := by rw [div_mul_cancel₀ _ hpos_r.ne']
    exact not_integrableOn_Ioi_inv hinv_int

/-- For every `β < 1`, `cigf tailCubeLogMeasure 0 β = 0` because the integrand is not
integrable on `(e, ∞)`. -/
theorem cigf_tailCubeLogMeasure_zero_of_lt_one {β : ℝ} (hβ : β < 1) :
    cigf tailCubeLogMeasure 0 β = 0 := by
  rw [cigf_def]
  exact integral_undef fun h ↦
    not_mem_cigfDomain_tailCubeLogMeasure_of_lt_one hβ (mem_cigfDomain_iff.mpr h)

/-- Pointwise membership `((0 : ℝ), (1 : ℝ)) ∈ cigfDomain μ` does NOT imply differentiability of
`β ↦ cigf μ 0 β` at `β = 1`, nor
`InformationTheory.cumulativeResidualEntropy μ = -deriv (fun β ↦ cigf μ 0 β) 1` (justifying the
open interior margin `(0, 1 - ε) ∈ cigfDomain μ` in Propositions 2.1–2.3 and Remark 2.4): for
`μ = tailCubeLogMeasure`, `(0, 1) ∈ cigfDomain μ`, yet `cigf μ 0 β = 0` for all `β < 1` while
`cigf μ 0 1 = e / 2 > 0`, so `β ↦ cigf μ 0 β` is discontinuous (hence not differentiable) at
`1` and `InformationTheory.cumulativeResidualEntropy μ > 0 = -deriv (fun β ↦ cigf μ 0 β) 1`. -/
theorem erratum_prop21_boundary_not_differentiable :
    ((0 : ℝ), (1 : ℝ)) ∈ cigfDomain tailCubeLogMeasure ∧
      ¬ DifferentiableAt ℝ (fun β ↦ cigf tailCubeLogMeasure 0 β) 1 ∧
      InformationTheory.cumulativeResidualEntropy tailCubeLogMeasure ≠
        -deriv (fun β ↦ cigf tailCubeLogMeasure 0 β) 1 := by
  have hnd : ¬ DifferentiableAt ℝ (fun β ↦ cigf tailCubeLogMeasure 0 β) 1 := fun hdiff ↦ by
    have ht_zero : Tendsto (fun β ↦ cigf tailCubeLogMeasure 0 β) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hβ ↦
        (cigf_tailCubeLogMeasure_zero_of_lt_one hβ).symm)
    have ht_val : Tendsto (fun β ↦ cigf tailCubeLogMeasure 0 β) (𝓝[<] 1)
        (𝓝 (cigf tailCubeLogMeasure 0 1)) :=
      hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (0 : ℝ) = Real.exp 1 / 2 :=
      cigf_tailCubeLogMeasure_zero_one ▸ tendsto_nhds_unique ht_zero ht_val
    exact (div_pos (Real.exp_pos 1) zero_lt_two).ne heq
  refine ⟨mem_cigfDomain_tailCubeLogMeasure_zero_one, hnd, ?_⟩
  rw [deriv_zero_of_not_differentiableAt hnd, neg_zero]
  exact cumResEntropy_tailCubeLogMeasure_pos.ne'

/-- Reflected heavy-tailed probability measure `tailCubeLogMeasure.map Neg.neg` supported on
`(-∞, -e)` is a probability measure. -/
theorem isProbabilityMeasure_map_neg_tailCubeLogMeasure :
    IsProbabilityMeasure (tailCubeLogMeasure.map Neg.neg) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr
    instIsProbabilityMeasureTailCubeLogMeasure

/-- Reflected interior-margin counterexample at `(1, 0) ∈ cigfDomain μ` for
`InformationTheory.cumulativeEntropy`: for `μ = tailCubeLogMeasure.map Neg.neg`,
`(1, 0) ∈ cigfDomain μ`, yet `cigf μ α 0 = 0` for all `α < 1` while `cigf μ 1 0 = e / 2 > 0`,
so `α ↦ cigf μ α 0` is not differentiable at `1` and
`InformationTheory.cumulativeEntropy μ > 0 = -deriv (fun α ↦ cigf μ α 0) 1`. -/
theorem erratum_prop21_boundary_left_not_differentiable :
    ((1 : ℝ), (0 : ℝ)) ∈ cigfDomain (tailCubeLogMeasure.map Neg.neg) ∧
      ¬ DifferentiableAt ℝ (fun α ↦ cigf (tailCubeLogMeasure.map Neg.neg) α 0) 1 ∧
      InformationTheory.cumulativeEntropy (tailCubeLogMeasure.map Neg.neg) ≠
        -deriv (fun α ↦ cigf (tailCubeLogMeasure.map Neg.neg) α 0) 1 := by
  have _ := isProbabilityMeasure_map_neg_tailCubeLogMeasure
  have _ : NullSingletonClass tailCubeLogMeasure := nullSingletonClass_tailCubeLogMeasure
  have hcdf : ∀ x : ℝ,
      cdf (tailCubeLogMeasure.map Neg.neg) x = survivalFun tailCubeLogMeasure (-x) := fun x ↦ by
    rw [cdf_eq_real, survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply measurable_neg measurableSet_Iic, ← measureReal_def,
      show Neg.neg ⁻¹' Set.Iic x = Set.Ici (-x) by ext y; simp,
      measureReal_congr (Ioi_ae_eq_Ici (a := -x)).symm]
  have hsf : ∀ x : ℝ,
      survivalFun (tailCubeLogMeasure.map Neg.neg) x = cdf tailCubeLogMeasure (-x) := fun x ↦ by
    rw [survivalFun_def, hcdf, survivalFun_def, sub_sub_cancel]
  have hsupp : supportInterval (tailCubeLogMeasure.map Neg.neg) = Set.Iio (-Real.exp 1) := by
    ext x
    rw [mem_supportInterval_iff, hcdf, hsf, and_comm, ← mem_supportInterval_iff,
      supportInterval_tailCubeLogMeasure, Set.mem_Ioi, Set.mem_Iio]
    exact lt_neg
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ cigfDomain (tailCubeLogMeasure.map Neg.neg) := by
    rw [mem_cigfDomain_iff, hsupp]
    have hcongr : (fun x ↦ cdf (tailCubeLogMeasure.map Neg.neg) x ^ (1 : ℝ) *
        survivalFun (tailCubeLogMeasure.map Neg.neg) x ^ (0 : ℝ))
        =ᵐ[volume.restrict (Set.Iio (-Real.exp 1))]
        fun x ↦ cdf tailCubeLogMeasure (-x) ^ (0 : ℝ) *
          survivalFun tailCubeLogMeasure (-x) ^ (1 : ℝ) :=
      ae_restrict_of_forall_mem measurableSet_Iio fun x _ ↦ by
        dsimp only; rw [hcdf, hsf, mul_comm]
    rw [integrableOn_congr_fun_ae hcongr, ← integrable_indicator_iff measurableSet_Iio]
    have heq : (fun x ↦ (Set.Ioi (Real.exp 1)).indicator
        (fun y ↦ cdf tailCubeLogMeasure y ^ (0 : ℝ) * survivalFun tailCubeLogMeasure y ^ (1 : ℝ))
        (-1 * x)) = (Set.Iio (-Real.exp 1)).indicator
        (fun x ↦ cdf tailCubeLogMeasure (-x) ^ (0 : ℝ) *
          survivalFun tailCubeLogMeasure (-x) ^ (1 : ℝ)) := by
      ext x; by_cases hx : x < -Real.exp 1 <;>
        simp [hx, show Real.exp 1 < -x ↔ x < -Real.exp 1 from lt_neg]
    rw [← heq, integrable_comp_mul_left_iff _ (by norm_num : (-1 : ℝ) ≠ 0),
      integrable_indicator_iff measurableSet_Ioi, ← supportInterval_tailCubeLogMeasure]
    exact mem_cigfDomain_iff.mp mem_cigfDomain_tailCubeLogMeasure_zero_one
  have hfun : (fun α ↦ cigf (tailCubeLogMeasure.map Neg.neg) α 0) =
      fun α ↦ cigf tailCubeLogMeasure 0 α := by
    ext α
    rw [cigf_def, cigf_def, hsupp, supportInterval_tailCubeLogMeasure,
      setIntegral_congr_fun measurableSet_Iio
        (g := fun x ↦ cdf tailCubeLogMeasure (-x) ^ (0 : ℝ) *
          survivalFun tailCubeLogMeasure (-x) ^ α)
        (fun x _ ↦ by dsimp only; rw [hcdf, hsf, mul_comm]),
      setIntegral_congr_set (Iio_ae_eq_Iic (a := -Real.exp 1)),
      integral_comp_neg_Iic (-Real.exp 1)
        (fun x ↦ cdf tailCubeLogMeasure x ^ (0 : ℝ) * survivalFun tailCubeLogMeasure x ^ α),
      neg_neg]
  have hce : InformationTheory.cumulativeEntropy (tailCubeLogMeasure.map Neg.neg) =
      InformationTheory.cumulativeResidualEntropy tailCubeLogMeasure := by
    rw [← genCumEntropy_one, ← genCumResEntropy_one, genCumEntropy_def, genCumResEntropy_def,
      hsupp, supportInterval_tailCubeLogMeasure]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one]
    rw [setIntegral_congr_fun measurableSet_Iio
        (g := fun x ↦ survivalFun tailCubeLogMeasure (-x) *
          (-Real.log (survivalFun tailCubeLogMeasure (-x))))
        (fun x _ ↦ by dsimp only; rw [hcdf]),
      setIntegral_congr_set (Iio_ae_eq_Iic (a := -Real.exp 1)),
      integral_comp_neg_Iic (-Real.exp 1)
        (fun x ↦ survivalFun tailCubeLogMeasure x *
          (-Real.log (survivalFun tailCubeLogMeasure x))),
      neg_neg]
  have hbase := erratum_prop21_boundary_not_differentiable
  rw [hfun, hce]
  exact ⟨hmem, hbase.2.1, hbase.2.2⟩

end Prop21BoundaryDiscrepancy

/-! ### 9. Section 3, Corollary 3.1(ii): Empty negative-orthant CIGF domain -/

section Cor31iiDiscrepancy

/-- Corollary 3.1(ii) (`paper_arXiv.tex:801–804`) claims a lower bound for
$(\alpha, \beta) \in D_X \cap (\mathbb{R}^-)^2$ when $\mathrm{supp}(X) = (0, +\infty)$ and
$M_X(s) < \infty$ on $(-s_0, s_0)$. In fact, `expMeasure 1` satisfies all standing hypotheses
($M_X(s) < \infty$ on $(-1, 1)$), yet $D_X \cap (-\infty, 0]^2 = \emptyset$. -/
theorem erratum_cor31_ii_exp_not_mem_cigfDomain :
    IsProbabilityMeasure (expMeasure 1) ∧
      supportInterval (expMeasure 1) = Set.Ioi 0 ∧
      (∀ᵐ x ∂(expMeasure 1), 0 ≤ x) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, Integrable (fun x ↦ Real.exp (t * x)) (expMeasure 1)) ∧
      ∀ α β : ℝ, α ≤ 0 → β ≤ 0 → (α, β) ∉ cigfDomain (expMeasure 1) :=
  ⟨isProbabilityMeasure_expMeasure zero_lt_one, supportInterval_expMeasure zero_lt_one,
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le,
    fun _ ht ↦ (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr ht.2,
    fun _ _ hα hβ ↦ not_mem_cigfDomain_of_volume_supportInterval_eq_top
      (by rw [supportInterval_expMeasure zero_lt_one, Real.volume_Ioi]) hα hβ⟩

end Cor31iiDiscrepancy

end Papers.arxiv_2307_14290
