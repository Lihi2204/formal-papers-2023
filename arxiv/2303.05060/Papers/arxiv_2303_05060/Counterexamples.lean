module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gladwin James V., Thomas Xavier, Nicy
   Sebastian, "Stress-strength reliability estimation for type-1 pathway generated exponential
   distribution with applications to AIDS incubation time", arXiv:2303.05060 (v1),
   https://arxiv.org/abs/2303.05060v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05060.Estimation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Compiled-Source Discrepancy Counterexamples

Constructs concrete parameter and sample witnesses inside the valid parameter domain of the
$\mathrm{PGE\text{-}1}$ model demonstrating that the literal expressions printed in several
display equations of `TPE.tex` (`arXiv:2303.05060v1`) disagree with
the true mathematical quantities. All proofs are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_05060.mgf_printed_formula_ne_one_at_zero`: Section 2.1 MGF series with the
  printed denominator $(a(1-q))^{-1/\delta}$ instead of $1-q$ evaluates to $3/2 \neq 1$ at $t = 0$.
- `Papers.arxiv_2303_05060.likelihood_ratio_deriv_printed_ne_actual`: Section 2.2 printed
  derivative of $f_X(x)/g_Y(x)$ evaluates to $-36/5 \neq 72/5$ at $x = \ln(4/3)$.
- `Papers.arxiv_2303_05060.logLikelihood_printed_sum_bound_ne_actual`: Section 3.1 printed
  log-likelihood sums the $Y$-sample to $n_1$ instead of $n_2$, omitting $4\ln(3/5) \neq 0$ when
  $(n_1, n_2) = (1, 2)$.
- `Papers.arxiv_2303_05060.scoreQ_printed_ne_actual`: Section 3.1 printed
  $\partial \ell / \partial q$ has positive leading terms
  $+n_1/(\eta_1+1-q) + n_2/(\eta_2+1-q)$, differing from the true derivative by $32/15 \neq 0$.
- `Papers.arxiv_2303_05060.gradR_q_printed_ne_actual`: Section 3.2 printed
  $\partial R / \partial q$ has numerator $\eta_1 - \eta_2$ instead of $\eta_2 - \eta_1$,
  evaluating to $-1/16 \neq 1/16$.
- `Papers.arxiv_2303_05060.hessAA_printed_ne_actual`, `hessDeltaDelta_printed_ne_actual`,
  `hessLamLam_printed_ne_actual`, `hessQQ_printed_ne_actual`, `hessADelta_printed_ne_actual`,
  `hessALam_printed_ne_actual`, `hessDeltaLam_printed_ne_actual`,
  `hessDeltaQ_printed_ne_actual`, `hessEta1Q_printed_ne_actual`: counterexamples for the nine
  incorrect second-order partial derivatives in the Appendix.

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`):
- Section 2.1, displayed MGF series (`TPE.tex:178-180`): `pge1PrintedMgfSeries`,
  `mgf_printed_formula_ne_one_at_zero`.
- Section 2.2, displayed likelihood ratio derivative (`TPE.tex:192-193`):
  `pge1LikelihoodRatioPrintedDeriv`, `likelihood_ratio_deriv_printed_ne_actual`.
- Section 3.1, displayed log-likelihood (`TPE.tex:221-224`) and score $\partial \ell / \partial q$
  (`TPE.tex:244-246`): `pge1LogLikelihood`, `pge1PrintedLogLikelihood`,
  `logLikelihood_printed_sum_bound_ne_actual`, `pge1ScoreQ`, `pge1PrintedScoreQ`,
  `scoreQ_printed_ne_actual`.
- Section 3.2 & Appendix (`TPE.tex:272, 458-486`): `gradR_q_printed_ne_actual` and
  `hessAA_printed_ne_actual` through `hessEta1Q_printed_ne_actual`.

## Formalization Notes

Documents concrete counterexamples for the four compiled-source discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_05060

/-! ### Common standing-assumption and derivative helpers -/

private lemma standing_assumptions_four :
    (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (1 / 2 : ℝ) < 1 ∧ ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

private lemma log_four_thirds_mem_support :
    0 < Real.log (4 / 3) ∧ Real.log (4 / 3) < pge1UpperBound 4 1 1 (1 / 2) := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  rw [pge1UpperBound_def]
  have h1 : 1 - ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv]
  have h2 : -(1 / (1 : ℝ)) * -Real.log 2 = Real.log 2 := by ring
  rw [h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma log_five_fourths_mem_support :
    0 < Real.log (5 / 4) ∧ Real.log (5 / 4) < pge1UpperBound 4 1 1 (1 / 2) := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  rw [pge1UpperBound_def]
  have h1 : 1 - ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv]
  have h2 : -(1 / (1 : ℝ)) * -Real.log 2 = Real.log 2 := by ring
  rw [h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma sample_one_values :
    Real.exp (-(1 : ℝ) * Real.log (4 / 3)) = 3 / 4 ∧
      1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3)) = 1 / 4 ∧
      1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) =
        1 / 2 := by
  have he : Real.exp (-(1 : ℝ) * Real.log (4 / 3)) = 3 / 4 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨he, ?_, ?_⟩
  · rw [he]; norm_num
  · rw [he]; norm_num

private lemma hasDerivAt_const_div_sub (c d : ℝ) (hd : d - 1 / 2 ≠ 0) :
    HasDerivAt (fun q' : ℝ ↦ c / (d - q')) (c / (d - 1 / 2) ^ 2) (1 / 2) := by
  have hlin : HasDerivAt (fun q' : ℝ ↦ d - q') (-1) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub d
  have h := (hasDerivAt_const (1 / 2 : ℝ) c).fun_div hlin hd
  refine h.congr_deriv ?_
  ring

private lemma hasDerivAt_base_q (u : ℝ) :
    HasDerivAt (fun q' : ℝ ↦ 1 - 4 * (1 - q') * u) (4 * u) (1 / 2) := by
  have hd := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)).const_mul (4 : ℝ)).mul_const u
  simpa using hd.const_sub (1 : ℝ)

private lemma hasDerivAt_exp_neg_lam (x₀ : ℝ) :
    HasDerivAt (fun lam' : ℝ ↦ Real.exp (-lam' * x₀))
      (Real.exp (-(1 : ℝ) * x₀) * (-x₀)) 1 := by
  simpa using (((hasDerivAt_id 1).neg).mul_const x₀).exp

private lemma hasDerivAt_const_div_id (c x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t) (-(c / x₀ ^ 2)) x₀ := by
  have hd := (hasDerivAt_const x₀ c).fun_div (hasDerivAt_id x₀) hx₀
  refine hd.congr_deriv ?_
  simp [id_eq]; ring

/-! ### Erratum 1: Section 2.1 MGF prefactor (`TPE.tex:178-180`) -/

/-- Literal MGF series printed in `TPE.tex:180`, which divides `η + 1 - q` by
`(a * (1 - q)) ^ (-(1 / δ))` instead of `1 - q`. -/
@[expose] noncomputable def pge1PrintedMgfSeries (a δ lam η q t : ℝ) : ℝ :=
  ((η + 1 - q) / (a * (1 - q)) ^ (-(1 / δ))) *
    ∑' k : ℕ, ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
      (a * (1 - q)) ^ (-(k : ℝ) / δ) *
      ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1)

/-- Evaluation formula for `pge1PrintedMgfSeries`. -/
@[simp]
theorem pge1PrintedMgfSeries_apply (a δ lam η q t : ℝ) :
    pge1PrintedMgfSeries a δ lam η q t =
      ((η + 1 - q) / (a * (1 - q)) ^ (-(1 / δ))) *
        ∑' k : ℕ, ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
          (a * (1 - q)) ^ (-(k : ℝ) / δ) *
          ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1) := rfl

/-- At `a = 6`, `δ = 1`, `lam = 1`, `η = 1`, `q = 1 / 2`, all standing assumptions hold, the true
MGF at `t = 0` equals `1`, whereas the printed series `pge1PrintedMgfSeries` evaluates to
`3 / 2 ≠ 1`. -/
theorem mgf_printed_formula_ne_one_at_zero :
    (0 : ℝ) < 6 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) < 1 ∧
      ((6 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 ∧
      (∫ x, Real.exp (0 * x) * pge1Pdf 6 1 1 1 (1 / 2) x) = 1 ∧
      pge1PrintedMgfSeries 6 1 1 1 (1 / 2) 0 = 3 / 2 ∧
      pge1PrintedMgfSeries 6 1 1 1 (1 / 2) 0 ≠
        ∫ x, Real.exp (0 * x) * pge1Pdf 6 1 1 1 (1 / 2) x := by
  have htrunc : ((6 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 := by norm_num
  have hint : (∫ x, Real.exp (0 * x) * pge1Pdf 6 1 1 1 (1 / 2) x) = 1 := by
    simp only [zero_mul, Real.exp_zero, one_mul]
    exact integral_pge1Pdf_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) htrunc
  have hseries : pge1PrintedMgfSeries 6 1 1 1 (1 / 2) 0 = 3 / 2 := by
    rw [pge1PrintedMgfSeries_apply]
    have htsum :
        (∑' k : ℕ, ((ascPochhammer ℝ k).eval ((0 : ℝ) / 1) / (k.factorial : ℝ)) *
          ((6 : ℝ) * (1 - 1 / 2)) ^ (-(k : ℝ) / 1) *
          ProbabilityTheory.beta ((k : ℝ) / 1 + 1) ((1 : ℝ) / (1 - 1 / 2) + 1)) =
        ProbabilityTheory.beta 1 3 := by
      rw [tsum_eq_single 0]
      · norm_num
      · intro k hk
        rw [zero_div, ascPochhammer_ne_zero_eval_zero ℝ hk]
        simp
    rw [htsum, ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    htrunc, hint, hseries, ?_⟩
  rw [hint, hseries]
  norm_num

/-! ### Erratum 2: Section 2.2 likelihood ratio derivative (`TPE.tex:192-193`) -/

/-- Literal derivative of the likelihood ratio `f_X(x) / g_Y(x)` printed in `TPE.tex:192-193`,
which has sign `η₁ - η₂` instead of `η₂ - η₁` and exponent `(η₁ - η₂) / (1 - q)` instead of
`(η₁ - η₂) / (1 - q) - 1`. -/
@[expose] noncomputable def pge1LikelihoodRatioPrintedDeriv (a δ lam η₁ η₂ q x : ℝ) : ℝ :=
  a * δ * lam * (η₁ - η₂) * ((η₁ + 1 - q) / (η₂ + 1 - q)) * Real.exp (-lam * x) *
    (1 - Real.exp (-lam * x)) ^ (δ - 1) *
    (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q))

/-- Evaluation formula for `pge1LikelihoodRatioPrintedDeriv`. -/
@[simp]
theorem pge1LikelihoodRatioPrintedDeriv_apply (a δ lam η₁ η₂ q x : ℝ) :
    pge1LikelihoodRatioPrintedDeriv a δ lam η₁ η₂ q x =
      a * δ * lam * (η₁ - η₂) * ((η₁ + 1 - q) / (η₂ + 1 - q)) * Real.exp (-lam * x) *
        (1 - Real.exp (-lam * x)) ^ (δ - 1) *
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q)) := rfl

/-- At `a = 4`, `δ = 1`, `lam = 1`, `η₁ = 1`, `η₂ = 2`, `q = 1 / 2`, and `x = Real.log (4 / 3)`,
the true derivative of `pge1Pdf a δ lam η₁ q / pge1Pdf a δ lam η₂ q` at `x` is `72 / 5`, whereas
`pge1LikelihoodRatioPrintedDeriv` evaluates to `-36 / 5 ≠ 72 / 5`. -/
theorem likelihood_ratio_deriv_printed_ne_actual :
    (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) ≤ 2 ∧
      (1 / 2 : ℝ) < 1 ∧ ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 ∧
      0 < Real.log (4 / 3) ∧ Real.log (4 / 3) < pge1UpperBound 4 1 1 (1 / 2) ∧
      HasDerivAt (fun t ↦ pge1Pdf 4 1 1 1 (1 / 2) t / pge1Pdf 4 1 1 2 (1 / 2) t) (72 / 5)
        (Real.log (4 / 3)) ∧
      pge1LikelihoodRatioPrintedDeriv 4 1 1 1 2 (1 / 2) (Real.log (4 / 3)) = -36 / 5 ∧
      pge1LikelihoodRatioPrintedDeriv 4 1 1 1 2 (1 / 2) (Real.log (4 / 3)) ≠ 72 / 5 := by
  obtain ⟨ha, hδ, hlam, hη₁, hη₂, hq, htrunc⟩ := standing_assumptions_four
  obtain ⟨hx0, hxb⟩ := log_four_thirds_mem_support
  obtain ⟨hexp, _, hB⟩ := sample_one_values
  have hprinted :
      pge1LikelihoodRatioPrintedDeriv 4 1 1 1 2 (1 / 2) (Real.log (4 / 3)) = -36 / 5 := by
    rw [pge1LikelihoodRatioPrintedDeriv_apply, hexp]
    norm_num
  have hderiv :
      HasDerivAt (fun t ↦ pge1Pdf 4 1 1 1 (1 / 2) t / pge1Pdf 4 1 1 2 (1 / 2) t) (72 / 5)
        (Real.log (4 / 3)) := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 * t))
        (Real.exp (-(1 : ℝ) * Real.log (4 / 3)) * (-1)) (Real.log (4 / 3)) := by
      simpa using ((hasDerivAt_id (Real.log (4 / 3))).const_mul (-1 : ℝ)).exp
    have hu : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-1 * t)) ^ (1 : ℝ))
        (-(Real.exp (-(1 : ℝ) * Real.log (4 / 3)) * (-1))) (Real.log (4 / 3)) := by
      simpa only [Real.rpow_one] using he.const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-1 * t)) ^ (1 : ℝ))
        (-(4 * (1 - 1 / 2) * (-(Real.exp (-(1 : ℝ) * Real.log (4 / 3)) * (-1)))))
        (Real.log (4 / 3)) :=
      (hu.const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hbase_ne :
        1 - 4 * (1 - (1 / 2 : ℝ)) * (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) ≠ 0 := by
      rw [hB]; norm_num
    have hpow := (hd1.rpow_const (p := (-2 : ℝ)) (Or.inl hbase_ne)).const_mul ((3 : ℝ) / 5)
    have h_eq :
        (fun t ↦ pge1Pdf 4 1 1 1 (1 / 2) t / pge1Pdf 4 1 1 2 (1 / 2) t) =ᶠ[𝓝 (Real.log (4 / 3))]
          fun t ↦ ((3 : ℝ) / 5) *
            (1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-1 * t)) ^ (1 : ℝ)) ^ (-2 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx0 hxb] with t ht
      have hbt := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc ht.1 ht.2).1
      rw [pge1Pdf_apply, pge1Pdf_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h]
      set B := 1 - 4 * (1 - (1 / 2 : ℝ)) * (1 - Real.exp (-1 * t)) ^ (1 : ℝ)
      have hB2 : B ^ ((1 : ℝ) / (1 - 1 / 2)) = B ^ (2 : ℕ) := by norm_num
      have hB4 : B ^ ((2 : ℝ) / (1 - 1 / 2)) = B ^ (4 : ℕ) := by norm_num
      rw [hB2, hB4, Real.rpow_neg hbt.le]
      have hBne : B ≠ 0 := hbt.ne'
      field_simp [hBne]
      norm_num
      ring
    refine (hpow.congr_of_eventuallyEq h_eq).congr_deriv ?_
    rw [hexp]
    norm_num
  refine ⟨ha, hδ, hlam, hη₁, hη₂, by norm_num, hq, htrunc, hx0, hxb, hderiv, hprinted, ?_⟩
  rw [hprinted]
  norm_num

/-! ### Erratum 3: Section 3.1 log-likelihood sum bound & `∂ℓ/∂q` (`TPE.tex:224, 244`) -/

/-- Literal two-sample log-likelihood printed in `TPE.tex:221-224` when `n₁ ≤ n₂`, where the
final `Y`-sample sum erroneously uses upper index `n₁` instead of `n₂`. -/
@[expose] noncomputable def pge1PrintedLogLikelihood {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a δ lam η₁ η₂ q : ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) : ℝ :=
  (n₁ : ℝ) * Real.log (η₁ + 1 - q) + (n₂ : ℝ) * Real.log (η₂ + 1 - q) +
    ((n₁ + n₂ : ℕ) : ℝ) * Real.log (a * δ * lam) -
    lam * (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
    (δ - 1) * (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))) +
    (η₁ / (1 - q)) * ∑ i : Fin n₁,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q)) * ∑ j : Fin n₁,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y (Fin.castLE h j)) ^ δ))

/-- For `n₁ = 1`, `n₂ = 2`, `x = ![Real.log (4 / 3)]`, and
`y = ![Real.log (4 / 3), Real.log (5 / 4)]`, summing the final `Y`-term up to `n₁` instead of `n₂`
drops `4 * Real.log (3 / 5) ≠ 0`. -/
theorem logLikelihood_printed_sum_bound_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let y : Fin 2 → ℝ := ![Real.log (4 / 3), Real.log (5 / 4)]
    (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 ∧
      (∀ i, 0 < x i ∧ x i < pge1UpperBound 4 1 1 (1 / 2)) ∧
      (∀ j, 0 < y j ∧ y j < pge1UpperBound 4 1 1 (1 / 2)) ∧
      pge1LogLikelihood 1 2 x y 4 1 1 1 2 (1 / 2) -
        pge1PrintedLogLikelihood (by decide : 1 ≤ 2) 4 1 1 1 2 (1 / 2) x y =
        4 * Real.log (3 / 5) ∧
      pge1PrintedLogLikelihood (by decide : 1 ≤ 2) 4 1 1 1 2 (1 / 2) x y ≠
        pge1LogLikelihood 1 2 x y 4 1 1 1 2 (1 / 2) := by
  dsimp only
  obtain ⟨ha, hδ, hlam, hη₁, hη₂, hq, htrunc⟩ := standing_assumptions_four
  have hx : ∀ i : Fin 1, 0 < (![Real.log (4 / 3)] : Fin 1 → ℝ) i ∧
      (![Real.log (4 / 3)] : Fin 1 → ℝ) i < pge1UpperBound 4 1 1 (1 / 2) := by
    intro i; fin_cases i; exact log_four_thirds_mem_support
  have hy : ∀ j : Fin 2, 0 < (![Real.log (4 / 3), Real.log (5 / 4)] : Fin 2 → ℝ) j ∧
      (![Real.log (4 / 3), Real.log (5 / 4)] : Fin 2 → ℝ) j < pge1UpperBound 4 1 1 (1 / 2) := by
    intro j; fin_cases j
    · exact log_four_thirds_mem_support
    · exact log_five_fourths_mem_support
  have hdiff :
      pge1LogLikelihood 1 2 ![Real.log (4 / 3)] ![Real.log (4 / 3), Real.log (5 / 4)]
        4 1 1 1 2 (1 / 2) -
      pge1PrintedLogLikelihood (by decide : 1 ≤ 2) 4 1 1 1 2 (1 / 2) ![Real.log (4 / 3)]
        ![Real.log (4 / 3), Real.log (5 / 4)] = 4 * Real.log (3 / 5) := by
    simp only [pge1LogLikelihood_apply]
    dsimp only [pge1PrintedLogLikelihood]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.castLE_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hexp54 : Real.exp (-(1 : ℝ) * Real.log (5 / 4)) = 4 / 5 := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hval :
        1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * Real.log (5 / 4))) ^ (1 : ℝ) =
          3 / 5 := by
      rw [hexp54]; norm_num
    rw [hval, Real.rpow_one, Real.rpow_one]
    ring
  have hlog_ne : Real.log (3 / 5) ≠ 0 :=
    Real.log_ne_zero.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  refine ⟨ha, hδ, hlam, hη₁, hη₂, hq, htrunc, hx, hy, hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (by norm_num) hlog_ne hdiff.symm

/-- Literal first-order partial derivative `∂ℓ/∂q` printed in `TPE.tex:244-246`, which has `+`
instead of `-` on the first two terms `n₁ / (η₁ + 1 - q)` and `n₂ / (η₂ + 1 - q)`. -/
@[expose] noncomputable def pge1PrintedScoreQ {n₁ n₂ : ℕ} (a δ lam η₁ η₂ q : ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) : ℝ :=
  (n₁ : ℝ) / (η₁ + 1 - q) + (n₂ : ℝ) / (η₂ + 1 - q) +
    (η₁ / (1 - q) ^ 2) * ∑ i : Fin n₁,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q) ^ 2) * ∑ j : Fin n₂,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) +
    (η₁ / (1 - q)) * ∑ i : Fin n₁,
      (a * (1 - Real.exp (-lam * x i)) ^ δ) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q)) * ∑ j : Fin n₂,
      (a * (1 - Real.exp (-lam * y j)) ^ δ) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- At `n₁ = 1`, `n₂ = 1`, `x = ![Real.log (4 / 3)]`, `y = ![Real.log (4 / 3)]`, `a = 4`,
`δ = 1`, `lam = 1`, `η₁ = 1`, `η₂ = 2`, `q = 1 / 2`, `pge1ScoreQ` is the true `q`-derivative of
`pge1LogLikelihood`, and `pge1PrintedScoreQ - pge1ScoreQ = 32 / 15 ≠ 0`. -/
theorem scoreQ_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ((4 : ℝ) * (1 - 1 / 2)) ^ (-(1 / (1 : ℝ))) < 1 ∧
      (∀ i, 0 < x i ∧ x i < pge1UpperBound 4 1 1 (1 / 2)) ∧
      HasDerivAt (fun q' ↦ pge1LogLikelihood 1 1 x x 4 1 1 1 2 q')
        (pge1ScoreQ 1 1 x x 4 1 1 1 2 (1 / 2)) (1 / 2) ∧
      pge1PrintedScoreQ 4 1 1 1 2 (1 / 2) x x -
        pge1ScoreQ 1 1 x x 4 1 1 1 2 (1 / 2) = 32 / 15 ∧
      pge1PrintedScoreQ 4 1 1 1 2 (1 / 2) x x ≠
        pge1ScoreQ 1 1 x x 4 1 1 1 2 (1 / 2) := by
  dsimp only
  obtain ⟨ha, hδ, hlam, hη₁, hη₂, hq, htrunc⟩ := standing_assumptions_four
  have hx : ∀ i : Fin 1, 0 < (![Real.log (4 / 3)] : Fin 1 → ℝ) i ∧
      (![Real.log (4 / 3)] : Fin 1 → ℝ) i < pge1UpperBound 4 1 1 (1 / 2) := by
    intro i; fin_cases i; exact log_four_thirds_mem_support
  have hderiv :
      HasDerivAt (fun q' ↦ pge1LogLikelihood 1 1 ![Real.log (4 / 3)] ![Real.log (4 / 3)]
          4 1 1 1 2 q')
        (pge1ScoreQ 1 1 ![Real.log (4 / 3)] ![Real.log (4 / 3)] 4 1 1 1 2 (1 / 2)) (1 / 2) :=
    hasDerivAt_pge1LogLikelihood_q ha hδ hlam hη₁ hη₂ hq htrunc hx hx
  have hdiff :
      pge1PrintedScoreQ 4 1 1 1 2 (1 / 2) ![Real.log (4 / 3)] ![Real.log (4 / 3)] -
      pge1ScoreQ 1 1 ![Real.log (4 / 3)] ![Real.log (4 / 3)] 4 1 1 1 2 (1 / 2) = 32 / 15 := by
    dsimp only [pge1PrintedScoreQ]
    simp only [pge1ScoreQ_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  refine ⟨ha, hδ, hlam, hη₁, hη₂, hq, htrunc, hx, hderiv, hdiff, ?_⟩
  linarith

/-! ### Erratum 4: Appendix second-order partial derivatives (`TPE.tex:458-486`) -/

/-- Appendix `∂²ℓ/∂a²` (`TPE.tex:458`): the printed formula has `+` instead of `-` on the two
sample sums, giving `1 / 4` instead of the true derivative `-1 / 2`. -/
theorem hessAA_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let printed : ℝ :=
      -((2 : ℝ) / 4 ^ 2) +
        1 * (1 - 1 / 2) * ((1 - Real.exp (-1 * x 0)) ^ (2 * (1 : ℝ)) /
          (1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-1 * x 0)) ^ (1 : ℝ)) ^ 2) +
        2 * (1 - 1 / 2) * ((1 - Real.exp (-1 * x 0)) ^ (2 * (1 : ℝ)) /
          (1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-1 * x 0)) ^ (1 : ℝ)) ^ 2)
    HasDerivAt (fun a' ↦ pge1ScoreA 1 1 x x a' 1 1 1 2 (1 / 2)) (-1 / 2) 4 ∧
      printed = 1 / 4 ∧ printed ≠ -1 / 2 := by
  intro x printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hprinted : printed = 1 / 4 := by
    dsimp only [printed, x, Matrix.cons_val_zero]; rw [hB, hu]; norm_num
  have hderiv : HasDerivAt (fun a' ↦ pge1ScoreA 1 1 x x a' 1 1 1 2 (1 / 2)) (-1 / 2) 4 := by
    dsimp only [x]
    simp only [pge1ScoreA_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    have ha0 := hasDerivAt_const_div_id (((1 + 1 : ℕ) : ℝ)) 4 (by norm_num)
    set u := (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ)
    have hBa : HasDerivAt (fun a' : ℝ ↦ 1 - a' * (1 - 1 / 2) * u)
        (-(1 * (1 - 1 / 2) * u)) 4 := by
      have hd :=
        (((hasDerivAt_id (4 : ℝ)).mul_const (1 - (1 / 2 : ℝ))).mul_const u).const_sub (1 : ℝ)
      simpa using hd
    have hBne : 1 - (4 : ℝ) * (1 - 1 / 2) * u ≠ 0 := by rw [hB]; norm_num
    have hq := (hasDerivAt_const (4 : ℝ) u).fun_div hBa hBne
    refine ((ha0.fun_sub (hq.const_mul (1 : ℝ))).fun_sub (hq.const_mul (2 : ℝ))).congr_deriv ?_
    have hu4 : u = 1 / 4 := by dsimp only [u]; rw [Real.rpow_one]; exact hu
    rw [hu4]; norm_num
  refine ⟨hderiv, hprinted, ?_⟩
  rw [hprinted]; norm_num

/-- Appendix `∂²ℓ/∂δ²` (`TPE.tex:460`): the printed formula uses `-(n₁ + n₂)^2 / δ^2` instead of
`-(n₁ + n₂) / δ^2`, differing from the true second partial derivative by `-2 ≠ 0`. -/
theorem hessDeltaDelta_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let u := 1 - Real.exp (-1 * x 0)
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let trueVal : ℝ := -((2 : ℝ) / 1 ^ 2) -
      1 * (4 * u ^ (1 : ℝ) * (Real.log u) ^ 2 / B ^ 2) -
      2 * (4 * u ^ (1 : ℝ) * (Real.log u) ^ 2 / B ^ 2)
    let printed : ℝ := -((2 : ℝ) ^ 2 / 1 ^ 2) -
      1 * (4 * u ^ (1 : ℝ) * (Real.log u) ^ 2 / B ^ 2) -
      2 * (4 * u ^ (1 : ℝ) * (Real.log u) ^ 2 / B ^ 2)
    HasDerivAt (fun δ' ↦ pge1ScoreDelta 1 1 x x 4 δ' 1 1 2 (1 / 2)) trueVal 1 ∧
      printed - trueVal = -2 ∧ printed ≠ trueVal := by
  intro x u B trueVal printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hu_pos : 0 < 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3)) := by rw [hu]; norm_num
  have hB_ne :
      1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) ≠ 0 := by
    rw [hB]; norm_num
  have hderiv : HasDerivAt (fun δ' ↦ pge1ScoreDelta 1 1 x x 4 δ' 1 1 2 (1 / 2)) trueVal 1 := by
    dsimp only [trueVal, B, u, x]
    simp only [pge1ScoreDelta_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    have hd0 := hasDerivAt_const_div_id (((1 + 1 : ℕ) : ℝ)) 1 (by norm_num)
    set u₀ := 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))
    have hpow : HasDerivAt (fun δ' : ℝ ↦ u₀ ^ δ') (Real.log u₀ * 1 * u₀ ^ (1 : ℝ)) 1 :=
      (hasDerivAt_id 1).const_rpow hu_pos
    have hnum : HasDerivAt (fun δ' : ℝ ↦ 4 * u₀ ^ δ' * Real.log u₀)
        (4 * (Real.log u₀ * 1 * u₀ ^ (1 : ℝ)) * Real.log u₀) 1 :=
      (hpow.const_mul 4).mul_const (Real.log u₀)
    have hden : HasDerivAt (fun δ' : ℝ ↦ 1 - 4 * (1 - 1 / 2) * u₀ ^ δ')
        (-(4 * (1 - 1 / 2) * (Real.log u₀ * 1 * u₀ ^ (1 : ℝ)))) 1 := by
      simpa using (hpow.const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hq := hnum.fun_div hden hB_ne
    have hc1 := hasDerivAt_const (1 : ℝ) (Real.log u₀ + Real.log u₀)
    have htot := ((hd0.fun_add hc1).fun_sub (hq.const_mul 1)).fun_sub (hq.const_mul 2)
    refine htot.congr_deriv ?_
    set B₀ := 1 - (4 : ℝ) * (1 - 1 / 2) * u₀ ^ (1 : ℝ)
    have hBne : B₀ ≠ 0 := hB_ne
    norm_num
    field_simp [hBne]
    dsimp only [B₀]
    rw [Real.rpow_one]
    ring
  have hdiff : printed - trueVal = -2 := by dsimp only [printed, trueVal]; ring
  refine ⟨hderiv, hdiff, ?_⟩
  linarith

/-- Appendix `∂²ℓ/∂λ²` (`TPE.tex:463-466`): at `δ = 1`, the true derivative wrt `λ` is
`-2 - 36 * (Real.log (4 / 3)) ^ 2`, whereas the printed formula evaluates to
`-2 + (225 / 4) * (Real.log (4 / 3)) ^ 2`. -/
theorem hessLamLam_printed_ne_actual :
    let x₀ : ℝ := Real.log (4 / 3)
    let x : Fin 1 → ℝ := ![x₀]
    let e := Real.exp (-1 * x₀)
    let u := 1 - e
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let trueVal : ℝ := -2 - 36 * x₀ ^ 2
    let printed : ℝ :=
      ((1 : ℝ) - 1) * ((x₀ ^ 2 * Real.exp (-2 * 1 * x₀) +
          x₀ ^ 2 * Real.exp (-2 * 1 * x₀) * (1 - Real.exp (-2 * 1 * x₀))) / u ^ 2 +
        (x₀ ^ 2 * Real.exp (-2 * 1 * x₀) +
          x₀ ^ 2 * Real.exp (-2 * 1 * x₀) * (1 - Real.exp (-2 * 1 * x₀))) / u ^ 2) -
      (2 : ℝ) / 1 ^ 2 +
      (1 * 4 ^ 2 * x₀ ^ 2 * 1 * e ^ 2 * (1 - 1 / 2) + B * 4 * 1 * x₀ ^ 2 * e ^ 2 * u) / B ^ 2 +
      (2 * 4 ^ 2 * x₀ ^ 2 * 1 * e ^ 2 * (1 - 1 / 2) + B * 4 * 1 * x₀ ^ 2 * e ^ 2 * u) / B ^ 2
    HasDerivAt (fun lam' ↦ pge1ScoreLam 1 1 x x 4 1 lam' 1 2 (1 / 2)) trueVal 1 ∧
      printed = -2 + (225 / 4) * x₀ ^ 2 ∧ printed ≠ trueVal := by
  intro x₀ x e u B trueVal printed
  obtain ⟨he, hu, hB⟩ := sample_one_values
  have hprinted : printed = -2 + (225 / 4) * x₀ ^ 2 := by
    dsimp only [printed, B, u, e, x₀]; rw [hB, hu, he]; ring
  have hderiv : HasDerivAt (fun lam' ↦ pge1ScoreLam 1 1 x x 4 1 lam' 1 2 (1 / 2)) trueVal 1 := by
    dsimp only [trueVal, x, x₀]
    simp only [pge1ScoreLam_apply, Fin.sum_univ_one, Matrix.cons_val_zero, sub_self, zero_mul,
      add_zero, Real.rpow_zero, mul_one, Real.rpow_one]
    set x₁ := Real.log (4 / 3)
    have hl0 := hasDerivAt_const_div_id (((1 + 1 : ℕ) : ℝ)) 1 (by norm_num)
    have he_d := hasDerivAt_exp_neg_lam x₁
    have hB_d : HasDerivAt (fun lam' : ℝ ↦ 1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-lam' * x₁)))
        (-(4 * (1 - 1 / 2) * (-(Real.exp (-(1 : ℝ) * x₁) * (-x₁))))) 1 := by
      simpa using ((he_d.const_sub (1 : ℝ)).const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hBne : 1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * x₁)) ≠ 0 := by
      rw [show 1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * x₁)) = 1 / 2 by
        simpa [x₁] using (show 1 - (4 : ℝ) * (1 - 1 / 2) *
          (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) = 1 / 2 by rw [he]; norm_num)]
      norm_num
    have hq1 := (he_d.const_mul (1 * 4 * x₁)).fun_div hB_d hBne
    have hq2 := (he_d.const_mul (2 * 4 * x₁)).fun_div hB_d hBne
    have htot := ((hl0.fun_sub (hasDerivAt_const (1 : ℝ) (x₁ + x₁))).fun_sub hq1).fun_sub hq2
    refine htot.congr_deriv ?_
    have he34 : Real.exp (-(1 : ℝ) * x₁) = 3 / 4 := he
    rw [he34]; norm_num; ring
  have hx0_pos : 0 < x₀ := Real.log_pos (by norm_num)
  refine ⟨hderiv, hprinted, ?_⟩
  dsimp only [trueVal]; rw [hprinted]; nlinarith

/-- Appendix `∂²ℓ/∂q²` (`TPE.tex:467-470`): the printed formula has `+` instead of `-` on the
first two terms and coefficient `1 / (1 - q)^2` instead of `2 / (1 - q)^2`, differing from the
true second partial derivative by `-5128 / 225 ≠ 0`. -/
theorem hessQQ_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let u := (1 - Real.exp (-1 * x 0)) ^ (1 : ℝ)
    let B := 1 - 4 * (1 - 1 / 2) * u
    let trueVal : ℝ :=
      -(1 : ℝ) / (1 + 1 - 1 / 2) ^ 2 - (1 : ℝ) / (2 + 1 - 1 / 2) ^ 2 +
        (2 / (1 - 1 / 2) ^ 3) * (1 * Real.log B + 2 * Real.log B) +
        (2 / (1 - 1 / 2) ^ 2) * (1 * 4 * u / B + 2 * 4 * u / B) -
        (1 / (1 - 1 / 2)) * (1 * 4 ^ 2 * u ^ 2 / B ^ 2 + 2 * 4 ^ 2 * u ^ 2 / B ^ 2)
    let printed : ℝ :=
      (1 : ℝ) / (1 + 1 - 1 / 2) ^ 2 + (1 : ℝ) / (2 + 1 - 1 / 2) ^ 2 +
        (2 / (1 - 1 / 2) ^ 3) * (1 * Real.log B + 2 * Real.log B) +
        (1 / (1 - 1 / 2) ^ 2) * (1 * 4 * u / B + 2 * 4 * u / B) -
        (1 / (1 - 1 / 2)) * (1 * 4 ^ 2 * u ^ 2 / B ^ 2 + 2 * 4 ^ 2 * u ^ 2 / B ^ 2)
    HasDerivAt (fun q' ↦ pge1ScoreQ 1 1 x x 4 1 1 1 2 q') trueVal (1 / 2) ∧
      printed - trueVal = -5128 / 225 ∧ printed ≠ trueVal := by
  intro x u B trueVal printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hu1 : (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) = 1 / 4 := by
    rw [Real.rpow_one]; exact hu
  have hB_pos : 0 < 1 - (4 : ℝ) * (1 - 1 / 2) *
      (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) := by rw [hB]; norm_num
  have hderiv : HasDerivAt (fun q' ↦ pge1ScoreQ 1 1 x x 4 1 1 1 2 q') trueVal (1 / 2) := by
    dsimp only [trueVal, B, u, x]
    simp only [pge1ScoreQ_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    have hd1 := hasDerivAt_const_div_sub (-((1 : ℕ) : ℝ)) (1 + 1) (by norm_num)
    have hd2 := hasDerivAt_const_div_sub (((1 : ℕ) : ℝ)) (2 + 1) (by norm_num)
    set u₀ := (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ)
    have hinv1q : HasDerivAt (fun q' : ℝ ↦ 1 - q') (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have hinv_sq : HasDerivAt (fun q' : ℝ ↦ (1 - q') ^ 2) (2 * (1 - 1 / 2) * (-1)) (1 / 2) := by
      simpa using hinv1q.fun_pow 2
    have hq_sq1 : HasDerivAt (fun q' : ℝ ↦ (1 : ℝ) / (1 - q') ^ 2)
        (2 / (1 - 1 / 2) ^ 3) (1 / 2) := by
      have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_div hinv_sq (by norm_num)
      refine h.congr_deriv ?_
      norm_num
    have hq_sq2 : HasDerivAt (fun q' : ℝ ↦ (2 : ℝ) / (1 - q') ^ 2)
        (4 / (1 - 1 / 2) ^ 3) (1 / 2) := by
      have h := (hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).fun_div hinv_sq (by norm_num)
      refine h.congr_deriv ?_
      norm_num
    have hq_lin1 := hasDerivAt_const_div_sub 1 1 (by norm_num)
    have hq_lin2 := hasDerivAt_const_div_sub 2 1 (by norm_num)
    have hBq := hasDerivAt_base_q u₀
    have hlogB := hBq.log hB_pos.ne'
    have hratB : HasDerivAt (fun q' : ℝ ↦ (4 * u₀) / (1 - 4 * (1 - q') * u₀))
        (-(4 * u₀ * (4 * u₀)) / (1 - 4 * (1 - 1 / 2) * u₀) ^ 2) (1 / 2) := by
      have h := (hasDerivAt_const (1 / 2 : ℝ) (4 * u₀)).fun_div hBq hB_pos.ne'
      refine h.congr_deriv ?_
      ring
    have htot := ((((hd1.fun_sub hd2).fun_add (hq_sq1.fun_mul hlogB)).fun_add
      (hq_sq2.fun_mul hlogB)).fun_add (hq_lin1.fun_mul hratB)).fun_add (hq_lin2.fun_mul hratB)
    refine htot.congr_deriv ?_
    have hu_eq : u₀ = 1 / 4 := hu1
    have hB_eq : 1 - 4 * (1 - (1 / 2 : ℝ)) * u₀ = 1 / 2 := hB
    rw [hB_eq, hu_eq]; norm_num; ring
  have hdiff : printed - trueVal = -5128 / 225 := by
    dsimp only [printed, trueVal, B, u, x, Matrix.cons_val_zero]; rw [hB, hu1]; norm_num; ring
  refine ⟨hderiv, hdiff, ?_⟩
  intro h; rw [h, sub_self] at hdiff; norm_num at hdiff

/-- Appendix `∂²ℓ/∂a∂δ` (`TPE.tex:475-476`): the printed formula has `+` instead of `-` on both
sample sums, giving `3 * Real.log (1 / 4)` instead of the true `-3 * Real.log (1 / 4)`. -/
theorem hessADelta_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let u := 1 - Real.exp (-1 * x 0)
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let printed : ℝ :=
      1 * (4 * (1 - 1 / 2) * u ^ (2 * (1 : ℝ)) * Real.log u / B ^ 2 +
        u ^ (1 : ℝ) * Real.log u / B) +
      2 * (4 * (1 - 1 / 2) * u ^ (2 * (1 : ℝ)) * Real.log u / B ^ 2 +
        u ^ (1 : ℝ) * Real.log u / B)
    HasDerivAt (fun δ' ↦ pge1ScoreA 1 1 x x 4 δ' 1 1 2 (1 / 2)) (-3 * Real.log (1 / 4)) 1 ∧
      printed = 3 * Real.log (1 / 4) ∧ printed ≠ -3 * Real.log (1 / 4) := by
  intro x u B printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hu_pos : 0 < 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3)) := by rw [hu]; norm_num
  have hB_ne :
      1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) ≠ 0 := by
    rw [hB]; norm_num
  have hprinted : printed = 3 * Real.log (1 / 4) := by
    dsimp only [printed, B, u, x, Matrix.cons_val_zero]; rw [hB, hu]; norm_num; ring
  have hderiv :
      HasDerivAt (fun δ' ↦ pge1ScoreA 1 1 x x 4 δ' 1 1 2 (1 / 2)) (-3 * Real.log (1 / 4)) 1 := by
    dsimp only [x]
    simp only [pge1ScoreA_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    set u₀ := 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))
    have hpow : HasDerivAt (fun δ' : ℝ ↦ u₀ ^ δ') (Real.log u₀ * 1 * u₀ ^ (1 : ℝ)) 1 :=
      (hasDerivAt_id 1).const_rpow hu_pos
    have hden : HasDerivAt (fun δ' : ℝ ↦ 1 - 4 * (1 - 1 / 2) * u₀ ^ δ')
        (-(4 * (1 - 1 / 2) * (Real.log u₀ * 1 * u₀ ^ (1 : ℝ)))) 1 := by
      simpa using (hpow.const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hq := hpow.fun_div hden hB_ne
    have htot := ((hasDerivAt_const (1 : ℝ) (((1 + 1 : ℕ) : ℝ) / 4)).fun_sub
      (hq.const_mul 1)).fun_sub (hq.const_mul 2)
    refine htot.congr_deriv ?_
    have hu_eq : u₀ = 1 / 4 := hu
    rw [hu_eq]; norm_num; ring
  have hlog_neg : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨hderiv, hprinted, ?_⟩
  rw [hprinted]; linarith

/-- Appendix `∂²ℓ/∂a∂λ` (`TPE.tex:478`): the printed formula has `+` instead of `-` on both
sample sums, giving `9 * Real.log (4 / 3)` instead of the true `-9 * Real.log (4 / 3)`. -/
theorem hessALam_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let e := Real.exp (-1 * Real.log (4 / 3))
    let u := 1 - e
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let printed : ℝ :=
      1 * 1 * Real.log (4 / 3) * e * u ^ ((1 : ℝ) - 1) / B ^ 2 +
        2 * 1 * Real.log (4 / 3) * e * u ^ ((1 : ℝ) - 1) / B ^ 2
    HasDerivAt (fun lam' ↦ pge1ScoreA 1 1 x x 4 1 lam' 1 2 (1 / 2)) (-9 * Real.log (4 / 3)) 1 ∧
      printed = 9 * Real.log (4 / 3) ∧ printed ≠ -9 * Real.log (4 / 3) := by
  intro x e u B printed
  obtain ⟨he, _, hB⟩ := sample_one_values
  have hprinted : printed = 9 * Real.log (4 / 3) := by
    dsimp only [printed, B, u, e]; rw [hB, he, sub_self, Real.rpow_zero]; ring
  have hderiv :
      HasDerivAt (fun lam' ↦ pge1ScoreA 1 1 x x 4 1 lam' 1 2 (1 / 2))
        (-9 * Real.log (4 / 3)) 1 := by
    dsimp only [x]
    simp only [pge1ScoreA_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Real.rpow_one]
    set x₁ := Real.log (4 / 3)
    have he_d := hasDerivAt_exp_neg_lam x₁
    have hu_d : HasDerivAt (fun lam' : ℝ ↦ 1 - Real.exp (-lam' * x₁))
        (-(Real.exp (-(1 : ℝ) * x₁) * (-x₁))) 1 := he_d.const_sub (1 : ℝ)
    have hB_d : HasDerivAt (fun lam' : ℝ ↦ 1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-lam' * x₁)))
        (-(4 * (1 - 1 / 2) * (-(Real.exp (-(1 : ℝ) * x₁) * (-x₁))))) 1 :=
      (hu_d.const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hBne : 1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * x₁)) ≠ 0 := by
      rw [show 1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * x₁)) = 1 / 2 by
        simpa [x₁] using hB]
      norm_num
    have hq := hu_d.fun_div hB_d hBne
    have htot := ((hasDerivAt_const (1 : ℝ) (((1 + 1 : ℕ) : ℝ) / 4)).fun_sub
      (hq.const_mul 1)).fun_sub (hq.const_mul 2)
    refine htot.congr_deriv ?_
    have he34 : Real.exp (-(1 : ℝ) * x₁) = 3 / 4 := he
    rw [he34]; norm_num; ring
  have hx0_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨hderiv, hprinted, ?_⟩
  rw [hprinted]; linarith

/-- Appendix `∂²ℓ/∂δ∂λ` (`TPE.tex:481-482`): the printed formula has wrong signs and missing
factors on the second terms, giving `18 * x₀ + 48 * Real.log (1 / 4)` instead of the true
`-12 * x₀ - 36 * x₀ * Real.log (1 / 4)` at `x₀ = Real.log (4 / 3)`. -/
theorem hessDeltaLam_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let e := Real.exp (-1 * Real.log (4 / 3))
    let u := 1 - e
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let trueVal : ℝ := -12 * Real.log (4 / 3) - 36 * Real.log (4 / 3) * Real.log (1 / 4)
    let printed : ℝ :=
      (Real.log (4 / 3) * e / u + (1 * 4 * Real.log u + B * 4 * Real.log (4 / 3) * e) / B ^ 2) +
        (Real.log (4 / 3) * e / u + (2 * 4 * Real.log u + B * 4 * Real.log (4 / 3) * e) / B ^ 2)
    HasDerivAt (fun lam' ↦ pge1ScoreDelta 1 1 x x 4 1 lam' 1 2 (1 / 2)) trueVal 1 ∧
      printed = 18 * Real.log (4 / 3) + 48 * Real.log (1 / 4) ∧ printed ≠ trueVal := by
  intro x e u B trueVal printed
  obtain ⟨he, hu, hB⟩ := sample_one_values
  have hu_pos : 0 < 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3)) := by rw [hu]; norm_num
  have hB_ne :
      1 - (4 : ℝ) * (1 - 1 / 2) * (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) ≠ 0 := by
    rw [hB]; norm_num
  have hprinted : printed = 18 * Real.log (4 / 3) + 48 * Real.log (1 / 4) := by
    dsimp only [printed, B, u, e]; rw [hB, hu, he]; ring
  have hderiv :
      HasDerivAt (fun lam' ↦ pge1ScoreDelta 1 1 x x 4 1 lam' 1 2 (1 / 2)) trueVal 1 := by
    dsimp only [trueVal, x]
    simp only [pge1ScoreDelta_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Real.rpow_one]
    set x₁ := Real.log (4 / 3)
    have he_d := hasDerivAt_exp_neg_lam x₁
    have hu_d : HasDerivAt (fun lam' : ℝ ↦ 1 - Real.exp (-lam' * x₁))
        (-(Real.exp (-(1 : ℝ) * x₁) * (-x₁))) 1 := he_d.const_sub (1 : ℝ)
    have hlogu := hu_d.log hu_pos.ne'
    have hnum := (hu_d.const_mul 4).fun_mul hlogu
    have hden : HasDerivAt (fun lam' : ℝ ↦ 1 - 4 * (1 - 1 / 2) * (1 - Real.exp (-lam' * x₁)))
        (-(4 * (1 - 1 / 2) * (-(Real.exp (-(1 : ℝ) * x₁) * (-x₁))))) 1 :=
      (hu_d.const_mul (4 * (1 - (1 / 2 : ℝ)))).const_sub (1 : ℝ)
    have hq := hnum.fun_div hden (by simpa [x₁] using hB_ne)
    have htot := (((hasDerivAt_const (1 : ℝ) (((1 + 1 : ℕ) : ℝ) / 1)).fun_add
      (hlogu.fun_add hlogu)).fun_sub (hq.const_mul 1)).fun_sub (hq.const_mul 2)
    refine htot.congr_deriv ?_
    have he34 : Real.exp (-(1 : ℝ) * x₁) = 3 / 4 := he
    have hu14 : 1 - Real.exp (-(1 : ℝ) * x₁) = 1 / 4 := hu
    rw [hu14, he34]; norm_num; ring
  have hx0_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hx0_le : Real.log (4 / 3) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hlog14_le : Real.log (1 / 4) ≤ -3 / 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  refine ⟨hderiv, hprinted, ?_⟩
  dsimp only [trueVal]; rw [hprinted]; nlinarith

/-- Appendix `∂²ℓ/∂δ∂q` (`TPE.tex:483`): the printed formula has `-` instead of `+` on both
sample sums, giving `-12 * Real.log (1 / 4)` instead of the true `12 * Real.log (1 / 4)`. -/
theorem hessDeltaQ_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let u := 1 - Real.exp (-1 * x 0)
    let B := 1 - 4 * (1 - 1 / 2) * u ^ (1 : ℝ)
    let printed : ℝ :=
      -(1 * 4 ^ 2 * u ^ (2 * (1 : ℝ)) * Real.log u / B ^ 2) -
        2 * 4 ^ 2 * u ^ (2 * (1 : ℝ)) * Real.log u / B ^ 2
    HasDerivAt (fun q' ↦ pge1ScoreDelta 1 1 x x 4 1 1 1 2 q') (12 * Real.log (1 / 4)) (1 / 2) ∧
      printed = -12 * Real.log (1 / 4) ∧ printed ≠ 12 * Real.log (1 / 4) := by
  intro x u B printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hprinted : printed = -12 * Real.log (1 / 4) := by
    dsimp only [printed, B, u, x, Matrix.cons_val_zero]; rw [hB, hu]; norm_num; ring
  have hderiv :
      HasDerivAt (fun q' ↦ pge1ScoreDelta 1 1 x x 4 1 1 1 2 q')
        (12 * Real.log (1 / 4)) (1 / 2) := by
    dsimp only [x]
    simp only [pge1ScoreDelta_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    set u₀ := 1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))
    have hBq := hasDerivAt_base_q (u₀ ^ (1 : ℝ))
    have hBne : 1 - (4 : ℝ) * (1 - 1 / 2) * u₀ ^ (1 : ℝ) ≠ 0 := by rw [hB]; norm_num
    have hq := (hasDerivAt_const (1 / 2 : ℝ) (4 * u₀ ^ (1 : ℝ) * Real.log u₀)).fun_div hBq hBne
    have htot := ((hasDerivAt_const (1 / 2 : ℝ)
        ((((1 + 1 : ℕ) : ℝ) / 1) + (Real.log u₀ + Real.log u₀))).fun_sub
      (hq.const_mul 1)).fun_sub (hq.const_mul 2)
    refine htot.congr_deriv ?_
    have hu_eq : u₀ = 1 / 4 := hu
    rw [hu_eq]; norm_num; ring
  have hlog_neg : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨hderiv, hprinted, ?_⟩
  rw [hprinted]; linarith

/-- Appendix `∂²ℓ/∂η₁∂q` (`TPE.tex:485-486`): the printed formula has `-` instead of `+` on the
`ln B` sum, differing from the true mixed partial derivative by `-8 * Real.log (1 / 2) ≠ 0`. -/
theorem hessEta1Q_printed_ne_actual :
    let x : Fin 1 → ℝ := ![Real.log (4 / 3)]
    let u := (1 - Real.exp (-1 * x 0)) ^ (1 : ℝ)
    let B := 1 - 4 * (1 - 1 / 2) * u
    let trueVal : ℝ :=
      (1 : ℝ) / (1 + 1 - 1 / 2) ^ 2 + Real.log B / (1 - 1 / 2) ^ 2 + (4 * u) / ((1 - 1 / 2) * B)
    let printed : ℝ :=
      (1 : ℝ) / (1 + 1 - 1 / 2) ^ 2 - Real.log B / (1 - 1 / 2) ^ 2 + (4 * u) / ((1 - 1 / 2) * B)
    HasDerivAt (fun q' ↦ pge1ScoreEta1 1 x 4 1 1 1 q') trueVal (1 / 2) ∧
      printed - trueVal = -8 * Real.log (1 / 2) ∧ printed ≠ trueVal := by
  intro x u B trueVal printed
  obtain ⟨_, hu, hB⟩ := sample_one_values
  have hB_pos : 0 < 1 - (4 : ℝ) * (1 - 1 / 2) *
      (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ) := by rw [hB]; norm_num
  have hderiv : HasDerivAt (fun q' ↦ pge1ScoreEta1 1 x 4 1 1 1 q') trueVal (1 / 2) := by
    dsimp only [trueVal, B, u, x]
    simp only [pge1ScoreEta1_apply, Fin.sum_univ_one, Matrix.cons_val_zero]
    have hd1 := hasDerivAt_const_div_sub (((1 : ℕ) : ℝ)) (1 + 1) (by norm_num)
    set u₀ := (1 - Real.exp (-(1 : ℝ) * Real.log (4 / 3))) ^ (1 : ℝ)
    have hq1 := hasDerivAt_const_div_sub 1 1 (by norm_num)
    have hlogB := (hasDerivAt_base_q u₀).log hB_pos.ne'
    refine (hd1.fun_add (hq1.fun_mul hlogB)).congr_deriv ?_
    have hu_eq : u₀ = 1 / 4 := by dsimp only [u₀]; rw [Real.rpow_one]; exact hu
    have hB_eq : 1 - 4 * (1 - (1 / 2 : ℝ)) * u₀ = 1 / 2 := hB
    rw [hB_eq, hu_eq]; norm_num; ring
  have hdiff : printed - trueVal = -8 * Real.log (1 / 2) := by
    dsimp only [printed, trueVal, B, u, x, Matrix.cons_val_zero]; rw [hB]; ring
  have hlog_neg : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  refine ⟨hderiv, hdiff, ?_⟩
  linarith

/-- Section 3.2 `∂R/∂q` (`TPE.tex:272`): the printed formula uses numerator `η₁ - η₂` instead of
`η₂ - η₁`, evaluating to `-1 / 16` instead of the true derivative `1 / 16` at
`(η₁, η₂, q) = (1, 2, 1 / 2)`. -/
theorem gradR_q_printed_ne_actual :
    let printed : ℝ := (1 - 2) / (1 + 2 + 2 * (1 - 1 / 2)) ^ 2
    HasDerivAt (fun q' ↦ pge1StressStrength 1 2 q') (1 / 16) (1 / 2) ∧
      printed = -1 / 16 ∧ printed ≠ 1 / 16 := by
  intro printed
  have hprinted : printed = -1 / 16 := by dsimp only [printed]; norm_num
  have hderiv : HasDerivAt (fun q' ↦ pge1StressStrength 1 2 q') (1 / 16) (1 / 2) := by
    simp only [pge1StressStrength_apply]
    have hnum := (hasDerivAt_id (1 / 2 : ℝ)).const_sub ((2 : ℝ) + 1)
    have hd := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)).const_mul (2 : ℝ)).const_add
      ((1 : ℝ) + 2)
    refine (hnum.fun_div hd (by norm_num)).congr_deriv ?_
    norm_num
  refine ⟨hderiv, hprinted, ?_⟩
  rw [hprinted]; norm_num

end Papers.arxiv_2303_05060
