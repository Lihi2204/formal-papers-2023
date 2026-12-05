module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich,
   "Decoupling Maximal Inequalities", arXiv:2302.14150 (main.tex),
   https://arxiv.org/abs/2302.14150. Original paper copyright (c) 2023-2024 Aryeh Kontorovich,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied. See
   Papers/arxiv-2302.14150/README.md. -/

public import PaperLib.Probability.Independence.Tuplewise
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli Decoupling Maximal Inequalities

This module formalizes the Bernoulli decoupling maximal inequalities from Sections 2 and 4 of
Aryeh Kontorovich, *Decoupling Maximal Inequalities* (`arXiv:2302.14150`).

Given a finite collection of Bernoulli random variables $(X_i)_{i \in \iota}$ on a probability
space $(\Omega, P)$ with marginal laws $X_i \sim \mathrm{Bernoulli}(p_i)$ and a mutually
independent Bernoulli collection $(X'_i)_{i \in \iota}$ on $(\Omega', Q)$ with the same marginals,
the expected maximum $\mathbb{E}[\max_i X_i]$ coincides (when $\iota$ is nonempty) with the
positivity probability $P(\sum_i X_i > 0)$:

1. **Bernoulli moments and max-to-sum identities**: almost-everywhere $\{0, 1\}$-valuedness,
   $L^2$ and $L^1$ integrability, second-moment and independent-product expectation formulas,
   $\mathbb{E}[\max_i X_i] = P(\sum_i X_i > 0)$ for nonempty finite index types, and
   $Q(\sum_i X'_i > 0) = 1 - \prod_i (1 - p_i)$ under mutual independence.
2. **Pinelis upper decoupling**: for arbitrary dependence among the $(X_i)$,
   $P(\sum_i X_i > 0) \le \min\{\sum_i p_i, 1\} \le \frac{e}{e - 1} Q(\sum_i X'_i > 0)$.
3. **Pairwise independent and negatively correlated lower decoupling**: via the Paley–Zygmund
   second-moment bound and Berend's polynomial factorization
   $2 S^2 - (S + S^2)(1 - \Pi) = S(S + \Pi + S \Pi - 1) \ge 0$, pairwise independence—and more
   generally negative pairwise covariance $\mathbb{E}[X_i X_j] \le p_i p_j$ for $i \ne j$—yields
   $\frac{1}{2} Q(\sum_i X'_i > 0) \le P(\sum_i X_i > 0)$.
4. **Beyond negative covariance**: quantifying positive off-diagonal covariance violations via
   $\eta_{ij} = (\mathbb{E}[X_i X_j] - p_i p_j)_+$ (`posPairCov`), quadratic scale
   $B = S + S^2$ (`bernoulliQuadScale`), and total violation $H = \sum_{i, j} \eta_{ij}$
   (`posPairCovSum`) yields the general lower bound
   $\frac{1}{2}(1 - \frac{H}{B + H}) Q(\sum_i X'_i > 0) \le P(\sum_i X_i > 0)$ and its linear
   regime $H \le \kappa B$ corollary with constant $\frac{1}{2(1 + \kappa)}$.
5. **Non-vacuity witnesses**: Bernstein's three-variable exclusive-or family on `Fin 3` lifted to
   $\{0, 1\} \subset \mathbb{R}$ (pairwise independent, not mutually independent) and a positively
   correlated Bernoulli pair on `Fin 2` where negative covariance fails yet positive-violation
   decoupling yields a strictly positive lower bound.

## Main declarations

- `Papers.«arxiv-2302.14150».ae_eq_zero_or_eq_one_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».hasLaw_bernoulliMeasure_of_ae_zero_or_one`,
  `Papers.«arxiv-2302.14150».memLp_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integrable_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integrable_mul_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_sq_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_mul_eq_of_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure`,
  and
`Papers.«arxiv-2302.14150».iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure`
  (Bernoulli moments, `{0, 1}`-valued law equivalence, max-to-sum expectation identity, and
  independent positivity probability).
- `Papers.«arxiv-2302.14150».measureReal_sum_pos_le_min_sum_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».min_le_exp_div_sub_one_mul_one_sub_exp_neg`,
  `Papers.«arxiv-2302.14150».measureReal_sum_pos_le_exp_div_sub_one_mul`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul_of_hasLaw_bernoulliMeasure`:
  Pinelis's upper decoupling inequality with constant $e / (e - 1)$.
- `Papers.«arxiv-2302.14150».berend_poly_nonneg`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_eq_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_le_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_integral_mul_le`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_integral_mul_eq`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_covariance_nonpos`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_pairwise_indepFun`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_isTuplewiseIndepFun_two`:
  Berend's inequality, pairwise-independent second moment of $\sum_i X_i$, and lower decoupling
  under negative pairwise covariance, pairwise uncorrelatedness, pairwise independence, and
  $2$-tuplewise independence.
- `Papers.«arxiv-2302.14150».posPairCov`, `Papers.«arxiv-2302.14150».bernoulliQuadScale`,
  `Papers.«arxiv-2302.14150».posPairCovSum`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_le_bernoulliQuadScale_add_posPairCovSum`,
  `Papers.«arxiv-2302.14150».div_add_ge_mul_one_sub_div_of_div_ge`,
  `Papers.«arxiv-2302.14150».half_mul_bernoulliQuadScale_mul_measureReal_sum_pos_le`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_measureReal_sum_pos_le_of_sum_pos`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_measureReal_sum_pos_le`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_integral_finsetSup'_le`,
  `Papers.«arxiv-2302.14150».inv_two_mul_one_add_mul_measureReal_sum_pos_le`:
  quantified positive pairwise covariance relaxation, expectation form, and linear-regime
  corollary.
- `Papers.«arxiv-2302.14150».exists_pairwise_not_iIndepFun_bernoulli_decoupling_witness`,
  `Papers.«arxiv-2302.14150».exists_posPairCovSum_pos_bernoulli_decoupling_witness`:
  concrete intended-domain witnesses separating pairwise from mutual independence and negative
  covariance from positive covariance.

## Source correspondence

- Section 2 (`main.tex`, lines 327–353, 381–384, 518–522):
  `Papers.«arxiv-2302.14150».ae_eq_zero_or_eq_one_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».hasLaw_bernoulliMeasure_of_ae_zero_or_one`,
  `Papers.«arxiv-2302.14150».memLp_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integrable_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integrable_mul_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_sq_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_mul_eq_of_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure`,
  and
`Papers.«arxiv-2302.14150».iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure`
  (Bernoulli moments, `{0, 1}`-valued law equivalence, and independent positivity probability).
- Proposition 1 (`\label{prop:pinelis}`, `main.tex`, lines 363–386):
  `Papers.«arxiv-2302.14150».measureReal_sum_pos_le_min_sum_of_hasLaw_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».min_le_exp_div_sub_one_mul_one_sub_exp_neg`,
  `Papers.«arxiv-2302.14150».measureReal_sum_pos_le_exp_div_sub_one_mul`,
  `Papers.«arxiv-2302.14150».integral_finsetSup'_le_exp_div_sub_one_mul_of_hasLaw_bernoulliMeasure`.
- Proposition 2 and negative-covariance remark (`\label{prop:main}`, `\eqref{eq:Z^2}`, `main.tex`,
  lines 449–582, 631–638):
  `Papers.«arxiv-2302.14150».berend_poly_nonneg`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_eq_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_le_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_integral_mul_le`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_integral_mul_eq`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_covariance_nonpos`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_pairwise_indepFun`,
  `Papers.«arxiv-2302.14150».half_mul_integral_finsetSup'_le_of_pairwise_indepFun_bernoulliMeasure`,
  `Papers.«arxiv-2302.14150».half_mul_measureReal_sum_pos_le_of_isTuplewiseIndepFun_two`.
- Section 4 and Proposition 5 (`\label{prop:eta}`, `main.tex`, lines 751–829):
  `Papers.«arxiv-2302.14150».posPairCov`, `Papers.«arxiv-2302.14150».bernoulliQuadScale`,
  `Papers.«arxiv-2302.14150».posPairCovSum`,
  `Papers.«arxiv-2302.14150».integral_sq_sum_le_bernoulliQuadScale_add_posPairCovSum`,
  `Papers.«arxiv-2302.14150».div_add_ge_mul_one_sub_div_of_div_ge`,
  `Papers.«arxiv-2302.14150».half_mul_bernoulliQuadScale_mul_measureReal_sum_pos_le`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_measureReal_sum_pos_le_of_sum_pos`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_measureReal_sum_pos_le`,
  `Papers.«arxiv-2302.14150».half_mul_one_sub_div_mul_integral_finsetSup'_le`,
  `Papers.«arxiv-2302.14150».inv_two_mul_one_add_mul_measureReal_sum_pos_le`.
-/

public section

namespace Papers.arxiv_2302_14150

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Bernoulli `HasLaw`, integrability, moments, and max-to-sum identities -/

section BernoulliMomentsAndMax

/-- A real random variable with law `Ber(1, 0, p)` takes values in `{0, 1}` almost everywhere. -/
theorem ae_eq_zero_or_eq_one_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1 := by
  have hm : Measurable fun x : ℝ ↦ x = 0 ∨ x = 1 :=
    measurableSet_setOfPred.mp ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1))
  rw [hX.ae_iff hm, ae_iff]
  have hcompl : MeasurableSet {x : ℝ | ¬ (x = 0 ∨ x = 1)} :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
  exact bernoulliMeasure_apply_of_notMem_of_notMem p hcompl (by simp) (by simp)

/-- Conversely, any a.e. measurable real random variable taking values in `{0, 1}` almost
everywhere on a probability space `(Ω, P)` has law `Ber(1, 0, P.real {ω | X ω = 1})`. -/
theorem hasLaw_bernoulliMeasure_of_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) :
    HasLaw X Ber((1 : ℝ), 0, ⟨P.real {ω | X ω = 1}, by simp⟩) P := by
  let Y : Ω → ℝ := hX_meas.mk X
  have hYm : Measurable Y := hX_meas.measurable_mk
  have hXY : X =ᵐ[P] Y := hX_meas.ae_eq_mk
  let s : Set Ω := {ω | Y ω = 1}
  have hs : MeasurableSet s := hYm (measurableSet_singleton 1)
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℝ) hs.nullMeasurableSet
  have hind_ae : s.indicator (1 : Ω → ℝ) =ᵐ[P] X := by
    filter_upwards [hXY, hX01] with ω hω h01
    rcases h01 with h0 | h1
    · have hnot : ω ∉ s := by
        change Y ω ≠ 1
        rw [← hω, h0]
        norm_num
      rw [Set.indicator_of_notMem hnot, h0]
    · have hmem : ω ∈ s := by
        change Y ω = 1
        rw [← hω, h1]
      rw [Set.indicator_of_mem hmem, Pi.one_apply, h1]
  have hs_ae : s =ᵐ[P] {ω | X ω = 1} := by
    filter_upwards [hXY] with ω hω
    simp [s, hω]
  have hp : (⟨P.real s, by simp⟩ : unitInterval) = ⟨P.real {ω | X ω = 1}, by simp⟩ := by
    apply Subtype.ext
    change P.real s = P.real {ω | X ω = 1}
    rw [measureReal_def, measure_congr hs_ae, ← measureReal_def]
  rw [hp] at hlaw
  exact hlaw.congr hind_ae.symm

/-- A real random variable with law `Ber(1, 0, p)` belongs to `L²(P)`. -/
theorem memLp_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    MemLp X 2 P :=
  hX.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integrable_bernoulliMeasure (1 : ℝ) 0 p fun x ↦ x ^ 2))

/-- A real random variable with law `Ber(1, 0, p)` is integrable under `P`. -/
theorem integrable_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    Integrable X P :=
  hX.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 p id)

/-- The pointwise product of two real Bernoulli random variables on `(Ω, P)` is integrable. -/
theorem integrable_mul_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q : unitInterval} {X Y : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (hY : HasLaw Y Ber((1 : ℝ), 0, q) P) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  (memLp_of_hasLaw_bernoulliMeasure hX).integrable_mul (memLp_of_hasLaw_bernoulliMeasure hY)

/-- A real random variable with law `Ber(1, 0, p)` has second raw moment `p`. -/
theorem integral_sq_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∫ ω, X ω ^ 2 ∂P = (p : ℝ) := by
  have hcomp := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_def] at hcomp
  rw [hcomp, integral_bernoulliMeasure]
  simp

/-- If `X` and `Y` are independent real Bernoulli random variables with parameters `p` and `q`,
then `∫ ω, X ω * Y ω ∂P = p * q`. -/
theorem integral_mul_eq_of_indepFun_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q : unitInterval} {X Y : Ω → ℝ}
    (h_indep : IndepFun X Y P) (hX : HasLaw X Ber((1 : ℝ), 0, p) P)
    (hY : HasLaw Y Ber((1 : ℝ), 0, q) P) :
    ∫ ω, X ω * Y ω ∂P = (p : ℝ) * (q : ℝ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [h_indep.integral_fun_mul_eq_mul_integral hX.aemeasurable.aestronglyMeasurable
    hY.aemeasurable.aestronglyMeasurable,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hY]

private lemma bernoulliDec_exists_measurable_mk {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    ∃ Y : ι → Ω → ℝ, (∀ i, Measurable (Y i)) ∧ (∀ i, HasLaw (Y i) Ber((1 : ℝ), 0, p i) P) ∧
      (∀ i, X i =ᵐ[P] Y i) ∧ (∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω) ∧
      (∀ᵐ ω ∂P, ∀ i, Y i ω = 0 ∨ Y i ω = 1) := by
  let Y : ι → Ω → ℝ := fun i ↦ (hX i).aemeasurable.mk (X i)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hX i).aemeasurable.measurable_mk
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).aemeasurable.ae_eq_mk
  have hY_law : ∀ i, HasLaw (Y i) Ber((1 : ℝ), 0, p i) P :=
    fun i ↦ (hX i).congr (hXY i).symm
  have hXY_all : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  have hY01 : ∀ᵐ ω ∂P, ∀ i, Y i ω = 0 ∨ Y i ω = 1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_zero_or_eq_one_of_hasLaw_bernoulliMeasure (hY_law i)
  exact ⟨Y, hYm, hY_law, hXY, hXY_all, hY01⟩

private lemma bernoulliDec_sum_pos_iff_exists_eq_one {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    0 < ∑ i, v i ↔ ∃ i, v i = 1 := by
  have hv_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ v i := fun i _ ↦ by
    rcases hv i with h0 | h1 <;> linarith
  refine ⟨fun hpos ↦ ?_, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hall0 : ∀ i ∈ (Finset.univ : Finset ι), v i = 0 := fun i _ ↦
      (hv i).resolve_right (hno i)
    rw [Finset.sum_eq_zero hall0] at hpos
    exact lt_irrefl 0 hpos
  · have hle : v i₀ ≤ ∑ i, v i := Finset.single_le_sum hv_nn (Finset.mem_univ i₀)
    linarith

/-- For a nonempty finite family of real Bernoulli random variables `(X i)_{i : ι}` on `(Ω, P)`,
the expected pointwise maximum `∫ ω, sup'_i X_i(ω) ∂P` equals `P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) =
      P.real {ω | 0 < ∑ i, X i ω} := by
  obtain ⟨Y, hYm, -, -, hXY_all, hY01⟩ := bernoulliDec_exists_measurable_mk hX
  let S : Set Ω := {ω | 0 < ∑ i, Y i ω}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦ hYm i)
  have hS_ae : ({ω | 0 < ∑ i, X i ω} : Set Ω) =ᵐ[P] S := by
    filter_upwards [hXY_all] with ω hω
    simp [S, hω]
  have hsup_ae : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) =ᵐ[P]
      S.indicator (1 : Ω → ℝ) := by
    filter_upwards [hXY_all, hY01] with ω hω h01
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω) :=
      Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ hω i
    rw [hsup_eq]
    by_cases hmem : ω ∈ S
    · have hex : ∃ i, Y i ω = 1 := (bernoulliDec_sum_pos_iff_exists_eq_one h01).mp hmem
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
          rcases h01 i with h0 | h1 <;> linarith
      · exact hi₀ ▸ Finset.le_sup' (fun i ↦ Y i ω) (Finset.mem_univ i₀)
    · have hall0 : ∀ i, Y i ω = 0 := fun i ↦ by
        rcases h01 i with h0 | h1
        · exact h0
        · exfalso
          exact hmem ((bernoulliDec_sum_pos_iff_exists_eq_one h01).mpr ⟨i, h1⟩)
      rw [Set.indicator_of_notMem hmem]
      exact le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by rw [hall0 i])
        (by obtain ⟨i₀⟩ := ‹Nonempty ι›; exact (hall0 i₀) ▸
          Finset.le_sup' (fun i ↦ Y i ω) (Finset.mem_univ i₀))
  rw [integral_congr_ae hsup_ae, integral_indicator_one hS_meas, measureReal_def,
    measure_congr hS_ae.symm, ← measureReal_def]

/-- For a mutually independent finite family of real Bernoulli random variables `(X i)_{i : ι}` on
`(Ω, P)` with parameters `p i`, the positivity probability satisfies
`P.real {ω | 0 < ∑ i, X i ω} = 1 - ∏ i, (1 - p i)`. -/
theorem iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    P.real {ω | 0 < ∑ i, X i ω} = 1 - ∏ i, (1 - (p i : ℝ)) := by
  obtain ⟨Y, hYm, hY_law, hXY, hXY_all, hY01⟩ := bernoulliDec_exists_measurable_mk hX
  have hY_indep : iIndepFun Y P := (iIndepFun_congr hXY).mp h_indep
  let A : Set Ω := ⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' {(0 : ℝ)}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.biInter Finset.univ.countable_toSet fun i _ ↦
      hYm i (measurableSet_singleton 0)
  have hset_ae : ({ω | 0 < ∑ i, X i ω} : Set Ω) =ᵐ[P] Aᶜ := by
    filter_upwards [hXY_all, hY01] with ω hω h01
    simp only [Set.mem_compl_iff, A, Set.mem_iInter, Finset.mem_univ,
      forall_const, Set.mem_preimage, Set.mem_singleton_iff]
    rw [show (∑ i, X i ω) = ∑ i, Y i ω from Finset.sum_congr rfl fun i _ ↦ hω i,
      bernoulliDec_sum_pos_iff_exists_eq_one h01]
    constructor
    · rintro ⟨i, hi⟩ hall
      linarith [hall i]
    · intro hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, (h01 i).resolve_left hi⟩
  have hP_eq : P.real {ω | 0 < ∑ i, X i ω} = 1 - P.real A := by
    rw [measureReal_def, measure_congr hset_ae, ← measureReal_def,
      probReal_compl_eq_one_sub hA_meas]
  have hA_prod : P A = ∏ i ∈ (Finset.univ : Finset ι), P (Y i ⁻¹' {(0 : ℝ)}) :=
    hY_indep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ {(0 : ℝ)})
      (fun _ _ ↦ measurableSet_singleton 0)
  have hA_real : P.real A = ∏ i, (1 - (p i : ℝ)) := by
    rw [measureReal_def, hA_prod, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def]
    have hm := (hY_law i).measureReal_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)
    simpa [Set.preimage] using hm
  rw [hP_eq, hA_real]

end BernoulliMomentsAndMax

/-! ### 2. Pinelis upper decoupling -/

section PinelisUpperDecoupling

/-- For any finite family of real Bernoulli random variables `(X i)_{i : ι}` with parameters `p i`
on a probability space `(Ω, P)`, `P.real {ω | 0 < ∑ i, X i ω} ≤ min (∑ i, p i) 1`. -/
theorem measureReal_sum_pos_le_min_sum_of_hasLaw_bernoulliMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    P.real {ω | 0 < ∑ i, X i ω} ≤ min (∑ i, (p i : ℝ)) 1 := by
  refine le_min ?_ ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  obtain ⟨Y, hYm, hY_law, -, hXY_all, hY01⟩ := bernoulliDec_exists_measurable_mk hX
  let S : Set Ω := {ω | 0 < ∑ i, Y i ω}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦ hYm i)
  have hS_ae : ({ω | 0 < ∑ i, X i ω} : Set Ω) =ᵐ[P] S := by
    filter_upwards [hXY_all] with ω hω
    simp [S, hω]
  have h_ind_le : S.indicator (1 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ ∑ i, Y i ω := by
    filter_upwards [hY01] with ω h01
    have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ Y i ω := fun i _ ↦ by
      rcases h01 i with h0 | h1 <;> linarith
    by_cases hmem : ω ∈ S
    · obtain ⟨i₀, hi₀⟩ := (bernoulliDec_sum_pos_iff_exists_eq_one h01).mp hmem
      rw [Set.indicator_of_mem hmem, Pi.one_apply, ← hi₀]
      exact Finset.single_le_sum hnn (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg hnn
  have hsum_int : Integrable (fun ω ↦ ∑ i, Y i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_of_hasLaw_bernoulliMeasure (hY_law i)
  have hint_le := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS_meas) hsum_int h_ind_le
  rw [integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_of_hasLaw_bernoulliMeasure (hY_law i)] at hint_le
  have hmean : (∑ i, ∫ ω, Y i ω ∂P) = ∑ i, (p i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hY_law i)
  rw [measureReal_def, measure_congr hS_ae, ← measureReal_def]
  linarith

/-- Concavity-secant bound at `1`: for every `S ≥ 0`,
`min S 1 ≤ (e / (e - 1)) * (1 - exp (-S))`. -/
theorem min_le_exp_div_sub_one_mul_one_sub_exp_neg {S : ℝ} (hS : 0 ≤ S) :
    min S 1 ≤ (Real.exp 1 / (Real.exp 1 - 1)) * (1 - Real.exp (-S)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr he1
  have hc_pos : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos he_pos hsub_pos
  have hexp_neg1 : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg]
    field_simp [he_pos.ne']
  by_cases hS1 : S ≤ 1
  · rw [min_eq_left hS1]
    have hconv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
      hS (sub_nonneg.mpr hS1) (by ring)
    simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
    have hsec : S * ((Real.exp 1 - 1) / Real.exp 1) ≤ 1 - Real.exp (-S) := by
      rw [← hexp_neg1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsec hc_pos.le
    have hcancel : (Real.exp 1 / (Real.exp 1 - 1)) * (S * ((Real.exp 1 - 1) / Real.exp 1)) = S := by
      field_simp [he_pos.ne', hsub_pos.ne']
    linarith
  · push Not at hS1
    rw [min_eq_right hS1.le]
    have hexp_le : Real.exp (-S) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h1sub : (Real.exp 1 - 1) / Real.exp 1 ≤ 1 - Real.exp (-S) := by
      rw [← hexp_neg1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1sub hc_pos.le
    have hcancel : (Real.exp 1 / (Real.exp 1 - 1)) * ((Real.exp 1 - 1) / Real.exp 1) = 1 := by
      field_simp [he_pos.ne', hsub_pos.ne']
    linarith

/-- **Pinelis's Bernoulli upper decoupling inequality**: for any finite collection `(X i)_{i : ι}`
of Bernoulli(`p i`) random variables on `(Ω, P)` and any mutually independent collection
`(X' i)_{i : ι}` of Bernoulli(`p i`) random variables on `(Ω', Q)`,
`P.real {ω | 0 < ∑ i, X i ω} ≤ (e / (e - 1)) * Q.real {ω' | 0 < ∑ i, X' i ω'}`. -/
theorem measureReal_sum_pos_le_exp_div_sub_one_mul
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) :
    P.real {ω | 0 < ∑ i, X i ω} ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * Q.real {ω' | 0 < ∑ i, X' i ω'} := by
  let S : ℝ := ∑ i, (p i : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hc_nn : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) :=
    div_nonneg (Real.exp_nonneg 1) (sub_nonneg.mpr he1.le)
  have hM : P.real {ω | 0 < ∑ i, X i ω} ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * (1 - Real.exp (-S)) :=
    (measureReal_sum_pos_le_min_sum_of_hasLaw_bernoulliMeasure hX).trans
      (min_le_exp_div_sub_one_mul_one_sub_exp_neg hS)
  have hprod_le : ∏ i, (1 - (p i : ℝ)) ≤ Real.exp (-S) := by
    have hstep : ∏ i, (1 - (p i : ℝ)) ≤ ∏ i, Real.exp (-(p i : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ ↦ unitInterval.one_sub_nonneg (p i)) fun i _ ↦ by
        linarith [Real.add_one_le_exp (-(p i : ℝ))]
    rw [← Real.exp_sum, Finset.sum_neg_distrib] at hstep
    exact hstep
  have hQ : 1 - Real.exp (-S) ≤ Q.real {ω' | 0 < ∑ i, X' i ω'} := by
    rw [iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX']
    linarith
  exact hM.trans (mul_le_mul_of_nonneg_left hQ hc_nn)

/-- Expectation form of Pinelis's upper decoupling inequality on a nonempty finite index type `ι`:
`∫ ω, sup'_i X_i(ω) ∂P ≤ (e / (e - 1)) * ∫ ω', sup'_i X'_i(ω') ∂Q`. -/
theorem integral_finsetSup'_le_exp_div_sub_one_mul_of_hasLaw_bernoulliMeasure
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) ≤
      (Real.exp 1 / (Real.exp 1 - 1)) *
        ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q := by
  rw [integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX,
    integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX']
  exact measureReal_sum_pos_le_exp_div_sub_one_mul hX hX' h_indep

end PinelisUpperDecoupling

/-! ### 3. Pairwise independent lower decoupling and negative covariance relaxation -/

section PairwiseLowerDecoupling

private lemma bernoulliDec_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (p : ι → unitInterval) :
    1 - ∑ i ∈ s, (p i : ℝ) ≤ ∏ i ∈ s, (1 - (p i : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hpa0 : 0 ≤ (p a : ℝ) := unitInterval.nonneg (p a)
    have hpa1 : 0 ≤ 1 - (p a : ℝ) := unitInterval.one_sub_nonneg (p a)
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - (p i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ unitInterval.one_sub_nonneg (p i)
    have hsum_nn : 0 ≤ ∑ i ∈ s, (p i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
    by_cases h1 : 0 ≤ 1 - ∑ i ∈ s, (p i : ℝ)
    · have hmul := mul_le_mul_of_nonneg_left ih hpa1
      nlinarith
    · nlinarith

/-- **Berend's polynomial inequality**: for any finite family `p : ι → [0, 1]`, with
`S = ∑ i, p i` and `P = ∏ i, (1 - p i)`, one has
`0 ≤ 2 * S ^ 2 - (S + S ^ 2) * (1 - P)`. -/
theorem berend_poly_nonneg {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 ≤ 2 * (∑ i, (p i : ℝ)) ^ 2 -
      ((∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2) * (1 - ∏ i, (1 - (p i : ℝ))) := by
  let S : ℝ := ∑ i, (p i : ℝ)
  let prodP : ℝ := ∏ i, (1 - (p i : ℝ))
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  have hprodP : 0 ≤ prodP := Finset.prod_nonneg fun i _ ↦ unitInterval.one_sub_nonneg (p i)
  have hweier : 1 - S ≤ prodP := bernoulliDec_one_sub_sum_le_prod Finset.univ p
  have hfactor : 2 * S ^ 2 - (S + S ^ 2) * (1 - prodP) = S * (S + prodP + S * prodP - 1) := by
    ring
  change 0 ≤ 2 * S ^ 2 - (S + S ^ 2) * (1 - prodP)
  rw [hfactor]
  refine mul_nonneg hS ?_
  by_cases hS1 : 1 ≤ S
  · nlinarith
  · nlinarith

private lemma bernoulliDec_integral_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P = ∑ i, ∑ j, ∫ ω, X i ω * X j ω ∂P := by
  have hexp : (fun ω ↦ (∑ i, X i ω) ^ 2) = fun ω ↦ ∑ i, ∑ j, X i ω * X j ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_mul_of_hasLaw_bernoulliMeasure (hX i) (hX j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_finsetSum Finset.univ fun j _ ↦
    integrable_mul_of_hasLaw_bernoulliMeasure (hX i) (hX j)

/-- For a pairwise independent finite family `(X i)_{i : ι}` of Bernoulli(`p i`) random variables
on `(Ω, P)`, `∫ ω, (∑ i, X i ω) ^ 2 ∂P = ∑ i, p i + (∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2`. -/
theorem integral_sq_sum_eq_of_pairwise_indepFun_bernoulliMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P =
      (∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2 - ∑ i, (p i : ℝ) ^ 2 := by
  classical
  rw [bernoulliDec_integral_sq_sum hX]
  have hterm : ∀ i j : ι, ∫ ω, X i ω * X j ω ∂P =
      (p i : ℝ) * (p j : ℝ) + if i = j then (p i : ℝ) - (p i : ℝ) ^ 2 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (fun ω ↦ X i ω * X i ω) = fun ω ↦ X i ω ^ 2 := by ext ω; ring
      rw [hsq, integral_sq_of_hasLaw_bernoulliMeasure (hX i)]
      ring
    · simp only [hij, ↓reduceIte, add_zero]
      exact integral_mul_eq_of_indepFun_bernoulliMeasure (h_pair hij) (hX i) (hX j)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_sub_distrib, ← Finset.sum_mul_sum, ← sq]
  ring

/-- Upper bound on the second moment of `∑ i, X i` under pairwise independence:
`∫ ω, (∑ i, X i ω) ^ 2 ∂P ≤ ∑ i, p i + (∑ i, p i) ^ 2`. -/
theorem integral_sq_sum_le_of_pairwise_indepFun_bernoulliMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P ≤ (∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2 := by
  rw [integral_sq_sum_eq_of_pairwise_indepFun_bernoulliMeasure hX h_pair]
  have hsq_nn : 0 ≤ ∑ i, (p i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

private lemma bernoulliDec_sq_sum_le_integral_sq_mul_measureReal_sum_pos
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hS : 0 < ∑ i, (p i : ℝ)) :
    (∑ i, (p i : ℝ)) ^ 2 ≤
      (∫ ω, (∑ i, X i ω) ^ 2 ∂P) * P.real {ω | 0 < ∑ i, X i ω} := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  have hZ_Lp : MemLp Z 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_of_hasLaw_bernoulliMeasure (hX i)
  have hZ_mean : P[Z] = ∑ i, (p i : ℝ) := by
    change (∫ ω, ∑ i, X i ω ∂P) = ∑ i, (p i : ℝ)
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_of_hasLaw_bernoulliMeasure (hX i)]
    exact Finset.sum_congr rfl fun i _ ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX i)
  have hpz := cantelli_paley_zygmund_gt hZ_Lp (hZ_mean ▸ hS) zero_lt_one
  simp only [sub_zero, one_pow, one_mul, zero_mul] at hpz
  have hvar_eq : variance Z P + P[Z] ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
    have hsub := variance_eq_sub hZ_Lp
    change variance Z P = (∫ ω, Z ω ^ 2 ∂P) - P[Z] ^ 2 at hsub
    linarith
  have hden_pos : 0 < ∫ ω, Z ω ^ 2 ∂P := by
    rw [← hvar_eq, hZ_mean]
    exact add_pos_of_nonneg_of_pos (variance_nonneg Z P) (sq_pos_of_pos hS)
  rw [hvar_eq, hZ_mean, div_le_iff₀ hden_pos, mul_comm] at hpz
  exact hpz

private lemma bernoulliDec_measureReal_sum_pos_eq_zero_of_sum_eq_zero
    {Ω' ι : Type*} [MeasurableSpace Ω'] [Fintype ι] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X' : ι → Ω' → ℝ}
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) (hS0 : ∑ i, (p i : ℝ) = 0) :
    Q.real {ω' | 0 < ∑ i, X' i ω'} = 0 := by
  have hp0 : ∀ i ∈ (Finset.univ : Finset ι), (p i : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ unitInterval.nonneg (p i)).mp hS0
  rw [iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX',
    Finset.prod_eq_one fun i hi ↦ by rw [hp0 i hi, sub_zero], sub_self]

/-- **Lower decoupling under negative pairwise covariance**: if `(X i)_{i : ι}` and
`(X' i)_{i : ι}` have Bernoulli(`p i`) marginals, `(X' i)` is mutually independent under `Q`, and
`∫ ω, X i ω * X j ω ∂P ≤ p i * p j` for all `i ≠ j`, then
`(1 / 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_measureReal_sum_pos_le_of_integral_mul_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q)
    (h_cov : ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, X i ω * X j ω ∂P ≤ (p i : ℝ) * (p j : ℝ)) :
    (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} := by
  let S : ℝ := ∑ i, (p i : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [bernoulliDec_measureReal_sum_pos_eq_zero_of_sum_eq_zero hX' h_indep hS0.symm, mul_zero]
    exact measureReal_nonneg
  · classical
    have hZ2_le : ∫ ω, (∑ i, X i ω) ^ 2 ∂P ≤ S + S ^ 2 := by
      rw [bernoulliDec_integral_sq_sum hX]
      have hrhs : S + S ^ 2 =
          ∑ i, ∑ j, ((if i = j then (p i : ℝ) else 0) + (p i : ℝ) * (p j : ℝ)) := by
        simp only [S, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          sq, Finset.sum_mul_sum]
      rw [hrhs]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsq : (fun ω ↦ X i ω * X i ω) = fun ω ↦ X i ω ^ 2 := by ext ω; ring
        rw [hsq, integral_sq_of_hasLaw_bernoulliMeasure (hX i)]
        nlinarith [sq_nonneg (p i : ℝ)]
      · simp only [hij, ↓reduceIte, zero_add]
        exact h_cov hij
    have hpz := bernoulliDec_sq_sum_le_integral_sq_mul_measureReal_sum_pos hX hS_pos
    have hstep1 : S ^ 2 ≤ (S + S ^ 2) * P.real {ω | 0 < ∑ i, X i ω} :=
      hpz.trans (mul_le_mul_of_nonneg_right hZ2_le measureReal_nonneg)
    have hber := berend_poly_nonneg p
    have hQeq :=
      iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX'
    rw [← hQeq] at hber
    change 0 ≤ 2 * S ^ 2 - (S + S ^ 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} at hber
    have hB_pos : 0 < S + S ^ 2 := add_pos hS_pos (sq_pos_of_pos hS_pos)
    have hmul_le : (S + S ^ 2) * ((1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'}) ≤
        (S + S ^ 2) * P.real {ω | 0 < ∑ i, X i ω} := by linarith
    exact le_of_mul_le_mul_left hmul_le hB_pos

/-- **Lower decoupling under pairwise uncorrelated Bernoulli marginals**: if `(X i)_{i : ι}` and
`(X' i)_{i : ι}` have Bernoulli(`p i`) marginals, `(X' i)` is mutually independent under `Q`, and
`∫ ω, X i ω * X j ω ∂P = p i * p j` for all `i ≠ j`, then
`(1 / 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_measureReal_sum_pos_le_of_integral_mul_eq
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q)
    (h_cov : ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, X i ω * X j ω ∂P = (p i : ℝ) * (p j : ℝ)) :
    (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} :=
  half_mul_measureReal_sum_pos_le_of_integral_mul_le hX hX' h_indep fun _ _ hij ↦ (h_cov hij).le

/-- **Lower decoupling under nonpositive pairwise covariance**: if `cov[X i, X j; P] ≤ 0` for all
distinct indices `i ≠ j`, then
`(1 / 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_measureReal_sum_pos_le_of_covariance_nonpos
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q)
    (h_cov : ∀ ⦃i j : ι⦄, i ≠ j → cov[X i, X j; P] ≤ 0) :
    (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} := by
  refine half_mul_measureReal_sum_pos_le_of_integral_mul_le hX hX' h_indep fun i j hij ↦ ?_
  have hsub := covariance_eq_sub (memLp_of_hasLaw_bernoulliMeasure (hX i))
    (memLp_of_hasLaw_bernoulliMeasure (hX j))
  rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX i),
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX j)] at hsub
  have hle := h_cov hij
  rw [hsub] at hle
  change (∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ) ≤ 0 at hle
  linarith

/-- **Pairwise independent Bernoulli lower decoupling inequality**: if `(X i)_{i : ι}` is pairwise
independent on `(Ω, P)` with Bernoulli(`p i`) marginals and `(X' i)_{i : ι}` is mutually
independent on `(Ω', Q)` with the same Bernoulli(`p i`) marginals, then
`(1 / 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_measureReal_sum_pos_le_of_pairwise_indepFun
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} :=
  half_mul_measureReal_sum_pos_le_of_integral_mul_le hX hX' h_indep fun _ _ hij ↦
    (integral_mul_eq_of_indepFun_bernoulliMeasure (h_pair hij) (hX _) (hX _)).le

/-- Expectation form of pairwise independent Bernoulli lower decoupling on a nonempty finite index
type `ι`: `(1 / 2) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_integral_finsetSup'_le_of_pairwise_indepFun_bernoulliMeasure
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_pair : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  rw [integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX,
    integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX']
  exact half_mul_measureReal_sum_pos_le_of_pairwise_indepFun hX hX' h_pair h_indep

/-- Lower decoupling under $2$-tuplewise independence (`IsTuplewiseIndepFun 2 X P`):
`(1 / 2) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_measureReal_sum_pos_le_of_isTuplewiseIndepFun_two
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_tup : IsTuplewiseIndepFun 2 X P)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} :=
  half_mul_measureReal_sum_pos_le_of_pairwise_indepFun hX hX' h_tup.pairwise_indepFun h_indep

end PairwiseLowerDecoupling

/-! ### 4. Beyond negative covariance: positive pairwise covariance defect -/

section PositiveCovarianceRelaxation

/-- Off-diagonal positive pairwise covariance defect
`η_{i, j} = max (∫ ω, X i ω * X j ω ∂P - p i * p j) 0` for `i ≠ j` and `0` on the diagonal
`i = j`, defined without requiring `[DecidableEq ι]`. -/
noncomputable def posPairCov {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) (i j : ι) : ℝ :=
  let hdec : Decidable (i = j) := Classical.propDecidable (i = j)
  @ite ℝ (i = j) hdec 0 (max ((∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ)) 0)

/-- Definitional expansion of `posPairCov`. -/
theorem posPairCov_def {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) (i j : ι) :
    posPairCov P p X i j =
      let hdec : Decidable (i = j) := Classical.propDecidable (i = j)
      @ite ℝ (i = j) hdec 0 (max ((∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ)) 0) := by
  rfl

/-- Diagonal entries `posPairCov P p X i i` vanish identically. -/
@[simp, grind =]
theorem posPairCov_self {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) (i : ι) :
    posPairCov P p X i i = 0 := by
  simp [posPairCov_def]

/-- Off-diagonal evaluation of `posPairCov P p X i j` for `i ≠ j`. -/
@[simp, grind =]
theorem posPairCov_of_ne {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) {i j : ι} (hij : i ≠ j) :
    posPairCov P p X i j = max ((∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ)) 0 := by
  simp [posPairCov_def, hij]

/-- Every entry `posPairCov P p X i j` is nonnegative. -/
theorem posPairCov_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) (i j : ι) :
    0 ≤ posPairCov P p X i j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `posPairCov P p X` is symmetric in its index arguments `i` and `j`. -/
theorem posPairCov_symm {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) (i j : ι) :
    posPairCov P p X i j = posPairCov P p X j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [posPairCov_of_ne P p X hij, posPairCov_of_ne P p X hji]
    congr 2
    · congr 1 with ω; ring
    · ring

/-- The quadratic Bernoulli scale `B(p) = (∑ i, p i) + (∑ i, p i) ^ 2`. -/
noncomputable def bernoulliQuadScale {ι : Type*} [Fintype ι] (p : ι → unitInterval) : ℝ :=
  (∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2

/-- Definitional expansion of `bernoulliQuadScale`. -/
theorem bernoulliQuadScale_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    bernoulliQuadScale p = (∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2 := by
  rfl

/-- `bernoulliQuadScale p` is always nonnegative. -/
theorem bernoulliQuadScale_nonneg {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 ≤ bernoulliQuadScale p := by
  rw [bernoulliQuadScale_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)) (sq_nonneg _)

/-- `bernoulliQuadScale p` is strictly positive if and only if `0 < ∑ i, p i`. -/
@[simp, grind =]
theorem bernoulliQuadScale_pos_iff {ι : Type*} [Fintype ι] {p : ι → unitInterval} :
    0 < bernoulliQuadScale p ↔ 0 < ∑ i, (p i : ℝ) := by
  rw [bernoulliQuadScale_def]
  have hS : 0 ≤ ∑ i, (p i : ℝ) := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ add_pos hpos (sq_pos_of_pos hpos)⟩
  rcases hS.eq_or_lt with h0 | hgt
  · rw [← h0] at hpos; norm_num at hpos
  · exact hgt

/-- Total positive pairwise covariance defect `H = ∑ i, ∑ j, posPairCov P p X i j`. -/
noncomputable def posPairCovSum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) : ℝ :=
  ∑ i, ∑ j, posPairCov P p X i j

/-- Definitional expansion of `posPairCovSum`. -/
theorem posPairCovSum_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) :
    posPairCovSum P p X = ∑ i, ∑ j, posPairCov P p X i j := by
  rfl

/-- `posPairCovSum P p X` is always nonnegative. -/
theorem posPairCovSum_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (p : ι → unitInterval) (X : ι → Ω → ℝ) :
    0 ≤ posPairCovSum P p X := by
  rw [posPairCovSum_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ posPairCov_nonneg P p X i j

/-- `posPairCovSum P p X` vanishes if and only if the negative pairwise covariance condition
`∫ ω, X i ω * X j ω ∂P ≤ p i * p j` holds for all distinct `i ≠ j`. -/
theorem posPairCovSum_eq_zero_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {p : ι → unitInterval} {X : ι → Ω → ℝ} :
    posPairCovSum P p X = 0 ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∫ ω, X i ω * X j ω ∂P ≤ (p i : ℝ) * (p j : ℝ) := by
  rw [posPairCovSum_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ posPairCov_nonneg P p X i j]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ ↦ ?_⟩
  · have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      posPairCov_nonneg P p X i k).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rw [posPairCov_of_ne P p X hij] at hij0
    have hle : (∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ) ≤
        max ((∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ)) 0 := le_max_left _ _
    linarith
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [posPairCov_of_ne P p X hij]
      exact max_eq_right (sub_nonpos.mpr (h hij))

/-- General second-moment upper bound for a sum of Bernoulli(`p i`) random variables:
`∫ ω, (∑ i, X i ω) ^ 2 ∂P ≤ bernoulliQuadScale p + posPairCovSum P p X`. -/
theorem integral_sq_sum_le_bernoulliQuadScale_add_posPairCovSum
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P ≤ bernoulliQuadScale p + posPairCovSum P p X := by
  classical
  rw [bernoulliDec_integral_sq_sum hX, bernoulliQuadScale_def, posPairCovSum_def]
  have hrhs : (∑ i, (p i : ℝ)) + (∑ i, (p i : ℝ)) ^ 2 + ∑ i, ∑ j, posPairCov P p X i j =
      ∑ i, ∑ j, ((if i = j then (p i : ℝ) else 0) + (p i : ℝ) * (p j : ℝ) +
        posPairCov P p X i j) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sq, Finset.sum_mul_sum]
  rw [hrhs]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, posPairCov_self, add_zero]
    have hsq : (fun ω ↦ X i ω * X i ω) = fun ω ↦ X i ω ^ 2 := by ext ω; ring
    rw [hsq, integral_sq_of_hasLaw_bernoulliMeasure (hX i)]
    nlinarith [sq_nonneg (p i : ℝ)]
  · simp only [hij, ↓reduceIte, zero_add, posPairCov_of_ne P p X hij]
    have hle : (∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ) ≤
        max ((∫ ω, X i ω * X j ω ∂P) - (p i : ℝ) * (p j : ℝ)) 0 := le_max_left _ _
    linarith

/-- Elementary ratio attenuation lemma: if `0 < B`, `0 ≤ H`, and `C ≤ A / B`, then
`C * (1 - H / (B + H)) ≤ A / (B + H)`. -/
theorem div_add_ge_mul_one_sub_div_of_div_ge {A B C H : ℝ}
    (hB : 0 < B) (hH : 0 ≤ H) (h : C ≤ A / B) :
    C * (1 - H / (B + H)) ≤ A / (B + H) := by
  have hBH : 0 < B + H := add_pos_of_pos_of_nonneg hB hH
  have h1sub : 1 - H / (B + H) = B / (B + H) := by
    field_simp [hBH.ne']
    ring
  rw [h1sub]
  have hfac_nn : 0 ≤ B / (B + H) := div_nonneg hB.le hBH.le
  have hmul := mul_le_mul_of_nonneg_right h hfac_nn
  have hrhs : (A / B) * (B / (B + H)) = A / (B + H) := by
    field_simp [hB.ne', hBH.ne']
  linarith

/-- **Division-free positive-covariance Bernoulli lower decoupling inequality**: for arbitrary
dependence among `(X i)_{i : ι}` on `(Ω, P)` and mutually independent `(X' i)_{i : ι}` on `(Ω', Q)`
with common Bernoulli(`p i`) marginals,
`(1 / 2) * bernoulliQuadScale p * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
  (bernoulliQuadScale p + posPairCovSum P p X) * P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_bernoulliQuadScale_mul_measureReal_sum_pos_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) * bernoulliQuadScale p * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
      (bernoulliQuadScale p + posPairCovSum P p X) * P.real {ω | 0 < ∑ i, X i ω} := by
  let S : ℝ := ∑ i, (p i : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hB0 : bernoulliQuadScale p = 0 := by
      rw [bernoulliQuadScale_def, show ∑ i, (p i : ℝ) = 0 from hS0.symm]
      norm_num
    rw [hB0, mul_zero, zero_mul, zero_add]
    exact mul_nonneg (posPairCovSum_nonneg P p X) measureReal_nonneg
  · have hpz := bernoulliDec_sq_sum_le_integral_sq_mul_measureReal_sum_pos hX hS_pos
    have hZ2 := integral_sq_sum_le_bernoulliQuadScale_add_posPairCovSum hX
    have hstep1 : S ^ 2 ≤
        (bernoulliQuadScale p + posPairCovSum P p X) * P.real {ω | 0 < ∑ i, X i ω} :=
      hpz.trans (mul_le_mul_of_nonneg_right hZ2 measureReal_nonneg)
    have hber := berend_poly_nonneg p
    rw [← iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX',
      ← bernoulliQuadScale_def] at hber
    change 0 ≤ 2 * S ^ 2 - bernoulliQuadScale p * Q.real {ω' | 0 < ∑ i, X' i ω'} at hber
    linarith

/-- Positivity-guarded ratio form of positive-covariance Bernoulli lower decoupling: whenever
`0 < ∑ i, p i`, the denominator `bernoulliQuadScale p + posPairCovSum P p X` is strictly positive
and `(1 / 2) * (1 - H / (B + H)) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
  P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_one_sub_div_mul_measureReal_sum_pos_le_of_sum_pos
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q)
    (hp : 0 < ∑ i, (p i : ℝ)) :
    (1 / 2 : ℝ) *
        (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
        Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
      P.real {ω | 0 < ∑ i, X i ω} := by
  let S : ℝ := ∑ i, (p i : ℝ)
  let A : ℝ := S ^ 2
  let B : ℝ := bernoulliQuadScale p
  let C : ℝ := (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'}
  let H : ℝ := posPairCovSum P p X
  have hB_pos : 0 < B := bernoulliQuadScale_pos_iff.mpr hp
  have hH_nn : 0 ≤ H := posPairCovSum_nonneg P p X
  have hBH_pos : 0 < B + H := add_pos_of_pos_of_nonneg hB_pos hH_nn
  have hber := berend_poly_nonneg p
  rw [← iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX',
    ← bernoulliQuadScale_def] at hber
  change 0 ≤ 2 * A - B * Q.real {ω' | 0 < ∑ i, X' i ω'} at hber
  have hCB : C ≤ A / B := by
    rw [le_div_iff₀ hB_pos]
    dsimp [C]
    linarith
  have hratio := div_add_ge_mul_one_sub_div_of_div_ge hB_pos hH_nn hCB
  have hpz := bernoulliDec_sq_sum_le_integral_sq_mul_measureReal_sum_pos hX hp
  have hZ2 := integral_sq_sum_le_bernoulliQuadScale_add_posPairCovSum hX
  have hAP : A / (B + H) ≤ P.real {ω | 0 < ∑ i, X i ω} := by
    rw [div_le_iff₀ hBH_pos, mul_comm]
    exact hpz.trans (mul_le_mul_of_nonneg_right hZ2 measureReal_nonneg)
  have hlhs : (1 / 2 : ℝ) * (1 - H / (B + H)) * Q.real {ω' | 0 < ∑ i, X' i ω'} =
      C * (1 - H / (B + H)) := by
    dsimp [C]
    ring
  rw [hlhs]
  exact hratio.trans hAP

/-- **Positive-covariance Bernoulli lower decoupling inequality**: for any finite collection
`(X i)_{i : ι}` of Bernoulli(`p i`) random variables on `(Ω, P)` and any mutually independent
collection `(X' i)_{i : ι}` of Bernoulli(`p i`) random variables on `(Ω', Q)`, with
`B = bernoulliQuadScale p` and `H = posPairCovSum P p X`,
`(1 / 2) * (1 - H / (B + H)) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem half_mul_one_sub_div_mul_measureReal_sum_pos_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) *
        (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
        Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
      P.real {ω | 0 < ∑ i, X i ω} := by
  have hS_nn : 0 ≤ ∑ i, (p i : ℝ) := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [bernoulliDec_measureReal_sum_pos_eq_zero_of_sum_eq_zero hX' h_indep hS0.symm, mul_zero]
    exact measureReal_nonneg
  · exact half_mul_one_sub_div_mul_measureReal_sum_pos_le_of_sum_pos hX hX' h_indep hS_pos

/-- Expectation form of positive-covariance Bernoulli lower decoupling on a nonempty finite index
type `ι`:
`(1 / 2) * (1 - H / (B + H)) * ∫ ω', sup'_i X'_i(ω') ∂Q ≤ ∫ ω, sup'_i X_i(ω) ∂P`. -/
theorem half_mul_one_sub_div_mul_integral_finsetSup'_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q) :
    (1 / 2 : ℝ) *
        (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
        (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  rw [integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX,
    integral_finsetSup'_eq_measureReal_sum_pos_of_hasLaw_bernoulliMeasure hX']
  exact half_mul_one_sub_div_mul_measureReal_sum_pos_le hX hX' h_indep

/-- **Linear-regime corollary**: when the total positive pairwise covariance defect satisfies
`posPairCovSum P p X ≤ κ * bernoulliQuadScale p` with `0 ≤ κ`, one has
`(1 / (2 * (1 + κ))) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem inv_two_mul_one_add_mul_measureReal_sum_pos_le
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ι → unitInterval} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ} {κ : ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q)
    (h_indep : iIndepFun X' Q)
    (hκ : 0 ≤ κ)
    (hH : posPairCovSum P p X ≤ κ * bernoulliQuadScale p) :
    (1 / (2 * (1 + κ))) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
      P.real {ω | 0 < ∑ i, X i ω} := by
  have hS_nn : 0 ≤ ∑ i, (p i : ℝ) := Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (p i)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [bernoulliDec_measureReal_sum_pos_eq_zero_of_sum_eq_zero hX' h_indep hS0.symm, mul_zero]
    exact measureReal_nonneg
  · have hB_pos : 0 < bernoulliQuadScale p := bernoulliQuadScale_pos_iff.mpr hS_pos
    have h1κ_pos : 0 < 1 + κ := by linarith
    have hden_pos : 0 < (1 + κ) * bernoulliQuadScale p := mul_pos h1κ_pos hB_pos
    have hprod := half_mul_bernoulliQuadScale_mul_measureReal_sum_pos_le hX hX' h_indep
    have hrhs_le : (bernoulliQuadScale p + posPairCovSum P p X) * P.real {ω | 0 < ∑ i, X i ω} ≤
        ((1 + κ) * bernoulliQuadScale p) * P.real {ω | 0 < ∑ i, X i ω} :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have hstep := hprod.trans hrhs_le
    have hlhs : (1 / 2 : ℝ) * bernoulliQuadScale p * Q.real {ω' | 0 < ∑ i, X' i ω'} =
        ((1 + κ) * bernoulliQuadScale p) *
          ((1 / (2 * (1 + κ))) * Q.real {ω' | 0 < ∑ i, X' i ω'}) := by
      field_simp [h1κ_pos.ne']
    rw [hlhs] at hstep
    exact le_of_mul_le_mul_left hstep hden_pos

end PositiveCovarianceRelaxation

/-! ### 5. Non-vacuity and intended-domain benchmark witnesses -/

section BenchmarkWitnesses

private noncomputable def bernoulliDec_halfProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private def bernoulliDec_boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma bernoulliDec_hasLaw_xorTriple_real (i : Fin 3) :
    HasLaw (fun ω ↦ bernoulliDec_boolToReal (xorTriple i ω))
      Ber((1 : ℝ), 0, bernoulliDec_halfProb) bernsteinTwoCoinMeasure := by
  let s : Set (Bool × Bool) := xorTriple i ⁻¹' {true}
  have hs : MeasurableSet s := measurable_xorTriple i (measurableSet_singleton true)
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (P := bernsteinTwoCoinMeasure) (M := ℝ)
    hs.nullMeasurableSet
  have hfun : s.indicator (1 : (Bool × Bool) → ℝ) =
      fun ω ↦ bernoulliDec_boolToReal (xorTriple i ω) := by
    ext ω
    cases h : xorTriple i ω <;> simp [s, bernoulliDec_boolToReal, h]
  have hp : (⟨bernsteinTwoCoinMeasure.real s, by simp⟩ : unitInterval) =
      bernoulliDec_halfProb := by
    apply Subtype.ext
    change (bernsteinTwoCoinMeasure s).toReal = 1 / 2
    rw [bernsteinTwoCoinMeasure_xorTriple_singleton]
    norm_num
  rwa [hfun, hp] at hlaw

private lemma bernoulliDec_iIndepFun_cast_eval {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    iIndepFun (fun (i : ι) (ω' : ι → ℕ) ↦ (ω' i : ℝ))
      (Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)) :=
  (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
    (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

/-- **Intended-domain benchmark witness separating pairwise from mutual independence**: lifting
Bernstein's exclusive-or triple on `Bool × Bool` (`bernsteinTwoCoinMeasure`) to `{0, 1} ⊂ ℝ`
produces three `Ber(1, 0, 1/2)` random variables that are pairwise independent yet not mutually
independent, together with a mutually independent counterpart `(X' i)_{i : Fin 3}` satisfying
`0 < Q.real {ω' | 0 < ∑ i, X' i ω'}` and both upper and lower Bernoulli decoupling bounds. -/
theorem exists_pairwise_not_iIndepFun_bernoulli_decoupling_witness :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q) (p : Fin 3 → unitInterval)
      (X : Fin 3 → Ω → ℝ) (X' : Fin 3 → Ω' → ℝ),
      (∀ i, (p i : ℝ) = 1 / 2) ∧
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) ∧
      (∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) ∧
      Pairwise (fun i j ↦ IndepFun (X i) (X j) P) ∧
      ¬ iIndepFun X P ∧
      iIndepFun X' Q ∧
      0 < Q.real {ω' | 0 < ∑ i, X' i ω'} ∧
      P.real {ω | 0 < ∑ i, X i ω} ≤
        (Real.exp 1 / (Real.exp 1 - 1)) * Q.real {ω' | 0 < ∑ i, X' i ω'} ∧
      (1 / 2 : ℝ) * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
        P.real {ω | 0 < ∑ i, X i ω} := by
  let p : Fin 3 → unitInterval := fun _ ↦ bernoulliDec_halfProb
  let X : Fin 3 → (Bool × Bool) → ℝ := fun i ω ↦ bernoulliDec_boolToReal (xorTriple i ω)
  let Q : Measure (Fin 3 → ℕ) := Measure.pi fun i : Fin 3 ↦ Ber((1 : ℕ), 0, p i)
  let X' : Fin 3 → (Fin 3 → ℕ) → ℝ := fun i ω' ↦ (ω' i : ℝ)
  have hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) bernsteinTwoCoinMeasure :=
    bernoulliDec_hasLaw_xorTriple_real
  have hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q :=
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p
  have h_indep : iIndepFun X' Q := bernoulliDec_iIndepFun_cast_eval p
  have h_tup2 : IsTuplewiseIndepFun 2 X bernsteinTwoCoinMeasure :=
    isTuplewiseIndepFun_two_xorTriple.comp (fun _ ↦ bernoulliDec_boolToReal)
      (fun _ ↦ Measurable.of_discrete)
  have h_pair : Pairwise (fun i j ↦ IndepFun (X i) (X j) bernsteinTwoCoinMeasure) :=
    h_tup2.pairwise_indepFun
  have h_not_indep : ¬ iIndepFun X bernsteinTwoCoinMeasure := by
    intro hind
    let r2b : ℝ → Bool := fun r ↦ decide (r = 1)
    have hr2b : Measurable r2b := by
      intro s _
      have h1 : MeasurableSet {(1 : ℝ)} := measurableSet_singleton 1
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · convert MeasurableSet.univ
        ext r; by_cases hr : r = 1 <;> simp [r2b, hr, ht, hf]
      · convert h1
        ext r; by_cases hr : r = 1 <;> simp [r2b, hr, ht, hf]
      · convert h1.compl
        ext r; by_cases hr : r = 1 <;> simp [r2b, hr, ht, hf]
      · convert MeasurableSet.empty
        ext r; by_cases hr : r = 1 <;> simp [r2b, hr, ht, hf]
    have hcomp : (fun i ↦ r2b ∘ X i) = xorTriple := by
      ext i ω
      simp only [Function.comp_apply, X, bernoulliDec_boolToReal, r2b]
      cases xorTriple i ω <;> simp
    exact not_iIndepFun_xorTriple (hcomp ▸ hind.comp (fun _ ↦ r2b) (fun _ ↦ hr2b))
  have hQ_pos : 0 < Q.real {ω' | 0 < ∑ i, X' i ω'} := by
    rw [iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX']
    have hp_val : ∀ i : Fin 3, (p i : ℝ) = 1 / 2 := fun _ ↦ rfl
    simp only [hp_val]
    norm_num
  exact ⟨Bool × Bool, Fin 3 → ℕ, inferInstance, inferInstance, bernsteinTwoCoinMeasure, Q,
    inferInstance, inferInstance, p, X, X', fun _ ↦ rfl, hX, hX', h_pair, h_not_indep, h_indep,
    hQ_pos, measureReal_sum_pos_le_exp_div_sub_one_mul hX hX' h_indep,
    half_mul_measureReal_sum_pos_le_of_pairwise_indepFun hX hX' h_pair h_indep⟩

/-- **Intended-domain benchmark witness for positive pairwise covariance**: a comonotonic pair of
`Ber(1, 0, 1/2)` random variables on `Fin 2` violates negative pairwise covariance
(`0 < posPairCovSum P p X`) while satisfying the positive-covariance decoupling inequality with a
strictly positive lower bound `(3 / 10 ≤ 1 / 2)`. -/
theorem exists_posPairCovSum_pos_bernoulli_decoupling_witness :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q) (p : Fin 2 → unitInterval)
      (X : Fin 2 → Ω → ℝ) (X' : Fin 2 → Ω' → ℝ),
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) ∧
      (∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) ∧
      iIndepFun X' Q ∧
      ¬ (∀ ⦃i j : Fin 2⦄, i ≠ j → ∫ ω, X i ω * X j ω ∂P ≤ (p i : ℝ) * (p j : ℝ)) ∧
      0 < posPairCovSum P p X ∧
      0 < (1 / 2 : ℝ) *
        (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
        Q.real {ω' | 0 < ∑ i, X' i ω'} ∧
      (1 / 2 : ℝ) *
        (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
        Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
        P.real {ω | 0 < ∑ i, X i ω} := by
  let p : Fin 2 → unitInterval := fun _ ↦ bernoulliDec_halfProb
  let P : Measure ℝ := Ber((1 : ℝ), 0, bernoulliDec_halfProb)
  let X : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  let Q : Measure (Fin 2 → ℕ) := Measure.pi fun i : Fin 2 ↦ Ber((1 : ℕ), 0, p i)
  let X' : Fin 2 → (Fin 2 → ℕ) → ℝ := fun i ω' ↦ (ω' i : ℝ)
  have hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P := fun _ ↦ HasLaw.id
  have hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q :=
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p
  have h_indep : iIndepFun X' Q := bernoulliDec_iIndepFun_cast_eval p
  have hprod01 : ∫ ω, X 0 ω * X 1 ω ∂P = 1 / 2 := by
    have hsq : (fun ω : ℝ ↦ X 0 ω * X 1 ω) = fun ω ↦ ω ^ 2 := by ext ω; dsimp [X]; ring
    rw [hsq, integral_sq_of_hasLaw_bernoulliMeasure (hX 0)]
    rfl
  have hnot_neg : ¬ (∀ ⦃i j : Fin 2⦄, i ≠ j → ∫ ω, X i ω * X j ω ∂P ≤ (p i : ℝ) * (p j : ℝ)) := by
    intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    rw [hprod01] at h01
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) at h01
    norm_num at h01
  have hH_val : posPairCovSum P p X = 1 / 2 := by
    rw [posPairCovSum_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      posPairCov_self, posPairCov_self,
      posPairCov_of_ne P p X (by decide : (0 : Fin 2) ≠ 1),
      posPairCov_symm P p X 1 0, posPairCov_of_ne P p X (by decide : (0 : Fin 2) ≠ 1),
      hprod01]
    change (0 : ℝ) + max (1 / 2 - (1 / 2 : ℝ) * (1 / 2)) 0 +
      (max (1 / 2 - (1 / 2 : ℝ) * (1 / 2)) 0 + 0) = 1 / 2
    norm_num
  have hB_val : bernoulliQuadScale p = 2 := by
    rw [bernoulliQuadScale_def, Fin.sum_univ_two]
    change ((1 / 2 : ℝ) + 1 / 2) + ((1 / 2 : ℝ) + 1 / 2) ^ 2 = 2
    norm_num
  have hQ_val : Q.real {ω' | 0 < ∑ i, X' i ω'} = 3 / 4 := by
    rw [iIndepFun.measureReal_sum_pos_eq_one_sub_prod_of_hasLaw_bernoulliMeasure h_indep hX',
      Fin.prod_univ_two]
    change 1 - (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) = 3 / 4
    norm_num
  have hlb_pos : 0 < (1 / 2 : ℝ) *
      (1 - posPairCovSum P p X / (bernoulliQuadScale p + posPairCovSum P p X)) *
      Q.real {ω' | 0 < ∑ i, X' i ω'} := by
    rw [hH_val, hB_val, hQ_val]
    norm_num
  exact ⟨ℝ, Fin 2 → ℕ, inferInstance, inferInstance, P, Q, inferInstance, inferInstance,
    p, X, X', hX, hX', h_indep, hnot_neg, by linarith, hlb_pos,
    half_mul_one_sub_div_mul_measureReal_sum_pos_le hX hX' h_indep⟩

end BenchmarkWitnesses

end Papers.arxiv_2302_14150
