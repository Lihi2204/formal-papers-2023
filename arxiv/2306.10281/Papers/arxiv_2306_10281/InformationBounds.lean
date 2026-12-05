module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Concentration.KWiseChernoff

import Mathlib.Data.Fintype.Fin
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Limited-Independence Concentration, KL Auxiliary Bounds, and Fano's Inequality

This module formalizes under standard Lean axioms the concentration and information-theoretic
inequalities of Section 2 of *Approximate Model Counting: Is SAT Oracle More Powerful than NP
Oracle?*: the Schmidt--Siegel--Srinivasan $k$-wise independent Chernoff bounds (with prefactor
$400$ globally, unit prefactor above threshold $400$, and a fair-Bernoulli counterexample showing
that the unthresholded unit-prefactor statement fails), entropy and support-cardinality bounds on
mutual information, the Scarlett--Cevher auxiliary-distribution KL decomposition and upper bound,
finite-mixture KL convexity, and Fano's inequality for uniform priors (together with a
counterexample showing that uniformity is necessary).

## Main declarations

- `Papers.arxiv_2306_10281.kWise_chernoff_small`,
  `Papers.arxiv_2306_10281.kWise_chernoff_exp_small`,
  `Papers.arxiv_2306_10281.kWise_chernoff_large`,
  `Papers.arxiv_2306_10281.kWise_chernoff_exp_large`,
  `Papers.arxiv_2306_10281.kWise_chernoff_unthresholded_counterexample`: Schmidt--Siegel--
  Srinivasan $k$-wise independent concentration bounds and unthresholded counterexample.
- `Papers.arxiv_2306_10281.mutualInfoRV_toReal_le_shannonEntropyRVReal`,
  `Papers.arxiv_2306_10281.shannonEntropyReal_le_log_support_card`,
  `Papers.arxiv_2306_10281.mutualInfo_toReal_le_log_support_card`: entropy and support-size upper
  bounds on discrete mutual information.
- `Papers.arxiv_2306_10281.condFiberPMF`, `Papers.arxiv_2306_10281.condFiberPMF_def`,
  `Papers.arxiv_2306_10281.condFiberPMF_apply`,
  `Papers.arxiv_2306_10281.mutualInfo_eq_sum_condFiberPMF_klDiv`,
  `Papers.arxiv_2306_10281.mutualInfo_le_klDiv_fst_prod_eq_sum`,
  `Papers.arxiv_2306_10281.mutualInfo_le_of_forall_klDiv_le`,
  `Papers.arxiv_2306_10281.mutualInfo_toReal_le_of_forall_klDiv_le`,
  `Papers.arxiv_2306_10281.klDiv_pmf_le_ofReal_of_sum_le`,
  `Papers.arxiv_2306_10281.klDiv_mix_le_of_forall_le`: Scarlett--Cevher KL identity, auxiliary
  distribution bound, and finite-mixture KL convexity.
- `Papers.arxiv_2306_10281.fano_uniform_error_lower_bound`,
  `Papers.arxiv_2306_10281.fano_counterexample_nonuniform`: Fano's inequality for uniform priors
  and non-uniform counterexample on `Fin 4`.

## Source correspondence

Formalizes Section 2 (`mainfile.tex`, lines 212--344) of Diptarka Chakraborty, Sourav Chakraborty,
Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP
Oracle?* (`arXiv:2306.10281v1`):

- `\label{lem:k-wise-conc-ine}` (`mainfile.tex:212-219`):
  `kWise_chernoff_small`, `kWise_chernoff_exp_small`, `kWise_chernoff_large`,
  `kWise_chernoff_exp_large`, `kWise_chernoff_unthresholded_counterexample`.
- `\label{eq:mutual-inf-ub-entropy}` (`mainfile.tex:269-272`):
  `mutualInfoRV_toReal_le_shannonEntropyRVReal`, `shannonEntropyReal_le_log_support_card`,
  `mutualInfo_toReal_le_log_support_card`.
- `\label{lem:kl}` (`mainfile.tex:314-320`):
  `condFiberPMF`, `mutualInfo_eq_sum_condFiberPMF_klDiv`,
  `mutualInfo_le_klDiv_fst_prod_eq_sum`, `mutualInfo_le_of_forall_klDiv_le`,
  `mutualInfo_toReal_le_of_forall_klDiv_le`, `klDiv_pmf_le_ofReal_of_sum_le`,
  `klDiv_mix_le_of_forall_le`.
- `\label{thm:fano}` (`mainfile.tex:338-344`):
  `fano_uniform_error_lower_bound`, `fano_counterexample_nonuniform`.

## Formalization Notes

1. In `mainfile.tex` (`\label{lem:k-wise-conc-ine}`, lines 212--219),
   the two-sided $k$-wise independent Chernoff bound is stated with unit prefactor $1$ without a
   minimum-deviation threshold: at $\mu = 1/2$, $\gamma = 1$, $k = 2$ on a single fair Bernoulli
   variable, $\Pr[|X - \mu| \ge \gamma \mu] = 1 > \exp(-1/6)$
   (`kWise_chernoff_unthresholded_counterexample`). The inequality holds globally with prefactor
   $400$ (`kWise_chernoff_small`, `kWise_chernoff_large`) and with prefactor $1$ whenever
   $\gamma^2 \mu \ge 400$ or $\gamma \mu \ge 400$ (`kWise_chernoff_exp_small`,
   `kWise_chernoff_exp_large`).
2. In `mainfile.tex` (`\label{thm:fano}`, lines 338--344), Fano's
   inequality is stated without requiring $X$ to be uniformly distributed on $\mathcal{V}$ (with
   $|\mathcal{V}| \ge 2$). For $X = \hat{X} = 0$ deterministic on `Fin 4`,
   $\Pr[\hat{X} \neq X] = 0 < 1/2 = 1 - (I(X;\hat{X}) + \log 2) / \log 4$
   (`fano_counterexample_nonuniform`). Under a uniform prior on $\mathcal{V}$ with
   $|\mathcal{V}| \ge 2$, the exact bound holds (`fano_uniform_error_lower_bound`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2306_10281

/-! ### 0. Limited-Independence Chernoff Bounds -/

section KWiseConcentration

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Small/moderate deviation $k$-wise independent Chernoff bound (`\label{lem:k-wise-conc-ine}`,
Part 1, global form with prefactor $400$). -/
theorem kWise_chernoff_small [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι) (s : Finset ι)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  hIndep.measureReal_abs_sum_sub_ge_le_small hk_card s hγ0 hγ1 hm₀ hk hX h01

/-- Small/moderate deviation $k$-wise independent Chernoff bound (`\label{lem:k-wise-conc-ine}`,
Part 1, exact unit-prefactor form when `400 ≤ γ ^ 2 * m₀`). -/
theorem kWise_chernoff_exp_small [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι) (s : Finset ι)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  hIndep.measureReal_abs_sum_sub_ge_le_exp_small hk_card s hγ0 hγ1 hm₀ h400 hk hX h01

/-- Large deviation $k$-wise independent Chernoff bound (`\label{lem:k-wise-conc-ine}`, Part 2,
global form with prefactor $400$). -/
theorem kWise_chernoff_large [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι) (s : Finset ι)
    {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  hIndep.measureReal_abs_sum_sub_ge_le_large hk_card s hγ1 hm₀ hk hX h01

/-- Large deviation $k$-wise independent Chernoff bound (`\label{lem:k-wise-conc-ine}`, Part 2,
exact unit-prefactor form when `400 ≤ γ * m₀`). -/
theorem kWise_chernoff_exp_large [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι) (s : Finset ι)
    {γ : ℝ} (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  hIndep.measureReal_abs_sum_sub_ge_le_exp_large hk_card s hγ1 hm₀ h400 hk hX h01

/-- Counterexample showing that the unthresholded unit-prefactor statement of
`\label{lem:k-wise-conc-ine}` fails at $\mu = 1/2, \gamma = 1, k = 2$ (satisfying both
$\gamma \le 1$ and $\gamma \ge 1$) on two independent $[0, 1]$-valued random variables over
`Bool × Bool`. -/
theorem kWise_chernoff_unthresholded_counterexample :
    let P : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
    let X : Fin 2 → Bool × Bool → ℝ := fun i ω ↦ if (i : ℕ) = 0 then (if ω.1 then 1 else 0) else 0
    let s : Finset (Fin 2) := Finset.univ
    IsTuplewiseIndepFun 2 X P ∧
      (∀ i ∈ s, Measurable (X i)) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i ∈ s, ∫ ω, X i ω ∂P) = 1 / 2 ∧
      (1 : ℝ) ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂P) ≤ (2 : ℝ) ∧
      Real.exp (-(1 : ℝ) ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂P) / 3) <
        P.real {ω | (1 : ℝ) * (∑ i ∈ s, ∫ ω', X i ω' ∂P) ≤
          |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P|} := by
  intro P X s
  have hX0 : ∫ ω, X 0 ω ∂P = 1 / 2 := by
    change ∫ ω : Bool × Bool, X 0 ω ∂(PMF.uniformFintype (Bool × Bool)).toMeasure = 1 / 2
    rw [PMF.integral_eq_sum]
    simp [X, Fintype.sum_prod_type, PMF.uniformFintype_apply]
    norm_num
  have hX1 : ∫ ω, X 1 ω ∂P = 0 := by
    change ∫ ω : Bool × Bool, X 1 ω ∂(PMF.uniformFintype (Bool × Bool)).toMeasure = 0
    simp [X]
  have hsum : ∑ i ∈ s, ∫ ω, X i ω ∂P = 1 / 2 := by
    rw [show s = ({0, 1} : Finset (Fin 2)) by decide, Finset.sum_pair (by decide), hX0, hX1,
      add_zero]
  have hindep : IsTuplewiseIndepFun 2 X P := by
    rw [isTuplewiseIndepFun_iff]
    intro t ht
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using ht)
    subst ht_univ
    let u0 : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
    let u1 : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
    have hu_ne : u0 ≠ u1 := by decide
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h1 : u1 ∈ S
    · by_cases h0_mem : (0 : ℝ) ∈ sets u1
      · have hconst : (X 1) ⁻¹' sets u1 = Set.univ := by
          ext ω; simp [X, h0_mem]
        by_cases h0 : u0 ∈ S
        · have hS_eq : S = {u0, u1} := by
            ext ⟨j, hj⟩
            fin_cases j <;> simp [u0, u1, h0, h1]
          rw [hS_eq, Finset.prod_pair hu_ne]
          simp only [Finset.mem_insert, Finset.mem_singleton, iInter_iInter_eq_or_left,
            iInter_iInter_eq_left, u0, u1, hconst, Set.inter_univ, measure_univ, mul_one]
        · have hS_eq : S = {u1} := by
            ext ⟨j, hj⟩
            fin_cases j <;> simp [u0, u1, h0, h1]
          rw [hS_eq, Finset.prod_singleton]
          simp [u1, hconst]
      · have hempty : (X 1) ⁻¹' sets u1 = ∅ := by
          ext ω; simp [X, h0_mem]
        have hinter_empty : (⋂ i ∈ S, X i.1 ⁻¹' sets i) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
            have := Set.mem_iInter₂.mp hω u1 h1
            rwa [hempty] at this
        rw [hinter_empty, measure_empty]
        symm
        refine Finset.prod_eq_zero h1 ?_
        rw [show X u1.1 = X 1 from rfl, hempty, measure_empty]
    · by_cases h0 : u0 ∈ S
      · have hS_eq : S = {u0} := by
          ext ⟨j, hj⟩
          fin_cases j <;> simp [u0, u1, h0, h1]
        rw [hS_eq, Finset.prod_singleton]
        simp
      · have hS_eq : S = ∅ := by
          ext ⟨j, hj⟩
          fin_cases j <;> simp [u0, u1, h0, h1]
        rw [hS_eq]
        simp
  have hevent : {ω : Bool × Bool | (1 : ℝ) * (∑ i ∈ s, ∫ ω', X i ω' ∂P) ≤
      |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P|} = Set.univ := by
    ext ⟨b₁, b₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hsum, one_mul, show s = ({0, 1} : Finset (Fin 2)) by decide, Finset.sum_pair (by decide)]
    cases b₁ <;> norm_num [X]
  have hprob : P.real {ω : Bool × Bool | (1 : ℝ) * (∑ i ∈ s, ∫ ω', X i ω' ∂P) ≤
      |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P|} = 1 := by
    rw [hevent, probReal_univ]
  refine ⟨hindep, fun i _ ↦ measurable_of_countable _, fun i _ ↦ ?_, hsum, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ⟨b₁, _⟩ ↦ by
      fin_cases i <;> cases b₁ <;> simp [X]
  · rw [hsum]; norm_num
  · rw [hprob, hsum]
    have hneg : -(1 : ℝ) ^ 2 * (1 / 2 : ℝ) / 3 < 0 := by norm_num
    simpa using Real.exp_lt_one_iff.mpr hneg

end KWiseConcentration

/-! ### Private Marginal and Finite-Sum Helpers -/

section Helpers

variable {X Y : Type*}

private lemma toPMF_map_fst_apply [Finite X] [Finite Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (x : X) :
    ρ.toPMF.map Prod.fst x = ρ.fst {x} := by
  rw [show ρ.toPMF.map Prod.fst = ρ.fst.toPMF by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_fst, ρ.toPMF_toMeasure,
      ρ.fst.toPMF_toMeasure]; rfl, Measure.toPMF_apply]

private lemma fst_apply_singleton_eq_sum [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (x : X) : ρ.fst {x} = ∑ y : Y, ρ {(x, y)} := by
  rw [Measure.fst_apply (measurableSet_singleton x), show Prod.fst ⁻¹' ({x} : Set X) =
      ((({x} : Finset X) ×ˢ (Finset.univ : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
    ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product,
    Finset.sum_singleton]

private lemma sum_measure_singleton_eq_one [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ {x} = 1 := by
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

private lemma pmf_ac_iff_support_subset [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma klDiv_pmf_eq_ofReal_sum [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p q : PMF Y} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := (pmf_ac_iff_support_subset p q).2 hsub
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, PMF.integral_eq_sum]
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpy : p y = 0
  · simp [hpy]
  · have hq_meas : q.toMeasure {y} ≠ 0 := by
      rw [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
      exact hsub ((p.mem_support_iff y).2 hpy)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ y hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      p.toMeasure_apply_singleton y (measurableSet_singleton y),
      q.toMeasure_apply_singleton y (measurableSet_singleton y)]

end Helpers

/-! ### 1. Entropy and Support-Cardinality Upper Bounds -/

section EntropyBounds

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Mutual information is bounded above by the Shannon entropy of its first argument:
$(I_P(U; V))_{\mathbb{R}} \le H_{P,\mathbb{R}}(U)$. -/
theorem mutualInfoRV_toReal_le_shannonEntropyRVReal [Fintype X] [Finite Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (mutualInfoRV U V P).toReal ≤ shannonEntropyRVReal U P := by
  let _ : Fintype Y := Fintype.ofFinite Y
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
    condEntropyRVReal_nonneg U V P]

/-- If a probability measure $\mu$ on a finite measurable singleton space $X$ is supported on a
nonempty finite set $S \subseteq X$, then $H_{\mathbb{R}}(\mu) \le \log |S|$. -/
theorem shannonEntropyReal_le_log_support_card [Fintype X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Finset X) (hS : S.Nonempty) (hsupp : ∀ x ∉ S, μ {x} = 0) :
    shannonEntropyReal μ ≤ Real.log (S.card : ℝ) := by
  have hne : Nonempty {x : X // x ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let q : PMF {x : X // x ∈ S} := PMF.ofFintype (fun z ↦ μ {z.1}) (by
    rw [Finset.sum_coe_sort S fun x ↦ μ {x}]
    rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ hsupp x hxS]
    exact sum_measure_singleton_eq_one μ)
  have hent_eq : shannonEntropyReal μ = pmfShannonEntropyReal q := by
    rw [shannonEntropyReal_def, pmfShannonEntropyReal_def,
      show (∑ z : {x : X // x ∈ S}, Real.negMulLog (q z).toReal) =
        ∑ x ∈ S, Real.negMulLog (μ.real {x}) from
        Finset.sum_coe_sort S fun x ↦ Real.negMulLog (μ.real {x})]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ by
      simp [Measure.real, hsupp x hxS]).symm
  rw [hent_eq]
  simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card q

/-- If the first marginal $\rho_X$ of a probability measure $\rho$ on $X \times Y$ is supported on
a nonempty finite set $S \subseteq X$, then $(I(\rho))_{\mathbb{R}} \le \log |S|$. -/
theorem mutualInfo_toReal_le_log_support_card [Finite X] [Finite Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (S : Finset X) (hS : S.Nonempty) (hsupp : ∀ x ∉ S, ρ.fst {x} = 0) :
    (mutualInfo ρ).toReal ≤ Real.log (S.card : ℝ) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have h1 : (mutualInfo ρ).toReal ≤ shannonEntropyReal ρ.fst := by
    have hmi : mutualInfo ρ = mutualInfoRV Prod.fst Prod.snd ρ := by
      rw [mutualInfoRV_def, show ρ.map (fun z : X × Y ↦ (z.1, z.2)) = ρ from Measure.map_id]
    have hle := mutualInfoRV_toReal_le_shannonEntropyRVReal (U := Prod.fst) (V := Prod.snd)
      (P := ρ) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rwa [← hmi, shannonEntropyRVReal_def] at hle
  exact h1.trans (shannonEntropyReal_le_log_support_card ρ.fst S hS hsupp)

end EntropyBounds

/-! ### 2. Scarlett--Cevher Auxiliary Distribution Bound -/

section ScarlettCevher

variable {X Y : Type*}
  [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Conditional distribution $P_{Y \mid X = x}$ on $Y$ obtained by conditioning a joint probability
measure $\rho$ on $X \times Y$ on the event $\{X = x\}$ when $\rho_X(\{x\}) \neq 0$. -/
def condFiberPMF (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (x : X)
    (hx : ρ.fst {x} ≠ 0) : PMF Y :=
  (ρ.toPMF.fiberCond Prod.fst x (by rwa [toPMF_map_fst_apply])).map Prod.snd

/-- Definitional unfolding of `condFiberPMF`. -/
lemma condFiberPMF_def (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (x : X)
    (hx : ρ.fst {x} ≠ 0) :
    condFiberPMF ρ x hx =
      (ρ.toPMF.fiberCond Prod.fst x (by rwa [toPMF_map_fst_apply])).map Prod.snd := by rfl

/-- Pointwise evaluation of `condFiberPMF`:
$P_{Y \mid X = x}(y) = \rho(\{(x, y)\}) \cdot (\rho_X(\{x\}))^{-1}$. -/
@[simp, grind =]
theorem condFiberPMF_apply (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (x : X)
    (hx : ρ.fst {x} ≠ 0) (y : Y) :
    condFiberPMF ρ x hx y = ρ {(x, y)} * (ρ.fst {x})⁻¹ := by
  classical
  rw [condFiberPMF_def, PMF.map_apply, tsum_eq_single (x, y)]
  · rw [ite_eq_left rfl, PMF.fiberCond_apply, toPMF_map_fst_apply,
      Set.indicator_of_mem rfl, Measure.toPMF_apply]
  · rintro ⟨x', y'⟩ hne
    by_cases hy' : y = y'
    · subst hy'
      have hx' : x' ≠ x := fun h ↦ hne (Prod.ext h rfl)
      simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hx']
    · simp [hy']

/-- For any joint probability measure $\rho$ on finite discrete $X \times Y$ and any auxiliary
distribution $Q$ on $Y$, mutual information satisfies $I(\rho) \le D(\rho \Vert \rho_X \otimes Q)$,
and the right-hand side decomposes as the $\rho_X$-weighted sum of fiberwise KL divergences
$D(P_{Y \mid X = x} \Vert Q)$. -/
theorem mutualInfo_le_klDiv_fst_prod_eq_sum (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Q : PMF Y) :
    mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod Q.toMeasure) ∧
      klDiv ρ (ρ.fst.prod Q.toMeasure) =
        ∑ x : X, if hx : ρ.fst {x} ≠ 0 then
          ρ.fst {x} * klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure else 0 := by
  refine ⟨mutualInfo_le_klDiv_fst_prod ρ Q.toMeasure, ?_⟩
  by_cases hac : ρ ≪ ρ.fst.prod Q.toMeasure
  · have hsub_fiber : ∀ (x : X) (hx : ρ.fst {x} ≠ 0),
        (condFiberPMF ρ x hx).support ⊆ Q.support := by
      intro x hx y hy
      rw [PMF.mem_support_iff, condFiberPMF_apply] at hy
      have hxy_ne : ρ {(x, y)} ≠ 0 := fun h0 ↦ hy (by simp [h0])
      rw [PMF.mem_support_iff]
      intro hQy
      apply hxy_ne
      refine hac ?_
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        Q.toMeasure_apply_singleton y (measurableSet_singleton y), hQy, mul_zero]
    have hkl_lhs : klDiv ρ (ρ.fst.prod Q.toMeasure) =
        ENNReal.ofReal (∑ x : X, ∑ y : Y,
          ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * (Q y).toReal))) := by
      rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
        integral_fintype (f := llr ρ (ρ.fst.prod Q.toMeasure)) (μ := ρ) Integrable.of_finite]
      simp only [probReal_univ, add_sub_cancel_right]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [smul_eq_mul]
      by_cases hxy : ρ.real {(x, y)} = 0
      · simp [hxy]
      · have hxy_ne : ρ {(x, y)} ≠ 0 := fun h0 ↦ hxy (by simp [Measure.real, h0])
        have hprod_ne : (ρ.fst.prod Q.toMeasure) {(x, y)} ≠ 0 := fun h0 ↦ hxy_ne (hac h0)
        rw [Measure.llr_eq_log_real_div_real_singleton _ _ (x, y) hprod_ne (measure_ne_top _ _)]
        simp_rw [Measure.real]
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
          Q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    have hterm : ∀ x : X,
        (if hx : ρ.fst {x} ≠ 0 then
          ρ.fst {x} * klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure else 0) =
        ENNReal.ofReal (∑ y : Y,
          ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * (Q y).toReal))) := by
      intro x
      split_ifs with hx
      · have hkl_f := klDiv_pmf_eq_ofReal_sum (hsub_fiber x hx)
        have hfx_pos : 0 < ρ.fst.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
        rw [hkl_f, ← ENNReal.ofReal_toReal (measure_ne_top ρ.fst {x}),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← Measure.real, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcf_real : (condFiberPMF ρ x hx y).toReal = ρ.real {(x, y)} / ρ.fst.real {x} := by
          rw [condFiberPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real,
            Measure.real, div_eq_mul_inv]
        rw [hcf_real, ← mul_assoc, mul_div_cancel₀ _ hfx_pos.ne', div_div]
      · push Not at hx
        have hzero : ∀ y : Y, ρ.real {(x, y)} = 0 := fun y ↦ by
          have hle : ρ {(x, y)} ≤ ρ.fst {x} := by
            rw [fst_apply_singleton_eq_sum]
            exact Finset.single_le_sum (f := fun y' ↦ ρ {(x, y')}) (fun _ _ ↦ zero_le)
              (Finset.mem_univ y)
          have h0 : ρ {(x, y)} = 0 := le_antisymm (hle.trans_eq hx) zero_le
          simp [Measure.real, h0]
        simp [hzero]
    have hnn : ∀ x : X, 0 ≤ ∑ y : Y,
        ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * (Q y).toReal)) := by
      intro x
      by_cases hx : ρ.fst {x} = 0
      · have hzero : ∀ y : Y, ρ.real {(x, y)} = 0 := fun y ↦ by
          have hle : ρ {(x, y)} ≤ ρ.fst {x} := by
            rw [fst_apply_singleton_eq_sum]
            exact Finset.single_le_sum (f := fun y' ↦ ρ {(x, y')}) (fun _ _ ↦ zero_le)
              (Finset.mem_univ y)
          have h0 : ρ {(x, y)} = 0 := le_antisymm (hle.trans_eq hx) zero_le
          simp [Measure.real, h0]
        simp [hzero]
      · have hfx_pos : 0 < ρ.fst.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
        have hkl_sum_nn : 0 ≤ ∑ y : Y, (condFiberPMF ρ x hx y).toReal *
            Real.log ((condFiberPMF ρ x hx y).toReal / (Q y).toReal) := by
          have h1 : (klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure).toReal =
              ∑ y : Y, (condFiberPMF ρ x hx y).toReal *
                Real.log ((condFiberPMF ρ x hx y).toReal / (Q y).toReal) := by
            have h2 := toReal_klDiv_of_measure_eq
              ((pmf_ac_iff_support_subset _ _).2 (hsub_fiber x hx)) (by simp)
            rw [h2, PMF.integral_eq_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [smul_eq_mul]
            by_cases hpy : condFiberPMF ρ x hx y = 0
            · simp [hpy]
            · have hq_meas : Q.toMeasure {y} ≠ 0 := by
                rw [Q.toMeasure_apply_singleton y (measurableSet_singleton y)]
                exact hsub_fiber x hx ((PMF.mem_support_iff _ y).2 hpy)
              rw [Measure.llr_eq_log_real_div_real_singleton _ _ y hq_meas (measure_ne_top _ _),
                measureReal_def, measureReal_def,
                PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
                Q.toMeasure_apply_singleton y (measurableSet_singleton y)]
          rw [← h1]
          exact ENNReal.toReal_nonneg
        have hscale : (∑ y : Y, ρ.real {(x, y)} *
            Real.log (ρ.real {(x, y)} / (ρ.fst.real {x} * (Q y).toReal))) =
            ρ.fst.real {x} * ∑ y : Y, (condFiberPMF ρ x hx y).toReal *
              Real.log ((condFiberPMF ρ x hx y).toReal / (Q y).toReal) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hcf_real : (condFiberPMF ρ x hx y).toReal = ρ.real {(x, y)} / ρ.fst.real {x} := by
            rw [condFiberPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real,
              Measure.real, div_eq_mul_inv]
          rw [hcf_real, ← mul_assoc, mul_div_cancel₀ _ hfx_pos.ne', div_div]
        rw [hscale]
        exact mul_nonneg hfx_pos.le hkl_sum_nn
    rw [hkl_lhs, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
    exact Finset.sum_congr rfl fun x _ ↦ (hterm x).symm
  · rw [klDiv_of_not_ac hac]
    have hex : ∃ x : X, ∃ y : Y, ρ {(x, y)} ≠ 0 ∧ (ρ.fst.prod Q.toMeasure) {(x, y)} = 0 := by
      by_contra hall
      push Not at hall
      apply hac
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
      rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
      have hp0 : (ρ.fst.prod Q.toMeasure) {(x, y)} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hxy)) hs0
      by_contra hne
      exact hall x y hne hp0
    obtain ⟨x₀, y₀, hxy₀, hp₀⟩ := hex
    have hx₀ : ρ.fst {x₀} ≠ 0 := fun h0 ↦ hxy₀ <| le_antisymm (by
      rw [← h0, fst_apply_singleton_eq_sum]
      exact Finset.single_le_sum (f := fun y' ↦ ρ {(x₀, y')}) (fun _ _ ↦ zero_le)
        (Finset.mem_univ y₀)) zero_le
    have hQy₀ : Q y₀ = 0 := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        Q.toMeasure_apply_singleton y₀ (measurableSet_singleton y₀), mul_eq_zero] at hp₀
      exact hp₀.resolve_left hx₀
    have hnot_ac : ¬ (condFiberPMF ρ x₀ hx₀).toMeasure ≪ Q.toMeasure := by
      intro hac'
      have hcf_ne : condFiberPMF ρ x₀ hx₀ y₀ ≠ 0 := by
        rw [condFiberPMF_apply]
        exact mul_ne_zero hxy₀ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      have h0 := hac' (s := {y₀}) (by
        rw [Q.toMeasure_apply_singleton y₀ (measurableSet_singleton y₀), hQy₀])
      rw [PMF.toMeasure_apply_singleton _ y₀ (measurableSet_singleton y₀)] at h0
      exact hcf_ne h0
    have hterm_top : (if hx : ρ.fst {x₀} ≠ 0 then
        ρ.fst {x₀} * klDiv (condFiberPMF ρ x₀ hx).toMeasure Q.toMeasure else 0) = ∞ := by
      rw [dite_eq_left hx₀, klDiv_of_not_ac hnot_ac, ENNReal.mul_top hx₀]
    symm
    exact top_unique (hterm_top ▸ Finset.single_le_sum
      (f := fun x ↦ if hx : ρ.fst {x} ≠ 0 then
        ρ.fst {x} * klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure else 0)
      (fun _ _ ↦ zero_le) (Finset.mem_univ x₀))

/-- Exact conditional-KL decomposition of mutual information (`\label{lem:kl}`, equality part):
$I(\rho) = \sum_{x \in X} \rho_X(\{x\}) D(P_{Y \mid X = x} \Vert \rho_Y)$. -/
theorem mutualInfo_eq_sum_condFiberPMF_klDiv (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ =
      ∑ x : X, if hx : ρ.fst {x} ≠ 0 then
        ρ.fst {x} * klDiv (condFiberPMF ρ x hx).toMeasure ρ.snd else 0 := by
  have heq := (mutualInfo_le_klDiv_fst_prod_eq_sum ρ ρ.snd.toPMF).2
  rwa [ρ.snd.toPMF_toMeasure, ← mutualInfo_def] at heq

/-- **Scarlett--Cevher auxiliary-distribution bound** (extended-real form): if every non-null
conditional fiber $P_{Y \mid X = x}$ has KL divergence at most $B$ from an auxiliary distribution
$Q$ on $Y$, then $I(\rho) \le B$. -/
theorem mutualInfo_le_of_forall_klDiv_le (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Q : PMF Y) {B : ℝ≥0∞}
    (hB : ∀ (x : X) (hx : ρ.fst {x} ≠ 0),
      klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure ≤ B) :
    mutualInfo ρ ≤ B := by
  obtain ⟨hle, heq⟩ := mutualInfo_le_klDiv_fst_prod_eq_sum ρ Q
  calc mutualInfo ρ
      ≤ klDiv ρ (ρ.fst.prod Q.toMeasure) := hle
    _ = ∑ x : X, if hx : ρ.fst {x} ≠ 0 then
          ρ.fst {x} * klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure else 0 := heq
    _ ≤ ∑ x : X, ρ.fst {x} * B := Finset.sum_le_sum fun x _ ↦ by
        split_ifs with hx
        · exact mul_le_mul_right (hB x hx) _
        · exact zero_le
    _ = (∑ x : X, ρ.fst {x}) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [sum_measure_singleton_eq_one ρ.fst, one_mul]

/-- **Scarlett--Cevher auxiliary-distribution bound** (real-valued form): if $B \ge 0$ and every
non-null conditional fiber $P_{Y \mid X = x}$ satisfies
$D(P_{Y \mid X = x} \Vert Q) \le \mathrm{ofReal}(B)$, then $(I(\rho))_{\mathbb{R}} \le B$. -/
theorem mutualInfo_toReal_le_of_forall_klDiv_le (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Q : PMF Y) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (x : X) (hx : ρ.fst {x} ≠ 0),
      klDiv (condFiberPMF ρ x hx).toMeasure Q.toMeasure ≤ ENNReal.ofReal B) :
    (mutualInfo ρ).toReal ≤ B := by
  have hle := mutualInfo_le_of_forall_klDiv_le ρ Q hB
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB0)

/-- Finite-sum upper bound for relative entropy between probability mass functions: if
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$ and
$\sum_{y \in Y} p(y) \log(p(y)/q(y)) \le B$, then $D(P_p \Vert P_q) \le \mathrm{ofReal}(B)$. -/
theorem klDiv_pmf_le_ofReal_of_sum_le {p q : PMF Y} (hsub : p.support ⊆ q.support) {B : ℝ}
    (hsum : ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) ≤ B) :
    klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal B := by
  rw [klDiv_pmf_eq_ofReal_sum hsub]
  exact ENNReal.ofReal_le_ofReal hsum

end ScarlettCevher

/-! ### 3. KL Convexity for Finite Mixtures -/

section KLConvexity

/-- **Finite-mixture KL convexity bound**: for a convex combination $\sum_{a \in s} w_a p_a$ of
probability measures with weights $w_a \in [0, \infty]$ summing to $1$ and a fixed reference
probability measure $q$, if $D(p_a \Vert q) \le B$ whenever $a \in s$ and $w_a \neq 0$, then
$D(\sum_{a \in s} w_a p_a \Vert q) \le B$. -/
theorem klDiv_mix_le_of_forall_le {ι Y : Type*} [MeasurableSpace Y] (s : Finset ι)
    (w : ι → ℝ≥0∞) (hw : ∑ a ∈ s, w a = 1) (p : ι → Measure Y)
    [∀ a, IsProbabilityMeasure (p a)] (q : Measure Y) [IsProbabilityMeasure q] {B : ℝ≥0∞}
    (hB : ∀ a ∈ s, w a ≠ 0 → klDiv (p a) q ≤ B) :
    klDiv (∑ a ∈ s, w a • p a) q ≤ B := by
  have hw_ne_top : ∀ a ∈ s, w a ≠ ∞ := fun a ha htop ↦ by
    have h1 : (∞ : ℝ≥0∞) ≤ 1 := hw ▸ htop ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) ha
    exact absurd (top_unique h1) ENNReal.one_ne_top
  let w' : ι → ℝ≥0 := fun a ↦ (w a).toNNReal
  have hw'_coe : ∀ a ∈ s, (w' a : ℝ≥0∞) = w a := fun a ha ↦ ENNReal.coe_toNNReal (hw_ne_top a ha)
  have hw'_coe_sum : ∑ a ∈ s, (w' a : ℝ≥0∞) = 1 :=
    (Finset.sum_congr rfl fun a ha ↦ hw'_coe a ha).trans hw
  have hw'_sum : ∑ a ∈ s, w' a = 1 := by
    rw [← ENNReal.coe_inj, ENNReal.coe_one]
    push_cast
    exact hw'_coe_sum
  have hmix : ∑ a ∈ s, w a • p a = ∑ a ∈ s, w' a • p a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [← Measure.coe_nnreal_smul, hw'_coe a ha]
  have hq_eq : ∑ a ∈ s, w' a • q = q := by
    rw [← Finset.sum_smul, hw'_sum, one_smul]
  calc klDiv (∑ a ∈ s, w a • p a) q
      = klDiv (∑ a ∈ s, w' a • p a) (∑ a ∈ s, w' a • q) := by rw [hmix, hq_eq]
    _ ≤ ∑ a ∈ s, (w' a : ℝ≥0∞) * klDiv (p a) q :=
        klDiv_finset_sum_le (s := s) (w := w') hw'_sum (μ := p) (ν := fun _ ↦ q)
    _ ≤ ∑ a ∈ s, (w' a : ℝ≥0∞) * B := Finset.sum_le_sum fun a ha ↦ by
        by_cases hwa : w a = 0
        · simp [w', hwa]
        · exact mul_le_mul_right (hB a ha hwa) _
    _ = (∑ a ∈ s, (w' a : ℝ≥0∞)) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [hw'_coe_sum, one_mul]

end KLConvexity

/-! ### 4. Fano's Inequality (Uniform Prior) and Non-Uniform Counterexample -/

section Fano

/-- **Fano's inequality for a uniform prior**: for finite discrete $V$ with $|V| \ge 2$ and
measurable random variables $X, \hat{X} : \Omega \to V$ on a probability space $(\Omega, P)$ with
$X$ uniformly distributed on $V$,
$1 - \frac{(I_P(X; \hat{X}))_{\mathbb{R}} + \log 2}{\log |V|} \le P(\hat{X} \neq X)$. -/
theorem fano_uniform_error_lower_bound {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (hcard : 2 ≤ Fintype.card V) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Xhat : Ω → V}
    (hX : Measurable X) (hXhat : Measurable Xhat)
    (hunif : ∀ v : V, (P.map X) {v} = (Fintype.card V : ℝ≥0∞)⁻¹) :
    1 - ((mutualInfoRV X Xhat P).toReal + Real.log 2) / Real.log (Fintype.card V) ≤
      P.real {ω | Xhat ω ≠ X ω} := by
  have hcard_real : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hlogV_pos : 0 < Real.log (Fintype.card V) := Real.log_pos (by linarith)
  have h2 := condEntropyRVReal_sub_log_two_le_mul_error (P := P) hcard hX.aemeasurable
    hXhat.aemeasurable (gHat := id) measurable_id
  have hmi_eq : condEntropyRVReal X Xhat P =
      Real.log (Fintype.card V) - (mutualInfoRV X Xhat P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX.aemeasurable hXhat.aemeasurable,
      shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (P.map X)).2 hunif,
      sub_sub_cancel]
  have hlog_le : Real.log ((Fintype.card V : ℝ) - 1) ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by linarith) (by linarith)
  have herr_nn : 0 ≤ P.real {ω | Xhat ω ≠ X ω} := measureReal_nonneg
  have hmul : Real.log (Fintype.card V) - ((mutualInfoRV X Xhat P).toReal + Real.log 2) ≤
      P.real {ω | Xhat ω ≠ X ω} * Real.log (Fintype.card V) := by
    have hstep1 : Real.log (Fintype.card V) - ((mutualInfoRV X Xhat P).toReal + Real.log 2) ≤
        P.real {ω | Xhat ω ≠ X ω} * Real.log ((Fintype.card V : ℝ) - 1) := by
      dsimp only [id] at h2
      linarith [h2, hmi_eq]
    have hstep2 : P.real {ω | Xhat ω ≠ X ω} * Real.log ((Fintype.card V : ℝ) - 1) ≤
        P.real {ω | Xhat ω ≠ X ω} * Real.log (Fintype.card V) :=
      mul_le_mul_of_nonneg_left hlog_le herr_nn
    exact hstep1.trans hstep2
  rw [show 1 - ((mutualInfoRV X Xhat P).toReal + Real.log 2) / Real.log (Fintype.card V) =
      (Real.log (Fintype.card V) - ((mutualInfoRV X Xhat P).toReal + Real.log 2)) /
        Real.log (Fintype.card V) by field_simp]
  exact (div_le_iff₀ hlogV_pos).2 hmul

/-- **Counterexample to non-uniform Fano's inequality**: for the point mass
$P = \delta_0$ on `Fin 4` and $X = \hat{X} = \mathrm{id}$, the estimation error vanishes while
$1 - ((I_P(X; \hat{X}))_{\mathbb{R}} + \log 2) / \log 4 = 1/2 > 0$. -/
theorem fano_counterexample_nonuniform :
    let P : Measure (Fin 4) := (PMF.pure (0 : Fin 4)).toMeasure
    let X : Fin 4 → Fin 4 := id
    let Xhat : Fin 4 → Fin 4 := id
    P.real {ω | Xhat ω ≠ X ω} <
      1 - ((mutualInfoRV X Xhat P).toReal + Real.log 2) / Real.log (Fintype.card (Fin 4)) := by
  intro P X Xhat
  have herr : P.real {ω | Xhat ω ≠ X ω} = 0 := by
    simp [X, Xhat]
  have hmi : (mutualInfoRV X Xhat P).toReal = 0 := by
    have hle := mutualInfoRV_toReal_le_shannonEntropyRVReal (U := X) (V := Xhat) (P := P)
      measurable_id.aemeasurable measurable_id.aemeasurable
    have hent : shannonEntropyRVReal X P = 0 := by
      rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure,
        pmfShannonEntropyReal_pure]
    exact le_antisymm (hle.trans_eq hent) ENNReal.toReal_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (Fintype.card (Fin 4) : ℝ) = 2 * Real.log 2 := by
    rw [Fintype.card_fin]
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  rw [herr, hmi, zero_add, hlog4]
  have hdiv : Real.log 2 / (2 * Real.log 2) = 2⁻¹ := by
    field_simp
  rw [hdiv]
  norm_num

end Fano

end Papers.arxiv_2306_10281

end
