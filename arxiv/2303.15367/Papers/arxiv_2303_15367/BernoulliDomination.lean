module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_15367.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-Domination, Concentration, and Upward Tree Percolation

This module formalizes Section 3.2 (Theorem 3.3, Corollary 3.5, Lemma 3.9) and Appendix Lemma A.3
of Hurley and Pirot, *Uniformly Random Colourings of Sparse Graphs* (`arXiv:2303.15367v1`),
including the repaired linear-regime Chernoff bounds and the boosted `2/3`-depth percolation
corollary used in the proof of Theorem 2.8. All results are proved under standard Lean axioms.

## Main declarations

- `chernoff_upper_of_prod_dom`, `chernoff_upper_two_pow_of_six_mul`,
  `chernoff_upper_exp_of_seven_mul`: upper-tail multiplicative and linear-regime Chernoff bounds
  for `{0, 1}` random variables dominated in product expectations by independent `{0, 1}` variables
  (Theorem 3.3, Panconesi--Srinivasan 1997 Theorem 3.4).
- `IsBernoulliDominated.chernoff_upper`, `IsBernoulliDominated.chernoff_upper_two_pow_of_six_mul`,
  `IsBernoulliDominated.chernoff_upper_exp_of_seven_mul`: direct Chernoff tail bounds for
  `Ber(p)`-dominated families without constructing an auxiliary independent space.
- `IsBernoulliDominated.renorm_ge`, `IsBernoulliDominated.renorm_gt`,
  `IsBernoulliDominated.renorm_exp_of_seven_mul`,
  `IsBernoulliDominated.renorm_two_pow_of_six_mul`: renormalization of `Ber(p)`-dominated families
  over disjoint equal-size blocks (Corollary 3.5).
- `chernoff_lower_of_neg_corr_complement`: lower-tail Chernoff bound under one-sided negative
  correlation of the complementary indicators `1 - X_i` (Lemma A.3, Molloy 2019 Lemma 3(b)).
- `upwardActive`, `upwardActive_zero`, `upwardActive_succ`, `upwardActive_add`,
  `card_activated_ge_pow_of_upwardActive`: `s`-upward percolation on full rooted `Δ`-ary trees.
- `percolation_bernoulliDominated`, `percolation_root_bound`,
  `percolation_root_bound_two_thirds`: root-activation tail bounds for `s`-upward percolation with
  `Ber(p)`-dominated leaf activations (Lemma 3.9 and its `⌈2f/3⌉` refinement).

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 3.2, Theorem 3.3 (`thm:concentration`, L660-672): `chernoff_upper_of_prod_dom`,
  `chernoff_upper_two_pow_of_six_mul`, `chernoff_upper_exp_of_seven_mul`,
  `IsBernoulliDominated.chernoff_upper`, `IsBernoulliDominated.chernoff_upper_two_pow_of_six_mul`,
  `IsBernoulliDominated.chernoff_upper_exp_of_seven_mul`.
- Section 3.2, Corollary 3.5 (`cor:renorm_ber`, L688-709): `IsBernoulliDominated.renorm_ge`,
  `IsBernoulliDominated.renorm_gt`, `IsBernoulliDominated.renorm_exp_of_seven_mul`,
  `IsBernoulliDominated.renorm_two_pow_of_six_mul`.
- Appendix, Lemma A.3 (`lem:chernoff`, L1344-1350): `chernoff_lower_of_neg_corr_complement`.
- Section 3.2, Lemma 3.9 (`lem:percolation`, L795-847): `upwardActive`,
  `percolation_bernoulliDominated`, `percolation_root_bound`, `percolation_root_bound_two_thirds`.

## Formalization notes

In Theorem 3.3 (`thm:concentration`, L670-671), the linear-regime specialization claims
`P(X ≥ σ) ≤ e^{-σ}` for every `σ ≥ 6 μ`; however, at `σ = 6 μ` the exact multiplicative bound
equals `(e^5 / 6^6)^μ = exp(-(6 ln 6 - 5) μ) ≈ exp(-5.7506 μ) > exp(-6 μ)` (which fails for
`Bin(n, μ / n)` at large `n`). The sharp repairs are `P(X ≥ σ) ≤ 2^{-σ}` for `σ ≥ 6 μ` and
`P(X ≥ σ) ≤ e^{-σ}` for `σ ≥ 7 μ` (since `7 ln 7 - 6 > 7`). Accordingly, Lemma 3.9
(`lem:percolation`, L813) is formalized under `s ≥ max {7 p Δ, 3 ln Δ}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Private Measure-Theoretic and Analytic Helpers -/

section Helpers

private lemma integral_eq_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f P) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) :
    P[f] = P.real {ω | f ω = 1} := by
  let f' := hf.mk f
  have hae : f =ᵐ[P] f' := hf.ae_eq_mk
  have hae_set : ({ω | f ω = 1} : Set Ω) =ᵐ[P] {ω | f' ω = 1} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae hae, measureReal_congr hae_set]
  have hf'_ind : f' =ᵐ[P] ({ω | f' ω = 1}).indicator (1 : Ω → ℝ) := by
    filter_upwards [hae] with ω hω
    by_cases h1 : f' ω = 1
    · simp [h1]
    · have h0 : f' ω = 0 := by rcases hf01 ω with h | h <;> simp_all
      simp [h0]
  rw [integral_congr_ae hf'_ind]
  exact integral_indicator_one (hf.measurable_mk (measurableSet_singleton 1))

private lemma integral_nonneg_of_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) : 0 ≤ P[f] := by
  rw [integral_eq_measureReal_eq_one hf hf01]; exact measureReal_nonneg

private lemma integrable_of_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) : Integrable f P :=
  Integrable.of_mem_Icc 0 1 hf <| Filter.Eventually.of_forall fun ω ↦ by
    rcases hf01 ω with h0 | h1 <;> constructor <;> linarith

private lemma aemeasurable_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aemeasurable_const
  | insert a s' ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s', X i ω) = fun ω ↦ X a ω + ∑ i ∈ s', X i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hX a (mem_insert_self a s')).add (ih fun i hi ↦ hX i (mem_insert_of_mem hi))

private lemma aemeasurable_prod_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {s S : Finset ι} (hSs : S ⊆ s) (hX : ∀ i ∈ s, AEMeasurable (X i) P) :
    AEMeasurable (∏ i ∈ S, X i) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact aemeasurable_const
  | insert a T ha ih =>
    have hprod : (∏ i ∈ insert a T, X i) = fun ω ↦ X a ω * (∏ i ∈ T, X i) ω := by
      ext ω; simp [Finset.prod_insert ha]
    rw [hprod]
    exact (hX a (hSs (mem_insert_self a T))).mul (ih ((subset_insert a T).trans hSs))

private lemma prod_mem_zero_one {Ω ι : Type*} {X : ι → Ω → ℝ} {s S : Finset ι} (hSs : S ⊆ s)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    (∏ i ∈ S, X i) ω = 0 ∨ (∏ i ∈ S, X i) ω = 1 := by
  classical
  rw [Finset.prod_apply]
  by_cases hall : ∀ i ∈ S, X i ω = 1
  · exact Or.inr (Finset.prod_eq_one hall)
  · push Not at hall; obtain ⟨i₀, hi₀S, hi₀_ne⟩ := hall
    exact Or.inl (Finset.prod_eq_zero hi₀S ((h01 i₀ (hSs hi₀S) ω).resolve_right hi₀_ne))

private lemma prod_eq_one_iff {Ω ι : Type*} {X : ι → Ω → ℝ} {s S : Finset ι} (hSs : S ⊆ s)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    (∏ i ∈ S, X i) ω = 1 ↔ ∀ i ∈ S, X i ω = 1 := by
  classical
  rw [Finset.prod_apply]
  refine ⟨fun hprod i hiS ↦ by_contra fun hne ↦ ?_, fun hall ↦ Finset.prod_eq_one hall⟩
  rw [Finset.prod_eq_zero hiS ((h01 i (hSs hiS) ω).resolve_right hne)] at hprod
  exact zero_ne_one hprod

private lemma integrable_prod_of_zero_one {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s S : Finset ι} (hSs : S ⊆ s)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    Integrable (∏ i ∈ S, X i) P :=
  integrable_of_zero_one (aemeasurable_prod_of_mem hSs hX) (prod_mem_zero_one hSs h01)

private lemma integrable_finset_sum_of_mem {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ T, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ T, f a ω) P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ P
  | insert a T ha ih =>
    have hsum : (fun ω ↦ ∑ b ∈ insert a T, f b ω) = fun ω ↦ f a ω + ∑ b ∈ T, f b ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (mem_insert_self a T)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

private lemma integral_finset_sum_eq {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ T, Integrable (f a) P) :
    ∫ ω, (∑ a ∈ T, f a ω) ∂P = ∑ a ∈ T, ∫ ω, f a ω ∂P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hfT : ∀ b ∈ T, Integrable (f b) P := fun b hb ↦ hf b (mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a T)) (integrable_finset_sum_of_mem T f hfT), ih hfT]

private lemma integrable_exp_mul_sum_of_zero_one {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  have hae : AEMeasurable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P :=
    Real.measurable_exp.comp_aemeasurable ((aemeasurable_sum_of_mem hX).const_mul t)
  refine Integrable.of_bound hae.aestronglyMeasurable (Real.exp (|t| * (#s : ℝ)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum_nn : 0 ≤ ∑ i ∈ s, X i ω :=
    Finset.sum_nonneg fun i hi ↦ by rcases h01 i hi ω with h0 | h1 <;> linarith
  have hsum_le : ∑ i ∈ s, X i ω ≤ (#s : ℝ) := by
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by rcases h01 i hi ω with h0 | h1 <;> linarith
      _ = (#s : ℝ) := by simp
  calc t * ∑ i ∈ s, X i ω ≤ |t * ∑ i ∈ s, X i ω| := le_abs_self _
    _ = |t| * ∑ i ∈ s, X i ω := by rw [abs_mul, abs_of_nonneg hsum_nn]
    _ ≤ |t| * (#s : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

private lemma prod_one_add_mul_eq_sum_powerset {ι R : Type*} [CommRing R] (s : Finset ι) (a : R)
    (x : ι → R) : ∏ i ∈ s, (1 + a * x i) = ∑ S ∈ s.powerset, a ^ #S * ∏ i ∈ S, x i := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma exp_mul_eq_one_add_of_zero_one {x : ℝ} (hx : x = 0 ∨ x = 1) (t : ℝ) :
    Real.exp (t * x) = 1 + (Real.exp t - 1) * x := by
  rcases hx with rfl | rfl <;> simp

private lemma mgf_sum_le_of_prod_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ ∏ i ∈ J, p i)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ Real.exp ((∑ i ∈ s, p i) * (Real.exp t - 1)) := by
  have hexp : ∀ ω, Real.exp (t * ∑ i ∈ s, X i ω) =
      ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω := fun ω ↦ by
    calc Real.exp (t * ∑ i ∈ s, X i ω) = ∏ i ∈ s, Real.exp (t * X i ω) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ i ∈ s, (1 + (Real.exp t - 1) * X i ω) :=
          Finset.prod_congr rfl fun i hi ↦ exp_mul_eq_one_add_of_zero_one (h01 i hi ω) t
      _ = ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω := by
          simpa [Finset.prod_apply] using
            prod_one_add_mul_eq_sum_powerset s (Real.exp t - 1) (fun i ↦ X i ω)
  have hint : ∀ S ∈ s.powerset,
      Integrable (fun ω ↦ (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω) P := fun S hS ↦
    (integrable_prod_of_zero_one (mem_powerset.mp hS) hX h01).const_mul _
  have het : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  calc mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t
      = ∫ ω, (∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω) ∂P := by
        simp only [mgf, hexp]
    _ = ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * P[∏ i ∈ S, X i] := by
        rw [integral_finset_sum_eq _ _ hint]
        exact Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _
    _ ≤ ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * ∏ i ∈ S, p i :=
        Finset.sum_le_sum fun S hS ↦
          mul_le_mul_of_nonneg_left (hdom S (mem_powerset.mp hS)) (pow_nonneg het _)
    _ = ∏ i ∈ s, (1 + (Real.exp t - 1) * p i) :=
        (prod_one_add_mul_eq_sum_powerset s (Real.exp t - 1) p).symm
    _ ≤ ∏ i ∈ s, Real.exp ((Real.exp t - 1) * p i) :=
        Finset.prod_le_prod₀ (fun i hi ↦ by have := hp i hi; positivity)
          fun i _ ↦ by linarith [Real.add_one_le_exp ((Real.exp t - 1) * p i)]
    _ = Real.exp ((∑ i ∈ s, p i) * (Real.exp t - 1)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, mul_comm]

private lemma rpow_exp_div_eq_exp_neg_bennettRate {δ μ : ℝ} (hδ : 0 < δ) :
    (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ μ = Real.exp (-μ * bennettRate δ) := by
  have h1d : 0 < 1 + δ := by linarith
  have hpos : 0 < Real.exp δ / (1 + δ) ^ (1 + δ) :=
    div_pos (Real.exp_pos δ) (Real.rpow_pos_of_pos h1d _)
  rw [Real.rpow_def_of_pos hpos, Real.log_div (Real.exp_pos δ).ne'
    (Real.rpow_pos_of_pos h1d _).ne', Real.log_exp, Real.log_rpow h1d, bennettRate_def]
  congr 1; ring

private lemma chernoff_upper_bennett_of_prod_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ ∏ i ∈ J, p i)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, p i) ≤ ∑ i ∈ s, X i ω} ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (∑ i ∈ s, p i) := by
  set μ : ℝ := ∑ i ∈ s, p i
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  rw [rpow_exp_div_eq_exp_neg_bennettRate hδ]
  calc P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * μ) ht (integrable_exp_mul_sum_of_zero_one hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
        gcongr; exact mgf_sum_le_of_prod_le hX h01 hp hdom ht
    _ = Real.exp (-μ * bennettRate δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [Real.exp_log h1d, bennettRate_def]; ring

private lemma measureReal_sum_ge_eq_zero_of_sum_prod_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ ∏ i ∈ J, p i)
    (hμ0 : ∑ i ∈ s, p i = 0) {σ : ℝ} (hσ : 0 < σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} = 0 := by
  have hpi0 : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hμ0
  have hXi0 : ∀ i ∈ s, P.real {ω | X i ω = 1} = 0 := fun i hi ↦ by
    have h1 := hdom {i} (singleton_subset_iff.mpr hi)
    simp only [prod_singleton] at h1
    rw [integral_eq_measureReal_eq_one (hX i hi) (h01 i hi), hpi0 i hi] at h1
    exact le_antisymm h1 measureReal_nonneg
  have hsub : {ω | σ ≤ ∑ i ∈ s, X i ω} ⊆ ⋃ i ∈ s, {ω | X i ω = 1} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    have hzero : ∑ i ∈ s, X i ω = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (h01 i hi ω).resolve_right (hnot i hi)
    simp only [Set.mem_ofPred_eq] at hω; linarith
  have hle : P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ ∑ i ∈ s, P.real {ω | X i ω = 1} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le s _)
  exact le_antisymm (hle.trans (Finset.sum_eq_zero hXi0).le) measureReal_nonneg

private lemma log_two_le_log_six_sub_five_div_six : Real.log 2 ≤ Real.log 6 - 5 / 6 := by
  have hexp : Real.exp (5 / 6 : ℝ) ≤ 3 := by
    have h1 : Real.exp (5 : ℝ) ≤ (3 : ℝ) ^ (6 : ℕ) := by
      have h5 : Real.exp (5 : ℝ) = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (n := 5) (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ (5 : ℕ) < (3 : ℝ) ^ (6 : ℕ) by norm_num]
    have h6 : (Real.exp (5 / 6 : ℝ)) ^ (6 : ℕ) = Real.exp (5 : ℝ) := by
      rw [← Real.exp_nat_mul]; ring_nf
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 3) (n := 6) (by norm_num)]
  have hlog : (5 / 6 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp (5 / 6 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hexp
  have h6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma one_le_log_seven_sub_six_div_seven : (1 : ℝ) ≤ Real.log 7 - 6 / 7 := by
  have hexp : Real.exp (13 / 7 : ℝ) ≤ 7 := by
    have h1 : Real.exp (13 : ℝ) ≤ (7 : ℝ) ^ (7 : ℕ) := by
      have h13 : Real.exp (13 : ℝ) = (Real.exp 1) ^ (13 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h13]
      have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (n := 13) (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ (13 : ℕ) < (7 : ℝ) ^ (7 : ℕ) by norm_num]
    have h7 : (Real.exp (13 / 7 : ℝ)) ^ (7 : ℕ) = Real.exp (13 : ℝ) := by
      rw [← Real.exp_nat_mul]; ring_nf
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 7) (n := 7) (by norm_num)]
  have hlog : (13 / 7 : ℝ) ≤ Real.log 7 := by
    rw [← Real.log_exp (13 / 7 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hexp
  linarith

private lemma chernoff_upper_linear_of_prod_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ ∏ i ∈ J, p i)
    {c r σ : ℝ} (hc : 1 < c) (hr : r ≤ Real.log c - 1 + 1 / c)
    (hσ : c * (∑ i ∈ s, p i) ≤ σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-r * σ) := by
  set μ : ℝ := ∑ i ∈ s, p i
  have hμ : 0 ≤ μ := Finset.sum_nonneg hp
  rcases hμ.eq_or_lt with hμ0 | hμpos
  · rcases lt_or_eq_of_le (by nlinarith : 0 ≤ σ) with hσpos | hσ0
    · rw [measureReal_sum_ge_eq_zero_of_sum_prod_zero hX h01 hp hdom hμ0.symm hσpos]
      exact (Real.exp_pos _).le
    · rw [← hσ0, mul_zero, Real.exp_zero]; exact measureReal_le_one
  · set δ : ℝ := σ / μ - 1
    have hσ_div : c ≤ σ / μ := (le_div_iff₀ hμpos).mpr (by linarith)
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have h1d : 1 + δ = σ / μ := by dsimp only [δ]; ring
    have hmul : (1 + δ) * μ = σ := by rw [h1d, div_mul_cancel₀ _ hμpos.ne']
    have hbound := chernoff_upper_bennett_of_prod_le hX h01 hp hdom hδ
    rw [hmul, rpow_exp_div_eq_exp_neg_bennettRate hδ] at hbound
    refine hbound.trans (Real.exp_le_exp.mpr ?_)
    have hσpos : 0 < σ := by nlinarith
    have hben : μ * bennettRate δ = σ * (Real.log (σ / μ) - 1 + μ / σ) := by
      rw [bennettRate_def, h1d]; dsimp only [δ]; field_simp [hμpos.ne', hσpos.ne']; ring
    have hrate_ge : r ≤ Real.log (σ / μ) - 1 + μ / σ := by
      have h1 : Real.log c - 1 + 1 / c ≤ Real.log (σ / μ) - 1 + μ / σ := by
        have hstep : Real.log (c * μ / σ) ≤ c * μ / σ - 1 := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < c * μ / σ by positivity)]
        have hlog_split : Real.log (c * μ / σ) = Real.log c - Real.log (σ / μ) := by
          rw [Real.log_div (by positivity) hσpos.ne', Real.log_mul (by linarith) hμpos.ne',
            Real.log_div hσpos.ne' hμpos.ne']
          ring
        have hsub : 1 - c * μ / σ ≤ Real.log (σ / μ) - Real.log c := by linarith
        have hdiv : 1 / c - μ / σ ≤ 1 - c * μ / σ := by
          have hcpos : 0 < c := by linarith
          have hle1 : c * μ / σ ≤ 1 := by rw [div_le_one hσpos]; linarith
          have : 1 / c - μ / σ = (1 / c) * (1 - c * μ / σ) := by field_simp [hcpos.ne']
          rw [this]
          nlinarith [(div_le_one hcpos).mpr hc.le]
        linarith
      exact hr.trans h1
    have hmul_step := mul_le_mul_of_nonneg_left hrate_ge hσpos.le
    linarith

private lemma iIndepFun_integral_prod_eq_prod {Ω' ι : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : ι → Ω' → ℝ} {s J : Finset ι}
    (hJs : J ⊆ s) (hY : ∀ i ∈ s, AEMeasurable (Y i) Q) (hYind : iIndepFun Y Q) :
    Q[∏ i ∈ J, Y i] = ∏ i ∈ J, Q[Y i] := by
  have hindJ : iIndepFun (fun i : J ↦ Y i.1) Q := hYind.precomp Subtype.val_injective
  have hmJ : ∀ i : J, AEStronglyMeasurable (Y i.1) Q :=
    fun i ↦ (hY i.1 (hJs i.2)).aestronglyMeasurable
  have h1 : Q[∏ i : J, Y i.1] = ∏ i : J, Q[Y i.1] := hindJ.integral_prod_eq_prod_integral hmJ
  have hL : (∏ i ∈ J, Y i) = ∏ i : J, Y i.1 := by
    ext ω; simp only [Finset.prod_apply]
    exact (Finset.prod_coe_sort J (fun i ↦ Y i ω)).symm
  rw [hL, h1]
  exact Finset.prod_coe_sort J (fun i ↦ Q[Y i])

end Helpers

/-! ### Theorem 3.3: Upper-Tail Chernoff Bounds under Product and Bernoulli Domination -/

section Theorem3_3

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}

/-- **Theorem 3.3 (multiplicative form, `thm:concentration`, HuPi23.tex:660-669;
Panconesi--Srinivasan 1997, Theorem 3.4)**: if `{0, 1}`-valued random variables `(X_i)_{i ∈ s}`
are dominated in every product expectation by independent `{0, 1}`-valued random variables
`(Y_i)_{i ∈ s}` with total mean `μ = ∑ i ∈ s, Q[Y i]`, then for all `δ > 0`,
`P(∑ X_i ≥ (1 + δ) μ) ≤ (exp δ / (1 + δ) ^ (1 + δ)) ^ μ`. -/
theorem chernoff_upper_of_prod_dom {s : Finset ι} {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) Q) (hY01 : ∀ i ∈ s, ∀ ω, Y i ω = 0 ∨ Y i ω = 1)
    (hYind : iIndepFun Y Q) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ Q[∏ i ∈ J, Y i])
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, Q[Y i]) ≤ ∑ i ∈ s, X i ω} ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (∑ i ∈ s, Q[Y i]) :=
  chernoff_upper_bennett_of_prod_le hX hX01
    (fun i hi ↦ integral_nonneg_of_zero_one (hY i hi) (hY01 i hi))
    (fun J hJs ↦ (hdom J hJs).trans_eq (iIndepFun_integral_prod_eq_prod hJs hY hYind)) hδ

/-- **Theorem 3.3 (repaired linear regime, base `2`, `thm:concentration`, HuPi23.tex:670-671)**:
under the hypotheses of `chernoff_upper_of_prod_dom`, for every `σ ≥ 6 μ`,
`P(∑ X_i ≥ σ) ≤ 2 ^ (-σ)`. -/
theorem chernoff_upper_two_pow_of_six_mul {s : Finset ι} {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) Q) (hY01 : ∀ i ∈ s, ∀ ω, Y i ω = 0 ∨ Y i ω = 1)
    (hYind : iIndepFun Y Q) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ Q[∏ i ∈ J, Y i])
    {σ : ℝ} (hσ : 6 * (∑ i ∈ s, Q[Y i]) ≤ σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ (2 : ℝ) ^ (-σ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * -σ = -(Real.log 2) * σ
    by ring]
  exact chernoff_upper_linear_of_prod_le hX hX01
    (fun i hi ↦ integral_nonneg_of_zero_one (hY i hi) (hY01 i hi))
    (fun J hJs ↦ (hdom J hJs).trans_eq (iIndepFun_integral_prod_eq_prod hJs hY hYind))
    (c := 6) (r := Real.log 2) (by norm_num) (by linarith [log_two_le_log_six_sub_five_div_six]) hσ

/-- **Theorem 3.3 (repaired linear regime, base `e`, `thm:concentration`, HuPi23.tex:670-671)**:
under the hypotheses of `chernoff_upper_of_prod_dom`, for every `σ ≥ 7 μ`,
`P(∑ X_i ≥ σ) ≤ exp (-σ)`. -/
theorem chernoff_upper_exp_of_seven_mul {s : Finset ι} {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) Q) (hY01 : ∀ i ∈ s, ∀ ω, Y i ω = 0 ∨ Y i ω = 1)
    (hYind : iIndepFun Y Q) (hdom : ∀ J ⊆ s, P[∏ i ∈ J, X i] ≤ Q[∏ i ∈ J, Y i])
    {σ : ℝ} (hσ : 7 * (∑ i ∈ s, Q[Y i]) ≤ σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-σ) := by
  simpa using chernoff_upper_linear_of_prod_le hX hX01
    (fun i hi ↦ integral_nonneg_of_zero_one (hY i hi) (hY01 i hi))
    (fun J hJs ↦ (hdom J hJs).trans_eq (iIndepFun_integral_prod_eq_prod hJs hY hYind))
    (c := 7) (r := 1) (by norm_num) (by linarith [one_le_log_seven_sub_six_div_seven]) hσ

/-- Direct multiplicative Chernoff upper-tail bound for a `Ber(p)`-dominated family on a finite
set `s` (Theorem 3.3 specialized to `IsBernoulliDominated`). -/
theorem IsBernoulliDominated.chernoff_upper {s : Finset ι} {X : ι → Ω → ℝ} {p : ℝ}
    (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (p * (s.card : ℝ)) ≤ ∑ i ∈ s, X i ω} ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (p * (s.card : ℝ)) := by
  have hsum : ∑ _i ∈ s, p = p * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum]
  exact chernoff_upper_bennett_of_prod_le hX hX01 (fun _ _ ↦ hp)
    (fun J _ ↦ by simpa [Finset.prod_const] using (isBernoulliDominated_iff.mp hdom) J) hδ

/-- Direct `2 ^ (-σ)` linear-regime Chernoff bound for a `Ber(p)`-dominated family when
`6 * (p * |s|) ≤ σ`. -/
theorem IsBernoulliDominated.chernoff_upper_two_pow_of_six_mul {s : Finset ι} {X : ι → Ω → ℝ}
    {p : ℝ} (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {σ : ℝ} (hσ : 6 * (p * (s.card : ℝ)) ≤ σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ (2 : ℝ) ^ (-σ) := by
  have hsum : ∑ _i ∈ s, p = p * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show Real.log 2 * -σ = -(Real.log 2) * σ
    by ring]
  exact chernoff_upper_linear_of_prod_le hX hX01 (fun _ _ ↦ hp)
    (fun J _ ↦ by simpa [Finset.prod_const] using (isBernoulliDominated_iff.mp hdom) J)
    (c := 6) (r := Real.log 2) (by norm_num) (by linarith [log_two_le_log_six_sub_five_div_six])
    (by rwa [hsum])

/-- Direct `exp (-σ)` linear-regime Chernoff bound for a `Ber(p)`-dominated family when
`7 * (p * |s|) ≤ σ`. -/
theorem IsBernoulliDominated.chernoff_upper_exp_of_seven_mul {s : Finset ι} {X : ι → Ω → ℝ}
    {p : ℝ} (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hX01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {σ : ℝ} (hσ : 7 * (p * (s.card : ℝ)) ≤ σ) :
    P.real {ω | σ ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-σ) := by
  have hsum : ∑ _i ∈ s, p = p * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simpa using chernoff_upper_linear_of_prod_le hX hX01 (fun _ _ ↦ hp)
    (fun J _ ↦ by simpa [Finset.prod_const] using (isBernoulliDominated_iff.mp hdom) J)
    (c := 7) (r := 1) (by norm_num) (by linarith [one_le_log_seven_sub_six_div_seven])
    (by rwa [hsum])

end Theorem3_3

/-! ### Corollary 3.5: Renormalization of Bernoulli-Dominated Random Variables -/

section Corollary3_5

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_indicator_ge_sum {X : ι → Ω → ℝ} {Q : Finset ι} (σ : ℝ)
    (hX : ∀ j ∈ Q, AEMeasurable (X j) P) :
    AEMeasurable (fun ω ↦ if σ ≤ ∑ j ∈ Q, X j ω then (1 : ℝ) else 0) P :=
  (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
    (aemeasurable_sum_of_mem hX)

private lemma aemeasurable_indicator_gt_sum {X : ι → Ω → ℝ} {Q : Finset ι} (σ : ℝ)
    (hX : ∀ j ∈ Q, AEMeasurable (X j) P) :
    AEMeasurable (fun ω ↦ if σ < ∑ j ∈ Q, X j ω then (1 : ℝ) else 0) P :=
  (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp_aemeasurable
    (aemeasurable_sum_of_mem hX)

variable [IsProbabilityMeasure P]

private lemma renorm_prod_le_measureReal_biUnion [DecidableEq ι] {X : ι → Ω → ℝ}
    {Q : κ → Finset ι} (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)))
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P) (σ : ℝ) (J : Finset κ) :
    P[∏ i ∈ J, fun ω ↦ if σ ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0] ≤
      P.real {ω | (J.card : ℝ) * σ ≤ ∑ x ∈ J.biUnion Q, X x ω} := by
  let R : κ → Ω → ℝ := fun i ω ↦ if σ ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0
  have hRm : ∀ i ∈ J, AEMeasurable (R i) P := fun i _ ↦ aemeasurable_indicator_ge_sum σ (hX i)
  have hR01 : ∀ i ∈ J, ∀ ω, R i ω = 0 ∨ R i ω = 1 := fun i _ ω ↦ by
    dsimp only [R]; split_ifs <;> simp
  rw [integral_eq_measureReal_eq_one (aemeasurable_prod_of_mem Subset.rfl hRm)
    (prod_mem_zero_one Subset.rfl hR01)]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [prod_eq_one_iff Subset.rfl hR01] at hω
  rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  calc (J.card : ℝ) * σ = ∑ _i ∈ J, σ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, ∑ j ∈ Q i, X j ω := Finset.sum_le_sum fun i hi ↦ by
        have hi1 := hω i hi; dsimp only [R] at hi1
        by_contra hlt; simp only [hlt, ↓reduceIte] at hi1; exact zero_ne_one hi1

private lemma renorm_ge_of_tail_bound {X : ι → Ω → ℝ} {Q : κ → Finset ι} {r : ℕ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (hcard : ∀ i, (Q i).card = r)
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P)
    (hX01 : ∀ i, ∀ j ∈ Q i, ∀ ω, X j ω = 0 ∨ X j ω = 1) {σ q : ℝ}
    (htail : ∀ [DecidableEq ι] (J : Finset κ),
      ((J.biUnion Q).card : ℝ) = (J.card : ℝ) * (r : ℝ) →
      (∀ x ∈ J.biUnion Q, AEMeasurable (X x) P) →
      (∀ x ∈ J.biUnion Q, ∀ ω, X x ω = 0 ∨ X x ω = 1) →
      P.real {ω | (J.card : ℝ) * σ ≤ ∑ x ∈ J.biUnion Q, X x ω} ≤ q ^ J.card) :
    IsBernoulliDominated P (fun i ω ↦ if σ ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0) q := by
  classical
  rw [isBernoulliDominated_iff]
  intro J
  have hcard_biUnion : ((J.biUnion Q).card : ℝ) = (J.card : ℝ) * (r : ℝ) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]; simp [hcard]
  have hXm : ∀ x ∈ J.biUnion Q, AEMeasurable (X x) P := fun x hx ↦ by
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx; exact hX i x hxi
  have hX01' : ∀ x ∈ J.biUnion Q, ∀ ω, X x ω = 0 ∨ X x ω = 1 := fun x hx ↦ by
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx; exact hX01 i x hxi
  exact (renorm_prod_le_measureReal_biUnion hdisj hX σ J).trans (htail J hcard_biUnion hXm hX01')

/-- **Corollary 3.5 (non-strict threshold, `cor:renorm_ber`, HuPi23.tex:688-709)**:
if `X` is `Ber(p)`-dominated and `Q : κ → Finset ι` are pairwise disjoint blocks of equal
cardinality `r`, then the block-deviation indicators
`R i ω := if (1 + δ) * (p * r) ≤ ∑ j ∈ Q i, X j ω then 1 else 0` are `Ber(q)`-dominated for
`q = (exp δ / (1 + δ) ^ (1 + δ)) ^ (p * r)`. -/
theorem IsBernoulliDominated.renorm_ge {X : ι → Ω → ℝ} {p : ℝ}
    (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p) {Q : κ → Finset ι} {r : ℕ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (hcard : ∀ i, (Q i).card = r)
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P)
    (hX01 : ∀ i, ∀ j ∈ Q i, ∀ ω, X j ω = 0 ∨ X j ω = 1) {δ : ℝ} (hδ : 0 < δ) :
    IsBernoulliDominated P
      (fun i ω ↦ if (1 + δ) * (p * (r : ℝ)) ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0)
      ((Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (p * (r : ℝ))) := by
  refine renorm_ge_of_tail_bound hdisj hcard hX hX01 fun J hcard_u hXm hX01' ↦ ?_
  have hch := hdom.chernoff_upper (s := J.biUnion Q) hp hXm hX01' hδ
  rw [hcard_u] at hch
  have hbase_nn : 0 ≤ Real.exp δ / (1 + δ) ^ (1 + δ) := by positivity
  calc P.real {ω | (J.card : ℝ) * ((1 + δ) * (p * (r : ℝ))) ≤ ∑ x ∈ J.biUnion Q, X x ω}
      = P.real {ω | (1 + δ) * (p * ((J.card : ℝ) * (r : ℝ))) ≤ ∑ x ∈ J.biUnion Q, X x ω} := by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq]; ring_nf
    _ ≤ (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (p * ((J.card : ℝ) * (r : ℝ))) := hch
    _ = ((Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (p * (r : ℝ))) ^ J.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]; congr 1; ring

/-- **Corollary 3.5 (strict threshold as written in `cor:renorm_ber`, HuPi23.tex:692)**:
same renormalization bound with strict inequality `∑ j ∈ Q i, X j ω > (1 + δ) * (p * r)`. -/
theorem IsBernoulliDominated.renorm_gt {X : ι → Ω → ℝ} {p : ℝ}
    (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p) {Q : κ → Finset ι} {r : ℕ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (hcard : ∀ i, (Q i).card = r)
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P)
    (hX01 : ∀ i, ∀ j ∈ Q i, ∀ ω, X j ω = 0 ∨ X j ω = 1) {δ : ℝ} (hδ : 0 < δ) :
    IsBernoulliDominated P
      (fun i ω ↦ if (1 + δ) * (p * (r : ℝ)) < ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0)
      ((Real.exp δ / (1 + δ) ^ (1 + δ)) ^ (p * (r : ℝ))) := by
  have hge := hdom.renorm_ge hp hdisj hcard hX hX01 hδ
  rw [isBernoulliDominated_iff] at hge ⊢
  intro J
  let Rlt : κ → Ω → ℝ :=
    fun i ω ↦ if (1 + δ) * (p * (r : ℝ)) < ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0
  let Rle : κ → Ω → ℝ :=
    fun i ω ↦ if (1 + δ) * (p * (r : ℝ)) ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0
  have hlt_m : ∀ i ∈ J, AEMeasurable (Rlt i) P :=
    fun i _ ↦ aemeasurable_indicator_gt_sum _ (hX i)
  have hle_m : ∀ i ∈ J, AEMeasurable (Rle i) P :=
    fun i _ ↦ aemeasurable_indicator_ge_sum _ (hX i)
  have hlt01 : ∀ i ∈ J, ∀ ω, Rlt i ω = 0 ∨ Rlt i ω = 1 := fun i _ ω ↦ by
    dsimp only [Rlt]; split_ifs <;> simp
  have hle01 : ∀ i ∈ J, ∀ ω, Rle i ω = 0 ∨ Rle i ω = 1 := fun i _ ω ↦ by
    dsimp only [Rle]; split_ifs <;> simp
  have hmono : ∀ ω, (∏ i ∈ J, Rlt i) ω ≤ (∏ i ∈ J, Rle i) ω := fun ω ↦ by
    simp only [Finset.prod_apply]
    refine Finset.prod_le_prod₀ (fun i hi ↦ by rcases hlt01 i hi ω with h | h <;> linarith)
      fun i _ ↦ ?_
    dsimp only [Rlt, Rle]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (le_of_lt h1)).elim
    · exact zero_le_one
    · exact le_rfl
  exact (integral_mono (integrable_prod_of_zero_one Subset.rfl hlt_m hlt01)
    (integrable_prod_of_zero_one Subset.rfl hle_m hle01) hmono).trans (hge J)

/-- **Corollary 3.5 (linear regime `7 μ → exp (-σ)`)**: when `7 * (p * r) ≤ σ`, the block
indicators `if σ ≤ ∑ j ∈ Q i, X j ω then 1 else 0` are `Ber(exp (-σ))`-dominated. -/
theorem IsBernoulliDominated.renorm_exp_of_seven_mul {X : ι → Ω → ℝ} {p : ℝ}
    (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p) {Q : κ → Finset ι} {r : ℕ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (hcard : ∀ i, (Q i).card = r)
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P)
    (hX01 : ∀ i, ∀ j ∈ Q i, ∀ ω, X j ω = 0 ∨ X j ω = 1) {σ : ℝ} (hσ : 7 * (p * (r : ℝ)) ≤ σ) :
    IsBernoulliDominated P
      (fun i ω ↦ if σ ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0) (Real.exp (-σ)) := by
  refine renorm_ge_of_tail_bound hdisj hcard hX hX01 fun J hcard_u hXm hX01' ↦ ?_
  have hσJ : 7 * (p * ((J.biUnion Q).card : ℝ)) ≤ (J.card : ℝ) * σ := by
    rw [hcard_u]; have : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _; nlinarith
  calc P.real {ω | (J.card : ℝ) * σ ≤ ∑ x ∈ J.biUnion Q, X x ω}
      ≤ Real.exp (-((J.card : ℝ) * σ)) := hdom.chernoff_upper_exp_of_seven_mul hp hXm hX01' hσJ
    _ = (Real.exp (-σ)) ^ J.card := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Corollary 3.5 (linear regime `6 μ → 2 ^ (-σ)`)**: when `6 * (p * r) ≤ σ`, the block
indicators `if σ ≤ ∑ j ∈ Q i, X j ω then 1 else 0` are `Ber(2 ^ (-σ))`-dominated. -/
theorem IsBernoulliDominated.renorm_two_pow_of_six_mul {X : ι → Ω → ℝ} {p : ℝ}
    (hdom : IsBernoulliDominated P X p) (hp : 0 ≤ p) {Q : κ → Finset ι} {r : ℕ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (hcard : ∀ i, (Q i).card = r)
    (hX : ∀ i, ∀ j ∈ Q i, AEMeasurable (X j) P)
    (hX01 : ∀ i, ∀ j ∈ Q i, ∀ ω, X j ω = 0 ∨ X j ω = 1) {σ : ℝ} (hσ : 6 * (p * (r : ℝ)) ≤ σ) :
    IsBernoulliDominated P
      (fun i ω ↦ if σ ≤ ∑ j ∈ Q i, X j ω then (1 : ℝ) else 0) ((2 : ℝ) ^ (-σ)) := by
  refine renorm_ge_of_tail_bound hdisj hcard hX hX01 fun J hcard_u hXm hX01' ↦ ?_
  have hσJ : 6 * (p * ((J.biUnion Q).card : ℝ)) ≤ (J.card : ℝ) * σ := by
    rw [hcard_u]; have : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _; nlinarith
  calc P.real {ω | (J.card : ℝ) * σ ≤ ∑ x ∈ J.biUnion Q, X x ω}
      ≤ (2 : ℝ) ^ (-((J.card : ℝ) * σ)) := hdom.chernoff_upper_two_pow_of_six_mul hp hXm hX01' hσJ
    _ = ((2 : ℝ) ^ (-σ)) ^ J.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring

end Corollary3_5

/-! ### Lemma A.3: Lower-Tail Chernoff Bound under One-Sided Complement Negative Correlation -/

section LemmaA3

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma A.3 (`lem:chernoff`, HuPi23.tex:1344-1350; Molloy 2019, Lemma 3(b))**:
if `{0, 1}`-valued random variables `(X_i)_{i ∈ s}` have negatively correlated complements
`E[∏_{i ∈ J} (1 - X_i)] ≤ ∏_{i ∈ J} E[1 - X_i]` for all `J ⊆ s`, then with
`μ = ∑ i ∈ s, E[X_i]`, for every `δ ∈ (0, 1)`,
`P(∑ i ∈ s, X_i ≤ (1 - δ) μ) ≤ exp (-δ ^ 2 * μ / 2)`. -/
theorem chernoff_lower_of_neg_corr_complement {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hnc : ∀ J ⊆ s, P[∏ i ∈ J, (1 - X i)] ≤ ∏ i ∈ J, P[1 - X i])
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, P[X i]) / 2) := by
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_zero_one (hX i hi) (h01 i hi)
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set u : ℝ := -Real.log (1 - δ)
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos h1d.le (by linarith))
  have hexp_neg_u : Real.exp (-u) = 1 - δ := by dsimp only [u]; rw [neg_neg, Real.exp_log h1d]
  have hmgf : mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u) ≤ Real.exp (-μ * (1 - Real.exp (-u))) := by
    have hY : ∀ i ∈ s, AEMeasurable (fun ω ↦ 1 - X i ω) P :=
      fun i hi ↦ aemeasurable_const.sub (hX i hi)
    have hY01 : ∀ i ∈ s, ∀ ω, (1 - X i ω) = 0 ∨ (1 - X i ω) = 1 := fun i hi ω ↦ by
      rcases h01 i hi ω with h0 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hexp_expand : ∀ ω, Real.exp (-u * ∑ i ∈ s, X i ω) =
        Real.exp (-u * (#s : ℝ)) *
          ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω := fun ω ↦ by
      have hsum_id : -u * ∑ i ∈ s, X i ω = -u * (#s : ℝ) + ∑ i ∈ s, u * (1 - X i ω) := by
        have h1 : ∑ i ∈ s, (1 - X i ω) = (#s : ℝ) - ∑ i ∈ s, X i ω := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← Finset.mul_sum, h1]; ring
      calc Real.exp (-u * ∑ i ∈ s, X i ω)
          = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, Real.exp (u * (1 - X i ω)) := by
            rw [hsum_id, Real.exp_add, Real.exp_sum]
        _ = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - X i ω)) := by
            congr 1; exact Finset.prod_congr rfl fun i hi ↦
              exp_mul_eq_one_add_of_zero_one (hY01 i hi ω) u
        _ = Real.exp (-u * (#s : ℝ)) *
              ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω := by
            congr 1; simpa [Finset.prod_apply] using
              prod_one_add_mul_eq_sum_powerset s (Real.exp u - 1) (fun i ↦ 1 - X i ω)
    have hint : ∀ S ∈ s.powerset,
        Integrable (fun ω ↦ (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω) P := fun S hS ↦
      (integrable_prod_of_zero_one (mem_powerset.mp hS) hY hY01).const_mul _
    have heu : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
    have h1sub : ∀ i ∈ s, P[1 - X i] = 1 - P[X i] := fun i hi ↦ by
      have hi_int := integrable_of_zero_one (hX i hi) (h01 i hi)
      rw [show (1 - X i : Ω → ℝ) = fun ω ↦ 1 - X i ω from rfl,
        integral_sub (integrable_const (1 : ℝ)) hi_int, integral_const, probReal_univ, one_smul]
    calc mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u)
        = Real.exp (-u * (#s : ℝ)) *
            ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * P[∏ i ∈ S, (1 - X i)] := by
          simp only [mgf, hexp_expand, integral_const_mul]
          congr 1; rw [integral_finset_sum_eq _ _ hint]
          exact Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _
      _ ≤ Real.exp (-u * (#s : ℝ)) *
            ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * ∏ i ∈ S, (1 - P[X i]) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_) (Real.exp_nonneg _)
          have hSs := mem_powerset.mp hS
          have hpeq : ∏ i ∈ S, P[1 - X i] = ∏ i ∈ S, (1 - P[X i]) :=
            Finset.prod_congr rfl fun i hi ↦ h1sub i (hSs hi)
          exact mul_le_mul_of_nonneg_left ((hnc S hSs).trans_eq hpeq) (pow_nonneg heu _)
      _ = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - P[X i])) := by
          rw [← prod_one_add_mul_eq_sum_powerset]
      _ = (∏ _i ∈ s, Real.exp (-u)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - P[X i])) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 2; ring
      _ = ∏ i ∈ s, (Real.exp (-u) * (1 + (Real.exp u - 1) * (1 - P[X i]))) :=
          Finset.prod_mul_distrib.symm
      _ = ∏ i ∈ s, (1 - (1 - Real.exp (-u)) * P[X i]) := Finset.prod_congr rfl fun i _ ↦ by
          have hinv : Real.exp (-u) * Real.exp u = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination (1 - P[X i]) * hinv
      _ ≤ ∏ i ∈ s, Real.exp (-(1 - Real.exp (-u)) * P[X i]) := by
          refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ by
            linarith [Real.add_one_le_exp (-(1 - Real.exp (-u)) * P[X i])]
          have hP0 := integral_nonneg_of_zero_one (hX i hi) (h01 i hi)
          have hP1 : P[X i] ≤ 1 := by
            calc P[X i] ≤ ∫ _ω, (1 : ℝ) ∂P :=
                  integral_mono (integrable_of_zero_one (hX i hi) (h01 i hi)) (integrable_const 1)
                    fun ω ↦ by rcases h01 i hi ω with h0 | h1 <;> linarith
              _ = 1 := by simp
          have he0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
          have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
          nlinarith
      _ = Real.exp (-μ * (1 - Real.exp (-u))) := by
          rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; ring
  have hben : P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} ≤ Real.exp (-μ * bennettRate (-δ)) := by
    calc P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ}
        ≤ Real.exp (-(-u) * ((1 - δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u) :=
          measure_le_le_exp_mul_mgf ((1 - δ) * μ) (neg_nonpos.mpr hu)
            (integrable_exp_mul_sum_of_zero_one hX h01 (-u))
      _ ≤ Real.exp (-(-u) * ((1 - δ) * μ)) * Real.exp (-μ * (1 - Real.exp (-u))) := by gcongr
      _ = Real.exp (-μ * bennettRate (-δ)) := by
          rw [← Real.exp_add]; congr 1; rw [hexp_neg_u, bennettRate_def (-δ)]
          have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
          dsimp only [u]; rw [harg]; ring
  refine hben.trans (Real.exp_le_exp.mpr ?_)
  have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ0.le hδ1) hμ
  linarith

end LemmaA3

/-! ### Upward Percolation on Rooted `Δ`-ary Trees and Lemma 3.9 -/

section UpwardPercolation

/-- Deterministic `s`-upward percolation on the full rooted `Δ`-ary tree of depth `f`, whose
leaves are indexed by root-to-leaf paths `Fin f → Fin Δ`: a leaf (`f = 0`) is active according
to `leaf Fin.elim0`, and an internal node is active iff at least `s` of its `Δ` children are
active (Section 3.2, HuPi23.tex:794-802). -/
def upwardActive (Δ s : ℕ) : (f : ℕ) → ((Fin f → Fin Δ) → Bool) → Bool
  | 0, leaf => leaf Fin.elim0
  | f + 1, leaf =>
      decide (s ≤ (Finset.univ.filter fun c : Fin Δ ↦
        upwardActive Δ s f (fun p ↦ leaf (Fin.cons c p))).card)

/-- Evaluation of `upwardActive` at depth `0`. -/
@[simp]
lemma upwardActive_zero (Δ s : ℕ) (leaf : (Fin 0 → Fin Δ) → Bool) :
    upwardActive Δ s 0 leaf = leaf Fin.elim0 := by
  rfl

/-- Evaluation of `upwardActive` at depth `f + 1`. -/
@[simp]
lemma upwardActive_succ (Δ s f : ℕ) (leaf : (Fin (f + 1) → Fin Δ) → Bool) :
    upwardActive Δ s (f + 1) leaf =
      decide (s ≤ (Finset.univ.filter fun c : Fin Δ ↦
        upwardActive Δ s f (fun p ↦ leaf (Fin.cons c p))).card) := by
  rfl

private lemma upwardActive_cast (Δ s : ℕ) {n m : ℕ} (h : n = m)
    (leaf : (Fin m → Fin Δ) → Bool) :
    upwardActive Δ s m leaf = upwardActive Δ s n (fun p ↦ leaf (p ∘ Fin.cast h.symm)) := by
  subst h; rfl

/-- Two-stage decomposition of `s`-upward percolation on a depth-`(i + j)` tree into depth-`i`
percolation applied to the root activations of the `Δ^i` depth-`j` subtrees. -/
theorem upwardActive_add (Δ s i j : ℕ) (leaf : (Fin (i + j) → Fin Δ) → Bool) :
    upwardActive Δ s (i + j) leaf =
      upwardActive Δ s i (fun u ↦ upwardActive Δ s j (fun v ↦ leaf (Fin.append u v))) := by
  induction i with
  | zero =>
    rw [upwardActive_zero, upwardActive_cast Δ s (Nat.zero_add j).symm leaf]
    congr 1; funext v; congr 1; funext k
    simp [Fin.append, Fin.addCases]
  | succ i ih =>
    have hstep : i + 1 + j = (i + j) + 1 := by omega
    rw [upwardActive_cast Δ s hstep.symm leaf, upwardActive_succ, upwardActive_succ]
    congr 1
    refine congrArg (s ≤ ·) (congrArg Finset.card (Finset.filter_congr fun c _ ↦ ?_))
    rw [ih]
    refine eq_iff_iff.mp (congrArg (· = true) ?_)
    congr 1; funext u; congr 1; funext v; congr 1; funext k
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [Function.comp_apply, Fin.cast_mk, Fin.cons, Fin.append, Fin.addCases,
        Nat.zero_lt_succ, ↓reduceDIte]
      change c = Fin.cases c u 0
      simp
    | succ kv' =>
      by_cases hk : kv' < i
      · have h1 : kv' + 1 < i + 1 := by omega
        simp [Fin.cons, Fin.append, Fin.addCases, hk, h1]
      · have h1 : ¬ kv' + 1 < i + 1 := by omega
        have hsub : kv' + 1 - (i + 1) = kv' - i := by omega
        simp [Fin.cons, Fin.append, Fin.addCases, hk, h1, hsub]

/-- If the root of a depth-`i` `Δ`-ary tree is activated under `s`-upward percolation, then at
least `s ^ i` leaves are activated. -/
theorem card_activated_ge_pow_of_upwardActive (Δ s i : ℕ) (leaf : (Fin i → Fin Δ) → Bool)
    (hact : upwardActive Δ s i leaf = true) :
    s ^ i ≤ (Finset.univ.filter fun u : Fin i → Fin Δ ↦ leaf u = true).card := by
  induction i with
  | zero =>
    rw [pow_zero, Finset.one_le_card]
    exact ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, by simpa [upwardActive_zero] using hact⟩⟩
  | succ i ih =>
    rw [upwardActive_succ, decide_eq_true_eq] at hact
    let C : Finset (Fin Δ) :=
      Finset.univ.filter fun c : Fin Δ ↦ upwardActive Δ s i (fun p ↦ leaf (Fin.cons c p)) = true
    have hC : s ≤ C.card := by simpa [C] using hact
    let S : Fin Δ → Finset (Fin (i + 1) → Fin Δ) := fun c ↦
      (Finset.univ.filter fun p : Fin i → Fin Δ ↦ leaf (Fin.cons c p) = true).image (Fin.cons c)
    have hdisj : (C : Set (Fin Δ)).PairwiseDisjoint S := fun c₁ _ c₂ _ hne ↦ by
      change Disjoint (S c₁) (S c₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨p₁, _, rfl⟩ := mem_image.mp hu₁
      obtain ⟨p₂, _, heq⟩ := mem_image.mp hu₂
      have h0 := congrFun heq 0; simp only [Fin.cons_zero] at h0; exact hne h0.symm
    have hsub : C.biUnion S ⊆ Finset.univ.filter (fun u : Fin (i + 1) → Fin Δ ↦ leaf u = true) := by
      intro u hu
      obtain ⟨c, _, huS⟩ := mem_biUnion.mp hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp huS
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    have hcard_S : ∀ c ∈ C, s ^ i ≤ (S c).card := fun c hc ↦ by
      have hinj : Function.Injective (Fin.cons (α := fun _ : Fin (i + 1) ↦ Fin Δ) c) :=
        fun p₁ p₂ heq ↦ funext fun k ↦ by
          have hk := congrFun heq k.succ
          simpa only [Fin.cons_succ] using hk
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hinj]
      exact ih _ (mem_filter.mp hc).2
    calc s ^ (i + 1) = s * s ^ i := by rw [pow_succ']
      _ ≤ C.card * s ^ i := Nat.mul_le_mul_right _ hC
      _ = ∑ _c ∈ C, s ^ i := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ C, (S c).card := Finset.sum_le_sum hcard_S
      _ = (C.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.filter fun u : Fin (i + 1) → Fin Δ ↦ leaf u = true).card :=
        Finset.card_le_card hsub

private lemma three_le_s_of_log {Δ s : ℕ} (hΔ : 2 ≤ Δ)
    (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ)) : 3 ≤ s := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
      have h1 : (Real.exp (2 / 3 : ℝ)) ^ (3 : ℕ) = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h2 : Real.exp (2 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by
        have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ (2 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (n := 2) (by norm_num)
        linarith [show (2.7182818286 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (3 : ℕ) by norm_num]
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 3]
    rw [← Real.log_exp (2 / 3 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hlogΔ : Real.log 2 ≤ Real.log (Δ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hΔ)
  have hs2 : 2 < s := by exact_mod_cast (by linarith : (2 : ℝ) < (s : ℝ))
  omega

private lemma aemeasurable_upwardActive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Δ s : ℕ) : ∀ (f : ℕ) (leaf : (Fin f → Fin Δ) → Ω → ℝ),
    (∀ u, AEMeasurable (leaf u) P) →
    AEMeasurable (fun ω ↦ if upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) then (1 : ℝ) else 0)
      P := by
  intro f
  induction f with
  | zero =>
    intro leaf hleaf
    have heq : (fun ω ↦ if upwardActive Δ s 0 (fun u ↦ decide (leaf u ω = 1)) then (1 : ℝ) else 0) =
        (fun y : ℝ ↦ if y = 1 then (1 : ℝ) else 0) ∘ leaf Fin.elim0 := by
      ext ω; simp [upwardActive_zero]
    rw [heq]
    exact (Measurable.ite (measurableSet_singleton 1) measurable_const
      measurable_const).comp_aemeasurable (hleaf Fin.elim0)
  | succ f ih =>
    intro leaf hleaf
    let g : Fin Δ → Ω → ℝ := fun c ω ↦
      if upwardActive Δ s f (fun p ↦ decide (leaf (Fin.cons c p) ω = 1)) then (1 : ℝ) else 0
    have hsum : AEMeasurable (fun ω ↦ ∑ c : Fin Δ, g c ω) P :=
      aemeasurable_sum_of_mem fun c _ ↦ ih (fun p ↦ leaf (Fin.cons c p)) (fun p ↦ hleaf _)
    have heq : (fun ω ↦ if upwardActive Δ s (f + 1) (fun u ↦ decide (leaf u ω = 1))
          then (1 : ℝ) else 0) =
        (fun y : ℝ ↦ if (s : ℝ) ≤ y then (1 : ℝ) else 0) ∘ (fun ω ↦ ∑ c : Fin Δ, g c ω) := by
      ext ω
      simp only [Function.comp_apply, upwardActive_succ, decide_eq_true_eq]
      have hcard_eq : ∑ c : Fin Δ, g c ω =
          ((Finset.univ.filter fun c : Fin Δ ↦
            upwardActive Δ s f (fun p ↦ decide (leaf (Fin.cons c p) ω = 1))).card : ℝ) := by
        dsimp only [g]; rw [Finset.sum_boole]
      rw [hcard_eq]; norm_cast
    rw [heq]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      hsum

private lemma percolation_step_ineq {Δ s f : ℕ} (hΔ : 2 ≤ Δ) (hf : 2 ≤ f)
    (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ)) :
    7 * (Real.exp (-((s : ℝ) ^ ((f - (f + 1) / 2 + 1) / 2))) * ((Δ : ℝ) ^ ((f + 1) / 2))) ≤
      (s : ℝ) ^ ((f + 1) / 2) := by
  set i : ℕ := (f + 1) / 2
  set m : ℕ := (f - i + 1) / 2
  have hs3 : 3 ≤ s := three_le_s_of_log hΔ hslog
  have hs_real : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
  have hΔ_pow : (Δ : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log (Δ : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hΔ_pos, Real.rpow_natCast]
  by_cases hf5 : f ≤ 5
  · have hm1 : m = 1 := by omega
    rw [hm1, pow_one, hΔ_pow, ← Real.exp_add]
    have h3i : (3 : ℝ) ^ i ≤ (s : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hs_real i
    rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with hi | hi | hi
    · rw [hi] at h3i ⊢; simp only [Nat.cast_one, one_mul, pow_one]
      have hexp_le : Real.exp (-(s : ℝ) + Real.log (Δ : ℝ)) ≤ Real.exp (-2 * Real.log 2) :=
        Real.exp_le_exp.mpr <| by
          linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (Δ : ℝ) by exact_mod_cast hΔ)]
      have hval : Real.exp (-2 * Real.log 2) = 1 / 4 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
      linarith
    · rw [hi] at h3i ⊢
      have hexp_le : Real.exp (-(s : ℝ) + (2 : ℝ) * Real.log (Δ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      push_cast; linarith [show (3 : ℝ) ^ (2 : ℕ) = 9 by norm_num]
    · rw [hi] at h3i ⊢
      have hexp_le : Real.exp (-(s : ℝ) + (3 : ℝ) * Real.log (Δ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      push_cast; linarith [show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num]
  · have hm2 : 2 ≤ m := by omega
    have hi3 : 3 ≤ i := by omega
    have hi_le_pow : i ≤ 3 ^ m := by
      have hlin : i ≤ 2 * m + 1 := by omega
      have hpow : ∀ n : ℕ, 2 ≤ n → 2 * n + 1 ≤ 3 ^ n := fun n hn ↦ by
        induction n with
        | zero => omega
        | succ k ih =>
          by_cases hk : 2 ≤ k
          · have h1 := ih hk
            have h2 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
            omega
          · have hk1 : k = 1 := by omega
            subst hk1
            norm_num
      exact hlin.trans (hpow m hm2)
    have hsm_ge : (i : ℝ) * Real.log (Δ : ℝ) ≤ (s : ℝ) ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have h3m1 : (3 : ℝ) ^ (m - 1) * (s : ℝ) ≤ (s : ℝ) ^ m := by
        conv_rhs => rw [hm_eq, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs_real _) (by positivity)
      have h3m_eq : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 1) * 3 := by conv_lhs => rw [hm_eq, pow_succ]
      have hi_real : (i : ℝ) ≤ (3 : ℝ) ^ m := by exact_mod_cast hi_le_pow
      calc (i : ℝ) * Real.log (Δ : ℝ) ≤ (3 : ℝ) ^ m * Real.log (Δ : ℝ) :=
            mul_le_mul_of_nonneg_right hi_real hlogΔ_nn
        _ = (3 : ℝ) ^ (m - 1) * (3 * Real.log (Δ : ℝ)) := by rw [h3m_eq]; ring
        _ ≤ (3 : ℝ) ^ (m - 1) * (s : ℝ) := mul_le_mul_of_nonneg_left hslog (by positivity)
        _ ≤ (s : ℝ) ^ m := h3m1
    have hexp_le_one : Real.exp (-((s : ℝ) ^ m)) * ((Δ : ℝ) ^ i) ≤ 1 := by
      rw [hΔ_pow, ← Real.exp_add, Real.exp_le_one_iff]; linarith
    have hsi : (7 : ℝ) ≤ (s : ℝ) ^ i := by
      have h1 : (3 : ℝ) ^ (3 : ℕ) ≤ (s : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hs_real 3
      have h2 : (s : ℝ) ^ (3 : ℕ) ≤ (s : ℝ) ^ i := pow_le_pow_right₀ (by linarith) hi3
      linarith [show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num]
    linarith

private lemma percolation_two_thirds_step_ineq {Δ s f : ℕ} (hΔ : 2 ≤ Δ) (hf : 9 ≤ f)
    (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ)) (hs4 : 4 ≤ s) :
    7 * (Real.exp (-((s : ℝ) ^ ((f - (2 * f + 2) / 3 + 1) / 2))) *
        ((Δ : ℝ) ^ ((2 * f + 2) / 3))) ≤
      (s : ℝ) ^ ((2 * f + 2) / 3) := by
  set i : ℕ := (2 * f + 2) / 3
  set m : ℕ := (f - i + 1) / 2
  have hm2 : 2 ≤ m := by omega
  have hi6 : 6 ≤ i := by omega
  have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
  have hi_le_pow : i ≤ 3 * 4 ^ (m - 1) := by
    have hlin : i ≤ 4 * m + 2 := by omega
    have hpow : ∀ n : ℕ, 2 ≤ n → 4 * n + 2 ≤ 3 * 4 ^ (n - 1) := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : 2 ≤ k
        · have h1 := ih hk
          have hk1 : k = (k - 1) + 1 := by omega
          have h2 : 4 ^ k = 4 * 4 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
          simp only [Nat.add_sub_cancel] at h1 ⊢; omega
        · have hk1 : k = 1 := by omega
          subst hk1
          norm_num
    exact hlin.trans (hpow m hm2)
  have hsm_ge : (i : ℝ) * Real.log (Δ : ℝ) ≤ (s : ℝ) ^ m := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have h4m1 : (4 : ℝ) ^ (m - 1) * (s : ℝ) ≤ (s : ℝ) ^ m := by
      conv_rhs => rw [hm_eq, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs_real _) (by positivity)
    have hi_real : (i : ℝ) ≤ 3 * (4 : ℝ) ^ (m - 1) := by exact_mod_cast hi_le_pow
    calc (i : ℝ) * Real.log (Δ : ℝ) ≤ (3 * (4 : ℝ) ^ (m - 1)) * Real.log (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right hi_real hlogΔ_nn
      _ = (4 : ℝ) ^ (m - 1) * (3 * Real.log (Δ : ℝ)) := by ring
      _ ≤ (4 : ℝ) ^ (m - 1) * (s : ℝ) := mul_le_mul_of_nonneg_left hslog (by positivity)
      _ ≤ (s : ℝ) ^ m := h4m1
  have hΔ_pow : (Δ : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log (Δ : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hΔ_pos, Real.rpow_natCast]
  have hexp_le_one : Real.exp (-((s : ℝ) ^ m)) * ((Δ : ℝ) ^ i) ≤ 1 := by
    rw [hΔ_pow, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hsi : (7 : ℝ) ≤ (s : ℝ) ^ i := by
    have h1 : (4 : ℝ) ^ (6 : ℕ) ≤ (s : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hs_real 6
    have h2 : (s : ℝ) ^ (6 : ℕ) ≤ (s : ℝ) ^ i := pow_le_pow_right₀ (by linarith) hi6
    linarith [show (4 : ℝ) ^ (6 : ℕ) = 4096 by norm_num]
  linarith

/-- **Lemma 3.9 (multi-tree Bernoulli-domination form, `lem:percolation`, HuPi23.tex:811-847)**:
for a family of disjoint depth-`f` `Δ`-ary trees whose leaf activations are `Ber(p)`-dominated,
assuming `0 < p < 1`, `2 ≤ Δ`, `1 ≤ f`, `7 * p * Δ ≤ s`, and `3 * ln Δ ≤ s`, the root activation
indicators are `Ber(exp (-s ^ ⌈f / 2⌉))`-dominated. -/
theorem percolation_bernoulliDominated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ s : ℕ} {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) (hΔ : 2 ≤ Δ)
    (hsp : 7 * p * (Δ : ℝ) ≤ (s : ℝ)) (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ)) :
    ∀ (f : ℕ), 1 ≤ f →
      ∀ {ι : Type*} (leaf : ι → (Fin f → Fin Δ) → Ω → ℝ),
        (∀ j u, AEMeasurable (leaf j u) P) →
        (∀ j u ω, leaf j u ω = 0 ∨ leaf j u ω = 1) →
        IsBernoulliDominated P (fun a : ι × (Fin f → Fin Δ) ↦ leaf a.1 a.2) p →
        IsBernoulliDominated P
          (fun j ω ↦ if upwardActive Δ s f (fun u ↦ decide (leaf j u ω = 1))
            then (1 : ℝ) else 0)
          (Real.exp (-((s : ℝ) ^ ((f + 1) / 2)))) := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro hf ι leaf hleaf_m hleaf01 hdom
    classical
    by_cases hf1 : f = 1
    · subst hf1
      let Q : ι → Finset (ι × (Fin 1 → Fin Δ)) :=
        fun j ↦ Finset.univ.image (fun u : Fin 1 → Fin Δ ↦ (j, u))
      have hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (Q j₁) (Q j₂)) := fun j₁ j₂ hne ↦ by
        change Disjoint (Q j₁) (Q j₂)
        rw [Finset.disjoint_left]; intro a ha₁ ha₂
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp ha₁; obtain ⟨u₂, _, heq⟩ := mem_image.mp ha₂
        exact hne (congrArg Prod.fst heq).symm
      have hcard : ∀ j : ι, (Q j).card = Δ := fun j ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
      have hren := hdom.renorm_exp_of_seven_mul hp0.le hdisj hcard
        (fun j a ha ↦ by obtain ⟨u, _, rfl⟩ := mem_image.mp ha; exact hleaf_m j u)
        (fun j a ha ↦ by obtain ⟨u, _, rfl⟩ := mem_image.mp ha; exact hleaf01 j u)
        (σ := (s : ℝ)) (by linarith)
      have heq_fn :
          (fun j ω ↦ if upwardActive Δ s 1 (fun u ↦ decide (leaf j u ω = 1)) then (1 : ℝ) else 0) =
            (fun j ω ↦ if (s : ℝ) ≤ ∑ a ∈ Q j, leaf a.1 a.2 ω then (1 : ℝ) else 0) := by
        funext j ω
        have hsum_eq : ∑ a ∈ Q j, leaf a.1 a.2 ω =
            ((Finset.univ.filter fun c : Fin Δ ↦
              upwardActive Δ s 0 (fun p ↦ decide (leaf j (Fin.cons c p) ω = 1))).card : ℝ) := by
          dsimp only [Q]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
          let e : Fin Δ ≃ (Fin 1 → Fin Δ) :=
            { toFun := fun c ↦ Fin.cons c Fin.elim0, invFun := fun u ↦ u 0
              left_inv := fun _ ↦ rfl, right_inv := fun u ↦ funext fun k ↦ by fin_cases k; rfl }
          rw [← Equiv.sum_comp e (fun u ↦ leaf j u ω)]
          have hterm : ∀ c : Fin Δ, leaf j (e c) ω =
              if upwardActive Δ s 0 (fun p ↦ decide (leaf j (Fin.cons c p) ω = 1))
                then (1 : ℝ) else 0 := fun c ↦ by
            have hec : e c = Fin.cons c Fin.elim0 := rfl
            rw [hec, upwardActive_zero]
            rcases hleaf01 j (Fin.cons c Fin.elim0) ω with h | h <;> simp [h]
          simp_rw [hterm]; rw [Finset.sum_boole]
        rw [hsum_eq, upwardActive_succ]
        simp only [decide_eq_true_eq, Nat.cast_le]
      rw [heq_fn]; simpa using hren
    · have hf2 : 2 ≤ f := by omega
      set i : ℕ := (f + 1) / 2
      set d : ℕ := f - i
      have hd1 : 1 ≤ d := by omega
      have hdf : d < f := by omega
      have hfid : f = i + d := by omega
      let leafSub : (ι × (Fin i → Fin Δ)) → (Fin d → Fin Δ) → Ω → ℝ :=
        fun ju v ω ↦ leaf ju.1 (Fin.append ju.2 v ∘ Fin.cast hfid) ω
      have hinj_pair :
          Function.Injective (fun a : (ι × (Fin i → Fin Δ)) × (Fin d → Fin Δ) ↦
            (a.1.1, Fin.append a.1.2 a.2 ∘ Fin.cast hfid)) := by
        intro ⟨⟨j₁, u₁⟩, v₁⟩ ⟨⟨j₂, u₂⟩, v₂⟩ heq
        have hj : j₁ = j₂ := congrArg Prod.fst heq
        have hp : Fin.append u₁ v₁ ∘ Fin.cast hfid = Fin.append u₂ v₂ ∘ Fin.cast hfid :=
          congrArg Prod.snd heq
        have happ : Fin.append u₁ v₁ = Fin.append u₂ v₂ :=
          funext fun k ↦ by simpa using congrFun hp (Fin.cast hfid.symm k)
        have hu : u₁ = u₂ :=
          funext fun k ↦ by simpa [Fin.append_left] using congrFun happ (Fin.castAdd d k)
        have hv : v₁ = v₂ :=
          funext fun k ↦ by simpa [Fin.append_right] using congrFun happ (Fin.natAdd i k)
        subst hj hu hv; rfl
      have hdomSub : IsBernoulliDominated P
          (fun a : (ι × (Fin i → Fin Δ)) × (Fin d → Fin Δ) ↦ leafSub a.1 a.2) p :=
        hdom.comp_injective hinj_pair
      let Y : ι × (Fin i → Fin Δ) → Ω → ℝ := fun ju ω ↦
        if upwardActive Δ s d (fun v ↦ decide (leafSub ju v ω = 1)) then (1 : ℝ) else 0
      have hYdom : IsBernoulliDominated P Y (Real.exp (-((s : ℝ) ^ ((d + 1) / 2)))) :=
        ih d hdf hd1 leafSub (fun ju v ↦ hleaf_m ju.1 _) (fun ju v ω ↦ hleaf01 ju.1 _ ω) hdomSub
      let Q : ι → Finset (ι × (Fin i → Fin Δ)) :=
        fun j ↦ Finset.univ.image (fun u : Fin i → Fin Δ ↦ (j, u))
      have hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (Q j₁) (Q j₂)) := fun j₁ j₂ hne ↦ by
        change Disjoint (Q j₁) (Q j₂)
        rw [Finset.disjoint_left]; intro a ha₁ ha₂
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp ha₁; obtain ⟨u₂, _, heq⟩ := mem_image.mp ha₂
        exact hne (congrArg Prod.fst heq).symm
      have hcard : ∀ j : ι, (Q j).card = Δ ^ i := fun j ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hYm : ∀ j, ∀ a ∈ Q j, AEMeasurable (Y a) P := fun j a _ ↦
        aemeasurable_upwardActive Δ s d (leafSub a) (fun v ↦ hleaf_m a.1 _)
      have hY01 : ∀ j, ∀ a ∈ Q j, ∀ ω, Y a ω = 0 ∨ Y a ω = 1 := fun j a _ ω ↦ by
        dsimp only [Y]; split_ifs <;> simp
      have hstep_ineq : 7 * (Real.exp (-((s : ℝ) ^ ((d + 1) / 2))) * ((Δ ^ i : ℕ) : ℝ)) ≤
          (s : ℝ) ^ i := by push_cast; exact percolation_step_ineq hΔ hf2 hslog
      have hren := hYdom.renorm_exp_of_seven_mul (Real.exp_pos _).le hdisj hcard hYm hY01
        hstep_ineq
      rw [isBernoulliDominated_iff]
      intro J
      let R : ι → Ω → ℝ := fun j ω ↦
        if upwardActive Δ s f (fun u ↦ decide (leaf j u ω = 1)) then (1 : ℝ) else 0
      let R' : ι → Ω → ℝ := fun j ω ↦ if (s : ℝ) ^ i ≤ ∑ a ∈ Q j, Y a ω then (1 : ℝ) else 0
      have hR_le : ∀ j ω, R j ω ≤ R' j ω := fun j ω ↦ by
        dsimp only [R, R']; split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rw [upwardActive_cast Δ s hfid.symm (fun u ↦ decide (leaf j u ω = 1)),
            upwardActive_add] at h1
          have hcnt := card_activated_ge_pow_of_upwardActive Δ s i _ h1
          have hsum_eq : ∑ a ∈ Q j, Y a ω =
              ((Finset.univ.filter fun u : Fin i → Fin Δ ↦
                upwardActive Δ s d (fun v ↦ decide (leafSub (j, u) v ω = 1)) = true).card : ℝ) := by
            dsimp only [Q, Y]
            rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), Finset.sum_boole]
          rw [hsum_eq]; exact_mod_cast hcnt
        · exact zero_le_one
        · exact le_rfl
      have hRm : ∀ j ∈ J, AEMeasurable (R j) P := fun j _ ↦
        aemeasurable_upwardActive Δ s f (leaf j) (hleaf_m j)
      have hR01 : ∀ j ∈ J, ∀ ω, R j ω = 0 ∨ R j ω = 1 := fun j _ ω ↦ by
        dsimp only [R]; split_ifs <;> simp
      have hR'm : ∀ j ∈ J, AEMeasurable (R' j) P := fun j _ ↦
        aemeasurable_indicator_ge_sum ((s : ℝ) ^ i) (hYm j)
      have hR'01 : ∀ j ∈ J, ∀ ω, R' j ω = 0 ∨ R' j ω = 1 := fun j _ ω ↦ by
        dsimp only [R']; split_ifs <;> simp
      have hprod_le : ∀ ω, (∏ j ∈ J, R j) ω ≤ (∏ j ∈ J, R' j) ω := fun ω ↦ by
        simp only [Finset.prod_apply]
        exact Finset.prod_le_prod₀ (fun j hj ↦ by rcases hR01 j hj ω with h0 | h1 <;> linarith)
          fun j _ ↦ hR_le j ω
      exact (integral_mono (integrable_prod_of_zero_one Subset.rfl hRm hR01)
        (integrable_prod_of_zero_one Subset.rfl hR'm hR'01) hprod_le).trans
        ((isBernoulliDominated_iff.mp hren) J)

/-- **Lemma 3.9 (single-tree form, `lem:percolation`, HuPi23.tex:811-819)**:
for a single depth-`f` `Δ`-ary tree with `Ber(p)`-dominated leaf activations (`0 < p < 1`,
`2 ≤ Δ`, `1 ≤ f`, `7 * p * Δ ≤ s`, `3 * ln Δ ≤ s`),
`P(root is activated) ≤ exp (-s ^ ⌈f / 2⌉)`. -/
theorem percolation_root_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ s f : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hΔ : 2 ≤ Δ)
    (hf : 1 ≤ f) (hsp : 7 * p * (Δ : ℝ) ≤ (s : ℝ)) (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ))
    (leaf : (Fin f → Fin Δ) → Ω → ℝ) (hleaf_m : ∀ u, AEMeasurable (leaf u) P)
    (hleaf01 : ∀ u ω, leaf u ω = 0 ∨ leaf u ω = 1) (hdom : IsBernoulliDominated P leaf p) :
    P.real {ω | upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) = true} ≤
      Real.exp (-((s : ℝ) ^ ((f + 1) / 2))) := by
  have hdom_unit : IsBernoulliDominated P (fun a : Unit × (Fin f → Fin Δ) ↦ leaf a.2) p :=
    hdom.comp_injective fun ⟨⟨⟩, u₁⟩ ⟨⟨⟩, u₂⟩ h ↦ congrArg ((), ·) h
  have hperc := percolation_bernoulliDominated hp0 hp1 hΔ hsp hslog f hf
    (fun _ : Unit ↦ leaf) (fun _ u ↦ hleaf_m u) (fun _ u ω ↦ hleaf01 u ω) hdom_unit
  have h1 := (isBernoulliDominated_iff.mp hperc) {()}
  simp only [prod_singleton, card_singleton, pow_one] at h1
  let R : Ω → ℝ := fun ω ↦
    if upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) then (1 : ℝ) else 0
  have hRm : AEMeasurable R P := aemeasurable_upwardActive Δ s f leaf hleaf_m
  have hR01 : ∀ ω, R ω = 0 ∨ R ω = 1 := fun ω ↦ by dsimp only [R]; split_ifs <;> simp
  have hset : {ω | R ω = 1} = {ω | upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) = true} := by
    ext ω; dsimp only [R]; simp
  rw [← hset, ← integral_eq_measureReal_eq_one hRm hR01]
  exact h1

/-- **Boosted `⌈2f/3⌉` percolation corollary (HuPi23.tex:815 footnote & Theorem 2.8)**:
when `9 ≤ f` and `4 ≤ s` (in addition to `0 < p < 1`, `2 ≤ Δ`, `7 * p * Δ ≤ s`,
`3 * ln Δ ≤ s`), one additional renormalization step at depth `⌈2f / 3⌉` boosts the root
activation tail bound to `exp (-s ^ ⌈2f / 3⌉)`. -/
theorem percolation_root_bound_two_thirds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ s f : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hΔ : 2 ≤ Δ)
    (hf : 9 ≤ f) (hsp : 7 * p * (Δ : ℝ) ≤ (s : ℝ)) (hslog : 3 * Real.log (Δ : ℝ) ≤ (s : ℝ))
    (hs4 : 4 ≤ s) (leaf : (Fin f → Fin Δ) → Ω → ℝ) (hleaf_m : ∀ u, AEMeasurable (leaf u) P)
    (hleaf01 : ∀ u ω, leaf u ω = 0 ∨ leaf u ω = 1) (hdom : IsBernoulliDominated P leaf p) :
    P.real {ω | upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) = true} ≤
      Real.exp (-((s : ℝ) ^ ((2 * f + 2) / 3))) := by
  classical
  set i : ℕ := (2 * f + 2) / 3
  set d : ℕ := f - i
  have hd1 : 1 ≤ d := by omega
  have hfid : f = i + d := by omega
  let leafSub : (Fin i → Fin Δ) → (Fin d → Fin Δ) → Ω → ℝ :=
    fun u v ω ↦ leaf (Fin.append u v ∘ Fin.cast hfid) ω
  have hinj :
      Function.Injective (fun a : (Fin i → Fin Δ) × (Fin d → Fin Δ) ↦
        Fin.append a.1 a.2 ∘ Fin.cast hfid) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have happ : Fin.append u₁ v₁ = Fin.append u₂ v₂ :=
      funext fun k ↦ by simpa using congrFun heq (Fin.cast hfid.symm k)
    have hu : u₁ = u₂ :=
      funext fun k ↦ by simpa [Fin.append_left] using congrFun happ (Fin.castAdd d k)
    have hv : v₁ = v₂ :=
      funext fun k ↦ by simpa [Fin.append_right] using congrFun happ (Fin.natAdd i k)
    subst hu hv; rfl
  let Y : (Fin i → Fin Δ) → Ω → ℝ :=
    fun u ω ↦ if upwardActive Δ s d (fun v ↦ decide (leafSub u v ω = 1)) then (1 : ℝ) else 0
  have hYdom : IsBernoulliDominated P Y (Real.exp (-((s : ℝ) ^ ((d + 1) / 2)))) :=
    percolation_bernoulliDominated hp0 hp1 hΔ hsp hslog d hd1 leafSub
      (fun u v ↦ hleaf_m _) (fun u v ω ↦ hleaf01 _ ω) (hdom.comp_injective hinj)
  have hYm : ∀ u ∈ (Finset.univ : Finset (Fin i → Fin Δ)), AEMeasurable (Y u) P :=
    fun u _ ↦ aemeasurable_upwardActive Δ s d (leafSub u) (fun v ↦ hleaf_m _)
  have hY01 : ∀ u ∈ (Finset.univ : Finset (Fin i → Fin Δ)), ∀ ω, Y u ω = 0 ∨ Y u ω = 1 :=
    fun u _ ω ↦ by dsimp only [Y]; split_ifs <;> simp
  have hcard : ((Finset.univ : Finset (Fin i → Fin Δ)).card : ℝ) = (Δ : ℝ) ^ i := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hstep : 7 * (Real.exp (-((s : ℝ) ^ ((d + 1) / 2))) *
      ((Finset.univ : Finset (Fin i → Fin Δ)).card : ℝ)) ≤ (s : ℝ) ^ i := by
    rw [hcard]; exact percolation_two_thirds_step_ineq hΔ hf hslog hs4
  have hsub :
      {ω | upwardActive Δ s f (fun u ↦ decide (leaf u ω = 1)) = true} ⊆
        {ω | (s : ℝ) ^ i ≤ ∑ u : Fin i → Fin Δ, Y u ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [upwardActive_cast Δ s hfid.symm (fun u ↦ decide (leaf u ω = 1)), upwardActive_add] at hω
    have hcnt := card_activated_ge_pow_of_upwardActive Δ s i _ hω
    have hsum_eq : ∑ u : Fin i → Fin Δ, Y u ω =
        ((Finset.univ.filter fun u : Fin i → Fin Δ ↦
          upwardActive Δ s d (fun v ↦ decide (leafSub u v ω = 1)) = true).card : ℝ) := by
      dsimp only [Y]; rw [Finset.sum_boole]
    rw [hsum_eq]; exact_mod_cast hcnt
  exact (measureReal_mono hsub).trans
    (hYdom.chernoff_upper_exp_of_seven_mul (Real.exp_pos _).le hYm hY01 hstep)

end UpwardPercolation

end Papers.arxiv_2303_15367
