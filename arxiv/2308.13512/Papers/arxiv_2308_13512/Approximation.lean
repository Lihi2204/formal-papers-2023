module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kanas, Krzysztof Rzadca, "A
   Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items",
   arXiv:2308.13512, https://arxiv.org/abs/2308.13512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2308_13512.Defs
public import Papers.arxiv_2308_13512.GammaInequality
public import Papers.arxiv_2308_13512.StochasticOrder

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Cdf

/-!
# Approximation Ratio and Parameter Optimization of RPAP

This module formalizes Section 6 of Tomasz Kanas and Krzysztof Rzadca,
*A Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items*
(`arXiv:2308.13512`):

* Section 6.1:
  - `discount`, `expectation_le_of_overflowProb_le`, `lem_upper_mean` (Lemma `upper_mean`, L525):
    every viable bin satisfies `E(B) ≤ (1 + α) / (1 - α)`.
  - `avg_load_gt_half_of_pairwise`, `lem_greedy` (Lemma `lem_greedy`, L584):
    Any-Fit packings into `m ≥ 2` bins have average weight `> 1 / 2`.
  - `lem_confident_mean` (L603), `lem_minor_mean` (L612), `lem_standard_mean` (L621):
    lower bounds on average expected load in multi-bin subgroups.
  - `cor_mu_min` (Corollary `cor:mu_min`, L640): uniform lower bound `μ_min`.
  - `approx_ratio_of_subgroups`, `th_approx_ratio` (Theorem `th:approx-ratio`, L662):
    `M ≤ C * OPT + k_max - k_min + 3`.
* Section 6.2:
  - Optimal parameter choices `optimalPMax` (Eq. 2), `mu0_ge_iff_sMin_le` (Eq. 3),
    `tendsto_mu0Fn_one`, `approxConst_eq_optimal` (Eq. 4), `optimalApproxConst_sMax_one` (Eq. 5),
    and small-`α` asymptotics `optimalApproxConst_isBigO` and `optimalApproxConst_general_isBigO`.
-/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology NNReal

public section

namespace Papers.arxiv_2308_13512

/-! ### Section 6.1: Upper bound on expected load of any viable bin (`upper_mean`, L525) -/

/-- The discount function `C(μ) = ∫_{x ≤ 1} (1 - x) dμ(x)` introduced in Section 6.1
(`main.tex:515`). -/
noncomputable def discount (μ : Measure ℝ) : ℝ :=
  ∫ x, (if x ≤ 1 then 1 - x else 0) ∂μ

/-- Potential `Φ(μ) = μ((1, ∞)) - C(μ)` used in the inductive proof of Lemma `upper_mean`. -/
private noncomputable def potential (μ : Measure ℝ) : ℝ :=
  μ.real (Ioi 1) - discount μ

/-- Pointwise potential integrand `φ(y) = y - 1` for `y ≤ 1` and `φ(y) = 1` for `y > 1`. -/
private noncomputable def phiPot (y : ℝ) : ℝ :=
  if y ≤ 1 then y - 1 else 1

private theorem measurable_phiPot : Measurable phiPot :=
  Measurable.ite measurableSet_Iic (measurable_id.sub measurable_const) measurable_const

private theorem integrable_phiPot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, 0 ≤ x) :
    Integrable phiPot μ := by
  refine Integrable.of_bound measurable_phiPot.aestronglyMeasurable 1 ?_
  filter_upwards [h0] with x hx
  unfold phiPot
  split_ifs with h1
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · norm_num

private theorem integrable_discount_integrand (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, 0 ≤ x) :
    Integrable (fun x : ℝ ↦ if x ≤ 1 then 1 - x else 0) μ := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ 1 then 1 - x else 0) :=
    Measurable.ite measurableSet_Iic (measurable_const.sub measurable_id) measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [h0] with x hx
  split_ifs with h1
  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · norm_num

/-- Nonnegativity of the discount function for nonnegative distributions. -/
theorem discount_nonneg {μ : Measure ℝ} (h0 : ∀ᵐ x ∂μ, 0 ≤ x) :
    0 ≤ discount μ := by
  rw [discount]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h0] with x hx
  simp only [Pi.zero_apply]
  split_ifs with h1
  · linarith
  · exact le_rfl

private theorem potential_eq_integral_phiPot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, 0 ≤ x) :
    potential μ = ∫ x, phiPot x ∂μ := by
  unfold potential discount
  have h1 : μ.real (Ioi 1) = ∫ x, (Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x ∂μ := by
    rw [integral_indicator_one measurableSet_Ioi]
  have hint1 : Integrable ((Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hint2 := integrable_discount_integrand μ h0
  rw [h1, ← integral_sub hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [phiPot]
  by_cases hx : x ≤ 1
  · have hni : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx
    simp only [hx, ↓reduceIte, Set.indicator_of_notMem hni]
    ring
  · have hi : x ∈ Ioi (1 : ℝ) := lt_of_not_ge hx
    simp only [hx, ↓reduceIte, Set.indicator_of_mem hi, Pi.one_apply, sub_zero]

private theorem phiPot_add_sub_ge {y s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (if y ≤ 1 then s else 0) ≤ phiPot (s + y) - phiPot y := by
  unfold phiPot
  by_cases hy : y ≤ 1
  · by_cases hsy : s + y ≤ 1
    · simp only [hy, hsy, ↓reduceIte]; linarith
    · simp only [hy, hsy, ↓reduceIte]; linarith
  · have hsy : ¬ (s + y ≤ 1) := by linarith
    simp [hy, hsy]

private theorem overflowProb_le_cons (x : BernoulliItem) (xs : List BernoulliItem) :
    overflowProb xs ≤ overflowProb (x :: xs) := by
  rw [overflowProb_eq, overflowProb_eq, binLaw_cons]
  have hcdf_le : cdf (x.law ∗ binLaw xs) 1 ≤ cdf (binLaw xs) 1 := by
    have hdir : binLaw xs = Measure.dirac 0 ∗ binLaw xs := (Measure.dirac_zero_conv _).symm
    conv_rhs => rw [hdir]
    refine cdf_conv_le_of_cdf_le (fun t ↦ ?_) (fun _ ↦ le_rfl) 1
    rw [x.law_eq, scaledBernoulliLaw_eq_bernoulliMeasure,
      TauCeti.Probability.cdf_bernoulliMeasure]
    have hdir_cdf : cdf (Measure.dirac (0 : ℝ)) t = if 0 ≤ t then 1 else 0 := by
      rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
      split_ifs with ht
      · simp [Set.indicator_of_mem (mem_Iic.mpr ht)]
      · simp [Set.indicator_of_notMem (show (0 : ℝ) ∉ Iic t from ht)]
    rw [hdir_cdf]
    have hp0 : 0 ≤ (x.prob : ℝ) := x.prob.2.1
    have hp1 : (x.prob : ℝ) ≤ 1 := x.prob.2.2
    split_ifs with h1 h2 h3 <;> linarith [hp0, hp1, x.hs_pos]
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  linarith

private theorem potential_step (x : BernoulliItem) (xs : List BernoulliItem) :
    x.expected * (1 - overflowProb xs) ≤
      potential (binLaw (x :: xs)) - potential (binLaw xs) := by
  have h0_xs := ae_nonneg_binLaw xs
  have h0_cons := ae_nonneg_binLaw (x :: xs)
  rw [potential_eq_integral_phiPot _ h0_cons, potential_eq_integral_phiPot _ h0_xs, binLaw_cons]
  have hdef : x.law ∗ binLaw xs = (x.law.prod (binLaw xs)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (x.law.prod (binLaw xs)) :=
    (show Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) by fun_prop).aemeasurable
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ phiPot (p.1 + p.2)) (x.law.prod (binLaw xs)) := by
    refine Integrable.of_bound (measurable_phiPot.comp (measurable_fst.add measurable_snd)
      |>.aestronglyMeasurable) 1 ?_
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(x.law.prod (binLaw xs)), p.1 ∈ Icc (0 : ℝ) x.s :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_Icc_bernoulliItem_law x)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(x.law.prod (binLaw xs)), 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae h0_xs
    filter_upwards [h1, h2] with p hp1 hp2
    unfold phiPot
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp1.1]
    · norm_num
  have hmap : ∫ z, phiPot z ∂(x.law ∗ binLaw xs) =
      ∫ p : ℝ × ℝ, phiPot (p.1 + p.2) ∂(x.law.prod (binLaw xs)) := by
    rw [hdef]
    exact integral_map hm measurable_phiPot.aestronglyMeasurable
  rw [hmap, integral_prod _ hint_prod]
  have hber : ∫ a, (∫ b, phiPot (a + b) ∂(binLaw xs)) ∂x.law =
      x.p * (∫ b, phiPot (x.s + b) ∂(binLaw xs)) +
        (1 - x.p) * (∫ b, phiPot (0 + b) ∂(binLaw xs)) := by
    rw [x.law_eq]
    simpa using integral_scaledBernoulliLaw x.prob x.s (fun a ↦ ∫ b, phiPot (a + b) ∂(binLaw xs))
  rw [hber]
  have hzero : ∫ b, phiPot (0 + b) ∂(binLaw xs) = ∫ b, phiPot b ∂(binLaw xs) := by
    simp only [zero_add]
  rw [hzero]
  have hshift_int : Integrable (fun b : ℝ ↦ phiPot (x.s + b)) (binLaw xs) := by
    refine Integrable.of_bound
      ((measurable_phiPot.comp (measurable_const.add measurable_id)).aestronglyMeasurable) 1 ?_
    filter_upwards [h0_xs] with b hb
    unfold phiPot
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [x.hs_pos]
    · norm_num
  have hdiff : x.p * (∫ b, phiPot (x.s + b) ∂(binLaw xs)) +
      (1 - x.p) * (∫ b, phiPot b ∂(binLaw xs)) - (∫ b, phiPot b ∂(binLaw xs)) =
      x.p * ∫ b, (phiPot (x.s + b) - phiPot b) ∂(binLaw xs) := by
    rw [integral_sub hshift_int (integrable_phiPot _ h0_xs)]
    ring
  rw [hdiff, x.expected_eq]
  have hind_int : Integrable (fun b : ℝ ↦ if b ≤ 1 then x.s else 0) (binLaw xs) := by
    have heq : (fun b : ℝ ↦ if b ≤ 1 then x.s else 0) = (Iic (1 : ℝ)).indicator (fun _ ↦ x.s) := by
      funext b; simp [Set.indicator]
    rw [heq]
    exact (integrable_const x.s).indicator measurableSet_Iic
  have hmono : ∫ b, (if b ≤ 1 then x.s else 0) ∂(binLaw xs) ≤
      ∫ b, (phiPot (x.s + b) - phiPot b) ∂(binLaw xs) :=
    integral_mono hind_int (hshift_int.sub (integrable_phiPot _ h0_xs))
      fun b ↦ phiPot_add_sub_ge x.hs_pos.le x.hs_le
  have hind_eval : ∫ b, (if b ≤ 1 then x.s else 0) ∂(binLaw xs) =
      x.s * (1 - overflowProb xs) := by
    have heq : (fun b : ℝ ↦ if b ≤ 1 then x.s else 0) = (Iic (1 : ℝ)).indicator (fun _ ↦ x.s) := by
      funext b; simp [Set.indicator]
    rw [heq, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm,
      overflowProb_eq, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    ring
  rw [hind_eval] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono x.hp_pos.le
  linarith

/-- Inductive invariant from the proof of Lemma `upper_mean` (`main.tex:533`):
`(1 - α) * E(B) ≤ 1 + P(B > 1) - C(B)`. -/
theorem upper_mean_invariant {α : ℝ} (bin : List BernoulliItem) (hviab : overflowProb bin ≤ α) :
    (1 - α) * (bin.map BernoulliItem.expected).sum ≤
      1 + overflowProb bin - discount (binLaw bin) := by
  induction bin with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero, overflowProb_nil, add_zero, binLaw_nil,
      discount]
    rw [integral_dirac]
    norm_num
  | cons x xs ih =>
    have hxs_viab : overflowProb xs ≤ α := (overflowProb_le_cons x xs).trans hviab
    have ih' := ih hxs_viab
    have hstep := potential_step x xs
    have h1m : 1 - α ≤ 1 - overflowProb xs := by linarith
    have hmul : (1 - α) * x.expected ≤ x.expected * (1 - overflowProb xs) := by
      nlinarith [x.expected_nonneg]
    simp only [List.map_cons, List.sum_cons]
    dsimp only [potential] at hstep
    rw [← overflowProb_eq, ← overflowProb_eq] at hstep
    linarith

/-- **Lemma `upper_mean` (`main.tex:525`)** (bin-list form): if a bin of independent scaled
Bernoulli items (`s_i ≤ 1`) satisfies `P(B > 1) ≤ α < 1`, then `E(B) ≤ (1 + α) / (1 - α)`. -/
theorem expectation_le_of_overflowProb_le {α : ℝ} (hα : α < 1) {bin : List BernoulliItem}
    (hviab : overflowProb bin ≤ α) :
    (bin.map BernoulliItem.expected).sum ≤ (1 + α) / (1 - α) := by
  have hinv := upper_mean_invariant bin hviab
  have hdisc := discount_nonneg (ae_nonneg_binLaw bin)
  have h1m : 0 < 1 - α := by linarith
  rw [le_div_iff₀' h1m]
  linarith

/-- **Lemma `upper_mean` (`main.tex:525`)** (probability-space form): for independent random
variables `X_i ~ Ber(p_i, s_i)` (`p_i ∈ (0, 1]`, `s_i ∈ (0, 1]`) with `P(∑ X_i > 1) ≤ α < 1`,
their expected sum satisfies `E(∑ X_i) ≤ (1 + α) / (1 - α)`. -/
theorem lem_upper_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α < 1) (items : List BernoulliItem)
    {X : Fin items.length → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin items.length, HasLaw (X i) (items[i]).law P)
    (hviab : P.real {ω | 1 < ∑ i : Fin items.length, X i ω} ≤ α) :
    ∫ ω, (∑ i : Fin items.length, X i ω) ∂P ≤ (1 + α) / (1 - α) := by
  have hsum := hasLaw_sum_binLaw items X hindep hlaw
  have hover : overflowProb items = P.real {ω | 1 < ∑ i : Fin items.length, X i ω} := by
    rw [overflowProb_eq]
    have hset : {ω | 1 < ∑ i : Fin items.length, X i ω} =
        (fun ω ↦ ∑ i : Fin items.length, X i ω) ⁻¹' Ioi 1 := rfl
    rw [hset, ← hsum.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hsum.aemeasurable measurableSet_Ioi]
  have hint : ∫ ω, (∑ i : Fin items.length, X i ω) ∂P = (items.map BernoulliItem.expected).sum := by
    rw [hsum.integral_eq, integral_id_binLaw]
  rw [hint]
  exact expectation_le_of_overflowProb_le hα (hover.symm ▸ hviab)

/-! ### Section 6.1: Any-Fit average load lemma (`lem_greedy`, L584) -/

/-- **Lemma `lem_greedy` (`main.tex:584`)** (general pairwise-sum form): if `m ≥ 2` bins satisfy
`sum(B_j) + sum(B_l) > 1` for all `j < l`, then their average load exceeds `1 / 2`. -/
theorem avg_load_gt_half_of_pairwise {ι : Type*} {bins : List (List (ι × ℝ))}
    (hm : 2 ≤ bins.length)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum)) :
    (1 / 2 : ℝ) < (bins.map fun b ↦ (b.map Prod.snd).sum).sum / (bins.length : ℝ) := by
  set m := bins.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have : NeZero m := ⟨by omega⟩
  let a : Fin m → ℝ := fun i ↦ (bins[i].map Prod.snd).sum
  have hne_gt : ∀ i j : Fin m, i ≠ j → 1 < a i + a j := by
    intro i j hne
    have hpw' := List.pairwise_iff_getElem.mp hpw
    dsimp only [a]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw' i.1 j.1 i.2 j.2 hlt
    · have hji := hpw' j.1 i.1 j.2 i.2 hgt
      change 1 < (bins[j].map Prod.snd).sum + (bins[i].map Prod.snd).sum at hji
      linarith
  have hnext_ne : ∀ i : Fin m, i ≠ i + 1 := by
    intro i heq
    have h1 : (1 : Fin m) = 0 := by
      have := congr_arg (· - i) heq
      simpa using this.symm
    have hval : (1 : Fin m).val = (0 : Fin m).val := congr_arg Fin.val h1
    have hmod : 1 % m = 0 := by simpa [Fin.val_one'] using hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
    omega
  have hsum_gt : (m : ℝ) < ∑ i : Fin m, (a i + a (i + 1)) := by
    calc (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      _ < ∑ i : Fin m, (a i + a (i + 1)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hne_gt i (i + 1) (hnext_ne i)
  have hshift : ∑ i : Fin m, a (i + 1) = ∑ i : Fin m, a i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) a
  have hsum_eq : (bins.map fun b ↦ (b.map Prod.snd).sum).sum = ∑ i : Fin m, a i := by
    have h := List.sum_ofFn (f := a)
    have hof : List.ofFn a = bins.map fun b ↦ (b.map Prod.snd).sum := by
      apply List.ext_getElem (by simp [m])
      intro i hi₁ hi₂
      simp [a]
    rw [← hof, h]
  rw [Finset.sum_add_distrib, hshift, ← two_mul, ← hsum_eq] at hsum_gt
  rw [lt_div_iff₀ hm_pos]
  linarith

/-- **Lemma `lem_greedy` (`main.tex:584`)** for any `RealAnyFitPacker`: packing nonnegative weights
into `m ≥ 2` bins yields average bin weight strictly greater than `1 / 2`. -/
theorem lem_greedy {ι : Type*} (A : RealAnyFitPacker ι) {l : List (ι × ℝ)}
    (hl : ∀ x ∈ l, 0 ≤ x.2) (hm : 2 ≤ (A.run l).length) :
    (1 / 2 : ℝ) < ((A.run l).map fun b ↦ (b.map Prod.snd).sum).sum / ((A.run l).length : ℝ) :=
  avg_load_gt_half_of_pairwise hm (A.pairwise_sum_gt_one hl)

/-! ### Section 6.1: Subgroup expected-value lower bounds (`lem:confident_mean`, `lem:minor_mean`,
`lem:standard_mean`, `cor:mu_min`, `th:approx-ratio`) -/

/-- Total expected load `∑_{i ∈ b} p_i s_i` of a single bin `b`. -/
def binExpected (b : List BernoulliItem) : ℝ :=
  (b.map BernoulliItem.expected).sum

/-- Total expected load across a list of bins. -/
def totalExpected (bins : List (List BernoulliItem)) : ℝ :=
  (bins.map binExpected).sum

/-- Average expected load `AE(B) = (1 / m) ∑_{j=1}^m ∑_{i ∈ B_j} p_i s_i` (`main.tex:600`). -/
noncomputable def avgExpected (bins : List (List BernoulliItem)) : ℝ :=
  totalExpected bins / (bins.length : ℝ)

theorem totalExpected_eq_flatten (bins : List (List BernoulliItem)) :
    totalExpected bins = (bins.flatten.map BernoulliItem.expected).sum := by
  induction bins with
  | nil => simp [totalExpected]
  | cons b bs ih =>
    simp only [totalExpected, binExpected, List.map_cons, List.sum_cons, List.flatten_cons,
      List.map_append, List.sum_append]
    dsimp only [totalExpected] at ih
    rw [ih]

theorem totalExpected_nonneg (bins : List (List BernoulliItem)) :
    0 ≤ totalExpected bins := by
  rw [totalExpected_eq_flatten]
  exact List.sum_nonneg fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact x.expected_nonneg

private theorem avg_weight_gt_half_of_pairwise (w : BernoulliItem → ℝ)
    {bins : List (List BernoulliItem)} (hm : 2 ≤ bins.length)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum)) :
    (1 / 2 : ℝ) < (bins.map fun b ↦ (b.map w).sum).sum / (bins.length : ℝ) := by
  let wbins : List (List (BernoulliItem × ℝ)) := bins.map (List.map fun x ↦ (x, w x))
  have hlen : wbins.length = bins.length := by simp [wbins]
  have hpw' : wbins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum) := by
    rw [List.pairwise_map]
    refine hpw.imp fun h ↦ ?_
    simpa [List.map_map, Function.comp_def] using h
  have h := avg_load_gt_half_of_pairwise (hlen.symm ▸ hm) hpw'
  have hsum : (wbins.map fun b ↦ (b.map Prod.snd).sum).sum =
      (bins.map fun b ↦ (b.map w).sum).sum := by
    simp [wbins, List.map_map, Function.comp_def]
  rwa [hsum, hlen] at h

/-- **Lemma `lem:confident_mean` (`main.tex:603`)**: if `m ≥ 2` bins contain confident items
(`p_i > p_max`) and satisfy the Any-Fit pairwise size sum `> 1`, then `AE(B) > p_max / 2`. -/
theorem lem_confident_mean_of_pairwise (P : RPAPParams) {bins : List (List BernoulliItem)}
    (hm : 2 ≤ bins.length)
    (hconf : ∀ b ∈ bins, ∀ x ∈ b, P.isConfident x)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map BernoulliItem.s).sum +
      (b₂.map BernoulliItem.s).sum)) :
    P.pMax / 2 < avgExpected bins := by
  have hm_pos : (0 : ℝ) < (bins.length : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have hgreedy := avg_weight_gt_half_of_pairwise BernoulliItem.s hm hpw
  have hle : P.pMax * (bins.map fun b ↦ (b.map BernoulliItem.s).sum).sum ≤
      totalExpected bins := by
    have hbin_aux : ∀ b : List BernoulliItem, (∀ x ∈ b, P.isConfident x) →
        P.pMax * (b.map BernoulliItem.s).sum ≤ binExpected b := by
      intro b hxb
      induction b with
      | nil => simp [binExpected]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, binExpected, mul_add]
        have hx : P.pMax < x.p := (P.isConfident_iff x).mp (hxb x List.mem_cons_self)
        have h1 : P.pMax * x.s ≤ x.expected := by
          rw [x.expected_eq]
          exact mul_le_mul_of_nonneg_right hx.le x.hs_pos.le
        have h2 := ih fun y hy ↦ hxb y (List.mem_cons_of_mem x hy)
        dsimp only [binExpected] at h2
        linarith
    have hbin : ∀ b ∈ bins, P.pMax * (b.map BernoulliItem.s).sum ≤ binExpected b :=
      fun b hb ↦ hbin_aux b (hconf b hb)
    clear hbin_aux hgreedy hm hm_pos hpw hconf
    induction bins with
    | nil => simp [totalExpected]
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, totalExpected, mul_add]
      have h1 := hbin b List.mem_cons_self
      have h2 := ih fun b' hb' ↦ hbin b' (List.mem_cons_of_mem b hb')
      dsimp only [totalExpected] at h2
      linarith
  rw [avgExpected, div_lt_div_iff₀ two_pos hm_pos]
  rw [lt_div_iff₀ hm_pos] at hgreedy
  have hmul : P.pMax * ((bins.length : ℝ) / 2) <
      P.pMax * (bins.map fun b ↦ (b.map BernoulliItem.s).sum).sum := by
    have hhalf : (bins.length : ℝ) / 2 < (bins.map fun b ↦ (b.map BernoulliItem.s).sum).sum := by
      linarith
    exact mul_lt_mul_of_pos_left hhalf P.hpMax_pos
  linarith

/-- **Lemma `lem:minor_mean` (`main.tex:612`)**: if `m ≥ 2` bins contain minor items packed with
weights `p_i s_i / μ_0` satisfying the Any-Fit pairwise weight sum `> 1`, then `AE(B) > μ_0 / 2`. -/
theorem lem_minor_mean_of_pairwise (P : RPAPParams) {bins : List (List BernoulliItem)}
    (hm : 2 ≤ bins.length)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 <
      (b₁.map fun x ↦ x.p * x.s / P.mu0).sum + (b₂.map fun x ↦ x.p * x.s / P.mu0).sum)) :
    P.mu0 / 2 < avgExpected bins := by
  have hm_pos : (0 : ℝ) < (bins.length : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have hgreedy := avg_weight_gt_half_of_pairwise (fun x ↦ x.p * x.s / P.mu0) hm hpw
  have hsum_eq : (bins.map fun b ↦ (b.map fun x ↦ x.p * x.s / P.mu0).sum).sum =
      totalExpected bins / P.mu0 := by
    have hbin : ∀ b : List BernoulliItem,
        (b.map fun x ↦ x.p * x.s / P.mu0).sum = binExpected b / P.mu0 := by
      intro b
      induction b with
      | nil => simp [binExpected]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, binExpected, ih, x.expected_eq, add_div]
    clear hgreedy hm hm_pos hpw
    induction bins with
    | nil => simp [totalExpected]
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, totalExpected, add_div]
      rw [hbin b]
      dsimp only [totalExpected] at ih
      rw [ih]
  rw [hsum_eq] at hgreedy
  rw [avgExpected]
  rw [div_right_comm] at hgreedy
  have := (lt_div_iff₀ P.mu0_pos).mp hgreedy
  linarith

/-- **Lemma `lem:standard_mean` (`main.tex:621`)**: if `m ≥ 2` bins contain standard items of
subgroup `k` (`s_i > 1 / (k + 1)`, `p_i ≤ p_max`) satisfying the Any-Fit pairwise weight sum `> 1`
for weights `ln(1 / (1 - p_i)) / λ_k`, then `AE(B) > λ_k * (1 - p_max) / (2 * (k + 1))`. -/
theorem lem_standard_mean_of_pairwise (P : RPAPParams) {k : ℕ}
    {bins : List (List BernoulliItem)} (hm : 2 ≤ bins.length)
    (hstd : ∀ b ∈ bins, ∀ x ∈ b, P.isStandardIn k x ∧ x.s ≤ P.sMax)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 <
      (b₁.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum +
      (b₂.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum)) :
    P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) < avgExpected bins := by
  have hm_pos : (0 : ℝ) < (bins.length : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1mp_pos : 0 < 1 - P.pMax := by linarith [P.hpMax_lt]
  have hgreedy := avg_weight_gt_half_of_pairwise
    (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k) hm hpw
  have hitem : ∀ b ∈ bins, ∀ x ∈ b,
      Real.log (1 / (1 - x.p)) / P.lambdaK k ≤
        (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * x.expected := by
    intro b hb x hx
    obtain ⟨hst, hsle⟩ := hstd b hb x hx
    obtain ⟨hp_le, hs_gt, hfl⟩ := (P.isStandardIn_iff k x).mp hst
    have hbnd := P.standard_index_bounds hs_gt hsle
    rw [hfl] at hbnd
    have h1mp_x : 0 < 1 - x.p := by linarith [P.hpMax_lt]
    have hlog_le : Real.log (1 / (1 - x.p)) ≤ x.p / (1 - x.p) := by
      have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1mp_x)
      have heq : 1 / (1 - x.p) - 1 = x.p / (1 - x.p) := by
        field_simp [ne_of_gt h1mp_x]
        ring
      linarith
    have hdiv_le : x.p / (1 - x.p) ≤ x.p / (1 - P.pMax) :=
      div_le_div_of_nonneg_left x.hp_pos.le h1mp_pos (by linarith)
    have hs_mul : 1 ≤ ((k : ℝ) + 1) * x.s := by
      have := (div_lt_iff₀ hk1_pos).mp hbnd.2.2.1
      linarith
    have hlog_bound : Real.log (1 / (1 - x.p)) ≤
        ((k : ℝ) + 1) / (1 - P.pMax) * x.expected := by
      rw [x.expected_eq]
      calc Real.log (1 / (1 - x.p))
          ≤ x.p / (1 - P.pMax) := hlog_le.trans hdiv_le
        _ = (x.p / (1 - P.pMax)) * 1 := (mul_one _).symm
        _ ≤ (x.p / (1 - P.pMax)) * (((k : ℝ) + 1) * x.s) :=
            mul_le_mul_of_nonneg_left hs_mul (div_nonneg x.hp_pos.le h1mp_pos.le)
        _ = ((k : ℝ) + 1) / (1 - P.pMax) * (x.p * x.s) := by ring
    calc Real.log (1 / (1 - x.p)) / P.lambdaK k
        ≤ (((k : ℝ) + 1) / (1 - P.pMax) * x.expected) / P.lambdaK k :=
          div_le_div_of_nonneg_right hlog_bound (P.lambdaK_pos k).le
      _ = (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * x.expected := by
          field_simp [ne_of_gt h1mp_pos, ne_of_gt (P.lambdaK_pos k)]
  have hsum_le : (bins.map fun b ↦ (b.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum).sum ≤
      (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * totalExpected bins := by
    have hbin_aux : ∀ b : List BernoulliItem,
        (∀ x ∈ b, Real.log (1 / (1 - x.p)) / P.lambdaK k ≤
          (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * x.expected) →
        (b.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum ≤
          (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * binExpected b := by
      intro b hxb
      induction b with
      | nil => simp [binExpected]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, binExpected, mul_add]
        have h1 := hxb x List.mem_cons_self
        have h2 := ih fun y hy ↦ hxb y (List.mem_cons_of_mem x hy)
        dsimp only [binExpected] at h2
        linarith
    have hbin : ∀ b ∈ bins,
        (b.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum ≤
          (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * binExpected b :=
      fun b hb ↦ hbin_aux b (hitem b hb)
    clear hbin_aux hitem hgreedy hm hm_pos hpw hstd
    induction bins with
    | nil => simp [totalExpected]
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, totalExpected, mul_add]
      have h1 := hbin b List.mem_cons_self
      have h2 := ih fun b' hb' ↦ hbin b' (List.mem_cons_of_mem b hb')
      dsimp only [totalExpected] at h2
      linarith
  rw [avgExpected]
  have h1 : (1 / 2 : ℝ) <
      (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) *
        (totalExpected bins / (bins.length : ℝ)) := by
    calc (1 / 2 : ℝ)
        < (bins.map fun b ↦ (b.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum).sum /
            (bins.length : ℝ) := hgreedy
      _ ≤ ((((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) * totalExpected bins) /
            (bins.length : ℝ) := div_le_div_of_nonneg_right hsum_le hm_pos.le
      _ = (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax))) *
            (totalExpected bins / (bins.length : ℝ)) := mul_div_assoc _ _ _
  have hmul_pos : 0 < P.lambdaK k * (1 - P.pMax) / ((k : ℝ) + 1) :=
    div_pos (mul_pos (P.lambdaK_pos k) h1mp_pos) hk1_pos
  have h2 := mul_lt_mul_of_pos_left h1 hmul_pos
  have hcancel : P.lambdaK k * (1 - P.pMax) / ((k : ℝ) + 1) *
      (((k : ℝ) + 1) / (P.lambdaK k * (1 - P.pMax)) *
        (totalExpected bins / (bins.length : ℝ))) =
      totalExpected bins / (bins.length : ℝ) := by
    field_simp [ne_of_gt hk1_pos, ne_of_gt (P.lambdaK_pos k), ne_of_gt h1mp_pos]
  rw [hcancel] at h2
  have hlhs : P.lambdaK k * (1 - P.pMax) / ((k : ℝ) + 1) * (1 / 2) =
      P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) := by
    field_simp [ne_of_gt hk1_pos]
  linarith

private theorem packSubgroup_pairwise (A : RealAnyFitPacker BernoulliItem)
    (w : BernoulliItem → ℝ) {items : List BernoulliItem} (hw : ∀ x ∈ items, 0 ≤ w x) :
    (RPAPParams.packSubgroup A w items).Pairwise
      (fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum) := by
  have hpw := A.pairwise_sum_gt_one (l := items.map fun x ↦ (x, w x)) (by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact hw x hx)
  have hmem_wt : ∀ bw ∈ A.run (items.map fun x ↦ (x, w x)),
      ∀ z ∈ bw, z.2 = w z.1 := by
    intro bw hbw z hz
    have hfl := (A.perm_flatten_run _).subset (List.mem_flatten.mpr ⟨bw, hbw, hz⟩)
    rcases List.mem_map.mp hfl with ⟨x, _, rfl⟩
    rfl
  have hsum_eq : ∀ bw ∈ A.run (items.map fun x ↦ (x, w x)),
      ((bw.map Prod.fst).map w).sum = (bw.map Prod.snd).sum := by
    intro bw hbw
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun z hz ↦ (hmem_wt bw hbw z hz).symm
  rw [RPAPParams.packSubgroup_eq, List.pairwise_map]
  rw [List.pairwise_iff_getElem] at hpw ⊢
  intro i j hi hj hij
  rw [hsum_eq _ (List.getElem_mem hi), hsum_eq _ (List.getElem_mem hj)]
  exact hpw i j hi hj hij

/-- **Lemma `lem:confident_mean` (`main.tex:603`)** for RPAP's confident bins. -/
theorem lem_confident_mean (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) (hm : 2 ≤ (P.rpapPack A items).confidentBins.length) :
    P.pMax / 2 < avgExpected (P.rpapPack A items).confidentBins := by
  rw [P.rpapPack_confidentBins] at hm ⊢
  refine lem_confident_mean_of_pairwise P hm ?_ ?_
  · intro b hb x hx
    have hfl := (RPAPParams.perm_flatten_packSubgroup A _ _).subset
      (List.mem_flatten.mpr ⟨b, hb, hx⟩)
    exact ((P.mem_confidentItems_iff items x).mp hfl).2
  · exact packSubgroup_pairwise A BernoulliItem.s fun x _ ↦ x.hs_pos.le

/-- **Lemma `lem:minor_mean` (`main.tex:612`)** for RPAP's minor bins. -/
theorem lem_minor_mean (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) (hm : 2 ≤ (P.rpapPack A items).minorBins.length) :
    P.mu0 / 2 < avgExpected (P.rpapPack A items).minorBins := by
  rw [P.rpapPack_minorBins] at hm ⊢
  refine lem_minor_mean_of_pairwise P hm ?_
  exact packSubgroup_pairwise A (fun x ↦ x.p * x.s / P.mu0)
    fun x _ ↦ div_nonneg (mul_nonneg x.hp_pos.le x.hs_pos.le) P.mu0_pos.le

/-- **Lemma `lem:standard_mean` (`main.tex:621`)** for RPAP's standard subgroup `k` bins. -/
theorem lem_standard_mean (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) (k : ℕ)
    (hm : 2 ≤ ((P.rpapPack A items).standardBins k).length) :
    P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) <
      avgExpected ((P.rpapPack A items).standardBins k) := by
  rw [P.rpapPack_standardBins] at hm ⊢
  refine lem_standard_mean_of_pairwise P hm ?_ ?_
  · intro b hb x hx
    have hfl := (RPAPParams.perm_flatten_packSubgroup A _ _).subset
      (List.mem_flatten.mpr ⟨b, hb, hx⟩)
    obtain ⟨hx_mem, hst⟩ := (P.mem_standardItems_iff k items x).mp hfl
    exact ⟨hst, (P.validItems_iff items).mp hvalid x hx_mem⟩
  · refine packSubgroup_pairwise A (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k) fun x hx ↦ ?_
    obtain ⟨_, hst⟩ := (P.mem_standardItems_iff k items x).mp hx
    have hp_lt : x.p < 1 := lt_of_le_of_lt ((P.isStandardIn_iff k x).mp hst).1 P.hpMax_lt
    apply div_nonneg _ (P.lambdaK_pos k).le
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith [x.hp_pos]

/-- Monotonicity of `λ_k / (k + 1)` over all standard subgroup indices `k ∈ [k_min, k_max]`. -/
theorem lambdaMin_le_lambdaK_div (P : RPAPParams) {k : ℕ} (hk : P.kMin ≤ k) :
    P.lambdaMin ≤ P.lambdaK k / ((k : ℝ) + 1) := by
  rw [P.lambdaMin_eq, P.lambdaK_eq, P.lambdaK_eq]
  exact poissonCDFInv_div_mono P.kMin_pos hk (by linarith [P.hα_le]) (by linarith [P.hα_pos])

/-- Helper: total expected load of a subgroup with `≥ 2` bins is at least `μ_min * (#bins)`. -/
private theorem muMin_mul_length_le_totalExpected_of_avg {P : RPAPParams}
    {bins : List (List BernoulliItem)} (hm : 2 ≤ bins.length)
    (havg : P.muMin ≤ avgExpected bins) :
    P.muMin * (bins.length : ℝ) ≤ totalExpected bins := by
  have hm_pos : (0 : ℝ) < (bins.length : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
  rw [avgExpected, le_div_iff₀ hm_pos] at havg
  exact havg

/-- General subgroup approximation theorem: any `RPAPResult` whose flattened bins are a
permutation of `items` and whose multi-bin subgroups satisfy `AE ≥ μ_min` uses at most
`C * OPT + k_max - k_min + 3` bins. Shared by both RPAP (Theorem 1) and RPAPC (Corollary 2). -/
theorem approx_ratio_of_subgroups (P : RPAPParams) {items : List BernoulliItem}
    (res : RPAPParams.RPAPResult)
    (hperm : (P.allBins res).flatten.Perm items)
    (hmulti : ∀ sg ∈ P.allSubgroups res, 2 ≤ sg.length → P.muMin ≤ avgExpected sg) :
    ((P.allBins res).length : ℝ) ≤
      P.approxConst * (optBins P.α items : ℝ) + ((P.kMax - P.kMin + 3 : ℕ) : ℝ) := by
  let multiSgs := (P.allSubgroups res).filter (fun sg ↦ decide (2 ≤ sg.length))
  let smallSgs := (P.allSubgroups res).filter (fun sg ↦ decide (¬ 2 ≤ sg.length))
  -- Split total bin count into multi-bin subgroups (`M'`) and small subgroups (`≤ #subgroups`).
  have hsplit_len : (P.allBins res).length =
      multiSgs.flatten.length + smallSgs.flatten.length := by
    rw [P.allBins_eq_flatten]
    have aux : ∀ l : List (List (List BernoulliItem)),
        l.flatten.length =
          (l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten.length +
          (l.filter (fun sg ↦ decide (¬ 2 ≤ sg.length))).flatten.length := by
      intro l
      induction l with
      | nil => simp
      | cons sg sgs ih =>
        by_cases h2 : 2 ≤ sg.length
        · have hd1 : decide (2 ≤ sg.length) = true := decide_eq_true h2
          have hd2 : decide (¬ 2 ≤ sg.length) = false := decide_eq_false (not_not.mpr h2)
          simp only [List.filter_cons, hd1, hd2, ↓reduceIte, Bool.false_eq_true, List.flatten_cons,
            List.length_append]
          omega
        · have hd1 : decide (2 ≤ sg.length) = false := decide_eq_false h2
          have hd2 : decide (¬ 2 ≤ sg.length) = true := decide_eq_true h2
          simp only [List.filter_cons, hd1, hd2, ↓reduceIte, Bool.false_eq_true, List.flatten_cons,
            List.length_append]
          omega
    exact aux (P.allSubgroups res)
  have hsmall_le : smallSgs.flatten.length ≤ (P.allSubgroups res).length := by
    have aux : ∀ l : List (List (List BernoulliItem)),
        (l.filter (fun sg ↦ decide (¬ 2 ≤ sg.length))).flatten.length ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons sg sgs ih =>
        by_cases h2 : 2 ≤ sg.length
        · have hd : decide (¬ 2 ≤ sg.length) = false := decide_eq_false (not_not.mpr h2)
          simp only [List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hd : decide (¬ 2 ≤ sg.length) = true := decide_eq_true h2
          simp only [List.filter_cons, hd, ↓reduceIte, List.flatten_cons, List.length_append,
            List.length_cons]
          omega
    exact aux (P.allSubgroups res)
  -- Lower bound total expected value of multi-bin subgroups by `μ_min * M'`.
  have hmulti_lb : P.muMin * (multiSgs.flatten.length : ℝ) ≤ totalExpected multiSgs.flatten := by
    have haux : ∀ l : List (List (List BernoulliItem)),
        (∀ sg ∈ l, 2 ≤ sg.length → P.muMin ≤ avgExpected sg) →
        P.muMin * ((l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten.length : ℝ) ≤
          totalExpected (l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten := by
      intro l hl
      induction l with
      | nil => simp [totalExpected]
      | cons sg sgs ih =>
        have ih' := ih fun s hs ↦ hl s (List.mem_cons_of_mem sg hs)
        by_cases h2 : 2 ≤ sg.length
        · simp only [List.filter_cons, h2, decide_true, ↓reduceIte, List.flatten_cons,
            List.length_append, Nat.cast_add, mul_add, totalExpected, List.map_append,
            List.sum_append]
          have hsg := muMin_mul_length_le_totalExpected_of_avg h2 (hl sg List.mem_cons_self h2)
          dsimp only [totalExpected] at hsg ih'
          linarith
        · simp only [List.filter_cons, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih'
    exact haux (P.allSubgroups res) hmulti
  -- `totalExpected multiSgs.flatten ≤ totalExpected (P.allBins res) = ∑_{i ∈ items} p_i s_i`.
  have hmulti_le_all : totalExpected multiSgs.flatten ≤
      (items.map BernoulliItem.expected).sum := by
    have hle_all : totalExpected multiSgs.flatten ≤ totalExpected (P.allBins res) := by
      rw [P.allBins_eq_flatten]
      have aux : ∀ l : List (List (List BernoulliItem)),
          totalExpected (l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten ≤
            totalExpected l.flatten := by
        intro l
        induction l with
        | nil => simp [totalExpected]
        | cons sg sgs ih =>
          by_cases h2 : 2 ≤ sg.length
          · simp only [List.filter_cons, h2, decide_true, ↓reduceIte, List.flatten_cons,
              totalExpected, List.map_append, List.sum_append]
            dsimp only [totalExpected] at ih
            linarith
          · simp only [List.filter_cons, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.flatten_cons, totalExpected, List.map_append, List.sum_append]
            have hnn := totalExpected_nonneg sg
            dsimp only [totalExpected] at ih hnn
            linarith
      exact aux (P.allSubgroups res)
    have heq : totalExpected (P.allBins res) = (items.map BernoulliItem.expected).sum := by
      rw [totalExpected_eq_flatten]
      exact (hperm.map BernoulliItem.expected).sum_eq
    linarith
  -- Upper bound `∑_{i ∈ items} p_i s_i ≤ OPT * (1 + α) / (1 - α)` via Lemma `upper_mean`.
  obtain ⟨optPack, hopt_viab, hopt_len⟩ := exists_opt_viablePacking P.hα_pos.le items
  have hopt_ub : (items.map BernoulliItem.expected).sum ≤
      ((1 + P.α) / (1 - P.α)) * (optBins P.α items : ℝ) := by
    have hperm_sum : (items.map BernoulliItem.expected).sum = totalExpected optPack := by
      rw [totalExpected_eq_flatten]
      exact (hopt_viab.perm.symm.map BernoulliItem.expected).sum_eq
    rw [hperm_sum, ← hopt_len]
    have hbin_ub : ∀ b ∈ optPack, binExpected b ≤ (1 + P.α) / (1 - P.α) := fun b hb ↦
      expectation_le_of_overflowProb_le (by linarith [P.hα_le])
        ((isViableBin_iff P.α b).mp (hopt_viab.viable b hb))
    clear hopt_viab hopt_len hperm_sum hmulti_le_all hmulti_lb hsmall_le hsplit_len hperm hmulti
    induction optPack with
    | nil => simp [totalExpected]
    | cons b bs ih =>
      simp only [totalExpected, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, mul_add, mul_one]
      have h1 := hbin_ub b List.mem_cons_self
      have h2 := ih fun b' hb' ↦ hbin_ub b' (List.mem_cons_of_mem b hb')
      dsimp only [totalExpected] at h2
      linarith
  -- Combine `μ_min * M' ≤ ((1 + α) / (1 - α)) * OPT` and `M - M' ≤ k_max - k_min + 3`.
  have hM'_le : (multiSgs.flatten.length : ℝ) ≤ P.approxConst * (optBins P.α items : ℝ) := by
    have hcomb : P.muMin * (multiSgs.flatten.length : ℝ) ≤
        ((1 + P.α) / (1 - P.α)) * (optBins P.α items : ℝ) :=
      hmulti_lb.trans (hmulti_le_all.trans hopt_ub)
    rw [P.approxConst_eq]
    have h1 : (multiSgs.flatten.length : ℝ) ≤
        (((1 + P.α) / (1 - P.α)) * (optBins P.α items : ℝ)) / P.muMin :=
      (le_div_iff₀' P.muMin_pos).mpr hcomb
    have heq : (((1 + P.α) / (1 - P.α)) * (optBins P.α items : ℝ)) / P.muMin =
        (1 + P.α) / ((1 - P.α) * P.muMin) * (optBins P.α items : ℝ) := by
      field_simp [ne_of_gt (by linarith [P.hα_le] : 0 < 1 - P.α), ne_of_gt P.muMin_pos]
    linarith
  have hsmall_cast : (smallSgs.flatten.length : ℝ) ≤ ((P.kMax - P.kMin + 3 : ℕ) : ℝ) := by
    exact_mod_cast (hsmall_le.trans (le_of_eq (P.length_allSubgroups res)))
  have hsplit_cast : ((P.allBins res).length : ℝ) =
      (multiSgs.flatten.length : ℝ) + (smallSgs.flatten.length : ℝ) := by
    exact_mod_cast hsplit_len
  linarith

/-- **Corollary `cor:mu_min` (`main.tex:640`)**: every RPAP subgroup having at least `2` bins
has average expected value strictly greater than `μ_min` (and in particular `≥ μ_min`). -/
theorem cor_mu_min (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    ∀ sg ∈ P.allSubgroups (P.rpapPack A items), 2 ≤ sg.length → P.muMin < avgExpected sg := by
  intro sg hsg hm
  rw [P.allSubgroups_eq] at hsg
  simp only [List.mem_cons, List.mem_map] at hsg
  rcases hsg with rfl | rfl | ⟨k, hk, rfl⟩
  · have h := lem_confident_mean P A items hm
    have hle : P.muMin ≤ P.pMax / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤ P.pMax := min_le_left _ _
      linarith
    exact lt_of_le_of_lt hle h
  · have h := lem_minor_mean P A items hm
    have hle : P.muMin ≤ P.mu0 / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤ P.mu0 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    exact lt_of_le_of_lt hle h
  · have h := lem_standard_mean P A hvalid k hm
    have hkmin : P.kMin ≤ k := ((P.mem_standardIndices_iff k).mp hk).1
    have hlam := lambdaMin_le_lambdaK_div P hkmin
    have h1mp_pos : 0 < 1 - P.pMax := by linarith [P.hpMax_lt]
    have hle1 : P.muMin ≤ (1 - P.pMax) * P.lambdaMin / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤
          (1 - P.pMax) * P.lambdaMin :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hle2 : (1 - P.pMax) * P.lambdaMin / 2 ≤
        P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlam h1mp_pos.le
      have heq : (1 - P.pMax) * (P.lambdaK k / ((k : ℝ) + 1)) / 2 =
          P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) := by
        field_simp
      linarith
    exact lt_of_le_of_lt (hle1.trans hle2) h

/-- Combined average expected value over all bins in all RPAP subgroups having at least `2` bins
is strictly greater than `μ_min` whenever at least one such subgroup exists (`cor:mu_min`). -/
theorem cor_mu_min_combined (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items)
    (hne : ((P.allSubgroups (P.rpapPack A items)).filter
      (fun sg ↦ decide (2 ≤ sg.length))).flatten ≠ []) :
    P.muMin < avgExpected
      ((P.allSubgroups (P.rpapPack A items)).filter (fun sg ↦ decide (2 ≤ sg.length))).flatten := by
  have hsub := cor_mu_min P A hvalid
  have hlen_pos : 0 < ((P.allSubgroups (P.rpapPack A items)).filter
      (fun sg ↦ decide (2 ≤ sg.length))).flatten.length := List.length_pos_of_ne_nil hne
  have hlen_rpos : (0 : ℝ) < (((P.allSubgroups (P.rpapPack A items)).filter
      (fun sg ↦ decide (2 ≤ sg.length))).flatten.length : ℝ) := by exact_mod_cast hlen_pos
  rw [avgExpected, lt_div_iff₀ hlen_rpos]
  have aux : ∀ l : List (List (List BernoulliItem)),
      (∀ sg ∈ l, 2 ≤ sg.length → P.muMin < avgExpected sg) →
      (l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten ≠ [] →
      P.muMin * ((l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten.length : ℝ) <
        totalExpected (l.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten := by
    intro l hl hne'
    induction l with
    | nil => simp at hne'
    | cons sg sgs ih =>
      have hrest : ∀ s ∈ sgs, 2 ≤ s.length → P.muMin < avgExpected s :=
        fun s hs ↦ hl s (List.mem_cons_of_mem sg hs)
      by_cases h2 : 2 ≤ sg.length
      · simp only [List.filter_cons, h2, decide_true, ↓reduceIte, List.flatten_cons,
          List.length_append, Nat.cast_add, mul_add, totalExpected, List.map_append,
          List.sum_append]
        have hsg_pos : (0 : ℝ) < (sg.length : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)
        have hsg_lt : P.muMin * (sg.length : ℝ) < totalExpected sg := by
          have := hl sg List.mem_cons_self h2
          rw [avgExpected, lt_div_iff₀ hsg_pos] at this
          exact this
        by_cases ht_nil : (sgs.filter (fun sg ↦ decide (2 ≤ sg.length))).flatten = []
        · simp only [ht_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero,
            List.map_nil, List.sum_nil]
          exact hsg_lt
        · have ht_lt := ih hrest ht_nil
          dsimp only [totalExpected] at hsg_lt ht_lt
          linarith
      · simp only [List.filter_cons, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hne' ⊢
        exact ih hrest hne'
  exact aux (P.allSubgroups (P.rpapPack A items)) hsub hne

/-- **Theorem `th:approx-ratio` (`main.tex:662`)**: if RPAP packs valid items `X_1, …, X_n`
into `M` bins and an optimal viable packing uses `OPT` bins, then
`M ≤ C * OPT + k_max - k_min + 3`, where `C = (1 + α) / ((1 - α) * μ_min)`. -/
theorem th_approx_ratio (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    ((P.allBins (P.rpapPack A items)).length : ℝ) ≤
      P.approxConst * (optBins P.α items : ℝ) + ((P.kMax - P.kMin + 3 : ℕ) : ℝ) :=
  approx_ratio_of_subgroups P (P.rpapPack A items) (P.perm_flatten_rpapPack A hvalid)
    (fun sg hsg hm ↦ le_of_lt (cor_mu_min P A hvalid sg hsg hm))

/-! ### Section 6.2: Parameter optimization and small-`α` asymptotics -/

/-- The normalized minimum Poisson rate `λ_min(α, s_max)` as a function of `α` and `s_max`. -/
noncomputable def lambdaMinFn (α sMax : ℝ) : ℝ :=
  poissonCDFInv ((⌊1 / sMax⌋₊ : ℝ) + 1) (1 - α) / ((⌊1 / sMax⌋₊ : ℝ) + 1)

/-- The optimal confidence threshold `p_max* = λ_min / (1 + λ_min)` (Section 6.2, Eq. 2). -/
noncomputable def optimalPMax (α sMax : ℝ) : ℝ :=
  lambdaMinFn α sMax / (1 + lambdaMinFn α sMax)

/-- The minor-item threshold `μ_0(α, s_min)` as a function of `α` and `s_min`. -/
noncomputable def mu0Fn (α sMin : ℝ) : ℝ :=
  (2 * α + sMin - Real.sqrt (sMin ^ 2 + 4 * α * sMin)) / (2 * α)

/-- The optimized approximation constant `C*(α, s_max) = 2 * ((1 + α) / (1 - α)) *
((1 + λ_min) / λ_min)` (Section 6.2, Eq. 4). -/
noncomputable def optimalApproxConst (α sMax : ℝ) : ℝ :=
  2 * ((1 + α) / (1 - α)) * ((1 + lambdaMinFn α sMax) / lambdaMinFn α sMax)

theorem lambdaMinFn_pos {α : ℝ} (sMax : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < lambdaMinFn α sMax :=
  div_pos (poissonCDFInv_pos (by positivity) (by linarith) (by linarith)) (by positivity)

theorem optimalPMax_mem_Ioo {α sMax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    optimalPMax α sMax ∈ Ioo (0 : ℝ) 1 := by
  have hlam : 0 < lambdaMinFn α sMax := lambdaMinFn_pos sMax hα0 hα1
  rw [optimalPMax, mem_Ioo]
  exact ⟨div_pos hlam (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Eq. 2 optimality: `p_max* = λ_min / (1 + λ_min)` uniquely maximizes
`min(p_max, (1 - p_max) * λ_min)` over `p_max ∈ (0, 1)`. -/
theorem optimalPMax_maximizes {lam pMax : ℝ} (hlam : 0 < lam) :
    min pMax ((1 - pMax) * lam) ≤ lam / (1 + lam) ∧
    min (lam / (1 + lam)) ((1 - lam / (1 + lam)) * lam) = lam / (1 + lam) := by
  have h1 : 1 + lam ≠ 0 := by linarith
  have heq : (1 - lam / (1 + lam)) * lam = lam / (1 + lam) := by
    field_simp [h1]; ring
  refine ⟨?_, by rw [heq, min_self]⟩
  rcases le_or_gt pMax (lam / (1 + lam)) with hle | hgt
  · exact (min_le_left _ _).trans hle
  · refine (min_le_right _ _).trans ?_
    have hmul := mul_le_mul_of_nonneg_right
      (show 1 - pMax ≤ 1 - lam / (1 + lam) by linarith) hlam.le
    linarith [heq]

/-- Convergence `μ_0(α, s_min) → 1` as `s_min → 0⁺` (`main.tex:689`). -/
theorem tendsto_mu0Fn_one {α : ℝ} (hα : 0 < α) :
    Tendsto (mu0Fn α) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (mu0Fn α) := by
    unfold mu0Fn
    have h1 : Continuous (fun s : ℝ ↦ 2 * α + s - Real.sqrt (s ^ 2 + 4 * α * s)) :=
      (continuous_const.add continuous_id).sub
        (Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id)))
    exact h1.div_const (2 * α)
  have h0 : mu0Fn α 0 = 1 := by
    unfold mu0Fn
    simp [div_self (ne_of_gt (by linarith : 0 < 2 * α))]
  rw [← h0]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **Eq. 3 characterization (`main.tex:692`)**:
`μ_0 ≥ p_max ↔ s_min ≤ α * (1 - p_max)^2 / p_max`. -/
theorem mu0_ge_iff_sMin_le (P : RPAPParams) :
    P.pMax ≤ P.mu0 ↔ P.sMin ≤ P.α * (1 - P.pMax) ^ 2 / P.pMax := by
  have hchar := P.mu0_characteristic_eq
  have hα_pos := P.hα_pos
  have hp_pos := P.hpMax_pos
  have hμ_pos := P.mu0_pos
  have hp_lt := P.hpMax_lt
  have hμ_lt := P.mu0_lt_one
  have hf_diff : (1 - P.mu0) ^ 2 / P.mu0 - (1 - P.pMax) ^ 2 / P.pMax =
      (P.pMax - P.mu0) * (1 - P.pMax * P.mu0) / (P.mu0 * P.pMax) := by
    field_simp [ne_of_gt hμ_pos, ne_of_gt hp_pos]
    ring
  have hprod_lt : 0 < 1 - P.pMax * P.mu0 := by nlinarith
  have hden_pos : 0 < P.mu0 * P.pMax := mul_pos hμ_pos hp_pos
  have hiff_div : P.sMin ≤ P.α * (1 - P.pMax) ^ 2 / P.pMax ↔
      (1 - P.mu0) ^ 2 / P.mu0 ≤ (1 - P.pMax) ^ 2 / P.pMax := by
    rw [hchar, mul_div_assoc, div_le_iff₀ hα_pos, mul_comm]
  rw [hiff_div]
  constructor
  · intro hle
    have hnonpos : (1 - P.mu0) ^ 2 / P.mu0 - (1 - P.pMax) ^ 2 / P.pMax ≤ 0 := by
      rw [hf_diff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod_lt.le) hden_pos.le
    linarith
  · intro hle
    have hnonpos : (P.pMax - P.mu0) * (1 - P.pMax * P.mu0) / (P.mu0 * P.pMax) ≤ 0 := by
      rw [← hf_diff]; linarith
    have hnum : (P.pMax - P.mu0) * (1 - P.pMax * P.mu0) ≤ 0 :=
      (div_nonpos_iff.mp hnonpos).resolve_left (fun h ↦ not_le.mpr hden_pos h.2) |>.1
    nlinarith

/-- **Eq. 4 (`main.tex:696`)**: under the optimal choices `p_max = λ_min / (1 + λ_min)` and
`s_min ≤ α * (1 - p_max)^2 / p_max`, the approximation constant simplifies to
`C = 2 * ((1 + α) / (1 - α)) * ((1 + λ_min) / λ_min)`. -/
theorem approxConst_eq_optimal (P : RPAPParams)
    (hp : P.pMax = optimalPMax P.α P.sMax)
    (hs : P.sMin ≤ P.α * (1 - P.pMax) ^ 2 / P.pMax) :
    P.approxConst = optimalApproxConst P.α P.sMax := by
  have hlam_eq : P.lambdaMin = lambdaMinFn P.α P.sMax := by
    rw [P.lambdaMin_eq, P.lambdaK_eq, P.kMin_eq, lambdaMinFn]
  have hlam_pos : 0 < lambdaMinFn P.α P.sMax :=
    lambdaMinFn_pos P.sMax P.hα_pos (by linarith [P.hα_le])
  have hmu0_ge : P.pMax ≤ P.mu0 := (mu0_ge_iff_sMin_le P).mpr hs
  have hprod_eq : (1 - P.pMax) * P.lambdaMin = P.pMax := by
    rw [hp, hlam_eq, optimalPMax]
    have h1 : 1 + lambdaMinFn P.α P.sMax ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1]
    ring
  have hmuMin_eq : P.muMin = P.pMax / 2 := by
    rw [P.muMin_eq, hprod_eq, min_eq_right hmu0_ge, min_self]
    ring
  rw [P.approxConst_eq, hmuMin_eq, hp, optimalPMax, optimalApproxConst]
  have hlam_ne : lambdaMinFn P.α P.sMax ≠ 0 := ne_of_gt hlam_pos
  have h1lam_ne : 1 + lambdaMinFn P.α P.sMax ≠ 0 := ne_of_gt (by linarith)
  have h1mα_ne : 1 - P.α ≠ 0 := ne_of_gt (by linarith [P.hα_le])
  field_simp [hlam_ne, h1lam_ne, h1mα_ne]

/-- **Eq. 5 (`main.tex:700`)**: in the general case `s_max = 1`,
`C = 2 * ((1 + α) / (1 - α)) * (1 + 2 / Q⁻¹(2, 1 - α))`. -/
theorem optimalApproxConst_sMax_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    optimalApproxConst α 1 =
      2 * ((1 + α) / (1 - α)) * (1 + 2 / poissonCDFInv 2 (1 - α)) := by
  unfold optimalApproxConst lambdaMinFn
  have hfl : (⌊(1 : ℝ) / 1⌋₊ : ℝ) + 1 = 2 := by norm_num
  rw [hfl]
  have hq : poissonCDFInv 2 (1 - α) ≠ 0 :=
    ne_of_gt (poissonCDFInv_pos two_pos (by linarith) (by linarith))
  field_simp [hq]
  ring

/-- Under the optimal parameter choices (Eqs. 2–3), every valid item's deterministic RPAP weight
is at most `1` (strictly `< 1` for minor and standard items, and `≤ 1` for confident items). -/
theorem rpap_weights_le_one_of_optimal (P : RPAPParams)
    (hp : P.pMax = optimalPMax P.α P.sMax)
    (hs : P.sMin ≤ P.α * (1 - P.pMax) ^ 2 / P.pMax)
    {x : BernoulliItem} (hx : x.s ≤ P.sMax) :
    (P.isConfident x → x.s ≤ 1) ∧
    (P.isMinor x → x.p * x.s / P.mu0 < 1) ∧
    (∀ k, P.isStandardIn k x → Real.log (1 / (1 - x.p)) / P.lambdaK k < 1) := by
  have hlam_eq : P.lambdaMin = lambdaMinFn P.α P.sMax := by
    rw [P.lambdaMin_eq, P.lambdaK_eq, P.kMin_eq, lambdaMinFn]
  have hlam_pos : 0 < lambdaMinFn P.α P.sMax :=
    lambdaMinFn_pos P.sMax P.hα_pos (by linarith [P.hα_le])
  have hmu0_ge : P.pMax ≤ P.mu0 := (mu0_ge_iff_sMin_le P).mpr hs
  refine ⟨fun _ ↦ x.hs_le, fun hmin ↦ ?_, fun k hstd ↦ ?_⟩
  · obtain ⟨hp_le, hs_le⟩ := (P.isMinor_iff x).mp hmin
    rw [div_lt_one P.mu0_pos]
    have hxs_lt : x.s < 1 := lt_of_le_of_lt hs_le (P.hsMin_lt.trans_le P.hsMax_le)
    calc x.p * x.s < x.p * 1 := mul_lt_mul_of_pos_left hxs_lt x.hp_pos
      _ = x.p := mul_one _
      _ ≤ P.pMax := hp_le
      _ ≤ P.mu0 := hmu0_ge
  · obtain ⟨hp_le, hs_gt, hfl⟩ := (P.isStandardIn_iff k x).mp hstd
    have hbnd := P.standard_index_bounds hs_gt hx
    rw [hfl] at hbnd
    rw [div_lt_one (P.lambdaK_pos k)]
    have h1mp_x : 0 < 1 - x.p := by linarith [P.hpMax_lt]
    have h1mp_max : 0 < 1 - P.pMax := by linarith [P.hpMax_lt]
    have hinv_le : 1 / (1 - x.p) ≤ 1 / (1 - P.pMax) :=
      one_div_le_one_div_of_le h1mp_max (by linarith)
    have hinv_opt : 1 / (1 - P.pMax) = 1 + P.lambdaMin := by
      rw [hp, hlam_eq, optimalPMax]
      have h1 : 1 + lambdaMinFn P.α P.sMax ≠ 0 := ne_of_gt (by linarith)
      field_simp [h1]
      ring
    have hlog_le : Real.log (1 / (1 - x.p)) ≤ P.lambdaMin := by
      calc Real.log (1 / (1 - x.p))
          ≤ Real.log (1 + P.lambdaMin) := by
            rw [← hinv_opt]
            exact Real.log_le_log (div_pos zero_lt_one h1mp_x) hinv_le
        _ ≤ P.lambdaMin := by
            have := Real.log_le_sub_one_of_pos (by linarith [P.lambdaMin_pos] : 0 < 1 + P.lambdaMin)
            linarith
    have hlam_k : P.lambdaMin * ((k : ℝ) + 1) ≤ P.lambdaK k :=
      (le_div_iff₀ (by positivity)).mp (lambdaMin_le_lambdaK_div P hbnd.1)
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : 1 ≤ k := P.kMin_pos.trans hbnd.1
      exact_mod_cast (Nat.add_le_add_right this 1)
    nlinarith [P.lambdaMin_pos]

/-- Explicit closed-form upper bound on `optimalApproxConst α sMax` for `α → 0⁺`, yielding the
exact `O(α ^ (-1 / (⌊1 / s_max⌋ + 1)))` asymptotic rate (Section 6.2, `main.tex:712`). -/
theorem optimalApproxConst_isBigO (sMax : ℝ) :
    (fun α : ℝ ↦ optimalApproxConst α sMax) =O[𝓝[>] 0]
      (fun α : ℝ ↦ α ^ (-(1 : ℝ) / ((⌊1 / sMax⌋₊ : ℝ) + 1))) := by
  set a : ℕ := ⌊1 / sMax⌋₊ + 1
  have ha : 1 ≤ a := Nat.le_add_left 1 _
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have ha_cast : ((⌊1 / sMax⌋₊ : ℝ) + 1) = (a : ℝ) := by push_cast [a]; ring
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  let C₀ : ℝ := 6 * (1 + (a : ℝ) / (a.factorial : ℝ) ^ ((1 : ℝ) / (a : ℝ)))
  refine IsBigO.of_bound C₀ ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with α hα
  have hα0 : 0 < α := hα.1
  have hα_half : α < 1 / 2 := hα.2
  have hα1 : α < 1 := by linarith
  have hlam_pos : 0 < lambdaMinFn α sMax := lambdaMinFn_pos sMax hα0 hα1
  have hq_lb : ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) ≤ poissonCDFInv (a : ℝ) (1 - α) :=
    poissonCDFInv_ge_rpow ha hα0 hα1
  have hq_pos : 0 < poissonCDFInv (a : ℝ) (1 - α) :=
    poissonCDFInv_pos ha_pos (by linarith) (by linarith)
  have hlam_eq : lambdaMinFn α sMax = poissonCDFInv (a : ℝ) (1 - α) / (a : ℝ) := by
    rw [lambdaMinFn, ha_cast]
  have hopt_nonneg : 0 ≤ optimalApproxConst α sMax := by
    rw [optimalApproxConst]
    exact mul_nonneg (mul_nonneg two_pos.le (div_nonneg (by linarith) (by linarith)))
      (div_nonneg (by linarith) hlam_pos.le)
  have hrhs_pos : 0 < α ^ (-(1 : ℝ) / (a : ℝ)) := Real.rpow_pos_of_pos hα0 _
  rw [ha_cast, Real.norm_eq_abs, abs_of_nonneg hopt_nonneg,
    Real.norm_eq_abs, abs_of_pos hrhs_pos]
  have hfrac : 2 * ((1 + α) / (1 - α)) ≤ 6 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  have h1_le_pow : 1 ≤ α ^ (-(1 : ℝ) / (a : ℝ)) := by
    have hneg : -(1 : ℝ) / (a : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) ha_pos.le
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1.le hneg
  have hinv_lam : (1 + lambdaMinFn α sMax) / lambdaMinFn α sMax ≤
      (1 + (a : ℝ) / (a.factorial : ℝ) ^ ((1 : ℝ) / (a : ℝ))) *
        α ^ (-(1 : ℝ) / (a : ℝ)) := by
    have hsplit : (1 + lambdaMinFn α sMax) / lambdaMinFn α sMax =
        1 + (a : ℝ) / poissonCDFInv (a : ℝ) (1 - α) := by
      rw [hlam_eq]
      field_simp [ne_of_gt hq_pos, ne_of_gt ha_pos]
      ring
    rw [hsplit]
    have hdiv_le : (a : ℝ) / poissonCDFInv (a : ℝ) (1 - α) ≤
        (a : ℝ) / ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) :=
      div_le_div_of_nonneg_left ha_pos.le (Real.rpow_pos_of_pos (mul_pos hfac_pos hα0) _) hq_lb
    have hrpow_split : ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) =
        (a.factorial : ℝ) ^ ((1 : ℝ) / (a : ℝ)) * α ^ ((1 : ℝ) / (a : ℝ)) :=
      Real.mul_rpow hfac_pos.le hα0.le
    have hneg_pow : (α ^ ((1 : ℝ) / (a : ℝ)))⁻¹ = α ^ (-(1 : ℝ) / (a : ℝ)) := by
      rw [← Real.rpow_neg hα0.le, neg_div]
    have hdiv_eq : (a : ℝ) / ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) =
        ((a : ℝ) / (a.factorial : ℝ) ^ ((1 : ℝ) / (a : ℝ))) * α ^ (-(1 : ℝ) / (a : ℝ)) := by
      rw [hrpow_split, div_mul_eq_div_div, div_eq_mul_inv, hneg_pow]
    linarith
  rw [optimalApproxConst]
  calc 2 * ((1 + α) / (1 - α)) * ((1 + lambdaMinFn α sMax) / lambdaMinFn α sMax)
      ≤ 6 * ((1 + (a : ℝ) / (a.factorial : ℝ) ^ ((1 : ℝ) / (a : ℝ))) *
          α ^ (-(1 : ℝ) / (a : ℝ))) :=
        mul_le_mul hfrac hinv_lam (div_nonneg (by linarith) hlam_pos.le) (by norm_num)
    _ = C₀ * α ^ (-(1 : ℝ) / (a : ℝ)) := by ring

/-- General case (`s_max = 1`, `main.tex:714`): `C*(α, 1) = O(α ^ (-1 / 2))` as `α → 0⁺`. -/
theorem optimalApproxConst_general_isBigO :
    (fun α : ℝ ↦ optimalApproxConst α 1) =O[𝓝[>] 0] (fun α : ℝ ↦ (Real.sqrt α)⁻¹) := by
  have h := optimalApproxConst_isBigO 1
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hfl : (⌊(1 : ℝ) / 1⌋₊ : ℝ) + 1 = 2 := by norm_num
  rw [hfl, neg_div, Real.rpow_neg (le_of_lt hα), ← Real.sqrt_eq_rpow]

end Papers.arxiv_2308_13512
