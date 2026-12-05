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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Sharpness and Extremal Constructions for Bernoulli Decoupling Inequalities

This module formalizes the sharpness constructions, asymptotic constant limits, and dimension
dependence bounds in Section 2 ("The Bernoulli case") of Aryeh Kontorovich,
*Decoupling Maximal Inequalities* (`arXiv:2302.14150`):

1. **Optimality of Pinelis's constant $\mathrm{e}/(\mathrm{e} - 1)$**: mutually exclusive
   Bernoulli indicators `pinelisExtremalVar` on the uniform space `pinelisExtremalMeasure` satisfy
   $X_i \sim \mathrm{Bernoulli}(1/n)$ and $\mathbb{P}(\sum_i X_i = 1) = 1$, whereas an independent
   copy satisfies $\mathbb{P}(\sum_i \tilde X_i > 0) = 1 - (1 - 1/n)^n \to 1 - \mathrm{e}^{-1}$,
   refuting any upper decoupling constant smaller than $\mathrm{e}/(\mathrm{e} - 1)$.
2. **Dimension-$n$ barrier without pairwise independence and universal $|\iota|$ upper bound**:
   comonotone Bernoulli variables `comonotoneBernoulliVar` give
   $\mathbb{P}(\sum_i \tilde X_i > 0) / \mathbb{P}(\sum_i X_i > 0) = (1 - (1 - \varepsilon)^n) /
   \varepsilon \to n$ as $\varepsilon \to 0^+$, ruling out any positive dimension-free lower
   decoupling constant without dependence assumptions, while matching expectations always enforce
   $\mathbb{E}\max_i \tilde X_i \le |\iota| \mathbb{E}\max_i X_i$.
3. **Kontorovich's extremal pairwise-independent weight-$0$/$2$ distribution**: the measure
   `kontorovichPairwiseMeasure` on `Fin n → Bool` supported on weight-$0$ and weight-$2$ tuples
   makes the coordinate indicators `kontorovichPairwiseVar` pairwise independent (and not mutually
   independent for $n \ge 3$) with marginal parameter $1/(n - 1)$ and ratio converging to
   $\mathrm{e} / (2(\mathrm{e} - 1))$, refuting any pairwise-independent lower decoupling constant
   larger than $\mathrm{e} / (2(\mathrm{e} - 1))$.

## Main declarations

* `Papers.«arxiv-2302.14150».pinelisExtremalMeasure`: uniform probability measure on `Fin n`.
* `Papers.«arxiv-2302.14150».pinelisExtremalVar`: mutually exclusive indicator variables on
  `Fin n`.
* `Papers.«arxiv-2302.14150».hasLaw_pinelisExtremalVar`: marginal `Ber(1, 0, 1/n)` law of
  `pinelisExtremalVar`.
* `Papers.«arxiv-2302.14150».sum_pinelisExtremalVar`: pointwise identity $\sum_i X_i = 1$.
* `Papers.«arxiv-2302.14150».pinelisExtremalMeasure_real_sum_eq_one` and
  `Papers.«arxiv-2302.14150».pinelisExtremalMeasure_real_sum_pos`: probability-$1$ positivity of
  the sum.
* `Papers.«arxiv-2302.14150».measureReal_pi_bernoulliInvNat_sum_pos`: independent copy tail
  formula $1 - (1 - 1/n)^n$.
* `Papers.«arxiv-2302.14150».tendsto_one_sub_inv_nat_pow_pos` and
  `Papers.«arxiv-2302.14150».tendsto_inv_one_sub_inv_nat_pow`: asymptotic limits
  $1 - \mathrm{e}^{-1}$ and $\mathrm{e}/(\mathrm{e} - 1)$.
* `Papers.«arxiv-2302.14150».exists_bernoulli_gt_mul_of_lt_exp_div_sub_one`: optimality of
  Pinelis's upper constant $\mathrm{e}/(\mathrm{e} - 1)$.
* `Papers.«arxiv-2302.14150».comonotoneBernoulliVar` and
  `Papers.«arxiv-2302.14150».hasLaw_comonotoneBernoulliVar`: comonotone Bernoulli family on `Bool`.
* `Papers.«arxiv-2302.14150».bernoulliMeasure_real_comonotoneBernoulliVar_all_one`,
  `Papers.«arxiv-2302.14150».bernoulliMeasure_real_comonotoneBernoulliVar_all_zero`,
  `Papers.«arxiv-2302.14150».bernoulliMeasure_real_comonotoneBernoulliVar_sum_pos`, and
  `Papers.«arxiv-2302.14150».tendsto_comonotone_indep_ratio`: comonotone joint probabilities,
  tail probability, and limit $n$.
* `Papers.«arxiv-2302.14150».not_exists_pos_dimFree_bernoulli_lower_bound`: impossibility of a
  positive dimension-free lower decoupling constant without independence assumptions.
* `Papers.«arxiv-2302.14150».integral_finsetSup'_le_card_mul_of_integral_eq` and
  `Papers.«arxiv-2302.14150».measureReal_sum_pos_le_card_mul_of_hasLaw_bernoulliMeasure`:
  universal factor-$|\iota|$ upper bound.
* `Papers.«arxiv-2302.14150».boolHammingWeight`,
  `Papers.«arxiv-2302.14150».kontorovichPairwiseVar`, and
  `Papers.«arxiv-2302.14150».kontorovichPairwiseMeasure`: Kontorovich's weight-$0$/$2$
  distribution.
* `Papers.«arxiv-2302.14150».isProbabilityMeasure_kontorovichPairwiseMeasure`,
  `Papers.«arxiv-2302.14150».hasLaw_kontorovichPairwiseVar`,
  `Papers.«arxiv-2302.14150».pairwise_indepFun_kontorovichPairwiseVar`, and
  `Papers.«arxiv-2302.14150».not_iIndepFun_kontorovichPairwiseVar`: probability, marginal,
  pairwise independence, and non-mutual-independence properties.
* `Papers.«arxiv-2302.14150».kontorovichPairwiseMeasure_real_sum_eq_zero`,
  `Papers.«arxiv-2302.14150».kontorovichPairwiseMeasure_real_sum_eq_two`, and
  `Papers.«arxiv-2302.14150».kontorovichPairwiseMeasure_real_sum_pos`: exact distribution of
  $Z = \sum X_i$.
* `Papers.«arxiv-2302.14150».tendsto_kontorovichPairwise_indep_pos`,
  `Papers.«arxiv-2302.14150».tendsto_kontorovichPairwise_ratio`, and
  `Papers.«arxiv-2302.14150».exists_pairwise_bernoulli_lt_mul_of_gt_half_exp_div_sub_one`:
  asymptotic limit $\mathrm{e}/(2(\mathrm{e} - 1))$ and upper barrier on the optimal
  pairwise-independent constant.

## Source correspondence

* Section 2, "Decoupling from above" (`main.tex`, lines 388–395): `pinelisExtremalMeasure`,
  `pinelisExtremalVar`, `hasLaw_pinelisExtremalVar`, `measureReal_pi_bernoulliInvNat_sum_pos`,
  `tendsto_inv_one_sub_inv_nat_pow`, `exists_bernoulli_gt_mul_of_lt_exp_div_sub_one`.
* Section 2, "Decoupling from below" (`main.tex`, lines 409–448): `comonotoneBernoulliVar`,
  `bernoulliMeasure_real_comonotoneBernoulliVar_all_one`,
  `bernoulliMeasure_real_comonotoneBernoulliVar_all_zero`,
  `tendsto_comonotone_indep_ratio`, `not_exists_pos_dimFree_bernoulli_lower_bound`,
  `integral_finsetSup'_le_card_mul_of_integral_eq`,
  `measureReal_sum_pos_le_card_mul_of_hasLaw_bernoulliMeasure`.
* Section 2, post-`prop:main` extremal remark (`main.tex`, lines 584–609): `boolHammingWeight`,
  `kontorovichPairwiseVar`, `kontorovichPairwiseMeasure`,
  `pairwise_indepFun_kontorovichPairwiseVar`, `not_iIndepFun_kontorovichPairwiseVar`,
  `kontorovichPairwiseMeasure_real_sum_pos`, `tendsto_kontorovichPairwise_ratio`,
  `exists_pairwise_bernoulli_lt_mul_of_gt_half_exp_div_sub_one`.
-/

public section

namespace Papers.arxiv_2302_14150

open Filter MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Topology

/-! ### Private auxiliary lemmas -/

private lemma bernoulliSharp_measureReal_pi_bernoulli_sum_pos {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    (Measure.pi (fun i ↦ Ber((1 : ℝ), 0, p i))).real {x : ι → ℝ | 0 < ∑ i, x i} =
      1 - ∏ i, (1 - (p i : ℝ)) := by
  let μ : ι → Measure ℝ := fun i ↦ Ber((1 : ℝ), 0, p i)
  let Q : Measure (ι → ℝ) := Measure.pi μ
  let B : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Iic (0 : ℝ)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have h_ae_nonneg : ∀ᵐ x ∂Q, ∀ i : ι, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have hμi : μ i (Set.Iio (0 : ℝ)) = 0 := by
      exact bernoulliMeasure_apply_of_notMem_of_notMem (p i) measurableSet_Iio
        (by norm_num) (by norm_num)
    have hQi : ∀ᵐ t ∂(μ i), 0 ≤ t := by
      rw [ae_iff]
      change μ i {t : ℝ | ¬ 0 ≤ t} = 0
      simp only [not_le]
      exact hμi
    exact (Measure.quasiMeasurePreserving_eval μ i).ae hQi
  have h_eq_ae : ({x : ι → ℝ | 0 < ∑ i, x i} : Set (ι → ℝ)) =ᵐ[Q] Bᶜ := by
    filter_upwards [h_ae_nonneg] with x hx
    simp only [Set.mem_compl_iff, B, Set.mem_univ_pi, Set.mem_Iic, not_forall, not_le]
    have h := Finset.sum_pos_iff_of_nonneg (s := Finset.univ) (fun i _ ↦ hx i)
    simp only [Finset.mem_univ, true_and] at h
    exact h
  have hQ_B : Q.real B = ∏ i, (1 - (p i : ℝ)) := by
    have hQB_enn : Q B = ∏ i, μ i (Set.Iic (0 : ℝ)) := Measure.pi_pi μ _
    rw [measureReal_def, hQB_enn, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Ber((1 : ℝ), 0, p i)).real (Set.Iic (0 : ℝ)) = 1 - (p i : ℝ)
    exact bernoulliMeasure_real_apply_of_notMem_of_mem (p i) measurableSet_Iic
      (by norm_num) (by norm_num)
  rw [measureReal_congr h_eq_ae, probReal_compl_eq_one_sub hB_meas, hQ_B]

private lemma bernoulliSharp_one_div_one_sub_exp_neg_one :
    1 / (1 - Real.exp (-1)) = Real.exp 1 / (Real.exp 1 - 1) := by
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hexp1 : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  rw [Real.exp_neg]
  field_simp

private lemma bernoulliSharp_exp_neg_one_sub_ne_zero : 1 - Real.exp (-1) ≠ 0 :=
  sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)).ne'

/-! ### 1. Optimality of Pinelis's constant $\mathrm{e}/(\mathrm{e} - 1)$ -/

/-- The uniform measure on `Fin n` assigning mass `1 / n` to each point `k : Fin n`. For `n ≠ 0`
this is a probability measure supporting mutually exclusive Bernoulli random variables with
marginal parameter `1 / n`. -/
noncomputable def pinelisExtremalMeasure (n : ℕ) : Measure (Fin n) :=
  (1 / (n : ℝ≥0∞)) • ∑ k : Fin n, Measure.dirac k

/-- Definitional expansion of `pinelisExtremalMeasure`. -/
theorem pinelisExtremalMeasure_def (n : ℕ) :
    pinelisExtremalMeasure n = (1 / (n : ℝ≥0∞)) • ∑ k : Fin n, Measure.dirac k := by
  rfl

@[simp, grind =]
theorem pinelisExtremalMeasure_singleton {n : ℕ} (k : Fin n) :
    pinelisExtremalMeasure n {k} = 1 / (n : ℝ≥0∞) := by
  simp [pinelisExtremalMeasure_def]

@[simp, grind =]
theorem pinelisExtremalMeasure_real_singleton {n : ℕ} (k : Fin n) :
    (pinelisExtremalMeasure n).real {k} = 1 / (n : ℝ) := by
  rw [measureReal_def, pinelisExtremalMeasure_singleton]
  simp

/-- For nonzero `n`, `pinelisExtremalMeasure n` is a probability measure on `Fin n`. -/
instance instIsProbabilityMeasurePinelisExtremalMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (pinelisExtremalMeasure n) := by
  refine ⟨?_⟩
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  simp [pinelisExtremalMeasure_def, one_div, ENNReal.inv_mul_cancel hn0 hntop]

/-- Mutually exclusive `{0, 1}`-valued random variables on `Fin n`, where coordinate `i` equals `1`
at sample point `k = i` and `0` otherwise. -/
def pinelisExtremalVar (n : ℕ) (i k : Fin n) : ℝ :=
  if k = i then 1 else 0

/-- Definitional expansion of `pinelisExtremalVar`. -/
theorem pinelisExtremalVar_def (n : ℕ) (i k : Fin n) :
    pinelisExtremalVar n i k = if k = i then 1 else 0 := by
  rfl

@[simp, grind =]
theorem pinelisExtremalVar_apply (n : ℕ) (i k : Fin n) :
    pinelisExtremalVar n i k = if k = i then 1 else 0 := by
  rfl

/-- Under `pinelisExtremalMeasure n`, each coordinate `pinelisExtremalVar n i` has Bernoulli law
`Ber(1, 0, 1 / n)`. -/
theorem hasLaw_pinelisExtremalVar {n : ℕ} [NeZero n] (i : Fin n) :
    HasLaw (pinelisExtremalVar n i)
      Ber((1 : ℝ), 0, ⟨1 / (n : ℝ),
        unitInterval.div_mem zero_le_one (Nat.cast_nonneg n) (Nat.one_le_cast.mpr (NeZero.pos n))⟩)
      (pinelisExtremalMeasure n) := by
  have hind : pinelisExtremalVar n i = ({i} : Set (Fin n)).indicator (1 : Fin n → ℝ) := by
    ext k
    simp [Set.indicator]
  let p₀ : unitInterval :=
    ⟨(pinelisExtremalMeasure n).real {i}, by simp [-pinelisExtremalMeasure_real_singleton]⟩
  have hp₀ : p₀ = ⟨1 / (n : ℝ),
      unitInterval.div_mem zero_le_one (Nat.cast_nonneg n)
        (Nat.one_le_cast.mpr (NeZero.pos n))⟩ :=
    Subtype.ext (pinelisExtremalMeasure_real_singleton i)
  rw [hind, ← hp₀]
  exact hasLaw_indicator_one_bernoulliMeasure (P := pinelisExtremalMeasure n) (M := ℝ)
    (MeasurableSet.of_discrete.nullMeasurableSet (s := ({i} : Set (Fin n))))

/-- At every sample point `k : Fin n`, the sum of `pinelisExtremalVar n i k` over `i` equals `1`. -/
theorem sum_pinelisExtremalVar {n : ℕ} (k : Fin n) :
    ∑ i : Fin n, pinelisExtremalVar n i k = 1 := by
  simp

/-- Under `pinelisExtremalMeasure n` (`n ≠ 0`), the sum of `pinelisExtremalVar n` equals `1` with
probability `1`. -/
theorem pinelisExtremalMeasure_real_sum_eq_one {n : ℕ} [NeZero n] :
    (pinelisExtremalMeasure n).real {k : Fin n | ∑ i, pinelisExtremalVar n i k = 1} = 1 := by
  have huniv : {k : Fin n | ∑ i, pinelisExtremalVar n i k = 1} = Set.univ := by
    ext k
    simp
  rw [huniv, probReal_univ]

/-- Under `pinelisExtremalMeasure n` (`n ≠ 0`), the sum of `pinelisExtremalVar n` is strictly
positive with probability `1`. -/
theorem pinelisExtremalMeasure_real_sum_pos {n : ℕ} [NeZero n] :
    (pinelisExtremalMeasure n).real {k : Fin n | 0 < ∑ i, pinelisExtremalVar n i k} = 1 := by
  have huniv : {k : Fin n | 0 < ∑ i, pinelisExtremalVar n i k} = Set.univ := by
    ext k
    simp
  rw [huniv, probReal_univ]

/-- For `n` independent `Ber(1, 0, 1 / n)` random variables on the product space `Fin n → ℝ`, the
probability that their sum is strictly positive equals `1 - (1 - 1 / n) ^ n`. -/
theorem measureReal_pi_bernoulliInvNat_sum_pos {n : ℕ} [NeZero n] :
    (Measure.pi (fun _ : Fin n ↦
      Ber((1 : ℝ), 0, ⟨1 / (n : ℝ),
        unitInterval.div_mem zero_le_one (Nat.cast_nonneg n)
          (Nat.one_le_cast.mpr (NeZero.pos n))⟩))).real
      {x : Fin n → ℝ | 0 < ∑ i, x i} = 1 - (1 - 1 / (n : ℝ)) ^ n := by
  rw [bernoulliSharp_measureReal_pi_bernoulli_sum_pos]
  simp

/-- As `n → ∞`, `1 - (1 - 1 / n) ^ n` converges to `1 - exp (-1)`. -/
theorem tendsto_one_sub_inv_nat_pow_pos :
    Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / (n : ℝ)) ^ n) atTop (nhds (1 - Real.exp (-1))) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) atTop (nhds (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1)
  exact tendsto_const_nhds.sub hpow

/-- As `n → ∞`, `1 / (1 - (1 - 1 / n) ^ n)` converges to Pinelis's constant `e / (e - 1)`. -/
theorem tendsto_inv_one_sub_inv_nat_pow :
    Tendsto (fun n : ℕ ↦ 1 / (1 - (1 - 1 / (n : ℝ)) ^ n)) atTop
      (nhds (Real.exp 1 / (Real.exp 1 - 1))) := by
  rw [← bernoulliSharp_one_div_one_sub_exp_neg_one]
  exact tendsto_const_nhds.div tendsto_one_sub_inv_nat_pow_pos
    bernoulliSharp_exp_neg_one_sub_ne_zero

/-- Optimality of Pinelis's constant `e / (e - 1)`: for every `c < e / (e - 1)`, there exist a
positive dimension `n`, a family of Bernoulli random variables `X` on `(Ω, P)`, and a mutually
independent copy `X'` on `(Ω', Q)` with matching marginal parameters such that
`0 < Q.real {ω' | 0 < ∑ i, X' i ω'}` and
`c * Q.real {ω' | 0 < ∑ i, X' i ω'} < P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem exists_bernoulli_gt_mul_of_lt_exp_div_sub_one {c : ℝ}
    (hc : c < Real.exp 1 / (Real.exp 1 - 1)) :
    ∃ (n : ℕ) (_ : 0 < n) (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (p : Fin n → unitInterval) (X : Fin n → Ω → ℝ) (X' : Fin n → Ω' → ℝ),
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) ∧
      (∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) ∧
      iIndepFun X' Q ∧
      0 < Q.real {ω' | 0 < ∑ i, X' i ω'} ∧
      c * Q.real {ω' | 0 < ∑ i, X' i ω'} < P.real {ω | 0 < ∑ i, X i ω} := by
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ c < 1 / (1 - (1 - 1 / (n : ℝ)) ^ n) :=
    (eventually_ge_atTop 2).and
      (tendsto_inv_one_sub_inv_nat_pow.eventually (Ioi_mem_nhds hc))
  obtain ⟨n, hn2, hcn⟩ := hev.exists
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let q : unitInterval :=
    ⟨1 / (n : ℝ), unitInterval.div_mem zero_le_one (Nat.cast_nonneg n)
      (Nat.one_le_cast.mpr hn_pos)⟩
  let P : Measure (Fin n) := pinelisExtremalMeasure n
  let Q : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)
  let X : Fin n → Fin n → ℝ := pinelisExtremalVar n
  let X' : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  refine ⟨n, hn_pos, Fin n, Fin n → ℝ, inferInstance, inferInstance, P, Q, inferInstance,
    inferInstance, fun _ ↦ q, X, X', fun i ↦ hasLaw_pinelisExtremalVar i,
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) i).hasLaw,
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id), ?_⟩
  have hQ_val : Q.real {ω' | 0 < ∑ i, X' i ω'} = 1 - (1 - 1 / (n : ℝ)) ^ n :=
    measureReal_pi_bernoulliInvNat_sum_pos
  have hP_val : P.real {ω | 0 < ∑ i, X i ω} = 1 :=
    pinelisExtremalMeasure_real_sum_pos
  have hden_pos : 0 < 1 - (1 - 1 / (n : ℝ)) ^ n := by
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [sub_nonneg]
      exact div_le_one_of_le₀ this (Nat.cast_nonneg n)
    have h2 : 1 - 1 / (n : ℝ) < 1 := sub_lt_self 1 (by positivity)
    exact sub_pos.mpr (pow_lt_one₀ h1 h2 hn_pos.ne')
  refine ⟨hQ_val ▸ hden_pos, ?_⟩
  rw [hQ_val, hP_val]
  exact (lt_div_iff₀ hden_pos).mp hcn

/-! ### 2. Dimension-$n$ barrier without pairwise independence and universal $|\iota|$ bound -/

/-- Comonotone `{0, 1}`-valued random variables on `Bool`, where all `n` coordinates equal `1` at
`true` and `0` at `false`. -/
def comonotoneBernoulliVar (n : ℕ) : Fin n → Bool → ℝ :=
  fun _ b ↦ if b then 1 else 0

/-- Definitional expansion of `comonotoneBernoulliVar`. -/
theorem comonotoneBernoulliVar_def (n : ℕ) (i : Fin n) (b : Bool) :
    comonotoneBernoulliVar n i b = if b then 1 else 0 := by
  rfl

@[simp, grind =]
theorem comonotoneBernoulliVar_apply (n : ℕ) (i : Fin n) (b : Bool) :
    comonotoneBernoulliVar n i b = if b then 1 else 0 := by
  rfl

/-- Under `Ber(true, false, ε)`, each coordinate of `comonotoneBernoulliVar n` has law
`Ber(1, 0, ε)`. -/
theorem hasLaw_comonotoneBernoulliVar {n : ℕ} (i : Fin n) (ε : unitInterval) :
    HasLaw (comonotoneBernoulliVar n i) Ber((1 : ℝ), 0, ε) Ber(true, false, ε) :=
  ⟨by fun_prop, by simp⟩

/-- For nonzero `n`, all coordinates of `comonotoneBernoulliVar n` equal `1` simultaneously under
`Ber(true, false, ε)` with probability `ε`. -/
theorem bernoulliMeasure_real_comonotoneBernoulliVar_all_one {n : ℕ} [NeZero n]
    (ε : unitInterval) :
    (Ber(true, false, ε)).real {b : Bool | ∀ i : Fin n, comonotoneBernoulliVar n i b = 1} =
      (ε : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem ε MeasurableSet.of_discrete
    (by simp) (fun h ↦ by simpa using h ⟨0, NeZero.pos n⟩)

/-- For nonzero `n`, all coordinates of `comonotoneBernoulliVar n` equal `0` simultaneously under
`Ber(true, false, ε)` with probability `1 - ε`. -/
theorem bernoulliMeasure_real_comonotoneBernoulliVar_all_zero {n : ℕ} [NeZero n]
    (ε : unitInterval) :
    (Ber(true, false, ε)).real {b : Bool | ∀ i : Fin n, comonotoneBernoulliVar n i b = 0} =
      1 - (ε : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem ε MeasurableSet.of_discrete
    (fun h ↦ by simpa using h ⟨0, NeZero.pos n⟩) (by simp)

/-- For nonzero `n`, the sum of `comonotoneBernoulliVar n` under `Ber(true, false, ε)` is strictly
positive with probability `ε`. -/
theorem bernoulliMeasure_real_comonotoneBernoulliVar_sum_pos {n : ℕ} [NeZero n]
    (ε : unitInterval) :
    (Ber(true, false, ε)).real {b : Bool | 0 < ∑ i : Fin n, comonotoneBernoulliVar n i b} =
      (ε : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact bernoulliMeasure_real_apply_of_mem_of_notMem ε MeasurableSet.of_discrete
    (by simpa using hn) (by simp)

/-- As `ε → 0⁺`, the ratio `(1 - (1 - ε) ^ n) / ε` between the independent and comonotone tail
probabilities converges to `n`. -/
theorem tendsto_comonotone_indep_ratio (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ (1 - (1 - ε) ^ n) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (n : ℝ)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ n) (n : ℝ) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1 : ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (h1.fun_pow n)
    convert h2 using 1
    ring
  simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero_right

/-- No positive dimension-free lower decoupling constant holds for general dependent Bernoulli
families: for every `c₀ > 0`, it is false that `c₀ * Q(∑ X' > 0) ≤ P(∑ X > 0)` holds uniformly
across all dimensions `n > 0` and all Bernoulli couplings `(X, X')` with `X'` mutually
independent. -/
theorem not_exists_pos_dimFree_bernoulli_lower_bound {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ ∀ (n : ℕ), 0 < n →
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (p : Fin n → unitInterval) (X : Fin n → Ω → ℝ) (X' : Fin n → Ω' → ℝ),
        (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) →
        (∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) →
        iIndepFun X' Q →
        c₀ * Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ P.real {ω | 0 < ∑ i, X i ω} := by
  intro h
  let n : ℕ := Nat.floor (1 / c₀) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hnc₀ : 1 / c₀ < (n : ℝ) := by
    change 1 / c₀ < ((Nat.floor (1 / c₀) + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one (1 / c₀)
  have hIoo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (0 < ε ∧ ε < 1) ∧ 1 / c₀ < (1 - (1 - ε) ^ n) / ε :=
    hIoo.and ((tendsto_comonotone_indep_ratio n).eventually (Ioi_mem_nhds hnc₀))
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  obtain ⟨ε, ⟨hε0, hε1⟩, hratio⟩ := hev.exists
  let q : unitInterval := ⟨ε, hε0.le, hε1.le⟩
  let P : Measure Bool := Ber(true, false, q)
  let Q : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)
  let X : Fin n → Bool → ℝ := comonotoneBernoulliVar n
  let X' : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  have hle := h n hn_pos Bool (Fin n → ℝ) P Q (fun _ ↦ q) X X'
    (fun i ↦ hasLaw_comonotoneBernoulliVar i q)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) i).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
  have hP_val : P.real {b | 0 < ∑ i, X i b} = ε :=
    bernoulliMeasure_real_comonotoneBernoulliVar_sum_pos q
  have hQ_val : Q.real {x | 0 < ∑ i, X' i x} = 1 - (1 - ε) ^ n := by
    simpa [Q, X', q] using bernoulliSharp_measureReal_pi_bernoulli_sum_pos (fun _ : Fin n ↦ q)
  rw [hP_val, hQ_val] at hle
  have h1 : 1 / c₀ * ε < 1 - (1 - ε) ^ n := (lt_div_iff₀ hε0).mp hratio
  have h2 : c₀ * (1 / c₀ * ε) < c₀ * (1 - (1 - ε) ^ n) := mul_lt_mul_of_pos_left h1 hc₀
  have h3 : c₀ * (1 / c₀ * ε) = ε := by
    field_simp
  linarith

private lemma bernoulliSharp_integrable_finsetSup' {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Integrable (X i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hX a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hcons : ∀ ω, (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
        (fun i ↦ X i ω) = max (X a ω) (t.sup' ht (fun i ↦ X i ω)) := fun ω ↦
      Finset.sup'_cons ht _
    simp_rw [hcons]
    exact (hX a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hX i (Finset.mem_cons_of_mem hi))

/-- Universal factor-`|ι|` upper bound for finite maxima: if `X'` is almost everywhere
nonnegative under `Q` and `X`, `X'` are integrable families on `(Ω, P)` and `(Ω', Q)` with equal
coordinatewise expectations, then the expected maximum of `X'` is at most `Fintype.card ι` times
the expected maximum of `X`. -/
theorem integral_finsetSup'_le_card_mul_of_integral_eq
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {Q : Measure Ω'} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX'_nn : ∀ i, 0 ≤ᵐ[Q] X' i)
    (hX_int : ∀ i, Integrable (X i) P)
    (hX'_int : ∀ i, Integrable (X' i) Q)
    (h_mean : ∀ i, ∫ ω', X' i ω' ∂Q = ∫ ω, X i ω ∂P) :
    (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q) ≤
      (Fintype.card ι : ℝ) *
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  have hsup_X : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) P :=
    bernoulliSharp_integrable_finsetSup' Finset.univ_nonempty fun i _ ↦ hX_int i
  have hsup_X' : Integrable (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω')) Q :=
    bernoulliSharp_integrable_finsetSup' Finset.univ_nonempty fun i _ ↦ hX'_int i
  have h_ae_le_sum : (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω')) ≤ᵐ[Q]
      fun ω' ↦ ∑ i : ι, X' i ω' := by
    have hall : ∀ᵐ ω' ∂Q, ∀ i : ι, 0 ≤ X' i ω' := ae_all_iff.mpr hX'_nn
    filter_upwards [hall] with ω' hω'
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ hω' j) (Finset.mem_univ i)
  calc
    (∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X' i ω') ∂Q)
      ≤ ∫ ω', ∑ i : ι, X' i ω' ∂Q :=
        integral_mono_ae hsup_X' (integrable_finsetSum _ fun i _ ↦ hX'_int i) h_ae_le_sum
    _ = ∑ i : ι, ∫ ω', X' i ω' ∂Q :=
        integral_finsetSum Finset.univ fun i _ ↦ hX'_int i
    _ = ∑ i : ι, ∫ ω, X i ω ∂P :=
        Finset.sum_congr rfl fun i _ ↦ h_mean i
    _ ≤ ∑ _i : ι, ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) ∂P := by
        refine Finset.sum_le_sum fun i _ ↦ integral_mono (hX_int i) hsup_X fun ω ↦ ?_
        exact Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_univ i)
    _ = (Fintype.card ι : ℝ) *
          ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
        simp

private lemma bernoulliSharp_integral_finsetSup'_eq_measureReal_sum_pos
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ι → unitInterval} {X : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P) =
      P.real {ω | 0 < ∑ i, X i ω} := by
  have h01 : ∀ᵐ ω ∂P, ∀ i : ι, X i ω = 0 ∨ X i ω = 1 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hmeas : MeasurableSet ({(0 : ℝ), 1}ᶜ : Set ℝ) :=
      ((measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)).compl
    have heq := (hX i).measure_eq (p := fun t : ℝ ↦ t ∉ ({(0 : ℝ), 1} : Set ℝ)) hmeas
    simpa [or_comm] using heq.trans
      (bernoulliMeasure_apply_of_notMem_of_notMem (p i) hmeas (by simp) (by simp))
  let s : Set Ω := {ω | 0 < ∑ i, X i ω}
  have hs : NullMeasurableSet s P := by
    have hsum : AEMeasurable (fun ω ↦ ∑ i : ι, X i ω) P :=
      Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hX i).aemeasurable
    exact hsum.nullMeasurable measurableSet_Ioi
  have hae_eq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) =ᵐ[P]
      s.indicator (1 : Ω → ℝ) := by
    filter_upwards [h01] with ω hω
    by_cases hex : ∃ i : ι, X i ω = 1
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) = 1 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
          rcases hω i with h0 | h1 <;> linarith
        · exact hi₀ ▸ Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ i₀)
      have hpos : 0 < ∑ i : ι, X i ω := by
        refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, by linarith⟩
        rcases hω i with h0 | h1 <;> linarith
      simp [s, hsup1, hpos]
    · push Not at hex
      have hall0 : ∀ i : ι, X i ω = 0 := fun i ↦ (hω i).resolve_right (hex i)
      simp [s, hall0]
  rw [integral_congr_ae hae_eq]
  have hind_law := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℝ) hs
  rw [hind_law.integral_eq, integral_bernoulliMeasure]
  simp [s]

/-- For any two finite families `X` and `X'` of Bernoulli random variables with matching marginal
parameters `p : ι → unitInterval` (without any independence hypothesis on either family),
`Q.real {ω' | 0 < ∑ i, X' i ω'} ≤ Fintype.card ι * P.real {ω | 0 < ∑ i, X i ω}`. -/
theorem measureReal_sum_pos_le_card_mul_of_hasLaw_bernoulliMeasure
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} {p : ι → unitInterval}
    {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P)
    (hX' : ∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) :
    Q.real {ω' | 0 < ∑ i, X' i ω'} ≤
      (Fintype.card ι : ℝ) * P.real {ω | 0 < ∑ i, X i ω} := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  · have : IsProbabilityMeasure P := (hX (Classical.arbitrary ι)).isProbabilityMeasure
    have : IsProbabilityMeasure Q := (hX' (Classical.arbitrary ι)).isProbabilityMeasure
    rw [← bernoulliSharp_integral_finsetSup'_eq_measureReal_sum_pos hX,
      ← bernoulliSharp_integral_finsetSup'_eq_measureReal_sum_pos hX']
    refine integral_finsetSup'_le_card_mul_of_integral_eq ?_ ?_ ?_ ?_
    · intro i
      rw [Filter.EventuallyLE, ae_iff]
      have hmeas : MeasurableSet (Set.Iio (0 : ℝ)) := measurableSet_Iio
      have heq := (hX' i).measure_eq (p := fun t : ℝ ↦ t < 0) hmeas
      simpa [not_le] using heq.trans
        (bernoulliMeasure_apply_of_notMem_of_notMem (p i) hmeas (by norm_num) (by norm_num))
    · exact fun i ↦ (hX i).integrable (integrable_bernoulliMeasure 1 0 (p i) id)
    · exact fun i ↦ (hX' i).integrable (integrable_bernoulliMeasure 1 0 (p i) id)
    · intro i
      rw [(hX' i).integral_eq, (hX i).integral_eq]

/-! ### 3. Kontorovich's extremal pairwise-independent weight-$0$/$2$ distribution -/

/-- Hamming weight of a Boolean tuple `ω : Fin n → Bool`, counting the coordinates `i : Fin n`
where `ω i = true`. -/
def boolHammingWeight {n : ℕ} (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ω i = true).card

/-- Definitional expansion of `boolHammingWeight`. -/
theorem boolHammingWeight_def {n : ℕ} (ω : Fin n → Bool) :
    boolHammingWeight ω = (Finset.univ.filter fun i : Fin n ↦ ω i = true).card := by
  rfl

@[simp, grind =]
theorem boolHammingWeight_const_false (n : ℕ) :
    boolHammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [boolHammingWeight_def]

@[simp, grind =]
theorem boolHammingWeight_eq_zero_iff {n : ℕ} {ω : Fin n → Bool} :
    boolHammingWeight ω = 0 ↔ ω = fun _ ↦ false := by
  rw [boolHammingWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    simpa using h (Finset.mem_univ i)
  · rintro rfl _ _
    simp

/-- Coordinate `{0, 1}`-valued indicator random variables on `Fin n → Bool`. -/
def kontorovichPairwiseVar (n : ℕ) (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  if ω i then 1 else 0

/-- Definitional expansion of `kontorovichPairwiseVar`. -/
theorem kontorovichPairwiseVar_def (n : ℕ) (i : Fin n) (ω : Fin n → Bool) :
    kontorovichPairwiseVar n i ω = if ω i then 1 else 0 := by
  rfl

@[simp, grind =]
theorem kontorovichPairwiseVar_apply (n : ℕ) (i : Fin n) (ω : Fin n → Bool) :
    kontorovichPairwiseVar n i ω = if ω i then 1 else 0 := by
  rfl

/-- Kontorovich's extremal pairwise-independent measure on `Fin n → Bool`, placing mass
`1 / 2 - 1 / (2 * (n - 1))` on the all-`false` tuple and mass `1 / (n - 1) ^ 2` on each tuple of
Hamming weight `2`. -/
noncomputable def kontorovichPairwiseMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  ENNReal.ofReal (1 / 2 - 1 / (2 * ((n : ℝ) - 1))) •
      Measure.dirac (fun _ : Fin n ↦ false) +
    ENNReal.ofReal (1 / ((n : ℝ) - 1) ^ 2) •
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2),
        Measure.dirac ω

/-- Definitional expansion of `kontorovichPairwiseMeasure`. -/
theorem kontorovichPairwiseMeasure_def (n : ℕ) :
    kontorovichPairwiseMeasure n =
      ENNReal.ofReal (1 / 2 - 1 / (2 * ((n : ℝ) - 1))) •
          Measure.dirac (fun _ : Fin n ↦ false) +
        ENNReal.ofReal (1 / ((n : ℝ) - 1) ^ 2) •
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2),
            Measure.dirac ω := by
  rfl

@[simp, grind =]
theorem kontorovichPairwiseMeasure_singleton_const_false (n : ℕ) :
    kontorovichPairwiseMeasure n {fun _ : Fin n ↦ false} =
      ENNReal.ofReal (1 / 2 - 1 / (2 * ((n : ℝ) - 1))) := by
  simp [kontorovichPairwiseMeasure_def]

@[simp, grind =]
theorem kontorovichPairwiseMeasure_singleton_of_weight_two {n : ℕ} {ω : Fin n → Bool}
    (hω : boolHammingWeight ω = 2) :
    kontorovichPairwiseMeasure n {ω} = ENNReal.ofReal (1 / ((n : ℝ) - 1) ^ 2) := by
  have hne : ω ≠ fun _ : Fin n ↦ false := by
    rintro rfl
    simp at hω
  simp [kontorovichPairwiseMeasure_def, hne, hω]

private lemma bernoulliSharp_kontorovichPairwiseMeasure_apply {n : ℕ} (s : Set (Fin n → Bool))
    [DecidablePred (· ∈ s)] :
    kontorovichPairwiseMeasure n s =
      (if (fun _ : Fin n ↦ false) ∈ s then
          ENNReal.ofReal (1 / 2 - 1 / (2 * ((n : ℝ) - 1)))
        else 0) +
        ENNReal.ofReal (1 / ((n : ℝ) - 1) ^ 2) *
          ((Finset.univ.filter
            (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧ ω ∈ s)).card : ℝ≥0∞) := by
  rw [kontorovichPairwiseMeasure_def]
  have hsum : ∀ t : Finset (Fin n → Bool),
      (∑ ω ∈ t, Measure.dirac ω) s = ((t.filter (· ∈ s)).card : ℝ≥0∞) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a u hau ih =>
      rw [Finset.sum_cons, add_apply, ih, Finset.filter_cons]
      by_cases ha : a ∈ s
      · have hau' : a ∉ u.filter (· ∈ s) := fun h ↦ hau (Finset.mem_filter.mp h).1
        simp [ha, Finset.card_insert_of_notMem hau', add_comm]
      · simp [ha]
  rw [add_apply, smul_apply, smul_apply, hsum, Finset.filter_filter]
  by_cases hf : (fun _ : Fin n ↦ false) ∈ s <;> simp [hf]

private def bernoulliSharp_boolFunEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun ω := Finset.univ.filter fun i ↦ ω i = true
  invFun S i := decide (i ∈ S)
  left_inv ω := by
    ext i
    simp
  right_inv S := by
    ext i
    simp

private lemma bernoulliSharp_card_weight_eq (n k : ℕ) :
    (Finset.univ.filter (fun ω : Fin n → Bool ↦ boolHammingWeight ω = k)).card =
      Nat.choose n k := by
  have hcard_pow : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
    simp
  rw [← hcard_pow]
  refine Finset.card_bij (fun ω _ ↦ bernoulliSharp_boolFunEquivFinset n ω) ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolHammingWeight_def] at hω
    simpa [bernoulliSharp_boolFunEquivFinset, Finset.mem_powersetCard] using hω
  · intro ω₁ _ ω₂ _ h
    exact (bernoulliSharp_boolFunEquivFinset n).injective h
  · intro S hS
    refine ⟨(bernoulliSharp_boolFunEquivFinset n).symm S, ?_,
      (bernoulliSharp_boolFunEquivFinset n).apply_symm_apply S⟩
    simp only [Finset.mem_powersetCard] at hS
    have hcard := hS.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolHammingWeight_def]
    simpa [bernoulliSharp_boolFunEquivFinset] using hcard

private lemma bernoulliSharp_cast_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  obtain ⟨m, hm⟩ := Nat.even_mul_pred_self n
  have hmul : n * (n - 1) = 2 * m := by omega
  have hdiv : n * (n - 1) / 2 = m := by omega
  have hm_real : (2 : ℝ) * (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    calc
      (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      _ = ((n * (n - 1) : ℕ) : ℝ) := by rw [hmul]
      _ = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hdiv]
  linarith

private lemma bernoulliSharp_zero_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / 2 - 1 / (2 * ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : 1 / (2 * ((n : ℝ) - 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma bernoulliSharp_sum_kontorovichPairwiseVar {n : ℕ} (ω : Fin n → Bool) :
    ∑ i : Fin n, kontorovichPairwiseVar n i ω = (boolHammingWeight ω : ℝ) := by
  simp [boolHammingWeight_def, Finset.sum_boole]

/-- For `2 ≤ n`, `kontorovichPairwiseMeasure n` is a probability measure on `Fin n → Bool`. -/
theorem isProbabilityMeasure_kontorovichPairwiseMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (kontorovichPairwiseMeasure n) := by
  refine ⟨?_⟩
  have h0_nn := bernoulliSharp_zero_weight_nonneg hn
  have h2_nn : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  classical
  rw [bernoulliSharp_kontorovichPairwiseMeasure_apply]
  simp only [Set.mem_univ, ↓reduceIte, and_true]
  rw [bernoulliSharp_card_weight_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h2_nn,
    ← ENNReal.ofReal_add h0_nn (mul_nonneg h2_nn (Nat.cast_nonneg _)),
    bernoulliSharp_cast_choose_two hn]
  have hsum : 1 / 2 - 1 / (2 * ((n : ℝ) - 1)) +
      1 / ((n : ℝ) - 1) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 := by
    field_simp
    ring
  rw [hsum, ENNReal.ofReal_one]

private lemma bernoulliSharp_card_weight_two_coord_true {n : ℕ} (i : Fin n) :
    (Finset.univ.filter
      (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧ ω i = true)).card = n - 1 := by
  have herase : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [← herase]
  refine (Finset.card_bij
    (fun (j : Fin n) _ ↦ fun k : Fin n ↦ decide (k = i ∨ k = j)) ?_ ?_ ?_).symm
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ decide (k = i ∨ k = j) = true) = {i, j} := by
      ext k
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolHammingWeight_def, hfilt,
      Finset.card_pair hji.symm]
    simp
  · intro j₁ hj₁ j₂ hj₂ hfn
    have hj₁i : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
    have heval := congr_fun hfn j₁
    simpa [hj₁i] using heval
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    let S := Finset.univ.filter fun k : Fin n ↦ ω k = true
    have hiS : i ∈ S := by simpa [S] using hω.2
    have hScard : S.card = 2 := hω.1
    have heraseS : (S.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hiS, hScard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp heraseS
    have hj_mem : j ∈ S.erase i := hj ▸ Finset.mem_singleton_self j
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
    ext k
    have hkS : k ∈ S ↔ k = i ∨ k = j := by
      constructor
      · intro hk
        by_cases hki : k = i
        · exact Or.inl hki
        · have : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
          rw [hj, Finset.mem_singleton] at this
          exact Or.inr this
      · rintro (rfl | rfl)
        · exact hiS
        · exact (Finset.mem_erase.mp hj_mem).2
    rcases Bool.dichotomy (ω k) with hk0 | hk1
    · have : ¬(k = i ∨ k = j) := by
        rw [← hkS]
        simp [S, hk0]
      simp [hk0, this]
    · have : k = i ∨ k = j := hkS.mp (by simp [S, hk1])
      simp [hk1, this]

private lemma bernoulliSharp_kontorovichPairwiseMeasure_coord_true {n : ℕ} (hn : 2 ≤ n)
    (i : Fin n) :
    kontorovichPairwiseMeasure n {ω : Fin n → Bool | ω i = true} =
      ENNReal.ofReal (1 / ((n : ℝ) - 1)) := by
  have h2_nn : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  classical
  rw [bernoulliSharp_kontorovichPairwiseMeasure_apply]
  have hfalse : (fun _ : Fin n ↦ false) ∉ {ω : Fin n → Bool | ω i = true} := by simp
  simp only [hfalse, ↓reduceIte, zero_add]
  have hfilt : (Finset.univ.filter
      (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧
        ω ∈ {ω : Fin n → Bool | ω i = true})).card = n - 1 :=
    bernoulliSharp_card_weight_two_coord_true i
  rw [hfilt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h2_nn,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  congr 1
  field_simp

/-- Under `kontorovichPairwiseMeasure n` (`2 ≤ n`), each coordinate `kontorovichPairwiseVar n i`
has Bernoulli law `Ber(1, 0, 1 / (n - 1))`. -/
theorem hasLaw_kontorovichPairwiseVar {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    HasLaw (kontorovichPairwiseVar n i)
      Ber((1 : ℝ), 0, ⟨1 / ((n : ℝ) - 1),
        unitInterval.div_mem zero_le_one
          (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega)))
          (by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith)⟩)
      (kontorovichPairwiseMeasure n) := by
  have : IsProbabilityMeasure (kontorovichPairwiseMeasure n) :=
    isProbabilityMeasure_kontorovichPairwiseMeasure hn
  have hind : kontorovichPairwiseVar n i =
      ({ω : Fin n → Bool | ω i = true}).indicator (1 : (Fin n → Bool) → ℝ) := by
    ext ω
    simp [Set.indicator]
  let p₀ : unitInterval :=
    ⟨(kontorovichPairwiseMeasure n).real {ω : Fin n → Bool | ω i = true}, by simp⟩
  have hp₀ : p₀ = ⟨1 / ((n : ℝ) - 1),
      unitInterval.div_mem zero_le_one
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega)))
        (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith)⟩ := by
    refine Subtype.ext ?_
    change (kontorovichPairwiseMeasure n).real {ω : Fin n → Bool | ω i = true} = 1 / ((n : ℝ) - 1)
    rw [measureReal_def, bernoulliSharp_kontorovichPairwiseMeasure_coord_true hn i,
      ENNReal.toReal_ofReal]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg zero_le_one (by linarith)
  rw [hind, ← hp₀]
  exact hasLaw_indicator_one_bernoulliMeasure (P := kontorovichPairwiseMeasure n) (M := ℝ)
    (MeasurableSet.of_discrete.nullMeasurableSet
      (s := {ω : Fin n → Bool | ω i = true}))

/-- Under `kontorovichPairwiseMeasure n` (`2 ≤ n`), the coordinate random variables
`kontorovichPairwiseVar n` are pairwise independent. -/
theorem pairwise_indepFun_kontorovichPairwiseVar {n : ℕ} (hn : 2 ≤ n) :
    Pairwise fun i j ↦
      IndepFun (kontorovichPairwiseVar n i) (kontorovichPairwiseVar n j)
        (kontorovichPairwiseMeasure n) := by
  have : IsProbabilityMeasure (kontorovichPairwiseMeasure n) :=
    isProbabilityMeasure_kontorovichPairwiseMeasure hn
  intro i j hij
  let s : Set (Fin n → Bool) := {ω | ω i = true}
  let t : Set (Fin n → Bool) := {ω | ω j = true}
  have h_inter : kontorovichPairwiseMeasure n (s ∩ t) =
      ENNReal.ofReal (1 / ((n : ℝ) - 1) ^ 2) := by
    let ω₀ : Fin n → Bool := fun k ↦ decide (k = i ∨ k = j)
    have hω₀_wt : boolHammingWeight ω₀ = 2 := by
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ ω₀ k = true) = {i, j} := by
        ext k
        simp [ω₀]
      rw [boolHammingWeight_def, hfilt, Finset.card_pair hij]
    have hfilt_eq : Finset.univ.filter
        (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧ ω ∈ s ∩ t) = {ω₀} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, s, t,
        Set.mem_ofPred_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨hwt, hωi, hωj⟩
        let S := Finset.univ.filter fun k : Fin n ↦ ω k = true
        have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hkj
          · simpa [S] using hωi
          · rw [Finset.mem_singleton.mp hkj]
            simpa [S] using hωj
        have hcard_le : S.card ≤ ({i, j} : Finset (Fin n)).card := by
          rw [Finset.card_pair hij]
          exact hwt.le
        have hSeq : S = {i, j} := (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
        ext k
        have hk : ω k = true ↔ k = i ∨ k = j := by
          simpa [S] using Finset.ext_iff.mp hSeq k
        rcases Bool.dichotomy (ω k) with hk0 | hk1
        · simpa [ω₀, hk0] using hk
        · simpa [ω₀, hk1] using hk
      · rintro rfl
        exact ⟨hω₀_wt, by simp [ω₀], by simp [ω₀]⟩
    classical
    rw [bernoulliSharp_kontorovichPairwiseMeasure_apply]
    have hfalse : (fun _ : Fin n ↦ false) ∉ s ∩ t := by simp [s, t]
    simp only [hfalse, ↓reduceIte, zero_add, hfilt_eq, Finset.card_singleton, Nat.cast_one, mul_one]
  have hp_nn : 0 ≤ 1 / ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg zero_le_one (by linarith)
  have hst : IndepSet s t (kontorovichPairwiseMeasure n) := by
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [indepSet_iff_measure_inter_eq_mul MeasurableSet.of_discrete MeasurableSet.of_discrete
        (kontorovichPairwiseMeasure n),
      h_inter, bernoulliSharp_kontorovichPairwiseMeasure_coord_true hn i,
      bernoulliSharp_kontorovichPairwiseMeasure_coord_true hn j, ← ENNReal.ofReal_mul hp_nn]
    congr 1
    field_simp
  have hind_i : kontorovichPairwiseVar n i = s.indicator (1 : (Fin n → Bool) → ℝ) := by
    ext ω; simp [s, Set.indicator]
  have hind_j : kontorovichPairwiseVar n j = t.indicator (1 : (Fin n → Bool) → ℝ) := by
    ext ω; simp [t, Set.indicator]
  rw [hind_i, hind_j, IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right ((IndepSet_iff_Indep s t _).mp hst)
      (measurable_const.indicator
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton t))).comap_le)
    (measurable_const.indicator
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton s))).comap_le

/-- For `3 ≤ n`, the coordinates `kontorovichPairwiseVar n` are NOT mutually independent under
`kontorovichPairwiseMeasure n` (any weight-`1` configuration has joint probability `0` while its
marginal probabilities are strictly positive). -/
theorem not_iIndepFun_kontorovichPairwiseVar {n : ℕ} (hn : 3 ≤ n) :
    ¬ iIndepFun (kontorovichPairwiseVar n) (kontorovichPairwiseMeasure n) := by
  have hn2 : 2 ≤ n := by omega
  have : IsProbabilityMeasure (kontorovichPairwiseMeasure n) :=
    isProbabilityMeasure_kontorovichPairwiseMeasure hn2
  intro hind
  let i₀ : Fin n := ⟨0, by omega⟩
  let A : Fin n → Set (Fin n → Bool) := fun i ↦
    kontorovichPairwiseVar n i ⁻¹' (if i = i₀ then ({1} : Set ℝ) else ({0} : Set ℝ))
  have hmeas : ∀ i,
      MeasurableSet[MeasurableSpace.comap (kontorovichPairwiseVar n i) inferInstance] (A i) :=
    fun i ↦ ⟨_, by split_ifs <;> simp, rfl⟩
  have hprod := hind.meas_iInter hmeas
  let ω₁ : Fin n → Bool := fun i ↦ decide (i = i₀)
  have hiInter : (⋂ i : Fin n, A i) = {ω₁} := by
    ext ω
    simp only [Set.mem_iInter, A, Set.mem_preimage, kontorovichPairwiseVar_apply,
      Set.mem_singleton_iff, ω₁]
    constructor
    · intro h
      ext i
      specialize h i
      by_cases hi : i = i₀ <;> rcases Bool.dichotomy (ω i) with h0 | h1 <;> simp_all
    · rintro rfl i
      by_cases hi : i = i₀ <;> simp [hi]
  have hω₁_wt : boolHammingWeight ω₁ = 1 := by
    have : (Finset.univ.filter fun i : Fin n ↦ ω₁ i = true) = {i₀} := by
      ext i
      simp [ω₁]
    simp [boolHammingWeight_def, this]
  have hω₁_ne_false : ω₁ ≠ fun _ : Fin n ↦ false := by
    intro h
    rw [h] at hω₁_wt
    simp at hω₁_wt
  have hLHS : kontorovichPairwiseMeasure n (⋂ i : Fin n, A i) = 0 := by
    rw [hiInter]
    simp [kontorovichPairwiseMeasure_def, hω₁_ne_false, hω₁_wt]
  have hRHS : (∏ i : Fin n, kontorovichPairwiseMeasure n (A i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hi : i = i₀
    · subst hi
      have hAi₀ : A i₀ = {ω : Fin n → Bool | ω i₀ = true} := by
        ext ω
        rcases Bool.dichotomy (ω i₀) with h0 | h1
        · simp [A, h0]
        · simp [A, h1]
      rw [hAi₀, bernoulliSharp_kontorovichPairwiseMeasure_coord_true hn2 i₀]
      exact (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (by linarith))).ne'
    · have hAi : A i = {ω : Fin n → Bool | ω i = true}ᶜ := by
        ext ω
        rcases Bool.dichotomy (ω i) with h0 | h1
        · simp [A, hi, h0]
        · simp [A, hi, h1]
      rw [hAi, prob_compl_eq_one_sub MeasurableSet.of_discrete,
        bernoulliSharp_kontorovichPairwiseMeasure_coord_true hn2 i]
      have hlt1 : ENNReal.ofReal (1 / ((n : ℝ) - 1)) < 1 := by
        rw [← ENNReal.ofReal_one]
        refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
        exact (div_lt_one (by linarith)).mpr (by linarith)
      exact (tsub_pos_iff_lt.mpr hlt1).ne'
  exact hRHS (hLHS ▸ hprod.symm)

/-- Under `kontorovichPairwiseMeasure n` (`2 ≤ n`), the probability that `∑ i, X i = 0` equals
`1 / 2 - 1 / (2 * (n - 1))`. -/
theorem kontorovichPairwiseMeasure_real_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (kontorovichPairwiseMeasure n).real {ω | ∑ i, kontorovichPairwiseVar n i ω = 0} =
      1 / 2 - 1 / (2 * ((n : ℝ) - 1)) := by
  have hset : {ω : Fin n → Bool | ∑ i, kontorovichPairwiseVar n i ω = 0} =
      {fun _ : Fin n ↦ false} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, bernoulliSharp_sum_kontorovichPairwiseVar,
      Nat.cast_eq_zero, boolHammingWeight_eq_zero_iff]
  rw [hset, measureReal_def, kontorovichPairwiseMeasure_singleton_const_false,
    ENNReal.toReal_ofReal (bernoulliSharp_zero_weight_nonneg hn)]

/-- Under `kontorovichPairwiseMeasure n` (`2 ≤ n`), the probability that `∑ i, X i = 2` equals
`1 / 2 + 1 / (2 * (n - 1))`. -/
theorem kontorovichPairwiseMeasure_real_sum_eq_two {n : ℕ} (hn : 2 ≤ n) :
    (kontorovichPairwiseMeasure n).real {ω | ∑ i, kontorovichPairwiseVar n i ω = 2} =
      1 / 2 + 1 / (2 * ((n : ℝ) - 1)) := by
  have hset : {ω : Fin n → Bool | ∑ i, kontorovichPairwiseVar n i ω = 2} =
      {ω : Fin n → Bool | boolHammingWeight ω = 2} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, bernoulliSharp_sum_kontorovichPairwiseVar]
    exact_mod_cast Iff.rfl
  have h2_nn : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have henn : kontorovichPairwiseMeasure n {ω : Fin n → Bool | boolHammingWeight ω = 2} =
      ENNReal.ofReal (1 / 2 + 1 / (2 * ((n : ℝ) - 1))) := by
    classical
    rw [bernoulliSharp_kontorovichPairwiseMeasure_apply]
    have hfalse : (fun _ : Fin n ↦ false) ∉ {ω : Fin n → Bool | boolHammingWeight ω = 2} := by
      simp
    have hfilt : (Finset.univ.filter
        (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧
          ω ∈ {ω : Fin n → Bool | boolHammingWeight ω = 2})).card = Nat.choose n 2 := by
      have : Finset.univ.filter
          (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2 ∧
            ω ∈ {ω : Fin n → Bool | boolHammingWeight ω = 2}) =
          Finset.univ.filter (fun ω : Fin n → Bool ↦ boolHammingWeight ω = 2) := by
        ext ω
        simp
      rw [this, bernoulliSharp_card_weight_eq]
    simp only [hfalse, ↓reduceIte, zero_add]
    rw [hfilt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h2_nn,
      bernoulliSharp_cast_choose_two hn]
    congr 1
    field_simp
    ring
  rw [hset, measureReal_def, henn, ENNReal.toReal_ofReal]
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact add_nonneg (by norm_num) (div_nonneg zero_le_one (by linarith))

/-- Under `kontorovichPairwiseMeasure n` (`2 ≤ n`), the probability that `0 < ∑ i, X i` equals
`1 / 2 + 1 / (2 * (n - 1))`. -/
theorem kontorovichPairwiseMeasure_real_sum_pos {n : ℕ} (hn : 2 ≤ n) :
    (kontorovichPairwiseMeasure n).real {ω | 0 < ∑ i, kontorovichPairwiseVar n i ω} =
      1 / 2 + 1 / (2 * ((n : ℝ) - 1)) := by
  have : IsProbabilityMeasure (kontorovichPairwiseMeasure n) :=
    isProbabilityMeasure_kontorovichPairwiseMeasure hn
  have hcompl : {ω : Fin n → Bool | 0 < ∑ i, kontorovichPairwiseVar n i ω} =
      {ω : Fin n → Bool | ∑ i, kontorovichPairwiseVar n i ω = 0}ᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_ofPred_eq,
      bernoulliSharp_sum_kontorovichPairwiseVar, Nat.cast_pos, Nat.cast_eq_zero,
      Nat.pos_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    kontorovichPairwiseMeasure_real_sum_eq_zero hn]
  ring

/-- As `n → ∞`, the independent-copy positivity probability `1 - (1 - 1 / (n - 1)) ^ n` converges
to `1 - exp (-1)`. -/
theorem tendsto_kontorovichPairwise_indep_pos :
    Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / ((n : ℝ) - 1)) ^ n) atTop (nhds (1 - Real.exp (-1))) := by
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-(1 / ((n : ℝ) - 1)))) atTop (nhds (-1)) := by
    have hev : (fun n : ℕ ↦ (n : ℝ) * (-(1 / ((n : ℝ) - 1)))) =ᶠ[atTop]
        fun n : ℕ ↦ -1 - 1 / ((n : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      field_simp
      ring
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hpow : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) - 1)) ^ n) atTop (nhds (Real.exp (-1))) := by
    simpa [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hprod
  exact tendsto_const_nhds.sub hpow

/-- As `n → ∞`, the ratio between the pairwise-independent positivity probability
`1 / 2 + 1 / (2 * (n - 1))` and the independent-copy positivity probability
`1 - (1 - 1 / (n - 1)) ^ n` converges to `e / (2 * (e - 1))`. -/
theorem tendsto_kontorovichPairwise_ratio :
    Tendsto
      (fun n : ℕ ↦ (1 / 2 + 1 / (2 * ((n : ℝ) - 1))) / (1 - (1 - 1 / ((n : ℝ) - 1)) ^ n))
      atTop (nhds (Real.exp 1 / (2 * (Real.exp 1 - 1)))) := by
  have hnum : Tendsto (fun n : ℕ ↦ 1 / 2 + 1 / (2 * ((n : ℝ) - 1))) atTop (nhds (1 / 2)) := by
    have hden_top : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) - 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_top
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hzero
  have hlim_eq : (1 / 2 : ℝ) / (1 - Real.exp (-1)) = Real.exp 1 / (2 * (Real.exp 1 - 1)) := by
    have h1 := bernoulliSharp_one_div_one_sub_exp_neg_one
    have hne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
    have hne' : 1 - Real.exp (-1) ≠ 0 := bernoulliSharp_exp_neg_one_sub_ne_zero
    calc
      (1 / 2 : ℝ) / (1 - Real.exp (-1)) = (1 / 2) * (1 / (1 - Real.exp (-1))) := by ring
      _ = (1 / 2) * (Real.exp 1 / (Real.exp 1 - 1)) := by rw [h1]
      _ = Real.exp 1 / (2 * (Real.exp 1 - 1)) := by field_simp
  rw [← hlim_eq]
  exact hnum.div tendsto_kontorovichPairwise_indep_pos bernoulliSharp_exp_neg_one_sub_ne_zero

/-- Upper barrier on the optimal pairwise-independent Bernoulli lower decoupling constant: for
every `c > e / (2 * (e - 1))`, there exist `n ≥ 3`, probability spaces `(Ω, P)` and `(Ω', Q)`,
marginal parameters `p : Fin n → unitInterval`, a pairwise-independent (and
non-mutually-independent) Bernoulli family `X` on `(Ω, P)`, and a mutually independent copy `X'`
on `(Ω', Q)` such that `0 < Q.real {ω' | 0 < ∑ i, X' i ω'}` and
`P.real {ω | 0 < ∑ i, X i ω} < c * Q.real {ω' | 0 < ∑ i, X' i ω'}`. -/
theorem exists_pairwise_bernoulli_lt_mul_of_gt_half_exp_div_sub_one {c : ℝ}
    (hc : Real.exp 1 / (2 * (Real.exp 1 - 1)) < c) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
      (P : Measure Ω) (Q : Measure Ω') (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (p : Fin n → unitInterval) (X : Fin n → Ω → ℝ) (X' : Fin n → Ω' → ℝ),
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p i) P) ∧
      (∀ i, HasLaw (X' i) Ber((1 : ℝ), 0, p i) Q) ∧
      iIndepFun X' Q ∧
      (Pairwise fun i j ↦ IndepFun (X i) (X j) P) ∧
      ¬ iIndepFun X P ∧
      0 < Q.real {ω' | 0 < ∑ i, X' i ω'} ∧
      P.real {ω | 0 < ∑ i, X i ω} < c * Q.real {ω' | 0 < ∑ i, X' i ω'} := by
  have hev : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ (1 / 2 + 1 / (2 * ((n : ℝ) - 1))) / (1 - (1 - 1 / ((n : ℝ) - 1)) ^ n) < c :=
    (eventually_ge_atTop 3).and
      (tendsto_kontorovichPairwise_ratio.eventually (Iio_mem_nhds hc))
  obtain ⟨n, hn3, hcn⟩ := hev.exists
  have hn2 : 2 ≤ n := by omega
  have hP_prob : IsProbabilityMeasure (kontorovichPairwiseMeasure n) :=
    isProbabilityMeasure_kontorovichPairwiseMeasure hn2
  let q : unitInterval :=
    ⟨1 / ((n : ℝ) - 1),
      unitInterval.div_mem zero_le_one
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega)))
        (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith)⟩
  let P : Measure (Fin n → Bool) := kontorovichPairwiseMeasure n
  let Q : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)
  let X : Fin n → (Fin n → Bool) → ℝ := kontorovichPairwiseVar n
  let X' : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  refine ⟨n, hn3, Fin n → Bool, Fin n → ℝ, inferInstance, inferInstance, P, Q, hP_prob,
    inferInstance, fun _ ↦ q, X, X', fun i ↦ hasLaw_kontorovichPairwiseVar hn2 i,
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) i).hasLaw,
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id),
    pairwise_indepFun_kontorovichPairwiseVar hn2,
    not_iIndepFun_kontorovichPairwiseVar hn3, ?_⟩
  have hP_val : P.real {ω | 0 < ∑ i, X i ω} = 1 / 2 + 1 / (2 * ((n : ℝ) - 1)) :=
    kontorovichPairwiseMeasure_real_sum_pos hn2
  have hQ_val : Q.real {x | 0 < ∑ i, X' i x} = 1 - (1 - 1 / ((n : ℝ) - 1)) ^ n := by
    simpa [Q, X', q] using bernoulliSharp_measureReal_pi_bernoulli_sum_pos (fun _ : Fin n ↦ q)
  have hden_pos : 0 < 1 - (1 - 1 / ((n : ℝ) - 1)) ^ n := by
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h1 : 0 ≤ 1 - 1 / ((n : ℝ) - 1) := by
      rw [sub_nonneg]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have h2 : 1 - 1 / ((n : ℝ) - 1) < 1 :=
      sub_lt_self 1 (div_pos zero_lt_one (by linarith))
    exact sub_pos.mpr (pow_lt_one₀ h1 h2 (by omega))
  refine ⟨hQ_val ▸ hden_pos, ?_⟩
  rw [hP_val, hQ_val]
  exact (div_lt_iff₀ hden_pos).mp hcn

end Papers.arxiv_2302_14150

end
