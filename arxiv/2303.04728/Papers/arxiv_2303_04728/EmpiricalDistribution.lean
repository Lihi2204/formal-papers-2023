module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2303_04728.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.UniformOn
import Papers.arxiv_2303_04728.UniformApprox

/-!
# Empirical Coordinate Distribution and Weak Poincaré–Maxwell–Borel Principle

This module establishes the weak convergence in probability of the empirical coordinate
distribution of a uniform random vector $\widetilde{X}^{(n)}$ in the normalized Lorentz ball
$\widetilde{\mathbb{D}}_{q,1}^n$ ($1 < q \le \infty$) to the limiting measure $\nu_{q,1}$, the
resulting weak Poincaré–Maxwell–Borel principle for any fixed number $k$ of coordinates, and the
limiting and compact-support remarks for the density $f_{q,1}$.

## Main declarations

- `tendsto_prob_empiricalAvg_of_signInvariant`,
  `tendsto_prob_empiricalAvg_of_signInvariant_of_continuous`: general symmetrization lemma reducing
  empirical-average convergence for sign-invariant vectors to nonnegative test functions.
- `tendsto_prob_empiricalAvg_abs_lorentz`: empirical average convergence of
  $g(|\widetilde{X}_i^{(n)}|)$ for $1 < q \le \infty$.
- `tendsto_prob_empiricalAvg_lorentz`, `tendsto_prob_empiricalAvg_lorentz_measure`,
  `tendsto_prob_empiricalAvg_lorentz_of_continuous`, `tendstoInMeasure_empiricalAvg_lorentz`,
  `tendsto_prob_empiricalMeasure_lorentz`, `tendsto_prob_levyProkhorov_empiricalMeasure_lorentz`,
  `tendstoInMeasure_empiricalMeasure_lorentz`: empirical distribution convergence in probability
  and in `ProbabilityMeasure ℝ`.
- `tendsto_integral_prod_prefix_lorentz`, `tendstoInDistribution_prefix_lorentz`,
  `tendsto_integral_prefix_lorentz_bounded`, `tendsto_integral_prefix_lorentz`,
  `tendsto_integral_prefix_lorentz_nat`: weak Poincaré–Maxwell–Borel principle for any $k$
  coordinates.
- `tendsto_limitingDensity_one_add_inv_nat`, `limitingDensity_eq_zero_of_lt`,
  `limitingDensity_top_eq_zero_of_one_lt`, `hasCompactSupport_limitingDensity`: $q \to 1^+$
  exponential limit and compact support of $f_{q,1}$.

## Source correspondence

Corresponds to `thm:main`, `cor:coordinates`, `lem:symmetry`, and the accompanying remarks in
Section 2 and Section 3.3 of Zakhar Kabluchko, Joscha Prochno, and Mathias Sonnleitner,
"A probabilistic approach to Lorentz balls $\ell_{q,1}^n$" (`arXiv:2303.04728`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter BoundedContinuousFunction
open scoped ENNReal NNReal BigOperators Topology Complex

namespace Papers.arxiv_2303_04728

/-! ### 1. Symmetrization Lemma for Sign-Invariant Random Vectors -/

private def boolToSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolToSign_eq (b : Bool) : boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp [boolToSign]

private lemma boolToSign_sq (b : Bool) : boolToSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolToSign]

private lemma boolToSign_not (b : Bool) : boolToSign (!b) = -boolToSign b := by
  cases b <;> norm_num [boolToSign]

private def sgnSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma sgnSign_eq (x : ℝ) : sgnSign x = 1 ∨ sgnSign x = -1 := by
  dsimp only [sgnSign]; split_ifs <;> simp

private lemma sgnSign_mul_abs (x : ℝ) : sgnSign x * |x| = x := by
  dsimp only [sgnSign]; split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_one_mul, abs_of_neg (not_le.mp hx), neg_neg]

private lemma sum_bool_mul_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ η : Fin n → Bool, boolToSign (η i) * boolToSign (η j) = 0 := by
  classical
  let τ : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun η ↦ Function.update η i (!η i)
      invFun := fun η ↦ Function.update η i (!η i)
      left_inv := fun η ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
      right_inv := fun η ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [hk] }
  have hneg : ∑ η : Fin n → Bool, boolToSign (η i) * boolToSign (η j) =
      -(∑ η : Fin n → Bool, boolToSign (η i) * boolToSign (η j)) := by
    conv_lhs => rw [← Equiv.sum_comp τ (fun η ↦ boolToSign (η i) * boolToSign (η j))]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun η _ ↦ by simp [τ, Function.update, hij.symm, boolToSign_not]
  linarith

private lemma sum_bool_sq_linear {n : ℕ} (a : Fin n → ℝ) :
    ∑ η : Fin n → Bool, (∑ i : Fin n, boolToSign (η i) * a i) ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, a i ^ 2 := by
  have hexp : ∀ η : Fin n → Bool, (∑ i : Fin n, boolToSign (η i) * a i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (boolToSign (η i) * boolToSign (η j)) := fun η ↦ by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ η : Fin n → Bool, ∑ j : Fin n,
        (a i * a j) * (boolToSign (η i) * boolToSign (η j))
      = ∑ i : Fin n, ∑ j : Fin n, (a i * a j) *
          ∑ η : Fin n → Bool, boolToSign (η i) * boolToSign (η j) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin n, (a i * a i) *
          ∑ η : Fin n → Bool, boolToSign (η i) * boolToSign (η i) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
          (fun j _ hij ↦ by rw [sum_bool_mul_eq_zero hij.symm, mul_zero])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    _ = (2 : ℝ) ^ n * ∑ i : Fin n, a i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ∀ η : Fin n → Bool, boolToSign (η i) * boolToSign (η i) = (1 : ℝ) :=
          fun η ↦ by rw [← sq, boolToSign_sq]
        simp [h1, ← sq]; ring

private lemma uniformOn_bool_prob_le {n : ℕ} (hn : 1 ≤ n) (f : ℝ →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {η | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (boolToSign (η i) * x i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (f (|x i|) + f (-|x i|)) / 2|} ≤
      ‖f‖ ^ 2 / ((n : ℝ) * δ ^ 2) := by
  classical
  let a : Fin n → ℝ := fun i ↦ sgnSign (x i) * ((f (|x i|) - f (-|x i|)) / 2)
  have hterm_eq : ∀ (η : Fin n → Bool) (i : Fin n),
      f (boolToSign (η i) * x i) - (f (|x i|) + f (-|x i|)) / 2 = boolToSign (η i) * a i := by
    intro η i
    rw [show boolToSign (η i) * x i = (boolToSign (η i) * sgnSign (x i)) * |x i| by
      conv_lhs => rw [← sgnSign_mul_abs (x i), ← mul_assoc]]
    dsimp only [a]
    rcases boolToSign_eq (η i) with hη | hη <;> rcases sgnSign_eq (x i) with hs | hs <;>
      simp [hη, hs] <;> ring
  have ha_le : ∀ i : Fin n, |a i| ≤ ‖f‖ := fun i ↦ by
    have hs1 : |sgnSign (x i)| = 1 := by rcases sgnSign_eq (x i) with h | h <;> simp [h]
    have h1 : |f (|x i|)| ≤ ‖f‖ := f.norm_coe_le_norm _
    have h2 : |f (-|x i|)| ≤ ‖f‖ := f.norm_coe_le_norm _
    dsimp only [a]; rw [abs_mul, hs1, one_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (f (|x i|)) (f (-|x i|))]
  let S : Set (Fin n → Bool) :=
    {η | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (boolToSign (η i) * x i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, (f (|x i|) + f (-|x i|)) / 2|}
  have hreal : (uniformOn (Set.univ : Set (Fin n → Bool))).real S =
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ η : Fin n → Bool, if η ∈ S then (1 : ℝ) else 0 := by
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    rw [Measure.real, uniformOn_univ, ENNReal.toReal_div, hcard]
    have hcnt : (Measure.count S).toReal = ∑ η : Fin n → Bool, if η ∈ S then (1 : ℝ) else 0 := by
      have h1 : Measure.count S = Measure.count (S.toFinset : Set (Fin n → Bool)) := by
        congr 1; simp
      rw [h1, Measure.count_apply_finset, ENNReal.toReal_natCast, Finset.card_eq_sum_ones,
        Nat.cast_sum]; simp
    rw [hcnt, ENNReal.toReal_natCast]; push_cast
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  have hind_le : ∀ η : Fin n → Bool,
      (if η ∈ S then (1 : ℝ) else 0) ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i) ^ 2 / δ ^ 2 := fun η ↦ by
    split_ifs with hη
    · have hdiff : |(n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i| =
          |(n : ℝ)⁻¹ * ∑ i : Fin n, f (boolToSign (η i) * x i) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, (f (|x i|) + f (-|x i|)) / 2| := by
        congr 1; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hterm_eq η i).symm)
      have hsq : δ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i) ^ 2 := by
        rw [← sq_abs ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i)]
        exact pow_le_pow_left₀ hδ.le (by simpa [S, hdiff] using hη) 2
      rwa [one_le_div (sq_pos_of_pos hδ)]
    · positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_a : ∑ i : Fin n, a i ^ 2 ≤ (n : ℝ) * ‖f‖ ^ 2 := calc
    ∑ i : Fin n, a i ^ 2 ≤ ∑ _i : Fin n, ‖f‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs (a i)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_le i) 2
    _ = (n : ℝ) * ‖f‖ ^ 2 := by simp
  calc (uniformOn (Set.univ : Set (Fin n → Bool))).real S
      = (2 : ℝ) ^ (-(n : ℤ)) * ∑ η : Fin n → Bool, if η ∈ S then (1 : ℝ) else 0 := hreal
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) *
          ∑ η : Fin n → Bool, ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i) ^ 2 / δ ^ 2 := by
        gcongr with η _; exact hind_le η
    _ = ((n : ℝ)⁻¹ ^ 2 / δ ^ 2) * ∑ i : Fin n, a i ^ 2 := by
        have hterm : ∀ η : Fin n → Bool,
            ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToSign (η i) * a i) ^ 2 / δ ^ 2 =
              ((n : ℝ)⁻¹ ^ 2 / δ ^ 2) * (∑ i : Fin n, boolToSign (η i) * a i) ^ 2 :=
          fun η ↦ by rw [mul_pow]; ring
        simp_rw [hterm, ← Finset.mul_sum]; rw [sum_bool_sq_linear a, zpow_neg, zpow_natCast]
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n]
    _ ≤ ((n : ℝ)⁻¹ ^ 2 / δ ^ 2) * ((n : ℝ) * ‖f‖ ^ 2) := by gcongr
    _ = ‖f‖ ^ 2 / ((n : ℝ) * δ ^ 2) := by field_simp [hn_pos.ne', hδ.ne']

private lemma integral_symm_abs_eq (f : ℝ →ᵇ ℝ) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ici 0)) :
    Integrable (fun x : ℝ ↦ f x * φ (|x|)) volume ∧
      (1 / 2 : ℝ) * ∫ x : ℝ, f x * φ (|x|) = ∫ x in Set.Ici 0, ((f x + f (-x)) / 2) * φ x := by
  have h1 : IntegrableOn (fun x : ℝ ↦ f x * φ x) (Set.Ici 0) :=
    hφ.bdd_mul f.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hneg_int : IntegrableOn (fun x : ℝ ↦ f (-x) * φ x) (Set.Ici 0) :=
    hφ.bdd_mul (f.continuous.comp continuous_neg).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (-x))
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have heq : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
  have hIic : IntegrableOn (fun x : ℝ ↦ f x * φ (|x|)) (Set.Iic 0) :=
    (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp (by
      rw [heq]; exact hneg_int.congr_fun (fun x hx ↦ by simp [abs_of_nonneg hx]) measurableSet_Ici)
  have hfull : Integrable (fun x : ℝ ↦ f x * φ (|x|)) volume := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Ici 0 ∪ Set.Iio 0 by
      ext x; simp]
    exact (h1.congr_fun (fun x hx ↦ by rw [abs_of_nonneg hx]) measurableSet_Ici).union
      (hIic.mono_set Set.Iio_subset_Iic_self)
  have hset_pos : ∫ x in Set.Ici 0, f x * φ (|x|) = ∫ x in Set.Ici 0, f x * φ x :=
    setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by rw [abs_of_nonneg hx]
  have hset_neg : ∫ x in Set.Iio 0, f x * φ (|x|) = ∫ x in Set.Ici 0, f (-x) * φ x := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic,
      ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ ↦ f x * φ (|x|)) (Set.Iic 0), heq]
    exact setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by simp [abs_of_nonneg hx]
  have hsplit : ∫ x : ℝ, f x * φ (|x|) =
      (∫ x in Set.Ici 0, f x * φ (|x|)) + ∫ x in Set.Iio 0, f x * φ (|x|) := by
    simpa only [Set.compl_Ici] using
      (integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici hfull).symm
  refine ⟨hfull, ?_⟩
  rw [hsplit, hset_pos, hset_neg, ← integral_add h1 hneg_int, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by ring

private lemma tendsto_prob_empiricalAvg_of_signInvariant_measure
    {μ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n))}
    (hprob : ∀ n ≥ 1, IsProbabilityMeasure (μ n))
    (hsign : ∀ n ≥ 1, ∀ (ε : Fin n → ℝ) (hε_sign : ∀ i, ε i = 1 ∨ ε i = -1),
      (μ n).map (signVecMul ε hε_sign) = μ n)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ici 0))
    (habs : ∀ g : ℝ →ᵇ ℝ, ∀ δ > 0,
      Tendsto (fun n : ℕ ↦ (μ n).real
        {x | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) - ∫ y in Set.Ici 0, g y * φ y|})
        atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (μ n).real
      {x | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - (1 / 2 : ℝ) * ∫ y : ℝ, f y * φ (|y|))|})
      atTop (𝓝 0) := by
  let g : ℝ →ᵇ ℝ := (1 / 2 : ℝ) • (f + f.compContinuous ⟨Neg.neg, continuous_neg⟩)
  have hg_apply : ∀ y : ℝ, g y = (f y + f (-y)) / 2 := fun y ↦ by simp [g, div_eq_inv_mul]; ring
  rw [show (1 / 2 : ℝ) * ∫ y : ℝ, f y * φ (|y|) = ∫ y in Set.Ici 0, g y * φ y from by
    simpa only [hg_apply] using (integral_symm_abs_eq f hφ).2]
  let L : ℝ := ∫ y in Set.Ici 0, g y * φ y
  have h_sum_lim : Tendsto (fun n : ℕ ↦ ‖f‖ ^ 2 / ((n : ℝ) * (ε / 2) ^ 2) +
      (μ n).real {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) - L|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (half_pos hε)))).add
      (habs g (ε / 2) (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ : IsProbabilityMeasure (μ n) := hprob n hn
  let ν : Measure (Fin n → Bool) := uniformOn Set.univ
  have _ : IsProbabilityMeasure ν := inferInstance
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - L|}
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) := {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) - L|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    ((continuous_abs.comp ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      f.continuous.comp (EuclideanSpace.proj i).continuous)).sub continuous_const)).measurable)
  let F_avg : EuclideanSpace ℝ (Fin n) × (Fin n → Bool) → ℝ := fun p ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, f (boolToSign (p.2 i) * p.1 i)
  let F_sym : EuclideanSpace ℝ (Fin n) × (Fin n → Bool) → ℝ := fun p ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, g (|p.1 i|)
  have hF_avg_meas : Measurable F_avg :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      f.continuous.measurable.comp (Measurable.mul
        ((measurable_of_countable boolToSign).comp ((measurable_pi_apply i).comp measurable_snd))
        ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst)))
  have hF_sym_meas : Measurable F_sym :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      g.continuous.measurable.comp (continuous_abs.measurable.comp
        ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst)))
  let E : Set (EuclideanSpace ℝ (Fin n) × (Fin n → Bool)) := {p | ε ≤ |F_avg p - L|}
  let E₁ : Set (EuclideanSpace ℝ (Fin n) × (Fin n → Bool)) := {p | ε / 2 ≤ |F_avg p - F_sym p|}
  let E₂ : Set (EuclideanSpace ℝ (Fin n) × (Fin n → Bool)) := {p | ε / 2 ≤ |F_sym p - L|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hF_avg_meas.sub_const L))
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hF_avg_meas.sub hF_sym_meas))
  have hE_eq : ((μ n).prod ν).real E = (μ n).real S := by
    rw [Measure.real, Measure.real, Measure.prod_apply_symm hE_meas]
    have hconst (η : Fin n → Bool) : (μ n) ((fun x ↦ (x, η)) ⁻¹' E) = (μ n) S := by
      rw [show (fun x ↦ (x, η)) ⁻¹' E =
        signVecMul (fun i ↦ boolToSign (η i)) (fun i ↦ boolToSign_eq (η i)) ⁻¹' S from
        Set.ext fun x ↦ by simp [E, S, F_avg, signVecMul_apply],
        ← Measure.map_apply (signVecMul _ _).continuous.measurable hS_meas, hsign n hn]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  have hsub : E ⊆ E₁ ∪ E₂ := fun p hp ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_le] at hnot
    exact (not_le_of_gt (by linarith [abs_sub_le (F_avg p) (F_sym p) L] : |F_avg p - L| < ε)) hp
  have hE₁_bound : ((μ n).prod ν).real E₁ ≤ ‖f‖ ^ 2 / ((n : ℝ) * (ε / 2) ^ 2) := by
    rw [Measure.real]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [Measure.prod_apply hE₁_meas]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (‖f‖ ^ 2 / ((n : ℝ) * (ε / 2) ^ 2)))
      fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hx_eq : Prod.mk x ⁻¹' E₁ =
        {η | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (boolToSign (η i) * x i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (f (|x i|) + f (-|x i|)) / 2|} := by
      ext η; simp [E₁, F_avg, F_sym, hg_apply]
    rw [hx_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal (uniformOn_bool_prob_le hn f x (half_pos hε))
  have hE₂_eq : ((μ n).prod ν).real E₂ = (μ n).real S₂ := by
    rw [show E₂ = S₂ ×ˢ Set.univ by ext p; simp [E₂, S₂, F_sym],
      measureReal_prod_prod, probReal_univ, mul_one]
  exact hE_eq.symm.trans_le ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le E₁ E₂).trans (by linarith [hE₁_bound, hE₂_eq])))

/-- **Symmetrization lemma for empirical averages** (`lem:symmetry` in `arXiv:2303.04728`).

If a sequence of sign-invariant random vectors $X^{(n)}$ in $\mathbb{R}^n$ satisfies empirical
average convergence $\frac{1}{n}\sum_{i=1}^n g(|X_i^{(n)}|) \to
\int_0^\infty g(x)\varphi(x)\,\mathrm{d}x$ in probability for every bounded continuous $g$, then
for every bounded continuous $f : \mathbb{R} \to \mathbb{R}$,
$\frac{1}{n}\sum_{i=1}^n f(X_i^{(n)}) \to
\frac{1}{2}\int_{-\infty}^\infty f(x)\varphi(|x|)\,\mathrm{d}x$ in probability.
(Identical distribution of coordinates is not required by the proof.) -/
theorem tendsto_prob_empiricalAvg_of_signInvariant
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, AEMeasurable (X n) (P n))
    (hsign : ∀ n ≥ 1, ∀ (ε : Fin n → ℝ) (hε_sign : ∀ i, ε i = 1 ∨ ε i = -1),
      (P n).map (fun ω ↦ signVecMul ε hε_sign (X n ω)) = (P n).map (X n))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ici 0))
    (habs : ∀ g : ℝ →ᵇ ℝ, ∀ δ > 0,
      Tendsto (fun n : ℕ ↦ (P n).real
        {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|X n ω i|) - ∫ y in Set.Ici 0, g y * φ y|})
        atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, f (X n ω i) -
        (1 / 2 : ℝ) * ∫ y : ℝ, f y * φ (|y|))|})
      atTop (𝓝 0) := by
  let μ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n)) := fun n ↦ (P n).map (X n)
  have hprob : ∀ n ≥ 1, IsProbabilityMeasure (μ n) := fun _ _ ↦ inferInstance
  have hsign_μ : ∀ n ≥ 1, ∀ (ε : Fin n → ℝ) (hε_sign : ∀ i, ε i = 1 ∨ ε i = -1),
      (μ n).map (signVecMul ε hε_sign) = μ n := fun n hn ε hε_vec ↦ by
    dsimp only [μ]
    rw [AEMeasurable.map_map_of_aemeasurable
      (signVecMul ε hε_vec).continuous.measurable.aemeasurable (hX n hn)]
    exact hsign n hn ε hε_vec
  have h_eq_prob : ∀ (h : ℝ →ᵇ ℝ) (c δ : ℝ) {n : ℕ} (hn : 1 ≤ n) (abs_flag : Bool),
      (μ n).real {x | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, h (if abs_flag then |x i| else x i) - c|} =
      (P n).real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
        h (if abs_flag then |X n ω i| else X n ω i) - c|} := by
    intro h c δ n hn abs_flag
    have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
        δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, h (if abs_flag then |x i| else x i) - c|} := by
      refine measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ h.continuous.measurable.comp ?_)).sub_const c))
      cases abs_flag
      · exact (EuclideanSpace.proj i).continuous.measurable
      · exact continuous_abs.measurable.comp (EuclideanSpace.proj i).continuous.measurable
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable (hX n hn) hS_meas]; rfl
  have habs_μ : ∀ g : ℝ →ᵇ ℝ, ∀ δ > 0,
      Tendsto (fun n : ℕ ↦ (μ n).real
        {x | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) - ∫ y in Set.Ici 0, g y * φ y|})
        atTop (𝓝 0) := fun g δ hδ ↦
    (habs g δ hδ).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      simpa using (h_eq_prob g (∫ y in Set.Ici 0, g y * φ y) δ hn true).symm)
  refine (tendsto_prob_empiricalAvg_of_signInvariant_measure hprob hsign_μ hφ habs_μ f hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa using h_eq_prob f ((1 / 2 : ℝ) * ∫ y : ℝ, f y * φ (|y|)) ε hn false

/-- Raw-function version of `tendsto_prob_empiricalAvg_of_signInvariant` for any continuous
bounded function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_prob_empiricalAvg_of_signInvariant_of_continuous
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, AEMeasurable (X n) (P n))
    (hsign : ∀ n ≥ 1, ∀ (ε : Fin n → ℝ) (hε_sign : ∀ i, ε i = 1 ∨ ε i = -1),
      (P n).map (fun ω ↦ signVecMul ε hε_sign (X n ω)) = (P n).map (X n))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ici 0))
    (habs : ∀ g : ℝ →ᵇ ℝ, ∀ δ > 0,
      Tendsto (fun n : ℕ ↦ (P n).real
        {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|X n ω i|) - ∫ y in Set.Ici 0, g y * φ y|})
        atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, f (X n ω i) -
        (1 / 2 : ℝ) * ∫ y : ℝ, f y * φ (|y|))|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let fBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf C
    (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  simpa [fBCF] using tendsto_prob_empiricalAvg_of_signInvariant hX hsign hφ habs fBCF hε

/-! ### 2. Empirical Distribution Convergence on Normalized Lorentz Balls (`thm:main`) -/

private lemma tendsto_riemannSum_zero_one {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h ((i : ℝ) / n))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, h x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨max (N + 1) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right (N + 1) 1).trans hn
  have hN1 : N + 1 ≤ n := (le_max_left (N + 1) 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle : (N : ℝ) + 1 ≤ n := by exact_mod_cast hN1
  have hn_inv_lt : (n : ℝ)⁻¹ < δ :=
    (inv_anti₀ (by positivity) hle).trans_lt (by simpa [one_div] using hN)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have ha_sub : ∀ k < n, Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc 0 1 := fun k hk ↦ by
    rw [Set.uIcc_of_le (show a k ≤ a (k + 1) by dsimp only [a]; gcongr; omega)]
    refine fun x hx ↦ ⟨le_trans (by dsimp [a]; positivity) hx.1, hx.2.trans ?_⟩
    rw [show a (k + 1) = ((k + 1 : ℕ) : ℝ) / n from rfl, div_le_one hn_pos]
    exact_mod_cast hk
  have hint_sub : ∀ k < n, IntervalIntegrable h volume (a k) (a (k + 1)) := fun k hk ↦
    (hh.mono (ha_sub k hk)).intervalIntegrable
  have hstep : ∀ k : ℕ, a (k + 1) - a k = (n : ℝ)⁻¹ := fun k ↦ by dsimp only [a]; push_cast; ring
  have hsum_int : ∫ x in (0 : ℝ)..1, h x =
      ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), h x := by
    rw [show (0 : ℝ) = a 0 by simp [a], show (1 : ℝ) = a n by simp [a, div_self hn_pos.ne']]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hsum_riem : (n : ℝ)⁻¹ * ∑ i : Fin n, h ((i : ℝ) / n) =
      ∑ k ∈ Finset.range n, ∫ _x in a k..a (k + 1), h (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ h ((k : ℝ) / n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep k]
  have hdiff_bound : ∀ k ∈ Finset.range n,
      ∫ x in a k..a (k + 1), |h (a k) - h x| ≤ (n : ℝ)⁻¹ * (ε / 2) := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by dsimp only [a]; gcongr; omega
    have hpt : ∀ x ∈ Set.Icc (a k) (a (k + 1)), |h (a k) - h x| ≤ ε / 2 := fun x hx ↦ by
      have hak_mem : a k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [a]; positivity, (by dsimp [a]; rw [div_le_one hn_pos]; exact_mod_cast hkn.le)⟩
      have hdist : dist (a k) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (by linarith [hx.2, hstep k] : x - a k ≤ (n : ℝ)⁻¹).trans_lt hn_inv_lt
      simpa [Real.dist_eq] using
        (hδ_prop (a k) hak_mem x (ha_sub k hkn (Set.uIcc_of_le hle ▸ hx)) hdist).le
    refine (intervalIntegral.integral_mono_on hle ((continuousOn_const.sub
      (hh.mono (ha_sub k hkn))).abs).intervalIntegrable intervalIntegrable_const hpt).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep k]
  rw [Real.dist_eq, hsum_riem, hsum_int, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range n, ((∫ _x in a k..a (k + 1), h (a k)) - ∫ x in a k..a (k + 1), h x)|
      ≤ ∑ k ∈ Finset.range n, |(∫ _x in a k..a (k + 1), h (a k)) - ∫ x in a k..a (k + 1), h x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), |h (a k) - h x| := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (hint_sub k (Finset.mem_range.mp hk))]
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun x ↦ h (a k) - h x) (by dsimp only [a]; gcongr; exact Nat.le_succ k)
    _ ≤ ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ * (ε / 2) := Finset.sum_le_sum hdiff_bound
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private lemma limitOrderCurve_nonneg_of_mem_Icc {q : ℝ≥0∞} (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : 0 ≤ limitOrderCurve q x := by
  by_cases hqt : q = ⊤
  · subst hqt; rw [limitOrderCurve_top]; linarith [hx.2]
  · rw [limitOrderCurve_of_ne_top hqt]
    have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hq1).le)
      (sub_nonneg.mpr (Real.rpow_le_one hx.1 hx.2 (sub_nonneg.mpr (invExp_le_one hq.le))))

private lemma limitOrderCurve_le_zero_of_mem_Icc {q : ℝ≥0∞} (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : limitOrderCurve q x ≤ limitOrderCurve q 0 := by
  rw [limitOrderCurve_zero hq]
  by_cases hqt : q = ⊤
  · subst hqt; simp [hx.1]
  · simp only [hqt, ↓reduceIte]; rw [limitOrderCurve_of_ne_top hqt]
    have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    exact mul_le_of_le_one_right (inv_nonneg.mpr (sub_pos.mpr hq1).le)
      (sub_le_self _ (Real.rpow_nonneg hx.1 (1 - invExp q)))

private lemma integral_limitOrderCurve_eq_setIntegral {q : ℝ≥0∞} (hq : 1 < q) (g : ℝ →ᵇ ℝ) :
    ∫ x in (0 : ℝ)..1, g (limitOrderCurve q x) =
      ∫ y in Set.Ici 0, g y * (2 * limitingDensity q y) := by
  by_cases hqt : q = ⊤
  · subst hqt
    have h1 : ∫ x in (0 : ℝ)..1, g (limitOrderCurve ⊤ x) = ∫ y in (0 : ℝ)..1, g y := by
      simp_rw [limitOrderCurve_top]; simp [intervalIntegral.integral_comp_sub_left]
    have heq : Set.EqOn (fun y : ℝ ↦ g y * (2 * limitingDensity ⊤ y))
        ((Set.Icc (0 : ℝ) 1).indicator g) (Set.Ici 0) := fun y hy ↦ by
      rw [Set.mem_Ici] at hy
      simp only [limitingDensity_def, ↓reduceIte, Set.indicator_apply, Set.mem_Icc,
        abs_of_nonneg hy, hy, true_and]
      split_ifs <;> ring
    have h2 : ∫ y in Set.Ici 0, g y * (2 * limitingDensity ⊤ y) = ∫ y in (0 : ℝ)..1, g y := by
      rw [setIntegral_congr_fun measurableSet_Ici heq, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr Set.Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    exact h1.trans h2.symm
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqsub : 0 < q.toReal - 1 := sub_pos.mpr hq1
    let r : ℝ := (q.toReal - 1)⁻¹
    have hr : 0 < r := inv_pos.mpr hqsub
    let Φ : ℝ → ℝ := fun y ↦ (1 - (q.toReal - 1) * y) ^ (r + 1)
    let Φ' : ℝ → ℝ := fun y ↦ -(q.toReal * (1 - (q.toReal - 1) * y) ^ r)
    have hΦ_deriv : ∀ y ∈ Set.uIcc 0 r, HasDerivAt Φ (Φ' y) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (q.toReal - 1) * t) (-(q.toReal - 1)) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).const_mul (q.toReal - 1))).congr_deriv
          (by ring)
      refine (HasDerivAt.rpow_const hlin (p := r + 1)
        (Or.inr (by linarith : (1 : ℝ) ≤ r + 1))).congr_deriv ?_
      dsimp only [Φ', r]; rw [add_sub_cancel_right]
      rw [show -(q.toReal - 1) * ((q.toReal - 1)⁻¹ + 1) = -q.toReal by
        field_simp [hqsub.ne']; ring, neg_mul]
    have hΦ'_cont : ContinuousOn Φ' (Set.uIcc 0 r) :=
      (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hr.le)).neg.continuousOn
    have hΦ_sub : Φ '' Set.uIcc 0 r ⊆ Set.Icc 0 1 := by
      rintro _ ⟨y, hy, rfl⟩; rw [Set.uIcc_of_le hr.le] at hy
      have hbase0 : 0 ≤ 1 - (q.toReal - 1) * y := by
        have hm := mul_le_mul_of_nonneg_left hy.2 hqsub.le
        dsimp only [r] at hm; rw [mul_inv_cancel₀ hqsub.ne'] at hm; linarith
      exact ⟨Real.rpow_nonneg hbase0 _,
        Real.rpow_le_one hbase0 (by nlinarith [hy.1, hqsub.le]) (by positivity)⟩
    have hsub := intervalIntegral.integral_comp_mul_deriv' hΦ_deriv hΦ'_cont
      ((g.continuous.comp_continuousOn (continuousOn_limitOrderCurve hq)).mono hΦ_sub)
    have hΦ0 : Φ 0 = 1 := by simp [Φ]
    have hΦr : Φ r = 0 := by
      dsimp only [Φ, r]; rw [mul_inv_cancel₀ hqsub.ne', sub_self, Real.zero_rpow (by positivity)]
    have hcomp_eq : ∀ y ∈ Set.Icc 0 r, limitOrderCurve q (Φ y) = y := fun y hy ↦ by
      have hbase0 : 0 ≤ 1 - (q.toReal - 1) * y := by
        have hm := mul_le_mul_of_nonneg_left hy.2 hqsub.le
        dsimp only [r] at hm; rw [mul_inv_cancel₀ hqsub.ne'] at hm; linarith
      have hexp_eq : (r + 1) * (1 - invExp q) = 1 := by
        rw [invExp_eq_inv_toReal q]; dsimp only [r]
        field_simp [hqsub.ne', (by linarith : q.toReal ≠ 0)]; ring
      rw [limitOrderCurve_of_ne_top hqt]; dsimp only [Φ]
      rw [← Real.rpow_mul hbase0, hexp_eq, Real.rpow_one]; field_simp [hqsub.ne']; ring
    have hleft_eq : ∫ y in (0 : ℝ)..r, ((⇑g ∘ limitOrderCurve q) ∘ Φ) y * Φ' y =
        -(∫ y in (0 : ℝ)..r, g y * (q.toReal * (1 - (q.toReal - 1) * y) ^ r)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hr.le] at hy; dsimp only [Function.comp_apply, Φ']
      rw [hcomp_eq y hy]; ring
    rw [hΦ0, hΦr, intervalIntegral.integral_symm 0 1, hleft_eq, neg_inj] at hsub
    have heq : Set.EqOn (fun y : ℝ ↦ g y * (2 * limitingDensity q y))
        ((Set.Icc 0 r).indicator fun y ↦ g y * (q.toReal * (1 - (q.toReal - 1) * y) ^ r))
        (Set.Ici 0) := fun y hy ↦ by
      rw [Set.mem_Ici] at hy
      simp only [limitingDensity_def, hqt, ↓reduceIte, Set.indicator_apply, Set.mem_Icc, r,
        abs_of_nonneg hy, hy, true_and]
      split_ifs <;> ring
    have hright_eq : ∫ y in Set.Ici 0, g y * (2 * limitingDensity q y) =
        ∫ y in (0 : ℝ)..r, g y * (q.toReal * (1 - (q.toReal - 1) * y) ^ r) := by
      rw [setIntegral_congr_fun measurableSet_Ici heq, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr Set.Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr.le]
    exact hsub.symm.trans hright_eq.symm

private lemma integrableOn_two_mul_limitingDensity {q : ℝ≥0∞} (hq : 1 < q) :
    IntegrableOn (fun x ↦ 2 * limitingDensity q x) (Set.Ici 0) := by
  have hint_full : Integrable (limitingDensity q) volume := by
    by_cases hqt : q = ⊤
    · subst hqt
      rw [show limitingDensity ⊤ = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1 / 2) by
        ext x; simp [limitingDensity_def, Set.indicator_apply, abs_le]]
      exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      let r : ℝ := (q.toReal - 1)⁻¹
      rw [show limitingDensity q = (Set.Icc (-r) r).indicator
          (fun x ↦ (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r) by
        ext x; simp [limitingDensity_def, hqt, Set.indicator_apply, abs_le, r]]
      exact (ContinuousOn.integrableOn_Icc (continuous_const.mul ((continuous_const.sub
        (continuous_const.mul continuous_abs)).rpow_const fun _ ↦
          Or.inr (inv_pos.mpr (sub_pos.mpr hq1)).le)).continuousOn).integrable_indicator
        measurableSet_Icc
  exact (hint_full.const_mul 2).integrableOn

private lemma integral_limitingMeasure_eq {q : ℝ≥0∞} (hq : 1 < q) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂limitingMeasure q =
      (1 / 2 : ℝ) * ∫ x : ℝ, f x * (2 * limitingDensity q (|x|)) := by
  rw [limitingMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_limitingDensity q).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (limitingDensity q x)).toReal • f x) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (f x * (2 * limitingDensity q (|x|))) := funext fun x ↦ by
    rw [ENNReal.toReal_ofReal (limitingDensity_nonneg hq x), smul_eq_mul,
      show limitingDensity q (|x|) = limitingDensity q x by
        rcases abs_choice x with h | h <;> simp [h]]; ring
  rw [heq, integral_const_mul]

/-- Convergence in probability of the empirical average of $g(|\widetilde{X}_i^{(n)}|)$ on the
normalized Lorentz ball $\widetilde{\mathbb{D}}_{q,1}^n$ for $1 < q \le \infty$. -/
theorem tendsto_prob_empiricalAvg_abs_lorentz {q : ℝ≥0∞} (hq : 1 < q) (g : ℝ →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) -
        ∫ y in Set.Ici 0, g y * (2 * limitingDensity q y)|})
      atTop (𝓝 0) := by
  let M : ℝ := limitOrderCurve q 0 + 1
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (g.continuous.continuousOn (s := Set.Icc 0 M)))
    (ε / 2) (half_pos hε)
  obtain ⟨a, _, ha_top, haδ_zero, haδ_le⟩ :=
    exists_seq_tendsto_atTop_mul_approxErrorScale_tendsto_zero hq
  let L : ℝ := ∫ y in Set.Ici 0, g y * (2 * limitingDensity q y)
  have hriem : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (limitOrderCurve q ((i : ℝ) / n))) atTop (𝓝 L) := by
    dsimp only [L]; rw [← integral_limitOrderCurve_eq_setIntegral hq g]
    exact tendsto_riemannSum_zero_one
      (g.continuous.comp_continuousOn (continuousOn_limitOrderCurve hq))
  obtain ⟨N_r, hN_r⟩ := Metric.tendsto_atTop.mp hriem (ε / 2) (half_pos hε)
  have hev_riem : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, g (limitOrderCurve q ((i : ℝ) / n)) - L| < ε / 2 :=
    eventually_atTop.mpr ⟨N_r, fun n hn ↦ by simpa [Real.dist_eq] using hN_r n hn⟩
  have hev_err : ∀ᶠ n : ℕ in atTop, a n * approxErrorScale q n < δ :=
    haδ_zero.eventually (gt_mem_nhds hδ_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_sup_abs_rearr_sub_limitOrderCurve hq ha_top)
  filter_upwards [eventually_ge_atTop 1, hev_riem, hev_err] with n hn hriem_lt herr_lt
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine measureReal_mono fun x hx ↦ ?_
  by_contra hnot
  have hsup_lt : (⨆ i : Fin n,
      |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)|) <
      a n * approxErrorScale q n := lt_of_not_ge hnot
  have hcoord_diff : ∀ i : Fin n,
      |g (nonIncreasingAbsRearr x i) - g (limitOrderCurve q ((i : ℝ) / n))| < ε / 2 := fun i ↦ by
    have hi_mem : ((i : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast i.isLt.le)⟩
    have hG_mem : limitOrderCurve q ((i : ℝ) / n) ∈ Set.Icc 0 M :=
      ⟨limitOrderCurve_nonneg_of_mem_Icc hq hi_mem,
        (limitOrderCurve_le_zero_of_mem_Icc hq hi_mem).trans (by dsimp [M]; linarith)⟩
    have hdiff_i : |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)| <
        a n * approxErrorScale q n :=
      (le_ciSup (f := fun j : Fin n ↦
        |nonIncreasingAbsRearr x j - limitOrderCurve q ((j : ℝ) / n)|)
        (Set.Finite.bddAbove (Set.finite_range _)) i).trans_lt hsup_lt
    have hx_mem : nonIncreasingAbsRearr x i ∈ Set.Icc 0 M :=
      ⟨nonIncreasingAbsRearr_nonneg x i, by
        have := limitOrderCurve_le_zero_of_mem_Icc hq hi_mem
        have := haδ_le n; dsimp only [M]; linarith [(abs_lt.mp hdiff_i).2]⟩
    exact hδ_prop (nonIncreasingAbsRearr x i) hx_mem (limitOrderCurve q ((i : ℝ) / n)) hG_mem
      (by simpa [Real.dist_eq] using hdiff_i.trans herr_lt)
  have hsum_diff : |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (limitOrderCurve q ((i : ℝ) / n))| < ε / 2 := by
    rw [← sum_nonIncreasingAbsRearr_map x g, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hn_pos.le)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ ↦ hcoord_diff i) (inv_pos.mpr hn_pos)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]
  have htri : |(n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|) - L| < ε := by
    have h1 := abs_sub_le ((n : ℝ)⁻¹ * ∑ i : Fin n, g (|x i|))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, g (limitOrderCurve q ((i : ℝ) / n))) L
    linarith
  exact (not_le_of_gt htri) hx

/-- **Empirical coordinate distribution convergence** (`thm:main` in `arXiv:2303.04728`, canonical
`normalizedLorentzUniformMeasure` form): for $1 < q \le \infty$ and every bounded continuous
$f : \mathbb{R} \to \mathbb{R}$,
$\frac{1}{n}\sum_{i=1}^n f(x_i) \to \int_{\mathbb{R}} f \,\mathrm{d}\nu_{q,1}$ in probability. -/
theorem tendsto_prob_empiricalAvg_lorentz_measure {q : ℝ≥0∞} (hq : 1 < q) (f : ℝ →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂limitingMeasure q|})
      atTop (𝓝 0) := by
  rw [integral_limitingMeasure_eq hq f]
  refine tendsto_prob_empiricalAvg_of_signInvariant_measure
    (fun n hn ↦ isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn)
    (fun n hn ε hε_vec ↦ normalizedLorentzUniformMeasure_map_signVecMul q 1 hn ε hε_vec)
    (integrableOn_two_mul_limitingDensity hq)
    (fun g δ hδ ↦ tendsto_prob_empiricalAvg_abs_lorentz hq g hδ) f hε

/-- **Empirical coordinate distribution convergence** (`thm:main` in `arXiv:2303.04728`, general
`HasLaw` form): for $1 < q \le \infty$, any sequence $X^{(n)}$ uniformly distributed on
$\widetilde{\mathbb{D}}_{q,1}^n$, and every bounded continuous $f : \mathbb{R} \to \mathbb{R}$,
$\frac{1}{n}\sum_{i=1}^n f(X_i^{(n)}) \to \int_{\mathbb{R}} f \,\mathrm{d}\nu_{q,1}$ in
probability. -/
theorem tendsto_prob_empiricalAvg_lorentz
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (X n ω i) - ∫ y, f y ∂limitingMeasure q|})
      atTop (𝓝 0) := by
  refine (tendsto_prob_empiricalAvg_lorentz_measure hq f hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂limitingMeasure q|} :=
    measurableSet_le measurable_const ((continuous_abs.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦
        f.continuous.comp (EuclideanSpace.proj i).continuous)).sub continuous_const)).measurable)
  rw [Measure.real, Measure.real, ← (hX n hn).map_eq,
    Measure.map_apply_of_aemeasurable (hX n hn).aemeasurable hS_meas]; rfl

/-- Raw-function version of `tendsto_prob_empiricalAvg_lorentz` for any continuous bounded
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_prob_empiricalAvg_lorentz_of_continuous
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {f : ℝ → ℝ} (hf : Continuous f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (X n ω i) - ∫ y, f y ∂limitingMeasure q|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let fBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf C
    (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  simpa [fBCF] using tendsto_prob_empiricalAvg_lorentz hq hX fBCF hε

/-- Single-probability-space `TendstoInMeasure` form of `tendsto_prob_empiricalAvg_lorentz`. -/
theorem tendstoInMeasure_empiricalAvg_lorentz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) P)
    (f : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (X n ω i)) atTop
      (fun _ ↦ ∫ y, f y ∂limitingMeasure q) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  simpa only [Real.dist_eq] using tendsto_prob_empiricalAvg_lorentz
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hq hX f hε

private lemma bcf_nnreal_toReal_bound (f : ℝ →ᵇ ℝ≥0) :
    ∃ C : ℝ, ∀ x : ℝ, ‖(f x : ℝ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.bounded
  refine ⟨(f 0 : ℝ) + C, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (f x).coe_nonneg]
  have hdx : |(f x : ℝ) - (f 0 : ℝ)| ≤ C := by
    simpa [NNReal.dist_eq, Real.dist_eq] using hC x 0
  linarith [(abs_le.mp hdx).2]

private def bcfNNRealToReal (f : ℝ →ᵇ ℝ≥0) : ℝ →ᵇ ℝ :=
  let hbdd := bcf_nnreal_toReal_bound f
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (f x : ℝ))
    (NNReal.continuous_coe.comp f.continuous) hbdd.choose hbdd.choose_spec

private lemma probabilityMeasure_toWeakDualBCNN_eq_integral (μ : ProbabilityMeasure ℝ)
    (f : ℝ →ᵇ ℝ≥0) :
    ((μ.toWeakDualBCNN f : ℝ≥0) : ℝ) = ∫ x, bcfNNRealToReal f x ∂(μ : Measure ℝ) := by
  rw [ProbabilityMeasure.toWeakDualBCNN_apply]
  have hf_eq : (fun x : ℝ ↦ (f x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (bcfNNRealToReal f x) := by
    ext x; simp [bcfNNRealToReal]
  have hint : Integrable (bcfNNRealToReal f) (μ : Measure ℝ) :=
    (bcfNNRealToReal f).integrable (μ : Measure ℝ)
  rw [hf_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ by dsimp [bcfNNRealToReal]; positivity),
    ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ by dsimp [bcfNNRealToReal]; positivity)]

/-- Weak convergence in probability of the empirical probability measure
$L_{\widetilde{X}^{(n)}} = \frac{1}{n}\sum_{i=1}^n \delta_{\widetilde{X}_i^{(n)}}$ in
`ProbabilityMeasure ℝ` to `limitingProbMeasure q hq`. -/
theorem tendsto_prob_empiricalMeasure_lorentz
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 (limitingProbMeasure q hq)) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real
      {ω | TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X (n + 1) ω i)
        ∉ U})
      atTop (𝓝 0) := by
  let Φ : ProbabilityMeasure ℝ → ((ℝ →ᵇ ℝ≥0) → ℝ≥0) := fun μ f ↦ μ.toWeakDualBCNN f
  have hΦ_ind : Topology.IsInducing Φ := by
    have h1 := (ProbabilityMeasure.toFiniteMeasure_isEmbedding ℝ).isInducing
    have h2 := (FiniteMeasure.isEmbedding_toWeakDualBCNN ℝ).isInducing
    have h3 : Topology.IsInducing (fun (φ : WeakDual ℝ≥0 (ℝ →ᵇ ℝ≥0)) (f : ℝ →ᵇ ℝ≥0) ↦ φ f) :=
      (WeakBilin.isEmbedding ContinuousLinearMap.coe_injective).isInducing
    exact h3.comp (h2.comp h1)
  rw [hΦ_ind.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨s, t, ht, htV⟩ := hV
  have hδ : ∀ f : s, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball (Φ (limitingProbMeasure q hq) f.1) δ ⊆ t f.1 := fun f ↦
    Metric.mem_nhds_iff.mp (ht f.1)
  choose δ hδ_pos hδ_ball using hδ
  let S_bad (f : s) (n : ℕ) : Set (Ω (n + 1)) :=
    {ω | δ f ≤ |((TauCeti.Probability.empiricalMeasureOfFintype
      (fun i : Fin (n + 1) ↦ X (n + 1) ω i)).toWeakDualBCNN f.1 : ℝ) -
      ((limitingProbMeasure q hq).toWeakDualBCNN f.1 : ℝ)|}
  have h_sub : ∀ n : ℕ,
      {ω | TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X (n + 1) ω i)
        ∉ U} ⊆ ⋃ f ∈ (Finset.univ : Finset s), S_bad f n := by
    intro n ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists] at hnot
    exact hω (hVU (htV fun f hf ↦ hδ_ball ⟨f, hf⟩ (by
      simpa [S_bad, Φ, NNReal.dist_eq, Real.dist_eq] using hnot ⟨f, hf⟩)))
  have h_term_lim : ∀ f : s,
      Tendsto (fun n : ℕ ↦ (P (n + 1)).real (S_bad f n)) atTop (𝓝 0) := fun f ↦ by
    have hlim := (tendsto_prob_empiricalAvg_lorentz hq hX (bcfNNRealToReal f.1)
      (hδ_pos f)).comp (tendsto_add_atTop_nat 1)
    refine hlim.congr fun n ↦ congrArg (P (n + 1)).real (Set.ext fun ω ↦ ?_)
    simp only [S_bad, Set.mem_ofPred_eq]
    have hcoe : (limitingProbMeasure q hq : Measure ℝ) = limitingMeasure q := rfl
    rw [probabilityMeasure_toWeakDualBCNN_eq_integral,
      probabilityMeasure_toWeakDualBCNN_eq_integral, hcoe,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (bcfNNRealToReal f.1).continuous.stronglyMeasurable]
    simp [Fintype.card_fin, smul_eq_mul]
  have h_sum_lim : Tendsto (fun n : ℕ ↦ ∑ f : s, (P (n + 1)).real (S_bad f n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset s)
      fun f _ ↦ h_term_lim f
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_lim
  exact Eventually.of_forall fun n ↦
    (measureReal_mono (h_sub n) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)

/-- Lévy–Prokhorov distance convergence in probability of the empirical measure
$L_{\widetilde{X}^{(n)}}$ to `limitingProbMeasure q hq`. -/
theorem tendsto_prob_levyProkhorov_empiricalMeasure_lorentz
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real
      {ω | ε ≤ dist (LevyProkhorov.ofMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X (n + 1) ω i)))
        (LevyProkhorov.ofMeasure (limitingProbMeasure q hq))})
      atTop (𝓝 0) := by
  let U : Set (ProbabilityMeasure ℝ) :=
    {μ | dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure (limitingProbMeasure q hq)) < ε}
  have hU_mem : U ∈ 𝓝 (limitingProbMeasure q hq) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hε)
  refine (tendsto_prob_empiricalMeasure_lorentz hq hX hU_mem).congr fun n ↦ ?_
  congr 1; ext ω; simp [U, not_lt]

/-- Single-probability-space `TendstoInMeasure` form of empirical-measure convergence in the
Lévy–Prokhorov metric. -/
theorem tendstoInMeasure_empiricalMeasure_lorentz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ LevyProkhorov.ofMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X (n + 1) ω i)))
      atTop (fun _ ↦ LevyProkhorov.ofMeasure (limitingProbMeasure q hq)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  exact tendsto_prob_levyProkhorov_empiricalMeasure_lorentz
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hq hX hε

/-! ### 3. Weak Poincaré–Maxwell–Borel Principle (`cor:coordinates`) -/

private lemma norm_prod_bcf_le {k : ℕ} (g : Fin k → ℝ →ᵇ ℂ) (v : Fin k → ℝ) :
    ‖∏ j : Fin k, g j (v j)‖ ≤ ∏ j : Fin k, ‖g j‖ := by
  rw [norm_prod]
  exact Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun j s hjs ih ↦ by
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
    exact mul_le_mul ((g j).norm_coe_le_norm _) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg _)

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m.descFactorial k : ℝ) / (m : ℝ) ^ k) atTop (𝓝 1) := by
  have hprod : Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / m)) atTop (𝓝 1) := by
    have hterm : ∀ i ∈ Finset.range k,
        Tendsto (fun m : ℕ ↦ (1 : ℝ) - (i : ℝ) / m) atTop (𝓝 1) := fun i _ ↦ by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range k) hterm
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with m hm
  have hkm : k ≤ m := (le_max_left k 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right k 1).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hpow : (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub ((Finset.mem_range.mp hi).trans_le hkm).le, sub_div, div_self hm_pos.ne']

private lemma tendsto_prob_empiricalAvg_complex_lorentz {q : ℝ≥0∞} (hq : 1 < q) (g : ℝ →ᵇ ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | ε ≤ ‖(n : ℂ)⁻¹ * ∑ i : Fin n, g (x i) - ∫ y, g y ∂limitingMeasure q‖})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (limitingMeasure q) := isProbabilityMeasure_limitingMeasure hq
  let g_re : ℝ →ᵇ ℝ := Complex.reCLM.compLeftContinuousBounded ℝ g
  let g_im : ℝ →ᵇ ℝ := Complex.imCLM.compLeftContinuousBounded ℝ g
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (normalizedLorentzUniformMeasure q 1 n).real
        {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g_re (x i) - ∫ y, g_re y ∂limitingMeasure q|} +
      (normalizedLorentzUniformMeasure q 1 n).real
        {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g_im (x i) - ∫ y, g_im y ∂limitingMeasure q|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_prob_empiricalAvg_lorentz_measure hq g_re (half_pos hε)).add
        (tendsto_prob_empiricalAvg_lorentz_measure hq g_im (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  have hint : Integrable g (limitingMeasure q) := g.integrable (limitingMeasure q)
  have h_re_int : (∫ y, g y ∂limitingMeasure q).re = ∫ y, g_re y ∂limitingMeasure q := by
    simpa [g_re] using (Complex.reCLM.integral_comp_comm hint).symm
  have h_im_int : (∫ y, g y ∂limitingMeasure q).im = ∫ y, g_im y ∂limitingMeasure q := by
    simpa [g_im] using (Complex.imCLM.integral_comp_comm hint).symm
  have hsub : {x : EuclideanSpace ℝ (Fin n) |
        ε ≤ ‖(n : ℂ)⁻¹ * ∑ i : Fin n, g (x i) - ∫ y, g y ∂limitingMeasure q‖} ⊆
      {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g_re (x i) - ∫ y, g_re y ∂limitingMeasure q|} ∪
      {x | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g_im (x i) - ∫ y, g_im y ∂limitingMeasure q|} := by
    intro x hx; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
    let z : ℂ := (n : ℂ)⁻¹ * ∑ i : Fin n, g (x i) - ∫ y, g y ∂limitingMeasure q
    exact (not_le_of_gt ((Complex.norm_le_abs_re_add_abs_im z).trans_lt (by
      linarith [show |z.re| < ε / 2 by simpa [z, g_re, h_re_int] using hnot.1,
        show |z.im| < ε / 2 by simpa [z, g_im, h_im_int] using hnot.2]))) hx
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

private lemma tendsto_prob_prod_empiricalAvg_lorentz {q : ℝ≥0∞} (hq : 1 < q) (k : ℕ)
    (g : Fin k → ℝ →ᵇ ℂ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | ε ≤ ‖(∏ j : Fin k, (n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i)) -
        ∏ j : Fin k, ∫ y, g j y ∂limitingMeasure q‖})
      atTop (𝓝 0) := by
  let L : Fin k → ℂ := fun j ↦ ∫ y, g j y ∂limitingMeasure q
  let F : (Fin k → ℂ) → ℂ := fun v ↦ ∏ j : Fin k, v j
  have hF_cont : ContinuousAt F L :=
    (continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply j).continuousAt
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin k,
      (normalizedLorentzUniformMeasure q 1 n).real
        {x | δ ≤ ‖(n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i) - L j‖}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_prob_empiricalAvg_complex_lorentz hq (g j) hδ_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  have hsub : {x : EuclideanSpace ℝ (Fin n) |
        ε ≤ ‖(∏ j : Fin k, (n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i)) - ∏ j : Fin k, L j‖} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin k)),
        {x | δ ≤ ‖(n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i) - L j‖} := by
    intro x hx; by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists,
      Set.mem_ofPred_eq, not_le] at hnot
    have hdist : dist (fun j ↦ (n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i)) L < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro j; simpa [dist_eq_norm] using hnot j
    exact (not_le_of_gt (by simpa [F, L, dist_eq_norm] using hδ_prop hdist)) hx
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)

private lemma tendsto_integral_of_tendsto_prob_of_bounded
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : (n : ℕ) → Measure (α n)} (hprob : ∀ n ≥ 1, IsProbabilityMeasure (μ n))
    {Y : (n : ℕ) → α n → ℂ} (hY_meas : ∀ n ≥ 1, StronglyMeasurable (Y n))
    {M : ℝ} (hM : 0 ≤ M) (hY_bdd : ∀ n ≥ 1, ∀ x, ‖Y n x‖ ≤ M)
    {L : ℂ} (hL_bdd : ‖L‖ ≤ M)
    (hprob_lim : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (μ n).real {x | ε ≤ ‖Y n x - L‖}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x, Y n x ∂(μ n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hprob_lim (ε / 2) hε2)
    (ε / (4 * (M + 1))) (by positivity)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have _ : IsProbabilityMeasure (μ n) := hprob n hn1
  have hY_int : Integrable (Y n) (μ n) :=
    Integrable.of_bound (hY_meas n hn1).aestronglyMeasurable M (ae_of_all _ (hY_bdd n hn1))
  have hL_int : Integrable (fun _ ↦ L) (μ n) := integrable_const L
  have hdiff_int : Integrable (fun x ↦ ‖Y n x - L‖) (μ n) := (hY_int.sub hL_int).norm
  let S : Set (α n) := {x | ε / 2 ≤ ‖Y n x - L‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (((hY_meas n hn1).sub stronglyMeasurable_const).norm.measurable)
  have hS_lt : (μ n).real S < ε / (4 * (M + 1)) := by
    have h := hN₁ n ((le_max_left N₁ 1).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  have h_on_S : ∫ x in S, ‖Y n x - L‖ ∂(μ n) ≤ (μ n).real S * (2 * (M + 1)) := by
    calc ∫ x in S, ‖Y n x - L‖ ∂(μ n)
        ≤ ∫ _x in S, (2 * (M + 1) : ℝ) ∂(μ n) :=
          setIntegral_mono_on hdiff_int.integrableOn integrableOn_const hS_meas fun x _ ↦
            (norm_sub_le _ _).trans (by linarith [hY_bdd n hn1 x, hL_bdd])
      _ = (μ n).real S * (2 * (M + 1)) := by rw [setIntegral_const, smul_eq_mul]
  have h_on_Sc : ∫ x in Sᶜ, ‖Y n x - L‖ ∂(μ n) ≤ ε / 2 := by
    calc ∫ x in Sᶜ, ‖Y n x - L‖ ∂(μ n)
        ≤ ∫ _x in Sᶜ, (ε / 2 : ℝ) ∂(μ n) :=
          setIntegral_mono_on hdiff_int.integrableOn integrableOn_const hS_meas.compl
            fun x hx ↦ (lt_of_not_ge (by simpa [S] using hx)).le
      _ = (μ n).real Sᶜ * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right measureReal_le_one hε2.le
      _ = ε / 2 := one_mul _
  rw [dist_eq_norm, show (∫ x, Y n x ∂(μ n)) - L = ∫ x, (Y n x - L) ∂(μ n) by
    rw [integral_sub hY_int hL_int, integral_const, probReal_univ, one_smul]]
  calc ‖∫ x, (Y n x - L) ∂(μ n)‖
      ≤ ∫ x, ‖Y n x - L‖ ∂(μ n) := norm_integral_le_integral_norm _
    _ = (∫ x in S, ‖Y n x - L‖ ∂(μ n)) + ∫ x in Sᶜ, ‖Y n x - L‖ ∂(μ n) :=
        (integral_add_compl hS_meas hdiff_int).symm
    _ ≤ (μ n).real S * (2 * (M + 1)) + ε / 2 := add_le_add h_on_S h_on_Sc
    _ < (ε / (4 * (M + 1))) * (2 * (M + 1)) + ε / 2 := by gcongr
    _ = ε := by field_simp [(by linarith : M + 1 ≠ 0)]; ring

private lemma integral_prod_prefix_eq_integral_inj_avg {q : ℝ≥0∞}
    {k m : ℕ} (hkm : k ≤ m) (hm : 1 ≤ m) (g : Fin k → ℝ →ᵇ ℂ) :
    ∫ x, (∏ j : Fin k, g j (x (Fin.castLE hkm j))) ∂(normalizedLorentzUniformMeasure q 1 m) =
      ∫ x, ((m.descFactorial k : ℂ)⁻¹ *
        ∑ ι : Fin k ↪ Fin m, ∏ j : Fin k, g j (x (ι j)))
        ∂(normalizedLorentzUniformMeasure q 1 m) := by
  let μ := normalizedLorentzUniformMeasure q 1 m
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hm
  have hF_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin k, g j (x (Fin.castLE hkm j))) :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (g j).continuous.comp (EuclideanSpace.proj (Fin.castLE hkm j)).continuous
  have hterm_eq : ∀ ι : Fin k ↪ Fin m,
      ∫ x, (∏ j : Fin k, g j (x (Fin.castLE hkm j))) ∂μ =
        ∫ x, (∏ j : Fin k, g j (x (ι j))) ∂μ := fun ι ↦ by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Fin.castLE hkm) (fun j ↦ ι j) (Fin.castLE_injective hkm) ι.injective
    have hμ : μ.map (permVec σ) = μ := normalizedLorentzUniformMeasure_map_permVec q 1 hm σ
    conv_lhs => rw [← hμ, integral_map (permVec σ).continuous.measurable.aemeasurable
      hF_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun j _ ↦ by
      rw [permVec_apply, hσ j])
  have hint_inj : ∀ ι : Fin k ↪ Fin m,
      Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin k, g j (x (ι j))) μ := fun ι ↦
    Integrable.of_bound
      ((continuous_finsetProd Finset.univ fun j _ ↦
        (g j).continuous.comp (EuclideanSpace.proj (ι j)).continuous).aestronglyMeasurable)
      (∏ j : Fin k, ‖g j‖) (ae_of_all _ fun x ↦ norm_prod_bcf_le g (fun j ↦ x (ι j)))
  have hdesc_ne : (m.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkm).ne'
  rw [integral_const_mul, integral_finsetSum Finset.univ fun ι _ ↦ hint_inj ι]
  have hsum_eq : ∑ ι : Fin k ↪ Fin m, ∫ x, (∏ j : Fin k, g j (x (ι j))) ∂μ =
      (m.descFactorial k : ℂ) * ∫ x, (∏ j : Fin k, g j (x (Fin.castLE hkm j))) ∂μ := by
    simp_rw [← hterm_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hdesc_ne, one_mul]

private lemma norm_prod_le_prod_of_nonneg {k : ℕ} {a b : Fin k → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) : ∏ j : Fin k, a j ≤ ∏ j : Fin k, b j :=
  Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun j s hjs ih ↦ by
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
    exact mul_le_mul (hab j) ih (Finset.prod_nonneg fun i _ ↦ ha i)
      ((ha j).trans (hab j))

private lemma inj_avg_sub_prod_avg_norm_le {k m : ℕ} (hkm : k ≤ m) (hm1 : 1 ≤ m)
    (g : Fin k → ℝ →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖(m.descFactorial k : ℂ)⁻¹ * (∑ ι : Fin k ↪ Fin m, ∏ j : Fin k, g j (x (ι j))) -
      ∏ j : Fin k, (m : ℂ)⁻¹ * ∑ i : Fin m, g j (x i)‖ ≤
      2 * (1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k) * ∏ j : Fin k, ‖g j‖ := by
  classical
  let M : ℝ := ∏ j : Fin k, ‖g j‖
  have hM_nn : 0 ≤ M := Finset.prod_nonneg fun j _ ↦ norm_nonneg (g j)
  have hprod_exp : (∏ j : Fin k, (m : ℂ)⁻¹ * ∑ i : Fin m, g j (x i)) =
      (m : ℂ)⁻¹ ^ k * ∑ α : Fin k → Fin m, ∏ j : Fin k, g j (x (α j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_sum]
  let S_inj := (Finset.univ : Finset (Fin k → Fin m)).filter Function.Injective
  let S_non := (Finset.univ : Finset (Fin k → Fin m)).filter (fun α ↦ ¬Function.Injective α)
  have hsplit_sum : ∑ α : Fin k → Fin m, ∏ j : Fin k, g j (x (α j)) =
      (∑ α ∈ S_inj, ∏ j : Fin k, g j (x (α j))) +
        ∑ α ∈ S_non, ∏ j : Fin k, g j (x (α j)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective _).symm
  have hinj_sum : ∑ α ∈ S_inj, ∏ j : Fin k, g j (x (α j)) =
      ∑ ι : Fin k ↪ Fin m, ∏ j : Fin k, g j (x (ι j)) :=
    (Finset.sum_bij (fun (ι : Fin k ↪ Fin m) _ ↦ (ι : Fin k → Fin m))
      (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.injective⟩)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun α hα ↦ ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hcard_inj : S_inj.card = m.descFactorial k := by
    simpa [Fintype.card_embedding_eq] using (Finset.card_bij
      (fun (ι : Fin k ↪ Fin m) _ ↦ (ι : Fin k → Fin m))
      (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.injective⟩)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun α hα ↦ ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)).symm
  have hcard_non : S_non.card = m ^ k - m.descFactorial k := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Fin m))) Function.Injective
    change S_inj.card + S_non.card = (Finset.univ : Finset (Fin k → Fin m)).card at htot
    simp at htot; omega
  let sumInj : ℂ := ∑ ι : Fin k ↪ Fin m, ∏ j : Fin k, g j (x (ι j))
  let sumNon : ℂ := ∑ α ∈ S_non, ∏ j : Fin k, g j (x (α j))
  have hdiff_id : (m.descFactorial k : ℂ)⁻¹ * sumInj -
      ∏ j : Fin k, (m : ℂ)⁻¹ * ∑ i : Fin m, g j (x i) =
      ((m.descFactorial k : ℂ)⁻¹ - (m : ℂ)⁻¹ ^ k) * sumInj - (m : ℂ)⁻¹ ^ k * sumNon := by
    rw [hprod_exp, hsplit_sum, hinj_sum]; change _ - _ * (sumInj + sumNon) = _; ring
  have hnorm_inj : ‖sumInj‖ ≤ (m.descFactorial k : ℝ) * M :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ι _ ↦
      norm_prod_bcf_le g (fun j ↦ x (ι j))).trans_eq (by simp [Fintype.card_embedding_eq, M]))
  have hnorm_non : ‖sumNon‖ ≤ ((m ^ k - m.descFactorial k : ℕ) : ℝ) * M :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ ↦
      norm_prod_bcf_le g (fun j ↦ x (α j))).trans_eq (by
        rw [Finset.sum_const, hcard_non, nsmul_eq_mul]))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hdesc_pos : (0 : ℝ) < m.descFactorial k := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkm)
  have hinv_diff_nn : 0 ≤ (m.descFactorial k : ℝ)⁻¹ - (m : ℝ)⁻¹ ^ k := by
    rw [sub_nonneg, inv_pow]
    exact inv_anti₀ hdesc_pos (by exact_mod_cast Nat.descFactorial_le_pow m k)
  have hnorm_coeff1 : ‖(m.descFactorial k : ℂ)⁻¹ - (m : ℂ)⁻¹ ^ k‖ =
      (m.descFactorial k : ℝ)⁻¹ - (m : ℝ)⁻¹ ^ k := by
    rw [show ((m.descFactorial k : ℂ)⁻¹ - (m : ℂ)⁻¹ ^ k) =
      (((m.descFactorial k : ℝ)⁻¹ - (m : ℝ)⁻¹ ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv_diff_nn]
  have hterm1 : ‖((m.descFactorial k : ℂ)⁻¹ - (m : ℂ)⁻¹ ^ k) * sumInj‖ ≤
      (1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k) * M := by
    rw [norm_mul, hnorm_coeff1]
    refine (mul_le_mul_of_nonneg_left hnorm_inj hinv_diff_nn).trans_eq ?_
    rw [inv_pow]; field_simp [hdesc_pos.ne', hm_pos.ne']
  have hterm2 : ‖(m : ℂ)⁻¹ ^ k * sumNon‖ ≤ (1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k) * M := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hnorm_non (by positivity)).trans_eq ?_
    rw [Nat.cast_sub (Nat.descFactorial_le_pow m k), Nat.cast_pow, inv_pow]
    field_simp [hm_pos.ne']
  rw [hdiff_id]
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Factorized complex-valued convergence of expectations of the first $k$ coordinates under
`normalizedLorentzUniformMeasure`. -/
theorem tendsto_integral_prod_prefix_lorentz {q : ℝ≥0∞} (hq : 1 < q) (k : ℕ)
    (g : Fin k → ℝ →ᵇ ℂ) :
    Tendsto (fun n : ℕ ↦
      ∫ x, (∏ j : Fin k, g j (x (Fin.castLE (Nat.le_add_left k n) j)))
        ∂(normalizedLorentzUniformMeasure q 1 (n + k)))
      atTop (𝓝 (∏ j : Fin k, ∫ y, g j y ∂limitingMeasure q)) := by
  let L : ℂ := ∏ j : Fin k, ∫ y, g j y ∂limitingMeasure q
  let M : ℝ := ∏ j : Fin k, ‖g j‖
  have hM_nn : 0 ≤ M := Finset.prod_nonneg fun j _ ↦ norm_nonneg (g j)
  have _ : IsProbabilityMeasure (limitingMeasure q) := isProbabilityMeasure_limitingMeasure hq
  have hL_bdd : ‖L‖ ≤ M := by
    dsimp only [L, M]; rw [norm_prod]
    exact norm_prod_le_prod_of_nonneg (fun _ ↦ norm_nonneg _) fun j ↦
      (norm_integral_le_integral_norm _).trans ((integral_mono ((g j).integrable _).norm
        (integrable_const _) fun y ↦ (g j).norm_coe_le_norm y).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  let Y : (n : ℕ) → EuclideanSpace ℝ (Fin n) → ℂ := fun n x ↦
    ∏ j : Fin k, (n : ℂ)⁻¹ * ∑ i : Fin n, g j (x i)
  have hY_meas : ∀ n ≥ 1, StronglyMeasurable (Y n) := fun n _ ↦
    (continuous_finsetProd Finset.univ fun j _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦
        (g j).continuous.comp (EuclideanSpace.proj i).continuous)).stronglyMeasurable
  have hY_bdd : ∀ n ≥ 1, ∀ x, ‖Y n x‖ ≤ M := fun n hn x ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Y, M]; rw [norm_prod]
    refine norm_prod_le_prod_of_nonneg (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have hsum : ∑ i : Fin n, ‖g j (x i)‖ ≤ (n : ℝ) * ‖g j‖ :=
      (Finset.sum_le_sum fun i _ ↦ (g j).norm_coe_le_norm _).trans_eq (by simp)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  have hY_lim : Tendsto (fun n : ℕ ↦
      ∫ x, Y (n + k) x ∂(normalizedLorentzUniformMeasure q 1 (n + k))) atTop (𝓝 L) :=
    (tendsto_integral_of_tendsto_prob_of_bounded
      (fun n hn ↦ isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn)
      hY_meas hM_nn hY_bdd hL_bdd
      (fun ε hε ↦ tendsto_prob_prod_empiricalAvg_lorentz hq k g hε)).comp
      (tendsto_add_atTop_nat k)
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (∫ x, (∏ j : Fin k, g j (x (Fin.castLE (Nat.le_add_left k n) j)))
        ∂(normalizedLorentzUniformMeasure q 1 (n + k))) -
      (∫ x, Y (n + k) x ∂(normalizedLorentzUniformMeasure q 1 (n + k)))) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n : ℕ ↦
        2 * (1 - ((n + k).descFactorial k : ℝ) / ((n + k : ℕ) : ℝ) ^ k) * M) atTop (𝓝 0) := by
      have hratio := (tendsto_descFactorial_div_pow k).comp (tendsto_add_atTop_nat k)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).const_mul 2).mul_const M
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    let m : ℕ := n + k
    have hm1 : 1 ≤ m := by omega
    have hkm : k ≤ m := Nat.le_add_left k n
    let μ := normalizedLorentzUniformMeasure q 1 m
    have _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hm1
    rw [integral_prod_prefix_eq_integral_inj_avg hkm hm1 g]
    let fInj : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦
      (m.descFactorial k : ℂ)⁻¹ * ∑ ι : Fin k ↪ Fin m, ∏ j : Fin k, g j (x (ι j))
    have hfInj_int : Integrable fInj μ := by
      refine Integrable.of_bound ?_ M (ae_of_all _ fun x ↦ ?_)
      · exact (continuous_const.mul (continuous_finsetSum _ fun ι _ ↦
          continuous_finsetProd Finset.univ fun j _ ↦
            (g j).continuous.comp (EuclideanSpace.proj (ι j)).continuous)).aestronglyMeasurable
      · have hdesc_pos : (0 : ℝ) < m.descFactorial k :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkm)
        have hsum : ∑ ι : Fin k ↪ Fin m, ‖∏ j : Fin k, g j (x (ι j))‖ ≤
            (m.descFactorial k : ℝ) * M :=
          (Finset.sum_le_sum fun ι _ ↦ norm_prod_bcf_le g (fun j ↦ x (ι j))).trans_eq
            (by simp [Fintype.card_embedding_eq, M])
        dsimp only [fInj]; rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
          (inv_nonneg.mpr hdesc_pos.le)).trans_eq (by
            rw [← mul_assoc, inv_mul_cancel₀ hdesc_pos.ne', one_mul])
    have hYm_int : Integrable (Y m) μ :=
      Integrable.of_bound (hY_meas m hm1).aestronglyMeasurable M (ae_of_all _ (hY_bdd m hm1))
    rw [← integral_sub hfInj_int hYm_int]
    calc ‖∫ x, (fInj x - Y m x) ∂μ‖
        ≤ ∫ x, ‖fInj x - Y m x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (2 * (1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k) * M) ∂μ :=
          integral_mono (hfInj_int.sub hYm_int).norm (integrable_const _)
            (inj_avg_sub_prod_avg_norm_le hkm hm1 g)
      _ = 2 * (1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k) * M := by
          rw [integral_const, probReal_univ, one_smul]
  simpa using hdiff_zero.add hY_lim

/-- **Weak Poincaré–Maxwell–Borel principle** (`cor:coordinates` in `arXiv:2303.04728`,
`TendstoInDistribution` form): for $1 < q \le \infty$, any sequence $X^{(n)}$ uniformly
distributed on $\widetilde{\mathbb{D}}_{q,1}^n$, and any $k \in \mathbb{N}$, the first $k$
coordinates $(X_1^{(n+k)}, \dots, X_k^{(n+k)})$ converge in distribution to
$\nu_{q,1}^{\otimes k}$. -/
theorem tendstoInDistribution_prefix_lorentz
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) ω (j : Fin k) ↦ X (n + k) ω (Fin.castLE (Nat.le_add_left k n) j))
      atTop id (fun n ↦ P (n + k))
      (Measure.pi fun _ : Fin k ↦ (limitingProbMeasure q hq : Measure ℝ)) := by
  let Y : (n : ℕ) → Ω (n + k) → (Fin k → ℝ) := fun n ω j ↦
    X (n + k) ω (Fin.castLE (Nat.le_add_left k n) j)
  have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) (P (n + k)) := fun n ↦ by
    by_cases hnk : 1 ≤ n + k
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + k)) ↦
          fun j : Fin k ↦ x (Fin.castLE (Nat.le_add_left k n) j)) :=
        continuous_pi fun j ↦ (EuclideanSpace.proj (Fin.castLE (Nat.le_add_left k n) j)).continuous
      exact hcont.measurable.comp_aemeasurable (hX (n + k) hnk).aemeasurable
    · have hk0 : k = 0 := by omega
      subst hk0; exact (measurable_pi_iff.mpr fun j ↦ j.elim0).aemeasurable
  let Y_lp : (n : ℕ) → Ω (n + k) → EuclideanSpace ℝ (Fin k) := fun n ω ↦ WithLp.toLp 2 (Y n ω)
  have hY_lp_meas : ∀ n : ℕ, AEMeasurable (Y_lp n) (P (n + k)) := fun n ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp_aemeasurable (hY_meas n)
  let Z_lp : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := WithLp.toLp 2
  have hZ_lp_meas : AEMeasurable Z_lp
      (Measure.pi fun _ : Fin k ↦ (limitingProbMeasure q hq : Measure ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.aemeasurable
  have hchar : ∀ t : EuclideanSpace ℝ (Fin k),
      Tendsto (fun n : ℕ ↦ charFun ((P (n + k)).map (Y_lp n)) t) atTop
        (𝓝 (charFun ((Measure.pi fun _ : Fin k ↦
          (limitingProbMeasure q hq : Measure ℝ)).map Z_lp) t)) := by
    intro t
    let g : Fin k → ℝ →ᵇ ℂ := fun j ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y : ℝ ↦ Complex.exp (((t j : ℂ) * (y : ℂ)) * Complex.I))
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp) 1
        (fun y ↦ by
          rw [show ((t j : ℂ) * (y : ℂ)) * Complex.I = ((t j * y : ℝ) : ℂ) * Complex.I by
            push_cast; rfl, Complex.norm_exp_ofReal_mul_I])
    have hrhs : charFun ((Measure.pi fun _ : Fin k ↦
          (limitingProbMeasure q hq : Measure ℝ)).map Z_lp) t =
        ∏ j : Fin k, ∫ y, g j y ∂limitingMeasure q := by
      rw [charFun_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [charFun_apply_real]; rfl
    rw [hrhs]
    refine (tendsto_integral_prod_prefix_lorentz hq k g).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnk : 1 ≤ n + k := by omega
    let proj : EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin k) := fun x ↦
      WithLp.toLp 2 (fun j : Fin k ↦ x (Fin.castLE (Nat.le_add_left k n) j))
    have hproj_cont : Continuous proj := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (EuclideanSpace.proj (Fin.castLE (Nat.le_add_left k n) j)).continuous)
    have hpush : (P (n + k)).map (Y_lp n) =
        (normalizedLorentzUniformMeasure q 1 (n + k)).map proj := by
      change (P (n + k)).map (proj ∘ X (n + k)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hproj_cont.measurable.aemeasurable
        (hX (n + k) hnk).aemeasurable, (hX (n + k) hnk).map_eq]
    have h_cexp_cont : Continuous (fun v : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp ((inner ℝ v t : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const).cexp
    rw [hpush, charFun_apply, integral_map hproj_cont.measurable.aemeasurable
      h_cexp_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : (inner ℝ (proj x) t : ℂ) * Complex.I =
        ∑ j : Fin k, ((t j : ℂ) * (x (Fin.castLE (Nat.le_add_left k n) j) : ℂ)) * Complex.I := by
      simp only [proj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast; rw [Finset.sum_mul]
    dsimp only; rw [hinner, Complex.exp_sum]; rfl
  exact (TendstoInDistribution.of_tendsto_charFun hY_lp_meas hZ_lp_meas hchar).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))

/-- Bounded-continuous-function expectation convergence for the first $k$ coordinates under
`normalizedLorentzUniformMeasure`. -/
theorem tendsto_integral_prefix_lorentz_bounded
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    (k : ℕ) (f : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, f (fun j : Fin k ↦ X (n + k) ω (Fin.castLE (Nat.le_add_left k n) j)) ∂(P (n + k)))
      atTop (𝓝 (∫ y : Fin k → ℝ, f y ∂Measure.pi fun _ : Fin k ↦ limitingMeasure q)) := by
  have hdist := tendstoInDistribution_prefix_lorentz hq hX k
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hdist.forall_aemeasurable hdist.aemeasurable_limit).mp hdist) f

/-- **Weak Poincaré–Maxwell–Borel principle** (`cor:coordinates` in `arXiv:2303.04728`, raw
bounded continuous test function form). -/
theorem tendsto_integral_prefix_lorentz
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    (k : ℕ) {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, f (fun j : Fin k ↦ X (n + k) ω (Fin.castLE (Nat.le_add_left k n) j)) ∂(P (n + k)))
      atTop (𝓝 (∫ y : Fin k → ℝ, f y ∂Measure.pi fun _ : Fin k ↦ limitingMeasure q)) := by
  obtain ⟨C, hC⟩ := hbdd
  let fBCF : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf C
    (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  simpa [fBCF] using tendsto_integral_prefix_lorentz_bounded hq hX k fBCF

/-- Natural-number-indexed form of `tendsto_integral_prefix_lorentz`, padding coordinates beyond
`n` by zero for $n < k$. -/
theorem tendsto_integral_prefix_lorentz_nat
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)} {q : ℝ≥0∞} (hq : 1 < q)
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    (k : ℕ) {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, f (fun j : Fin k ↦ if h : (j : ℕ) < n then X n ω ⟨j, h⟩ else 0) ∂(P n))
      atTop (𝓝 (∫ y : Fin k → ℝ, f y ∂Measure.pi fun _ : Fin k ↦ limitingMeasure q)) := by
  rw [← tendsto_add_atTop_iff_nat k]
  refine (tendsto_integral_prefix_lorentz hq hX k hf hbdd).congr fun n ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ congrArg f (funext fun j ↦ ?_))
  have hj : (j : ℕ) < n + k := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left k n)
  simp [hj]; rfl

/-! ### 4. Limiting Behavior as $q \to 1^+$ and Compact Support of $f_{q,1}$ -/

/-- Pointwise convergence of the limiting coordinate density $f_{1 + 1/N, 1}(x)$ to the standard
two-sided exponential density $\frac{1}{2} e^{-|x|}$ as $N \to \infty$ (Remark in Section 2). -/
theorem tendsto_limitingDensity_one_add_inv_nat (x : ℝ) :
    Tendsto (fun N : ℕ ↦ limitingDensity (ENNReal.ofReal (1 + ((N : ℝ) + 1)⁻¹)) x)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-|x|))) := by
  have hexp : Tendsto (fun N : ℕ ↦ (1 + (-|x|) / ((N : ℝ) + 1)) ^ (N + 1))
      atTop (𝓝 (Real.exp (-|x|))) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (Real.tendsto_one_add_div_pow_exp (-|x|)).comp (tendsto_add_atTop_nat 1)
  have hcoeff : Tendsto (fun N : ℕ ↦ (1 + ((N : ℝ) + 1)⁻¹) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).div_const 2)
  refine (hcoeff.mul hexp).congr' ?_
  obtain ⟨M, hM⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop M] with N hN
  have hN_ge : |x| ≤ (N : ℝ) + 1 := by
    have hM_le : (M : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  set qN : ℝ≥0∞ := ENNReal.ofReal (1 + ((N : ℝ) + 1)⁻¹)
  have hqN_ne_top : qN ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqN_toReal : qN.toReal = 1 + ((N : ℝ) + 1)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  have hqN_sub : qN.toReal - 1 = ((N : ℝ) + 1)⁻¹ := by rw [hqN_toReal]; ring
  have hqN_inv : (qN.toReal - 1)⁻¹ = (N : ℝ) + 1 := by rw [hqN_sub, inv_inv]
  rw [limitingDensity_def]; simp only [hqN_ne_top, ↓reduceIte]
  rw [hqN_inv]; simp only [hN_ge, ↓reduceIte]; rw [hqN_sub, hqN_toReal]
  rw [show 1 - ((N : ℝ) + 1)⁻¹ * |x| = 1 + (-|x|) / ((N : ℝ) + 1) by ring,
    show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Compact support vanishing of $f_{q,1}(x)$ for $1 < q < \infty$ when $|x| > (q - 1)^{-1}$. -/
theorem limitingDensity_eq_zero_of_lt {q : ℝ≥0∞} (hqt : q ≠ ⊤) {x : ℝ}
    (hx : (q.toReal - 1)⁻¹ < |x|) : limitingDensity q x = 0 := by
  simp only [limitingDensity_def, hqt, ↓reduceIte, not_le.mpr hx]

/-- Compact support vanishing of $f_{\infty,1}(x)$ when $|x| > 1$. -/
theorem limitingDensity_top_eq_zero_of_one_lt {x : ℝ} (hx : 1 < |x|) :
    limitingDensity ⊤ x = 0 := by
  simp only [limitingDensity_def, ↓reduceIte, not_le.mpr hx]

/-- For every $1 < q \le \infty$, the limiting coordinate density $f_{q,1}$ has compact support
(Remark in Section 2). -/
theorem hasCompactSupport_limitingDensity {q : ℝ≥0∞} :
    HasCompactSupport (limitingDensity q) := by
  let R : ℝ := if q = ⊤ then 1 else max ((q.toReal - 1)⁻¹) 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro x hx; rw [Function.mem_support] at hx; refine abs_le.mp ?_
  by_cases hqt : q = ⊤
  · subst hqt; simp only [R, ↓reduceIte]
    by_contra hlt; exact hx (limitingDensity_top_eq_zero_of_one_lt (not_le.mp hlt))
  · simp only [R, hqt, ↓reduceIte]
    exact (by by_contra hlt; exact hx (limitingDensity_eq_zero_of_lt hqt (not_le.mp hlt)) :
      |x| ≤ (q.toReal - 1)⁻¹).trans (le_max_left _ _)

end Papers.arxiv_2303_04728
