module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03690.InverseBranch
public import Papers.arxiv_2305_03690.LagrangeWalkBridge

import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Asymptotic Leaf-Count Bounds and First Vertex-Count Moment Asymptotics

Formalizes the lattice-periodicity reduction, finite-variance leaf-count asymptotic `\eqref{1.05}`,
tail bound, Fourier shift-perturbation estimate, and Section 4 first vertex-count moment
asymptotics supporting and establishing `\eqref{11}` for Boris Pittel, "Counting subtrees of the
branching process tree by the number of leaves" (`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.walkPeriod_auxWalkMeasure_eq_one`
- `Papers.arxiv_2305_03690.eq_1_05_tendsto`,
  `Papers.arxiv_2305_03690.eq_1_05_tendsto_aperiodic`,
  `Papers.arxiv_2305_03690.exists_leafProb_bounds`,
  `Papers.arxiv_2305_03690.exists_leafProb_tail_bound`
- `Papers.arxiv_2305_03690.exists_shift_bound_convolutionPower`,
  `Papers.arxiv_2305_03690.exists_bound_convolutionPower_shift`,
  `Papers.arxiv_2305_03690.exists_bound_exp_vertexCount_sub`,
  `Papers.arxiv_2305_03690.exists_bound_condExp_vertexCount_sub`,
  `Papers.arxiv_2305_03690.tendsto_condExp_vertexCount_div`

## Source correspondence

- `main.tex`: Section 1 (`\eqref{1.05}`, line 114) and Section 4
  (`\eqref{10}` and `\eqref{11}`, lines 301–308).

## Formalization notes

- For `\eqref{1.05}`, the double-factorial expression uses $(2\ell - 3)!!$ rather than
  $(2\ell - 1)!!$; the leading asymptotic $\gamma \ell^{-3/2}$ in `eq_1_05_tendsto` (scaled by the
  lattice period $d$) is unaffected.
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Filter MeasureTheory PowerSeries ProbabilityTheory
open scoped ENNReal NNReal Nat PowerSeries.WithPiTopology Topology

/-! ### 1. Shared Discrete-Measure, Power-Series, and Auxiliary-Walk Helpers -/

private lemma integrable_discrete_of_tsum_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) {g : α → ℝ}
    (hg : Summable g) (hfg : ∀ x, P.real {x} * ‖f x‖ ≤ g x) : Integrable f P := by
  refine ⟨.of_discrete, ?_⟩; rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have h1 : ∀ x, ENNReal.ofReal ‖f x‖ * P {x} ≤ ENNReal.ofReal (g x) := fun x ↦ by
    rw [mul_comm, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hfg x)
  exact lt_of_le_of_lt ((tsum_le_tsum h1).trans_eq (ENNReal.ofReal_tsum_of_nonneg (fun x ↦
    (mul_nonneg measureReal_nonneg (norm_nonneg _)).trans (hfg x)) hg).symm) ENNReal.ofReal_lt_top

private lemma integrable_of_bounded_discrete {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' .of_discrete (Eventually.of_forall hf)

private lemma integrable_finset_sum_discrete {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_discrete {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∑ i ∈ s, ∫ x, f i x ∂P = ∫ x, (∑ i ∈ s, f i x) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_discrete P s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] :
    Summable fun x : α ↦ P.real {x} := by
  have h1 : (∑' x : α, P {x}) ≠ ⊤ := by
    rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton]
    exact measure_ne_top P Set.univ
  exact (ENNReal.summable_toReal h1).congr fun _ ↦ rfl

private lemma summable_real_singleton_mul_of_integrable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    {f : α → ℝ} (hf : Integrable f P) : Summable fun x : α ↦ P.real {x} * |f x| := by
  have hfin : (∑' x : α, ENNReal.ofReal (P.real {x} * |f x|)) < ⊤ := by
    have hc : (fun x : α ↦ ENNReal.ofReal (P.real {x} * |f x|)) =
        fun x : α ↦ ENNReal.ofReal |f x| * P {x} := funext fun x ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    rw [hc]; simpa [hasFiniteIntegral_iff_norm, lintegral_countable'] using hf.2
  exact (ENNReal.summable_toReal hfin.ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (abs_nonneg (f x)))

private lemma measureReal_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (S : Set α)
    [DecidablePred (· ∈ S)] : P.real S = ∑' x : α, if x ∈ S then P.real {x} else 0 := by
  have h1 := integral_countable
    ((integrable_const (μ := P) (1 : ℝ)).indicator (hs := .of_discrete) (s := S))
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma setIntegral_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (S : Set α) [DecidablePred (· ∈ S)]
    (f : α → ℝ) (hf : Integrable (fun x ↦ if x ∈ S then f x else 0) P) :
    ∫ x in S, f x ∂P = ∑' x : α, if x ∈ S then P.real {x} * f x else 0 := by
  have hind : S.indicator f = fun x ↦ if x ∈ S then f x else 0 := by ext x; simp [Set.indicator]
  have h1 := integral_countable (hind ▸ hf)
  rw [integral_indicator .of_discrete] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma sum_antidiagonal_eq_Iic (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 = ∑ m ∈ Finset.Iic n, f m (n - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show Finset.range (n + 1) = Finset.Iic n by ext x; simp]

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) : (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ}
    (hf0 : constantCoeff f = 0) {d n : ℕ} (hnd : n < d) : coeff n (f ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · rw [ih ha, zero_mul]
    · have hb : ab.2 = 0 := by omega
      rw [hb, coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]

private lemma summable_C_mul_leafSeries_pow_nat (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ C (c j) * leafSeries μ ^ j := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [coeff_C_mul, coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega), mul_zero]

private lemma hasSum_mul_tsum_C_mul_leafSeries_pow (μ : Measure ℕ) (S : PowerSeries ℝ)
    (c : ℕ → ℝ) (n : ℕ) : HasSum (fun j : ℕ ↦ c j * coeff n (S * leafSeries μ ^ j))
      (coeff n (S * ∑' j : ℕ, C (c j) * leafSeries μ ^ j)) := by
  have hs := ((summable_C_mul_leafSeries_pow_nat μ c).hasSum.mul_left S).map
    (coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)
  exact hs.congr_fun fun j ↦ by
    dsimp only [Function.comp_def]; rw [mul_left_comm S, coeff_C_mul]

private lemma coeff_one_sub_tsum_C_mul_X_pow (c : ℕ → ℝ) (d : ℕ) :
    coeff d (1 - ∑' j : ℕ, C (c j) * X ^ j) = (if d = 0 then 1 else 0) - c d := by
  have hsum : Summable fun j : ℕ ↦ C (c j) * X ^ j := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro k
    refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  rw [map_sub, coeff_one, ← (hsum.hasSum.map (coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff ℝ d)).tsum_eq, tsum_eq_single d]
  · simp
  · intro j hj; simp [hj.symm]

private lemma auxWalkStepSeries_mul_denom (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) : auxWalkStepSeries μ *
      (1 - ∑' j : ℕ, C (offspringProb μ (j + 1)) * X ^ j) = C (offspringProb μ 0) := by
  let U := 1 - ∑' j : ℕ, C (offspringProb μ (j + 1)) * X ^ j
  have hU_unit : IsUnit (constantCoeff U) := by
    have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
      have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_one_sub_tsum_C_mul_X_pow]; simp [hp1]
  rw [auxWalkStepSeries_def, mul_assoc, PowerSeries.inv_mul_cancel U hU_unit.ne_zero, mul_one]

private lemma coeff_zero_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    coeff 0 (auxWalkStepSeries μ) = offspringProb μ 0 / (1 - offspringProb μ 1) := by
  have h0 := congrArg (coeff 0) (auxWalkStepSeries_mul_denom μ hp0)
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_one_sub_tsum_C_mul_X_pow, coeff_C] at h0
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  exact eq_div_of_mul_eq hp1 (by simpa using h0)

private lemma coeff_succ_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (n : ℕ) :
    (1 - offspringProb μ 1) * coeff (n + 1) (auxWalkStepSeries μ) = ∑ m ∈ Finset.range (n + 1),
        coeff m (auxWalkStepSeries μ) * offspringProb μ (n + 2 - m) := by
  have hn := congrArg (coeff (n + 1)) (auxWalkStepSeries_mul_denom μ hp0)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_C, ite_eq_right (Nat.succ_ne_zero n)] at hn
  simp_rw [coeff_one_sub_tsum_C_mul_X_pow, Nat.sub_self, ite_true] at hn
  have hrest : ∑ m ∈ Finset.range (n + 1), coeff m (auxWalkStepSeries μ) *
      ((if n + 1 - m = 0 then (1 : ℝ) else 0) - offspringProb μ (n + 1 - m + 1)) =
      -∑ m ∈ Finset.range (n + 1),
        coeff m (auxWalkStepSeries μ) * offspringProb μ (n + 2 - m) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n + 1 := Finset.mem_range.mp hm
    simp [show n + 1 - m ≠ 0 by omega, show n + 1 - m + 1 = n + 2 - m by omega]
  rw [hrest] at hn; linear_combination hn

private lemma coeff_auxWalkStepSeries_nonneg (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k : ℕ) :
    0 ≤ coeff k (auxWalkStepSeries μ) := by
  have hp1 : 0 < 1 - offspringProb μ 1 :=
    sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [coeff_zero_auxWalkStepSeries μ hp0]; exact div_nonneg hp0.le hp1.le
    | succ n =>
      exact nonneg_of_mul_nonneg_right ((coeff_succ_auxWalkStepSeries μ hp0 n) ▸
        Finset.sum_nonneg fun m hm ↦ mul_nonneg (ih m (Finset.mem_range.mp hm))
          (offspringProb_nonneg μ _)) hp1

private lemma auxWalkMeasure_real_singleton (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k : ℕ) :
    (auxWalkMeasure μ).real {k} = coeff k (auxWalkStepSeries μ) := by
  rw [auxWalkMeasure_def, Measure.real, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp [ENNReal.toReal_ofReal (coeff_auxWalkStepSeries_nonneg μ hp0 k)]
  · intro j hj; simp [hj]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-! ### 2. Aperiodic Lattice Period and `\eqref{1.05}` Leaf-Count Asymptotics -/

/-- Under `IsAperiodicBranching μ`, the auxiliary walk step measure `auxWalkMeasure μ` has
lattice period `walkPeriod (auxWalkMeasure μ) = 1`. -/
theorem walkPeriod_auxWalkMeasure_eq_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (haper : IsAperiodicBranching μ) : walkPeriod (auxWalkMeasure μ) = 1 := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have hp1 : 0 < 1 - offspringProb μ 1 :=
    sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
  have hgen_dvd : ∀ j : ℕ, 2 ≤ j → 0 < μ.real {j} →
      ((walkPeriod (auxWalkMeasure μ) : ℕ) : ℤ) ∣ (j : ℤ) - 1 := by
    intro j hj hμj
    have hstep := coeff_succ_auxWalkStepSeries μ hp0 (j - 2)
    rw [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega] at hstep
    have h0_le : coeff 0 (auxWalkStepSeries μ) * offspringProb μ j ≤
        (1 - offspringProb μ 1) * coeff (j - 1) (auxWalkStepSeries μ) := by
      rw [hstep]; exact (Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (coeff_auxWalkStepSeries_nonneg μ hp0 m) (offspringProb_nonneg μ _))
        (Finset.mem_range.mpr (show 0 < j - 1 by omega))).trans_eq' (by simp)
    have hc0_pos : 0 < coeff 0 (auxWalkStepSeries μ) := by
      rw [coeff_zero_auxWalkStepSeries μ hp0]; exact div_pos hp0 hp1
    have hmul_pos : 0 < (1 - offspringProb μ 1) * coeff (j - 1) (auxWalkStepSeries μ) :=
      lt_of_lt_of_le (mul_pos hc0_pos (by simpa [offspringProb_def] using hμj)) h0_le
    have hpos_atom : 0 < (auxWalkMeasure μ).real {j - 1} := by
      rw [auxWalkMeasure_real_singleton μ hp0 (j - 1)]; exact pos_of_mul_pos_right hmul_pos hp1.le
    rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega]
    exact Int.ofNat_dvd.mpr (walkPeriod_dvd_of_pos hpos_atom)
  have hsub : AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})} ≤
      AddSubgroup.zmultiples (walkPeriod (auxWalkMeasure μ) : ℤ) := by
    rw [AddSubgroup.closure_le]; rintro x ⟨j, hj, hμj, rfl⟩
    exact Int.mem_zmultiples_iff.mpr (hgen_dvd j hj hμj)
  rw [isAperiodicBranching_def] at haper; rw [haper] at hsub
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (Int.mem_zmultiples_iff.mp
    (hsub (AddSubgroup.mem_top 1))))

/-- Lattice-period version of `\eqref{1.05}`: for a critical finite-variance offspring law `μ`
with $p_0 > 0$, $\ell^{3/2} \mathbb{P}(L = \ell) \to d \sqrt{p_0 / (2 \pi \sigma^2)}$ along
$\ell = d q + 1$, where $d = \mathrm{walkPeriod}(\nu_\mu)$. -/
theorem eq_1_05_tendsto (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Tendsto
      (fun q : ℕ ↦ ((walkPeriod (auxWalkMeasure μ) * q + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
          leafProb μ (walkPeriod (auxWalkMeasure μ) * q + 1))
      atTop
      (𝓝 ((walkPeriod (auxWalkMeasure μ) : ℝ) *
        Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)))) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have ht := tendsto_sqrt_mul_convolutionPower_diag (auxWalkMeasure_real_zero_pos μ hp0)
    (integral_auxWalkMeasure_eq_one μ hp0) (integrable_sq_auxWalkMeasure μ hp0 h2)
  have hσ_pos : 0 < offspringVariance μ := offspringVariance_pos μ h2 hp0
  have hlim_eq : (walkPeriod (auxWalkMeasure μ) : ℝ) /
      Real.sqrt (2 * Real.pi * walkVariance (auxWalkMeasure μ)) =
      (walkPeriod (auxWalkMeasure μ) : ℝ) *
        Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)) := by
    rw [walkVariance_auxWalkMeasure μ hp0 h2,
      show 2 * Real.pi * (offspringVariance μ / offspringProb μ 0) =
        (2 * Real.pi * offspringVariance μ) / offspringProb μ 0 by ring,
      Real.sqrt_div (by positivity), div_div_eq_mul_div, Real.sqrt_div hp0.le, mul_div_assoc]
  rw [hlim_eq] at ht; refine ht.congr fun q ↦ ?_; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  rw [leafProb_eq_div_convolutionPower μ hp0 (Nat.le_add_left 1 _), Nat.add_sub_cancel,
    rpow_three_halves_eq_mul_sqrt hℓ_rpos]
  change Real.sqrt (ℓ : ℝ) * ((auxWalkMeasure μ).convolutionPower ℓ).real
      {walkPeriod (auxWalkMeasure μ) * q} =
    (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) * (((auxWalkMeasure μ).convolutionPower ℓ).real
      {walkPeriod (auxWalkMeasure μ) * q} / (ℓ : ℝ))
  field_simp [hℓ_rpos.ne']

/-- Aperiodic `\eqref{1.05}` asymptotic: when `IsAperiodicBranching μ`,
$\ell^{3/2} \mathbb{P}(L = \ell) \to \sqrt{p_0 / (2 \pi \sigma^2)}$ as $\ell \to \infty$. -/
theorem eq_1_05_tendsto_aperiodic (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (haper : IsAperiodicBranching μ) :
    Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (3 / 2 : ℝ) * leafProb μ ℓ) atTop
      (𝓝 (Real.sqrt (offspringProb μ 0 / (2 * Real.pi * offspringVariance μ)))) := by
  have ht := eq_1_05_tendsto μ hp0 h2
  simp only [walkPeriod_auxWalkMeasure_eq_one μ hp0 haper, one_mul, Nat.cast_one] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

/-- Two-sided $O(\ell^{-3/2})$ bounds on `leafProb μ`: an upper bound for all $\ell \ge 1$ and
a matching lower bound along $\ell = d q + 1$ for sufficiently large $q$. -/
theorem exists_leafProb_bounds (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ q₀ : ℕ, (∀ ℓ ≥ 1, leafProb μ ℓ ≤ C₀ / (ℓ : ℝ) ^ (3 / 2 : ℝ)) ∧
      (∀ q ≥ q₀, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
        c₀ / (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ leafProb μ ℓ) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  obtain ⟨c₀, hc₀, C₀, hC₀, q₀, hup, hlo⟩ :=
    exists_bounds_convolutionPower_diag (auxWalkMeasure_real_zero_pos μ hp0)
      (integral_auxWalkMeasure_eq_one μ hp0) (integrable_sq_auxWalkMeasure μ hp0 h2)
  refine ⟨c₀, hc₀, C₀, hC₀, q₀, fun ℓ hℓ ↦ ?_, fun q hq ↦ ?_⟩
  · have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [leafProb_eq_div_convolutionPower μ hp0 hℓ, rpow_three_halves_eq_mul_sqrt hℓ_pos,
      div_le_div_iff₀ hℓ_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hup ℓ hℓ) (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hℓ_pos).ne'])
  · dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
    have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [leafProb_eq_div_convolutionPower μ hp0 (Nat.le_add_left 1 _),
      rpow_three_halves_eq_mul_sqrt hℓ_rpos, div_le_div_iff₀ (by positivity) hℓ_rpos]
    exact (mul_le_mul_of_nonneg_right (hlo q hq) (by positivity)).trans_eq'
      (by field_simp [(Real.sqrt_pos.mpr hℓ_rpos).ne']; rfl)

private lemma rpow_three_halves_inv_le_sqrt_sub {t : ℕ} (ht : 2 ≤ t) : 1 / (t : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * (1 / Real.sqrt ((t - 1 : ℕ) : ℝ) - 1 / Real.sqrt (t : ℝ)) := by
  let a := Real.sqrt ((t - 1 : ℕ) : ℝ); let b := Real.sqrt (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ht1_pos; have hb_pos : 0 < b := Real.sqrt_pos.mpr ht_pos
  have ha_lt_b : a < b := Real.sqrt_lt_sqrt ht1_pos.le (by exact_mod_cast (by omega : t - 1 < t))
  have ha_sq : a ^ 2 = (t : ℝ) - 1 := by
    dsimp [a]; rw [Real.sq_sqrt ht1_pos.le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hb_sq : b ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
  have hsub_id : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
    have hmul : (b - a) * (b + a) = 1 := by linarith
    have hba : b + a ≠ 0 := by positivity
    calc 1 / a - 1 / b = ((b - a) * (b + a)) / (a * b * (b + a)) := by
          field_simp [ha_pos.ne', hb_pos.ne']
      _ = 1 / (a * b * (b + a)) := by rw [hmul]
  have hden_le : a * b * (b + a) ≤ 2 * b ^ 3 := by
    calc a * b * (b + a) ≤ (b * b) * (2 * b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha_lt_b.le hb_pos.le) (by linarith)
            (by positivity) (by positivity)
      _ = 2 * b ^ 3 := by ring
  have h32 : (t : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    calc (t : ℝ) ^ (3 / 2 : ℝ) = (t : ℝ) * b := rpow_three_halves_eq_mul_sqrt ht_pos
      _ = b ^ 2 * b := by rw [hb_sq]
      _ = b ^ 3 := by ring
  rw [h32, hsub_id]
  calc 1 / b ^ 3 = 2 / (2 * b ^ 3) := by ring
    _ ≤ 2 / (a * b * (b + a)) := div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le
    _ = 2 * (1 / (a * b * (b + a))) := by ring

/-- Tail decay bound $\sum_{t > M} \mathbb{P}(L = t) \le C / \sqrt{M}$ for all $M \ge 1$. -/
theorem exists_leafProb_tail_bound (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      (∑' t : ℕ, if M < t then leafProb μ t else 0) ≤ C / Real.sqrt (M : ℝ) := by
  obtain ⟨_, _, C₀, hC₀, _, hupper, _⟩ := exists_leafProb_bounds μ hp0 h2
  refine ⟨2 * C₀, by positivity, fun M hM ↦ ?_⟩
  have hsumm : Summable fun t : ℕ ↦ if M < t then leafProb μ t else 0 :=
    (hasSum_leafProb_eq_one μ).summable.of_nonneg_of_le
      (fun t ↦ by split_ifs <;> [exact leafProb_nonneg μ t; exact le_rfl])
      (fun t ↦ by split_ifs <;> [exact le_rfl; exact leafProb_nonneg μ t])
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.Ico (M + 1) (M + 1 + n),
      (1 / Real.sqrt ((t - 1 : ℕ) : ℝ) - 1 / Real.sqrt (t : ℝ)) =
      1 / Real.sqrt (M : ℝ) - 1 / Real.sqrt ((M + n : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show M + 1 + (n + 1) = (M + 1 + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : M + 1 ≤ M + 1 + n), ih,
        show M + 1 + n - 1 = M + n by omega, show M + (n + 1) = M + 1 + n by omega]; ring
  refine le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  rcases le_or_gt N (M + 1) with hle | hgt
  · rw [Finset.sum_eq_zero fun t ht ↦ ite_eq_right (by have := Finset.mem_range.mp ht; omega)]
    positivity
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    have hsplit : ∑ t ∈ Finset.range N, (if M < t then leafProb μ t else 0) =
        ∑ t ∈ Finset.Ico (M + 1) N, leafProb μ t := by
      rw [← Finset.sum_range_add_sum_Ico (fun t ↦ if M < t then leafProb μ t else 0)
        (by omega : M + 1 ≤ N), Finset.sum_eq_zero (fun t ht ↦ ite_eq_right
          (by have := Finset.mem_range.mp ht; omega)), zero_add]
      exact Finset.sum_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_Ico.mp ht).1
    rw [hsplit]
    calc ∑ t ∈ Finset.Ico (M + 1) N, leafProb μ t
        ≤ ∑ t ∈ Finset.Ico (M + 1) N, C₀ / (t : ℝ) ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum fun t ht ↦ hupper t (by have := (Finset.mem_Ico.mp ht).1; omega)
      _ ≤ (2 * C₀) * ∑ t ∈ Finset.Ico (M + 1) N,
            (1 / Real.sqrt ((t - 1 : ℕ) : ℝ) - 1 / Real.sqrt (t : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
          have hle := mul_le_mul_of_nonneg_left
            (rpow_three_halves_inv_le_sqrt_sub (t := t)
              (by have := (Finset.mem_Ico.mp ht).1; omega)) hC₀.le
          linarith [show C₀ * (1 / (t : ℝ) ^ (3 / 2 : ℝ)) = C₀ / (t : ℝ) ^ (3 / 2 : ℝ) by ring]
      _ ≤ 2 * C₀ / Real.sqrt (M : ℝ) := by
          rw [show N = M + 1 + (k + 1) by omega, htele]
          have hnn : (0 : ℝ) ≤ 1 / Real.sqrt ((M + (k + 1) : ℕ) : ℝ) := by positivity
          have hsub : 1 / Real.sqrt (M : ℝ) - 1 / Real.sqrt ((M + (k + 1) : ℕ) : ℝ) ≤
              1 / Real.sqrt (M : ℝ) := by linarith
          exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * C₀)).trans_eq (by ring)

/-! ### 3. Fourier Shift-Perturbation and Vertex-Count Asymptotics (`\eqref{10}`, `\eqref{11}`) -/

private lemma norm_cexp_I_mul_ofReal_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t ↦ by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * Complex.exp (Complex.I * (s : ℂ))).intervalIntegrable 0 x)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at heq; rw [← heq]
  exact (intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun s ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
    ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 x)).trans_eq (by simp)

private lemma norm_walkCharFun_sub_one_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) (θ : ℝ) : ‖walkCharFun ν θ - 1‖ ≤ |θ| := by
  have hint_exp : Integrable (fun k : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun k ↦ by
      rw [show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by
        push_cast; ring, mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hint_nat : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    Integrable.of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)
  have heq : walkCharFun ν θ - 1 =
      ∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) - 1) ∂ν := by
    rw [walkCharFun_apply]
    conv_lhs => rw [← (by simp : ∫ _ : ℕ, (1 : ℂ) ∂ν = 1),
      ← integral_sub hint_exp (integrable_const (1 : ℂ))]
  have hpt : ∀ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) - 1‖ ≤ |θ| * (k : ℝ) :=
    fun k ↦ by
    rw [show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by
      push_cast; ring]
    exact (norm_cexp_I_mul_ofReal_sub_one_le _).trans_eq
      (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))])
  rw [heq]; exact (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hint_nat.const_mul |θ|).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt k))
    (hint_nat.const_mul |θ|) hpt).trans_eq (by rw [integral_const_mul, hmean, mul_one]))

private lemma norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) (r : ℕ) :
    ‖z ^ r - 1‖ ≤ (r : ℝ) * ‖z - 1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show z ^ (r + 1) - 1 = z * (z ^ r - 1) + (z - 1) by ring]
    calc ‖z * (z ^ r - 1) + (z - 1)‖
        ≤ ‖z‖ * ‖z ^ r - 1‖ + ‖z - 1‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ 1 * ((r : ℝ) * ‖z - 1‖) + ‖z - 1‖ :=
          add_le_add (mul_le_mul hz ih (norm_nonneg _) zero_le_one) le_rfl
      _ = ((r + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring

private lemma setIntegral_Icc_abs_mul_exp_neg_le {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ θ in Set.Icc (-R) R, |θ| * Real.exp (-a * θ ^ 2) ≤ 1 / a := by
  have hd : ∀ (s : ℝ), ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ s * Real.exp (-a * x ^ 2) / (2 * a))
      (s * (-2 * a * θ) * Real.exp (-a * θ ^ 2) / (2 * a)) θ := fun s θ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-2 * a * θ) θ := by
      convert ((hasDerivAt_pow 2 θ).const_mul (-a)) using 1; ring
    convert (h1.exp.const_mul s).div_const (2 * a) using 1; ring
  have hint_pos : ∫ θ in (0 : ℝ)..R, |θ| * Real.exp (-a * θ ^ 2) =
      (1 - Real.exp (-a * R ^ 2)) / (2 * a) := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ θ * Real.exp (-a * θ ^ 2)) (fun θ hθ ↦ by
        rw [Set.uIcc_of_le hR.le] at hθ; rw [abs_of_nonneg hθ.1]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by
        convert hd (-1) θ using 1; field_simp [ha.ne'])
        ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (-a * θ ^ 2)).intervalIntegrable 0 R)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    ring
  have hint_neg : ∫ θ in (-R)..(0 : ℝ), |θ| * Real.exp (-a * θ ^ 2) =
      (1 - Real.exp (-a * R ^ 2)) / (2 * a) := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ (-θ) * Real.exp (-a * θ ^ 2)) (fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hθ; rw [abs_of_nonpos hθ.2]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by
        convert hd 1 θ using 1; field_simp [ha.ne'])
        ((by fun_prop : Continuous fun θ : ℝ ↦
          (-θ) * Real.exp (-a * θ ^ 2)).intervalIntegrable (-R) 0)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      even_two, Even.neg_pow]
    ring
  have hcont : Continuous fun θ : ℝ ↦ |θ| * Real.exp (-a * θ ^ 2) := by fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R), hint_neg, hint_pos]
  calc (1 - Real.exp (-a * R ^ 2)) / (2 * a) + (1 - Real.exp (-a * R ^ 2)) / (2 * a)
      = (1 - Real.exp (-a * R ^ 2)) / a := by ring
    _ ≤ 1 / a := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * R ^ 2)]) ha.le

/-- Quantitative Fourier shift-perturbation bound for a unit-mean, finite-variance random walk on
`ℕ`: for any shift `r : ℕ`, `|(ν^{*(n + r)})({n - 1}) - (ν^{*n})({n - 1})| ≤ C / n` for all
`n ≥ 1`. -/
theorem exists_shift_bound_convolutionPower {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (r : ℕ) : ∃ C > 0, ∀ n ≥ 1,
      |(ν.convolutionPower (n + r)).real {n - 1} - (ν.convolutionPower n).real {n - 1}| ≤
        C / (n : ℝ) := by
  let d := walkPeriod ν
  have hd_pos : 0 < d := walkPeriod_pos hmean
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨κ, hκ_pos, hκ_bound⟩ := exists_norm_centeredCharFun_le_exp_neg_on_Icc h0 hmean hvar
  let C : ℝ := ((d : ℝ) * ((r + 1 : ℕ) : ℝ)) / (2 * Real.pi * κ)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  by_cases hdvd : d ∣ (n - 1)
  · obtain ⟨q, hq⟩ := hdvd
    let g : ℕ → ℝ → ℂ := fun m θ ↦
      Complex.exp (-Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ)) * walkCharFun ν θ ^ m
    have hg_per : ∀ m, Function.Periodic (g m) (2 * Real.pi / (d : ℝ)) := fun m θ ↦ by
      dsimp only [g]; rw [walkCharFun_periodic_period ν θ]; congr 1
      rw [show -Complex.I * ((θ + 2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * ((d * q : ℕ) : ℂ) =
        -Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ) +
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hdC_ne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hg_cont : ∀ m, Continuous (g m) := fun m ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (-Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ))).mul
      ((continuous_walkCharFun ν).pow m)
    have hinv : ∀ m, ((ν.convolutionPower m).real {n - 1} : ℂ) = ((d : ℂ) / (2 * Real.pi : ℂ)) *
          ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)), g m θ := fun m ↦ by
      rw [hq, convolutionPower_real_eq_integral ν m (d * q)]
      change (2 * Real.pi : ℂ)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, g m θ = _
      rw [setIntegral_Icc_periodic_eq hd_pos (hg_per m) (hg_cont m), Complex.real_smul,
        Complex.ofReal_natCast]
      field_simp [hdC_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hdiff_c : (((ν.convolutionPower (n + r)).real {n - 1} -
          (ν.convolutionPower n).real {n - 1} : ℝ) : ℂ) =
        ((d : ℂ) / (2 * Real.pi : ℂ)) * ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
            g n θ * (walkCharFun ν θ ^ r - 1) := by
      rw [Complex.ofReal_sub, hinv (n + r), hinv n, ← mul_sub,
        ← integral_sub (hg_cont (n + r)).continuousOn.integrableOn_Icc
          (hg_cont n).continuousOn.integrableOn_Icc]
      congr 1; exact setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by
        dsimp [g]; rw [pow_add]; ring
    have hcoeff_norm : ‖(d : ℂ) / (2 * Real.pi : ℂ)‖ = (d : ℝ) / (2 * Real.pi) := by
      rw [norm_div, show (d : ℂ) = ((d : ℝ) : ℂ) by rfl,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hdR_pos.le,
        Real.norm_of_nonneg (by positivity)]
    have hIcc_bound : ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
          ‖g n θ * (walkCharFun ν θ ^ r - 1)‖ ≤
          (r : ℝ) * ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
            |θ| * Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
      rw [← integral_const_mul]; refine setIntegral_mono_on
        (((hg_cont n).mul (((continuous_walkCharFun ν).pow r).sub
          continuous_const)).norm.continuousOn.integrableOn_Icc)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          (r : ℝ) * (|θ| * Real.exp (-κ * (n : ℝ) * θ ^ 2))).continuousOn.integrableOn_Icc)
        measurableSet_Icc fun θ hθ ↦ ?_
      have hexp_norm : ‖Complex.exp (-Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ) =
          Complex.I * ((-(θ * ((d * q : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h1 : ‖g n θ‖ ≤ Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
        dsimp only [g]; rw [norm_mul, hexp_norm, one_mul, norm_pow, ← norm_centeredCharFun_eq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hκ_bound θ hθ) n).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have h2 : ‖walkCharFun ν θ ^ r - 1‖ ≤ (r : ℝ) * |θ| :=
        (norm_pow_sub_one_le (norm_walkCharFun_le_one ν θ) r).trans
          (mul_le_mul_of_nonneg_left (norm_walkCharFun_sub_one_le hmean θ) (Nat.cast_nonneg r))
      rw [norm_mul]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    have hgauss : ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
        |θ| * Real.exp (-κ * (n : ℝ) * θ ^ 2) ≤ 1 / (κ * (n : ℝ)) := by
      simpa [neg_div, neg_mul] using setIntegral_Icc_abs_mul_exp_neg_le
        (div_pos Real.pi_pos hdR_pos) (mul_pos hκ_pos (by positivity))
    calc |(ν.convolutionPower (n + r)).real {n - 1} - (ν.convolutionPower n).real {n - 1}|
        = ((d : ℝ) / (2 * Real.pi)) * ‖∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
              g n θ * (walkCharFun ν θ ^ r - 1)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, hcoeff_norm]
      _ ≤ ((d : ℝ) / (2 * Real.pi)) * ((r : ℝ) * (1 / (κ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
            (hIcc_bound.trans (mul_le_mul_of_nonneg_left hgauss (Nat.cast_nonneg r))))
            (by positivity)
      _ ≤ C / (n : ℝ) := by
          dsimp only [C]
          have hle_r : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
          rw [show ((d : ℝ) / (2 * Real.pi)) * ((r : ℝ) * (1 / (κ * (n : ℝ)))) =
              ((d : ℝ) * (r : ℝ)) / (2 * Real.pi * κ) / (n : ℝ) by
            field_simp [Real.pi_ne_zero, hκ_pos.ne', (show (n : ℝ) ≠ 0 by positivity)]]
          gcongr
  · rw [convolutionPower_real_eq_zero_of_not_dvd ν hdvd,
      convolutionPower_real_eq_zero_of_not_dvd ν hdvd, sub_zero, abs_zero]
    positivity

/-- Lattice-diagonal specialization of `exists_shift_bound_convolutionPower` for
`ν = auxWalkMeasure μ`. -/
theorem exists_bound_convolutionPower_shift (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (r : ℕ) :
    ∃ C > 0, ∀ q : ℕ, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |((auxWalkMeasure μ).convolutionPower (ℓ + r)).real {ℓ - 1} -
        ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1}| ≤ C / (ℓ : ℝ) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  obtain ⟨C, hC, hbd⟩ := exists_shift_bound_convolutionPower (auxWalkMeasure_real_zero_pos μ hp0)
    (integral_auxWalkMeasure_eq_one μ hp0) (integrable_sq_auxWalkMeasure μ hp0 h2) r
  exact ⟨C, hC, fun q ↦ hbd (walkPeriod (auxWalkMeasure μ) * q + 1) (by omega)⟩

/-- Finite-variance Fourier shift estimate supporting `\eqref{11}`: quantitative $O(\ell^{-1})$
bound for $\mathbb{E}[V \mathbf{1}_{\{L = \ell\}}] - (\ell / p_0)\mathbb{P}(L = \ell)$ along
$\ell = d q + 1$. -/
theorem exists_bound_exp_vertexCount_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∀ q : ℕ, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ -
        (ℓ : ℝ) / offspringProb μ 0 * leafProb μ ℓ| ≤ C / (ℓ : ℝ) := by
  obtain ⟨C₁, hC₁, hshift⟩ := exists_bound_convolutionPower_shift μ hp0 h2 (r := 1)
  refine ⟨C₁ / offspringProb μ 0, div_pos hC₁ hp0, fun q ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
  rw [exp_vertexCount_inter_leafCount_eq μ hp0 hℓ, leafProb_eq_div_convolutionPower μ hp0 hℓ,
    show ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} / offspringProb μ 0 -
      (ℓ : ℝ) / offspringProb μ 0 * (((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} /
        (ℓ : ℝ)) =
      (((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} -
        ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1}) / offspringProb μ 0 by
      field_simp [hp0.ne', hℓ_ne], abs_div, abs_of_pos hp0, div_le_div_iff₀ hp0 (by positivity)]
  calc |((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} -
          ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1}| * (ℓ : ℝ)
      ≤ (C₁ / (ℓ : ℝ)) * (ℓ : ℝ) := mul_le_mul_of_nonneg_right (hshift q) (by positivity)
    _ = C₁ / offspringProb μ 0 * offspringProb μ 0 := by field_simp [hp0.ne', hℓ_ne]

/-- Equation `\eqref{11}`: $|\mathbb{E}[V \mid L = \ell] - \ell / p_0| \le C \sqrt{\ell}$ along
$\ell = d q + 1$ for sufficiently large $q$. -/
theorem exists_bound_condExp_vertexCount_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      |condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) ℓ -
        (ℓ : ℝ) / offspringProb μ 0| ≤ C * Real.sqrt (ℓ : ℝ) := by
  obtain ⟨c₀, hc₀, _, _, q₀, _, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  obtain ⟨C₁, hC₁, hexp⟩ := exists_bound_exp_vertexCount_sub μ hp0 h2
  refine ⟨C₁ / c₀, div_pos hC₁ hc₀, q₀, fun q hq ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hleaf_lo : c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ leafProb μ ℓ := by
    simpa only [ℓ, rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hlo q hq
  have hleaf_pos : 0 < leafProb μ ℓ := lt_of_lt_of_le (by positivity) hleaf_lo
  rw [condExpGivenLeaves_def, show (leafProb μ ℓ)⁻¹ * ∫ T in {T : OrderedTree | T.leafCount = ℓ},
        (T.vertexCount : ℝ) ∂terminalTreeLaw μ - (ℓ : ℝ) / offspringProb μ 0 =
      (∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ -
        (ℓ : ℝ) / offspringProb μ 0 * leafProb μ ℓ) / leafProb μ ℓ by
      field_simp [hleaf_pos.ne'], abs_div, abs_of_pos hleaf_pos]
  calc |∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ -
          (ℓ : ℝ) / offspringProb μ 0 * leafProb μ ℓ| / leafProb μ ℓ
      ≤ (C₁ / (ℓ : ℝ)) / (c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) :=
        div_le_div₀ (by positivity) (hexp q) (by positivity) hleaf_lo
    _ = C₁ / c₀ * Real.sqrt (ℓ : ℝ) := by
        field_simp [hℓ_rpos.ne', hc₀.ne', (Real.sqrt_pos.mpr hℓ_rpos).ne']

/-- Ratio convergence $\mathbb{E}[V \mid L = \ell] / \ell \to 1 / p_0$ along $\ell = d q + 1$. -/
theorem tendsto_condExp_vertexCount_div (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Tendsto
      (fun q : ℕ ↦ condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ))
          (walkPeriod (auxWalkMeasure μ) * q + 1) /
          ((walkPeriod (auxWalkMeasure μ) * q + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / offspringProb μ 0)) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have hd_pos : 0 < walkPeriod (auxWalkMeasure μ) :=
    walkPeriod_pos (integral_auxWalkMeasure_eq_one μ hp0)
  obtain ⟨C, hC, q₀, hbd⟩ := exists_bound_condExp_vertexCount_sub μ hp0 h2
  let ℓ : ℕ → ℕ := fun q ↦ walkPeriod (auxWalkMeasure μ) * q + 1
  have hℓ_top : Tendsto ℓ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by dsimp [ℓ]; nlinarith⟩
  have hsqrt_inv : Tendsto (fun q : ℕ ↦ C / Real.sqrt (ℓ q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hℓ_top))
  have hdiff0 : Tendsto (fun q : ℕ ↦
      condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) (ℓ q) / (ℓ q : ℝ) -
        1 / offspringProb μ 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsqrt_inv; filter_upwards [eventually_ge_atTop q₀] with q hq
    have hℓ_rpos : (0 : ℝ) < (ℓ q : ℝ) := by positivity
    rw [Real.norm_eq_abs, show condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) (ℓ q) /
        (ℓ q : ℝ) - 1 / offspringProb μ 0 =
        (condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) (ℓ q) -
          (ℓ q : ℝ) / offspringProb μ 0) / (ℓ q : ℝ) by field_simp [hℓ_rpos.ne', hp0.ne'],
      abs_div, abs_of_pos hℓ_rpos]
    calc |condExpGivenLeaves μ (fun T ↦ (T.vertexCount : ℝ)) (ℓ q) -
            (ℓ q : ℝ) / offspringProb μ 0| / (ℓ q : ℝ)
        ≤ (C * Real.sqrt (ℓ q : ℝ)) / (ℓ q : ℝ) := div_le_div_of_nonneg_right (hbd q hq) hℓ_rpos.le
      _ = C / Real.sqrt (ℓ q : ℝ) := by
          have hsq : Real.sqrt (ℓ q : ℝ) * Real.sqrt (ℓ q : ℝ) = (ℓ q : ℝ) :=
            Real.mul_self_sqrt hℓ_rpos.le
          field_simp [(Real.sqrt_pos.mpr hℓ_rpos).ne']; nlinarith
  convert hdiff0.add_const (1 / offspringProb μ 0) using 1
  · ext q; simp [ℓ]
  · simp


end Papers.arxiv_2305_03690
