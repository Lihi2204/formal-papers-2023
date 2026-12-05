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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2305_03690.FourierWalkBounds
public import Papers.arxiv_2305_03690.SubtreeGenerating

import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Reduced Offspring Equidistribution, Lagrange Walk Bridge, and First Moment Identity

Formalizes the unary-suppression equidistribution note (Note after Theorem 2), the Otter–Dwass /
Lagrange inversion bridge `auxWalkMeasure`, and the exact first vertex-count moment identity
(`\eqref{8}` part 1) for Boris Pittel, "Counting subtrees of the branching process tree by the
number of leaves" (`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.reducedOffspringMeasure`,
  `Papers.arxiv_2305_03690.leafProb_reducedOffspringMeasure`
- `Papers.arxiv_2305_03690.auxWalkStepSeries`, `Papers.arxiv_2305_03690.auxWalkMeasure`,
  `Papers.arxiv_2305_03690.leafSeries_eq_lagrangeSeries`
- `Papers.arxiv_2305_03690.isProbabilityMeasure_auxWalkMeasure`,
  `Papers.arxiv_2305_03690.auxWalkMeasure_real_zero_pos`,
  `Papers.arxiv_2305_03690.integral_auxWalkMeasure_eq_one`,
  `Papers.arxiv_2305_03690.integrable_sq_auxWalkMeasure`,
  `Papers.arxiv_2305_03690.walkVariance_auxWalkMeasure`
- `Papers.arxiv_2305_03690.leafProb_eq_div_convolutionPower`,
  `Papers.arxiv_2305_03690.eq_8_first`,
  `Papers.arxiv_2305_03690.exp_vertexCount_inter_leafCount_eq`

## Source correspondence

- `main.tex` Note after Theorem 2 (lines 146–151) and Section 4
  (`\eqref{8}`, line 274).
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat PowerSeries.WithPiTopology Topology

/-! ### Shared Discrete-Measure & Power-Series Helpers -/

private lemma integrable_discrete_of_tsum_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) {g : α → ℝ}
    (hg : Summable g) (hfg : ∀ x, P.real {x} * ‖f x‖ ≤ g x) : Integrable f P := by
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have h1 : ∀ x, ENNReal.ofReal ‖f x‖ * P {x} ≤ ENNReal.ofReal (g x) := fun x ↦ by
    rw [mul_comm, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hfg x)
  exact lt_of_le_of_lt ((tsum_le_tsum h1).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun x ↦ (mul_nonneg measureReal_nonneg (norm_nonneg _)).trans
      (hfg x)) hg).symm) ENNReal.ofReal_lt_top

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
    {f : α → ℝ} (hf : Integrable f P) :
    Summable fun x : α ↦ P.real {x} * |f x| := by
  have hfin : (∑' x : α, ENNReal.ofReal (P.real {x} * |f x|)) < ⊤ := by
    have hc : (fun x : α ↦ ENNReal.ofReal (P.real {x} * |f x|)) =
        fun x : α ↦ ENNReal.ofReal |f x| * P {x} := funext fun x ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    rw [hc]; simpa [hasFiniteIntegral_iff_norm, lintegral_countable'] using hf.2
  exact (ENNReal.summable_toReal hfin.ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (abs_nonneg (f x)))

private lemma sum_antidiagonal_eq_Iic (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 = ∑ m ∈ Finset.Iic n, f m (n - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : Finset.range (n + 1) = Finset.Iic n := by ext x; simp
  rw [hr]

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-! ### 3. Reduced Offspring Measure and Equidistribution Note -/

/-- Reduced offspring distribution $\{p'_j\}_{j \ge 0}$ obtained by conditioning out unary
branching ($p'_1 = 0$, $p'_j = p_j / (1 - p_1)$ for $j \ne 1$). -/
@[expose] noncomputable def reducedOffspringMeasure (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1)) •
      Measure.dirac j

/-- Definitional unfolding of `reducedOffspringMeasure`. -/
theorem reducedOffspringMeasure_def (μ : Measure ℕ) :
    reducedOffspringMeasure μ =
      Measure.sum fun j : ℕ ↦
        ENNReal.ofReal (if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1)) •
          Measure.dirac j := rfl

private lemma reducedOffspringMeasure_real_singleton (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (j : ℕ) :
    (reducedOffspringMeasure μ).real {j} =
      if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1) := by
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hw_nn : ∀ k : ℕ, 0 ≤ if k = 1 then 0 else offspringProb μ k / (1 - offspringProb μ 1) :=
    fun k ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (offspringProb_nonneg μ k) hp1.le]
  rw [reducedOffspringMeasure_def, Measure.real,
    Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp [ENNReal.toReal_ofReal (hw_nn j)]
  · intro k hk; simp [hk]

private lemma tsum_ite_ne_one {f : ℕ → ℝ} (hf : Summable f) :
    (∑' j : ℕ, if j = 1 then 0 else f j) = (∑' j : ℕ, f j) - f 1 := by
  have hs0 : Summable fun j : ℕ ↦ if j = 1 then 0 else f j :=
    hf.norm.of_norm_bounded fun j ↦ by by_cases hj : j = 1 <;> simp [hj]
  have hs1 : Summable fun j : ℕ ↦ if j = 1 then f 1 else 0 :=
    summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp [Finset.mem_singleton.not.mp hj]
  have hadd : (∑' j : ℕ, if j = 1 then 0 else f j) + f 1 = ∑' j : ℕ, f j := by
    rw [← tsum_ite_eq 1 fun _ ↦ f 1, ← hs0.tsum_add hs1]
    exact tsum_congr fun j ↦ by by_cases hj : j = 1 <;> simp [hj]
  linarith

/-- `reducedOffspringMeasure μ` is a probability measure on `ℕ` whenever `μ` is critical with
$p_0 > 0$. -/
theorem isProbabilityMeasure_reducedOffspringMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsProbabilityMeasure (reducedOffspringMeasure μ) := by
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  let w : ℕ → ℝ := fun j ↦ if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
    dsimp [w]; split_ifs <;> [exact le_rfl; exact div_nonneg (offspringProb_nonneg μ j) hp1.le]
  have hw_sum : Summable w :=
    ((hasSum_offspringProb μ).summable.div_const (1 - offspringProb μ 1)).of_nonneg_of_le
      hw_nn fun j ↦ by dsimp [w]; split_ifs <;>
        [exact div_nonneg (offspringProb_nonneg μ j) hp1.le; exact le_rfl]
  have htsum_w : (∑' j : ℕ, w j) = 1 := by
    change (∑' j : ℕ, if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1)) = 1
    rw [tsum_ite_ne_one ((hasSum_offspringProb μ).summable.div_const _), tsum_div_const,
      (hasSum_offspringProb μ).tsum_eq]; field_simp [hp1.ne']
  refine ⟨?_⟩; rw [reducedOffspringMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]; change ENNReal.ofReal (∑' j : ℕ, w j) = 1
  rw [htsum_w, ENNReal.ofReal_one]

/-- `reducedOffspringMeasure μ` is again a critical offspring distribution (`offspringMean = 1`). -/
theorem isCriticalOffspring_reducedOffspringMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    ProbabilityTheory.IsCriticalOffspring (reducedOffspringMeasure μ) := by
  have hprob := isProbabilityMeasure_reducedOffspringMeasure μ hp0
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hmean_μ : Summable fun j : ℕ ↦ offspringProb μ j * (j : ℝ) := by
    simpa [offspringProb_def, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      summable_real_singleton_mul_of_integrable μ
        (‹ProbabilityTheory.IsCriticalOffspring μ›.toHasFiniteOffspringMean.integrable_natCast)
  have htsum_μ : (∑' j : ℕ, offspringProb μ j * (j : ℝ)) = 1 := by
    have h1 := integral_countable
      ‹ProbabilityTheory.IsCriticalOffspring μ›.toHasFiniteOffspringMean.integrable_natCast
    rw [← ProbabilityTheory.offspringMean_def,
      ‹ProbabilityTheory.IsCriticalOffspring μ›.offspringMean_eq_one] at h1
    simpa [offspringProb_def, smul_eq_mul] using h1.symm
  have hsum_j : Summable fun j : ℕ ↦ (reducedOffspringMeasure μ).real {j} * (j : ℝ) := by
    refine (hmean_μ.div_const (1 - offspringProb μ 1)).of_nonneg_of_le
      (fun j ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg j)) fun j ↦ ?_
    rw [reducedOffspringMeasure_real_singleton μ hp0 j]; by_cases hj : j = 1
    · simp only [hj, ↓reduceIte, zero_mul]
      exact div_nonneg (mul_nonneg (offspringProb_nonneg μ 1) (Nat.cast_nonneg 1)) hp1.le
    · simp [hj, div_mul_eq_mul_div]
  have hw_int : Integrable (fun j : ℕ ↦ (j : ℝ)) (reducedOffspringMeasure μ) :=
    integrable_discrete_of_tsum_le _ _ hsum_j fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j)]
  refine ⟨⟨hprob, hw_int⟩, ?_⟩
  rw [ProbabilityTheory.offspringMean_def, integral_countable hw_int]
  simp_rw [smul_eq_mul, reducedOffspringMeasure_real_singleton μ hp0]
  have hcongr : (fun j : ℕ ↦ (if j = 1 then 0 else offspringProb μ j / (1 - offspringProb μ 1)) *
      (j : ℝ)) = fun j : ℕ ↦
      if j = 1 then 0 else offspringProb μ j * (j : ℝ) / (1 - offspringProb μ 1) :=
    funext fun j ↦ by by_cases hj : j = 1 <;> simp [hj, div_mul_eq_mul_div]
  rw [hcongr, tsum_ite_ne_one (hmean_μ.div_const _), tsum_div_const, htsum_μ]
  simp only [Nat.cast_one, mul_one]; field_simp [hp1.ne']

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ}
    (hf0 : PowerSeries.constantCoeff f = 0) {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (f ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · rw [ih ha, zero_mul]
    · have hb : ab.2 = 0 := by omega
      rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]

private lemma summable_C_mul_leafSeries_pow_nat (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * leafSeries μ ^ j := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega),
    mul_zero]

private lemma coeff_subst_of_constantCoeff_zero (ψ f : PowerSeries ℝ)
    (hf0 : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n (ψ.subst f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d ψ * PowerSeries.coeff n (f ^ d) := by
  have hsf : PowerSeries.HasSubst f := .of_constantCoeff_zero' hf0
  rw [PowerSeries.coeff_subst' hsf]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
  rw [Function.mem_support, ne_eq, smul_eq_mul] at hd; rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hle; apply hd
  rw [coeff_pow_eq_zero_of_lt hf0 (by omega), mul_zero]

private lemma summable_C_mul_X_pow (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * PowerSeries.X ^ j := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma coeff_one_sub_tsum_C_mul_X_pow (c : ℕ → ℝ) (d : ℕ) :
    PowerSeries.coeff d (1 - ∑' j : ℕ, PowerSeries.C (c j) * PowerSeries.X ^ j) =
      (if d = 0 then 1 else 0) - c d := by
  have h1 := ((summable_C_mul_X_pow c).hasSum.map (PowerSeries.coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff ℝ d)).tsum_eq
  rw [map_sub, PowerSeries.coeff_one, ← h1, tsum_eq_single d]
  · simp
  · intro j hj; simp [hj.symm]

private lemma eq_lagrangeSeries_of_offspring (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (ψ : PowerSeries ℝ) (hψ : IsUnit (PowerSeries.constantCoeff ψ))
    (hψ_mul : ψ * (1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j) =
      PowerSeries.C (offspringProb μ 0)) :
    leafSeries μ = PowerSeries.lagrangeSeries ψ hψ := by
  refine (PowerSeries.eq_lagrangeSeries_iff ψ hψ).mpr ⟨constantCoeff_leafSeries μ, ?_⟩
  let U : PowerSeries ℝ :=
    1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j
  let G : PowerSeries ℝ :=
    1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ j
  have hcoeff_G : ∀ n : ℕ, PowerSeries.coeff n G =
      (if n = 0 then 1 else 0) -
        ∑ d ∈ Finset.range (n + 1),
          offspringProb μ (d + 1) * PowerSeries.coeff n (leafSeries μ ^ d) := by
    intro n; dsimp [G]
    have h1 := ((summable_C_mul_leafSeries_pow_nat μ fun j ↦ offspringProb μ (j + 1)).hasSum.map
      (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)).tsum_eq
    rw [map_sub, PowerSeries.coeff_one, ← h1, tsum_eq_sum (s := Finset.range (n + 1))]
    · refine congrArg (_ - ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
      dsimp only [Function.comp_def]; rw [PowerSeries.coeff_C_mul]
    · intro j hj; rw [Finset.mem_range, not_lt] at hj; dsimp only [Function.comp_def]
      rw [PowerSeries.coeff_C_mul,
        coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega), mul_zero]
  have hU_subst : U.subst (leafSeries μ) = G := by
    ext n
    rw [coeff_subst_of_constantCoeff_zero U (leafSeries μ) (constantCoeff_leafSeries μ) n, hcoeff_G]
    have hsub_sum : ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d U * PowerSeries.coeff n (leafSeries μ ^ d) =
        ∑ d ∈ Finset.range (n + 1),
          ((if d = 0 then (1 : ℝ) else 0) * PowerSeries.coeff n (leafSeries μ ^ d) -
            offspringProb μ (d + 1) * PowerSeries.coeff n (leafSeries μ ^ d)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [U]; rw [coeff_one_sub_tsum_C_mul_X_pow, sub_mul]
    rw [hsub_sum, Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp only [ite_true, pow_zero, PowerSeries.coeff_one, one_mul]
    · intro d _ hd; simp [hd]
    · intro hnot; simp at hnot
  have hG_unit : IsUnit (PowerSeries.constantCoeff G) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff_G 0]
    simp only [ite_true, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      PowerSeries.coeff_one, mul_one]
    have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
      have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
    exact isUnit_iff_ne_zero.mpr hp1
  have hleaf_G : leafSeries μ * G = PowerSeries.C (offspringProb μ 0) * PowerSeries.X := by
    have hsum_shift : (∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ (j + 1)) =
        leafSeries μ * ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ j := by
      have hs := ((summable_C_mul_leafSeries_pow_nat μ
        fun j ↦ offspringProb μ (j + 1)).hasSum.mul_left (leafSeries μ)).tsum_eq
      rw [← hs]; exact tsum_congr fun j ↦ by rw [pow_succ]; ring
    have h1 := leafSeries_eq μ hp0; rw [hsum_shift] at h1; dsimp [G]; linear_combination h1
  have hsf : PowerSeries.HasSubst (leafSeries μ) :=
    .of_constantCoeff_zero' (constantCoeff_leafSeries μ)
  have hsubst_mul : ψ.subst (leafSeries μ) * G = PowerSeries.C (offspringProb μ 0) := by
    rw [← hU_subst, ← PowerSeries.coe_substAlgHom hsf, ← map_mul, hψ_mul,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C]; rfl
  calc leafSeries μ = (leafSeries μ * G) * G⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel G hG_unit.ne_zero, mul_one]
    _ = PowerSeries.X * ((ψ.subst (leafSeries μ) * G) * G⁻¹) := by
        rw [hleaf_G, ← hsubst_mul]; ring
    _ = PowerSeries.X * ψ.subst (leafSeries μ) := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel G hG_unit.ne_zero, mul_one]

/-- **Equidistribution Note**: suppressing unary vertices preserves the leaf-count distribution
$\mathbb{P}_{\mu'}(L = \ell) = \mathbb{P}_\mu(L = \ell)$ for all $\ell \in \mathbb{N}$. -/
theorem leafProb_reducedOffspringMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    leafProb (reducedOffspringMeasure μ) ℓ = leafProb μ ℓ := by
  let μ' := reducedOffspringMeasure μ
  have hcrit' := isCriticalOffspring_reducedOffspringMeasure μ hp0
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hp0' : 0 < offspringProb μ' 0 := by
    rw [offspringProb_def, reducedOffspringMeasure_real_singleton μ hp0 0]; simp [div_pos hp0 hp1]
  let U : PowerSeries ℝ :=
    1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j
  let U' : PowerSeries ℝ :=
    1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ' (j + 1)) * PowerSeries.X ^ j
  have hU_unit : IsUnit (PowerSeries.constantCoeff U) := by
    have hp1_ne : 1 - offspringProb μ 1 ≠ 0 := hp1.ne'
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_one_sub_tsum_C_mul_X_pow]
    simp [hp1_ne]
  let ψ : PowerSeries ℝ := PowerSeries.C (offspringProb μ 0) * U⁻¹
  have hψU : ψ * U = PowerSeries.C (offspringProb μ 0) := by
    dsimp [ψ]; rw [mul_assoc, PowerSeries.inv_mul_cancel U hU_unit.ne_zero, mul_one]
  have hψ_unit : IsUnit (PowerSeries.constantCoeff ψ) := by
    have hm : IsUnit (PowerSeries.constantCoeff (ψ * U)) := by
      rw [hψU, PowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr hp0.ne'
    rw [map_mul] at hm; exact isUnit_of_mul_isUnit_left hm
  have hU_rel : PowerSeries.C (1 - offspringProb μ 1) * U' = U := by
    ext d
    rw [PowerSeries.coeff_C_mul, coeff_one_sub_tsum_C_mul_X_pow, coeff_one_sub_tsum_C_mul_X_pow]
    dsimp [μ']
    rw [offspringProb_def (reducedOffspringMeasure μ),
      reducedOffspringMeasure_real_singleton μ hp0 (d + 1)]
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub, mul_neg]
      exact congrArg Neg.neg (mul_div_cancel₀ _ hp1.ne')
  have hψU' : ψ * U' = PowerSeries.C (offspringProb μ' 0) := by
    have hp0'_eq : offspringProb μ' 0 = offspringProb μ 0 / (1 - offspringProb μ 1) := by
      dsimp [μ']; rw [offspringProb_def, reducedOffspringMeasure_real_singleton μ hp0 0]; simp
    have hmul : PowerSeries.C (1 - offspringProb μ 1) * (ψ * U') =
        PowerSeries.C (1 - offspringProb μ 1) * PowerSeries.C (offspringProb μ' 0) := by
      calc PowerSeries.C (1 - offspringProb μ 1) * (ψ * U')
          = ψ * (PowerSeries.C (1 - offspringProb μ 1) * U') := by ring
        _ = PowerSeries.C ((1 - offspringProb μ 1) * offspringProb μ' 0) := by
            rw [hU_rel, hψU, hp0'_eq, mul_div_cancel₀ _ hp1.ne']
        _ = PowerSeries.C (1 - offspringProb μ 1) * PowerSeries.C (offspringProb μ' 0) :=
            map_mul _ _ _
    have hinv := congrArg (PowerSeries.C (1 - offspringProb μ 1)⁻¹ * ·) hmul
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp1.ne', map_one, one_mul] at hinv
    exact hinv
  have hser : leafSeries μ' = leafSeries μ :=
    (eq_lagrangeSeries_of_offspring μ' hp0' ψ hψ_unit hψU').trans
      (eq_lagrangeSeries_of_offspring μ hp0 ψ hψ_unit hψU).symm
  simpa only [coeff_leafSeries] using congrArg (PowerSeries.coeff ℓ) hser

/-! ### 4. Lagrange Inversion Auxiliary Walk Measure and Exact Moments -/

/-- Auxiliary random-walk step generating series
$\phi_\mu(X) = p_0 \bigl(1 - \sum_{j \ge 0} p_{j+1} X^j\bigr)^{-1} \in \mathbb{R}\llbracket X
\rrbracket$ for Lagrange–Bürmann inversion of `leafSeries μ`. -/
@[expose] noncomputable def auxWalkStepSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  PowerSeries.C (offspringProb μ 0) *
    (1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j)⁻¹

/-- Definitional unfolding of `auxWalkStepSeries`. -/
theorem auxWalkStepSeries_def (μ : Measure ℕ) :
    auxWalkStepSeries μ =
      PowerSeries.C (offspringProb μ 0) *
        (1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j)⁻¹ := rfl

/-- Auxiliary random-walk step measure on `ℕ` with weights `[X^k] auxWalkStepSeries μ`. -/
@[expose] noncomputable def auxWalkMeasure (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (PowerSeries.coeff k (auxWalkStepSeries μ)) • Measure.dirac k

/-- Definitional unfolding of `auxWalkMeasure`. -/
theorem auxWalkMeasure_def (μ : Measure ℕ) :
    auxWalkMeasure μ =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (PowerSeries.coeff k (auxWalkStepSeries μ)) • Measure.dirac k := rfl

private lemma auxWalkStepSeries_mul_denom (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    auxWalkStepSeries μ *
      (1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j) =
      PowerSeries.C (offspringProb μ 0) := by
  let U : PowerSeries ℝ :=
    1 - ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * PowerSeries.X ^ j
  have hU_unit : IsUnit (PowerSeries.constantCoeff U) := by
    have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
      have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_one_sub_tsum_C_mul_X_pow]
    simp [hp1]
  rw [auxWalkStepSeries_def, mul_assoc, PowerSeries.inv_mul_cancel U hU_unit.ne_zero, mul_one]

/-- The constant term of `auxWalkStepSeries μ` is $p_0 / (1 - p_1) \ne 0$, hence a unit in
$\mathbb{R}$. -/
theorem isUnit_constantCoeff_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsUnit (PowerSeries.constantCoeff (auxWalkStepSeries μ)) := by
  have hm := congrArg PowerSeries.constantCoeff (auxWalkStepSeries_mul_denom μ hp0)
  rw [map_mul, PowerSeries.constantCoeff_C] at hm
  exact isUnit_of_mul_isUnit_left (hm ▸ isUnit_iff_ne_zero.mpr hp0.ne')

/-- Lagrange-series identification $f(X) = T_{\phi_\mu}(X)$ via
`PowerSeries.eq_lagrangeSeries_iff`. -/
theorem leafSeries_eq_lagrangeSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    leafSeries μ =
      PowerSeries.lagrangeSeries (auxWalkStepSeries μ)
        (isUnit_constantCoeff_auxWalkStepSeries μ hp0) :=
  eq_lagrangeSeries_of_offspring μ hp0 (auxWalkStepSeries μ)
    (isUnit_constantCoeff_auxWalkStepSeries μ hp0) (auxWalkStepSeries_mul_denom μ hp0)

private lemma coeff_zero_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    PowerSeries.coeff 0 (auxWalkStepSeries μ) = offspringProb μ 0 / (1 - offspringProb μ 1) := by
  have h0 := congrArg (PowerSeries.coeff 0) (auxWalkStepSeries_mul_denom μ hp0)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_one_sub_tsum_C_mul_X_pow, PowerSeries.coeff_C] at h0
  simp only [ite_true] at h0
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  exact eq_div_of_mul_eq hp1 h0

private lemma coeff_succ_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (n : ℕ) :
    (1 - offspringProb μ 1) * PowerSeries.coeff (n + 1) (auxWalkStepSeries μ) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (auxWalkStepSeries μ) * offspringProb μ (n + 2 - m) := by
  have hn := congrArg (PowerSeries.coeff (n + 1)) (auxWalkStepSeries_mul_denom μ hp0)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)] at hn
  simp_rw [coeff_one_sub_tsum_C_mul_X_pow] at hn
  simp only [Nat.sub_self, ite_true] at hn
  have hrest : ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (auxWalkStepSeries μ) *
        ((if n + 1 - m = 0 then (1 : ℝ) else 0) - offspringProb μ (n + 1 - m + 1)) =
      -∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (auxWalkStepSeries μ) * offspringProb μ (n + 2 - m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n + 1 := Finset.mem_range.mp hm
    have hsub_ne : n + 1 - m ≠ 0 := by omega
    have hsub_eq : n + 1 - m + 1 = n + 2 - m := by omega
    simp [hsub_ne, hsub_eq]
  rw [hrest] at hn; linear_combination hn

private lemma coeff_auxWalkStepSeries_nonneg (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (auxWalkStepSeries μ) := by
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [coeff_zero_auxWalkStepSeries μ hp0]; exact div_nonneg hp0.le hp1.le
    | succ n =>
      exact nonneg_of_mul_nonneg_right ((coeff_succ_auxWalkStepSeries μ hp0 n) ▸
        Finset.sum_nonneg fun m hm ↦ mul_nonneg (ih m (Finset.mem_range.mp hm))
          (offspringProb_nonneg μ _)) hp1

private def sigmaRangeEquiv : (Σ n : ℕ, Finset.range (n + 1)) ≃ ℕ × ℕ where
  toFun q := (q.2.1, q.1 - q.2.1)
  invFun ab := ⟨ab.1 + ab.2, ⟨ab.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by
    have hm' := Finset.mem_range.mp hm
    refine Sigma.ext (by dsimp; omega) ((Subtype.heq_iff_coe_eq ?_).mpr rfl)
    intro k; simp [show m + (n - m) = n by omega]
  right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp

private lemma summable_and_tsum_conv_range {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) :
    Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), a m * b (n - m)) ∧
      (∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), a m * b (n - m)) =
        (∑' m : ℕ, a m) * (∑' r : ℕ, b r) := by
  have h_all := ha.mul_of_nonneg hb ha_nn hb_nn
  have hsig_sum : Summable fun q : Σ n : ℕ, Finset.range (n + 1) ↦ a q.2.1 * b (q.1 - q.2.1) :=
    (h_all.comp_injective sigmaRangeEquiv.injective).congr fun _ ↦ rfl
  have hrow_sum : Summable fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), a m * b (n - m) := by
    refine hsig_sum.sigma.congr fun n ↦ ?_
    rw [tsum_fintype]; exact Finset.sum_coe_sort (Finset.range (n + 1)) fun m ↦ a m * b (n - m)
  refine ⟨hrow_sum, ?_⟩
  rw [ha.tsum_mul_tsum hb h_all, ← sigmaRangeEquiv.tsum_eq]
  change ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), a m * b (n - m) =
    ∑' q : Σ n : ℕ, Finset.range (n + 1), a q.2.1 * b (q.1 - q.2.1)
  rw [hsig_sum.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]; exact (Finset.sum_coe_sort (Finset.range (n + 1)) fun m ↦ a m * b (n - m)).symm

private lemma sum_weighted_coeff_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (w : ℕ → ℝ) (N : ℕ) :
    (1 - offspringProb μ 1) *
      (∑ n ∈ Finset.range (N + 1), w n * PowerSeries.coeff n (auxWalkStepSeries μ)) =
      w 0 * offspringProb μ 0 +
        ∑ m ∈ Finset.range N, PowerSeries.coeff m (auxWalkStepSeries μ) *
          ∑ r ∈ Finset.range (N - m), w (m + r + 1) * offspringProb μ (r + 2) := by
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]; rw [coeff_zero_auxWalkStepSeries μ hp0]; field_simp [hp1]
  | succ N ih =>
    rw [Finset.sum_range_succ (fun n ↦ w n * PowerSeries.coeff n (auxWalkStepSeries μ)),
      mul_add, ih]
    have htop : (1 - offspringProb μ 1) *
        (w (N + 1) * PowerSeries.coeff (N + 1) (auxWalkStepSeries μ)) =
        ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (auxWalkStepSeries μ) *
          (w (N + 1) * offspringProb μ (N + 2 - m)) := by
      calc (1 - offspringProb μ 1) *
              (w (N + 1) * PowerSeries.coeff (N + 1) (auxWalkStepSeries μ))
          = w (N + 1) *
              ((1 - offspringProb μ 1) * PowerSeries.coeff (N + 1) (auxWalkStepSeries μ)) := by
            ring
        _ = ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (auxWalkStepSeries μ) *
              (w (N + 1) * offspringProb μ (N + 2 - m)) := by
            rw [coeff_succ_auxWalkStepSeries μ hp0 N, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [htop, Finset.sum_range_succ (fun m ↦ PowerSeries.coeff m (auxWalkStepSeries μ) *
      (w (N + 1) * offspringProb μ (N + 2 - m))), ← add_assoc, add_assoc (w 0 * offspringProb μ 0)]
    have hcomb : (∑ m ∈ Finset.range N, PowerSeries.coeff m (auxWalkStepSeries μ) *
          ∑ r ∈ Finset.range (N - m), w (m + r + 1) * offspringProb μ (r + 2)) +
        ∑ m ∈ Finset.range N, PowerSeries.coeff m (auxWalkStepSeries μ) *
          (w (N + 1) * offspringProb μ (N + 2 - m)) =
        ∑ m ∈ Finset.range N, PowerSeries.coeff m (auxWalkStepSeries μ) *
          ∑ r ∈ Finset.range (N + 1 - m), w (m + r + 1) * offspringProb μ (r + 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt := Finset.mem_range.mp hm
      rw [show N + 1 - m = (N - m) + 1 by omega, Finset.sum_range_succ, mul_add,
        show m + (N - m) + 1 = N + 1 by omega, show (N - m) + 2 = N + 2 - m by omega]
    rw [hcomb, Finset.sum_range_succ (fun m ↦ PowerSeries.coeff m (auxWalkStepSeries μ) *
      ∑ r ∈ Finset.range (N + 1 - m), w (m + r + 1) * offspringProb μ (r + 2)) N]
    simp only [Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton, add_assoc]

private lemma tsum_offspringProb_shift_two (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] :
    (∑' r : ℕ, offspringProb μ (r + 2)) = 1 - offspringProb μ 0 - offspringProb μ 1 := by
  have hs := (hasSum_offspringProb μ).summable
  have h1 := hs.tsum_eq_zero_add
  have h2 := (hs.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  rw [(hasSum_offspringProb μ).tsum_eq] at h1; simp only [Function.comp_apply] at h2; linarith

private lemma auxWalk_b1_summable_and_tsum (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] :
    Summable (fun r : ℕ ↦ offspringProb μ (r + 2) * ((r + 1 : ℕ) : ℝ)) ∧
      (∑' r : ℕ, offspringProb μ (r + 2) * ((r + 1 : ℕ) : ℝ)) = offspringProb μ 0 := by
  have hp_tail := tsum_offspringProb_shift_two μ
  have hp_tail_sum : Summable fun r : ℕ ↦ offspringProb μ (r + 2) :=
    (hasSum_offspringProb μ).summable.comp_injective (add_left_injective 2)
  have hmean_sum : Summable fun k : ℕ ↦ offspringProb μ k * (k : ℝ) := by
    simpa [offspringProb_def, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      summable_real_singleton_mul_of_integrable μ
        (‹ProbabilityTheory.IsCriticalOffspring μ›.toHasFiniteOffspringMean.integrable_natCast)
  have hmean_one : (∑' k : ℕ, offspringProb μ k * (k : ℝ)) = 1 := by
    have h1 := integral_countable
      ‹ProbabilityTheory.IsCriticalOffspring μ›.toHasFiniteOffspringMean.integrable_natCast
    rw [← ProbabilityTheory.offspringMean_def,
      ‹ProbabilityTheory.IsCriticalOffspring μ›.offspringMean_eq_one] at h1
    simpa [offspringProb_def, smul_eq_mul] using h1.symm
  have hb1_sum : Summable fun r : ℕ ↦ offspringProb μ (r + 2) * ((r + 1 : ℕ) : ℝ) :=
    (hmean_sum.comp_injective (add_left_injective 2)).of_nonneg_of_le
      (fun r ↦ mul_nonneg (offspringProb_nonneg μ _) (Nat.cast_nonneg _))
      (fun r ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (r + 1))
        (offspringProb_nonneg μ _))
  refine ⟨hb1_sum, ?_⟩
  have hshift :
      (∑' r : ℕ, offspringProb μ (r + 2) * ((r + 2 : ℕ) : ℝ)) = 1 - offspringProb μ 1 := by
    have s1 := hmean_sum.tsum_eq_zero_add
    have s2 := (hmean_sum.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    rw [hmean_one] at s1; simp only [Function.comp_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, mul_one] at s1 s2; linarith
  have hsub := ((hmean_sum.comp_injective (add_left_injective 2)).tsum_sub hp_tail_sum)
  simp only [Function.comp_apply] at hsub; rw [hshift, hp_tail] at hsub
  refine (tsum_congr fun r ↦ ?_).trans (hsub.trans (by ring)); push_cast; ring

private lemma summable_and_tsum_coeff_auxWalkStepSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    Summable (fun k : ℕ ↦ PowerSeries.coeff k (auxWalkStepSeries μ)) ∧
      (∑' k : ℕ, PowerSeries.coeff k (auxWalkStepSeries μ)) = 1 := by
  let a : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (auxWalkStepSeries μ)
  let p : ℕ → ℝ := offspringProb μ
  have ha_nn : ∀ k, 0 ≤ a k := coeff_auxWalkStepSeries_nonneg μ hp0
  have hp_tail : (∑' r : ℕ, p (r + 2)) = 1 - p 0 - p 1 := tsum_offspringProb_shift_two μ
  have hp_tail_nn : 0 ≤ 1 - p 0 - p 1 := hp_tail ▸ tsum_nonneg fun r ↦ offspringProb_nonneg μ _
  have hp_tail_sum : Summable fun r : ℕ ↦ p (r + 2) :=
    (hasSum_offspringProb μ).summable.comp_injective (add_left_injective 2)
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ 1 := by
    intro N; cases N with
    | zero => simp
    | succ N =>
      have hw := sum_weighted_coeff_auxWalkStepSeries μ hp0 (fun _ ↦ 1) N
      simp only [one_mul] at hw
      have hle1 : ∑ m ∈ Finset.range N, a m * ∑ r ∈ Finset.range (N - m), p (r + 2) ≤
          (1 - p 0 - p 1) * ∑ n ∈ Finset.range (N + 1), a n :=
        (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          ((hp_tail_sum.sum_le_tsum _ fun _ _ ↦ offspringProb_nonneg μ _).trans_eq hp_tail)
          (ha_nn m)).trans (by
          rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
              fun _ _ _ ↦ ha_nn _) hp_tail_nn)
      have hp0_mul : p 0 * ∑ n ∈ Finset.range (N + 1), a n ≤ p 0 := by linarith
      exact le_of_mul_le_mul_left (by simpa [mul_one] using hp0_mul) hp0
  have ha_sum : Summable a := summable_of_sum_range_le ha_nn hbound
  obtain ⟨_, hconv⟩ := summable_and_tsum_conv_range ha_sum hp_tail_sum ha_nn
    (fun _ ↦ offspringProb_nonneg μ _)
  have hp1 : 1 - p 1 ≠ 0 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have htsum_eq : (1 - p 1) * ∑' n : ℕ, a n = p 0 + (∑' m : ℕ, a m) * (1 - p 0 - p 1) := by
    calc (1 - p 1) * ∑' n : ℕ, a n
        = (1 - p 1) * a 0 + ∑' n : ℕ, (1 - p 1) * a (n + 1) := by
            rw [ha_sum.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
      _ = p 0 + ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), a m * p (n - m + 2) := by
            have ha0 : a 0 = p 0 / (1 - p 1) := coeff_zero_auxWalkStepSeries μ hp0
            rw [ha0, mul_div_cancel₀ _ hp1]; congr 1
            refine tsum_congr fun n ↦ (coeff_succ_auxWalkStepSeries μ hp0 n).trans
              (Finset.sum_congr rfl fun m hm ↦ ?_)
            have hm' := Finset.mem_range.mp hm; rw [show n + 2 - m = n - m + 2 by omega]
      _ = p 0 + (∑' m : ℕ, a m) * (1 - p 0 - p 1) := by rw [hconv, hp_tail]
  have hlin : p 0 * ∑' k : ℕ, a k = p 0 := by linear_combination htsum_eq
  exact ⟨ha_sum, mul_left_cancel₀ hp0.ne' (by simpa [mul_one] using hlin)⟩

private lemma auxWalkMeasure_real_singleton (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k : ℕ) :
    (auxWalkMeasure μ).real {k} = PowerSeries.coeff k (auxWalkStepSeries μ) := by
  rw [auxWalkMeasure_def, Measure.real, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp [ENNReal.toReal_ofReal (coeff_auxWalkStepSeries_nonneg μ hp0 k)]
  · intro j hj; simp [hj]

/-- `auxWalkMeasure μ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_auxWalkMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsProbabilityMeasure (auxWalkMeasure μ) := by
  obtain ⟨ha_sum, ha_one⟩ := summable_and_tsum_coeff_auxWalkStepSeries μ hp0
  refine ⟨?_⟩; rw [auxWalkMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (coeff_auxWalkStepSeries_nonneg μ hp0) ha_sum, ha_one,
    ENNReal.ofReal_one]

/-- The auxiliary walk step distribution assigns positive mass `p_0 / (1 - p_1) > 0` to `0`. -/
theorem auxWalkMeasure_real_zero_pos (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    0 < (auxWalkMeasure μ).real {0} := by
  rw [auxWalkMeasure_real_singleton μ hp0 0, coeff_zero_auxWalkStepSeries μ hp0]
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  exact div_pos hp0 hp1

private lemma auxWalk_first_moment (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    Summable (fun k : ℕ ↦ PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ)) ∧
      (∑' k : ℕ, PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ)) = 1 := by
  let a : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (auxWalkStepSeries μ)
  let p : ℕ → ℝ := offspringProb μ
  have ha_nn : ∀ k, 0 ≤ a k := coeff_auxWalkStepSeries_nonneg μ hp0
  obtain ⟨ha_sum, ha_one⟩ := summable_and_tsum_coeff_auxWalkStepSeries μ hp0
  have hp_tail := tsum_offspringProb_shift_two μ
  have hp_tail_nn : 0 ≤ 1 - p 0 - p 1 := hp_tail ▸ tsum_nonneg fun r ↦ offspringProb_nonneg μ _
  have hp_tail_sum : Summable fun r : ℕ ↦ p (r + 2) :=
    (hasSum_offspringProb μ).summable.comp_injective (add_left_injective 2)
  let b1 : ℕ → ℝ := fun r ↦ p (r + 2) * ((r + 1 : ℕ) : ℝ)
  have hb1_nn : ∀ r, 0 ≤ b1 r := fun r ↦ mul_nonneg (offspringProb_nonneg μ _) (Nat.cast_nonneg _)
  obtain ⟨hb1_sum, hb1_tsum⟩ := auxWalk_b1_summable_and_tsum μ
  have ha1_bound : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n * (n : ℝ) ≤ 1 := by
    intro N; cases N with
    | zero => simp
    | succ N =>
      have hw := sum_weighted_coeff_auxWalkStepSeries μ hp0 (fun n ↦ (n : ℝ)) N
      simp only [Nat.cast_zero, zero_mul, zero_add] at hw
      have hcomm : (∑ n ∈ Finset.range (N + 1), (n : ℝ) * a n) =
          ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm] at hw
      have hle1 : ∑ m ∈ Finset.range N, a m *
          ∑ r ∈ Finset.range (N - m), ((m + r + 1 : ℕ) : ℝ) * p (r + 2) ≤
          ∑ m ∈ Finset.range N, a m * ((m : ℝ) * (1 - p 0 - p 1) + p 0) := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn m)
        have hsplit : ∑ r ∈ Finset.range (N - m), ((m + r + 1 : ℕ) : ℝ) * p (r + 2) =
            (m : ℝ) * ∑ r ∈ Finset.range (N - m), p (r + 2) + ∑ r ∈ Finset.range (N - m), b1 r := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [b1]; push_cast; ring
        rw [hsplit]
        exact add_le_add
          (mul_le_mul_of_nonneg_left ((hp_tail_sum.sum_le_tsum _ fun _ _ ↦
            offspringProb_nonneg μ _).trans_eq hp_tail) (Nat.cast_nonneg m))
          ((hb1_sum.sum_le_tsum _ fun _ _ ↦ hb1_nn _).trans_eq hb1_tsum)
      have h1 : ∑ m ∈ Finset.range N, a m * ((m : ℝ) * (1 - p 0 - p 1) + p 0) =
          (1 - p 0 - p 1) * (∑ m ∈ Finset.range N, a m * (m : ℝ)) +
            p 0 * ∑ m ∈ Finset.range N, a m := by
        calc ∑ m ∈ Finset.range N, a m * ((m : ℝ) * (1 - p 0 - p 1) + p 0)
            = ∑ m ∈ Finset.range N, ((1 - p 0 - p 1) * (a m * (m : ℝ)) + p 0 * a m) :=
                Finset.sum_congr rfl fun m _ ↦ by ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have s1 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ a n * (n : ℝ))
          (Finset.range_mono (Nat.le_succ N)) fun n _ _ ↦ mul_nonneg (ha_nn n) (Nat.cast_nonneg n))
        hp_tail_nn
      have s2 := mul_le_mul_of_nonneg_left
        ((ha_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ ha_nn _).trans_eq ha_one) hp0.le
      have hp0_mul : p 0 * ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ≤ p 0 := by linarith
      exact le_of_mul_le_mul_left (by simpa [mul_one] using hp0_mul) hp0
  have ha1_sum : Summable fun k : ℕ ↦ a k * (k : ℝ) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (ha_nn k) (Nat.cast_nonneg k)) ha1_bound
  obtain ⟨hs1_row, hconv1⟩ := summable_and_tsum_conv_range ha1_sum hp_tail_sum
    (fun k ↦ mul_nonneg (ha_nn k) (Nat.cast_nonneg k)) (fun _ ↦ offspringProb_nonneg μ _)
  obtain ⟨hs2_row, hconv2⟩ := summable_and_tsum_conv_range ha_sum hb1_sum ha_nn hb1_nn
  have hstep : ∀ n : ℕ, (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      (∑ m ∈ Finset.range (n + 1), (a m * (m : ℝ)) * p (n - m + 2)) +
        ∑ m ∈ Finset.range (n + 1), a m * b1 (n - m) := fun n ↦ by
    calc (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ))
        = ((n + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n + 1), a m * p (n + 2 - m) := by
            rw [← coeff_succ_auxWalkStepSeries μ hp0 n]; ring
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm' := Finset.mem_range.mp hm
          dsimp [b1]
          rw [show n + 2 - m = n - m + 2 by omega, show n + 1 = m + (n - m + 1) by omega]
          push_cast; ring
  have htot1 : (1 - p 1) * ∑' k : ℕ, a k * (k : ℝ) =
      (∑' k : ℕ, a k * (k : ℝ)) * (1 - p 0 - p 1) + p 0 := by
    calc (1 - p 1) * ∑' k : ℕ, a k * (k : ℝ)
        = ∑' n : ℕ, (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ)) := by
            rw [ha1_sum.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, zero_add]
            rw [← tsum_mul_left]
      _ = (∑' k : ℕ, a k * (k : ℝ)) * (1 - p 0 - p 1) + p 0 := by
            rw [tsum_congr hstep, (hs1_row.hasSum.add hs2_row.hasSum).tsum_eq,
              hconv1, hconv2, hp_tail, ha_one, hb1_tsum, one_mul]
  have hlin : p 0 * ∑' k : ℕ, a k * (k : ℝ) = p 0 := by linear_combination htot1
  exact ⟨ha1_sum, mul_left_cancel₀ hp0.ne' (by simpa [mul_one] using hlin)⟩

private lemma auxWalk_second_moment (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Summable (fun k : ℕ ↦ PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ) ^ 2) ∧
      (∑' k : ℕ, PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ) ^ 2) =
        offspringVariance μ / offspringProb μ 0 + 1 := by
  let a : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (auxWalkStepSeries μ)
  let p : ℕ → ℝ := offspringProb μ
  let σ2 : ℝ := offspringVariance μ
  have ha_nn : ∀ k, 0 ≤ a k := coeff_auxWalkStepSeries_nonneg μ hp0
  obtain ⟨ha_sum, ha_one⟩ := summable_and_tsum_coeff_auxWalkStepSeries μ hp0
  obtain ⟨ha1_sum, ha1_one⟩ := auxWalk_first_moment μ hp0
  have hp_tail := tsum_offspringProb_shift_two μ
  have hp_tail_nn : 0 ≤ 1 - p 0 - p 1 := hp_tail ▸ tsum_nonneg fun r ↦ offspringProb_nonneg μ _
  have hp_tail_sum : Summable fun r : ℕ ↦ p (r + 2) :=
    (hasSum_offspringProb μ).summable.comp_injective (add_left_injective 2)
  have h_int : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) μ := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 from
      funext fun k ↦ by ring]
    have hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
      ‹ProbabilityTheory.IsCriticalOffspring μ›.toHasFiniteOffspringMean.integrable_natCast
    exact (h2.sub (hmean_int.const_mul 2)).add (integrable_const 1)
  have hvar_sum : Summable fun k : ℕ ↦ p k * ((k : ℝ) - 1) ^ 2 := by
    simpa [p, offspringProb_def, Real.norm_of_nonneg (sq_nonneg _)] using
      summable_real_singleton_mul_of_integrable μ h_int
  have hvar_tsum : (∑' k : ℕ, p k * ((k : ℝ) - 1) ^ 2) = σ2 := by
    have h1 := integral_countable h_int; rw [← offspringVariance_def] at h1
    simpa [σ2, p, offspringProb_def, smul_eq_mul] using h1.symm
  let b1 : ℕ → ℝ := fun r ↦ p (r + 2) * ((r + 1 : ℕ) : ℝ)
  let b2 : ℕ → ℝ := fun r ↦ p (r + 2) * ((r + 1 : ℕ) : ℝ) ^ 2
  have hb1_nn : ∀ r, 0 ≤ b1 r := fun r ↦ mul_nonneg (offspringProb_nonneg μ _) (Nat.cast_nonneg _)
  have hb2_nn : ∀ r, 0 ≤ b2 r := fun r ↦ mul_nonneg (offspringProb_nonneg μ _) (sq_nonneg _)
  obtain ⟨hb1_sum, hb1_tsum⟩ := auxWalk_b1_summable_and_tsum μ
  have hb2_sum : Summable b2 :=
    (hvar_sum.comp_injective (add_left_injective 2)).congr fun r ↦ by
      dsimp [b2, Function.comp_apply]; push_cast; ring
  have hb2_tsum : (∑' r : ℕ, b2 r) = σ2 - p 0 := by
    have s1 := hvar_sum.tsum_eq_zero_add
    have s2 := (hvar_sum.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    rw [hvar_tsum] at s1
    rw [show b2 = fun r ↦ p (r + 2) * (((r + 2 : ℕ) : ℝ) - 1) ^ 2 from
      funext fun r ↦ by dsimp [b2]; push_cast; ring]
    simp only [Function.comp_apply, Nat.cast_zero, zero_sub, neg_sq, Nat.cast_one, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at s1 s2
    linarith
  have ha2_bound : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n * (n : ℝ) ^ 2 ≤ σ2 / p 0 + 1 := by
    intro N; cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (div_nonneg ((tsum_nonneg fun k ↦ mul_nonneg (offspringProb_nonneg μ k)
        (sq_nonneg _)).trans_eq hvar_tsum) hp0.le) zero_le_one
    | succ N =>
      have hw := sum_weighted_coeff_auxWalkStepSeries μ hp0 (fun n ↦ (n : ℝ) ^ 2) N
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_add] at hw
      have hcomm : (∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * a n) =
          ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm] at hw
      have hle1 : ∑ m ∈ Finset.range N, a m *
          ∑ r ∈ Finset.range (N - m), ((m + r + 1 : ℕ) : ℝ) ^ 2 * p (r + 2) ≤
          ∑ m ∈ Finset.range N, a m *
            ((m : ℝ) ^ 2 * (1 - p 0 - p 1) + 2 * (m : ℝ) * p 0 + (σ2 - p 0)) := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn m)
        have hsplit : ∑ r ∈ Finset.range (N - m), ((m + r + 1 : ℕ) : ℝ) ^ 2 * p (r + 2) =
            (m : ℝ) ^ 2 * ∑ r ∈ Finset.range (N - m), p (r + 2) +
              2 * (m : ℝ) * ∑ r ∈ Finset.range (N - m), b1 r +
              ∑ r ∈ Finset.range (N - m), b2 r := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [b1, b2]; push_cast; ring
        rw [hsplit]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((hp_tail_sum.sum_le_tsum _ fun _ _ ↦
            offspringProb_nonneg μ _).trans_eq hp_tail) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left ((hb1_sum.sum_le_tsum _ fun _ _ ↦ hb1_nn _).trans_eq
            hb1_tsum) (by positivity)))
          ((hb2_sum.sum_le_tsum _ fun _ _ ↦ hb2_nn _).trans_eq hb2_tsum)
      have h1 : ∑ m ∈ Finset.range N, a m *
          ((m : ℝ) ^ 2 * (1 - p 0 - p 1) + 2 * (m : ℝ) * p 0 + (σ2 - p 0)) =
          (1 - p 0 - p 1) * (∑ m ∈ Finset.range N, a m * (m : ℝ) ^ 2) +
            2 * p 0 * (∑ m ∈ Finset.range N, a m * (m : ℝ)) +
            (σ2 - p 0) * ∑ m ∈ Finset.range N, a m := by
        calc ∑ m ∈ Finset.range N, a m *
              ((m : ℝ) ^ 2 * (1 - p 0 - p 1) + 2 * (m : ℝ) * p 0 + (σ2 - p 0))
            = ∑ m ∈ Finset.range N, ((1 - p 0 - p 1) * (a m * (m : ℝ) ^ 2) +
                2 * p 0 * (a m * (m : ℝ)) + (σ2 - p 0) * a m) :=
                Finset.sum_congr rfl fun m _ ↦ by ring
          _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hσ_nn : 0 ≤ σ2 - p 0 := hb2_tsum ▸ tsum_nonneg hb2_nn
      have s1 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ a n * (n : ℝ) ^ 2)
          (Finset.range_mono (Nat.le_succ N)) fun n _ _ ↦ mul_nonneg (ha_nn n) (sq_nonneg _))
        hp_tail_nn
      have s2 := mul_le_mul_of_nonneg_left ((ha1_sum.sum_le_tsum (Finset.range N) fun _ _ ↦
        mul_nonneg (ha_nn _) (Nat.cast_nonneg _)).trans_eq ha1_one) (by positivity)
      have s3 := mul_le_mul_of_nonneg_left
        ((ha_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ ha_nn _).trans_eq ha_one) hσ_nn
      have hp0_mul : p 0 * ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ^ 2 ≤ σ2 + p 0 := by linarith
      exact ((le_div_iff₀' hp0).mpr hp0_mul).trans_eq (by dsimp [p]; field_simp [hp0.ne'])
  have ha2_sum : Summable fun k : ℕ ↦ a k * (k : ℝ) ^ 2 :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (ha_nn k) (sq_nonneg _)) ha2_bound
  obtain ⟨hrow_a, hconv_a⟩ := summable_and_tsum_conv_range ha2_sum hp_tail_sum
    (fun k ↦ mul_nonneg (ha_nn k) (sq_nonneg _)) (fun _ ↦ offspringProb_nonneg μ _)
  obtain ⟨hrow_b, hconv_b⟩ := summable_and_tsum_conv_range (ha1_sum.mul_left 2) hb1_sum
    (fun k ↦ mul_nonneg zero_le_two (mul_nonneg (ha_nn k) (Nat.cast_nonneg k))) hb1_nn
  obtain ⟨hrow_c, hconv_c⟩ := summable_and_tsum_conv_range ha_sum hb2_sum ha_nn hb2_nn
  have hstep2 : ∀ n : ℕ, (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2) =
      ((∑ m ∈ Finset.range (n + 1), (a m * (m : ℝ) ^ 2) * p (n - m + 2)) +
        ∑ m ∈ Finset.range (n + 1), (2 * (a m * (m : ℝ))) * b1 (n - m)) +
        ∑ m ∈ Finset.range (n + 1), a m * b2 (n - m) := fun n ↦ by
    calc (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2)
        = ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ m ∈ Finset.range (n + 1), a m * p (n + 2 - m) := by
            rw [← coeff_succ_auxWalkStepSeries μ hp0 n]; ring
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm' := Finset.mem_range.mp hm
          dsimp [b1, b2]
          rw [show n + 2 - m = n - m + 2 by omega, show n + 1 = m + (n - m + 1) by omega]
          push_cast; ring
  have htot2 : (1 - p 1) * ∑' k : ℕ, a k * (k : ℝ) ^ 2 =
      (∑' k : ℕ, a k * (k : ℝ) ^ 2) * (1 - p 0 - p 1) + (σ2 + p 0) := by
    calc (1 - p 1) * ∑' k : ℕ, a k * (k : ℝ) ^ 2
        = ∑' n : ℕ, (1 - p 1) * (a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
            rw [ha2_sum.tsum_eq_zero_add]
            simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, zero_add]
            rw [← tsum_mul_left]
      _ = (∑' k : ℕ, a k * (k : ℝ) ^ 2) * (1 - p 0 - p 1) + (σ2 + p 0) := by
            rw [tsum_congr hstep2, ((hrow_a.hasSum.add hrow_b.hasSum).add hrow_c.hasSum).tsum_eq,
              hconv_a, hconv_b, hconv_c, hp_tail, tsum_mul_left, ha1_one, hb1_tsum, ha_one,
              hb2_tsum]; ring
  have hlin2 : p 0 * ∑' k : ℕ, a k * (k : ℝ) ^ 2 = σ2 + p 0 := by linear_combination htot2
  have hdiv2 : ∑' k : ℕ, a k * (k : ℝ) ^ 2 = (σ2 + p 0) / p 0 :=
    eq_div_of_mul_eq hp0.ne' (by linear_combination hlin2)
  exact ⟨ha2_sum, hdiv2.trans (by dsimp [p, σ2]; field_simp [hp0.ne'])⟩

/-- The auxiliary walk step distribution has unit mean
$\int_{\mathbb{N}} k\,\mathrm{d}\nu(k) = 1$. -/
theorem integral_auxWalkMeasure_eq_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    ∫ k : ℕ, (k : ℝ) ∂auxWalkMeasure μ = 1 := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  obtain ⟨hs, hone⟩ := auxWalk_first_moment μ hp0
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (auxWalkMeasure μ) :=
    integrable_discrete_of_tsum_le _ _ hs fun k ↦ by
      rw [auxWalkMeasure_real_singleton μ hp0 k, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg k)]
  rw [integral_countable hint]; simp_rw [smul_eq_mul, auxWalkMeasure_real_singleton μ hp0]
  exact hone

/-- Finite second moment of `μ` implies finite second moment of `auxWalkMeasure μ`. -/
theorem integrable_sq_auxWalkMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (auxWalkMeasure μ) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  obtain ⟨hs2, _⟩ := auxWalk_second_moment μ hp0 h2
  exact integrable_discrete_of_tsum_le _ _ hs2 fun k ↦ by
    rw [auxWalkMeasure_real_singleton μ hp0 k, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- Variance identity $\mathrm{walkVariance}(\nu_\mu) = \sigma^2 / p_0$. -/
theorem walkVariance_auxWalkMeasure (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    walkVariance (auxWalkMeasure μ) = offspringVariance μ / offspringProb μ 0 := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  obtain ⟨hs1, hone1⟩ := auxWalk_first_moment μ hp0
  obtain ⟨hs2, hone2⟩ := auxWalk_second_moment μ hp0 h2
  obtain ⟨hs0, hone0⟩ := summable_and_tsum_coeff_auxWalkStepSeries μ hp0
  have hint_sq := integrable_sq_auxWalkMeasure μ hp0 h2
  have hint_diff : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) (auxWalkMeasure μ) := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 from
      funext fun k ↦ by ring]
    have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (auxWalkMeasure μ) :=
      (hint_sq.add (integrable_const 1)).mono' .of_discrete (Eventually.of_forall fun k ↦ by
        change |((k : ℝ))| ≤ (k : ℝ) ^ 2 + 1
        rw [abs_of_nonneg (Nat.cast_nonneg k)]; nlinarith [sq_nonneg ((k : ℝ) - 1)])
    exact (hint_sq.sub (hint1.const_mul 2)).add (integrable_const 1)
  rw [walkVariance_def, integral_countable hint_diff]
  simp_rw [smul_eq_mul, auxWalkMeasure_real_singleton μ hp0]
  have hcongr : (fun k : ℕ ↦ PowerSeries.coeff k (auxWalkStepSeries μ) * ((k : ℝ) - 1) ^ 2) =
      fun k ↦ (PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ) ^ 2 -
        2 * (PowerSeries.coeff k (auxWalkStepSeries μ) * (k : ℝ))) +
        PowerSeries.coeff k (auxWalkStepSeries μ) := funext fun k ↦ by ring
  rw [hcongr, ((hs2.sub (hs1.mul_left 2)).tsum_add hs0), hs2.tsum_sub (hs1.mul_left 2),
    tsum_mul_left, hone2, hone1, hone0]; ring

private lemma convolutionPower_auxWalkMeasure_real_singleton (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k n : ℕ) :
    ((auxWalkMeasure μ).convolutionPower k).real {n} =
      PowerSeries.coeff n (auxWalkStepSeries μ ^ k) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  induction k generalizing n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton n), pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.real, Measure.conv_apply_singleton_nat,
      ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ih j,
      auxWalkMeasure_real_singleton μ hp0 (n - j)]

/-- Kemperman/Otter–Dwass identity
$\mathbb{P}(L = \ell) = \frac{1}{\ell} (\nu_\mu^{*\ell})(\{\ell - 1\})$ for all $\ell \ge 1$. -/
theorem leafProb_eq_div_convolutionPower (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leafProb μ ℓ = ((auxWalkMeasure μ).convolutionPower ℓ).real {ℓ - 1} / (ℓ : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [← coeff_leafSeries, leafSeries_eq_lagrangeSeries μ hp0,
    PowerSeries.coeff_succ_lagrangeSeries, map_div₀, map_one, map_add, map_natCast, map_one,
    Nat.succ_sub_one, convolutionPower_auxWalkMeasure_real_singleton μ hp0 (m + 1) m]
  push_cast; ring

private lemma treeVertexTail_le (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ j N : ℕ)
    (hchild_int : ∀ s < ℓ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0)
      (terminalTreeLaw μ)) :
    offspringProb μ (j + 2) •
      (∫ F : Fin (j + 2) → OrderedTree,
        (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
          if (OrderedTree.node (j + 2) F).leafCount = ℓ then
            ((OrderedTree.node (j + 2) F).vertexCount : ℝ) else 0
        else 0) ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
      offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) *
        ∑ s ∈ Finset.range ℓ,
          ∫ T, (if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0)
            ∂terminalTreeLaw μ) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  let H : OrderedTree → ℝ := fun T ↦
    ∑ s ∈ Finset.range ℓ, if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0
  have hH_int : Integrable H (terminalTreeLaw μ) :=
    integrable_finset_sum_discrete _ _ _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)
  have hchild_lt : ∀ F : Fin (j + 2) → OrderedTree,
      (∑ i : Fin (j + 2), (F i).leafCount = ℓ) →
        ∀ i : Fin (j + 2), (F i).leafCount < ℓ := by
    intro F hsum i
    let i' : Fin (j + 2) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : i ≠ i' := by
      by_cases hi0 : (i : ℕ) = 0 <;>
        (intro h; have hv := congrArg Fin.val h; simp [i', hi0] at hv)
    have h2 := Finset.add_le_sum (f := fun r : Fin (j + 2) ↦ (F r).leafCount)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hne
    have hpos := (F i').leafCount_pos; linarith
  have hpt : ∀ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = ℓ then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) else 0
      else 0) ≤ ∑ i : Fin (j + 2), H (F i) := fun F ↦ by
    split_ifs with hVN hL
    · have hsum_L : ∑ i : Fin (j + 2), (F i).leafCount = ℓ := by
        simpa [OrderedTree.leafCount_node] using hL
      rw [OrderedTree.vertexCount_node]
      have hle_sum : (((1 + ∑ i : Fin (j + 2), (F i).vertexCount : ℕ) : ℝ)) ≤
          ∑ i : Fin (j + 2), (((F i).vertexCount : ℝ) + 1) := by
        have hnat : 1 + ∑ i : Fin (j + 2), (F i).vertexCount ≤
            ∑ i : Fin (j + 2), ((F i).vertexCount + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]; omega
        exact_mod_cast hnat
      refine hle_sum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (Finset.single_le_sum (fun s _ ↦ by split_ifs <;> positivity)
        (Finset.mem_range.mpr (hchild_lt F hsum_L i))).trans' (by simp)
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hcoord_int :
      ∀ i : Fin (j + 2), Integrable (fun F : Fin (j + 2) → OrderedTree ↦ H (F i)) Pj2 :=
    fun i ↦ ((measurePreserving_eval (fun _ ↦ terminalTreeLaw μ) i).integrable_comp
      hH_int.aestronglyMeasurable).mpr hH_int
  have hint_le : (∫ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = ℓ then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) else 0
      else 0) ∂Pj2) ≤
      ((j + 2 : ℕ) : ℝ) * ∫ T, H T ∂terminalTreeLaw μ := by
    refine (integral_mono (integrable_of_bounded_discrete Pj2 _ ((N + 1 : ℕ) : ℝ)
      (fun F ↦ by
        split_ifs with hN hL
        · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hN
        · rw [norm_zero]; positivity
        · rw [norm_zero]; positivity))
      (integrable_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i) hpt).trans_eq ?_
    rw [← integral_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i]
    have heach : ∀ i : Fin (j + 2),
        ∫ F : Fin (j + 2) → OrderedTree, H (F i) ∂Pj2 = ∫ T, H T ∂terminalTreeLaw μ := by
      intro i
      let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
      let e : OrderedTree × (Fin (j + 1) → OrderedTree) ≃ (Fin (j + 2) → OrderedTree) :=
        Fin.insertNthEquiv (fun _ : Fin (j + 2) ↦ OrderedTree) i
      have hH_nn : ∀ T, 0 ≤ H T := fun T ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hs1 : Summable fun T : OrderedTree ↦ (terminalTreeLaw μ).real {T} * H T :=
        (summable_real_singleton_mul_of_integrable (terminalTreeLaw μ) hH_int).congr fun T ↦ by
          rw [abs_of_nonneg (hH_nn T)]
      have hs2 : Summable fun G : Fin (j + 1) → OrderedTree ↦ Pj1.real {G} :=
        summable_real_singleton Pj1
      have htsum2 : (∑' G : Fin (j + 1) → OrderedTree, Pj1.real {G}) = 1 := by
        have h1 := integral_countable (integrable_const (μ := Pj1) (1 : ℝ))
        rw [integral_const, probReal_univ, one_smul] at h1
        simpa [smul_eq_mul] using h1.symm
      rw [integral_countable (hcoord_int i), integral_countable hH_int, ← e.tsum_eq]
      have hcongr : (fun p : OrderedTree × (Fin (j + 1) → OrderedTree) ↦
          Pj2.real {e p} • H (e p i)) =
          fun p ↦ ((terminalTreeLaw μ).real {p.1} * H p.1) * Pj1.real {p.2} := by
        ext ⟨T, G⟩
        have hep : e (T, G) = Fin.insertNth i T G := rfl
        have hepi : e (T, G) i = T :=
          Fin.insertNth_apply_same (α := fun _ : Fin (j + 2) ↦ OrderedTree) i T G
        rw [smul_eq_mul, hepi]
        dsimp [Pj2, Pj1]
        rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton, hep,
          Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
        simp_rw [Fin.insertNth_apply_succAbove]
        ring
      rw [hcongr, ← hs1.tsum_mul_tsum hs2 (hs1.mul_of_nonneg hs2
        (fun T ↦ mul_nonneg measureReal_nonneg (hH_nn T)) (fun _ ↦ measureReal_nonneg)),
        htsum2, mul_one]
      simp_rw [smul_eq_mul]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [smul_eq_mul,
    integral_finset_sum_discrete _ _ _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)]
  exact mul_le_mul_of_nonneg_left hint_le (offspringProb_nonneg μ (j + 2))

private lemma integrable_tree_indicator_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ihℓ =>
    let g : OrderedTree → ℝ := fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0
    have hg_nn : ∀ T, 0 ≤ g T := fun T ↦ by dsimp [g]; split_ifs <;> positivity
    let gN : ℕ → OrderedTree → ℝ := fun N T ↦ if T.vertexCount ≤ N then g T else 0
    have hgN_bound : ∀ (N : ℕ) (T : OrderedTree), ‖gN N T‖ ≤ (N : ℝ) := fun N T ↦ by
      dsimp [gN, g]; split_ifs with hN hL
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hN
      · simp [Nat.cast_nonneg]
      · simp [Nat.cast_nonneg]
    have hgN_int : ∀ N, Integrable (gN N) (terminalTreeLaw μ) :=
      fun N ↦ integrable_of_bounded_discrete _ _ _ (hgN_bound N)
    have hchild_int : ∀ s < ℓ,
        Integrable (fun T : OrderedTree ↦
          if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0) (terminalTreeLaw μ) := by
      intro s hs
      have hcongr : (fun T : OrderedTree ↦
          if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0) =
          (fun T : OrderedTree ↦ if T.leafCount = s then (T.vertexCount : ℝ) else 0) +
            ({T : OrderedTree | T.leafCount = s}).indicator fun _ ↦ (1 : ℝ) := by
        ext T; simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp
      rw [hcongr]
      exact (ihℓ s hs).add ((integrable_const (1 : ℝ)).indicator (hs := .of_discrete))
    let B : ℝ := (if ℓ = 1 then offspringProb μ 0 else 0) + offspringProb μ 1 +
      ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) *
        ∑ s ∈ Finset.range ℓ,
          ∫ T, (if T.leafCount = s then (T.vertexCount : ℝ) + 1 else 0) ∂terminalTreeLaw μ)
    have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (by split_ifs <;> simp [offspringProb_nonneg])
      (offspringProb_nonneg μ 1)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (offspringProb_nonneg μ (j + 2)) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun s _ ↦ integral_nonneg fun T ↦ by split_ifs <;> positivity)))
    have hp1 : offspringProb μ 1 < 1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0
    have h1p1 : 0 < 1 - offspringProb μ 1 := sub_pos.mpr hp1
    have hN_le : ∀ N : ℕ, ∫ T, gN N T ∂terminalTreeLaw μ ≤ B / (1 - offspringProb μ 1) := by
      intro N; induction N with
      | zero =>
        have h0 : gN 0 = fun _ ↦ 0 := by
          ext T; dsimp [gN]; have hV := T.vertexCount_pos; split_ifs with hle <;> [linarith; rfl]
        rw [h0, integral_zero]; exact div_nonneg hB_nn h1p1.le
      | succ N ihN =>
        have hbr := integral_terminalTreeLaw_branch μ hp0 (gN (N + 1)) (hgN_int (N + 1))
        have hleaf_le : offspringProb μ 0 • gN (N + 1) OrderedTree.leaf ≤
            if ℓ = 1 then offspringProb μ 0 else 0 := by
          rw [smul_eq_mul]; dsimp [gN, g]; rw [OrderedTree.leafCount_leaf]
          by_cases h1 : ℓ = 1 <;> simp [h1, eq_comm]
        have h0_le : offspringProb μ 1 •
            (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F)
              ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
            offspringProb μ 1 * (∫ T, gN N T ∂terminalTreeLaw μ) + offspringProb μ 1 := by
          let P1 := Measure.pi fun _ : Fin 1 ↦ terminalTreeLaw μ
          let e1 : OrderedTree ≃ (Fin 1 → OrderedTree) :=
            (Equiv.funUnique (Fin 1) OrderedTree).symm
          have hcomp1 : (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F) ∂P1) =
              ∫ T : OrderedTree, gN (N + 1) (OrderedTree.node 1 (e1 T)) ∂terminalTreeLaw μ := by
            rw [integral_countable (integrable_of_bounded_discrete P1 _ ((N + 1 : ℕ) : ℝ)
                (fun F ↦ hgN_bound (N + 1) _)),
              integral_countable (integrable_of_bounded_discrete _ _ ((N + 1 : ℕ) : ℝ)
                (fun T ↦ hgN_bound (N + 1) _)), ← e1.tsum_eq]
            refine tsum_congr fun T ↦ ?_; congr 1
            dsimp [P1]; rw [pi_terminalTreeLaw_real_singleton, Fin.prod_univ_one]; simp [e1]
          rw [smul_eq_mul, hcomp1]
          have hpt : ∀ T : OrderedTree,
              gN (N + 1) (OrderedTree.node 1 (e1 T)) ≤ gN N T + 1 := fun T ↦ by
            have hV : (OrderedTree.node 1 (e1 T)).vertexCount = 1 + T.vertexCount := by
              rw [OrderedTree.vertexCount_node]; simp [e1]
            have hL : (OrderedTree.node 1 (e1 T)).leafCount = T.leafCount := by
              rw [OrderedTree.leafCount_node]; simp [e1]
            dsimp [gN, g]; rw [hV, hL]
            by_cases hVN : T.vertexCount ≤ N
            · rw [ite_eq_left (by omega : 1 + T.vertexCount ≤ N + 1), ite_eq_left hVN]
              split_ifs <;> [push_cast; skip] <;> linarith
            · rw [ite_eq_right (by omega : ¬ (1 + T.vertexCount ≤ N + 1)), ite_eq_right hVN]
              linarith
          have hmono_int := integral_mono
            (integrable_of_bounded_discrete _ _ ((N + 1 : ℕ) : ℝ) fun T ↦ hgN_bound (N + 1) _)
            ((hgN_int N).add (integrable_const (1 : ℝ))) hpt
          change ∫ T, gN (N + 1) (OrderedTree.node 1 (e1 T)) ∂terminalTreeLaw μ ≤
            ∫ T, (gN N T + 1) ∂terminalTreeLaw μ at hmono_int
          rw [integral_add (hgN_int N) (integrable_const (1 : ℝ)), integral_const,
            probReal_univ, one_smul] at hmono_int
          have hmul := mul_le_mul_of_nonneg_left hmono_int (offspringProb_nonneg μ 1); linarith
        have htail_zero : ∀ j : ℕ, ℓ ≤ j →
            offspringProb μ (j + 2) •
              (∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = 0 := by
          intro j hj
          have h0 : ∀ F : Fin (j + 2) → OrderedTree,
              gN (N + 1) (OrderedTree.node (j + 2) F) = 0 := fun F ↦ by
            have hL : (OrderedTree.node (j + 2) F).leafCount ≠ ℓ := by
              rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _)]
              have hge : j + 2 ≤ ∑ i : Fin (j + 2), (F i).leafCount :=
                (calc j + 2 = ∑ _i : Fin (j + 2), 1 := by simp).trans_le
                  (Finset.sum_le_sum fun i _ ↦ (F i).leafCount_pos)
              omega
            dsimp [gN, g]; simp [hL]
          simp_rw [h0]; simp
        have hsumm : Summable fun j : ℕ ↦ offspringProb μ (j + 1) •
            ∫ F : Fin (j + 1) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 1) F)
              ∂Measure.pi fun _ ↦ terminalTreeLaw μ := by
          refine (((hasSum_offspringProb μ).summable.comp_injective
            (add_left_injective 1)).mul_right ((N + 1 : ℕ) : ℝ)).of_nonneg_of_le
            (fun j ↦ smul_nonneg (offspringProb_nonneg μ (j + 1))
              (integral_nonneg fun F ↦ by dsimp [gN, g]; split_ifs <;> positivity)) fun j ↦ ?_
          rw [Function.comp_apply, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (offspringProb_nonneg μ (j + 1))
          refine (integral_mono (integrable_of_bounded_discrete _ _ ((N + 1 : ℕ) : ℝ)
            fun F ↦ hgN_bound (N + 1) _) (integrable_const _) fun F ↦ ?_).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
          exact (le_abs_self _).trans (hgN_bound (N + 1) _)
        rw [hbr, hsumm.tsum_eq_zero_add,
          tsum_eq_sum (s := Finset.range ℓ) fun j hj ↦ htail_zero j (by
            rw [Finset.mem_range, not_lt] at hj; exact hj)]
        have hsum_le := Finset.sum_le_sum (s := Finset.range ℓ) fun j _ ↦
          treeVertexTail_le μ ℓ j N hchild_int
        have hmul_ih := mul_le_mul_of_nonneg_left ihN (offspringProb_nonneg μ 1)
        have hbd_eq : offspringProb μ 1 * (B / (1 - offspringProb μ 1)) + B =
            B / (1 - offspringProb μ 1) := by field_simp [h1p1.ne']; ring
        refine le_trans ?_ hbd_eq.le
        simp only [smul_eq_mul] at hleaf_le h0_le hsum_le
        change (∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) *
          ∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
            ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤ _ at hsum_le
        dsimp [B]; linarith
    have hmono : Monotone fun N : ℕ ↦ fun T : OrderedTree ↦ ENNReal.ofReal (gN N T) := by
      intro a b hab T; refine ENNReal.ofReal_le_ofReal ?_; dsimp [gN]
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (ha.trans hab) hb
      · exact hg_nn T
      · exact le_rfl
    have hsup_eq : ∀ T : OrderedTree,
        (⨆ N : ℕ, ENNReal.ofReal (gN N T)) = ENNReal.ofReal (g T) := fun T ↦
      le_antisymm
        (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by dsimp [gN]; split_ifs <;> simp [hg_nn T]))
        (le_iSup_of_le T.vertexCount (by dsimp [gN]; simp))
    refine ⟨.of_discrete, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)]
    simp_rw [← hsup_eq]; rw [lintegral_iSup (fun _ ↦ .of_discrete) hmono]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := B / (1 - offspringProb μ 1)))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int N) (ae_of_all _ fun T ↦ by
      dsimp [gN]; split_ifs <;> simp [hg_nn T])]
    exact ENNReal.ofReal_le_ofReal (hN_le N)

private lemma jointSubtreeLeafExp_eq_inv_mul (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {t ℓ : ℕ} (htl : t ≤ ℓ) :
    jointSubtreeLeafExp μ ℓ t =
      (offspringProb μ 0)⁻¹ *
        (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) := by
  let D : PowerSeries ℝ := PowerSeries.derivative (leafSeries μ)
  let R : PowerSeries ℝ := 1 - PowerSeries.C (offspringProb μ 0) * D⁻¹
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hleaf1 : (1 - offspringProb μ 1) * leafProb μ 1 = offspringProb μ 0 := by
    have hbr1 := leafProb_branch_eq μ hp0 1
    simp only [↓reduceIte] at hbr1
    rw [tsum_eq_single 0] at hbr1
    · simp only [zero_add, pow_one, coeff_leafSeries] at hbr1; linear_combination hbr1
    · intro j hj; rw [coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega), mul_zero]
  have hD0 : PowerSeries.coeff 0 D = leafProb μ 1 := by
    dsimp [D]; rw [PowerSeries.coeff_derivative, coeff_leafSeries]; simp
  have hD_unit : IsUnit (PowerSeries.constantCoeff D) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hp0.ne' (by rw [h0, mul_zero] at hleaf1; exact hleaf1.symm)
  have hR0 : PowerSeries.coeff 0 R = offspringProb μ 1 := by
    have hinv0 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel D hD_unit.ne_zero)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_one, hD0] at hinv0
    simp only [↓reduceIte] at hinv0
    dsimp [R]; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp only [↓reduceIte]
    have hmul0 : offspringProb μ 0 * PowerSeries.coeff 0 D⁻¹ = 1 - offspringProb μ 1 := by
      calc offspringProb μ 0 * PowerSeries.coeff 0 D⁻¹
          = (1 - offspringProb μ 1) * (leafProb μ 1 * PowerSeries.coeff 0 D⁻¹) := by
              rw [← hleaf1]; ring
        _ = 1 - offspringProb μ 1 := by rw [hinv0, mul_one]
    linarith
  let J : PowerSeries ℝ := PowerSeries.mk fun n ↦ jointSubtreeLeafExp μ n t
  have hJ_eq : J = PowerSeries.C (leafProb μ t) * PowerSeries.X ^ t + J * R := by
    ext n; rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic n (fun a b ↦ PowerSeries.coeff a J * PowerSeries.coeff b R)]
    rcases lt_trichotomy n t with hlt | heq | hgt
    · rw [jointSubtreeLeafExp_eq_zero_of_lt μ hlt, ite_eq_right hlt.ne, zero_add]
      symm; refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_Iic] at hm
      dsimp [J]; rw [PowerSeries.coeff_mk, jointSubtreeLeafExp_eq_zero_of_lt μ (by omega), zero_mul]
    · subst heq
      rw [jointSubtreeLeafExp_self μ hp0 n, ite_eq_left rfl, Finset.Iic_eq_Icc,
        Finset.sum_eq_single n]
      · dsimp [J]; rw [PowerSeries.coeff_mk, Nat.sub_self, hR0, jointSubtreeLeafExp_self μ hp0 n]
        field_simp [hp1]; ring
      · intro m hm hne; rw [Finset.mem_Icc] at hm; dsimp [J]
        rw [PowerSeries.coeff_mk, jointSubtreeLeafExp_eq_zero_of_lt μ (lt_of_le_of_ne hm.2 hne),
          zero_mul]
      · intro hnot; simp at hnot
    · rw [jointSubtreeLeafExp_eq_sum μ hp0 hgt, ite_eq_right hgt.ne', zero_add]
      dsimp [J, R]; simp_rw [PowerSeries.coeff_mk]
      refine Finset.sum_subset Finset.Icc_subset_Iic_self fun m hm hnot ↦ ?_
      rw [Finset.mem_Iic] at hm; rw [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt_m | hgt_m
      · rw [jointSubtreeLeafExp_eq_zero_of_lt μ hlt_m, zero_mul]
      · exact (not_lt_of_ge hm (not_le.mp hgt_m)).elim
  have hJ_prod : J * (PowerSeries.C (offspringProb μ 0) * D⁻¹) =
      PowerSeries.C (leafProb μ t) * PowerSeries.X ^ t := by
    dsimp [R] at hJ_eq; rw [mul_sub, mul_one] at hJ_eq; linear_combination hJ_eq
  have hJ_sol : J = PowerSeries.C ((offspringProb μ 0)⁻¹ * leafProb μ t) *
      (PowerSeries.X ^ t * D) := by
    calc J = (J * (PowerSeries.C (offspringProb μ 0) * D⁻¹)) *
            (D * PowerSeries.C (offspringProb μ 0)⁻¹) := by
          rw [mul_assoc J, mul_assoc (PowerSeries.C (offspringProb μ 0)), ← mul_assoc D⁻¹,
            PowerSeries.inv_mul_cancel _ hD_unit.ne_zero, one_mul, ← map_mul,
            mul_inv_cancel₀ hp0.ne', map_one, mul_one]
      _ = PowerSeries.C ((offspringProb μ 0)⁻¹ * leafProb μ t) * (PowerSeries.X ^ t * D) := by
          rw [hJ_prod, map_mul]; ring
  have hcoeff := congrArg (PowerSeries.coeff ℓ) hJ_sol
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left htl] at hcoeff
  dsimp [D] at hcoeff; rw [PowerSeries.coeff_derivative, coeff_leafSeries] at hcoeff
  rw [hcoeff]; push_cast; ring

/-- First vertex-count moment identity `\eqref{8}`:
$\mathbb{E}[V \mathbf{1}_{\{L = \ell\}}] = [X^\ell](f(X) f'(X)) / p_0$. -/
theorem eq_8_first (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    ∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ =
      PowerSeries.coeff ℓ (leafSeries μ * PowerSeries.derivative (leafSeries μ)) /
        offspringProb μ 0 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hempty : {T : OrderedTree | T.leafCount = 0} = ∅ := by
      ext T; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      exact Nat.ne_of_gt T.leafCount_pos
    rw [hempty, setIntegral_empty, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_leafSeries, leafProb_zero, zero_mul, zero_div]
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
    have hae : Set.EqOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
        (fun T ↦ ∑ t ∈ Finset.Icc 1 ℓ, (T.subtreeLeafCount t : ℝ))
        {T : OrderedTree | T.leafCount = ℓ} := fun T (hT : T.leafCount = ℓ) ↦ by
      dsimp only; rw [← Nat.cast_sum, ← hT, T.sum_subtreeLeafCount_eq_vertexCount]
    rw [setIntegral_congr_fun .of_discrete hae]
    have hint_t : ∀ t ∈ Finset.Icc 1 ℓ,
        IntegrableOn (fun T : OrderedTree ↦ (T.subtreeLeafCount t : ℝ))
          {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := fun t _ ↦ by
      have hind : ({T : OrderedTree | T.leafCount = ℓ}).indicator
          (fun T : OrderedTree ↦ (T.subtreeLeafCount t : ℝ)) =
          fun T ↦ if T.leafCount = ℓ then (T.subtreeLeafCount t : ℝ) else 0 := by
        ext T; simp [Set.indicator]
      rw [← integrable_indicator_iff .of_discrete, hind]
      exact (integrable_tree_indicator_one μ hp0 ℓ).mono' .of_discrete
        (Eventually.of_forall fun T ↦ by
          split_ifs with hT
          · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast Finset.card_filter_le _ _
          · simp)
    rw [← integral_finset_sum_discrete _ _ _ hint_t]
    simp_rw [← jointSubtreeLeafExp_def]
    have hsum_Icc : ∑ t ∈ Finset.Icc 1 ℓ, jointSubtreeLeafExp μ ℓ t =
        (offspringProb μ 0)⁻¹ * ∑ t ∈ Finset.Iic ℓ,
          leafProb μ t * PowerSeries.coeff (ℓ - t) (PowerSeries.derivative (leafSeries μ)) := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun t ↦ jointSubtreeLeafExp μ ℓ t) (by omega : 1 ≤ ℓ + 1)
      have hrange_eq : Finset.range (ℓ + 1) = Finset.Iic ℓ := by ext x; simp
      have hico_eq : Finset.Ico 1 (ℓ + 1) = Finset.Icc 1 ℓ := by ext x; simp
      rw [hrange_eq, hico_eq, Finset.range_one, Finset.sum_singleton,
        jointSubtreeLeafExp_eq_inv_mul μ hp0 (Nat.zero_le ℓ), leafProb_zero, mul_zero,
        mul_zero, zero_add] at hsplit
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [jointSubtreeLeafExp_eq_inv_mul μ hp0 (Finset.mem_Icc.mp ht).2,
        PowerSeries.coeff_derivative, coeff_leafSeries]; push_cast; ring
    rw [hsum_Icc, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic ℓ (fun a b ↦
        PowerSeries.coeff a (leafSeries μ) *
          PowerSeries.coeff b (PowerSeries.derivative (leafSeries μ))),
      div_eq_inv_mul]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [coeff_leafSeries]

/-- Exact convolution-power formula for $\mathbb{E}[V \mathbf{1}_{\{L = \ell\}}]$ (`\ell ≥ 1`). -/
theorem exp_vertexCount_inter_leafCount_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ =
      ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} / offspringProb μ 0 := by
  rw [eq_8_first μ hp0 ℓ]; congr 1
  have hderiv2 : PowerSeries.derivative (leafSeries μ ^ 2) =
      2 * (leafSeries μ * PowerSeries.derivative (leafSeries μ)) := by
    rw [PowerSeries.derivative_pow]; push_cast; ring
  have hcoeff2 := congrArg (PowerSeries.coeff ℓ) hderiv2
  rw [PowerSeries.coeff_derivative, two_mul, map_add, ← two_mul] at hcoeff2
  have hsub : ℓ + 1 - 2 = ℓ - 1 := by omega
  conv_lhs at hcoeff2 =>
    rw [leafSeries_eq_lagrangeSeries μ hp0,
      PowerSeries.coeff_succ_lagrangeSeries_pow _ _ (by norm_num : 1 ≤ 2) (by omega : 2 ≤ ℓ + 1),
      map_div₀, map_natCast, map_add, map_natCast, map_one, hsub,
      ← convolutionPower_auxWalkMeasure_real_singleton μ hp0 (ℓ + 1) (ℓ - 1)]
  push_cast at hcoeff2
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity : ((ℓ : ℝ) + 1) ≠ 0)] at hcoeff2
  linarith

/-- Integrability of `T ↦ (T.vertexCount : ℝ)` on `{T : OrderedTree | T.leafCount = ℓ}`. -/
theorem integrableOn_vertexCount_leafCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
  have hind : ({T : OrderedTree | T.leafCount = ℓ}).indicator
      (fun T : OrderedTree ↦ (T.vertexCount : ℝ)) =
      fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0 := by
    ext T; simp [Set.indicator]
  rw [← integrable_indicator_iff .of_discrete, hind]
  exact integrable_tree_indicator_one μ hp0 ℓ

end Papers.arxiv_2305_03690
