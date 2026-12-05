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

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2305_03690.LagrangeWalkBridge

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Second Vertex-Count Moment Identity and Convolution-Power Formula

Formalizes the exact second factorial moment identity (`\eqref{8}` part 2) for total vertex count
and its auxiliary-walk convolution-power representation in Boris Pittel, "Counting subtrees of the
branching process tree by the number of leaves" (`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.eq_8_second`
- `Papers.arxiv_2305_03690.exp_vertexCount_mul_sub_one_inter_leafCount_eq`

## Source correspondence

- `main.tex` Section 4 (`\eqref{8}`, lines 275–276, and line 314).

## Formalization notes

None in the declarations of this module (see `Counterexamples.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat PowerSeries.WithPiTopology Topology

/-! ### Shared Discrete-Measure & Power-Series Helpers -/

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

private lemma measureReal_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (S : Set α)
    [DecidablePred (· ∈ S)] :
    P.real S = ∑' x : α, if x ∈ S then P.real {x} else 0 := by
  have h1 := integral_countable ((integrable_const (μ := P) (1 : ℝ)).indicator
    (hs := .of_discrete) (s := S))
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma setIntegral_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (S : Set α) [DecidablePred (· ∈ S)]
    (f : α → ℝ) (hf : Integrable (fun x ↦ if x ∈ S then f x else 0) P) :
    ∫ x in S, f x ∂P = ∑' x : α, if x ∈ S then P.real {x} * f x else 0 := by
  have hind : S.indicator f = fun x ↦ if x ∈ S then f x else 0 := by ext x; simp [Set.indicator]
  have h1 := integral_countable (hind ▸ hf); rw [integral_indicator .of_discrete] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] :
    Summable fun x : α ↦ P.real {x} := by
  have h1 : (∑' x : α, P {x}) ≠ ⊤ := by
    rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton]; exact measure_ne_top P _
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

private lemma sum_antidiagonal_eq_Iic (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 = ∑ m ∈ Finset.Iic n, f m (n - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show Finset.range (n + 1) = Finset.Iic n by ext x; simp]

private lemma tsum_prod_ite_eq {α β : Type*} (f : α → ℕ) (g : β → ℕ) {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hw₁ : Summable w₁) (hw₂ : Summable w₂) (hw₁_nn : ∀ a, 0 ≤ w₁ a) (hw₂_nn : ∀ b, 0 ≤ w₂ b)
    (ℓ : ℕ) :
    (∑' p : α × β, if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ, (∑' a : α, if f a = m then w₁ a else 0) *
        (∑' b : β, if g b = ℓ - m then w₂ b else 0) := by
  have hterm : ∀ p : α × β, (if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ,
        (if f p.1 = m then w₁ p.1 else 0) * (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun p ↦ by
    by_cases htot : f p.1 + g p.2 = ℓ
    · rw [ite_eq_left htot, Finset.sum_eq_single (f p.1)]
      · simp [show g p.2 = ℓ - f p.1 by omega]
      · intro m _ hne; simp [hne.symm]
      · intro hnot; rw [Finset.mem_Iic] at hnot; omega
    · rw [ite_eq_right htot]; symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Iic] at hm; by_cases hm' : f p.1 = m
      · simp [hm', show g p.2 ≠ ℓ - m by omega]
      · simp [hm']
  have hs1 : ∀ m, Summable fun a : α ↦ if f a = m then w₁ a else 0 := fun m ↦
    hw₁.of_nonneg_of_le (fun a ↦ by split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact hw₁_nn a])
  have hs2 : ∀ m, Summable fun b : β ↦ if g b = ℓ - m then w₂ b else 0 := fun m ↦
    hw₂.of_nonneg_of_le (fun b ↦ by split_ifs <;> [exact hw₂_nn b; exact le_rfl])
      (fun b ↦ by split_ifs <;> [exact le_rfl; exact hw₂_nn b])
  have hprod : ∀ m, Summable fun p : α × β ↦
      (if f p.1 = m then w₁ p.1 else 0) * (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun m ↦
    (hs1 m).mul_of_nonneg (hs2 m) (fun a ↦ by dsimp; split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun b ↦ by dsimp; split_ifs <;> [exact hw₂_nn b; exact le_rfl])
  simp_rw [hterm]; rw [Summable.tsum_finsetSum fun m _ ↦ hprod m]
  exact Finset.sum_congr rfl fun m _ ↦ ((hs1 m).tsum_mul_tsum (hs2 m) (hprod m)).symm

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma integrable_branch_node (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (j : ℕ) (hpj : 0 < offspringProb μ (j + 1))
    {Φ : OrderedTree → ℝ} (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F))
      (Measure.pi fun _ ↦ terminalTreeLaw μ) := by
  have hinj : Function.Injective (fun F : Fin (j + 1) → OrderedTree ↦
      OrderedTree.node (j + 1) F) := fun F₁ F₂ heq ↦ funext fun i ↦ by
    have hsub := congrArg (fun T : OrderedTree ↦ T.subtreeAt [(i : ℕ)]) heq
    rwa [OrderedTree.subtreeAt_node_singleton, OrderedTree.subtreeAt_node_singleton] at hsub
  have hs := ((summable_real_singleton_mul_of_integrable (terminalTreeLaw μ) hΦ).comp_injective
    hinj).mul_left (offspringProb μ (j + 1))⁻¹
  refine integrable_discrete_of_tsum_le _ _ hs fun F ↦ le_of_eq ?_; dsimp [Function.comp_def]
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0, OrderedTree.vertices_node,
    ProbabilityTheory.gwTreeWeight_treeBranch μ fun i ↦ (F i).isTree, offspringProb_def,
    pi_terminalTreeLaw_real_singleton]
  simp_rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0]
  rw [← mul_assoc (μ.real {j + 1})⁻¹, ← mul_assoc (μ.real {j + 1})⁻¹,
    inv_mul_cancel₀ (by simpa [offspringProb_def] using hpj.ne'), one_mul]

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ}
    (hf0 : PowerSeries.constantCoeff f = 0) {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (f ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab; by_cases ha : ab.1 < d
    · rw [ih ha, zero_mul]
    · rw [show ab.2 = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]

private lemma summable_C_mul_leafSeries_pow_nat (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * leafSeries μ ^ j := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega),
    mul_zero]

private lemma hasSum_mul_tsum_C_mul_leafSeries_pow (μ : Measure ℕ) (S : PowerSeries ℝ)
    (c : ℕ → ℝ) (n : ℕ) :
    HasSum (fun j : ℕ ↦ c j * PowerSeries.coeff n (S * leafSeries μ ^ j))
      (PowerSeries.coeff n (S * ∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j)) := by
  have hs := ((summable_C_mul_leafSeries_pow_nat μ c).hasSum.mul_left S).map
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)
  exact hs.congr_fun fun j ↦ by
    dsimp only [Function.comp_def]; rw [mul_left_comm S, PowerSeries.coeff_C_mul]

private lemma coeff_derivative_tsum {ι : Type*} (f : ι → PowerSeries ℝ) (hf : Summable f)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (∑' i : ι, f i)) =
      ∑' i : ι, PowerSeries.coeff n (PowerSeries.derivative (f i)) := by
  have h1 := (hf.hasSum.map (PowerSeries.coeff (n + 1))
    (PowerSeries.WithPiTopology.continuous_coeff ℝ (n + 1))).tsum_eq
  rw [PowerSeries.coeff_derivative, ← h1, ← tsum_mul_right]
  exact tsum_congr fun i ↦ by rw [Function.comp_apply, PowerSeries.coeff_derivative]

private lemma coeff_one_sub_tsum_C_mul_X_pow (c : ℕ → ℝ) (d : ℕ) :
    PowerSeries.coeff d (1 - ∑' j : ℕ, PowerSeries.C (c j) * PowerSeries.X ^ j) =
      (if d = 0 then 1 else 0) - c d := by
  have hs : Summable fun j : ℕ ↦ PowerSeries.C (c j) * PowerSeries.X ^ j := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro m
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have h1 := (hs.hasSum.map (PowerSeries.coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff ℝ d)).tsum_eq
  rw [map_sub, PowerSeries.coeff_one, ← h1, tsum_eq_single d] <;> simp +contextual [eq_comm]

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
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_one_sub_tsum_C_mul_X_pow]; simp [hp1]
  rw [auxWalkStepSeries_def, mul_assoc, PowerSeries.inv_mul_cancel U hU_unit.ne_zero, mul_one]

private lemma coeff_auxWalkStepSeries_nonneg (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (auxWalkStepSeries μ) := by
  have hp1 : 0 < 1 - offspringProb μ 1 := by
    have h1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) (auxWalkStepSeries_mul_denom μ hp0)
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        coeff_one_sub_tsum_C_mul_X_pow, PowerSeries.coeff_C] at h0
      simp only [ite_true] at h0
      rw [eq_div_of_mul_eq hp1.ne' h0]; exact div_nonneg hp0.le hp1.le
    | succ n =>
      have hn := congrArg (PowerSeries.coeff (n + 1)) (auxWalkStepSeries_mul_denom μ hp0)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)] at hn
      simp_rw [coeff_one_sub_tsum_C_mul_X_pow] at hn; simp only [Nat.sub_self, ite_true] at hn
      have hrest : ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (auxWalkStepSeries μ) *
          ((if n + 1 - m = 0 then (1 : ℝ) else 0) - offspringProb μ (n + 1 - m + 1)) =
          -∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (auxWalkStepSeries μ) *
            offspringProb μ (n + 2 - m) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have := Finset.mem_range.mp hm
        simp [show n + 1 - m ≠ 0 by omega, show n + 1 - m + 1 = n + 2 - m by omega]
      rw [hrest] at hn
      exact nonneg_of_mul_nonneg_right ((show (1 - offspringProb μ 1) *
          PowerSeries.coeff (n + 1) (auxWalkStepSeries μ) = ∑ m ∈ Finset.range (n + 1),
            PowerSeries.coeff m (auxWalkStepSeries μ) * offspringProb μ (n + 2 - m) by
          linear_combination hn) ▸ Finset.sum_nonneg fun m hm ↦ mul_nonneg
        (ih m (Finset.mem_range.mp hm)) (offspringProb_nonneg μ _)) hp1

private lemma convolutionPower_auxWalkMeasure_real_singleton (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (k n : ℕ) :
    ((auxWalkMeasure μ).convolutionPower k).real {n} =
      PowerSeries.coeff n (auxWalkStepSeries μ ^ k) := by
  have hprob := isProbabilityMeasure_auxWalkMeasure μ hp0
  have hsing : ∀ m, (auxWalkMeasure μ).real {m} = PowerSeries.coeff m (auxWalkStepSeries μ) :=
    fun m ↦ by
      rw [auxWalkMeasure_def, Measure.real, Measure.sum_apply _ (measurableSet_singleton m),
        tsum_eq_single m]
      · simp [ENNReal.toReal_ofReal (coeff_auxWalkStepSeries_nonneg μ hp0 m)]
      · intro j hj; simp [hj]
  induction k generalizing n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton n), pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.real, Measure.conv_apply_singleton_nat,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ih j, hsing (n - j)]

private lemma pi_terminalTreeLaw_real_sum_leafCount_eq (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (k ℓ : ℕ) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real
      {F : Fin k → OrderedTree | ∑ i : Fin k, (F i).leafCount = ℓ} =
      PowerSeries.coeff ℓ (leafSeries μ ^ k) := by
  classical
  induction k generalizing ℓ with
  | zero =>
    have hset : ({F : Fin 0 → OrderedTree | ∑ i : Fin 0, (F i).leafCount = ℓ} :
        Set (Fin 0 → OrderedTree)) = if ℓ = 0 then Set.univ else ∅ := by
      ext F; split_ifs with h0 <;> simp [h0, eq_comm]
    rw [hset, pow_zero]; split_ifs with h0
    · subst h0; simp [probReal_univ]
    · simp [h0]
  | succ k ih =>
    let Pk1 := Measure.pi fun _ : Fin (k + 1) ↦ terminalTreeLaw μ
    let Pk := Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ
    let e : (Fin k → OrderedTree) × OrderedTree ≃ (Fin (k + 1) → OrderedTree) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (k + 1) ↦ OrderedTree)
    rw [measureReal_eq_tsum_ite Pk1, ← e.tsum_eq]
    have hcongr : (fun p : (Fin k → OrderedTree) × OrderedTree ↦
        if e p ∈ {F : Fin (k + 1) → OrderedTree | ∑ i : Fin (k + 1), (F i).leafCount = ℓ} then
          Pk1.real {e p} else 0) =
        fun p ↦ if (∑ i : Fin k, (p.1 i).leafCount) + p.2.leafCount = ℓ then
          Pk.real {p.1} * (terminalTreeLaw μ).real {p.2} else 0 := funext fun ⟨F, T⟩ ↦ by
      have he_snoc : e (F, T) = @Fin.snoc k (fun _ ↦ OrderedTree) F T := rfl
      have hsum_eq : (∑ i : Fin (k + 1), (e (F, T) i).leafCount) =
          (∑ i : Fin k, (F i).leafCount) + T.leafCount := by
        rw [he_snoc, Fin.sum_univ_castSucc]; simp
      have hprob : Pk1.real {e (F, T)} = Pk.real {F} * (terminalTreeLaw μ).real {T} := by
        dsimp [Pk1, Pk]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton,
          he_snoc, Fin.prod_univ_castSucc]; simp
      simp only [Set.mem_ofPred, hsum_eq, hprob]
    rw [hcongr, tsum_prod_ite_eq (fun F : Fin k → OrderedTree ↦ ∑ i, (F i).leafCount)
      OrderedTree.leafCount (summable_real_singleton Pk)
      (summable_real_singleton (terminalTreeLaw μ)) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg) ℓ, pow_succ, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic ℓ fun a b ↦
        PowerSeries.coeff a (leafSeries μ ^ k) * PowerSeries.coeff b (leafSeries μ)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := measureReal_eq_tsum_ite Pk {a : Fin k → OrderedTree | ∑ i, (a i).leafCount = m}
    have h2 := measureReal_eq_tsum_ite (terminalTreeLaw μ) {b : OrderedTree | b.leafCount = ℓ - m}
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [← h1, ← h2, ih m, ← leafProb_def, coeff_leafSeries]

private lemma integrable_tree_indicator_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ) := by
  let S : Set OrderedTree := {T : OrderedTree | T.leafCount = ℓ}
  have hind : S.indicator (fun T : OrderedTree ↦ (T.vertexCount : ℝ)) =
      fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0 := by
    ext T; simp [S, Set.indicator]
  rw [← hind, integrable_indicator_iff .of_discrete]
  by_cases hpℓ : leafProb μ ℓ = 0
  · have hnull : (terminalTreeLaw μ) S = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _), ← leafProb_def]; exact hpℓ
    change Integrable (fun T : OrderedTree ↦ (T.vertexCount : ℝ)) ((terminalTreeLaw μ).restrict S)
    rw [Measure.restrict_eq_zero.mpr hnull]; exact integrable_zero_measure
  · have hpℓ_pos : 0 < leafProb μ ℓ := lt_of_le_of_ne (leafProb_nonneg μ ℓ) (Ne.symm hpℓ)
    have hℓ1 : 1 ≤ ℓ := by
      by_contra! h0; obtain rfl : ℓ = 0 := by omega
      rw [leafProb_zero] at hpℓ_pos; exact lt_irrefl _ hpℓ_pos
    let ν := auxWalkMeasure μ
    have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_auxWalkMeasure μ hp0
    have hprev : 0 < (ν.convolutionPower ℓ).real {ℓ - 1} :=
      (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (ℓ : ℝ))).mp
        ((leafProb_eq_div_convolutionPower μ hp0 hℓ1) ▸ hpℓ_pos)
    have hsum_ge : (ν.convolutionPower ℓ).real {ℓ - 1} * ν.real {0} ≤
        (ν.convolutionPower (ℓ + 1)).real {ℓ - 1} := by
      conv_rhs => rw [Measure.convolutionPower_succ, Measure.real, Measure.conv_apply_singleton_nat,
        ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_self (ℓ - 1)))).trans_eq'
        (by rw [Nat.sub_self, ENNReal.toReal_mul]; rfl)
    have hint_pos : 0 < ∫ T in S, (T.vertexCount : ℝ) ∂terminalTreeLaw μ := by
      dsimp only [S]; rw [exp_vertexCount_inter_leafCount_eq μ hp0 hℓ1]
      exact div_pos (lt_of_lt_of_le (mul_pos hprev (auxWalkMeasure_real_zero_pos μ hp0)) hsum_ge)
        hp0
    by_contra hnot
    change ¬ Integrable (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
      ((terminalTreeLaw μ).restrict S) at hnot
    exact hint_pos.ne' (integral_undef hnot)

private noncomputable def vertexSqTrunc (ℓ N : ℕ) (T : OrderedTree) : ℝ :=
  if T.vertexCount ≤ N then if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ 2 else 0 else 0

private lemma vertexSqTrunc_nonneg (ℓ N : ℕ) (T : OrderedTree) : 0 ≤ vertexSqTrunc ℓ N T := by
  dsimp [vertexSqTrunc]; split_ifs <;> positivity

private lemma vertexSqTrunc_bd (ℓ N : ℕ) (T : OrderedTree) :
    ‖vertexSqTrunc ℓ N T‖ ≤ (N : ℝ) ^ 2 := by
  dsimp [vertexSqTrunc]; split_ifs with hN
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) 2
  · simp
  · simp

private lemma treeVertexSqTail_le (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ j N : ℕ)
    (hchild_int : ∀ s < ℓ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0)
      (terminalTreeLaw μ)) :
    offspringProb μ (j + 2) •
        (∫ F : Fin (j + 2) → OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 2) F)
          ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
      offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2 * ∑ s ∈ Finset.range ℓ,
        ∫ T, (if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0)
          ∂terminalTreeLaw μ) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  let H : OrderedTree → ℝ := fun T ↦
    ∑ s ∈ Finset.range ℓ, if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0
  have hH_int : Integrable H (terminalTreeLaw μ) :=
    integrable_finsetSum _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)
  have hpt : ∀ F : Fin (j + 2) → OrderedTree,
      vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 2) F) ≤
        ((j + 2 : ℕ) : ℝ) * ∑ i : Fin (j + 2), H (F i) := fun F ↦ by
    dsimp [vertexSqTrunc]; split_ifs with hVN hL
    · have hsum_L : ∑ i : Fin (j + 2), (F i).leafCount = ℓ := by
        simpa [OrderedTree.leafCount_node] using hL
      have hle1 : ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ≤
          ∑ i : Fin (j + 2), ((F i).vertexCount + 1 : ℝ) := by
        rw [OrderedTree.vertexCount_node]
        exact_mod_cast (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]; omega :
          1 + ∑ i : Fin (j + 2), (F i).vertexCount ≤ ∑ i : Fin (j + 2), ((F i).vertexCount + 1))
      have hsq : ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ 2 ≤
          ((j + 2 : ℕ) : ℝ) * ∑ i : Fin (j + 2), (((F i).vertexCount : ℝ) + 1) ^ 2 := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 2).trans ?_
        simpa only [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (j + 2))))
            (f := fun i : Fin (j + 2) ↦ ((F i).vertexCount : ℝ) + 1)
      refine hsq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
      have hlt : (F i).leafCount < ℓ := by
        let i' : Fin (j + 2) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne : i ≠ i' := fun h ↦ by
          have hv := congrArg Fin.val h; by_cases hi0 : (i : ℕ) = 0 <;> simp [i', hi0] at hv
        have h2 := Finset.add_le_sum (f := fun r : Fin (j + 2) ↦ (F r).leafCount)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hne
        have hpos := (F i').leafCount_pos; linarith
      exact (Finset.single_le_sum (fun s _ ↦ by split_ifs <;> positivity)
        (Finset.mem_range.mpr hlt)).trans' (by simp)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hcoord_int : ∀ i : Fin (j + 2), Integrable (fun F ↦ H (F i)) Pj2 := fun i ↦
    ((measurePreserving_eval (fun _ ↦ terminalTreeLaw μ) i).integrable_comp
      hH_int.aestronglyMeasurable).mpr hH_int
  have hint_le : (∫ F : Fin (j + 2) → OrderedTree,
      vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 2) F) ∂Pj2) ≤
      ((j + 2 : ℕ) : ℝ) ^ 2 * ∫ T, H T ∂terminalTreeLaw μ := by
    refine (integral_mono (integrable_of_bounded_discrete Pj2 _ (((N + 1 : ℕ) : ℝ) ^ 2)
      fun F ↦ vertexSqTrunc_bd ℓ (N + 1) _)
      ((integrable_finsetSum _ fun i _ ↦ hcoord_int i).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord_int i]
    have heach : ∀ i : Fin (j + 2), ∫ F, H (F i) ∂Pj2 = ∫ T, H T ∂terminalTreeLaw μ := fun i ↦ by
      rw [← (measurePreserving_eval (fun _ : Fin (j + 2) ↦ terminalTreeLaw μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable .of_discrete]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hH_eq : ∫ T, H T ∂terminalTreeLaw μ = ∑ s ∈ Finset.range ℓ,
      ∫ T, (if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0) ∂terminalTreeLaw μ :=
    integral_finsetSum _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)
  rw [smul_eq_mul, ← hH_eq]
  exact mul_le_mul_of_nonneg_left hint_le (offspringProb_nonneg μ (j + 2))

private lemma treeVertexSq_branch_step (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ N : ℕ)
    (hchild_int : ∀ s < ℓ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0)
      (terminalTreeLaw μ))
    (hlin_int : Integrable (fun T : OrderedTree ↦
      if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0) (terminalTreeLaw μ)) :
    (∫ T, vertexSqTrunc ℓ (N + 1) T ∂terminalTreeLaw μ) ≤
      (if ℓ = 1 then offspringProb μ 0 else 0) +
        offspringProb μ 1 * (∫ T, vertexSqTrunc ℓ N T ∂terminalTreeLaw μ) +
        offspringProb μ 1 * ∫ T, (if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0)
          ∂terminalTreeLaw μ +
        ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2 *
          ∑ s ∈ Finset.range ℓ, ∫ T,
            (if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0)
            ∂terminalTreeLaw μ) := by
  have hgN_int : ∀ k, Integrable (vertexSqTrunc ℓ k) (terminalTreeLaw μ) :=
    fun k ↦ integrable_of_bounded_discrete _ _ _ (vertexSqTrunc_bd ℓ k)
  have hbr := integral_terminalTreeLaw_branch μ hp0 (vertexSqTrunc ℓ (N + 1)) (hgN_int (N + 1))
  have hleaf_le : offspringProb μ 0 • vertexSqTrunc ℓ (N + 1) OrderedTree.leaf ≤
      if ℓ = 1 then offspringProb μ 0 else 0 := by
    rw [smul_eq_mul]; dsimp [vertexSqTrunc]; rw [OrderedTree.leafCount_leaf]
    by_cases h1 : ℓ = 1 <;> simp [h1, eq_comm]
  have h0_le : offspringProb μ 1 •
      (∫ F : Fin 1 → OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node 1 F)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
      offspringProb μ 1 * (∫ T, vertexSqTrunc ℓ N T ∂terminalTreeLaw μ) + offspringProb μ 1 *
        ∫ T, (if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0)
          ∂terminalTreeLaw μ := by
    let P1 := Measure.pi fun _ : Fin 1 ↦ terminalTreeLaw μ
    let e1 : OrderedTree ≃ (Fin 1 → OrderedTree) := (Equiv.funUnique (Fin 1) OrderedTree).symm
    have hcomp1 : (∫ F : Fin 1 → OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node 1 F) ∂P1) =
        ∫ T, vertexSqTrunc ℓ (N + 1) (OrderedTree.node 1 (e1 T)) ∂terminalTreeLaw μ := by
      rw [integral_countable (integrable_of_bounded_discrete P1 _ (((N + 1 : ℕ) : ℝ) ^ 2)
          fun F ↦ vertexSqTrunc_bd ℓ (N + 1) _),
        integral_countable (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ 2)
          fun T ↦ vertexSqTrunc_bd ℓ (N + 1) _), ← e1.tsum_eq]
      refine tsum_congr fun T ↦ ?_; congr 1
      dsimp [P1]; rw [pi_terminalTreeLaw_real_singleton, Fin.prod_univ_one]; simp [e1]
    rw [smul_eq_mul, hcomp1]
    have hpt : ∀ T : OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node 1 (e1 T)) ≤
        vertexSqTrunc ℓ N T + (if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0) :=
      fun T ↦ by
        have hV : (OrderedTree.node 1 (e1 T)).vertexCount = 1 + T.vertexCount := by
          rw [OrderedTree.vertexCount_node]; simp [e1]
        have hL : (OrderedTree.node 1 (e1 T)).leafCount = T.leafCount := by
          rw [OrderedTree.leafCount_node]; simp [e1]
        dsimp [vertexSqTrunc]; rw [hV, hL]; by_cases hVN : T.vertexCount ≤ N
        · rw [ite_eq_left (by omega : 1 + T.vertexCount ≤ N + 1), ite_eq_left hVN]
          split_ifs <;> [push_cast; skip] <;> linarith
        · rw [ite_eq_right (by omega : ¬ 1 + T.vertexCount ≤ N + 1), ite_eq_right hVN]
          split_ifs <;> positivity
    have hmono := integral_mono (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ 2)
      fun T ↦ vertexSqTrunc_bd ℓ (N + 1) _) ((hgN_int N).add hlin_int) hpt
    simp only [Pi.add_apply] at hmono; rw [integral_add (hgN_int N) hlin_int] at hmono
    linarith [mul_le_mul_of_nonneg_left hmono (offspringProb_nonneg μ 1)]
  have htail_zero : ∀ j : ℕ, ℓ ≤ j → offspringProb μ (j + 2) •
      (∫ F : Fin (j + 2) → OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 2) F)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = 0 := fun j hj ↦ by
    have h0 : ∀ F : Fin (j + 2) → OrderedTree,
        vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 2) F) = 0 := fun F ↦ by
      have hL : (OrderedTree.node (j + 2) F).leafCount ≠ ℓ := by
        rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _)]
        have hge : j + 2 ≤ ∑ i : Fin (j + 2), (F i).leafCount :=
          (calc j + 2 = ∑ _i : Fin (j + 2), 1 := by simp).trans_le
            (Finset.sum_le_sum fun i _ ↦ (F i).leafCount_pos)
        omega
      dsimp [vertexSqTrunc]; simp [hL]
    simp_rw [h0]; simp
  have hsumm : Summable fun j : ℕ ↦ offspringProb μ (j + 1) •
      ∫ F : Fin (j + 1) → OrderedTree, vertexSqTrunc ℓ (N + 1) (OrderedTree.node (j + 1) F)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ := by
    refine (((hasSum_offspringProb μ).summable.comp_injective
      (add_left_injective 1)).mul_right (((N + 1 : ℕ) : ℝ) ^ 2)).of_nonneg_of_le
      (fun j ↦ smul_nonneg (offspringProb_nonneg μ (j + 1))
        (integral_nonneg fun F ↦ vertexSqTrunc_nonneg ℓ (N + 1) _)) fun j ↦ ?_
    rw [Function.comp_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (offspringProb_nonneg μ (j + 1))
    refine (integral_mono (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ 2)
      fun F ↦ vertexSqTrunc_bd ℓ (N + 1) _) (integrable_const _) fun F ↦
        (le_abs_self _).trans (vertexSqTrunc_bd ℓ (N + 1) _)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [hbr, hsumm.tsum_eq_zero_add, tsum_eq_sum (s := Finset.range ℓ) fun j hj ↦
    htail_zero j (by rw [Finset.mem_range, not_lt] at hj; exact hj)]
  have hsum_le := Finset.sum_le_sum (s := Finset.range ℓ) fun j _ ↦
    treeVertexSqTail_le μ ℓ j N hchild_int
  simp only [smul_eq_mul] at hleaf_le h0_le hsum_le ⊢; linarith

private lemma integrable_tree_indicator_two (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ 2 else 0)
      (terminalTreeLaw μ) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ihℓ =>
    let g : OrderedTree → ℝ := fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ 2 else 0
    have hg_nn : ∀ T, 0 ≤ g T := fun T ↦ by dsimp [g]; split_ifs <;> positivity
    have hchild_int : ∀ s < ℓ, Integrable (fun T : OrderedTree ↦
        if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0) (terminalTreeLaw μ) :=
      fun s hs ↦ by
        rw [show (fun T : OrderedTree ↦
            if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0) =
            (fun T ↦ if T.leafCount = s then (T.vertexCount : ℝ) ^ 2 else 0) +
              (fun T ↦ 2 * (if T.leafCount = s then (T.vertexCount : ℝ) else 0)) +
              ({T : OrderedTree | T.leafCount = s}).indicator fun _ ↦ (1 : ℝ) from
          funext fun T ↦ by simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]
                            split_ifs <;> ring]
        exact ((ihℓ s hs).add ((integrable_tree_indicator_one μ hp0 s).const_mul 2)).add
          ((integrable_const (1 : ℝ)).indicator (hs := .of_discrete))
    have hlin_int : Integrable (fun T : OrderedTree ↦
        if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0) (terminalTreeLaw μ) := by
      rw [show (fun T : OrderedTree ↦
          if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0) =
          (fun T ↦ 2 * (if T.leafCount = ℓ then (T.vertexCount : ℝ) else 0)) +
            ({T : OrderedTree | T.leafCount = ℓ}).indicator fun _ ↦ (1 : ℝ) from
        funext fun T ↦ by simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]
                          split_ifs <;> ring]
      exact ((integrable_tree_indicator_one μ hp0 ℓ).const_mul 2).add
        ((integrable_const (1 : ℝ)).indicator (hs := .of_discrete))
    let B : ℝ := (if ℓ = 1 then offspringProb μ 0 else 0) +
      offspringProb μ 1 * ∫ T, (if T.leafCount = ℓ then 2 * (T.vertexCount : ℝ) + 1 else 0)
        ∂terminalTreeLaw μ +
      ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2 *
        ∑ s ∈ Finset.range ℓ, ∫ T, (if T.leafCount = s then ((T.vertexCount : ℝ) + 1) ^ 2 else 0)
          ∂terminalTreeLaw μ)
    have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (by split_ifs <;> simp [offspringProb_nonneg])
      (mul_nonneg (offspringProb_nonneg μ 1)
        (integral_nonneg fun T ↦ by split_ifs <;> positivity)))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (offspringProb_nonneg μ _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun T ↦ by split_ifs <;> positivity)))
    have h1p1 : 0 < 1 - offspringProb μ 1 :=
      sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
    have hN_le : ∀ N : ℕ,
        ∫ T, vertexSqTrunc ℓ N T ∂terminalTreeLaw μ ≤ B / (1 - offspringProb μ 1) := by
      intro N; induction N with
      | zero =>
        rw [show vertexSqTrunc ℓ 0 = fun _ ↦ 0 from funext fun T ↦ by
              dsimp [vertexSqTrunc]; have hV := T.vertexCount_pos
              split_ifs with hle <;> [linarith; rfl; rfl],
            integral_zero]
        exact div_nonneg hB_nn h1p1.le
      | succ N ihN =>
        have hstep := treeVertexSq_branch_step μ hp0 ℓ N hchild_int hlin_int
        have hmul_ih := mul_le_mul_of_nonneg_left ihN (offspringProb_nonneg μ 1)
        have hbd_eq : offspringProb μ 1 * (B / (1 - offspringProb μ 1)) + B =
            B / (1 - offspringProb μ 1) := by field_simp [h1p1.ne']; ring
        dsimp [B] at *; linarith
    have hmono : Monotone fun N : ℕ ↦ fun T : OrderedTree ↦
        ENNReal.ofReal (vertexSqTrunc ℓ N T) := fun a b hab T ↦ ENNReal.ofReal_le_ofReal (by
      dsimp [vertexSqTrunc]
      by_cases hL : T.leafCount = ℓ
      · simp only [hL, ↓reduceIte]
        split_ifs with ha hb <;>
          [exact le_rfl; exact absurd (ha.trans hab) hb; positivity; exact le_rfl]
      · simp [hL])
    have hsup_eq : ∀ T, (⨆ N : ℕ, ENNReal.ofReal (vertexSqTrunc ℓ N T)) = ENNReal.ofReal (g T) :=
      fun T ↦ le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by
        dsimp [vertexSqTrunc, g]; split_ifs <;> simp))
        (le_iSup_of_le T.vertexCount (by dsimp [vertexSqTrunc, g]; simp))
    refine ⟨.of_discrete, ?_⟩; rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)]
    simp_rw [← hsup_eq]; rw [lintegral_iSup (fun _ ↦ .of_discrete) hmono]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := B / (1 - offspringProb μ 1)))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_bounded_discrete _ _ _ (vertexSqTrunc_bd ℓ N))
      (ae_of_all _ fun T ↦ vertexSqTrunc_nonneg ℓ N T)]
    exact ENNReal.ofReal_le_ofReal (hN_le N)

private lemma summable_ite_le_leafCount (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ : ℕ)
    (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    let w : OrderedTree → ℝ :=
      fun T ↦ if T.leafCount ≤ ℓ then (terminalTreeLaw μ).real {T} * g T else 0
    (∀ T, 0 ≤ w T) ∧ Summable w ∧
      ∀ a ≤ ℓ, (∑' T : OrderedTree, if T.leafCount = a then w T else 0) =
        ∫ T in {T : OrderedTree | T.leafCount = a}, g T ∂terminalTreeLaw μ := by
  intro w
  have hw_nn : ∀ T, 0 ≤ w T := fun T ↦ by
    dsimp [w]; split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn T); exact le_rfl]
  have hw_sum : Summable w := by
    have hs : Summable fun T : OrderedTree ↦
        ∑ m ∈ Finset.Iic ℓ, if T.leafCount = m then (terminalTreeLaw μ).real {T} * g T else 0 :=
      summable_sum fun m hm ↦ (summable_real_singleton_mul_of_integrable (terminalTreeLaw μ)
        (hg m (Finset.mem_Iic.mp hm))).congr fun T ↦ by
          by_cases hT : T.leafCount = m <;> simp [hT, abs_of_nonneg (hg_nn T)]
    refine hs.of_nonneg_of_le hw_nn fun T ↦ ?_; dsimp [w]; split_ifs with hL
    · exact (Finset.single_le_sum
        (fun _ _ ↦ by split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn _); exact le_rfl])
        (Finset.mem_Iic.mpr hL)).trans' (by simp)
    · exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn _); exact le_rfl]
  refine ⟨hw_nn, hw_sum, fun a ha ↦ ?_⟩
  rw [setIntegral_eq_tsum_ite (terminalTreeLaw μ) {T : OrderedTree | T.leafCount = a} g (hg a ha)]
  refine tsum_congr fun T ↦ ?_; dsimp [w]; by_cases hT : T.leafCount = a <;> simp [hT, ha]

private lemma integrable_and_integral_pi_child_i (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (i : Fin (j + 1))
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0)
      (Measure.pi fun _ ↦ terminalTreeLaw μ) ∧
    (∫ F : Fin (j + 1) → OrderedTree,
      (if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ m ∈ Finset.Iic ℓ,
        (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
  let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
  let Pj := Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ
  let e0 : OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 1) → OrderedTree) :=
    Fin.consEquiv fun _ : Fin (j + 1) ↦ OrderedTree
  let σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 i
  let e : OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 1) → OrderedTree) :=
    e0.trans (Equiv.piCongrLeft' (fun _ : Fin (j + 1) ↦ OrderedTree) σ)
  have he_i : ∀ p : OrderedTree × (Fin j → OrderedTree), e p i = p.1 := fun p ↦ by
    change e0 p (σ.symm i) = p.1; simp [σ, e0]
  have he_sum : ∀ p : OrderedTree × (Fin j → OrderedTree),
      ∑ r : Fin (j + 1), (e p r).leafCount = p.1.leafCount + ∑ r : Fin j, (p.2 r).leafCount :=
    fun p ↦ by
      change ∑ r : Fin (j + 1), (e0 p (σ.symm r)).leafCount = _
      rw [Fintype.sum_equiv σ.symm _ (fun r ↦ (e0 p r).leafCount) fun _ ↦ rfl, Fin.sum_univ_succ]
      simp [e0]
  have he_prob : ∀ p : OrderedTree × (Fin j → OrderedTree),
      Pj1.real {e p} = (terminalTreeLaw μ).real {p.1} * Pj.real {p.2} := fun p ↦ by
    dsimp [Pj1, Pj]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton]
    change ∏ r : Fin (j + 1), (terminalTreeLaw μ).real {e0 p (σ.symm r)} = _
    rw [Fintype.prod_equiv σ.symm _ (fun r ↦ (terminalTreeLaw μ).real {e0 p r}) fun _ ↦ rfl,
      Fin.prod_univ_succ]; simp [e0]
  let w₁ : OrderedTree → ℝ := fun T ↦
    if T.leafCount ≤ ℓ then (terminalTreeLaw μ).real {T} * g T else 0
  obtain ⟨hw₁_nn, hw₁_sum, hw₁_tsum⟩ := summable_ite_le_leafCount μ ℓ g hg_nn hg
  have hint : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0) Pj1 := by
    refine integrable_discrete_of_tsum_le Pj1 _
      ((hw₁_sum.mul_of_nonneg (summable_real_singleton Pj) hw₁_nn
        (fun _ ↦ measureReal_nonneg)).comp_injective e.symm.injective) fun F ↦ ?_
    conv_lhs => rw [← e.apply_symm_apply F, he_prob, he_sum, he_i]
    dsimp [w₁, Function.comp_apply]
    by_cases htot : (e.symm F).1.leafCount + ∑ r : Fin j, ((e.symm F).2 r).leafCount = ℓ
    · simp only [htot, show (e.symm F).1.leafCount ≤ ℓ by omega, ↓reduceIte,
        abs_of_nonneg (hg_nn _)]; ring_nf; exact le_rfl
    · simp only [htot, ↓reduceIte, abs_zero, mul_zero]
      exact mul_nonneg (hw₁_nn _) measureReal_nonneg
  refine ⟨hint, ?_⟩; rw [integral_countable hint, ← e.tsum_eq]
  have hcongr : (fun p : OrderedTree × (Fin j → OrderedTree) ↦
      Pj1.real {e p} • (if ∑ r : Fin (j + 1), (e p r).leafCount = ℓ then g (e p i) else 0)) =
      fun p ↦ if p.1.leafCount + ∑ r : Fin j, (p.2 r).leafCount = ℓ then
        w₁ p.1 * Pj.real {p.2} else 0 := funext fun p ↦ by
    rw [smul_eq_mul, he_prob, he_sum, he_i]; dsimp [w₁]
    by_cases htot : p.1.leafCount + ∑ r : Fin j, (p.2 r).leafCount = ℓ
    · simp only [htot, show p.1.leafCount ≤ ℓ by omega, ↓reduceIte]; ring
    · simp [htot]
  rw [hcongr, tsum_prod_ite_eq OrderedTree.leafCount
    (fun G : Fin j → OrderedTree ↦ ∑ r, (G r).leafCount)
    hw₁_sum (summable_real_singleton Pj) hw₁_nn (fun _ ↦ measureReal_nonneg) ℓ]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h2_eq : (∑' F : Fin j → OrderedTree,
      if ∑ r : Fin j, (F r).leafCount = ℓ - m then Pj.real {F} else 0) =
      PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
    rw [← pi_terminalTreeLaw_real_sum_leafCount_eq μ j (ℓ - m), measureReal_eq_tsum_ite Pj]
    simp only [Set.mem_ofPred_eq]
  rw [hw₁_tsum m (Finset.mem_Iic.mp hm), h2_eq]

/-! ### 1. Leaf Generating Series and Second-Derivative Identities -/

private noncomputable def offspringDerivSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  ∑' j : ℕ, PowerSeries.C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * leafSeries μ ^ j

private lemma derivative_leafSeries_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    PowerSeries.derivative (leafSeries μ) =
      PowerSeries.C (offspringProb μ 0) +
        offspringDerivSeries μ * PowerSeries.derivative (leafSeries μ) := by
  ext n
  have h1 := congrArg (PowerSeries.coeff n ∘ PowerSeries.derivative) (leafSeries_eq μ hp0)
  dsimp only [Function.comp_apply] at h1
  rw [h1, map_add, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    PowerSeries.derivative_X, smul_eq_mul, mul_one, map_add]
  refine congrArg (PowerSeries.coeff n (PowerSeries.C (offspringProb μ 0)) + ·) ?_
  have hsum_p : Summable fun j : ℕ ↦
      PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ (j + 1) := by
    simpa [pow_succ, mul_assoc] using
      (summable_C_mul_leafSeries_pow_nat μ fun j ↦ offspringProb μ (j + 1)).mul_right
        (leafSeries μ)
  rw [coeff_derivative_tsum _ hsum_p n]
  have hsum_d := summable_C_mul_leafSeries_pow_nat μ
    fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)
  have h2 := ((hsum_d.hasSum.mul_right (PowerSeries.derivative (leafSeries μ))).map
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)).tsum_eq
  refine (tsum_congr fun j ↦ ?_).trans h2; congr 1
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    PowerSeries.derivative_pow, Nat.add_sub_cancel, ← map_natCast PowerSeries.C (j + 1),
    ← mul_assoc, ← mul_assoc, ← map_mul, mul_comm (offspringProb μ (j + 1))]

private lemma isUnit_constantCoeff_derivative_leafSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsUnit (PowerSeries.constantCoeff (PowerSeries.derivative (leafSeries μ))) := by
  have h0 := congrArg PowerSeries.constantCoeff (derivative_leafSeries_eq μ hp0)
  have hsum_d := summable_C_mul_leafSeries_pow_nat μ
    fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)
  have hc0 : PowerSeries.coeff 0 (offspringDerivSeries μ) = offspringProb μ 1 := by
    have h1 := (hsum_d.hasSum.map (PowerSeries.coeff 0)
      (PowerSeries.WithPiTopology.continuous_coeff ℝ 0)).tsum_eq
    rw [offspringDerivSeries, ← h1, tsum_eq_single 0]
    · simp
    · intro j hj; dsimp only [Function.comp_def]
      rw [PowerSeries.coeff_C_mul,
        coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (Nat.pos_of_ne_zero hj), mul_zero]
  rw [map_add, PowerSeries.constantCoeff_C, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (offspringDerivSeries μ), hc0] at h0
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  exact isUnit_iff_ne_zero.mpr fun hz ↦ by rw [hz] at h0; linarith

private lemma offspringDerivSeries_eq_one_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    offspringDerivSeries μ =
      1 - PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹ := by
  have hmul : (1 - offspringDerivSeries μ) * PowerSeries.derivative (leafSeries μ) =
      PowerSeries.C (offspringProb μ 0) := by linear_combination derivative_leafSeries_eq μ hp0
  have hinv : 1 - offspringDerivSeries μ =
      PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹ := by
    calc 1 - offspringDerivSeries μ
        = ((1 - offspringDerivSeries μ) * PowerSeries.derivative (leafSeries μ)) *
            (PowerSeries.derivative (leafSeries μ))⁻¹ := by
          rw [mul_assoc, PowerSeries.mul_inv_cancel _
            (isUnit_constantCoeff_derivative_leafSeries μ hp0).ne_zero, mul_one]
      _ = PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹ := by
          rw [hmul]
  rw [← sub_sub_self 1 (offspringDerivSeries μ), hinv]

private noncomputable def offspringSecondDerivSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  ∑' j : ℕ, PowerSeries.C (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)) *
    leafSeries μ ^ j

private lemma offspringSecondDerivSeries_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    offspringSecondDerivSeries μ =
      PowerSeries.C (offspringProb μ 0) *
        PowerSeries.derivative (PowerSeries.derivative (leafSeries μ)) *
        (PowerSeries.derivative (leafSeries μ))⁻¹ ^ 3 := by
  let f' := PowerSeries.derivative (leafSeries μ); let f'' := PowerSeries.derivative f'
  have hf'_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hsec : f'' = offspringSecondDerivSeries μ * f' ^ 2 + offspringDerivSeries μ * f'' := by
    ext n
    have h1 := congrArg (PowerSeries.coeff n ∘ PowerSeries.derivative)
      (derivative_leafSeries_eq μ hp0)
    dsimp only [Function.comp_apply] at h1
    rw [h1, map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, add_comm (offspringDerivSeries μ * _)]
    congr 1
    have hsum_d := summable_C_mul_leafSeries_pow_nat μ
      fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)
    have hsum_d2 := summable_C_mul_leafSeries_pow_nat μ
      fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)
    have hd_od : PowerSeries.derivative (offspringDerivSeries μ) =
        offspringSecondDerivSeries μ * f' := by
      ext m; rw [offspringDerivSeries, coeff_derivative_tsum _ hsum_d m, offspringSecondDerivSeries]
      have h2_has := (hsum_d2.hasSum.mul_right f').map
        (PowerSeries.coeff m) (PowerSeries.WithPiTopology.continuous_coeff ℝ m)
      have hstep_m : ∀ j : ℕ, PowerSeries.coeff m (PowerSeries.derivative
            (PowerSeries.C (((j + 1 + 1 : ℕ) : ℝ) * offspringProb μ (j + 1 + 1)) *
              leafSeries μ ^ (j + 1))) =
          PowerSeries.coeff m ((PowerSeries.C (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
            offspringProb μ (j + 2)) * leafSeries μ ^ j) * f') := fun j ↦ by
        rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          PowerSeries.derivative_pow, Nat.add_sub_cancel, smul_eq_mul,
          ← map_natCast PowerSeries.C (j + 1), ← mul_assoc, ← mul_assoc, ← map_mul]
        congr 2
        rw [show (((j + 1 + 1 : ℕ) : ℝ) * offspringProb μ (j + 1 + 1)) * ((j + 1 : ℕ) : ℝ) =
          ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2) by push_cast; ring,
          mul_assoc]
      have hsum_dm : Summable fun j : ℕ ↦ PowerSeries.coeff m (PowerSeries.derivative
          (PowerSeries.C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * leafSeries μ ^ j)) :=
        (summable_nat_add_iff 1).mp (h2_has.summable.congr fun j ↦ (hstep_m j).symm)
      rw [← h2_has.tsum_eq, hsum_dm.tsum_eq_zero_add]
      have h0 : PowerSeries.coeff m (PowerSeries.derivative
          (PowerSeries.C (((0 + 1 : ℕ) : ℝ) * offspringProb μ (0 + 1)) *
            leafSeries μ ^ 0)) = 0 := by simp
      rw [h0, zero_add]; exact tsum_congr hstep_m
    rw [hd_od, sq]; ring
  have hmul : f'' * (1 - offspringDerivSeries μ) = offspringSecondDerivSeries μ * f' ^ 2 := by
    linear_combination hsec
  rw [offspringDerivSeries_eq_one_sub μ hp0, sub_sub_self] at hmul
  calc offspringSecondDerivSeries μ
      = (offspringSecondDerivSeries μ * f' ^ 2) * (f'⁻¹) ^ 2 := by
          rw [mul_assoc, ← mul_pow,
            PowerSeries.mul_inv_cancel f' hf'_unit.ne_zero, one_pow, mul_one]
    _ = (f'' * (PowerSeries.C (offspringProb μ 0) * f'⁻¹)) * (f'⁻¹) ^ 2 := by rw [← hmul]
    _ = PowerSeries.C (offspringProb μ 0) * f'' * f'⁻¹ ^ 3 := by ring

private lemma integral_pi_terminalTreeLaw_child_pair (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (i r : Fin (j + 2)) (hir : i ≠ r)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    (∫ F : Fin (j + 2) → OrderedTree,
      (if ∑ s : Fin (j + 2), (F s).leafCount = ℓ then g (F i) * g (F r) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic (ℓ - a),
        (∫ T in {T : OrderedTree | T.leafCount = a}, g T ∂terminalTreeLaw μ) *
          (∫ T in {T : OrderedTree | T.leafCount = b}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (ℓ - a - b) (leafSeries μ ^ j) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  let Pj := Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ
  let σ : Equiv.Perm (Fin (j + 2)) := Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i r)
  let e1 : OrderedTree × (Fin (j + 1) → OrderedTree) ≃ (Fin (j + 2) → OrderedTree) :=
    Fin.consEquiv fun _ : Fin (j + 2) ↦ OrderedTree
  let e2 : OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 1) → OrderedTree) :=
    Fin.consEquiv fun _ : Fin (j + 1) ↦ OrderedTree
  let e : OrderedTree × OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 2) → OrderedTree) :=
    ((Equiv.refl OrderedTree).prodCongr e2).trans
      (e1.trans (Equiv.piCongrLeft' (fun _ : Fin (j + 2) ↦ OrderedTree) σ))
  have hσ_symm : ∀ x : Fin (j + 2),
      σ.symm x = Equiv.swap 1 (Equiv.swap 0 i r) (Equiv.swap 0 i x) := fun x ↦ by
    change (Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i r))⁻¹ x = _; rw [mul_inv_rev]; rfl
  have hσ_i : σ.symm i = 0 := by
    rw [hσ_symm, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by simp)
      fun h ↦ hir (by simpa using congrArg (Equiv.swap 0 i) h)
  have hσ_r : σ.symm r = 1 := by rw [hσ_symm, Equiv.swap_apply_right]
  have he_i : ∀ q : OrderedTree × OrderedTree × (Fin j → OrderedTree), e q i = q.1 := by
    rintro ⟨T1, T2, F0⟩; change (e1 (T1, e2 (T2, F0))) (σ.symm i) = T1; rw [hσ_i]; rfl
  have he_r : ∀ q : OrderedTree × OrderedTree × (Fin j → OrderedTree), e q r = q.2.1 := by
    rintro ⟨T1, T2, F0⟩; change (e1 (T1, e2 (T2, F0))) (σ.symm r) = T2; rw [hσ_r]; rfl
  have he_sum : ∀ q : OrderedTree × OrderedTree × (Fin j → OrderedTree),
      ∑ s : Fin (j + 2), (e q s).leafCount =
        q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) := by
    rintro ⟨T1, T2, F0⟩
    change ∑ s : Fin (j + 2), (e1 (T1, e2 (T2, F0)) (σ.symm s)).leafCount = _
    rw [Fintype.sum_equiv σ.symm _ (fun s ↦ (e1 (T1, e2 (T2, F0)) s).leafCount) fun _ ↦ rfl,
      Fin.sum_univ_succ]; simp [e1, e2, Fin.sum_univ_succ]
  have he_prob : ∀ q : OrderedTree × OrderedTree × (Fin j → OrderedTree),
      Pj2.real {e q} =
        (terminalTreeLaw μ).real {q.1} * ((terminalTreeLaw μ).real {q.2.1} * Pj.real {q.2.2}) := by
    rintro ⟨T1, T2, F0⟩; dsimp [Pj2, Pj]
    rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton]
    change ∏ s : Fin (j + 2), (terminalTreeLaw μ).real {e1 (T1, e2 (T2, F0)) (σ.symm s)} = _
    rw [Fintype.prod_equiv σ.symm _ (fun s ↦ (terminalTreeLaw μ).real {e1 (T1, e2 (T2, F0)) s})
      fun _ ↦ rfl, Fin.prod_univ_succ]; simp [e1, e2, Fin.prod_univ_succ]
  let w₁ : OrderedTree → ℝ := fun T ↦
    if T.leafCount ≤ ℓ then (terminalTreeLaw μ).real {T} * g T else 0
  obtain ⟨hw₁_nn, hw₁_sum, hw₁_tsum⟩ := summable_ite_le_leafCount μ ℓ g hg_nn hg
  let w₂ : OrderedTree × (Fin j → OrderedTree) → ℝ := fun p ↦ w₁ p.1 * Pj.real {p.2}
  have hw₂_nn : ∀ p, 0 ≤ w₂ p := fun p ↦ mul_nonneg (hw₁_nn p.1) measureReal_nonneg
  have hw₂_sum : Summable w₂ :=
    hw₁_sum.mul_of_nonneg (summable_real_singleton Pj) hw₁_nn (fun _ ↦ measureReal_nonneg)
  have hint_all : Integrable (fun F : Fin (j + 2) → OrderedTree ↦
      if ∑ s : Fin (j + 2), (F s).leafCount = ℓ then g (F i) * g (F r) else 0) Pj2 := by
    refine integrable_discrete_of_tsum_le Pj2 _
      ((hw₁_sum.mul_of_nonneg hw₂_sum hw₁_nn hw₂_nn).comp_injective e.symm.injective) fun F ↦ ?_
    conv_lhs => rw [← e.apply_symm_apply F, he_prob, he_sum, he_i, he_r]
    dsimp [w₂, w₁, Function.comp_apply]; set q := e.symm F
    by_cases htot : q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) = ℓ
    · simp only [htot, show q.1.leafCount ≤ ℓ by omega, show q.2.1.leafCount ≤ ℓ by omega,
        ↓reduceIte, abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]; ring_nf; exact le_rfl
    · simp only [htot, ↓reduceIte, abs_zero, mul_zero]; exact mul_nonneg (hw₁_nn _) (hw₂_nn _)
  rw [integral_countable hint_all, ← e.tsum_eq]
  have hcongr : (fun q : OrderedTree × OrderedTree × (Fin j → OrderedTree) ↦
      Pj2.real {e q} •
        (if ∑ s : Fin (j + 2), (e q s).leafCount = ℓ then g (e q i) * g (e q r) else 0)) =
      fun q ↦ if q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) = ℓ then
        w₁ q.1 * w₂ q.2 else 0 := funext fun q ↦ by
    rw [smul_eq_mul, he_prob, he_sum, he_i, he_r]; dsimp [w₂, w₁]
    by_cases htot : q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) = ℓ
    · simp only [htot, show q.1.leafCount ≤ ℓ by omega, show q.2.1.leafCount ≤ ℓ by omega,
        ↓reduceIte]; ring
    · simp [htot]
  rw [hcongr, tsum_prod_ite_eq OrderedTree.leafCount
    (fun p : OrderedTree × (Fin j → OrderedTree) ↦ p.1.leafCount + ∑ s : Fin j, (p.2 s).leafCount)
    hw₁_sum hw₂_sum hw₁_nn hw₂_nn ℓ]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; have ha_le := Finset.mem_Iic.mp ha
  have hinner : (∑' p : OrderedTree × (Fin j → OrderedTree),
      if p.1.leafCount + ∑ s : Fin j, (p.2 s).leafCount = ℓ - a then w₂ p else 0) =
      ∑ b ∈ Finset.Iic (ℓ - a),
        (∫ T in {T : OrderedTree | T.leafCount = b}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (ℓ - a - b) (leafSeries μ ^ j) := by
    dsimp [w₂]
    rw [tsum_prod_ite_eq OrderedTree.leafCount
      (fun G : Fin j → OrderedTree ↦ ∑ s : Fin j, (G s).leafCount)
      hw₁_sum (summable_real_singleton Pj) hw₁_nn (fun _ ↦ measureReal_nonneg) (ℓ - a)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_le : b ≤ ℓ := by have := Finset.mem_Iic.mp hb; omega
    have h3_eq : (∑' F : Fin j → OrderedTree,
        if ∑ s : Fin j, (F s).leafCount = ℓ - a - b then Pj.real {F} else 0) =
        PowerSeries.coeff (ℓ - a - b) (leafSeries μ ^ j) := by
      rw [← pi_terminalTreeLaw_real_sum_leafCount_eq μ j (ℓ - a - b), measureReal_eq_tsum_ite Pj]
      simp only [Set.mem_ofPred_eq]
    rw [hw₁_tsum b hb_le, h3_eq]
  rw [hw₁_tsum a ha_le, hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### 2. Second Vertex-Count Moment Identity `\eqref{8}` and Convolution-Power Form -/

private lemma sum_offDiag_mul (k : ℕ) (u : Fin k → ℝ) :
    (∑ ir : Fin k × Fin k, if ir.1 ≠ ir.2 then u ir.1 * u ir.2 else 0) =
      (∑ i : Fin k, u i) ^ 2 - ∑ i : Fin k, u i ^ 2 := by
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
  have hrow : ∀ i : Fin k,
      (∑ r : Fin k, if i ≠ r then u i * u r else 0) = u i * (∑ r : Fin k, u r) - u i ^ 2 := by
    intro i
    have h : (∑ r : Fin k, if i ≠ r then u i * u r else 0) +
        (∑ r : Fin k, if i = r then u i * u r else 0) = ∑ r : Fin k, u i * u r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by by_cases hir : i = r <;> simp [hir]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq, ← Finset.mul_sum] at h
    linarith
  simp_rw [hrow, Finset.sum_sub_distrib]

private lemma card_offDiag_fin (k : ℕ) :
    ((Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).filter fun p ↦ p.1 ≠ p.2).card =
      (k + 2) * (k + 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (k + 2), (∑ r : Fin (k + 2), if i ≠ r then (1 : ℕ) else 0) = k + 1 := by
    intro i
    have h1 : (∑ r : Fin (k + 2), if i ≠ r then (1 : ℕ) else 0) +
        (∑ r : Fin (k + 2), if i = r then (1 : ℕ) else 0) = ∑ _r : Fin (k + 2), (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by by_cases h : i = r <;> simp [h]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1; omega
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_integral_pi_child (μ : Measure ℕ) [IsProbabilityMeasure μ] (j n : ℕ)
    (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (hg : ∀ m ≤ n, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    (∑ i : Fin (j + 1), ∫ F : Fin (j + 1) → OrderedTree,
      (if ∑ s : Fin (j + 1), (F s).leafCount = n then g (F i) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ((j + 1 : ℕ) : ℝ) * PowerSeries.coeff n
        (PowerSeries.mk (fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
          g T ∂terminalTreeLaw μ) * leafSeries μ ^ j) := by
  have hsum_i : (∑ i : Fin (j + 1), ∫ F : Fin (j + 1) → OrderedTree,
      (if ∑ s : Fin (j + 1), (F s).leafCount = n then g (F i) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ _i : Fin (j + 1), ∑ m ∈ Finset.Iic n,
        (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (n - m) (leafSeries μ ^ j) :=
    Finset.sum_congr rfl fun i _ ↦ (integrable_and_integral_pi_child_i μ j n g hg_nn i hg).2
  rw [hsum_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
  rw [PowerSeries.coeff_mul, sum_antidiagonal_eq_Iic n (fun a b ↦
    PowerSeries.coeff a (PowerSeries.mk fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
      g T ∂terminalTreeLaw μ) * PowerSeries.coeff b (leafSeries μ ^ j))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [PowerSeries.coeff_mk]

private lemma eq_8_second_branch_pair_sum (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {j n : ℕ} (hpj_pos : 0 < offspringProb μ (j + 1))
    (hg1_int : ∀ m : ℕ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = m then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ)) :
    let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
    let G1 : PowerSeries ℝ := PowerSeries.mk fun m ↦
      ∫ T in {T : OrderedTree | T.leafCount = m}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ
    (∀ ir : Fin (j + 1) × Fin (j + 1), Integrable (fun F ↦ if ir.1 ≠ ir.2 then
      (if ∑ s : Fin (j + 1), (F s).leafCount = n then
        ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0) Pj1) ∧
    (∑ ir : Fin (j + 1) × Fin (j + 1), ∫ F, (if ir.1 ≠ ir.2 then
      (if ∑ s : Fin (j + 1), (F s).leafCount = n then
        ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0) ∂Pj1) =
      if j = 0 then 0 else ((j + 1 : ℕ) : ℝ) * ((j : ℕ) : ℝ) *
        PowerSeries.coeff n (G1 ^ 2 * leafSeries μ ^ (j - 1)) := by
  intro Pj1 G1
  have hint_pair : ∀ ir : Fin (j + 1) × Fin (j + 1), Integrable (fun F ↦ if ir.1 ≠ ir.2 then
      (if ∑ s : Fin (j + 1), (F s).leafCount = n then
        ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0) Pj1 := by
    intro ir; by_cases hir : ir.1 ≠ ir.2
    · simp only [ite_eq_left hir]
      have hsub : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
          if ∑ s : Fin (j + 1), (F s).leafCount = n then
            ((OrderedTree.node (j + 1) F).vertexCount : ℝ) ^ 2 else 0) Pj1 := by
        simpa [OrderedTree.leafCount_node] using
          integrable_branch_node μ hp0 j hpj_pos (integrable_tree_indicator_two μ hp0 n)
      refine hsub.mono' .of_discrete (Eventually.of_forall fun F ↦ ?_)
      split_ifs with hL
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), OrderedTree.vertexCount_node]
        have hbd : ∀ s₀ : Fin (j + 1), ((F s₀).vertexCount : ℝ) ≤
            ((1 + ∑ s : Fin (j + 1), (F s).vertexCount : ℕ) : ℝ) := fun s₀ ↦ by
          exact_mod_cast (Nat.le_add_left (F s₀).vertexCount 1).trans (Nat.add_le_add_left
            (Finset.single_le_sum (f := fun s : Fin (j + 1) ↦ (F s).vertexCount)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)) 1)
        rw [sq]; exact mul_le_mul (hbd ir.1) (hbd ir.2) (Nat.cast_nonneg _) (by positivity)
      · simp
    · simp [hir]
  refine ⟨hint_pair, ?_⟩
  cases j with
  | zero =>
    have hz : ∀ ir : Fin 1 × Fin 1, ¬ ir.1 ≠ ir.2 := fun ir ↦ not_not.mpr (Subsingleton.elim _ _)
    simp [hz]
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpair_val : ∀ ir : Fin (j' + 2) × Fin (j' + 2),
        (∫ F, (if ir.1 ≠ ir.2 then (if ∑ s, (F s).leafCount = n then
          ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0) ∂Pj1) =
        if ir.1 ≠ ir.2 then PowerSeries.coeff n (G1 ^ 2 * leafSeries μ ^ j') else 0 := by
      intro ir; by_cases hir : ir.1 ≠ ir.2
      · simp only [ite_eq_left hir]
        rw [integral_pi_terminalTreeLaw_child_pair μ j' n (fun T ↦ (T.vertexCount : ℝ))
          (fun _ ↦ Nat.cast_nonneg _) ir.1 ir.2 hir (fun m _ ↦ hg1_int m),
          sq, mul_assoc, PowerSeries.coeff_mul, sum_antidiagonal_eq_Iic n
            (fun a b ↦ PowerSeries.coeff a G1 * PowerSeries.coeff b (G1 * leafSeries μ ^ j'))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PowerSeries.coeff_mul, sum_antidiagonal_eq_Iic (n - a)
            (fun b c ↦ PowerSeries.coeff b G1 * PowerSeries.coeff c (leafSeries μ ^ j')),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [G1]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; ring
      · simp [hir]
    simp_rw [hpair_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_offDiag_fin]
    push_cast; ring

private lemma eq_8_second_branch_term (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (n j : ℕ)
    (hg1_int : ∀ m : ℕ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = m then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ))
    (hg2_int : ∀ m : ℕ, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) else 0)
      (terminalTreeLaw μ)) :
    let G1 : PowerSeries ℝ := PowerSeries.mk fun m ↦
      ∫ T in {T : OrderedTree | T.leafCount = m}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ
    let G2 : PowerSeries ℝ := PowerSeries.mk fun m ↦
      ∫ T in {T : OrderedTree | T.leafCount = m},
        ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ
    offspringProb μ (j + 1) •
      (∫ F : Fin (j + 1) → OrderedTree,
        (if (OrderedTree.node (j + 1) F).leafCount = n then
          ((OrderedTree.node (j + 1) F).vertexCount : ℝ) *
            (((OrderedTree.node (j + 1) F).vertexCount : ℝ) - 1) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * PowerSeries.coeff n (G2 * leafSeries μ ^ j) +
      2 * ((((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) *
        PowerSeries.coeff n (G1 * leafSeries μ ^ j)) +
      (if j = 0 then 0 else (((j + 1 : ℕ) : ℝ) * ((j : ℕ) : ℝ) * offspringProb μ (j + 1)) *
        PowerSeries.coeff n (G1 ^ 2 * leafSeries μ ^ (j - 1))) := by
  intro G1 G2
  by_cases hpj : offspringProb μ (j + 1) = 0
  · simp [hpj]
  have hpj_pos : 0 < offspringProb μ (j + 1) :=
    lt_of_le_of_ne (offspringProb_nonneg μ _) (Ne.symm hpj)
  have hg2_nn : ∀ T : OrderedTree, 0 ≤ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) := fun T ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast T.vertexCount_pos))
  let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
  have hdecomp : ∀ F : Fin (j + 1) → OrderedTree,
      (if (OrderedTree.node (j + 1) F).leafCount = n then
        ((OrderedTree.node (j + 1) F).vertexCount : ℝ) *
          (((OrderedTree.node (j + 1) F).vertexCount : ℝ) - 1) else 0) =
        (∑ i : Fin (j + 1), if ∑ s : Fin (j + 1), (F s).leafCount = n then
          ((F i).vertexCount : ℝ) * (((F i).vertexCount : ℝ) - 1) else 0) +
        (∑ i : Fin (j + 1), if ∑ s : Fin (j + 1), (F s).leafCount = n then
          2 * ((F i).vertexCount : ℝ) else 0) +
        ∑ ir : Fin (j + 1) × Fin (j + 1), if ir.1 ≠ ir.2 then
          (if ∑ s : Fin (j + 1), (F s).leafCount = n then
            ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0 := fun F ↦ by
    rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _), OrderedTree.vertexCount_node]
    by_cases hL : ∑ s : Fin (j + 1), (F s).leafCount = n
    · simp only [hL, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      rw [sum_offDiag_mul (j + 1) (fun i ↦ ((F i).vertexCount : ℝ)), ← Finset.sum_add_distrib]
      have h12 : (∑ i : Fin (j + 1), (((F i).vertexCount : ℝ) * (((F i).vertexCount : ℝ) - 1) +
            2 * ((F i).vertexCount : ℝ))) = (∑ i : Fin (j + 1), ((F i).vertexCount : ℝ) ^ 2) +
          ∑ i : Fin (j + 1), ((F i).vertexCount : ℝ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h12]; ring
    · simp [hL]
  obtain ⟨hint_pair, hs_pair⟩ := eq_8_second_branch_pair_sum μ hp0 (n := n) hpj_pos hg1_int
  have hint_c2 : ∀ i : Fin (j + 1), Integrable (fun F ↦ if ∑ s, (F s).leafCount = n then
      ((F i).vertexCount : ℝ) * (((F i).vertexCount : ℝ) - 1) else 0) Pj1 := fun i ↦
    (integrable_and_integral_pi_child_i μ j n
      (fun T ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) hg2_nn i fun m _ ↦ hg2_int m).1
  have hint_c1 : ∀ i : Fin (j + 1), Integrable (fun F ↦ if ∑ s, (F s).leafCount = n then
      2 * ((F i).vertexCount : ℝ) else 0) Pj1 := fun i ↦
    (integrable_and_integral_pi_child_i μ j n (fun T ↦ 2 * (T.vertexCount : ℝ))
      (fun _ ↦ by positivity) i fun m _ ↦ by simpa [mul_ite] using (hg1_int m).const_mul 2).1
  have hint_12 : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      (∑ i : Fin (j + 1), if ∑ s, (F s).leafCount = n then
        ((F i).vertexCount : ℝ) * (((F i).vertexCount : ℝ) - 1) else 0) +
      (∑ i : Fin (j + 1), if ∑ s, (F s).leafCount = n then
        2 * ((F i).vertexCount : ℝ) else 0)) Pj1 :=
    (integrable_finsetSum _ fun i _ ↦ hint_c2 i).add
      (integrable_finsetSum _ fun i _ ↦ hint_c1 i)
  simp_rw [hdecomp]; rw [smul_eq_mul]
  change offspringProb μ (j + 1) * ∫ F,
      ((∑ i, if ∑ s, (F s).leafCount = n then
          ((F i).vertexCount : ℝ) * (((F i).vertexCount : ℝ) - 1) else 0) +
        (∑ i, if ∑ s, (F s).leafCount = n then 2 * ((F i).vertexCount : ℝ) else 0)) +
        ∑ ir : Fin (j + 1) × Fin (j + 1), if ir.1 ≠ ir.2 then (if ∑ s, (F s).leafCount = n then
          ((F ir.1).vertexCount : ℝ) * ((F ir.2).vertexCount : ℝ) else 0) else 0 ∂Pj1 = _
  rw [integral_add hint_12 (integrable_finsetSum _ fun ir _ ↦ hint_pair ir),
    integral_add (integrable_finsetSum _ fun i _ ↦ hint_c2 i)
      (integrable_finsetSum _ fun i _ ↦ hint_c1 i),
    integral_finsetSum _ fun i _ ↦ hint_c2 i, integral_finsetSum _ fun i _ ↦ hint_c1 i,
    integral_finsetSum _ fun ir _ ↦ hint_pair ir]
  have hs_c2 := sum_integral_pi_child μ j n
    (fun T ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) hg2_nn fun m _ ↦ hg2_int m
  have hs_c1 : (∑ i : Fin (j + 1), ∫ F, (if ∑ s, (F s).leafCount = n then
      2 * ((F i).vertexCount : ℝ) else 0) ∂Pj1) =
      2 * (((j + 1 : ℕ) : ℝ) * PowerSeries.coeff n (G1 * leafSeries μ ^ j)) := by
    have h1 := sum_integral_pi_child μ j n (fun T ↦ (T.vertexCount : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) fun m _ ↦ hg1_int m
    rw [← h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun F ↦ by dsimp only; split_ifs <;> ring)
  change offspringProb μ (j + 1) * ((∑ i : Fin (j + 1), _) +
      (∑ i : Fin (j + 1), _) + ∑ ir : Fin (j + 1) × Fin (j + 1), _) = _
  rw [hs_c2, hs_c1, hs_pair]; dsimp [G1, G2]; split_ifs <;> ring

private lemma eq_8_second_branch (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (n : ℕ) :
    (∫ T in {T : OrderedTree | T.leafCount = n},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ) =
      PowerSeries.coeff n
        (PowerSeries.mk (fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
          ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ) *
          offspringDerivSeries μ +
        2 * PowerSeries.mk (fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
          (T.vertexCount : ℝ) ∂terminalTreeLaw μ) * offspringDerivSeries μ +
        PowerSeries.mk (fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
          (T.vertexCount : ℝ) ∂terminalTreeLaw μ) ^ 2 * offspringSecondDerivSeries μ) := by
  let G1 : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∫ T in {T : OrderedTree | T.leafCount = m}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ
  let G2 : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∫ T in {T : OrderedTree | T.leafCount = m},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ
  have hg1_int : ∀ m : ℕ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = m then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ) := fun m ↦ integrable_tree_indicator_one μ hp0 m
  have hg2_int : ∀ m : ℕ, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) else 0)
      (terminalTreeLaw μ) := fun m ↦ by
    have hsub : (fun T : OrderedTree ↦
        if T.leafCount = m then (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) else 0) =
        fun T ↦ (if T.leafCount = m then (T.vertexCount : ℝ) ^ 2 else 0) -
          (if T.leafCount = m then (T.vertexCount : ℝ) else 0) := by ext T; split_ifs <;> ring
    rw [hsub]; exact (integrable_tree_indicator_two μ hp0 m).sub (hg1_int m)
  let Φ : OrderedTree → ℝ := fun T ↦
    if T.leafCount = n then (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1) else 0
  have hind : ({T : OrderedTree | T.leafCount = n}).indicator
      (fun T : OrderedTree ↦ (T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) = Φ := by
    ext T; simp [Φ, Set.indicator]
  have hbr := integral_terminalTreeLaw_branch μ hp0 Φ (hg2_int n)
  rw [← integral_indicator .of_discrete, hind, hbr, show Φ OrderedTree.leaf = 0 by simp [Φ],
    smul_zero, zero_add]
  simp_rw [show ∀ j, (∫ F : Fin (j + 1) → OrderedTree, Φ (OrderedTree.node (j + 1) F)
      ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = ∫ F : Fin (j + 1) → OrderedTree,
      (if (OrderedTree.node (j + 1) F).leafCount = n then
        ((OrderedTree.node (j + 1) F).vertexCount : ℝ) *
          (((OrderedTree.node (j + 1) F).vertexCount : ℝ) - 1) else 0)
      ∂Measure.pi fun _ ↦ terminalTreeLaw μ from fun _ ↦ rfl]
  simp_rw [eq_8_second_branch_term μ hp0 n _ hg1_int hg2_int]
  have hs1 := hasSum_mul_tsum_C_mul_leafSeries_pow μ G2
    (fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) n
  have hs2 := hasSum_mul_tsum_C_mul_leafSeries_pow μ G1
    (fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) n
  have hs3 := hasSum_mul_tsum_C_mul_leafSeries_pow μ (G1 ^ 2)
    (fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)) n
  have hsum3 : Summable fun j : ℕ ↦ if j = 0 then (0 : ℝ) else
      (((j + 1 : ℕ) : ℝ) * ((j : ℕ) : ℝ) * offspringProb μ (j + 1)) *
        PowerSeries.coeff n (G1 ^ 2 * leafSeries μ ^ (j - 1)) :=
    (summable_nat_add_iff 1).mp (hs3.summable.congr fun j ↦ by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel])
  rw [((hs1.summable.hasSum.add (hs2.summable.mul_left 2).hasSum).add hsum3.hasSum).tsum_eq,
    hsum3.tsum_eq_zero_add, ite_eq_left rfl, zero_add, tsum_mul_left]
  have h3_eq : (∑' j : ℕ, if j + 1 = 0 then (0 : ℝ) else
      (((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1 + 1)) *
        PowerSeries.coeff n (G1 ^ 2 * leafSeries μ ^ (j + 1 - 1))) =
      PowerSeries.coeff n (G1 ^ 2 * offspringSecondDerivSeries μ) := by
    rw [offspringSecondDerivSeries, ← hs3.tsum_eq]; refine tsum_congr fun j ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have h2_eq : 2 * PowerSeries.coeff n (G1 * offspringDerivSeries μ) =
      PowerSeries.coeff n (2 * G1 * offspringDerivSeries μ) := by
    rw [mul_assoc, two_mul, two_mul (G1 * _), map_add]
  rw [hs1.tsum_eq, ← offspringDerivSeries, hs2.tsum_eq, ← offspringDerivSeries, h2_eq, h3_eq,
    map_add, map_add]

/-- Second factorial vertex-count moment identity `\eqref{8}`:
$\mathbb{E}[V(V - 1) \mathbf{1}_{\{L = \ell\}}] =
\frac{1}{p_0^2} [X^\ell](f''(X) f(X)^2) +
2 [X^\ell]\bigl(\frac{f'(X)^2 f(X)}{p_0^2} - \frac{f'(X) f(X)}{p_0}\bigr)$. -/
theorem eq_8_second (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ =
      (1 / offspringProb μ 0 ^ 2) *
          PowerSeries.coeff ℓ
            (PowerSeries.derivative (PowerSeries.derivative (leafSeries μ)) *
              leafSeries μ ^ 2) +
        2 * PowerSeries.coeff ℓ
          (PowerSeries.C (1 / offspringProb μ 0 ^ 2) *
              (PowerSeries.derivative (leafSeries μ) ^ 2 * leafSeries μ) -
            PowerSeries.C (1 / offspringProb μ 0) *
              (PowerSeries.derivative (leafSeries μ) * leafSeries μ)) := by
  let G1 : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∫ T in {T : OrderedTree | T.leafCount = m}, (T.vertexCount : ℝ) ∂terminalTreeLaw μ
  let G2 : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∫ T in {T : OrderedTree | T.leafCount = m},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ
  have hG2_eq : G2 = G2 * offspringDerivSeries μ + 2 * G1 * offspringDerivSeries μ +
      G1 ^ 2 * offspringSecondDerivSeries μ := by
    ext n; dsimp [G2, G1]; rw [PowerSeries.coeff_mk]; exact eq_8_second_branch μ hp0 n
  have hG1_eq : G1 = PowerSeries.C (1 / offspringProb μ 0) *
      (leafSeries μ * PowerSeries.derivative (leafSeries μ)) := by
    ext n; dsimp [G1]; rw [PowerSeries.coeff_mk, eq_8_first μ hp0 n, PowerSeries.coeff_C_mul,
      div_eq_inv_mul, one_div]
  let f := leafSeries μ; let f' := PowerSeries.derivative f; let f'' := PowerSeries.derivative f'
  have hf'_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hlin : G2 * (1 - offspringDerivSeries μ) =
      2 * G1 * offspringDerivSeries μ + G1 ^ 2 * offspringSecondDerivSeries μ := by
    linear_combination hG2_eq
  rw [offspringDerivSeries_eq_one_sub μ hp0, offspringSecondDerivSeries_eq μ hp0, hG1_eq] at hlin
  have hG2_sol : G2 = PowerSeries.C (1 / offspringProb μ 0 ^ 2) * (f'' * f ^ 2) +
      2 * (PowerSeries.C (1 / offspringProb μ 0 ^ 2) * (f' ^ 2 * f) -
        PowerSeries.C (1 / offspringProb μ 0) * (f' * f)) := by
    have hmul := congrArg (· * (PowerSeries.C (1 / offspringProb μ 0) * f')) hlin
    have hC_cancel :
        PowerSeries.C (offspringProb μ 0) * PowerSeries.C (1 / offspringProb μ 0) = 1 := by
      rw [← map_mul, mul_one_div_cancel hp0.ne', map_one]
    have hC_sq : PowerSeries.C (1 / offspringProb μ 0) ^ 2 =
        PowerSeries.C (1 / offspringProb μ 0 ^ 2) := by rw [← map_pow, one_div_pow]
    have hf'_inv : f'⁻¹ * f' = 1 := PowerSeries.inv_mul_cancel f' hf'_unit.ne_zero
    rw [sub_sub_self] at hmul
    calc G2 = G2 * (PowerSeries.C (offspringProb μ 0) * PowerSeries.C (1 / offspringProb μ 0)) *
            (f'⁻¹ * f') := by rw [hC_cancel, hf'_inv, mul_one, mul_one]
      _ = (G2 * (PowerSeries.C (offspringProb μ 0) * f'⁻¹)) *
            (PowerSeries.C (1 / offspringProb μ 0) * f') := by ring
      _ = (2 * (PowerSeries.C (1 / offspringProb μ 0) * (f * f')) *
              (1 - PowerSeries.C (offspringProb μ 0) * f'⁻¹) +
            (PowerSeries.C (1 / offspringProb μ 0) * (f * f')) ^ 2 *
              (PowerSeries.C (offspringProb μ 0) * f'' * f'⁻¹ ^ 3)) *
            (PowerSeries.C (1 / offspringProb μ 0) * f') := hmul
      _ = PowerSeries.C (1 / offspringProb μ 0 ^ 2) * (f'' * f ^ 2) +
            2 * (PowerSeries.C (1 / offspringProb μ 0 ^ 2) * (f' ^ 2 * f) -
              PowerSeries.C (1 / offspringProb μ 0) * (f' * f)) := by
          calc _ = PowerSeries.C (1 / offspringProb μ 0) ^ 2 *
                  (PowerSeries.C (offspringProb μ 0) * PowerSeries.C (1 / offspringProb μ 0)) *
                  (f'' * f ^ 2) * (f'⁻¹ * f') ^ 3 +
                2 * (PowerSeries.C (1 / offspringProb μ 0) ^ 2 * (f' ^ 2 * f) -
                  (PowerSeries.C (offspringProb μ 0) * PowerSeries.C (1 / offspringProb μ 0)) *
                    PowerSeries.C (1 / offspringProb μ 0) * (f' * f) * (f'⁻¹ * f')) := by ring
            _ = _ := by rw [hC_sq, hC_cancel, hf'_inv]; ring
  have hℓ := congrArg (PowerSeries.coeff ℓ) hG2_sol
  dsimp [G2] at hℓ
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul, two_mul, map_add, ← two_mul] at hℓ
  exact hℓ

/-- Exact convolution-power formula for $\mathbb{E}[V(V - 1) \mathbf{1}_{\{L = \ell\}}]$
($\ell \ge 1$). -/
theorem exp_vertexCount_mul_sub_one_inter_leafCount_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ =
      ((ℓ + 1 : ℕ) : ℝ) / (offspringProb μ 0) ^ 2 *
          ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1} -
        (2 / offspringProb μ 0) *
          ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} := by
  rw [eq_8_second μ hp0 ℓ]
  let f := leafSeries μ; let f' := PowerSeries.derivative f; let f'' := PowerSeries.derivative f'
  have hderiv3 : PowerSeries.derivative (PowerSeries.derivative (f ^ 3)) =
      PowerSeries.C 3 * (f'' * f ^ 2 + 2 * (f' ^ 2 * f)) := by
    have hd1 : PowerSeries.derivative (f ^ 3) = PowerSeries.C 3 * (f ^ 2 * f') := by
      rw [PowerSeries.derivative_pow]; push_cast; rw [map_ofNat]; ring
    rw [hd1, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      Derivation.leibniz, PowerSeries.derivative_pow]; push_cast; rw [map_ofNat]; ring
  have hcoeff3 := congrArg (PowerSeries.coeff ℓ) hderiv3
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_C_mul] at hcoeff3
  have hlag3 : PowerSeries.coeff (ℓ + 2) (f ^ 3) =
      (3 / ((ℓ + 2 : ℕ) : ℝ)) * ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1} := by
    conv_lhs =>
      dsimp [f]
      rw [leafSeries_eq_lagrangeSeries μ hp0,
        PowerSeries.coeff_succ_lagrangeSeries_pow _ _ (by norm_num : 1 ≤ 3) (by omega : 3 ≤ ℓ + 2),
        map_div₀, map_natCast, map_add, map_natCast, map_one, show ℓ + 2 - 3 = ℓ - 1 by omega,
        show ℓ + 1 + 1 = ℓ + 2 by omega,
        ← convolutionPower_auxWalkMeasure_real_singleton μ hp0 (ℓ + 2) (ℓ - 1)]
    push_cast; ring
  rw [hlag3] at hcoeff3
  have hℓ2_ne : ((ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcomb : PowerSeries.coeff ℓ (f'' * f ^ 2) + 2 * PowerSeries.coeff ℓ (f' ^ 2 * f) =
      ((ℓ + 1 : ℕ) : ℝ) * ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1} := by
    have h2 : 2 * PowerSeries.coeff ℓ (f' ^ 2 * f) = PowerSeries.coeff ℓ (2 * (f' ^ 2 * f)) := by
      rw [two_mul, two_mul (f' ^ 2 * f), map_add]
    have hmul : 3 * (PowerSeries.coeff ℓ (f'' * f ^ 2) + 2 * PowerSeries.coeff ℓ (f' ^ 2 * f)) =
        3 * (((ℓ + 1 : ℕ) : ℝ) * ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1}) := by
      rw [h2, ← map_add, ← hcoeff3]
      have hcast1 : (((ℓ + 1 : ℕ) : ℝ) + 1) = ((ℓ + 2 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((ℓ : ℝ) + 1) = ((ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast1, hcast2]; field_simp [hℓ2_ne]
    linarith
  have hfirst_conv : PowerSeries.coeff ℓ (f' * f) =
      ((auxWalkMeasure μ).convolutionPower (ℓ + 1)).real {ℓ - 1} := by
    have h1 := exp_vertexCount_inter_leafCount_eq μ hp0 hℓ
    rw [eq_8_first μ hp0 ℓ, mul_comm f f'] at h1; exact (div_left_inj₀ hp0.ne').mp h1
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hfirst_conv]
  have hlin : (1 / offspringProb μ 0 ^ 2) *
      (PowerSeries.coeff ℓ (f'' * f ^ 2) + 2 * PowerSeries.coeff ℓ (f' ^ 2 * f)) =
      ((ℓ + 1 : ℕ) : ℝ) / (offspringProb μ 0) ^ 2 *
        ((auxWalkMeasure μ).convolutionPower (ℓ + 2)).real {ℓ - 1} := by
    rw [hcomb]; ring
  rw [← hlin]; ring

/-- Integrability of `T ↦ (T.vertexCount : ℝ) ^ 2` on `{T : OrderedTree | T.leafCount = ℓ}`. -/
theorem integrableOn_vertexCount_sq_leafCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    IntegrableOn (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2)
      {T : OrderedTree | T.leafCount = ℓ} (terminalTreeLaw μ) := by
  have hind : ({T : OrderedTree | T.leafCount = ℓ}).indicator
      (fun T : OrderedTree ↦ (T.vertexCount : ℝ) ^ 2) =
      fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ 2 else 0 := by
    ext T; simp [Set.indicator]
  rw [← integrable_indicator_iff .of_discrete, hind]
  exact integrable_tree_indicator_two μ hp0 ℓ

end Papers.arxiv_2305_03690
