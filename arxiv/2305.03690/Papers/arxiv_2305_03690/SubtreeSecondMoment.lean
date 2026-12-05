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

public import Papers.arxiv_2305_03690.AsymptoticMoments

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Exact Second Factorial Subtree Leaf-Count Moment and Uniform Conditional Bound

Formalizes the exact second factorial moment identity for $X_T(t)$ on $\{L = \ell\}$ and the
uniform $O(t^{-2})$ conditional second-moment bound
$\mathbb{E}[(X_T(t)/V(T))^2 \mid L = \ell] \le C / t^2$ for Boris Pittel, "Counting subtrees of
the branching process tree by the number of leaves" (`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.exp_subtreeLeafCount_mul_sub_one_inter_leafCount_eq`
- `Papers.arxiv_2305_03690.exists_bound_condExp_subtreeLeafCount_div_vertexCount_sq`

## Source correspondence

- `main.tex`: Section 4 (second-moment estimate for $X(t)/V$,
  lines 324–336).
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

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-! ### 4. Second Factorial Moment of $X_T(t)$ and Uniform Conditional $O(t^{-2})$ Bound -/

private lemma node_succ_injective :
    Function.Injective (fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      OrderedTree.node (p.1 + 1) p.2) := by
  rintro ⟨j₁, F₁⟩ ⟨j₂, F₂⟩ heq
  obtain rfl : j₁ = j₂ := Nat.succ.inj (by
    simpa [OrderedTree.outDegree_node_nil] using
      congrArg (fun T : OrderedTree ↦ T.outDegree []) heq)
  congr 1; funext i
  have hsub := congrArg (fun T : OrderedTree ↦ T.subtreeAt [(i : ℕ)]) heq
  rwa [OrderedTree.subtreeAt_node_singleton, OrderedTree.subtreeAt_node_singleton] at hsub

private lemma integrable_branch_node (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (j : ℕ) (hpj : 0 < offspringProb μ (j + 1))
    {Φ : OrderedTree → ℝ} (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F))
      (Measure.pi fun _ ↦ terminalTreeLaw μ) := by
  have hs := ((summable_real_singleton_mul_of_integrable (terminalTreeLaw μ) hΦ).comp_injective
    (node_succ_injective.comp (sigma_mk_injective (i := j)))).mul_left (offspringProb μ (j + 1))⁻¹
  refine integrable_discrete_of_tsum_le _ _ hs fun F ↦ le_of_eq ?_; dsimp [Function.comp_def]
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0, OrderedTree.vertices_node,
    ProbabilityTheory.gwTreeWeight_treeBranch μ fun i ↦ (F i).isTree, offspringProb_def,
    pi_terminalTreeLaw_real_singleton]
  simp_rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0]
  rw [← mul_assoc (μ.real {j + 1})⁻¹, ← mul_assoc (μ.real {j + 1})⁻¹,
    inv_mul_cancel₀ (by simpa [offspringProb_def] using hpj.ne'), one_mul]

private lemma summable_ite_of_nonneg {α : Type*} (P : α → Prop) [DecidablePred P] {w : α → ℝ}
    (hw : Summable w) (hw_nn : ∀ a, 0 ≤ w a) : Summable fun a ↦ if P a then w a else 0 :=
  hw.of_nonneg_of_le (fun a ↦ by split_ifs <;> [exact hw_nn a; exact le_rfl])
    (fun a ↦ by split_ifs <;> [exact le_rfl; exact hw_nn a])

private lemma tsum_prod_ite_eq {α β : Type*}
    (f : α → ℕ) (g : β → ℕ) {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (hw₁_nn : ∀ a, 0 ≤ w₁ a) (hw₂_nn : ∀ b, 0 ≤ w₂ b) (ℓ : ℕ) :
    (∑' p : α × β, if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) = ∑ m ∈ Finset.Iic ℓ,
        (∑' a : α, if f a = m then w₁ a else 0) * (∑' b : β, if g b = ℓ - m then w₂ b else 0) := by
  have hterm : ∀ p : α × β, (if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ, (if f p.1 = m then w₁ p.1 else 0) *
        (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun p ↦ by
    by_cases htot : f p.1 + g p.2 = ℓ
    · rw [ite_eq_left htot, Finset.sum_eq_single (f p.1)]
      · simp [show g p.2 = ℓ - f p.1 by omega]
      · intro m _ hne; simp [hne.symm]
      · intro hnot; rw [Finset.mem_Iic] at hnot; omega
    · rw [ite_eq_right htot]; symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le := Finset.mem_Iic.mp hm
      by_cases hm' : f p.1 = m
      · simp [hm', show g p.2 ≠ ℓ - m by omega]
      · simp [hm']
  have hs1 : ∀ m, Summable fun a ↦ if f a = m then w₁ a else 0 := fun m ↦
    summable_ite_of_nonneg _ hw₁ hw₁_nn
  have hs2 : ∀ m, Summable fun b ↦ if g b = ℓ - m then w₂ b else 0 := fun m ↦
    summable_ite_of_nonneg _ hw₂ hw₂_nn
  have hprod : ∀ m, Summable fun p : α × β ↦
      (if f p.1 = m then w₁ p.1 else 0) * (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun m ↦
    (hs1 m).mul_of_nonneg (hs2 m)
      (fun a ↦ by dsimp; split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun b ↦ by dsimp; split_ifs <;> [exact hw₂_nn b; exact le_rfl])
  simp_rw [hterm]; rw [Summable.tsum_finsetSum fun m _ ↦ hprod m]
  exact Finset.sum_congr rfl fun m _ ↦ ((hs1 m).tsum_mul_tsum (hs2 m) (hprod m)).symm

private lemma pi_terminalTreeLaw_real_sum_leafCount_eq (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (k ℓ : ℕ) : (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real
      {F : Fin k → OrderedTree | ∑ i : Fin k, (F i).leafCount = ℓ} =
      coeff ℓ (leafSeries μ ^ k) := by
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
          Pk.real {p.1} * (terminalTreeLaw μ).real {p.2} else 0 := by
      ext ⟨F, T⟩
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
      (fun _ ↦ measureReal_nonneg) ℓ, pow_succ, coeff_mul, sum_antidiagonal_eq_Iic (f := fun m r ↦
        coeff m (leafSeries μ ^ k) * coeff r (leafSeries μ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := measureReal_eq_tsum_ite Pk {a : Fin k → OrderedTree | ∑ i, (a i).leafCount = m}
    have h2 := measureReal_eq_tsum_ite (terminalTreeLaw μ) {b : OrderedTree | b.leafCount = ℓ - m}
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [← h1, ← h2, ih m, ← leafProb_def, coeff_leafSeries]

private lemma leafProb_one_eq (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) :
    (1 - offspringProb μ 1) * leafProb μ 1 = offspringProb μ 0 := by
  have hbr1 := leafProb_branch_eq μ hp0 1; simp only [↓reduceIte] at hbr1
  rw [tsum_eq_single 0] at hbr1
  · simp only [zero_add, pow_one, coeff_leafSeries] at hbr1; linear_combination hbr1
  · intro j hj; rw [coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega), mul_zero]

private lemma integrable_if_leafCount_eq_vertexCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (s : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = s then (T.vertexCount : ℝ) else 0)
      (terminalTreeLaw μ) := by
  have hind : ({T : OrderedTree | T.leafCount = s}).indicator (fun T ↦ (T.vertexCount : ℝ)) =
      fun T ↦ if T.leafCount = s then (T.vertexCount : ℝ) else 0 := by ext T; simp [Set.indicator]
  rw [← hind, integrable_indicator_iff .of_discrete]
  by_cases hs : leafProb μ s = 0
  · have hnull : (terminalTreeLaw μ) {T : OrderedTree | T.leafCount = s} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs
    change Integrable (fun T : OrderedTree ↦ (T.vertexCount : ℝ))
      ((terminalTreeLaw μ).restrict {T : OrderedTree | T.leafCount = s})
    rw [Measure.restrict_eq_zero.mpr hnull]; exact integrable_zero_measure
  · have hs_pos : 0 < leafProb μ s := lt_of_le_of_ne (leafProb_nonneg μ s) (Ne.symm hs)
    have hp1 : 0 < 1 - offspringProb μ 1 :=
      sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
    have h1_pos : 0 < leafProb μ 1 :=
      pos_of_mul_pos_right ((leafProb_one_eq μ hp0).symm ▸ hp0) hp1.le
    have hmul_pos : 0 < coeff s (leafSeries μ * derivative (leafSeries μ)) := by
      rw [coeff_mul]; refine lt_of_lt_of_le (mul_pos hs_pos h1_pos) ?_
      simpa [coeff_derivative, coeff_leafSeries] using Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦ coeff p.1 (leafSeries μ) * coeff p.2 (derivative (leafSeries μ)))
        (fun p _ ↦ by
          rw [coeff_leafSeries, coeff_derivative, coeff_leafSeries]
          exact mul_nonneg (leafProb_nonneg μ _) (mul_nonneg (leafProb_nonneg μ _) (by positivity)))
        (Finset.mem_antidiagonal.mpr (rfl : (s, 0).1 + (s, 0).2 = s))
    exact Integrable.of_integral_ne_zero
      (by rw [eq_8_first μ hp0 s]; exact (div_pos hmul_pos hp0).ne')

private lemma tail_sq_bound_node_succ (μ : Measure ℕ) [IsProbabilityMeasure μ] (s j N : ℕ)
    (H : OrderedTree → ℝ) (hH_int : Integrable H (terminalTreeLaw μ))
    (hH_bd : ∀ F : Fin (j + 2) → OrderedTree,
      (∑ i : Fin (j + 2), (F i).leafCount = s) → ∀ i : Fin (j + 2),
        (((F i).vertexCount + 1 : ℕ) : ℝ) ^ 2 ≤ H (F i))
    (hH_nn : ∀ T, 0 ≤ H T) : offspringProb μ (j + 2) •
      (∫ F : Fin (j + 2) → OrderedTree, (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
          if (OrderedTree.node (j + 2) F).leafCount = s then
            ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ 2 else 0 else 0)
          ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
      offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2 * ∫ T, H T ∂terminalTreeLaw μ) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  have hcoord_int : ∀ i : Fin (j + 2), Integrable (fun F : Fin (j + 2) → OrderedTree ↦ H (F i))
      Pj2 := fun i ↦
    ((measurePreserving_eval (fun _ ↦ terminalTreeLaw μ) i).integrable_comp
      hH_int.aestronglyMeasurable).mpr hH_int
  have hpt : ∀ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = s then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ 2 else 0 else 0) ≤
        ((j + 2 : ℕ) : ℝ) * ∑ i : Fin (j + 2), H (F i) := fun F ↦ by
    split_ifs with hVN hL
    · have hsum_L : ∑ i : Fin (j + 2), (F i).leafCount = s := by
        simpa [OrderedTree.leafCount_node] using hL
      have hV_le : ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ≤
          ∑ i : Fin (j + 2), (((F i).vertexCount + 1 : ℕ) : ℝ) := by
        rw [OrderedTree.vertexCount_node]
        exact_mod_cast (show 1 + ∑ i : Fin (j + 2), (F i).vertexCount ≤
          ∑ i : Fin (j + 2), ((F i).vertexCount + 1) by simp [Finset.sum_add_distrib]; omega)
      calc ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ 2
          ≤ (∑ i : Fin (j + 2), (((F i).vertexCount + 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 2
        _ ≤ ((Finset.univ : Finset (Fin (j + 2))).card : ℝ) *
              ∑ i : Fin (j + 2), (((F i).vertexCount + 1 : ℕ) : ℝ) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ ((j + 2 : ℕ) : ℝ) * ∑ i : Fin (j + 2), H (F i) := by
            rw [Finset.card_univ, Fintype.card_fin]; exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hH_bd F hsum_L i) (by positivity)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hH_nn _)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hH_nn _)
  have hint_le : (∫ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = s then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ 2 else 0 else 0) ∂Pj2) ≤
      ((j + 2 : ℕ) : ℝ) ^ 2 * ∫ T, H T ∂terminalTreeLaw μ := by
    refine (integral_mono (integrable_of_bounded_discrete Pj2 _ (((N + 1 : ℕ) : ℝ) ^ 2)
      fun F ↦ by
        split_ifs with hN hL
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) 2
        · simp only [norm_zero]; positivity
        · simp only [norm_zero]; positivity)
      ((integrable_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, ← integral_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i]
    have heach : ∀ i : Fin (j + 2),
        ∫ F : Fin (j + 2) → OrderedTree, H (F i) ∂Pj2 = ∫ T, H T ∂terminalTreeLaw μ := fun i ↦ by
      rw [← (measurePreserving_eval (fun _ : Fin (j + 2) ↦ terminalTreeLaw μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable .of_discrete]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left hint_le (offspringProb_nonneg μ (j + 2))

private lemma integrable_if_leafCount_eq_vertexCount_sq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (s : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = s then (T.vertexCount : ℝ) ^ 2 else 0)
      (terminalTreeLaw μ) := by
  have hind_one : ∀ r : ℕ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = r then (1 : ℝ) else 0) (terminalTreeLaw μ) :=
    fun r ↦ integrable_of_bounded_discrete _ _ 1 fun T ↦ by split_ifs <;> simp
  have hint_lin : ∀ r : ℕ, Integrable (fun T : OrderedTree ↦
      2 * (if T.leafCount = r then (T.vertexCount : ℝ) else 0) +
        (if T.leafCount = r then (1 : ℝ) else 0)) (terminalTreeLaw μ) := fun r ↦
    ((integrable_if_leafCount_eq_vertexCount μ hp0 r).const_mul 2).add (hind_one r)
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    let g : OrderedTree → ℝ := fun T ↦ if T.leafCount = s then (T.vertexCount : ℝ) ^ 2 else 0
    have hg_nn : ∀ T, 0 ≤ g T := fun T ↦ by dsimp [g]; split_ifs <;> positivity
    let gN : ℕ → OrderedTree → ℝ := fun N T ↦ if T.vertexCount ≤ N then g T else 0
    have hgN_bound : ∀ (N : ℕ) (T : OrderedTree), ‖gN N T‖ ≤ (N : ℝ) ^ 2 := fun N T ↦ by
      dsimp [gN, g]; split_ifs with hN hL
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) 2
      · simp
      · simp
    have hgN_int : ∀ N, Integrable (gN N) (terminalTreeLaw μ) :=
      fun N ↦ integrable_of_bounded_discrete _ _ _ (hgN_bound N)
    let H : OrderedTree → ℝ := fun T ↦
      ∑ r ∈ Finset.range s, if T.leafCount = r then ((T.vertexCount + 1 : ℕ) : ℝ) ^ 2 else 0
    have hH_nn : ∀ T, 0 ≤ H T := fun T ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hH_int : Integrable H (terminalTreeLaw μ) :=
      integrable_finset_sum_discrete _ _ _ fun r hr ↦ by
        have hrew : (fun T : OrderedTree ↦
            if T.leafCount = r then ((T.vertexCount + 1 : ℕ) : ℝ) ^ 2 else 0) =
            fun T : OrderedTree ↦ (if T.leafCount = r then (T.vertexCount : ℝ) ^ 2 else 0) +
              (2 * (if T.leafCount = r then (T.vertexCount : ℝ) else 0) +
                (if T.leafCount = r then (1 : ℝ) else 0)) := by
          ext T; split_ifs <;> [push_cast; skip] <;> ring
        rw [hrew]; exact (ihs r (Finset.mem_range.mp hr)).add (hint_lin r)
    let B : ℝ := (if s = 1 then offspringProb μ 0 else 0) +
      offspringProb μ 1 * ∫ T, (2 * (if T.leafCount = s then (T.vertexCount : ℝ) else 0) +
        (if T.leafCount = s then (1 : ℝ) else 0)) ∂terminalTreeLaw μ +
      ∑ j ∈ Finset.range s, offspringProb μ (j + 2) *
        (((j + 2 : ℕ) : ℝ) ^ 2 * ∫ T, H T ∂terminalTreeLaw μ)
    have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (by split_ifs <;> simp [offspringProb_nonneg])
      (mul_nonneg (offspringProb_nonneg μ 1) (integral_nonneg fun T ↦ by split_ifs <;> positivity)))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (offspringProb_nonneg μ (j + 2))
        (mul_nonneg (by positivity) (integral_nonneg hH_nn)))
    have h1p1 : 0 < 1 - offspringProb μ 1 :=
      sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
    have hN_le : ∀ N : ℕ, ∫ T, gN N T ∂terminalTreeLaw μ ≤ B / (1 - offspringProb μ 1) := by
      intro N; induction N with
      | zero =>
        have h0 : gN 0 = fun _ ↦ 0 := by
          ext T; dsimp [gN]; have := T.vertexCount_pos; split_ifs with hle <;> [linarith; rfl]
        rw [h0, integral_zero]; exact div_nonneg hB_nn h1p1.le
      | succ N ihN =>
        have hbr := integral_terminalTreeLaw_branch μ hp0 (gN (N + 1)) (hgN_int (N + 1))
        have hleaf_le : offspringProb μ 0 • gN (N + 1) OrderedTree.leaf ≤
            if s = 1 then offspringProb μ 0 else 0 := by
          rw [smul_eq_mul]; dsimp [gN, g]; rw [OrderedTree.leafCount_leaf]
          by_cases h1 : s = 1 <;> simp [h1, eq_comm]
        have h0_le : offspringProb μ 1 •
            (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F)
              ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
            offspringProb μ 1 * (∫ T, gN N T ∂terminalTreeLaw μ) +
              offspringProb μ 1 * ∫ T, (2 * (if T.leafCount = s then (T.vertexCount : ℝ) else 0) +
                (if T.leafCount = s then (1 : ℝ) else 0)) ∂terminalTreeLaw μ := by
          let P1 := Measure.pi fun _ : Fin 1 ↦ terminalTreeLaw μ
          let e1 : OrderedTree ≃ (Fin 1 → OrderedTree) := (Equiv.funUnique (Fin 1) OrderedTree).symm
          have hcomp1 : (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F) ∂P1) =
              ∫ T : OrderedTree, gN (N + 1) (OrderedTree.node 1 (e1 T)) ∂terminalTreeLaw μ := by
            rw [integral_countable (integrable_of_bounded_discrete P1 _ (((N + 1 : ℕ) : ℝ) ^ 2)
                fun F ↦ hgN_bound (N + 1) _),
              integral_countable (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ 2)
                fun T ↦ hgN_bound (N + 1) _), ← e1.tsum_eq]
            exact tsum_congr fun T ↦ by
              congr 1; dsimp [P1]; rw [pi_terminalTreeLaw_real_singleton, Fin.prod_univ_one]
              simp [e1]
          have hpt : ∀ T : OrderedTree, gN (N + 1) (OrderedTree.node 1 (e1 T)) ≤
              gN N T + (2 * (if T.leafCount = s then (T.vertexCount : ℝ) else 0) +
                (if T.leafCount = s then (1 : ℝ) else 0)) := fun T ↦ by
            have hV : (OrderedTree.node 1 (e1 T)).vertexCount = 1 + T.vertexCount := by
              rw [OrderedTree.vertexCount_node]; simp [e1]
            have hL : (OrderedTree.node 1 (e1 T)).leafCount = T.leafCount := by
              rw [OrderedTree.leafCount_node]; simp [e1]
            dsimp [gN, g]; rw [hV, hL]
            by_cases hVN : T.vertexCount ≤ N
            · rw [ite_eq_left (by omega : 1 + T.vertexCount ≤ N + 1), ite_eq_left hVN]
              split_ifs <;> [push_cast; skip] <;> nlinarith
            · rw [ite_eq_right (by omega : ¬ (1 + T.vertexCount ≤ N + 1)), ite_eq_right hVN]
              split_ifs <;> positivity
          have hmono := (integral_mono (integrable_of_bounded_discrete _ _ _ fun T ↦
            hgN_bound (N + 1) _) ((hgN_int N).add (hint_lin s)) hpt).trans_eq
            (integral_add (hgN_int N) (hint_lin s))
          rw [smul_eq_mul, hcomp1]
          linarith [mul_le_mul_of_nonneg_left hmono (offspringProb_nonneg μ 1)]
        have htail_le : ∀ j ∈ Finset.range s, offspringProb μ (j + 2) •
            (∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
              ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
            offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ 2 * ∫ T, H T ∂terminalTreeLaw μ) :=
          fun j _ ↦ tail_sq_bound_node_succ μ s j N H hH_int (fun F hsum i ↦ by
            have hlt : (F i).leafCount < s := by
              let i' : Fin (j + 2) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
              have hne : i ≠ i' := fun h ↦ by
                have hv := congrArg Fin.val h; by_cases hi0 : (i : ℕ) = 0 <;> simp [i', hi0] at hv
              have h2 := Finset.add_le_sum (f := fun r : Fin (j + 2) ↦ (F r).leafCount)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hne
              have := (F i').leafCount_pos; omega
            exact (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.mem_range.mpr hlt)).trans' (by simp)) hH_nn
        have htail_zero : ∀ j : ℕ, s ≤ j → offspringProb μ (j + 2) •
            (∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
              ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = 0 := fun j hj ↦ by
          have h0 : ∀ F : Fin (j + 2) → OrderedTree,
              gN (N + 1) (OrderedTree.node (j + 2) F) = 0 := fun F ↦ by
            have hL : (OrderedTree.node (j + 2) F).leafCount ≠ s := by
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
            (add_left_injective 1)).mul_right (((N + 1 : ℕ) : ℝ) ^ 2)).of_nonneg_of_le
            (fun j ↦ smul_nonneg (offspringProb_nonneg μ (j + 1))
              (integral_nonneg fun F ↦ by dsimp [gN, g]; split_ifs <;> positivity)) fun j ↦ ?_
          rw [Function.comp_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left ((integral_mono
            (integrable_of_bounded_discrete _ _ _ fun F ↦ hgN_bound (N + 1) _)
            (integrable_const _) fun F ↦ (le_abs_self _).trans (hgN_bound (N + 1) _)).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])) (offspringProb_nonneg μ (j + 1))
        rw [hbr, hsumm.tsum_eq_zero_add,
          tsum_eq_sum (s := Finset.range s) fun j hj ↦ htail_zero j (by
            rw [Finset.mem_range, not_lt] at hj; exact hj)]
        have hsum_le := Finset.sum_le_sum htail_le
        have hmul_ih := mul_le_mul_of_nonneg_left ihN (offspringProb_nonneg μ 1)
        have hbd_eq : offspringProb μ 1 * (B / (1 - offspringProb μ 1)) + B =
            B / (1 - offspringProb μ 1) := by field_simp [h1p1.ne']; ring
        simp only [smul_eq_mul] at hleaf_le h0_le hsum_le; dsimp [B] at hbd_eq ⊢; linarith
    have hmono : Monotone fun N : ℕ ↦ fun T : OrderedTree ↦ ENNReal.ofReal (gN N T) :=
      fun a b hab T ↦ ENNReal.ofReal_le_ofReal (by
        dsimp [gN]; split_ifs with ha hb <;> [exact le_rfl; exact absurd (ha.trans hab) hb;
          exact hg_nn T; exact le_rfl])
    have hsup_eq : ∀ T : OrderedTree, (⨆ N : ℕ, ENNReal.ofReal (gN N T)) = ENNReal.ofReal (g T) :=
      fun T ↦ le_antisymm
        (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by dsimp [gN]; split_ifs <;> simp [hg_nn T]))
        (le_iSup_of_le T.vertexCount (by dsimp [gN]; simp))
    refine ⟨.of_discrete, ?_⟩; rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)]
    simp_rw [← hsup_eq]; rw [lintegral_iSup (fun _ ↦ .of_discrete) hmono]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := B / (1 - offspringProb μ 1)))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int N) (ae_of_all _ fun T ↦ by
      dsimp [gN]; split_ifs <;> simp [hg_nn T])]
    exact ENNReal.ofReal_le_ofReal (hN_le N)

private lemma integrable_if_leafCount_eq_subtreeLeafCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (s t : ℕ) :
    Integrable (fun T : OrderedTree ↦ if T.leafCount = s then (T.subtreeLeafCount t : ℝ) else 0)
      (terminalTreeLaw μ) :=
  (integrable_if_leafCount_eq_vertexCount μ hp0 s).mono' .of_discrete
    (Eventually.of_forall fun T ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Finset.card_filter_le _ _
      · simp)

private lemma integrable_if_leafCount_eq_subtreeLeafCount_sq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (s t : ℕ) : Integrable
      (fun T : OrderedTree ↦ if T.leafCount = s then (T.subtreeLeafCount t : ℝ) ^ 2 else 0)
      (terminalTreeLaw μ) :=
  (integrable_if_leafCount_eq_vertexCount_sq μ hp0 s).mono' .of_discrete
    (Eventually.of_forall fun T ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) 2
      · simp)

private noncomputable def leafSliceWeight (μ : Measure ℕ) (ℓ : ℕ) (g : OrderedTree → ℝ)
    (T : OrderedTree) : ℝ :=
  if T.leafCount ≤ ℓ then (terminalTreeLaw μ).real {T} * g T else 0

private lemma leafSliceWeight_nonneg {μ : Measure ℕ} {ℓ : ℕ} {g : OrderedTree → ℝ}
    (hg_nn : ∀ T, 0 ≤ g T) (T : OrderedTree) : 0 ≤ leafSliceWeight μ ℓ g T := by
  dsimp [leafSliceWeight]
  split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn T); exact le_rfl]

private lemma summable_leafSliceWeight (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ : ℕ)
    (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    Summable (leafSliceWeight μ ℓ g) := by
  have hterm : ∀ m T, 0 ≤ if T.leafCount = m then (terminalTreeLaw μ).real {T} * g T else 0 :=
    fun m T ↦ by split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn T); exact le_rfl]
  have hs : Summable fun T : OrderedTree ↦
      ∑ m ∈ Finset.Iic ℓ, if T.leafCount = m then (terminalTreeLaw μ).real {T} * g T else 0 :=
    summable_sum fun m hm ↦ (summable_real_singleton_mul_of_integrable (terminalTreeLaw μ)
      (hg m (Finset.mem_Iic.mp hm))).congr fun T ↦ by
        by_cases hT : T.leafCount = m <;> simp [hT, abs_of_nonneg (hg_nn T)]
  refine hs.of_nonneg_of_le (leafSliceWeight_nonneg hg_nn) fun T ↦ ?_
  dsimp [leafSliceWeight]; split_ifs with hL
  · exact (Finset.single_le_sum (fun m _ ↦ hterm m T) (Finset.mem_Iic.mpr hL)).trans' (by simp)
  · exact Finset.sum_nonneg fun m _ ↦ hterm m T

private lemma tsum_ite_leafSliceWeight_mul {β : Type*} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ))
    (fβ : β → ℕ) {W : β → ℝ} (hW_nn : ∀ b, 0 ≤ W b) (hW_sum : Summable W) :
    Summable (fun p : OrderedTree × β ↦
      if p.1.leafCount + fβ p.2 = ℓ then (terminalTreeLaw μ).real {p.1} * g p.1 * W p.2 else 0) ∧
    (∑' p : OrderedTree × β,
      if p.1.leafCount + fβ p.2 = ℓ then (terminalTreeLaw μ).real {p.1} * g p.1 * W p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ, (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          (∑' b : β, if fβ b = ℓ - m then W b else 0) := by
  have hw_sum := summable_leafSliceWeight μ ℓ g hg_nn hg
  have hcongr : (fun p : OrderedTree × β ↦
      if p.1.leafCount + fβ p.2 = ℓ then (terminalTreeLaw μ).real {p.1} * g p.1 * W p.2 else 0) =
      fun p ↦ if p.1.leafCount + fβ p.2 = ℓ then leafSliceWeight μ ℓ g p.1 * W p.2 else 0 := by
    ext p; dsimp [leafSliceWeight]
    by_cases htot : p.1.leafCount + fβ p.2 = ℓ
    · simp [htot, show p.1.leafCount ≤ ℓ by omega]
    · simp [htot]
  rw [hcongr]
  have hs_all : Summable fun p : OrderedTree × β ↦
      if p.1.leafCount + fβ p.2 = ℓ then leafSliceWeight μ ℓ g p.1 * W p.2 else 0 :=
    (hw_sum.mul_of_nonneg hW_sum (leafSliceWeight_nonneg hg_nn) hW_nn).of_nonneg_of_le
      (fun p ↦ by split_ifs <;> [exact mul_nonneg (leafSliceWeight_nonneg hg_nn p.1) (hW_nn p.2);
        exact le_rfl])
      (fun p ↦ by split_ifs <;> [exact le_rfl;
        exact mul_nonneg (leafSliceWeight_nonneg hg_nn p.1) (hW_nn p.2)])
  refine ⟨hs_all, (tsum_prod_ite_eq OrderedTree.leafCount fβ hw_sum hW_sum
    (leafSliceWeight_nonneg hg_nn) hW_nn ℓ).trans (Finset.sum_congr rfl fun m hm ↦ ?_)⟩
  have hm_le := Finset.mem_Iic.mp hm
  rw [setIntegral_eq_tsum_ite (terminalTreeLaw μ)
    {T : OrderedTree | T.leafCount = m} g (hg m hm_le)]
  congr 1; exact tsum_congr fun T ↦ by
    dsimp [leafSliceWeight]; by_cases hT : T.leafCount = m <;> simp [hT, hm_le]

private lemma integrable_and_integral_of_equiv {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (e : β ≃ α)
    (f : α → ℝ) {w : β → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (hw : Summable w)
    (hmatch : ∀ b, P.real {e b} * f (e b) = w b) : Integrable f P ∧ ∫ a, f a ∂P = ∑' b, w b := by
  have hint : Integrable f P := by
    refine integrable_discrete_of_tsum_le P f (hw.comp_injective e.symm.injective) fun a ↦ ?_
    conv_lhs => rw [← e.apply_symm_apply a, Real.norm_of_nonneg (hf_nn _), hmatch]
    exact le_rfl
  refine ⟨hint, ?_⟩; rw [integral_countable hint, ← e.tsum_eq]
  exact tsum_congr fun b ↦ by rw [smul_eq_mul, hmatch]

private lemma pi_terminalTreeLaw_real_sum_leafCount_tsum (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j m : ℕ) :
    (∑' G : Fin j → OrderedTree, if ∑ r, (G r).leafCount = m then
      (Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ).real {G} else 0) =
      coeff m (leafSeries μ ^ j) := by
  rw [← pi_terminalTreeLaw_real_sum_leafCount_eq μ j m, measureReal_eq_tsum_ite]
  simp only [Set.mem_ofPred_eq]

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
      ∑ m ∈ Finset.Iic ℓ, (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          coeff (ℓ - m) (leafSeries μ ^ j) := by
  let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
  let Pj := Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ
  let σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 i
  let c := Fin.consEquiv fun _ : Fin (j + 1) ↦ OrderedTree
  let e := c.trans (Equiv.piCongrLeft' (fun _ : Fin (j + 1) ↦ OrderedTree) σ)
  have he_i : ∀ p, e p i = p.1 := fun p ↦ by
    change c p (σ.symm i) = p.1; rw [show σ.symm i = 0 by simp [σ]]; rfl
  have he_sum : ∀ p, ∑ r : Fin (j + 1), (e p r).leafCount =
      p.1.leafCount + ∑ r : Fin j, (p.2 r).leafCount := fun p ↦ by
    change ∑ r : Fin (j + 1), (c p (σ.symm r)).leafCount = _
    rw [Fintype.sum_equiv σ.symm (fun r ↦ (c p (σ.symm r)).leafCount)
      (fun r ↦ (c p r).leafCount) fun _ ↦ rfl, Fin.sum_univ_succ]; rfl
  have he_prob : ∀ p, Pj1.real {e p} = (terminalTreeLaw μ).real {p.1} * Pj.real {p.2} := fun p ↦ by
    dsimp [Pj1, Pj]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton]
    change ∏ r : Fin (j + 1), (terminalTreeLaw μ).real {c p (σ.symm r)} = _
    rw [Fintype.prod_equiv σ.symm (fun r ↦ (terminalTreeLaw μ).real {c p (σ.symm r)})
      (fun r ↦ (terminalTreeLaw μ).real {c p r}) fun _ ↦ rfl, Fin.prod_univ_succ]; rfl
  obtain ⟨hs, hsum⟩ := tsum_ite_leafSliceWeight_mul μ ℓ g hg_nn hg
    (fun G : Fin j → OrderedTree ↦ ∑ r, (G r).leafCount)
    (W := fun G ↦ Pj.real {G}) (fun _ ↦ measureReal_nonneg) (summable_real_singleton Pj)
  obtain ⟨hint, hint_eq⟩ := integrable_and_integral_of_equiv Pj1 e
    (fun F ↦ if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0)
    (fun F ↦ by split_ifs <;> [exact hg_nn _; exact le_rfl]) hs fun p ↦ by
      rw [he_prob, he_sum, he_i]; split_ifs <;> ring
  exact ⟨hint, hint_eq.trans (hsum.trans (Finset.sum_congr rfl fun m _ ↦ by
    rw [pi_terminalTreeLaw_real_sum_leafCount_tsum]))⟩

private lemma integrable_and_integral_pi_child_pair (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (i r : Fin (j + 2)) (hir : i ≠ r)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 2) → OrderedTree ↦
      if ∑ s : Fin (j + 2), (F s).leafCount = ℓ then g (F i) * g (F r) else 0)
      (Measure.pi fun _ ↦ terminalTreeLaw μ) ∧
    (∫ F : Fin (j + 2) → OrderedTree,
      (if ∑ s : Fin (j + 2), (F s).leafCount = ℓ then g (F i) * g (F r) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic (ℓ - a),
        (∫ T in {T : OrderedTree | T.leafCount = a}, g T ∂terminalTreeLaw μ) *
          (∫ T in {T : OrderedTree | T.leafCount = b}, g T ∂terminalTreeLaw μ) *
          coeff (ℓ - a - b) (leafSeries μ ^ j) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  let Pj := Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ
  let σ : Equiv.Perm (Fin (j + 2)) := Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i r)
  let c1 := Fin.consEquiv fun _ : Fin (j + 2) ↦ OrderedTree
  let c2 := Fin.consEquiv fun _ : Fin (j + 1) ↦ OrderedTree
  let e : OrderedTree × OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 2) → OrderedTree) :=
    ((Equiv.refl OrderedTree).prodCongr c2).trans
      (c1.trans (Equiv.piCongrLeft' (fun _ : Fin (j + 2) ↦ OrderedTree) σ))
  have hσ_i : σ.symm i = 0 := by
    change Equiv.swap 1 (Equiv.swap 0 i r) (Equiv.swap 0 i i) = 0; rw [Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) fun h ↦
      hir (by simpa using congrArg (Equiv.swap 0 i) h)
  have hσ_r : σ.symm r = 1 := Equiv.swap_apply_right _ _
  have he_i : ∀ q, e q i = q.1 := fun q ↦ by
    change c1 (q.1, c2 q.2) (σ.symm i) = q.1; rw [hσ_i]; rfl
  have he_r : ∀ q, e q r = q.2.1 := fun q ↦ by
    change c1 (q.1, c2 q.2) (σ.symm r) = q.2.1; rw [hσ_r]; rfl
  have he_sum : ∀ q, ∑ s : Fin (j + 2), (e q s).leafCount =
      q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) := fun q ↦ by
    change ∑ s : Fin (j + 2), (c1 (q.1, c2 q.2) (σ.symm s)).leafCount = _
    rw [Fintype.sum_equiv σ.symm (fun s ↦ (c1 (q.1, c2 q.2) (σ.symm s)).leafCount)
      (fun s ↦ (c1 (q.1, c2 q.2) s).leafCount) fun _ ↦ rfl, Fin.sum_univ_succ]
    simp [c1, c2, Fin.sum_univ_succ]
  have he_prob : ∀ q, Pj2.real {e q} =
      (terminalTreeLaw μ).real {q.1} * ((terminalTreeLaw μ).real {q.2.1} * Pj.real {q.2.2}) :=
    fun q ↦ by
      dsimp [Pj2, Pj]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton]
      change ∏ s : Fin (j + 2), (terminalTreeLaw μ).real {c1 (q.1, c2 q.2) (σ.symm s)} = _
      rw [Fintype.prod_equiv σ.symm
        (fun s ↦ (terminalTreeLaw μ).real {c1 (q.1, c2 q.2) (σ.symm s)})
        (fun s ↦ (terminalTreeLaw μ).real {c1 (q.1, c2 q.2) s}) fun _ ↦ rfl, Fin.prod_univ_succ]
      simp [c1, c2, Fin.prod_univ_succ]
  let W₂ : OrderedTree × (Fin j → OrderedTree) → ℝ :=
    fun p ↦ leafSliceWeight μ ℓ g p.1 * Pj.real {p.2}
  have hW₂_nn : ∀ p, 0 ≤ W₂ p := fun p ↦
    mul_nonneg (leafSliceWeight_nonneg hg_nn p.1) measureReal_nonneg
  have hW₂_sum : Summable W₂ := (summable_leafSliceWeight μ ℓ g hg_nn hg).mul_of_nonneg
    (summable_real_singleton Pj) (leafSliceWeight_nonneg hg_nn) (fun _ ↦ measureReal_nonneg)
  obtain ⟨hs, hsum⟩ := tsum_ite_leafSliceWeight_mul μ ℓ g hg_nn hg
    (fun p : OrderedTree × (Fin j → OrderedTree) ↦ p.1.leafCount + ∑ s, (p.2 s).leafCount)
    hW₂_nn hW₂_sum
  obtain ⟨hint, hint_eq⟩ := integrable_and_integral_of_equiv Pj2 e
    (fun F ↦ if ∑ s : Fin (j + 2), (F s).leafCount = ℓ then g (F i) * g (F r) else 0)
    (fun F ↦ by split_ifs <;> [exact mul_nonneg (hg_nn _) (hg_nn _); exact le_rfl]) hs fun q ↦ by
      rw [he_prob, he_sum, he_i, he_r]; dsimp [W₂, leafSliceWeight]
      by_cases htot : q.1.leafCount + (q.2.1.leafCount + ∑ s : Fin j, (q.2.2 s).leafCount) = ℓ
      · simp only [htot, show q.2.1.leafCount ≤ ℓ by omega, ↓reduceIte]; ring
      · simp [htot]
  refine ⟨hint, hint_eq.trans (hsum.trans (Finset.sum_congr rfl fun a ha ↦ ?_))⟩
  have ha_le := Finset.mem_Iic.mp ha
  have hcongr2 : (fun p : OrderedTree × (Fin j → OrderedTree) ↦
      if p.1.leafCount + ∑ s : Fin j, (p.2 s).leafCount = ℓ - a then W₂ p else 0) =
      fun p ↦ if p.1.leafCount + ∑ s : Fin j, (p.2 s).leafCount = ℓ - a then
        (terminalTreeLaw μ).real {p.1} * g p.1 * Pj.real {p.2} else 0 := by
    ext p; dsimp [W₂, leafSliceWeight]
    by_cases htot : p.1.leafCount + ∑ s : Fin j, (p.2 s).leafCount = ℓ - a
    · simp [htot, show p.1.leafCount ≤ ℓ by omega]
    · simp [htot]
  rw [hcongr2, (tsum_ite_leafSliceWeight_mul μ (ℓ - a) g hg_nn (fun m hm ↦ hg m (by omega))
    (fun G : Fin j → OrderedTree ↦ ∑ s, (G s).leafCount)
    (fun _ ↦ measureReal_nonneg) (summable_real_singleton Pj)).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [pi_terminalTreeLaw_real_sum_leafCount_tsum]; ring

private noncomputable def offspringDerivSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  ∑' j : ℕ, C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * leafSeries μ ^ j

private noncomputable def offspringSecondDerivSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  ∑' j : ℕ, C (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)) * leafSeries μ ^ j

private lemma coeff_derivative_tsum {ι : Type*} (f : ι → PowerSeries ℝ) (hf : Summable f)
    (n : ℕ) : coeff n (derivative (∑' i : ι, f i)) = ∑' i : ι, coeff n (derivative (f i)) := by
  have h1 := (hf.hasSum.map (coeff (n + 1))
    (PowerSeries.WithPiTopology.continuous_coeff ℝ (n + 1))).tsum_eq
  rw [coeff_derivative, ← h1, ← tsum_mul_right]
  exact tsum_congr fun i ↦ by rw [Function.comp_apply, coeff_derivative]

private lemma isUnit_constantCoeff_derivative_leafSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsUnit (constantCoeff (derivative (leafSeries μ))) := by
  have hleaf1 := leafProb_one_eq μ hp0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, coeff_leafSeries]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ hp0.ne' ?_
  have h0' : leafProb μ 1 = 0 := by simpa using h0
  rw [h0', mul_zero] at hleaf1; exact hleaf1.symm

private lemma offspringDerivSeries_eq_one_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    offspringDerivSeries μ = 1 - C (offspringProb μ 0) * (derivative (leafSeries μ))⁻¹ := by
  have hd_eq : derivative (leafSeries μ) = C (offspringProb μ 0) +
        offspringDerivSeries μ * derivative (leafSeries μ) := by
    ext n
    have h1 := congrArg (coeff n ∘ derivative) (leafSeries_eq μ hp0)
    dsimp only [Function.comp_apply] at h1
    rw [h1, map_add, Derivation.leibniz, derivative_C, smul_zero, add_zero,
      derivative_X, smul_eq_mul, mul_one, map_add]
    congr 1
    have hsum_c : Summable fun j : ℕ ↦ C (offspringProb μ (j + 1)) * leafSeries μ ^ (j + 1) := by
      simpa [pow_succ, mul_assoc] using
        (summable_C_mul_leafSeries_pow_nat μ fun j ↦ offspringProb μ (j + 1)).mul_right
          (leafSeries μ)
    rw [coeff_derivative_tsum _ hsum_c n]
    have h2 := (((summable_C_mul_leafSeries_pow_nat μ
      fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)).hasSum.mul_right
        (derivative (leafSeries μ))).map
      (coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)).tsum_eq
    refine (tsum_congr fun j ↦ ?_).trans h2; congr 1
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
      derivative_pow, Nat.add_sub_cancel, ← map_natCast C,
      ← mul_assoc, ← mul_assoc, mul_comm (C (offspringProb μ (j + 1))), ← map_mul C]
  have hmul : (1 - offspringDerivSeries μ) * derivative (leafSeries μ) =
      C (offspringProb μ 0) := by linear_combination hd_eq
  calc offspringDerivSeries μ = 1 - (1 - offspringDerivSeries μ) := by ring
    _ = 1 - ((1 - offspringDerivSeries μ) * derivative (leafSeries μ)) *
          (derivative (leafSeries μ))⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _
          (isUnit_constantCoeff_derivative_leafSeries μ hp0).ne_zero, mul_one]
    _ = 1 - C (offspringProb μ 0) * (derivative (leafSeries μ))⁻¹ := by
        rw [hmul]

private lemma offspringSecondDerivSeries_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    offspringSecondDerivSeries μ = C (offspringProb μ 0) *
        derivative (derivative (leafSeries μ)) * (derivative (leafSeries μ))⁻¹ ^ 3 := by
  let f' := derivative (leafSeries μ); let f'' := derivative f'
  have hf'_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hd_eq : f' = C (offspringProb μ 0) + offspringDerivSeries μ * f' := by
    have hinv : (1 - offspringDerivSeries μ) * f' = C (offspringProb μ 0) := by
      rw [offspringDerivSeries_eq_one_sub μ hp0, sub_sub_self, mul_assoc,
        PowerSeries.inv_mul_cancel _ hf'_unit.ne_zero, mul_one]
    linear_combination hinv
  have hdd_eq : f'' = offspringSecondDerivSeries μ * f' ^ 2 + offspringDerivSeries μ * f'' := by
    ext n
    have h1 := congrArg (coeff n ∘ derivative) hd_eq
    dsimp only [Function.comp_apply] at h1
    rw [h1, map_add, derivative_C, zero_add, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, add_comm (offspringDerivSeries μ * _)]
    congr 1
    have hd_od : derivative (offspringDerivSeries μ) = offspringSecondDerivSeries μ * f' := by
      ext m
      rw [offspringDerivSeries, coeff_derivative_tsum _ (summable_C_mul_leafSeries_pow_nat μ _) m,
        offspringSecondDerivSeries]
      have h2_has := ((summable_C_mul_leafSeries_pow_nat μ
        fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)).hasSum.mul_right
          f').map (coeff m) (PowerSeries.WithPiTopology.continuous_coeff ℝ m)
      have hstep_m : ∀ j : ℕ, coeff m (derivative
            (C (((j + 1 + 1 : ℕ) : ℝ) * offspringProb μ (j + 1 + 1)) * leafSeries μ ^ (j + 1))) =
          coeff m ((C (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
            offspringProb μ (j + 2)) * leafSeries μ ^ j) * f') := fun j ↦ by
        rw [Derivation.leibniz, derivative_C, smul_zero, add_zero,
          derivative_pow, Nat.add_sub_cancel, smul_eq_mul,
          ← map_natCast C, ← mul_assoc, ← mul_assoc, ← map_mul C]
        congr 2; push_cast; ring
      have hsum_dm : Summable fun j : ℕ ↦ coeff m (derivative
          (C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * leafSeries μ ^ j)) :=
        (summable_nat_add_iff 1).mp (h2_has.summable.congr fun j ↦ (hstep_m j).symm)
      rw [← h2_has.tsum_eq, hsum_dm.tsum_eq_zero_add]
      have h0 : coeff m (derivative (C
          (((0 + 1 : ℕ) : ℝ) * offspringProb μ (0 + 1)) * leafSeries μ ^ 0)) = 0 := by simp
      rw [h0, zero_add]; exact tsum_congr hstep_m
    rw [hd_od, sq]; ring
  have hmul : f'' * (C (offspringProb μ 0) * f'⁻¹) = offspringSecondDerivSeries μ * f' ^ 2 := by
    have hlin : f'' * (1 - offspringDerivSeries μ) = offspringSecondDerivSeries μ * f' ^ 2 := by
      linear_combination hdd_eq
    rwa [offspringDerivSeries_eq_one_sub μ hp0, sub_sub_self] at hlin
  calc offspringSecondDerivSeries μ
      = (offspringSecondDerivSeries μ * f' ^ 2) * (f'⁻¹) ^ 2 := by
          rw [mul_assoc, ← mul_pow,
            PowerSeries.mul_inv_cancel f' hf'_unit.ne_zero, one_pow, mul_one]
    _ = (f'' * (C (offspringProb μ 0) * f'⁻¹)) * (f'⁻¹) ^ 2 := by rw [← hmul]
    _ = C (offspringProb μ 0) * f'' * f'⁻¹ ^ 3 := by ring

private lemma jointSubtreeLeafExp_eq_inv_mul (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (t : ℕ) :
    mk (fun n ↦ jointSubtreeLeafExp μ n t) = C ((offspringProb μ 0)⁻¹ * leafProb μ t) *
        (X ^ t * derivative (leafSeries μ)) := by
  let D : PowerSeries ℝ := derivative (leafSeries μ)
  let R : PowerSeries ℝ := 1 - C (offspringProb μ 0) * D⁻¹
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hD_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hR0 : coeff 0 R = offspringProb μ 1 := by
    dsimp [R]; rw [← offspringDerivSeries_eq_one_sub μ hp0, offspringDerivSeries,
      ← ((summable_C_mul_leafSeries_pow_nat μ _).hasSum.map (coeff 0)
        (PowerSeries.WithPiTopology.continuous_coeff ℝ 0)).tsum_eq, tsum_eq_single 0]
    · simp
    · intro j hj; dsimp only [Function.comp_def]
      rw [coeff_C_mul,
        coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (Nat.pos_of_ne_zero hj), mul_zero]
  let J : PowerSeries ℝ := mk fun n ↦ jointSubtreeLeafExp μ n t
  have hJ_eq : J = C (leafProb μ t) * X ^ t + J * R := by
    ext n; rw [coeff_mk, map_add, coeff_C_mul_X_pow, coeff_mul,
      sum_antidiagonal_eq_Iic n (fun a b ↦ coeff a J * coeff b R)]
    rcases lt_trichotomy n t with hlt | heq | hgt
    · rw [jointSubtreeLeafExp_eq_zero_of_lt μ hlt, ite_eq_right hlt.ne, zero_add]
      symm; exact Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_Iic] at hm
        dsimp [J]; rw [coeff_mk, jointSubtreeLeafExp_eq_zero_of_lt μ (by omega), zero_mul]
    · subst heq
      rw [jointSubtreeLeafExp_self μ hp0 n, ite_eq_left rfl, Finset.Iic_eq_Icc,
        Finset.sum_eq_single n]
      · dsimp [J]; rw [coeff_mk, Nat.sub_self, hR0, jointSubtreeLeafExp_self μ hp0 n]
        field_simp [hp1]; ring
      · intro m hm hne; rw [Finset.mem_Icc] at hm; dsimp [J]
        rw [coeff_mk, jointSubtreeLeafExp_eq_zero_of_lt μ (lt_of_le_of_ne hm.2 hne), zero_mul]
      · intro hnot; simp at hnot
    · rw [jointSubtreeLeafExp_eq_sum μ hp0 hgt, ite_eq_right hgt.ne', zero_add]
      dsimp [J, R]; simp_rw [coeff_mk]
      refine Finset.sum_subset Finset.Icc_subset_Iic_self fun m hm hnot ↦ ?_
      rw [Finset.mem_Iic] at hm; rw [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt_m | hgt_m
      · rw [jointSubtreeLeafExp_eq_zero_of_lt μ hlt_m, zero_mul]
      · exact (not_lt_of_ge hm (not_le.mp hgt_m)).elim
  have hJ_prod : J * (C (offspringProb μ 0) * D⁻¹) = C (leafProb μ t) * X ^ t := by
    dsimp [R] at hJ_eq; rw [mul_sub, mul_one] at hJ_eq; linear_combination hJ_eq
  calc J = (J * (C (offspringProb μ 0) * D⁻¹)) * (D * C (offspringProb μ 0)⁻¹) := by
        rw [mul_assoc J, mul_assoc (C (offspringProb μ 0)), ← mul_assoc D⁻¹,
          PowerSeries.inv_mul_cancel _ hD_unit.ne_zero, one_mul, ← map_mul,
          mul_inv_cancel₀ hp0.ne', map_one, mul_one]
    _ = C ((offspringProb μ 0)⁻¹ * leafProb μ t) * (X ^ t * D) := by
        rw [hJ_prod, map_mul]; ring

private lemma integrableOn_leafCount_eq (μ : Measure ℕ) (m : ℕ) (f : OrderedTree → ℝ)
    (hf : Integrable (fun T : OrderedTree ↦ if T.leafCount = m then f T else 0)
      (terminalTreeLaw μ)) :
    IntegrableOn f {T : OrderedTree | T.leafCount = m} (terminalTreeLaw μ) := by
  have hind : ({T : OrderedTree | T.leafCount = m}).indicator f =
      fun T ↦ if T.leafCount = m then f T else 0 := by ext T; simp [Set.indicator]
  rwa [← integrable_indicator_iff .of_discrete, hind]

private lemma integral_ite_leafCount_eq (μ : Measure ℕ) (m : ℕ) (f : OrderedTree → ℝ) :
    (∫ T : OrderedTree, if T.leafCount = m then f T else 0 ∂terminalTreeLaw μ) =
      ∫ T in {T : OrderedTree | T.leafCount = m}, f T ∂terminalTreeLaw μ := by
  rw [← integral_indicator .of_discrete]; congr 1; ext T; simp [Set.indicator]

private lemma subtree_second_factorial_branch_zero (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (t n : ℕ)
    (hg1_int : ∀ m, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.subtreeLeafCount t : ℝ) else 0) (terminalTreeLaw μ))
    (hg2_int : ∀ m, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)
      else 0) (terminalTreeLaw μ)) :
    offspringProb μ 1 • (∫ F : Fin 1 → OrderedTree, (if (OrderedTree.node 1 F).leafCount = n then
          ((OrderedTree.node 1 F).subtreeLeafCount t : ℝ) *
            (((OrderedTree.node 1 F).subtreeLeafCount t : ℝ) - 1) else 0)
          ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      (if n = t then 2 * offspringProb μ 1 * jointSubtreeLeafExp μ t t else 0) +
        offspringProb μ 1 * ∫ T in {T : OrderedTree | T.leafCount = n},
          ((T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)) ∂terminalTreeLaw μ := by
  by_cases hp1_0 : offspringProb μ 1 = 0
  · simp [hp1_0]
  · let P1 := Measure.pi fun _ : Fin 1 ↦ terminalTreeLaw μ
    let e1 : OrderedTree ≃ (Fin 1 → OrderedTree) := (Equiv.funUnique (Fin 1) OrderedTree).symm
    let Φ : OrderedTree → ℝ := fun T ↦
      if T.leafCount = n then (T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1) else 0
    let A : OrderedTree → ℝ := fun T ↦
      if n = t then 2 * (if T.leafCount = t then (T.subtreeLeafCount t : ℝ) else 0) else 0
    have hnode_int : Integrable (fun F : Fin 1 → OrderedTree ↦ Φ (OrderedTree.node 1 F)) P1 :=
      integrable_branch_node μ hp0 0
        (lt_of_le_of_ne (offspringProb_nonneg μ 1) (Ne.symm hp1_0)) (hg2_int n)
    have hsplit : (fun T : OrderedTree ↦ Φ (OrderedTree.node 1 (e1 T))) = fun T ↦ A T + Φ T := by
      ext T; dsimp [Φ, A]
      rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _),
        OrderedTree.subtreeLeafCount_node, OrderedTree.leafCount_node,
        ite_eq_right (Nat.succ_ne_zero _)]
      simp only [Fin.sum_univ_one, e1, Equiv.funUnique_symm_apply]
      by_cases hnt : n = t
      · subst hnt; by_cases hL : T.leafCount = n <;> [simp [hL]; simp [hL]]; ring
      · by_cases hL : T.leafCount = n <;> simp [hL, hnt]
    have hint_a : Integrable A (terminalTreeLaw μ) := by
      by_cases hnt : n = t
      · simp only [A, hnt, ↓reduceIte]; exact (hg1_int t).const_mul 2
      · simp [A, hnt]
    have hcomp1 : (∫ F : Fin 1 → OrderedTree, Φ (OrderedTree.node 1 F) ∂P1) =
        ∫ T : OrderedTree, (A T + Φ T) ∂terminalTreeLaw μ := by
      rw [← hsplit, integral_countable hnode_int,
        integral_countable (hsplit ▸ hint_a.add (hg2_int n)), ← e1.tsum_eq]
      exact tsum_congr fun T ↦ by
        dsimp [P1]; rw [pi_terminalTreeLaw_real_singleton, Fin.prod_univ_one]; rfl
    change offspringProb μ 1 • (∫ F : Fin 1 → OrderedTree, Φ (OrderedTree.node 1 F) ∂P1) = _
    rw [smul_eq_mul, hcomp1, integral_add hint_a (hg2_int n), mul_add]; congr 1
    · by_cases hnt : n = t <;>
        simp [A, hnt, integral_const_mul, integral_ite_leafCount_eq, jointSubtreeLeafExp_def]
      ring
    · rw [integral_ite_leafCount_eq]

private lemma subtree_second_factorial_node_succ (t n j' : ℕ) (F : Fin (j' + 2) → OrderedTree) :
    (if (OrderedTree.node (j' + 2) F).leafCount = n then
      ((OrderedTree.node (j' + 2) F).subtreeLeafCount t : ℝ) *
        (((OrderedTree.node (j' + 2) F).subtreeLeafCount t : ℝ) - 1) else 0) =
      (∑ i : Fin (j' + 2), if ∑ s : Fin (j' + 2), (F s).leafCount = n then
        ((F i).subtreeLeafCount t : ℝ) * (((F i).subtreeLeafCount t : ℝ) - 1) else 0) +
      ∑ ir : Fin (j' + 2) × Fin (j' + 2), if ir.1 ≠ ir.2 then
        (if ∑ s : Fin (j' + 2), (F s).leafCount = n then
          ((F ir.1).subtreeLeafCount t : ℝ) * ((F ir.2).subtreeLeafCount t : ℝ) else 0) else 0 := by
  rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _),
    OrderedTree.subtreeLeafCount_node, OrderedTree.leafCount_node,
    ite_eq_right (Nat.succ_ne_zero _)]
  by_cases hL : ∑ s : Fin (j' + 2), (F s).leafCount = n
  · simp only [hL, ↓reduceIte]
    by_cases hnt : n = t
    · have hkill : ∀ i : Fin (j' + 2), (F i).subtreeLeafCount t = 0 := fun i ↦ by
        let i' : Fin (j' + 2) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne : i ≠ i' := fun h ↦ by
          have hv := congrArg Fin.val h; by_cases hi0 : (i : ℕ) = 0 <;> simp [i', hi0] at hv
        have h2 := Finset.add_le_sum (f := fun r : Fin (j' + 2) ↦ (F r).leafCount)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hne
        have hpos := (F i').leafCount_pos
        exact (F i).subtreeLeafCount_eq_zero_of_gt (by omega)
      simp [hnt, hkill]
    · simp only [hnt, ↓reduceIte, zero_add, Nat.cast_sum, Fintype.sum_prod_type]
      let a : Fin (j' + 2) → ℝ := fun i ↦ ((F i).subtreeLeafCount t : ℝ)
      have hrow : ∀ i : Fin (j' + 2), (∑ r : Fin (j' + 2), if i ≠ r then a i * a r else 0) =
            a i * (∑ r : Fin (j' + 2), a r) - a i ^ 2 := fun i ↦ by
        have h1 := Finset.add_sum_erase Finset.univ (fun r ↦ if i ≠ r then a i * a r else 0)
          (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun r ↦ a i * a r) (Finset.mem_univ i)
        have her : ∑ r ∈ Finset.univ.erase i, (if i ≠ r then a i * a r else 0) =
            ∑ r ∈ Finset.univ.erase i, a i * a r :=
          Finset.sum_congr rfl fun r hr ↦ ite_eq_left (Finset.mem_erase.mp hr).1.symm
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, her, ← Finset.mul_sum] at h1 h2
        linarith [show a i * a i = a i ^ 2 by ring]
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp [a]
      have hdiff : ∑ i : Fin (j' + 2), (((F i).subtreeLeafCount t : ℝ) *
          (((F i).subtreeLeafCount t : ℝ) - 1) - ((F i).subtreeLeafCount t : ℝ) ^ 2) =
          -∑ i : Fin (j' + 2), ((F i).subtreeLeafCount t : ℝ) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Finset.sum_sub_distrib] at hdiff; linarith
  · simp [hL]

private lemma coeff_mul_Iic (f g : PowerSeries ℝ) (n : ℕ) : coeff n (f * g) =
      ∑ m ∈ Finset.Iic n, coeff m f * coeff (n - m) g := by
  rw [coeff_mul, sum_antidiagonal_eq_Iic n
    (fun a b ↦ coeff a f * coeff b g)]

private lemma subtree_second_factorial_branch_succ (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (t n j' : ℕ)
    (hg1_int : ∀ m, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.subtreeLeafCount t : ℝ) else 0) (terminalTreeLaw μ))
    (hg2_int : ∀ m, Integrable (fun T : OrderedTree ↦
      if T.leafCount = m then (T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)
      else 0) (terminalTreeLaw μ)) :
    let G1 : PowerSeries ℝ := mk fun m ↦ jointSubtreeLeafExp μ m t
    let G2 : PowerSeries ℝ := mk fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m},
        ((T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)) ∂terminalTreeLaw μ
    offspringProb μ (j' + 2) • (∫ F : Fin (j' + 2) → OrderedTree,
        (if (OrderedTree.node (j' + 2) F).leafCount = n then
          ((OrderedTree.node (j' + 2) F).subtreeLeafCount t : ℝ) *
            (((OrderedTree.node (j' + 2) F).subtreeLeafCount t : ℝ) - 1) else 0)
          ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      offspringProb μ (j' + 2) * (((j' + 2 : ℕ) : ℝ) * coeff n (G2 * leafSeries μ ^ (j' + 1))) +
      offspringProb μ (j' + 2) * (((j' + 2 : ℕ) : ℝ) * ((j' + 1 : ℕ) : ℝ) *
        coeff n (G1 ^ 2 * leafSeries μ ^ j')) := by
  intro G1 G2; let Pj2 := Measure.pi fun _ : Fin (j' + 2) ↦ terminalTreeLaw μ
  have hg2_nn : ∀ T : OrderedTree,
      0 ≤ (T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1) := fun T ↦ by
    rcases Nat.eq_zero_or_pos (T.subtreeLeafCount t) with h0 | hpos
    · simp [h0]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hpos))
  have hc2 : ∀ i : Fin (j' + 2), Integrable (fun F : Fin (j' + 2) → OrderedTree ↦
        if ∑ s : Fin (j' + 2), (F s).leafCount = n then
          ((F i).subtreeLeafCount t : ℝ) * (((F i).subtreeLeafCount t : ℝ) - 1) else 0) Pj2 ∧
      (∫ F : Fin (j' + 2) → OrderedTree, (if ∑ s : Fin (j' + 2), (F s).leafCount = n then
          ((F i).subtreeLeafCount t : ℝ) * (((F i).subtreeLeafCount t : ℝ) - 1) else 0) ∂Pj2) =
        coeff n (G2 * leafSeries μ ^ (j' + 1)) := fun i ↦ by
    have h := integrable_and_integral_pi_child_i μ (j' + 1) n
      (fun T ↦ (T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)) hg2_nn i
      fun m _ ↦ hg2_int m
    refine ⟨h.1, h.2.trans ?_⟩
    rw [coeff_mul_Iic]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [G2]; rw [coeff_mk]
  have hpair : ∀ ir : Fin (j' + 2) × Fin (j' + 2),
      Integrable (fun F : Fin (j' + 2) → OrderedTree ↦ if ir.1 ≠ ir.2 then
        (if ∑ s : Fin (j' + 2), (F s).leafCount = n then
          ((F ir.1).subtreeLeafCount t : ℝ) * ((F ir.2).subtreeLeafCount t : ℝ) else 0) else 0)
        Pj2 ∧
      (∫ F : Fin (j' + 2) → OrderedTree, (if ir.1 ≠ ir.2 then
        (if ∑ s : Fin (j' + 2), (F s).leafCount = n then
          ((F ir.1).subtreeLeafCount t : ℝ) * ((F ir.2).subtreeLeafCount t : ℝ) else 0) else 0)
          ∂Pj2) = if ir.1 ≠ ir.2 then coeff n (G1 ^ 2 * leafSeries μ ^ j') else 0 := by
    intro ir; by_cases hir : ir.1 ≠ ir.2
    · have h := integrable_and_integral_pi_child_pair μ j' n (fun T ↦ (T.subtreeLeafCount t : ℝ))
        (fun _ ↦ Nat.cast_nonneg _) ir.1 ir.2 hir (fun m _ ↦ hg1_int m)
      simp only [ite_eq_left hir]; refine ⟨h.1, h.2.trans ?_⟩
      rw [sq, mul_assoc, coeff_mul_Iic]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [coeff_mul_Iic G1 (leafSeries μ ^ j') (n - a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        dsimp [G1]; simp_rw [coeff_mk, jointSubtreeLeafExp_def]; ring
    · simp [hir]
  simp_rw [subtree_second_factorial_node_succ]
  rw [smul_eq_mul, integral_add (integrable_finset_sum_discrete _ _ _ fun i _ ↦ (hc2 i).1)
      (integrable_finset_sum_discrete _ _ _ fun ir _ ↦ (hpair ir).1),
    ← integral_finset_sum_discrete _ _ _ fun i _ ↦ (hc2 i).1,
    ← integral_finset_sum_discrete _ _ _ fun ir _ ↦ (hpair ir).1]
  simp_rw [fun i ↦ (hc2 i).2, fun ir ↦ (hpair ir).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin (j' + 2), (∑ r : Fin (j' + 2), if i ≠ r then
        coeff n (G1 ^ 2 * leafSeries μ ^ j') else 0) =
      ((j' + 1 : ℕ) : ℝ) * coeff n (G1 ^ 2 * leafSeries μ ^ j') := fun i ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun r : Fin (j' + 2) ↦ i ≠ r) = Finset.univ.erase i by
        ext r; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]; push_cast; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact second factorial moment of $X_T(t)$ on $\{L = \ell\}$ for $1 \le t \le \ell$:
$$\mathbb{E}[X_T(t)(X_T(t) - 1)\mathbf{1}_{\{L = \ell\}}] =
\frac{2 p_1}{p_0(1 - p_1)}\mathbb{P}(L = t)(\ell - t + 1)\mathbb{P}(L = \ell - t + 1) +
\mathbf{1}_{\{2t \le \ell\}}\frac{1}{p_0^2}\mathbb{P}(L = t)^2
(\ell - 2t + 2)(\ell - 2t + 1)\mathbb{P}(L = \ell - 2t + 2).$$ -/
theorem exp_subtreeLeafCount_mul_sub_one_inter_leafCount_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) : (∫ T in {T : OrderedTree | T.leafCount = ℓ},
      ((T.subtreeLeafCount t : ℝ) * ((T.subtreeLeafCount t : ℝ) - 1)) ∂terminalTreeLaw μ) =
      (2 * offspringProb μ 1 / (offspringProb μ 0 * (1 - offspringProb μ 1))) *
        leafProb μ t * (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1)) + if 2 * t ≤ ℓ then
          (1 / offspringProb μ 0 ^ 2) * leafProb μ t ^ 2 *
            (((ℓ - 2 * t + 2 : ℕ) : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - 2 * t + 2))
        else 0 := by
  let P := terminalTreeLaw μ; let p₀ := offspringProb μ 0; let p₁ := offspringProb μ 1
  let xSub : OrderedTree → ℝ := fun T ↦ (T.subtreeLeafCount t : ℝ); let f := leafSeries μ
  let g1 : ℕ → ℝ := fun m ↦ jointSubtreeLeafExp μ m t
  let g2 : ℕ → ℝ := fun m ↦ ∫ T in {T : OrderedTree | T.leafCount = m}, xSub T * (xSub T - 1) ∂P
  let G1 : PowerSeries ℝ := mk g1; let G2 : PowerSeries ℝ := mk g2
  have hg1_int : ∀ m, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then xSub T else 0) P :=
    fun m ↦ integrable_if_leafCount_eq_subtreeLeafCount μ hp0 m t
  have hg2_int : ∀ m, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = m then xSub T * (xSub T - 1) else 0) P := fun m ↦ by
    have hsub : (fun T : OrderedTree ↦ if T.leafCount = m then xSub T * (xSub T - 1) else 0) =
        fun T ↦ (if T.leafCount = m then xSub T ^ 2 else 0) -
          (if T.leafCount = m then xSub T else 0) := by ext T; split_ifs <;> ring
    rw [hsub]; exact (integrable_if_leafCount_eq_subtreeLeafCount_sq μ hp0 m t).sub (hg1_int m)
  have hG2_eq : G2 = C (2 * p₁ * g1 t) * X ^ t +
      G2 * offspringDerivSeries μ + G1 ^ 2 * offspringSecondDerivSeries μ := by
    ext n; dsimp [G2]; rw [coeff_mk]
    let Φ : OrderedTree → ℝ := fun T ↦ if T.leafCount = n then xSub T * (xSub T - 1) else 0
    have hleaf0 : Φ OrderedTree.leaf = 0 := by
      dsimp [Φ, xSub]; split_ifs
      · rcases eq_or_ne t 1 with rfl | ht1
        · have : OrderedTree.leaf.subtreeLeafCount 1 = 1 := rfl; simp [this]
        · rw [OrderedTree.leaf.subtreeLeafCount_eq_zero_of_gt (by simp; omega)]; simp
      · rfl
    have hterm : ∀ j : ℕ, offspringProb μ (j + 1) • (∫ F : Fin (j + 1) → OrderedTree,
        Φ (OrderedTree.node (j + 1) F) ∂Measure.pi fun _ ↦ P) =
        (if j = 0 then (if n = t then 2 * p₁ * g1 t else 0) else 0) +
          offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) * coeff n (G2 * f ^ j)) +
          (if j = 0 then 0 else offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) * ((j : ℕ) : ℝ) *
            coeff n (G1 ^ 2 * f ^ (j - 1)))) := fun j ↦ by
      cases j with
      | zero => simpa [g2, g1, G2, Φ, xSub, P, p₁] using
          subtree_second_factorial_branch_zero μ hp0 t n hg1_int hg2_int
      | succ j' =>
        have hbr := subtree_second_factorial_branch_succ μ t n j' hg1_int hg2_int
        dsimp only [g1, g2, G1, G2, Φ, xSub, P, f]; simpa [add_assoc] using hbr
    dsimp [g2, Φ, xSub, P, p₁] at hleaf0 hterm ⊢
    rw [← integral_ite_leafCount_eq μ n, integral_terminalTreeLaw_branch μ hp0 _ (hg2_int n),
      hleaf0, smul_zero, zero_add, tsum_congr fun j ↦ by rw [smul_eq_mul, hterm j]]
    have hs1 := (hasSum_mul_tsum_C_mul_leafSeries_pow μ G2
      (fun j ↦ offspringProb μ (j + 1) * ((j + 1 : ℕ) : ℝ)) n).tsum_eq
    have hs3 := (hasSum_mul_tsum_C_mul_leafSeries_pow μ (G1 ^ 2)
      (fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)) n).tsum_eq
    have hsum0 : Summable fun j : ℕ ↦ if j = 0 then (if n = t then 2 * p₁ * g1 t else 0) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp at hj; simp [hj]
    have hsum1 : Summable fun j : ℕ ↦ offspringProb μ (j + 1) *
        (((j + 1 : ℕ) : ℝ) * coeff n (G2 * f ^ j)) := ((hasSum_mul_tsum_C_mul_leafSeries_pow μ G2
      (fun j ↦ offspringProb μ (j + 1) * ((j + 1 : ℕ) : ℝ)) n).summable).congr fun j ↦ by ring
    have hsum3 : Summable fun j : ℕ ↦ if j = 0 then (0 : ℝ) else offspringProb μ (j + 1) *
        (((j + 1 : ℕ) : ℝ) * ((j : ℕ) : ℝ) * coeff n (G1 ^ 2 * f ^ (j - 1))) := by
      rw [← summable_nat_add_iff 1]; exact ((hasSum_mul_tsum_C_mul_leafSeries_pow μ (G1 ^ 2)
        (fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 2)) n).summable).congr
        fun j ↦ by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
    rw [((hsum0.hasSum.add hsum1.hasSum).add hsum3.hasSum).tsum_eq,
      tsum_eq_single 0 (fun j hj ↦ by simp [hj]), ite_eq_left rfl,
      hsum3.tsum_eq_zero_add, ite_eq_left rfl, zero_add, map_add, map_add, coeff_C_mul_X_pow]
    congr 1
    · congr 1; rw [offspringDerivSeries]; simp_rw [mul_comm (((_ : ℕ) : ℝ)) (offspringProb μ _)]
      rw [← hs1]; exact tsum_congr fun j ↦ by ring
    · rw [offspringSecondDerivSeries, ← hs3]; exact tsum_congr fun j ↦ by
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  let f' := derivative f; let f'' := derivative f'
  have hf'_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hp1_ne : 1 - p₁ ≠ 0 := by
    have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  have hlin : G2 * (C p₀ * f'⁻¹) = C (2 * p₁ * g1 t) * X ^ t +
      (C (p₀⁻¹ * leafProb μ t) * (X ^ t * f')) ^ 2 * (C p₀ * f'' * f'⁻¹ ^ 3) := by
    have h1 : G2 * (1 - offspringDerivSeries μ) =
        C (2 * p₁ * g1 t) * X ^ t + G1 ^ 2 * offspringSecondDerivSeries μ := by
      linear_combination hG2_eq
    rwa [offspringDerivSeries_eq_one_sub μ hp0, sub_sub_self, offspringSecondDerivSeries_eq μ hp0,
      show G1 = C (p₀⁻¹ * leafProb μ t) * (X ^ t * f') from
        jointSubtreeLeafExp_eq_inv_mul μ hp0 t] at h1
  have hG2_sol : G2 = C (2 * p₁ / (p₀ * (1 - p₁)) * leafProb μ t) * (X ^ t * f') +
      C ((1 / p₀ ^ 2) * leafProb μ t ^ 2) * (X ^ (2 * t) * f'') := by
    have hmul := congrArg (· * (C p₀⁻¹ * f')) hlin
    have hinv_L : G2 * (C p₀ * f'⁻¹) * (C p₀⁻¹ * f') = G2 :=
      (by ring : _ = G2 * ((C p₀ * C p₀⁻¹) * (f'⁻¹ * f'))).trans (by
        rw [← map_mul, mul_inv_cancel₀ hp0.ne', map_one,
          PowerSeries.inv_mul_cancel f' hf'_unit.ne_zero, mul_one, mul_one])
    have hc1 : (2 * p₁ * g1 t) * p₀⁻¹ = 2 * p₁ / (p₀ * (1 - p₁)) * leafProb μ t := by
      dsimp [g1, p₀, p₁]; rw [jointSubtreeLeafExp_self μ hp0 t]; field_simp [hp0.ne', hp1_ne]
    have hD3 : f' ^ 2 * (f'⁻¹ ^ 3 * f') = 1 := (by ring : _ = (f' * f'⁻¹) ^ 3).trans
      (by rw [PowerSeries.mul_inv_cancel f' hf'_unit.ne_zero, one_pow])
    have hpow : (X ^ t * f') ^ 2 = X ^ (2 * t) * f' ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm t 2]
    rw [hinv_L, add_mul] at hmul; rw [hmul]; congr 1
    · exact (by ring : _ = (C (2 * p₁ * g1 t) * C p₀⁻¹) * (X ^ t * f')).trans
        (by rw [← map_mul, hc1])
    · exact (by rw [mul_pow, hpow]; ring : _ = (C (p₀⁻¹ * leafProb μ t) ^ 2 * C p₀ * C p₀⁻¹) *
        (X ^ (2 * t) * f'') * (f' ^ 2 * (f'⁻¹ ^ 3 * f'))).trans (by
          rw [← map_pow, ← map_mul, ← map_mul,
            show (p₀⁻¹ * leafProb μ t) ^ 2 * p₀ * p₀⁻¹ = (1 / p₀ ^ 2) * leafProb μ t ^ 2 by
              field_simp [hp0.ne'], hD3, mul_one])
  have hcoeff := congrArg (coeff ℓ) hG2_sol; dsimp only [G2] at hcoeff; rw [coeff_mk] at hcoeff
  change g2 ℓ = _; rw [hcoeff, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', ite_eq_left htl,
    coeff_X_pow_mul']; dsimp [f', f'', f, xSub, p₀, p₁]; rw [coeff_derivative, coeff_leafSeries]
  congr 1; · push_cast; ring
  split_ifs with h2t
  · rw [coeff_derivative, coeff_derivative, coeff_leafSeries,
      show ℓ - 2 * t + 1 + 1 = ℓ - 2 * t + 2 by omega]; push_cast; ring
  · rw [mul_zero]

private lemma div_mul_sqrt_le_inv_sq {A c x : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hx : 0 < x)
    {y : ℝ} (hxy : x ≤ y) : (A / (x * Real.sqrt x)) / (c * Real.sqrt y) ≤ (A / c) / x ^ 2 := by
  have hsq := Real.mul_self_sqrt hx.le
  calc (A / (x * Real.sqrt x)) / (c * Real.sqrt y) ≤ (A / (x * Real.sqrt x)) / (c * Real.sqrt x) :=
        by gcongr
    _ = (A / c) / x ^ 2 := by
        field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne', hc.ne']; nlinarith [hsq, hA]

/-- Uniform $O(t^{-2})$ bound on the conditional second moment of $X_T(t)/V(T)$ given $L = \ell$:
for all $q \ge q_0$ ($\ell = d q + 1$) and $1 \le t \le \ell$,
$\mathbb{E}[(X_T(t)/V(T))^2 \mid L = \ell] \le C / t^2$. -/
theorem exists_bound_condExp_subtreeLeafCount_div_vertexCount_sq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : ∃ C > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ t : ℕ,
      1 ≤ t → t ≤ walkPeriod (auxWalkMeasure μ) * q + 1 →
      let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
      condExpGivenLeaves μ
          (fun T ↦ ((T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ)) ^ 2) ℓ ≤
        C / (t : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, C₀, hC₀, q₀, hup, hlo⟩ := exists_leafProb_bounds μ hp0 h2
  let P := terminalTreeLaw μ; let p₀ := offspringProb μ 0; let p₁ := offspringProb μ 1
  have hp1 : 0 < 1 - p₁ := sub_pos.mpr ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0)
  let C : ℝ :=
    C₀ ^ 2 / (p₀ * c₀) + 2 * p₁ * C₀ ^ 2 / (p₀ * (1 - p₁) * c₀) + C₀ ^ 3 / (p₀ ^ 2 * c₀)
  have hC_pos : 0 < C := by
    have h2' : 0 ≤ 2 * p₁ * C₀ ^ 2 / (p₀ * (1 - p₁) * c₀) := div_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (offspringProb_nonneg μ 1)) (sq_nonneg C₀)) (by positivity)
    linarith [(by positivity : 0 < C₀ ^ 2 / (p₀ * c₀)),
      (by positivity : 0 < C₀ ^ 3 / (p₀ ^ 2 * c₀))]
  refine ⟨C, hC_pos, q₀, fun q hq t ht htl ↦ ?_⟩
  dsimp only; let ℓ := walkPeriod (auxWalkMeasure μ) * q + 1
  let xSub : OrderedTree → ℝ := fun T ↦ (T.subtreeLeafCount t : ℝ)
  let m := ℓ - t + 1; let A := leafProb μ t * ((m : ℝ) * leafProb μ m)
  let D := (ℓ : ℝ) ^ 2 * leafProb μ ℓ
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hleaf_lo : c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ leafProb μ ℓ := by
    simpa only [ℓ, rpow_three_halves_eq_mul_sqrt hℓ_rpos] using hlo q hq
  have hle_on : ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      (xSub T / (T.vertexCount : ℝ)) ^ 2 ∂P ≤
      (∫ T in {T : OrderedTree | T.leafCount = ℓ}, xSub T ^ 2 ∂P) / (ℓ : ℝ) ^ 2 := by
    have hint1 : IntegrableOn (fun T : OrderedTree ↦ (xSub T / (T.vertexCount : ℝ)) ^ 2)
        {T : OrderedTree | T.leafCount = ℓ} P :=
      (integrableOn_const (C := 1) (hs := measure_ne_top _ _)).mono' .of_discrete
        (Eventually.of_forall fun T ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (by positivity) (div_le_one_of_le₀
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)))
    have hint2 : IntegrableOn (fun T : OrderedTree ↦ xSub T ^ 2 / (ℓ : ℝ) ^ 2)
        {T : OrderedTree | T.leafCount = ℓ} P := integrableOn_leafCount_eq μ ℓ _ (by
      have heq : (fun T : OrderedTree ↦ if T.leafCount = ℓ then xSub T ^ 2 / (ℓ : ℝ) ^ 2 else 0) =
          fun T ↦ (if T.leafCount = ℓ then xSub T ^ 2 else 0) / (ℓ : ℝ) ^ 2 := by
        ext T; split_ifs <;> simp
      rw [heq]; exact (integrable_if_leafCount_eq_subtreeLeafCount_sq μ hp0 ℓ t).div_const _)
    rw [← integral_div]; refine setIntegral_mono_on hint1 hint2 .of_discrete fun T hT ↦ ?_
    rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hℓ_rpos.le (by exact_mod_cast (hT ▸ T.leafCount_le_vertexCount)) 2)
  have hsq_split : ∫ T in {T : OrderedTree | T.leafCount = ℓ}, xSub T ^ 2 ∂P =
      (∫ T in {T : OrderedTree | T.leafCount = ℓ}, xSub T * (xSub T - 1) ∂P) +
      jointSubtreeLeafExp μ ℓ t := by
    have hsub1 := integrableOn_leafCount_eq μ ℓ (fun T ↦ xSub T * (xSub T - 1)) (by
      have heq : (fun T : OrderedTree ↦ if T.leafCount = ℓ then xSub T * (xSub T - 1) else 0) =
          fun T ↦ (if T.leafCount = ℓ then xSub T ^ 2 else 0) -
            (if T.leafCount = ℓ then xSub T else 0) := by ext T; split_ifs <;> ring
      rw [heq]; exact (integrable_if_leafCount_eq_subtreeLeafCount_sq μ hp0 ℓ t).sub
        (integrable_if_leafCount_eq_subtreeLeafCount μ hp0 ℓ t))
    rw [jointSubtreeLeafExp_def, ← integral_add hsub1
      (integrableOn_leafCount_eq μ ℓ _ (integrable_if_leafCount_eq_subtreeLeafCount μ hp0 ℓ t))]
    exact setIntegral_congr_fun .of_discrete fun T _ ↦ by ring
  have hm_bound : (m : ℝ) * leafProb μ m ≤ C₀ := by
    have h1 := hup m (by dsimp [m]; omega); rw [rpow_three_halves_eq_mul_sqrt hm_rpos] at h1
    have hge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [m]; omega : 1 ≤ m))
    exact (mul_le_mul_of_nonneg_left h1 hm_rpos.le).trans ((by
      field_simp [hm_rpos.ne', (Real.sqrt_pos.mpr hm_rpos).ne'] :
      (m : ℝ) * (C₀ / ((m : ℝ) * Real.sqrt (m : ℝ))) = C₀ / Real.sqrt (m : ℝ)).le.trans
      ((div_le_div_of_nonneg_left hC₀.le zero_lt_one hge1).trans_eq (div_one C₀)))
  have hlt_bound : leafProb μ t ≤ C₀ / ((t : ℝ) * Real.sqrt (t : ℝ)) := by
    simpa only [rpow_three_halves_eq_mul_sqrt ht_rpos] using hup t ht
  have hjoint_eq : jointSubtreeLeafExp μ ℓ t = p₀⁻¹ * A := by
    have hcoeff := congrArg (coeff ℓ) (jointSubtreeLeafExp_eq_inv_mul μ hp0 t)
    rw [coeff_mk, coeff_C_mul, coeff_X_pow_mul', ite_eq_left htl, coeff_derivative,
      coeff_leafSeries] at hcoeff; dsimp [A, m, p₀]; rw [hcoeff]; push_cast; ring
  have hdenom_lo : c₀ * Real.sqrt (ℓ : ℝ) ≤ D := by
    have hsq := Real.mul_self_sqrt hℓ_rpos.le
    exact (by field_simp [hℓ_rpos.ne', (Real.sqrt_pos.mpr hℓ_rpos).ne']; nlinarith :
      c₀ * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) ^ 2 * (c₀ / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hleaf_lo (sq_nonneg _))
  have hprod_lt : A ≤ C₀ ^ 2 / ((t : ℝ) * Real.sqrt (t : ℝ)) := (mul_le_mul hlt_bound hm_bound
    (mul_nonneg (Nat.cast_nonneg _) (leafProb_nonneg μ _)) (by positivity)).trans_eq (by ring)
  have hterm_lin : ∀ {α : ℝ}, 0 ≤ α → (α * A) / D ≤ (α * C₀ ^ 2 / c₀) / (t : ℝ) ^ 2 :=
    fun {α} hα ↦ (div_le_div₀ (by positivity) ((mul_le_mul_of_nonneg_left hprod_lt hα).trans_eq
      (by ring)) (by positivity) hdenom_lo).trans
      (div_mul_sqrt_le_inv_sq (by positivity) hc₀ ht_rpos (by exact_mod_cast htl))
  have hterm3 : (if 2 * t ≤ ℓ then (1 / p₀ ^ 2) * leafProb μ t ^ 2 *
        (((ℓ - 2 * t + 2 : ℕ) : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ) *
          leafProb μ (ℓ - 2 * t + 2)) else 0) / D ≤
      (C₀ ^ 3 / (p₀ ^ 2 * c₀)) / (t : ℝ) ^ 2 := by
    by_cases h2t : 2 * t ≤ ℓ
    · simp only [h2t, ↓reduceIte]; let k := ℓ - 2 * t + 2
      have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_leaf : leafProb μ k ≤ C₀ / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        simpa only [rpow_three_halves_eq_mul_sqrt hk_rpos] using hup k (by dsimp [k]; omega)
      have hfac_k : (k : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ) * leafProb μ k ≤
          C₀ * Real.sqrt (ℓ : ℝ) := by
        have h1 : (k : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ) * leafProb μ k ≤
            (k : ℝ) * (k : ℝ) * (C₀ / ((k : ℝ) * Real.sqrt (k : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (by dsimp [k]; omega :
            ℓ - 2 * t + 1 ≤ k)) hk_rpos.le) hk_leaf (leafProb_nonneg μ k) (by positivity)
        have h2' : (k : ℝ) * (k : ℝ) * (C₀ / ((k : ℝ) * Real.sqrt (k : ℝ))) =
            C₀ * Real.sqrt (k : ℝ) := by
          have hsq := Real.mul_self_sqrt hk_rpos.le
          field_simp [hk_rpos.ne', (Real.sqrt_pos.mpr hk_rpos).ne']; nlinarith
        exact (h1.trans_eq h2').trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp [k]; omega : k ≤ ℓ))) hC₀.le)
      have hlt_sq : leafProb μ t ^ 2 ≤ C₀ ^ 2 / (t : ℝ) ^ 2 := by
        have h1 : leafProb μ t ^ 2 ≤ C₀ ^ 2 / (t : ℝ) ^ 3 := (pow_le_pow_left₀
          (leafProb_nonneg μ t) hlt_bound 2).trans_eq
          (by rw [div_pow, mul_pow, Real.sq_sqrt ht_rpos.le]; ring)
        have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg C₀) (by positivity) (by nlinarith))
      have hnum : (1 / p₀ ^ 2) * leafProb μ t ^ 2 *
          (((k : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ)) * leafProb μ k) ≤
          (C₀ ^ 3 / p₀ ^ 2) * Real.sqrt (ℓ : ℝ) / (t : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul hlt_sq hfac_k (mul_nonneg (mul_nonneg hk_rpos.le
          (Nat.cast_nonneg _)) (leafProb_nonneg μ k)) (by positivity))
          (by positivity : 0 ≤ 1 / p₀ ^ 2)).trans_eq' (by ring) |>.trans_eq (by ring)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hdenom_lo).trans_eq (by
        field_simp [hp0.ne', hc₀.ne', (Real.sqrt_pos.mpr hℓ_rpos).ne', ht_rpos.ne'])
    · simp only [h2t, ↓reduceIte, zero_div]; positivity
  calc condExpGivenLeaves μ
        (fun T ↦ ((T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ)) ^ 2) ℓ
      = (leafProb μ ℓ)⁻¹ * ∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (xSub T / (T.vertexCount : ℝ)) ^ 2 ∂P := condExpGivenLeaves_def _ _ _
    _ ≤ (leafProb μ ℓ)⁻¹ * ((∫ T in {T : OrderedTree | T.leafCount = ℓ}, xSub T ^ 2 ∂P) /
          (ℓ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hle_on (inv_nonneg.mpr (leafProb_nonneg μ ℓ))
    _ = ((2 * p₁ / (p₀ * (1 - p₁))) * A) / D + (if 2 * t ≤ ℓ then (1 / p₀ ^ 2) * leafProb μ t ^ 2 *
            (((ℓ - 2 * t + 2 : ℕ) : ℝ) * ((ℓ - 2 * t + 1 : ℕ) : ℝ) *
              leafProb μ (ℓ - 2 * t + 2)) else 0) / D + (p₀⁻¹ * A) / D := by
        rw [hsq_split, exp_subtreeLeafCount_mul_sub_one_inter_leafCount_eq μ hp0 ht htl, hjoint_eq]
        dsimp [A, m, D]; ring
    _ ≤ C / (t : ℝ) ^ 2 := by
        have h1 := hterm_lin (inv_nonneg.mpr hp0.le)
        have h2' := hterm_lin (div_nonneg (mul_nonneg zero_le_two (offspringProb_nonneg μ 1))
          (by positivity) : 0 ≤ 2 * p₁ / (p₀ * (1 - p₁)))
        exact (add_le_add (add_le_add h2' hterm3) h1).trans_eq (by
          dsimp [C, p₀, p₁]; field_simp [hp0.ne', hp1.ne', hc₀.ne', ht_rpos.ne']; ring)

end Papers.arxiv_2305_03690
