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

public import PaperLib.Probability.GeneratingFunction.Complex
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2305_03690.TreeModel

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Leaf Generating Series and Functional Equations `(1)` and `(1.1)`

Formalizes the leaf-count generating power series, complex generating function, functional
equation `(1)`, and implicit derivative identities `(1.1)` for Boris Pittel, "Counting subtrees
of the branching process tree by the number of leaves" (`arXiv:2305.03690v1`, Sections 1 and 2):

1. **Leaf generating series & root-branching recursion**: `leafSeries`, `coeff_leafSeries`,
   `constantCoeff_leafSeries`, `leafProb_branch_eq`, and `leafSeries_eq`.
2. **Complex leaf generating function & equations `(1)`, `(1.1)`**: `complexLeafGenFun`,
   `hasSum_complexLeafGenFun`, `complexLeafGenFun_eq`, `analyticAt_complexLeafGenFun`,
   `deriv_complexLeafGenFun_zero`, `eq_1_1_first`, and `eq_1_1_second`.

## Main declarations

- `Papers.arxiv_2305_03690.leafSeries`, `Papers.arxiv_2305_03690.leafProb_branch_eq`,
  `Papers.arxiv_2305_03690.leafSeries_eq`.
- `Papers.arxiv_2305_03690.complexLeafGenFun`,
  `Papers.arxiv_2305_03690.hasSum_complexLeafGenFun`,
  `Papers.arxiv_2305_03690.complexLeafGenFun_eq`,
  `Papers.arxiv_2305_03690.analyticAt_complexLeafGenFun`,
  `Papers.arxiv_2305_03690.deriv_complexLeafGenFun_zero`,
  `Papers.arxiv_2305_03690.eq_1_1_first`, `Papers.arxiv_2305_03690.eq_1_1_second`.

## Source correspondence

- `main.tex` Section 1 (`\eqref{1}`, line 110) and Section 2
  (`\eqref{1.1}`, lines 159–162).

## Formalization notes

None in the declarations of this module (see `Counterexamples.lean` and `README.md`
(`## Formalization Notes`) for the double-factorial index in `\eqref{1.05}` and the $(1 - p_1)$
prefactor in Lemma 1).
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

private lemma measureReal_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (S : Set α)
    [DecidablePred (· ∈ S)] :
    P.real S = ∑' x : α, if x ∈ S then P.real {x} else 0 := by
  have hint : Integrable (fun _ : α ↦ (1 : ℝ)) P := integrable_const (1 : ℝ)
  have h1 := integral_countable (hint.indicator (hs := .of_discrete) (s := S))
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma setIntegral_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (S : Set α)
    [DecidablePred (· ∈ S)] (f : α → ℝ) (hf : Integrable (fun x ↦ if x ∈ S then f x else 0) P) :
    ∫ x in S, f x ∂P = ∑' x : α, if x ∈ S then P.real {x} * f x else 0 := by
  have hind : S.indicator f = fun x ↦ if x ∈ S then f x else 0 := by ext x; simp [Set.indicator]
  have h1 := integral_countable (hind ▸ hf)
  rw [integral_indicator .of_discrete] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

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

private lemma tsum_prod_ite_eq {α β : Type*}
    (f : α → ℕ) (g : β → ℕ) {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (hw₁_nn : ∀ a, 0 ≤ w₁ a) (hw₂_nn : ∀ b, 0 ≤ w₂ b) (ℓ : ℕ) :
    (∑' p : α × β, if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ,
        (∑' a : α, if f a = m then w₁ a else 0) *
          (∑' b : β, if g b = ℓ - m then w₂ b else 0) := by
  have hterm : ∀ p : α × β, (if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ, (if f p.1 = m then w₁ p.1 else 0) *
        (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun p ↦ by
    by_cases htot : f p.1 + g p.2 = ℓ
    · rw [ite_eq_left htot, Finset.sum_eq_single (f p.1)]
      · simp [show g p.2 = ℓ - f p.1 by omega]
      · intro m _ hne; simp [hne.symm]
      · intro hnot; rw [Finset.mem_Iic] at hnot; omega
    · rw [ite_eq_right htot]; symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_Iic] at hm
      by_cases hm' : f p.1 = m
      · simp [hm', show g p.2 ≠ ℓ - m by omega]
      · simp [hm']
  have hs1 : ∀ m : ℕ, Summable fun a : α ↦ if f a = m then w₁ a else 0 := fun m ↦
    hw₁.of_nonneg_of_le (fun a ↦ by split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact hw₁_nn a])
  have hs2 : ∀ m : ℕ, Summable fun b : β ↦ if g b = ℓ - m then w₂ b else 0 := fun m ↦
    hw₂.of_nonneg_of_le (fun b ↦ by split_ifs <;> [exact hw₂_nn b; exact le_rfl])
      (fun b ↦ by split_ifs <;> [exact le_rfl; exact hw₂_nn b])
  have hprod : ∀ m : ℕ, Summable fun p : α × β ↦
      (if f p.1 = m then w₁ p.1 else 0) * (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun m ↦
    (hs1 m).mul_of_nonneg (hs2 m)
      (fun a ↦ by dsimp; split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun b ↦ by dsimp; split_ifs <;> [exact hw₂_nn b; exact le_rfl])
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun m _ ↦ hprod m]
  exact Finset.sum_congr rfl fun m _ ↦ ((hs1 m).tsum_mul_tsum (hs2 m) (hprod m)).symm

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma node_succ_injective :
    Function.Injective (fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      OrderedTree.node (p.1 + 1) p.2) := by
  rintro ⟨j₁, F₁⟩ ⟨j₂, F₂⟩ heq
  have hout := congrArg (fun T : OrderedTree ↦ T.outDegree []) heq
  simp only [OrderedTree.outDegree_node_nil] at hout
  obtain rfl : j₁ = j₂ := Nat.succ.inj hout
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
  refine integrable_discrete_of_tsum_le _ _ hs fun F ↦ le_of_eq ?_
  dsimp [Function.comp_def]
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0, OrderedTree.vertices_node,
    ProbabilityTheory.gwTreeWeight_treeBranch μ fun i ↦ (F i).isTree, offspringProb_def,
    pi_terminalTreeLaw_real_singleton]
  simp_rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0]
  rw [← mul_assoc (μ.real {j + 1})⁻¹, ← mul_assoc (μ.real {j + 1})⁻¹,
    inv_mul_cancel₀ (by simpa [offspringProb_def] using hpj.ne'), one_mul]

/-! ### 1. Leaf Generating Series and Functional Equations -/

/-- Formal power series $f(X) = \sum_{\ell = 0}^\infty \mathbb{P}(L = \ell) X^\ell$ of the
terminal Galton–Watson leaf-count distribution. -/
@[expose] noncomputable def leafSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (leafProb μ)

/-- Definitional unfolding of `leafSeries`. -/
theorem leafSeries_def (μ : Measure ℕ) :
    leafSeries μ = PowerSeries.mk (leafProb μ) := rfl

/-- The `ℓ`-th coefficient of `leafSeries μ` is `leafProb μ ℓ`. -/
@[simp, grind =]
theorem coeff_leafSeries (μ : Measure ℕ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (leafSeries μ) = leafProb μ ℓ :=
  PowerSeries.coeff_mk ℓ (leafProb μ)

/-- The constant coefficient of `leafSeries μ` is `0`. -/
@[simp, grind =]
theorem constantCoeff_leafSeries (μ : Measure ℕ) :
    PowerSeries.constantCoeff (leafSeries μ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_leafSeries, leafProb_zero]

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
      (fun _ ↦ measureReal_nonneg) ℓ, pow_succ, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic (f := fun m r ↦
        PowerSeries.coeff m (leafSeries μ ^ k) * PowerSeries.coeff r (leafSeries μ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := measureReal_eq_tsum_ite Pk {a : Fin k → OrderedTree | ∑ i, (a i).leafCount = m}
    have h2 := measureReal_eq_tsum_ite (terminalTreeLaw μ) {b : OrderedTree | b.leafCount = ℓ - m}
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [← h1, ← h2, ih m, ← leafProb_def, coeff_leafSeries]

/-- Root-branching recursion for the leaf-count probabilities $\mathbb{P}(L = \ell)$ (`\eqref{1}`
in coefficient form). -/
theorem leafProb_branch_eq (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (ℓ : ℕ) :
    leafProb μ ℓ =
      (if ℓ = 1 then offspringProb μ 0 else 0) +
        ∑' j : ℕ, offspringProb μ (j + 1) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1)) := by
  let Φ : OrderedTree → ℝ := ({T : OrderedTree | T.leafCount = ℓ}).indicator fun _ ↦ (1 : ℝ)
  have hbr := integral_terminalTreeLaw_branch μ hp0 Φ
    ((integrable_const (1 : ℝ)).indicator (hs := .of_discrete))
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
    ← leafProb_def] at hbr
  refine hbr.trans (congrArg₂ (· + ·) ?_ (tsum_congr fun j ↦ ?_))
  · dsimp [Φ]; by_cases h1 : ℓ = 1 <;> simp [h1, eq_comm]
  · have hset : (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F)) =
        ({F : Fin (j + 1) → OrderedTree | ∑ i : Fin (j + 1), (F i).leafCount = ℓ}).indicator
          fun _ ↦ (1 : ℝ) := by
      ext F
      simp only [Φ, Set.indicator, Set.mem_ofPred_eq, OrderedTree.leafCount_node,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    simp only [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      pi_terminalTreeLaw_real_sum_leafCount_eq μ (j + 1) ℓ]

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

private lemma summable_C_mul_leafSeries_pow (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * leafSeries μ ^ (j + 1) := by
  simpa [pow_succ, mul_assoc] using (summable_C_mul_leafSeries_pow_nat μ c).mul_right (leafSeries μ)

private lemma coeff_tsum_C_mul_leafSeries_pow (μ : Measure ℕ) (c : ℕ → ℝ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ (j + 1)) =
      ∑' j : ℕ, c j * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1)) := by
  have h1 := ((summable_C_mul_leafSeries_pow μ c).hasSum.map
    (PowerSeries.coeff ℓ) (PowerSeries.WithPiTopology.continuous_coeff ℝ ℓ)).tsum_eq.symm
  simpa [PowerSeries.coeff_C_mul] using h1

private lemma hasSum_mul_tsum_C_mul_leafSeries_pow (μ : Measure ℕ) (S : PowerSeries ℝ)
    (c : ℕ → ℝ) (n : ℕ) :
    HasSum (fun j : ℕ ↦ c j * PowerSeries.coeff n (S * leafSeries μ ^ j))
      (PowerSeries.coeff n (S * ∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j)) := by
  have hs := ((summable_C_mul_leafSeries_pow_nat μ c).hasSum.mul_left S).map
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)
  exact hs.congr_fun fun j ↦ by
    dsimp only [Function.comp_def]; rw [mul_left_comm S, PowerSeries.coeff_C_mul]

/-- Formal power series functional equation $f(X) = p_0 X + \sum_{j \ge 1} p_j f(X)^j$
(`\eqref{1}`). -/
theorem leafSeries_eq (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) :
    leafSeries μ =
      PowerSeries.C (offspringProb μ 0) * PowerSeries.X +
        ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ (j + 1) := by
  ext ℓ
  rw [coeff_leafSeries, leafProb_branch_eq μ hp0 ℓ, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, mul_ite, mul_one, mul_zero, coeff_tsum_C_mul_leafSeries_pow]

/-- Complex leaf probability generating function $f(z) = \sum_{\ell = 0}^\infty \mathbb{P}(L = \ell)
z^\ell$. -/
@[expose] noncomputable def complexLeafGenFun (μ : Measure ℕ) (z : ℂ) : ℂ :=
  ∑' ℓ : ℕ, ((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ

/-- Definitional unfolding of `complexLeafGenFun`. -/
theorem complexLeafGenFun_def (μ : Measure ℕ) (z : ℂ) :
    complexLeafGenFun μ z = ∑' ℓ : ℕ, ((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ := rfl

private noncomputable def leafCountLaw (μ : Measure ℕ) : Measure ℕ :=
  (terminalTreeLaw μ).map OrderedTree.leafCount

private lemma leafCountLaw_real_singleton (μ : Measure ℕ) (ℓ : ℕ) :
    (leafCountLaw μ).real {ℓ} = leafProb μ ℓ := by
  rw [leafCountLaw, Measure.real,
    Measure.map_apply .of_discrete (measurableSet_singleton ℓ), leafProb_def, Measure.real]; rfl

private instance instIsProbabilityMeasureLeafCountLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (leafCountLaw μ) :=
  ⟨by rw [leafCountLaw, Measure.map_apply .of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma complexLeafGenFun_eq_complexPgf (μ : Measure ℕ) (z : ℂ) :
    complexLeafGenFun μ z = Combinatorics.Analytic.complexPgf (leafCountLaw μ) z := by
  simp [complexLeafGenFun_def, Combinatorics.Analytic.complexPgf_def, leafCountLaw_real_singleton]

/-- Evaluation `complexLeafGenFun μ 0 = 0`. -/
@[simp]
theorem complexLeafGenFun_zero (μ : Measure ℕ) : complexLeafGenFun μ 0 = 0 := by
  rw [complexLeafGenFun_eq_complexPgf, complexPgf_zero, leafCountLaw_real_singleton, leafProb_zero,
    Complex.ofReal_zero]

/-- On the closed unit disk `‖z‖ ≤ 1`, the defining series of `complexLeafGenFun μ z` is
summable. -/
theorem hasSum_complexLeafGenFun (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun ℓ : ℕ ↦ ((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ) (complexLeafGenFun μ z) := by
  simpa [complexLeafGenFun_eq_complexPgf, leafCountLaw_real_singleton] using
    hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one (leafCountLaw μ) hz)

private lemma norm_complexLeafGenFun_le_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexLeafGenFun μ z‖ ≤ 1 := by
  rw [complexLeafGenFun_eq_complexPgf]; exact norm_complexPgf_le_one (leafCountLaw μ) hz

private lemma norm_complexLeafGenFun_lt_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] {z : ℂ} (hz : ‖z‖ < 1) :
    ‖complexLeafGenFun μ z‖ < 1 := by
  rw [complexLeafGenFun_eq_complexPgf]
  refine norm_complexPgf_lt_one_of_norm_lt_one ?_ hz
  have hcompl : (Set.Ici (1 : ℕ))ᶜ = ({0} : Set ℕ) := by ext k; simp
  have hadd := measureReal_add_measureReal_compl (μ := leafCountLaw μ) (s := Set.Ici 1)
    measurableSet_Ici
  rw [probReal_univ, hcompl, leafCountLaw_real_singleton, leafProb_zero] at hadd; linarith

private lemma coeff_leafSeries_pow_nonneg (μ : Measure ℕ) (k ℓ : ℕ) :
    0 ≤ PowerSeries.coeff ℓ (leafSeries μ ^ k) := by
  induction k generalizing ℓ with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun ab _ ↦ by
      rw [coeff_leafSeries]; exact mul_nonneg (ih ab.1) (leafProb_nonneg μ ab.2)

private lemma summable_real_coeff_leafSeries_pow_mul_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    Summable fun ℓ : ℕ ↦ PowerSeries.coeff ℓ (leafSeries μ ^ k) * r ^ ℓ := by
  induction k with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ by simp [Finset.mem_singleton.not.mp hℓ]
  | succ k ih =>
    have hb : Summable fun ℓ : ℕ ↦ leafProb μ ℓ * r ^ ℓ := by
      simpa [leafCountLaw_real_singleton, Real.norm_of_nonneg hr0] using
        summable_norm_pow_of_norm_le_one (leafCountLaw μ) (z := (r : ℂ))
          (by simpa [Real.norm_of_nonneg hr0])
    let e_anti : (Σ ℓ : ℕ, Finset.antidiagonal ℓ) ≃ ℕ × ℕ :=
      { toFun := fun p ↦ p.2.1
        invFun := fun ab ↦ ⟨ab.1 + ab.2, ⟨ab, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := by
          rintro ⟨ℓ, ⟨a, b⟩, hab⟩
          have hl : a + b = ℓ := Finset.mem_antidiagonal.mp hab
          subst hl; rfl
        right_inv := fun _ ↦ rfl }
    have hprod : Summable fun ℓ : ℕ ↦ ∑ ab ∈ Finset.antidiagonal ℓ,
        (PowerSeries.coeff ab.1 (leafSeries μ ^ k) * r ^ ab.1) * (leafProb μ ab.2 * r ^ ab.2) := by
      refine ((e_anti.summable_iff.mpr (ih.mul_of_nonneg hb
        (fun _ ↦ mul_nonneg (coeff_leafSeries_pow_nonneg μ k _) (pow_nonneg hr0 _))
        (fun _ ↦ mul_nonneg (leafProb_nonneg μ _) (pow_nonneg hr0 _)))).sigma).congr fun ℓ ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal ℓ) fun ab ↦
        (PowerSeries.coeff ab.1 (leafSeries μ ^ k) * r ^ ab.1) * (leafProb μ ab.2 * r ^ ab.2)
    refine hprod.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (coeff_leafSeries_pow_nonneg μ (k + 1) _) (pow_nonneg hr0 _)) fun ℓ ↦ ?_
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    rw [← hab, pow_add, coeff_leafSeries]; ring_nf; exact le_rfl

private lemma summable_coeff_leafSeries_pow_mul_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun ℓ : ℕ ↦ ‖((PowerSeries.coeff ℓ (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ ℓ‖ := by
  refine (summable_real_coeff_leafSeries_pow_mul_pow μ k (norm_nonneg z) hz).congr fun ℓ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_leafSeries_pow_nonneg μ k ℓ),
    norm_pow]

private lemma tsum_coeff_leafSeries_pow_mul_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ]
    (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑' ℓ : ℕ, ((PowerSeries.coeff ℓ (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ ℓ) =
      complexLeafGenFun μ z ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0]
    · simp
    · intro ℓ hℓ; simp [hℓ]
  | succ k ih =>
    have hsum_1 : Summable fun ℓ : ℕ ↦ ‖((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ‖ := by
      simpa [pow_one, coeff_leafSeries] using summable_coeff_leafSeries_pow_mul_pow μ 1 hz
    let e_anti : (Σ ℓ : ℕ, Finset.antidiagonal ℓ) ≃ ℕ × ℕ :=
      { toFun := fun p ↦ p.2.1
        invFun := fun ab ↦ ⟨ab.1 + ab.2, ⟨ab, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := by
          rintro ⟨ℓ, ⟨a, b⟩, hab⟩
          have hl : a + b = ℓ := Finset.mem_antidiagonal.mp hab
          subst hl; rfl
        right_inv := fun _ ↦ rfl }
    have hsum_norm_pair : Summable fun p : ℕ × ℕ ↦
        ‖(((PowerSeries.coeff p.1 (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ p.1) *
          (((leafProb μ p.2 : ℝ) : ℂ) * z ^ p.2)‖ := by
      refine ((summable_coeff_leafSeries_pow_mul_pow μ k hz).mul_of_nonneg hsum_1
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
      simp
    have hsum_pair : Summable fun p : ℕ × ℕ ↦
        (((PowerSeries.coeff p.1 (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ p.1) *
          (((leafProb μ p.2 : ℝ) : ℂ) * z ^ p.2) :=
      hsum_norm_pair.of_norm
    have hprod :=
      tsum_mul_tsum_of_summable_norm (summable_coeff_leafSeries_pow_mul_pow μ k hz) hsum_1
    rw [ih, (hasSum_complexLeafGenFun μ hz).tsum_eq, ← pow_succ, ← e_anti.tsum_eq] at hprod
    have hsigma :
        (∑' c : Σ ℓ : ℕ, Finset.antidiagonal ℓ,
          (((PowerSeries.coeff (e_anti c).1 (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ (e_anti c).1) *
            (((leafProb μ (e_anti c).2 : ℝ) : ℂ) * z ^ (e_anti c).2)) =
        ∑' ℓ : ℕ, ∑ ab ∈ Finset.antidiagonal ℓ,
          (((PowerSeries.coeff ab.1 (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ ab.1) *
            (((leafProb μ ab.2 : ℝ) : ℂ) * z ^ ab.2) := by
      refine ((e_anti.summable_iff.mpr hsum_pair).tsum_sigma'
        fun _ ↦ (hasSum_fintype _).summable).trans (tsum_congr fun ℓ ↦ ?_)
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal ℓ) fun ab ↦
        (((PowerSeries.coeff ab.1 (leafSeries μ ^ k) : ℝ) : ℂ) * z ^ ab.1) *
          (((leafProb μ ab.2 : ℝ) : ℂ) * z ^ ab.2)
    refine (tsum_congr fun ℓ ↦ ?_).trans (hprod.trans hsigma).symm
    rw [pow_succ, PowerSeries.coeff_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    rw [← hab, pow_add, coeff_leafSeries, Complex.ofReal_mul]; ring

private lemma tsum_real_coeff_leafSeries_pow_mul_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ]
    (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    (∑' ℓ : ℕ, PowerSeries.coeff ℓ (leafSeries μ ^ k) * r ^ ℓ) =
      (∑' ℓ : ℕ, leafProb μ ℓ * r ^ ℓ) ^ k := by
  have hz : ‖(r : ℂ)‖ ≤ 1 := by simpa [Real.norm_of_nonneg hr0]
  have h1 := congrArg Complex.re (tsum_coeff_leafSeries_pow_mul_pow μ k hz)
  rw [Complex.re_tsum (summable_coeff_leafSeries_pow_mul_pow μ k hz).of_norm] at h1
  have hfz : complexLeafGenFun μ (r : ℂ) = ((∑' ℓ : ℕ, leafProb μ ℓ * r ^ ℓ : ℝ) : ℂ) := by
    rw [complexLeafGenFun_def, Complex.ofReal_tsum]; exact tsum_congr fun ℓ ↦ by norm_cast
  have hre : (∑' ℓ : ℕ, (((PowerSeries.coeff ℓ (leafSeries μ ^ k) : ℝ) : ℂ) * (r : ℂ) ^ ℓ).re) =
      ∑' ℓ : ℕ, PowerSeries.coeff ℓ (leafSeries μ ^ k) * r ^ ℓ := tsum_congr fun ℓ ↦ by norm_cast
  rw [hre, hfz, ← Complex.ofReal_pow, Complex.ofReal_re] at h1; exact h1

private lemma hasSum_eval_tsum_C_mul_leafSeries_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ]
    {c : ℕ → ℝ} (hc_nn : ∀ j, 0 ≤ c j) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hc_sum : Summable fun j : ℕ ↦ c j * (∑' ℓ : ℕ, leafProb μ ℓ * ‖z‖ ^ ℓ) ^ j) :
    HasSum
      (fun ℓ : ℕ ↦
        ((PowerSeries.coeff ℓ (∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j) : ℝ) : ℂ) * z ^ ℓ)
      (∑' j : ℕ, ((c j : ℝ) : ℂ) * complexLeafGenFun μ z ^ j) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((c p.2 : ℝ) : ℂ) * ((PowerSeries.coeff p.1 (leafSeries μ ^ p.2) : ℝ) : ℂ) * z ^ p.1
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ =
      c p.2 * PowerSeries.coeff p.1 (leafSeries μ ^ p.2) * ‖z‖ ^ p.1 := fun p ↦ by
    dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hc_nn p.2), Real.norm_of_nonneg (coeff_leafSeries_pow_nonneg μ p.2 p.1),
      norm_pow]
  have hF_sum_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
    change Summable fun p : ℕ × ℕ ↦ ‖F (p.2, p.1)‖
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun j ↦ by simpa [hF_norm, mul_assoc] using
        (summable_real_coeff_leafSeries_pow_mul_pow μ j (norm_nonneg z) hz).mul_left (c j),
      hc_sum.congr fun j ↦ ?_⟩
    simp_rw [hF_norm, mul_assoc]
    rw [tsum_mul_left, tsum_real_coeff_leafSeries_pow_mul_pow μ j (norm_nonneg z) hz]
  have hcol : ∀ ℓ : ℕ, HasSum (fun j : ℕ ↦ F (ℓ, j))
      (((PowerSeries.coeff ℓ
        (∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j) : ℝ) : ℂ) * z ^ ℓ) := fun ℓ ↦ by
    have hc_coeff := ((summable_C_mul_leafSeries_pow_nat μ c).hasSum).map
      (PowerSeries.coeff ℓ) (PowerSeries.WithPiTopology.continuous_coeff ℝ ℓ)
    simp only [Function.comp_def, PowerSeries.coeff_C_mul] at hc_coeff
    simpa [F, mul_assoc] using
      (hc_coeff.map Complex.ofRealCLM Complex.ofRealCLM.continuous).mul_right (z ^ ℓ)
  have hrow : ∀ j : ℕ, HasSum (fun ℓ : ℕ ↦ F (ℓ, j))
      (((c j : ℝ) : ℂ) * complexLeafGenFun μ z ^ j) := fun j ↦ by
    have h1 := (summable_coeff_leafSeries_pow_mul_pow μ j hz).of_norm.hasSum.const_smul
      ((c j : ℝ) : ℂ)
    rw [tsum_coeff_leafSeries_pow_mul_pow μ j hz] at h1; simpa [F, mul_assoc] using h1
  have hcol_summ : Summable fun ℓ : ℕ ↦ ∑' j : ℕ, F (ℓ, j) :=
    (((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hF_sum_norm).sigma).of_norm_bounded fun ℓ ↦
      norm_tsum_le_tsum_norm (hF_sum_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
  have hswap : (∑' ℓ : ℕ, ∑' j : ℕ, F (ℓ, j)) =
      ∑' j : ℕ, ((c j : ℝ) : ℂ) * complexLeafGenFun μ z ^ j := by
    rw [← hF_sum_norm.of_norm.tsum_prod' fun ℓ ↦ (hcol ℓ).summable,
      ← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    change ∑' c : ℕ × ℕ, (F ∘ Equiv.prodComm ℕ ℕ) c = _
    rw [(hF_sum_norm.of_norm.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod' fun j ↦
      (hrow j).summable]
    exact tsum_congr fun j ↦ (hrow j).tsum_eq
  rw [← hswap]; exact hcol_summ.hasSum.congr_fun fun ℓ ↦ (hcol ℓ).tsum_eq.symm

/-- Functional equation `\eqref{1}` for the complex leaf generating function on `‖z‖ ≤ 1`:
$f(z) = \sum_{j \ge 1} p_j f(z)^j + p_0 z$. -/
theorem complexLeafGenFun_eq (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexLeafGenFun μ z =
      ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * complexLeafGenFun μ z ^ (j + 1) +
        ((offspringProb μ 0 : ℝ) : ℂ) * z := by
  let c : ℕ → ℝ := fun j ↦ if j = 0 then 0 else offspringProb μ j
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by dsimp [c]; split_ifs <;> simp [offspringProb_nonneg]
  have hr_sum : Summable fun ℓ : ℕ ↦ leafProb μ ℓ * ‖z‖ ^ ℓ := by
    simpa [pow_one, coeff_leafSeries] using
      summable_real_coeff_leafSeries_pow_mul_pow μ 1 (norm_nonneg z) hz
  have hr_le : 0 ≤ (∑' ℓ : ℕ, leafProb μ ℓ * ‖z‖ ^ ℓ) ∧
      (∑' ℓ : ℕ, leafProb μ ℓ * ‖z‖ ^ ℓ) ≤ 1 :=
    ⟨tsum_nonneg fun ℓ ↦ mul_nonneg (leafProb_nonneg μ ℓ) (pow_nonneg (norm_nonneg z) ℓ),
      (hr_sum.tsum_le_tsum (fun ℓ ↦ mul_le_of_le_one_right (leafProb_nonneg μ ℓ)
        (pow_le_one₀ (norm_nonneg z) hz)) (hasSum_leafProb_eq_one μ).summable).trans_eq
        (hasSum_leafProb_eq_one μ).tsum_eq⟩
  have hc_sum : Summable fun j : ℕ ↦ c j * (∑' ℓ : ℕ, leafProb μ ℓ * ‖z‖ ^ ℓ) ^ j := by
    refine (hasSum_offspringProb μ).summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hc_nn j) (pow_nonneg hr_le.1 j)) fun j ↦ ?_
    have hcj : c j ≤ offspringProb μ j := by dsimp [c]; split_ifs <;> simp [offspringProb_nonneg]
    exact (mul_le_mul_of_nonneg_right hcj (pow_nonneg hr_le.1 j)).trans
      (mul_le_of_le_one_right (offspringProb_nonneg μ j) (pow_le_one₀ hr_le.1 hr_le.2))
  have heval := hasSum_eval_tsum_C_mul_leafSeries_pow μ hc_nn hz hc_sum
  have hseries_eq : (∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j) =
      ∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) * leafSeries μ ^ (j + 1) := by
    rw [(summable_C_mul_leafSeries_pow_nat μ c).tsum_eq_zero_add]; simp [c]
  have hrhs_eq : (∑' j : ℕ, ((c j : ℝ) : ℂ) * complexLeafGenFun μ z ^ j) =
      ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * complexLeafGenFun μ z ^ (j + 1) := by
    have hsum_cC : Summable fun j : ℕ ↦ ((c j : ℝ) : ℂ) * complexLeafGenFun μ z ^ j := by
      refine hc_sum.of_norm_bounded fun j ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn j), norm_pow]
      have hnorm_le : ‖complexLeafGenFun μ z‖ ≤ ∑' ℓ : ℕ, leafProb μ ℓ * ‖z‖ ^ ℓ :=
        (norm_tsum_le_tsum_norm ((summable_coeff_leafSeries_pow_mul_pow μ 1 hz).congr fun ℓ ↦ by
          simp)).trans_eq (tsum_congr fun ℓ ↦ by simp [Real.norm_of_nonneg (leafProb_nonneg μ ℓ)])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le j) (hc_nn j)
    rw [hsum_cC.tsum_eq_zero_add]; simp [c]
  rw [hseries_eq, hrhs_eq] at heval
  have hsum_x : HasSum (fun ℓ : ℕ ↦ ((if ℓ = 1 then offspringProb μ 0 else 0 : ℝ) : ℂ) * z ^ ℓ)
      (((offspringProb μ 0 : ℝ) : ℂ) * z) := by
    simpa using (hasSum_single (1 : ℕ) fun ℓ hℓ ↦ by simp [hℓ] :
      HasSum (fun ℓ : ℕ ↦ ((if ℓ = 1 then offspringProb μ 0 else 0 : ℝ) : ℂ) * z ^ ℓ)
        (((if (1 : ℕ) = 1 then offspringProb μ 0 else 0 : ℝ) : ℂ) * z ^ 1))
  have htot := hsum_x.add heval
  have hcongr : (fun ℓ : ℕ ↦
      ((if ℓ = 1 then offspringProb μ 0 else 0 : ℝ) : ℂ) * z ^ ℓ +
        ((PowerSeries.coeff ℓ (∑' j : ℕ, PowerSeries.C (offspringProb μ (j + 1)) *
          leafSeries μ ^ (j + 1)) : ℝ) : ℂ) * z ^ ℓ) =
      fun ℓ : ℕ ↦ ((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ := by
    ext ℓ; rw [leafProb_branch_eq μ hp0 ℓ, Complex.ofReal_add, add_mul,
      coeff_tsum_C_mul_leafSeries_pow]
  rw [hcongr] at htot; rw [add_comm, htot.unique (hasSum_complexLeafGenFun μ hz)]

private lemma mem_eball_zero_one_iff {z : ℂ} : z ∈ Metric.eball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private lemma hasFPowerSeriesOnBall_complexPgf_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasFPowerSeriesOnBall (Combinatorics.Analytic.complexPgf ν)
      (.ofScalars ℂ fun k ↦ ((ν.real {k} : ℝ) : ℂ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((ν.real {k} : ℝ) : ℂ)
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine le_of_forall_lt fun c hc ↦ ?_; lift c to ℝ≥0 using hc.ne_top
    have hc_lt : (c : ℝ) < 1 := by exact_mod_cast hc
    let r' : ℝ≥0 := ⟨((c : ℝ) + 1) / 2, by positivity⟩
    have hr'_lt : (r' : ℝ) < 1 := by change ((c : ℝ) + 1) / 2 < 1; linarith
    have hsum_r : Summable fun k : ℕ ↦ ‖p k‖ * (r' : ℝ) ^ k := by
      refine (summable_geometric_of_lt_one r'.coe_nonneg hr'_lt).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ ?_
      have hk_le : ν.real {k} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      simpa [p, Real.norm_of_nonneg measureReal_nonneg] using
        mul_le_mul_of_nonneg_right hk_le (pow_nonneg r'.coe_nonneg k)
    exact (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (show (c : ℝ) < r' by
      change (c : ℝ) < ((c : ℝ) + 1) / 2; linarith))).trans_le (p.le_radius_of_summable_norm hsum_r)
  refine ⟨hp_rad, zero_lt_one, fun {z} hz ↦ ?_⟩
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hasSum_complexPgf_of_summable_norm
      (summable_norm_pow_of_norm_le_one ν (mem_eball_zero_one_iff.mp hz).le)

/-- `complexLeafGenFun μ` is complex analytic at every point of the open unit disk `‖z‖ < 1`. -/
theorem analyticAt_complexLeafGenFun (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (complexLeafGenFun μ) z := by
  have han : AnalyticOnNhd ℂ (Combinatorics.Analytic.complexPgf (leafCountLaw μ))
      (Metric.ball 0 1) :=
    (hasFPowerSeriesOnBall_complexPgf_one (leafCountLaw μ)).analyticOnNhd.mono fun w hw ↦
      mem_eball_zero_one_iff.mpr (by simpa [Metric.mem_ball] using hw)
  rw [show complexLeafGenFun μ = Combinatorics.Analytic.complexPgf (leafCountLaw μ) from
    funext (complexLeafGenFun_eq_complexPgf μ)]
  exact han z (by simpa [Metric.mem_ball] using hz)

private lemma hasSum_deriv_powerSeries_ball {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k + 1 : ℕ) : ℝ)) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ ↦ (((j + 1 : ℕ) : ℂ) * a (j + 1) * w ^ j))
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w) := by
  let r : ℝ := (‖w‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hsum_u : Summable fun k : ℕ ↦ C * ((k + 1 : ℕ) : ℝ) * r ^ k := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hr_pos.le])).mul_left C).add
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C)).congr fun k ↦ ?_
    push_cast; simp [pow_one]; ring
  have hd := Complex.hasSum_deriv_of_summable_norm
    (F := fun (k : ℕ) (z : ℂ) ↦ a k * z ^ k) hsum_u
    (fun k ↦ ((differentiable_id.pow k).const_mul (a k)).differentiableOn) Metric.isOpen_ball
    (fun k z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz; rw [norm_mul, norm_pow]
      exact mul_le_mul (ha k) (pow_le_pow_left₀ (norm_nonneg z) hz.le k) (by positivity)
        (by positivity)) hw_mem
  have hd' : HasSum (fun k : ℕ ↦ deriv (fun z : ℂ ↦ a k * z ^ k) w)
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w +
        ∑ i ∈ Finset.range 1, deriv (fun z : ℂ ↦ a i * z ^ i) w) := by simp; simpa using hd
  refine ((hasSum_nat_add_iff 1).mpr hd').congr_fun fun j ↦ ?_
  have h1 : HasDerivAt (fun z : ℂ ↦ a (j + 1) * z ^ (j + 1))
      (a (j + 1) * (((j + 1 : ℕ) : ℂ) * w ^ j)) w := by
    simpa using (hasDerivAt_pow (j + 1) w).const_mul (a (j + 1))
  rw [h1.deriv]; ring

private lemma deriv_complexPgf_of_norm_lt_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (Combinatorics.Analytic.complexPgf ν)
      (∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * ((ν.real {j + 1} : ℝ) : ℂ) * w ^ j)) w := by
  have han : AnalyticAt ℂ (Combinatorics.Analytic.complexPgf ν) w :=
    (hasFPowerSeriesOnBall_complexPgf_one ν).analyticOnNhd w (mem_eball_zero_one_iff.mpr hw)
  have hsum := hasSum_deriv_powerSeries_ball (a := fun k ↦ ((ν.real {k} : ℝ) : ℂ))
    zero_le_one (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      have hk_le : ν.real {k} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith) hw
  have hfun : Combinatorics.Analytic.complexPgf ν =
      fun z : ℂ ↦ ∑' k : ℕ, ((ν.real {k} : ℝ) : ℂ) * z ^ k :=
    funext (Combinatorics.Analytic.complexPgf_def ν)
  rw [← hfun] at hsum; rw [hsum.tsum_eq]; exact han.differentiableAt.hasDerivAt

private lemma iteratedDeriv_two_complexPgf_of_norm_lt_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {w : ℂ} (hw : ‖w‖ < 1) :
    iteratedDeriv 2 (Combinatorics.Analytic.complexPgf ν) w =
      ∑' j : ℕ, (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * ((ν.real {j + 2} : ℝ) : ℂ) * w ^ j) := by
  have hev : deriv (Combinatorics.Analytic.complexPgf ν) =ᶠ[𝓝 w]
      fun z : ℂ ↦ ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * ((ν.real {j + 1} : ℝ) : ℂ) * z ^ j) :=
    Filter.eventually_of_mem
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hw))
      fun z hz ↦ (deriv_complexPgf_of_norm_lt_one ν
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hsum := hasSum_deriv_powerSeries_ball
    (a := fun j ↦ (((j + 1 : ℕ) : ℂ) * ((ν.real {j + 1} : ℝ) : ℂ)))
    zero_le_one (fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
        Complex.norm_natCast]
      have hj_le : ν.real {j + 1} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      exact (mul_le_of_le_one_right (by positivity) hj_le).trans' (by simp)) hw
  refine hsum.tsum_eq.symm.trans (tsum_congr fun j ↦ ?_); push_cast; ring

/-- First implicit-differentiation identity `\eqref{1.1}` on `‖z‖ < 1`:
$f'(z) \ne 0$ and $\sum_{j \ge 1} j p_j f(z)^{j-1} = 1 - p_0 / f'(z)$. -/
theorem eq_1_1_first (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (complexLeafGenFun μ) z ≠ 0 ∧
      ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
        complexLeafGenFun μ z ^ j) =
        1 - ((offspringProb μ 0 : ℝ) : ℂ) / deriv (complexLeafGenFun μ) z := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hf_eq : (fun w : ℂ ↦ complexLeafGenFun μ w -
      Combinatorics.Analytic.complexPgf μ (complexLeafGenFun μ w) +
      ((offspringProb μ 0 : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ ((offspringProb μ 0 : ℝ) : ℂ) * w := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_mem) fun w hw ↦ ?_
    have hw1 : ‖w‖ ≤ 1 := (by simpa [Metric.mem_ball] using hw : ‖w‖ < 1).le
    have hP : Combinatorics.Analytic.complexPgf μ (complexLeafGenFun μ w) =
        ((offspringProb μ 0 : ℝ) : ℂ) +
          ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * complexLeafGenFun μ w ^ (j + 1) := by
      rw [Combinatorics.Analytic.complexPgf_def,
        (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ
          (norm_complexLeafGenFun_le_one μ hw1))).summable.tsum_eq_zero_add]
      simp [offspringProb_def]
    dsimp only; rw [hP]; nth_rw 1 [complexLeafGenFun_eq μ hp0 hw1]; ring
  let S₁ : ℂ := ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
    complexLeafGenFun μ z ^ j)
  have hf_d : HasDerivAt (complexLeafGenFun μ) (deriv (complexLeafGenFun μ) z) z :=
    (analyticAt_complexLeafGenFun μ hz).differentiableAt.hasDerivAt
  have hP_d : HasDerivAt (Combinatorics.Analytic.complexPgf μ) S₁ (complexLeafGenFun μ z) := by
    simpa [S₁, offspringProb_def] using
      deriv_complexPgf_of_norm_lt_one μ (norm_complexLeafGenFun_lt_one μ hz)
  have hd_lhs := ((hf_d.sub (HasDerivAt.comp z hP_d hf_d)).add_const ((offspringProb μ 0 : ℝ) : ℂ))
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ ((offspringProb μ 0 : ℝ) : ℂ) * w)
      ((offspringProb μ 0 : ℝ) : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul ((offspringProb μ 0 : ℝ) : ℂ)
  have heq : (1 - S₁) * deriv (complexLeafGenFun μ) z = ((offspringProb μ 0 : ℝ) : ℂ) := by
    simpa [sub_mul] using (hd_lhs.congr_of_eventuallyEq hf_eq.symm).unique hd_rhs
  have hp0C : ((offspringProb μ 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hne : deriv (complexLeafGenFun μ) z ≠ 0 :=
    fun h0 ↦ hp0C (by simp [h0] at heq; exact heq.symm)
  exact ⟨hne, by have hsub := eq_div_of_mul_eq hne heq; linear_combination -hsub⟩

/-- Derivative at the origin: $f'(0) = p_0 / (1 - p_1)$ (`main.tex` line 162). -/
theorem deriv_complexLeafGenFun_zero (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) :
    deriv (complexLeafGenFun μ) 0 =
      ((offspringProb μ 0 / (1 - offspringProb μ 1) : ℝ) : ℂ) := by
  obtain ⟨hne, h1⟩ := eq_1_1_first μ hp0 (z := 0) (by simp)
  rw [complexLeafGenFun_zero, tsum_eq_single 0] at h1
  · simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one] at h1
    have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
      have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
    have hp1C : (1 - ((offspringProb μ 1 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hp1
    have h2 := congrArg (· * deriv (complexLeafGenFun μ) 0) h1
    rw [sub_mul, div_mul_cancel₀ _ hne] at h2
    have hmul' : deriv (complexLeafGenFun μ) 0 * (1 - ((offspringProb μ 1 : ℝ) : ℂ)) =
        ((offspringProb μ 0 : ℝ) : ℂ) := by linear_combination -h2
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    exact eq_div_of_mul_eq hp1C hmul'
  · intro j hj; simp [hj]

/-- Second implicit-differentiation identity `\eqref{1.1}` on `‖z‖ < 1`:
$\sum_{j \ge 2} j(j - 1) p_j f(z)^{j-2} = p_0 f''(z) / f'(z)^3$. -/
theorem eq_1_1_second (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' j : ℕ, (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 2) : ℝ) : ℂ) *
      complexLeafGenFun μ z ^ j) =
      ((offspringProb μ 0 : ℝ) : ℂ) * iteratedDeriv 2 (complexLeafGenFun μ) z /
        deriv (complexLeafGenFun μ) z ^ 3 := by
  let P : ℂ → ℂ := Combinatorics.Analytic.complexPgf μ
  let f : ℂ → ℂ := complexLeafGenFun μ
  have han_P : AnalyticOnNhd ℂ P (Metric.ball 0 1) :=
    (hasFPowerSeriesOnBall_complexPgf_one μ).analyticOnNhd.mono fun w hw ↦
      mem_eball_zero_one_iff.mpr (by simpa [Metric.mem_ball] using hw)
  have han_f : AnalyticOnNhd ℂ f (Metric.ball 0 1) := fun w hw ↦
    analyticAt_complexLeafGenFun μ (by simpa [Metric.mem_ball] using hw)
  have hchain_on : Set.EqOn
      (fun w : ℂ ↦ (1 - deriv P (f w)) * deriv f w)
      (fun _ : ℂ ↦ ((offspringProb μ 0 : ℝ) : ℂ)) (Metric.ball 0 1) := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    have hP_d : deriv P (f w) = ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) *
        ((offspringProb μ (j + 1) : ℝ) : ℂ) * f w ^ j) := by
      simpa [P, f, offspringProb_def] using
        (deriv_complexPgf_of_norm_lt_one μ (norm_complexLeafGenFun_lt_one μ hw_lt)).deriv
    dsimp only; rw [hP_d, (eq_1_1_first μ hp0 hw_lt).2, sub_sub_cancel,
      div_mul_cancel₀ _ (eq_1_1_first μ hp0 hw_lt).1]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hfz_mem : f z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using norm_complexLeafGenFun_lt_one μ hz
  have hd_P' : HasDerivAt (deriv P) (iteratedDeriv 2 P (f z)) (f z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_P (f z) hfz_mem).deriv.differentiableAt.hasDerivAt
  have hd_f : HasDerivAt f (deriv f z) z := (han_f z hz_mem).differentiableAt.hasDerivAt
  have hd_f' : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_f z hz_mem).deriv.differentiableAt.hasDerivAt
  have hd_lhs := ((hasDerivAt_const z (1 : ℂ)).sub (HasDerivAt.comp z hd_P' hd_f)).mul hd_f'
  have hev : (fun w : ℂ ↦ (1 - deriv P (f w)) * deriv f w) =ᶠ[𝓝 z]
      fun _ : ℂ ↦ ((offspringProb μ 0 : ℝ) : ℂ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_mem) hchain_on
  have h2_eq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const z ((offspringProb μ 0 : ℝ) : ℂ))
  simp only [Pi.sub_apply, Function.comp_apply, zero_sub] at h2_eq
  have h1_eq : (1 - deriv P (f z)) * deriv f z = ((offspringProb μ 0 : ℝ) : ℂ) := hchain_on hz_mem
  have hS₂ : iteratedDeriv 2 P (f z) = ∑' j : ℕ, (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
      ((offspringProb μ (j + 2) : ℝ) : ℂ) * f z ^ j) := by
    simpa [P, f, offspringProb_def] using
      iteratedDeriv_two_complexPgf_of_norm_lt_one μ (norm_complexLeafGenFun_lt_one μ hz)
  rw [← hS₂]; refine eq_div_of_mul_eq (pow_ne_zero 3 (eq_1_1_first μ hp0 hz).1) ?_
  calc iteratedDeriv 2 P (f z) * deriv f z ^ 3
      = (iteratedDeriv 2 P (f z) * deriv f z * deriv f z) * deriv f z := by ring
    _ = ((1 - deriv P (f z)) * iteratedDeriv 2 f z) * deriv f z := by
        linear_combination -h2_eq * deriv f z
    _ = ((1 - deriv P (f z)) * deriv f z) * iteratedDeriv 2 f z := by ring
    _ = ((offspringProb μ 0 : ℝ) : ℂ) * iteratedDeriv 2 f z := by rw [h1_eq]


end Papers.arxiv_2305_03690
