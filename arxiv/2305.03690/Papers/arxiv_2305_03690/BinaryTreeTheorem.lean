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

public import Papers.arxiv_2305_03690.TreeModel
import PaperLib.Combinatorics.Analytic.SingularityTransfer

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Exact Distribution and Asymptotics for the Critical Binary Galton–Watson Tree

This module establishes the exact distribution, uniform small-subtree ratio bound, tightness,
and $\sqrt{\pi \ell}/2$ expected leaf-count asymptotic for a uniformly random subtree of a
conditioned critical binary Galton–Watson tree (`p₀ = p₂ = 1/2`), corresponding to Section 3 and
Theorem `\label{thm1}` of Boris Pittel, "Counting subtrees of the branching process tree by the
number of leaves" (`arXiv:2305.03690v1`):

1. **Critical binary offspring law and Catalan leaf-count distribution**:
   `binaryCriticalOffspring`, `isCriticalOffspring_binaryCriticalOffspring`, Segner's convolution
   recurrence for `leafProb binaryCriticalOffspring`, exact closed-form evaluation
   `binary_leafProb_eq`, and strict positivity `binary_leafProb_pos`.
2. **Exact subtree leaf-count distribution**:
   root-branching convolution for the joint subtree leaf-count expectation, closed-form Catalan
   convolution formula, and exact conditional probability formulas `theorem1_part1` and
   `theorem1_mul_leaf_eq`.
3. **Asymptotics, tightness, and conditional expected leaf count**:
   uniform relative error bound `theorem1_part2_uniform_ratio` for $1 \le t \le \ell / 2$,
   little-$o$ convergence `theorem1_part2_littleo`, fixed-$t$ convergence
   `theorem1_part2_tendsto_fixed`, distributional tightness `theorem1_part2_tight`, and the
   expected leaf-count formula `binaryCondExpSubtreeLeaves_eq` and asymptotic
   `theorem1_part2_condExp_asymptotic`.

## Main declarations

- `Papers.arxiv_2305_03690.binaryCriticalOffspring`,
  `Papers.arxiv_2305_03690.isCriticalOffspring_binaryCriticalOffspring`: symmetric critical
  binary offspring distribution $\pi_{1/2, 0, 1/2}$.
- `Papers.arxiv_2305_03690.binary_leafProb_eq`,
  `Papers.arxiv_2305_03690.binary_leafProb_pos`: exact Catalan formula and positivity for
  $\mathbb{P}(L = \ell)$ in the critical binary Galton–Watson tree.
- `Papers.arxiv_2305_03690.theorem1_part1`,
  `Papers.arxiv_2305_03690.theorem1_mul_leaf_eq`: exact binomial formulas for
  $\mathbb{P}(\mathcal{L} = t \mid L = \ell)$ and $t\,\mathbb{P}(\mathcal{L} = t \mid L = \ell)$.
- `Papers.arxiv_2305_03690.theorem1_part2_uniform_ratio`,
  `Papers.arxiv_2305_03690.theorem1_part2_littleo`,
  `Papers.arxiv_2305_03690.theorem1_part2_tendsto_fixed`,
  `Papers.arxiv_2305_03690.theorem1_part2_tight`,
  `Papers.arxiv_2305_03690.binaryCondExpSubtreeLeaves`,
  `Papers.arxiv_2305_03690.binaryCondExpSubtreeLeaves_eq`,
  `Papers.arxiv_2305_03690.theorem1_part2_condExp_asymptotic`: uniform small-$t$ asymptotic
  ratio, distributional tightness, and $\mathbb{E}[\mathcal{L} \mid L = \ell] \sim
  \sqrt{\pi\ell}/2$.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{thm1}`, parts (i) and (ii)) and Section 3 (Proof of `\label{thm1}`):
    `binaryCriticalOffspring`, `isCriticalOffspring_binaryCriticalOffspring`, `binary_leafProb_eq`,
    `binary_leafProb_pos`, `theorem1_part1`, `theorem1_mul_leaf_eq`,
    `theorem1_part2_uniform_ratio`, `theorem1_part2_littleo`, `theorem1_part2_tendsto_fixed`,
    `theorem1_part2_tight`, `binaryCondExpSubtreeLeaves`, `binaryCondExpSubtreeLeaves_eq`,
    `theorem1_part2_condExp_asymptotic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03690

open Filter Finset Function MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Nat

/-! ### 1. Critical binary offspring law and Catalan leaf-count distribution -/

/-- The symmetric critical binary offspring distribution $p_0 = p_2 = 1/2$, $p_1 = 0$ on
$\mathbb{N}$. -/
noncomputable def binaryCriticalOffspring : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure (1 / 2) 0 (1 / 2)

/-- The symmetric binary offspring distribution `binaryCriticalOffspring` is critical (`𝔼[ξ] = 1`
and `IsProbabilityMeasure`). -/
theorem isCriticalOffspring_binaryCriticalOffspring :
    ProbabilityTheory.IsCriticalOffspring binaryCriticalOffspring :=
  ProbabilityTheory.isCriticalOffspring_binaryOffspringMeasure
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

local instance instIsCriticalOffspringBinary :
    ProbabilityTheory.IsCriticalOffspring binaryCriticalOffspring :=
  isCriticalOffspring_binaryCriticalOffspring

private lemma offspringProb_binary_zero : offspringProb binaryCriticalOffspring 0 = 1 / 2 := by
  rw [offspringProb_def, Measure.real, binaryCriticalOffspring,
    ProbabilityTheory.binaryOffspringMeasure_apply]
  norm_num

private lemma offspringProb_binary_one : offspringProb binaryCriticalOffspring 1 = 0 := by
  rw [offspringProb_def, Measure.real, binaryCriticalOffspring,
    ProbabilityTheory.binaryOffspringMeasure_apply]
  norm_num

private lemma offspringProb_binary_two : offspringProb binaryCriticalOffspring 2 = 1 / 2 := by
  rw [offspringProb_def, Measure.real, binaryCriticalOffspring,
    ProbabilityTheory.binaryOffspringMeasure_apply]
  norm_num

private lemma offspringProb_binary_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    offspringProb binaryCriticalOffspring k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hk2 : k ≠ 2 := by omega
  rw [offspringProb_def, Measure.real, binaryCriticalOffspring,
    ProbabilityTheory.binaryOffspringMeasure_apply]
  simp [hk0, hk1, hk2]

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hpos := Nat.centralBinom_pos n
  nlinarith

private lemma integrable_of_bounded_terminalTreeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {Φ : OrderedTree → ℝ} {C : ℝ} (hΦ : ∀ T, ‖Φ T‖ ≤ C) :
    Integrable Φ (terminalTreeLaw μ) :=
  (integrable_const C).mono' .of_discrete (Eventually.of_forall hΦ)

private lemma integral_binary_branch {Φ : OrderedTree → ℝ}
    (hΦ : Integrable Φ (terminalTreeLaw binaryCriticalOffspring)) :
    ∫ T, Φ T ∂terminalTreeLaw binaryCriticalOffspring =
      (1 / 2 : ℝ) * Φ OrderedTree.leaf +
        (1 / 2 : ℝ) * ∫ F : Fin 2 → OrderedTree, Φ (OrderedTree.node 2 F)
          ∂Measure.pi (fun _ ↦ terminalTreeLaw binaryCriticalOffspring) := by
  have hp0 : 0 < offspringProb binaryCriticalOffspring 0 := by
    rw [offspringProb_binary_zero]; norm_num
  rw [integral_terminalTreeLaw_branch binaryCriticalOffspring hp0 Φ hΦ,
    offspringProb_binary_zero, smul_eq_mul, tsum_eq_single 1]
  · rw [offspringProb_binary_two, smul_eq_mul]
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [offspringProb_binary_one, zero_smul]
    · rw [offspringProb_binary_of_three_le (by omega), zero_smul]

private def IsBinaryTree (T : OrderedTree) : Prop :=
  ∀ u ∈ T.vertices, T.outDegree u = 0 ∨ T.outDegree u = 2

private lemma isBinaryTree_leaf : IsBinaryTree OrderedTree.leaf := by
  intro u hu
  rw [OrderedTree.vertices_leaf, Finset.mem_singleton] at hu
  subst hu
  exact Or.inl (OrderedTree.outDegree_leaf [])

private lemma isBinaryTree_node_two {F : Fin 2 → OrderedTree} :
    IsBinaryTree (OrderedTree.node 2 F) ↔ IsBinaryTree (F 0) ∧ IsBinaryTree (F 1) := by
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hm : ((0 : Fin 2) : ℕ) :: u ∈ (OrderedTree.node 2 F).vertices :=
        (OrderedTree.vertices_node 2 F) ▸
          ProbabilityTheory.cons_mem_treeBranch_iff.mpr ⟨by omega, hu⟩
      have hd := h (((0 : Fin 2) : ℕ) :: u) hm
      rwa [OrderedTree.outDegree_node_cons 2 F 0 u] at hd
    · have hm : ((1 : Fin 2) : ℕ) :: u ∈ (OrderedTree.node 2 F).vertices :=
        (OrderedTree.vertices_node 2 F) ▸
          ProbabilityTheory.cons_mem_treeBranch_iff.mpr ⟨by omega, hu⟩
      have hd := h (((1 : Fin 2) : ℕ) :: u) hm
      rwa [OrderedTree.outDegree_node_cons 2 F 1 u] at hd
  · rintro ⟨h0, h1⟩ w hw
    rcases w with _ | ⟨j, u⟩
    · exact Or.inr (OrderedTree.outDegree_node_nil 2 F)
    · rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff] at hw
      rcases hw with ⟨hj, hu⟩
      rw [OrderedTree.outDegree_node_cons 2 F ⟨j, hj⟩ u]
      have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl
      · exact h0 u hu
      · exact h1 u hu

private lemma terminalTreeLaw_binary_singleton_eq_zero_of_not_isBinaryTree (T : OrderedTree)
    (hT : ¬ IsBinaryTree T) :
    (terminalTreeLaw binaryCriticalOffspring).real {T} = 0 := by
  have hp0 : 0 < offspringProb binaryCriticalOffspring 0 := by
    rw [offspringProb_binary_zero]; norm_num
  induction T using OrderedTree.induction with
  | leaf => exact (hT isBinaryTree_leaf).elim
  | node k F ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [OrderedTree.node_zero] at hT; exact (hT isBinaryTree_leaf).elim
    · rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring binaryCriticalOffspring hp0,
        OrderedTree.vertices_node,
        ProbabilityTheory.gwTreeWeight_treeBranch binaryCriticalOffspring fun i ↦ (F i).isTree]
      rcases eq_or_ne k 2 with rfl | hk2
      · rw [isBinaryTree_node_two, not_and_or] at hT
        rw [Fin.prod_univ_two]
        rcases hT with h0 | h1
        · have ih0 := ih 0 h0
          rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring binaryCriticalOffspring hp0]
            at ih0
          rw [ih0, zero_mul, mul_zero]
        · have ih1 := ih 1 h1
          rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring binaryCriticalOffspring hp0]
            at ih1
          rw [ih1, mul_zero, mul_zero]
      · have hpk : binaryCriticalOffspring.real {k} = 0 := by
          rw [← offspringProb_def]
          rcases k with _ | _ | _ | k
          · exact (hk0 rfl).elim
          · exact offspringProb_binary_one
          · exact (hk2 rfl).elim
          · exact offspringProb_binary_of_three_le (by omega)
        rw [hpk, zero_mul]

private lemma ae_of_singleton_eq_zero {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → Prop) (hP : ∀ x, ¬ P x → μ.real {x} = 0) : ∀ᵐ x ∂μ, P x := by
  rw [ae_iff]
  have h0 : μ.real {x | ¬ P x} = 0 := by
    rw [← integral_indicator_one .of_discrete,
      integral_countable ((integrable_const (1 : ℝ)).mono' .of_discrete
        (Eventually.of_forall fun x ↦ by simp [Set.indicator]; split_ifs <;> norm_num))]
    have hz : (fun x : α ↦ μ.real {x} • ({y | ¬ P y}.indicator (1 : α → ℝ) x)) = fun _ ↦ 0 :=
      funext fun x ↦ by by_cases hx : P x <;> simp [Set.indicator, hx, hP x]
    rw [hz, tsum_zero]
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)

private lemma ae_isBinaryTree :
    ∀ᵐ T ∂terminalTreeLaw binaryCriticalOffspring, IsBinaryTree T :=
  ae_of_singleton_eq_zero _ IsBinaryTree
    terminalTreeLaw_binary_singleton_eq_zero_of_not_isBinaryTree

private lemma ae_isBinaryTree_pi_finTwo :
    ∀ᵐ F : Fin 2 → OrderedTree ∂Measure.pi (fun _ ↦ terminalTreeLaw binaryCriticalOffspring),
      IsBinaryTree (F 0) ∧ IsBinaryTree (F 1) := by
  refine ae_of_singleton_eq_zero _ _ fun F hF ↦ ?_
  rw [not_and_or] at hF
  have hset : ({F} : Set (Fin 2 → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  rcases hF with h0 | h1
  · have hz := terminalTreeLaw_binary_singleton_eq_zero_of_not_isBinaryTree (F 0) h0
    rw [Measure.real] at hz; rw [hz, zero_mul]
  · have hz := terminalTreeLaw_binary_singleton_eq_zero_of_not_isBinaryTree (F 1) h1
    rw [Measure.real] at hz; rw [hz, mul_zero]

private lemma summable_terminalTreeLaw_real_singleton :
    Summable fun T : OrderedTree ↦ (terminalTreeLaw binaryCriticalOffspring).real {T} := by
  let P := terminalTreeLaw binaryCriticalOffspring
  have hfin : (∑' T : OrderedTree, ENNReal.ofReal (P.real {T})) < ⊤ := by
    have hc : (fun T : OrderedTree ↦ ENNReal.ofReal (P.real {T})) =
        fun T ↦ ENNReal.ofReal ‖(1 : ℝ)‖ * P {T} := funext fun T ↦ by
      simp [ofReal_measureReal]
    rw [hc, ← lintegral_countable']
    simp
  exact (ENNReal.summable_toReal hfin.ne).congr fun T ↦ ENNReal.toReal_ofReal measureReal_nonneg

private lemma summable_leafCount_eq (n : ℕ) :
    Summable fun T : OrderedTree ↦
      if T.leafCount = n then (terminalTreeLaw binaryCriticalOffspring).real {T} else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp [measureReal_nonneg])
    summable_terminalTreeLaw_real_singleton

private lemma leafProb_binary_eq_tsum (n : ℕ) :
    leafProb binaryCriticalOffspring n =
      ∑' T : OrderedTree,
        if T.leafCount = n then (terminalTreeLaw binaryCriticalOffspring).real {T} else 0 := by
  rw [leafProb_def, ← integral_indicator_one .of_discrete,
    integral_countable (integrable_of_bounded_terminalTreeLaw _ (C := 1) fun T ↦ by
      simp [Set.indicator]; split_ifs <;> norm_num)]
  refine tsum_congr fun T ↦ ?_
  by_cases hTn : T.leafCount = n <;> simp [Set.indicator, hTn]

private lemma integral_pi_finTwo_leafCount_eq {ℓ : ℕ} {f g : OrderedTree → ℝ} {C : ℝ}
    (hf0 : ∀ T, 0 ≤ f T) (hg0 : ∀ T, 0 ≤ g T)
    (hf : ∀ n, Summable fun T : OrderedTree ↦
      if T.leafCount = n then (terminalTreeLaw binaryCriticalOffspring).real {T} * f T else 0)
    (hg : ∀ n, Summable fun T : OrderedTree ↦
      if T.leafCount = n then (terminalTreeLaw binaryCriticalOffspring).real {T} * g T else 0)
    (hbound : ∀ᵐ F : Fin 2 → OrderedTree
      ∂Measure.pi (fun _ ↦ terminalTreeLaw binaryCriticalOffspring),
      ‖if (OrderedTree.node 2 F).leafCount = ℓ then f (F 0) * g (F 1) else 0‖ ≤ C) :
    (∫ F : Fin 2 → OrderedTree,
      (if (OrderedTree.node 2 F).leafCount = ℓ then f (F 0) * g (F 1) else 0)
      ∂Measure.pi (fun _ ↦ terminalTreeLaw binaryCriticalOffspring)) =
    ∑ a ∈ Finset.Icc 1 (ℓ - 1),
      (∑' T₁ : OrderedTree,
        if T₁.leafCount = a then
          (terminalTreeLaw binaryCriticalOffspring).real {T₁} * f T₁
        else 0) *
      (∑' T₂ : OrderedTree,
        if T₂.leafCount = ℓ - a then
          (terminalTreeLaw binaryCriticalOffspring).real {T₂} * g T₂
        else 0) := by
  let P := terminalTreeLaw binaryCriticalOffspring
  let P2 : Measure (Fin 2 → OrderedTree) := Measure.pi fun _ : Fin 2 ↦ P
  let Φ : (Fin 2 → OrderedTree) → ℝ :=
    fun F ↦ if (OrderedTree.node 2 F).leafCount = ℓ then f (F 0) * g (F 1) else 0
  have hint : Integrable Φ P2 := (integrable_const C).mono' .of_discrete hbound
  have hsing : ∀ F : Fin 2 → OrderedTree, P2.real {F} = P.real {F 0} * P.real {F 1} := by
    intro F
    have hset : ({F} : Set (Fin 2 → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
      ext G; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
    rfl
  have hsplit : ∀ T₁ T₂ : OrderedTree,
      P.real {T₁} * P.real {T₂} *
        (if (OrderedTree.node 2 ![T₁, T₂]).leafCount = ℓ then f T₁ * g T₂ else 0) =
      ∑ a ∈ Finset.Icc 1 (ℓ - 1),
        (if T₁.leafCount = a then P.real {T₁} * f T₁ else 0) *
          (if T₂.leafCount = ℓ - a then P.real {T₂} * g T₂ else 0) := by
    intro T₁ T₂
    have hL : (OrderedTree.node 2 ![T₁, T₂]).leafCount = T₁.leafCount + T₂.leafCount := by
      simp [OrderedTree.leafCount_node, Fin.sum_univ_two]
    rw [hL]
    by_cases hsum : T₁.leafCount + T₂.leafCount = ℓ
    · simp only [hsum, ↓reduceIte]
      have ha_mem : T₁.leafCount ∈ Finset.Icc 1 (ℓ - 1) := by
        have hp1 := T₁.leafCount_pos; have hp2 := T₂.leafCount_pos
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single T₁.leafCount]
      · simp only [↓reduceIte, show T₂.leafCount = ℓ - T₁.leafCount by omega]; ring
      · intro a _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
      · intro hnot; exact (hnot ha_mem).elim
    · simp only [hsum, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      by_cases h1 : T₁.leafCount = a
      · simp only [h1, ↓reduceIte, show T₂.leafCount ≠ ℓ - a by omega, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hterm_summ : ∀ a : ℕ, Summable fun p : OrderedTree × OrderedTree ↦
      (if p.1.leafCount = a then P.real {p.1} * f p.1 else 0) *
        (if p.2.leafCount = ℓ - a then P.real {p.2} * g p.2 else 0) := fun a ↦
    (hf a).mul_of_nonneg (hg (ℓ - a))
      (fun T ↦ by
        dsimp only; split_ifs
        · exact mul_nonneg measureReal_nonneg (hf0 T)
        · exact le_rfl)
      (fun T ↦ by
        dsimp only; split_ifs
        · exact mul_nonneg measureReal_nonneg (hg0 T)
        · exact le_rfl)
  rw [integral_countable hint]
  simp_rw [hsing, smul_eq_mul]
  rw [← (finTwoArrowEquiv OrderedTree).symm.tsum_eq]
  have hcongr_e :
      (fun p : OrderedTree × OrderedTree ↦
        P.real {(finTwoArrowEquiv OrderedTree).symm p 0} *
          P.real {(finTwoArrowEquiv OrderedTree).symm p 1} *
          Φ ((finTwoArrowEquiv OrderedTree).symm p)) =
      fun p : OrderedTree × OrderedTree ↦
        ∑ a ∈ Finset.Icc 1 (ℓ - 1),
          (if p.1.leafCount = a then P.real {p.1} * f p.1 else 0) *
            (if p.2.leafCount = ℓ - a then P.real {p.2} * g p.2 else 0) := funext fun p ↦ by
    simpa [Φ, finTwoArrowEquiv] using hsplit p.1 p.2
  rw [hcongr_e, Summable.tsum_finsetSum fun a _ ↦ hterm_summ a]
  exact Finset.sum_congr rfl fun a _ ↦ ((hf a).tsum_mul_tsum (hg (ℓ - a)) (hterm_summ a)).symm

private lemma binary_leafProb_one : leafProb binaryCriticalOffspring 1 = 1 / 2 := by
  have h1 : leafProb binaryCriticalOffspring 1 =
      ∫ T, (if T.leafCount = 1 then (1 : ℝ) else 0) ∂terminalTreeLaw binaryCriticalOffspring := by
    rw [leafProb_def, ← integral_indicator_one .of_discrete]
    refine integral_congr_ae (Eventually.of_forall fun T ↦ ?_)
    simp [Set.indicator]
  rw [h1, integral_binary_branch (integrable_of_bounded_terminalTreeLaw _ (C := 1) fun T ↦ by
    split_ifs <;> norm_num)]
  simp only [OrderedTree.leafCount_leaf, ↓reduceIte, mul_one]
  have hnode0 : ∀ F : Fin 2 → OrderedTree,
      (if (OrderedTree.node 2 F).leafCount = 1 then (1 : ℝ) else 0) = 0 := by
    intro F
    have hL0 := (F 0).leafCount_pos
    have hL1 := (F 1).leafCount_pos
    have hL : (OrderedTree.node 2 F).leafCount = (F 0).leafCount + (F 1).leafCount := by
      simp [OrderedTree.leafCount_node, Fin.sum_univ_two]
    simp only [hL, show (F 0).leafCount + (F 1).leafCount ≠ 1 by omega, ↓reduceIte]
  simp [hnode0]

private lemma binary_leafProb_rec {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leafProb binaryCriticalOffspring ℓ =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 (ℓ - 1),
        leafProb binaryCriticalOffspring a * leafProb binaryCriticalOffspring (ℓ - a) := by
  have hℓ_eq : leafProb binaryCriticalOffspring ℓ =
      ∫ T, (if T.leafCount = ℓ then (1 : ℝ) else 0) ∂terminalTreeLaw binaryCriticalOffspring := by
    rw [leafProb_def, ← integral_indicator_one .of_discrete]
    refine integral_congr_ae (Eventually.of_forall fun T ↦ ?_)
    simp [Set.indicator]
  rw [hℓ_eq, integral_binary_branch (integrable_of_bounded_terminalTreeLaw _ (C := 1) fun T ↦ by
    split_ifs <;> norm_num)]
  have hleaf_ne : OrderedTree.leaf.leafCount ≠ ℓ := by simp; omega
  simp only [hleaf_ne, ↓reduceIte, mul_zero, zero_add]
  congr 1
  have hpi := integral_pi_finTwo_leafCount_eq (ℓ := ℓ) (f := fun _ ↦ 1) (g := fun _ ↦ 1) (C := 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun n ↦ by simpa using summable_leafCount_eq n)
    (fun n ↦ by simpa using summable_leafCount_eq n)
    (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  simpa [mul_one, ← leafProb_binary_eq_tsum] using hpi

private lemma binary_leafProb_catalan {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leafProb binaryCriticalOffspring ℓ =
      (catalan (ℓ - 1) : ℝ) / (2 : ℝ) ^ (2 * ℓ - 1) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · rw [binary_leafProb_one]; norm_num
    · rw [binary_leafProb_rec hℓ2]
      have hsub : ℓ - 1 = (ℓ - 2) + 1 := by omega
      have hsum_eq :
          (∑ a ∈ Finset.Icc 1 (ℓ - 1),
            leafProb binaryCriticalOffspring a * leafProb binaryCriticalOffspring (ℓ - a)) =
          ∑ i ∈ Finset.range (ℓ - 1),
            ((catalan i : ℝ) * (catalan (ℓ - 2 - i) : ℝ)) / (2 : ℝ) ^ (2 * ℓ - 2) := by
        rw [hsub, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_right]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [ih (1 + i) (by omega) (by omega), ih (ℓ - (1 + i)) (by omega) (by omega)]
        have hidx1 : 1 + i - 1 = i := by omega
        have hidx2 : ℓ - (1 + i) - 1 = ℓ - 2 - i := by omega
        have hexp : (2 * (1 + i) - 1) + (2 * (ℓ - (1 + i)) - 1) = 2 * ℓ - 2 := by omega
        rw [hidx1, hidx2, div_mul_div_comm, ← pow_add, hexp]
      rw [hsum_eq, ← Finset.sum_div]
      simp_rw [← Nat.cast_mul]
      rw [← Nat.cast_sum]
      have hcat : ∑ i ∈ Finset.range (ℓ - 1), catalan i * catalan (ℓ - 2 - i) =
          catalan (ℓ - 1) := by
        have hcs := catalan_succ (ℓ - 2)
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (ℓ - 2 - i)),
          Nat.succ_eq_add_one, ← hsub] at hcs
        exact hcs.symm
      rw [hcat]
      have hexp2 : 2 * ℓ - 1 = (2 * ℓ - 2) + 1 := by omega
      rw [hexp2, pow_succ]
      ring

/-- Exact closed-form probability that a critical binary Galton–Watson tree has $\ell \ge 1$
leaves: $\mathbb{P}(L = \ell) = \frac{1}{2^{2\ell-1}\ell}\binom{2(\ell-1)}{\ell-1}$. -/
theorem binary_leafProb_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leafProb binaryCriticalOffspring ℓ =
      ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ) / ((2 : ℝ) ^ (2 * ℓ - 1) * (ℓ : ℝ)) := by
  rw [binary_leafProb_catalan hℓ]
  have hcat : (ℓ : ℝ) * (catalan (ℓ - 1) : ℝ) = ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ) := by
    have hnat : ((ℓ - 1) + 1) * catalan (ℓ - 1) = (2 * (ℓ - 1)).choose (ℓ - 1) := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    have hnat' : ℓ * catalan (ℓ - 1) = (2 * (ℓ - 1)).choose (ℓ - 1) := by
      rwa [Nat.sub_add_cancel hℓ] at hnat
    exact_mod_cast hnat'
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (2 : ℝ) ^ (2 * ℓ - 1) ≠ 0 := by positivity
  rw [← hcat]
  field_simp

/-- Every positive number of leaves $\ell \ge 1$ has strictly positive probability under the
critical binary Galton–Watson tree law. -/
theorem binary_leafProb_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < leafProb binaryCriticalOffspring ℓ := by
  rw [binary_leafProb_catalan hℓ]
  have hcat : (0 : ℝ) < catalan (ℓ - 1) := Nat.cast_pos.mpr (catalan_pos (ℓ - 1))
  positivity

/-! ### 2. Joint subtree leaf-count convolution and Theorem 1(i) -/

private noncomputable def jointSubtreeLeafExpBin (ℓ t : ℕ) : ℝ :=
  ∫ T in {T : OrderedTree | T.leafCount = ℓ},
    (T.subtreeLeafCount t : ℝ) ∂terminalTreeLaw binaryCriticalOffspring

private lemma integrable_indicator_subtreeLeafCount (ℓ t : ℕ) :
    Integrable
      ({T : OrderedTree | T.leafCount = ℓ}.indicator (fun T ↦ (T.subtreeLeafCount t : ℝ)))
      (terminalTreeLaw binaryCriticalOffspring) := by
  refine (integrable_const (μ := terminalTreeLaw binaryCriticalOffspring) (2 * (ℓ : ℝ))).mono'
    .of_discrete ?_
  filter_upwards [ae_isBinaryTree] with T hbin
  by_cases hT : T.leafCount = ℓ
  · rw [Set.indicator_of_mem hT, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle1 : T.subtreeLeafCount t ≤ T.vertexCount := Finset.card_filter_le _ _
    have hle2 : T.vertexCount = 2 * ℓ - 1 := hT ▸ T.vertexCount_binary_eq hbin
    exact_mod_cast (by omega : T.subtreeLeafCount t ≤ 2 * ℓ)
  · rw [Set.indicator_of_notMem hT, norm_zero]; positivity

private lemma jointSubtreeLeafExpBin_eq_tsum (ℓ t : ℕ) :
    jointSubtreeLeafExpBin ℓ t =
      ∑' T : OrderedTree,
        if T.leafCount = ℓ then
          (terminalTreeLaw binaryCriticalOffspring).real {T} * (T.subtreeLeafCount t : ℝ)
        else 0 := by
  rw [jointSubtreeLeafExpBin, ← integral_indicator .of_discrete,
    integral_countable (integrable_indicator_subtreeLeafCount ℓ t)]
  refine tsum_congr fun T ↦ ?_
  by_cases hT : T.leafCount = ℓ <;> simp [Set.indicator, hT, smul_eq_mul]

private lemma summable_joint_term (ℓ t : ℕ) :
    Summable fun T : OrderedTree ↦
      if T.leafCount = ℓ then
        (terminalTreeLaw binaryCriticalOffspring).real {T} * (T.subtreeLeafCount t : ℝ)
      else 0 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun T ↦ ?_)
    (summable_terminalTreeLaw_real_singleton.mul_right (2 * (ℓ : ℝ)))
  by_cases hbin : IsBinaryTree T
  · by_cases hT : T.leafCount = ℓ
    · simp only [hT, ↓reduceIte]
      have hle1 : T.subtreeLeafCount t ≤ T.vertexCount := Finset.card_filter_le _ _
      have hle2 : T.vertexCount = 2 * ℓ - 1 := hT ▸ T.vertexCount_binary_eq hbin
      have hcast : (T.subtreeLeafCount t : ℝ) ≤ 2 * (ℓ : ℝ) := by
        exact_mod_cast (by omega : T.subtreeLeafCount t ≤ 2 * ℓ)
      exact mul_le_mul_of_nonneg_left hcast measureReal_nonneg
    · simp only [hT, ↓reduceIte]; positivity
  · have h0 := terminalTreeLaw_binary_singleton_eq_zero_of_not_isBinaryTree T hbin
    split_ifs <;> simp [h0]

private lemma jointSubtreeLeafExpBin_eq_zero_of_lt {ℓ t : ℕ} (h : ℓ < t) :
    jointSubtreeLeafExpBin ℓ t = 0 := by
  rw [jointSubtreeLeafExpBin_eq_tsum, tsum_congr fun T ↦ ?_, tsum_zero]
  split_ifs with hT
  · rw [T.subtreeLeafCount_eq_zero_of_gt (hT ▸ h), Nat.cast_zero, mul_zero]
  · rfl

private lemma jointSubtreeLeafExpBin_self {t : ℕ} (ht : 1 ≤ t) :
    jointSubtreeLeafExpBin t t = leafProb binaryCriticalOffspring t := by
  have h1 : jointSubtreeLeafExpBin t t =
      ∫ T, ({T : OrderedTree | T.leafCount = t}.indicator
        (fun T ↦ (T.subtreeLeafCount t : ℝ))) T ∂terminalTreeLaw binaryCriticalOffspring := by
    rw [jointSubtreeLeafExpBin, ← integral_indicator .of_discrete]
  have h2 : leafProb binaryCriticalOffspring t =
      ∫ T, ({T : OrderedTree | T.leafCount = t}.indicator (1 : OrderedTree → ℝ)) T
        ∂terminalTreeLaw binaryCriticalOffspring := by
    rw [leafProb_def, ← integral_indicator_one .of_discrete]
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_isBinaryTree] with T hbin
  by_cases hT : T.leafCount = t
  · simp only [Set.mem_ofPred_eq, hT, Set.indicator_of_mem, Pi.one_apply]
    have hge : 1 ≤ T.subtreeLeafCount t := by
      refine Finset.card_pos.mpr ⟨[], Finset.mem_filter.mpr ⟨T.isTree.1, ?_⟩⟩
      rwa [OrderedTree.subtreeAt_nil]
    have hle : T.subtreeLeafCount t ≤ 1 := by
      have hmul := T.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one
        (fun u hu ↦ by rcases hbin u hu with h0 | h2 <;> omega) t
      rw [hT] at hmul
      nlinarith
    have heq1 : T.subtreeLeafCount t = 1 := by omega
    rw [heq1, Nat.cast_one]
  · simp [Set.indicator, hT]

private lemma jointSubtreeLeafExpBin_rec {ℓ t : ℕ} (ht : 1 ≤ t) (htl : t < ℓ) :
    jointSubtreeLeafExpBin ℓ t =
      ∑ a ∈ Finset.Icc t (ℓ - 1),
        jointSubtreeLeafExpBin a t * leafProb binaryCriticalOffspring (ℓ - a) := by
  let P := terminalTreeLaw binaryCriticalOffspring
  let P2 : Measure (Fin 2 → OrderedTree) := Measure.pi fun _ : Fin 2 ↦ P
  have hℓ_eq : jointSubtreeLeafExpBin ℓ t =
      ∫ T, ({T : OrderedTree | T.leafCount = ℓ}.indicator
        (fun T ↦ (T.subtreeLeafCount t : ℝ))) T ∂P := by
    rw [jointSubtreeLeafExpBin, ← integral_indicator .of_discrete]
  rw [hℓ_eq, integral_binary_branch (integrable_indicator_subtreeLeafCount ℓ t)]
  have hleaf_ne : OrderedTree.leaf.leafCount ≠ ℓ := by simp; omega
  simp only [Set.indicator, Set.mem_ofPred_eq, hleaf_ne, ↓reduceIte, mul_zero, zero_add]
  have hb0 : ∀ᵐ F : Fin 2 → OrderedTree ∂P2,
      ‖if (OrderedTree.node 2 F).leafCount = ℓ then
        ((F 0).subtreeLeafCount t : ℝ) * (1 : ℝ) else 0‖ ≤ (2 * ℓ : ℝ) := by
    filter_upwards [ae_isBinaryTree_pi_finTwo] with F ⟨hb0, _⟩
    split_ifs with hL
    · rw [mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hL' : (F 0).leafCount + (F 1).leafCount = ℓ := by
        simpa [OrderedTree.leafCount_node, Fin.sum_univ_two] using hL
      have h1 : (F 0).subtreeLeafCount t ≤ (F 0).vertexCount := Finset.card_filter_le _ _
      have hv0 := (F 0).vertexCount_binary_eq hb0
      exact_mod_cast (by omega : (F 0).subtreeLeafCount t ≤ 2 * ℓ)
    · rw [norm_zero]; positivity
  have hb1 : ∀ᵐ F : Fin 2 → OrderedTree ∂P2,
      ‖if (OrderedTree.node 2 F).leafCount = ℓ then
        (1 : ℝ) * ((F 1).subtreeLeafCount t : ℝ) else 0‖ ≤ (2 * ℓ : ℝ) := by
    filter_upwards [ae_isBinaryTree_pi_finTwo] with F ⟨_, hb1⟩
    split_ifs with hL
    · rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hL' : (F 0).leafCount + (F 1).leafCount = ℓ := by
        simpa [OrderedTree.leafCount_node, Fin.sum_univ_two] using hL
      have h2 : (F 1).subtreeLeafCount t ≤ (F 1).vertexCount := Finset.card_filter_le _ _
      have hv1 := (F 1).vertexCount_binary_eq hb1
      exact_mod_cast (by omega : (F 1).subtreeLeafCount t ≤ 2 * ℓ)
    · rw [norm_zero]; positivity
  have hint0 : Integrable (fun F : Fin 2 → OrderedTree ↦
      if (OrderedTree.node 2 F).leafCount = ℓ then
        ((F 0).subtreeLeafCount t : ℝ) * (1 : ℝ) else 0) P2 :=
    (integrable_const (2 * ℓ : ℝ)).mono' .of_discrete hb0
  have hint1 : Integrable (fun F : Fin 2 → OrderedTree ↦
      if (OrderedTree.node 2 F).leafCount = ℓ then
        (1 : ℝ) * ((F 1).subtreeLeafCount t : ℝ) else 0) P2 :=
    (integrable_const (2 * ℓ : ℝ)).mono' .of_discrete hb1
  have hcongr_pi :
      (∫ F : Fin 2 → OrderedTree,
        (if (OrderedTree.node 2 F).leafCount = ℓ then
          ((OrderedTree.node 2 F).subtreeLeafCount t : ℝ) else 0) ∂P2) =
      (∫ F : Fin 2 → OrderedTree,
        (if (OrderedTree.node 2 F).leafCount = ℓ then
          ((F 0).subtreeLeafCount t : ℝ) * (1 : ℝ) else 0) ∂P2) +
      (∫ F : Fin 2 → OrderedTree,
        (if (OrderedTree.node 2 F).leafCount = ℓ then
          (1 : ℝ) * ((F 1).subtreeLeafCount t : ℝ) else 0) ∂P2) := by
    rw [← integral_add hint0 hint1]
    refine integral_congr_ae (Eventually.of_forall fun F ↦ ?_)
    dsimp only
    split_ifs with hL
    · rw [OrderedTree.subtreeLeafCount_node]
      simp only [show (OrderedTree.node 2 F).leafCount ≠ t by omega, ↓reduceIte, zero_add,
        Fin.sum_univ_two, Nat.cast_add]
      ring
    · simp
  have hpi0 := integral_pi_finTwo_leafCount_eq (ℓ := ℓ)
    (f := fun T ↦ (T.subtreeLeafCount t : ℝ)) (g := fun _ ↦ 1) (C := 2 * ℓ)
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ zero_le_one)
    (fun n ↦ summable_joint_term n t)
    (fun n ↦ by simpa using summable_leafCount_eq n) hb0
  have hpi1 := integral_pi_finTwo_leafCount_eq (ℓ := ℓ)
    (f := fun _ ↦ 1) (g := fun T ↦ (T.subtreeLeafCount t : ℝ)) (C := 2 * ℓ)
    (fun _ ↦ zero_le_one) (fun _ ↦ Nat.cast_nonneg _)
    (fun n ↦ by simpa using summable_leafCount_eq n)
    (fun n ↦ summable_joint_term n t) hb1
  simp only [mul_one, one_mul, ← jointSubtreeLeafExpBin_eq_tsum, ← leafProb_binary_eq_tsum]
    at hpi0 hpi1
  rw [hcongr_pi]
  simp only [mul_one, one_mul]
  rw [hpi0, hpi1]
  have hrefl :
      (∑ a ∈ Finset.Icc 1 (ℓ - 1),
        leafProb binaryCriticalOffspring a * jointSubtreeLeafExpBin (ℓ - a) t) =
      ∑ a ∈ Finset.Icc 1 (ℓ - 1),
        jointSubtreeLeafExpBin a t * leafProb binaryCriticalOffspring (ℓ - a) := by
    refine Finset.sum_bij (fun a _ ↦ ℓ - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    · rw [Finset.mem_Icc] at ha ⊢; omega
    · rw [Finset.mem_Icc] at ha₁ ha₂; omega
    · rw [Finset.mem_Icc] at hb; exact ⟨ℓ - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at ha
      rw [show ℓ - (ℓ - a) = a by omega, mul_comm]
  rw [hrefl, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left ht) fun a ha hnot ↦ ?_
  rw [Finset.mem_Icc] at ha hnot
  rw [jointSubtreeLeafExpBin_eq_zero_of_lt (by omega), zero_mul]

private lemma catalan_weighted_conv {m : ℕ} (hm : 1 ≤ m) :
    2 * ∑ k ∈ Finset.range m, (k + 1) * catalan k * catalan (m - 1 - k) =
      (m + 1) * catalan m := by
  have hrefl :
      ∑ k ∈ Finset.range m, (k + 1) * catalan k * catalan (m - 1 - k) =
      ∑ k ∈ Finset.range m, (m - k) * catalan k * catalan (m - 1 - k) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show m - 1 - (m - 1 - k) = k by omega, show m - 1 - k + 1 = m - k by omega]
    ring
  have hsum2 :
      2 * ∑ k ∈ Finset.range m, (k + 1) * catalan k * catalan (m - 1 - k) =
      ∑ k ∈ Finset.range m, (m + 1) * (catalan k * catalan (m - 1 - k)) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hrefl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hlin : (k + 1) + (m - k) = m + 1 := by omega
    calc
      (k + 1) * catalan k * catalan (m - 1 - k) + (m - k) * catalan k * catalan (m - 1 - k)
        = ((k + 1) + (m - k)) * (catalan k * catalan (m - 1 - k)) := by ring
      _ = (m + 1) * (catalan k * catalan (m - 1 - k)) := by rw [hlin]
  rw [hsum2, ← Finset.mul_sum]
  congr 1
  have hcs := catalan_succ (m - 1)
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (m - 1 - i)),
    Nat.succ_eq_add_one, show m - 1 + 1 = m by omega] at hcs
  exact hcs.symm

private lemma jointSubtreeLeafExpBin_eq {ℓ t : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    jointSubtreeLeafExpBin ℓ t =
      2 * ((ℓ - t + 1 : ℕ) : ℝ) * leafProb binaryCriticalOffspring (ℓ - t + 1) *
        leafProb binaryCriticalOffspring t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htl
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [add_zero, Nat.sub_self, zero_add, Nat.cast_one]
      rw [jointSubtreeLeafExpBin_self ht, binary_leafProb_one]
      ring
    · rw [jointSubtreeLeafExpBin_rec ht (by omega)]
      have hreindex :
          (∑ a ∈ Finset.Icc t (t + m - 1),
            jointSubtreeLeafExpBin a t * leafProb binaryCriticalOffspring (t + m - a)) =
          (∑ k ∈ Finset.range m,
            2 * ((k + 1 : ℕ) : ℝ) * leafProb binaryCriticalOffspring (k + 1) *
              leafProb binaryCriticalOffspring (m - k)) *
            leafProb binaryCriticalOffspring t := by
        have hIcc : Finset.Icc t (t + m - 1) = (Finset.range m).image (fun k ↦ t + k) := by
          ext a
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ha ↦ ⟨a - t, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [ih k hk (by omega), show t + k - t + 1 = k + 1 by omega,
          show t + m - (t + k) = m - k by omega]
        ring
      rw [hreindex]
      congr 1
      have hcat_sum :
          (∑ k ∈ Finset.range m,
            2 * ((k + 1 : ℕ) : ℝ) * leafProb binaryCriticalOffspring (k + 1) *
              leafProb binaryCriticalOffspring (m - k)) =
          ((2 * ∑ k ∈ Finset.range m, (k + 1) * catalan k * catalan (m - 1 - k) : ℕ) : ℝ) /
            (2 : ℝ) ^ (2 * m) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [binary_leafProb_catalan (by omega), binary_leafProb_catalan (by omega),
          show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
          show m - k - 1 = m - 1 - k by omega]
        have hexp : (2 * k + 1) + (2 * (m - k) - 1) = 2 * m := by omega
        push_cast
        rw [mul_assoc (2 * ((k : ℝ) + 1)), div_mul_div_comm, ← pow_add, hexp]
        ring
      rw [hcat_sum, catalan_weighted_conv hm, Nat.cast_mul, binary_leafProb_catalan (by omega),
        show t + m - t + 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        show 2 * (m + 1) - 1 = (2 * m) + 1 by omega, pow_succ]
      ring

private lemma condSubtreeLeafProb_binary_eq {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    condSubtreeLeafProb binaryCriticalOffspring t ℓ =
      jointSubtreeLeafExpBin ℓ t /
        ((2 * (ℓ : ℝ) - 1) * leafProb binaryCriticalOffspring ℓ) := by
  rw [condSubtreeLeafProb_def, condExpGivenLeaves_def, jointSubtreeLeafExpBin]
  have hint_eq :
      (∫ T in {T : OrderedTree | T.leafCount = ℓ},
        randomSubtreeLeafProb t T ∂terminalTreeLaw binaryCriticalOffspring) =
      (∫ T in {T : OrderedTree | T.leafCount = ℓ},
        (T.subtreeLeafCount t : ℝ) ∂terminalTreeLaw binaryCriticalOffspring) /
        (2 * (ℓ : ℝ) - 1) := by
    rw [← integral_div]
    refine setIntegral_congr_ae .of_discrete ?_
    filter_upwards [ae_isBinaryTree] with T hbin (hT : T.leafCount = ℓ)
    have hvb : T.vertexCount = 2 * ℓ - 1 := hT ▸ T.vertexCount_binary_eq hbin
    have hvcast : (T.vertexCount : ℝ) = 2 * (ℓ : ℝ) - 1 := by
      rw [hvb, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [randomSubtreeLeafProb_def, hvcast]
  have h1 : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr (by omega)
    linarith
  have h2 : leafProb binaryCriticalOffspring ℓ ≠ 0 :=
    (binary_leafProb_pos (by omega)).ne'
  rw [hint_eq]
  field_simp

/-- **Theorem 1(i) (`\label{thm1}`, line-213 form)**: for the critical binary Galton–Watson tree,
$t\,\mathbb{P}(\mathcal{L} = t \mid L = \ell) = \frac{\ell}{2\ell - 1}
\frac{\binom{2(t-1)}{t-1}\binom{2(\ell-t)}{\ell-t}}{\binom{2(\ell-1)}{\ell-1}}$
for all $1 \le t \le \ell$. -/
theorem theorem1_mul_leaf_eq {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    (t : ℝ) * condSubtreeLeafProb binaryCriticalOffspring t ℓ =
      ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
        (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
          ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
  rw [condSubtreeLeafProb_binary_eq ht htl, jointSubtreeLeafExpBin_eq ht htl,
    binary_leafProb_eq (by omega : 1 ≤ ℓ - t + 1),
    binary_leafProb_eq ht, binary_leafProb_eq (by omega : 1 ≤ ℓ),
    show ℓ - t + 1 - 1 = ℓ - t by omega, show 2 * (ℓ - t + 1) - 1 = 2 * (ℓ - t) + 1 by omega]
  have hexp : (2 * (ℓ - t) + 1) + (2 * t - 1) = (2 * ℓ - 1) + 1 := by omega
  have hlt1_ne : ((ℓ - t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2ℓ_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr (by omega)
    linarith
  have hc_ne : (((2 * (ℓ - 1)).choose (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hpow1 : (2 : ℝ) ^ (2 * (ℓ - t) + 1) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * t - 1) ≠ 0 := by positivity
  have hpow3 : (2 : ℝ) ^ (2 * ℓ - 1) ≠ 0 := by positivity
  have hpow_rel : (2 : ℝ) ^ (2 * (ℓ - t) + 1) * (2 : ℝ) ^ (2 * t - 1) =
      2 * (2 : ℝ) ^ (2 * ℓ - 1) := by
    rw [← pow_add, hexp, pow_succ, mul_comm]
  calc
    (t : ℝ) * (2 * ((ℓ - t + 1 : ℕ) : ℝ) *
      (((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
        ((2 : ℝ) ^ (2 * (ℓ - t) + 1) * ((ℓ - t + 1 : ℕ) : ℝ))) *
      (((2 * (t - 1)).choose (t - 1) : ℝ) / ((2 : ℝ) ^ (2 * t - 1) * (t : ℝ))) /
      ((2 * (ℓ : ℝ) - 1) *
        (((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ) / ((2 : ℝ) ^ (2 * ℓ - 1) * (ℓ : ℝ)))))
      = (2 * (2 : ℝ) ^ (2 * ℓ - 1) /
          ((2 : ℝ) ^ (2 * (ℓ - t) + 1) * (2 : ℝ) ^ (2 * t - 1))) *
          (((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
            (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
              ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ))) := by field_simp
    _ = ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
          (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
            ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
        rw [hpow_rel, div_self (by positivity), one_mul]

private lemma choose_catalan_ratio_eq {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    ((ℓ : ℝ) ^ 2) *
      (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
        ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) =
    ((t : ℝ) ^ 2) *
      (((ℓ.choose t : ℝ) ^ 2) / ((2 * (ℓ - 1)).choose (2 * (t - 1)) : ℝ)) := by
  set a := t - 1
  set b := ℓ - t
  have ht_eq : t = a + 1 := by omega
  have hℓ1_eq : ℓ - 1 = a + b := by omega
  have hℓ_eq : ℓ = a + b + 1 := by omega
  rw [ht_eq, hℓ1_eq, hℓ_eq]
  have hnat :
      (a + b + 1) ^ 2 * ((2 * a).choose a * (2 * b).choose b * (2 * (a + b)).choose (2 * a)) =
      (a + 1) ^ 2 * ((a + b + 1).choose (a + 1) ^ 2 * (2 * (a + b)).choose (a + b)) := by
    have hf1 : (2 * a).choose a * a ! * a ! = (2 * a)! := by
      simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ 2 * a)
    have hf2 : (2 * b).choose b * b ! * b ! = (2 * b)! := by
      simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ 2 * b)
    have hf3 : (2 * (a + b)).choose (a + b) * (a + b)! * (a + b)! = (2 * (a + b))! := by
      simpa [two_mul] using
        Nat.choose_mul_factorial_mul_factorial (by omega : a + b ≤ 2 * (a + b))
    have hf4 : (2 * (a + b)).choose (2 * a) * (2 * a)! * (2 * b)! = (2 * (a + b))! := by
      have hsub : 2 * (a + b) - 2 * a = 2 * b := by omega
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : 2 * a ≤ 2 * (a + b))
    have hf5 : (a + b + 1).choose (a + 1) * (a + 1)! * b ! = (a + b + 1)! := by
      have hsub : a + b + 1 - (a + 1) = b := by omega
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : a + 1 ≤ a + b + 1)
    have hfac_t : (a + 1)! = (a + 1) * a ! := Nat.factorial_succ a
    have hfac_l : (a + b + 1)! = (a + b + 1) * (a + b)! := Nat.factorial_succ (a + b)
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < a ! ^ 2 * b ! ^ 2 * (a + b)! ^ 2)
    calc
      (a + b + 1) ^ 2 * ((2 * a).choose a * (2 * b).choose b * (2 * (a + b)).choose (2 * a)) *
          (a ! ^ 2 * b ! ^ 2 * (a + b)! ^ 2)
        = (a + b + 1) ^ 2 * (a + b)! ^ 2 *
            (((2 * a).choose a * a ! * a !) * ((2 * b).choose b * b ! * b !) *
              (2 * (a + b)).choose (2 * a)) := by ring
      _ = ((a + b + 1) * (a + b)!) ^ 2 * ((2 * (a + b)).choose (2 * a) * (2 * a)! * (2 * b)!) := by
            rw [hf1, hf2]; ring
      _ = ((a + b + 1)!) ^ 2 * (2 * (a + b))! := by rw [← hfac_l, hf4]
      _ = ((a + b + 1).choose (a + 1) * (a + 1)! * b !) ^ 2 *
            ((2 * (a + b)).choose (a + b) * (a + b)! * (a + b)!) := by rw [hf5, hf3]
      _ = (a + 1) ^ 2 * ((a + b + 1).choose (a + 1) ^ 2 * (2 * (a + b)).choose (a + b)) *
            (a ! ^ 2 * b ! ^ 2 * (a + b)! ^ 2) := by rw [hfac_t]; ring
  have hreal :
      (((a + b + 1 : ℕ) : ℝ) ^ 2) *
        (((2 * a).choose a : ℝ) * ((2 * b).choose b : ℝ) * ((2 * (a + b)).choose (2 * a) : ℝ)) =
      (((a + 1 : ℕ) : ℝ) ^ 2) *
        ((((a + b + 1).choose (a + 1) : ℝ) ^ 2) * ((2 * (a + b)).choose (a + b) : ℝ)) := by
    exact_mod_cast hnat
  have hc1 : (((2 * (a + b)).choose (a + b) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((2 * (a + b)).choose (2 * a) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← mul_div_assoc, div_eq_iff hc1, ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hc2]
  linarith [hreal]

/-- **Theorem 1(i) (`\label{thm1}`, exact distribution)**: for the critical binary
Galton–Watson tree,
$\mathbb{P}(\mathcal{L} = t \mid L = \ell) =
\frac{t}{\ell(2\ell - 1)}\frac{\binom{\ell}{t}^2}{\binom{2(\ell - 1)}{2(t - 1)}}$
for all $1 \le t \le \ell$. -/
theorem theorem1_part1 {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    condSubtreeLeafProb binaryCriticalOffspring t ℓ =
      ((t : ℝ) / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1))) *
        (((ℓ.choose t : ℝ) ^ 2) / ((2 * (ℓ - 1)).choose (2 * (t - 1)) : ℝ)) := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2ℓ_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr (by omega)
    linarith
  have hmul := theorem1_mul_leaf_eq ht htl
  have hratio := choose_catalan_ratio_eq ht htl
  apply mul_left_cancel₀ ht_ne
  apply mul_left_cancel₀ hℓ_ne
  calc
    (ℓ : ℝ) * ((t : ℝ) * condSubtreeLeafProb binaryCriticalOffspring t ℓ)
      = (ℓ : ℝ) * (((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
          (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
            ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ))) := by rw [hmul]
    _ = (1 / (2 * (ℓ : ℝ) - 1)) * (((ℓ : ℝ) ^ 2) *
          (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
            ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ))) := by ring
    _ = (1 / (2 * (ℓ : ℝ) - 1)) * (((t : ℝ) ^ 2) *
          (((ℓ.choose t : ℝ) ^ 2) / ((2 * (ℓ - 1)).choose (2 * (t - 1)) : ℝ))) := by rw [hratio]
    _ = (ℓ : ℝ) * ((t : ℝ) * (((t : ℝ) / ((ℓ : ℝ) * (2 * (ℓ : ℝ) - 1))) *
          (((ℓ.choose t : ℝ) ^ 2) / ((2 * (ℓ - 1)).choose (2 * (t - 1)) : ℝ)))) := by
        field_simp

/-! ### 3. Theorem 1(ii): uniform small-subtree ratio, tightness, and expected leaf count -/

private noncomputable def scaledCentralBinom (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n

private lemma scaledCentralBinom_pos (n : ℕ) : 0 < scaledCentralBinom n := by
  rw [scaledCentralBinom]
  have hc : (0 : ℝ) < (2 * n).choose n := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

private lemma scaledCentralBinom_succ (n : ℕ) :
    scaledCentralBinom (n + 1) =
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * scaledCentralBinom n := by
  rw [scaledCentralBinom, scaledCentralBinom]
  have hstep : ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
    have hnat : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ n
    exact_mod_cast hnat
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2n2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_succ]
  calc
    ((2 * (n + 1)).choose (n + 1) : ℝ) / ((4 : ℝ) ^ n * 4)
      = (((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n * 4) := by field_simp
    _ = (2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n * 4) := by rw [hstep]
    _ = ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) := by
        push_cast; field_simp; ring

private lemma scaledCentralBinom_div_eq_prod {m k : ℕ} (hk : k ≤ m) :
    scaledCentralBinom (m - k) / scaledCentralBinom m =
      ∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hmk : m - k = d := by omega
  rw [hmk, hd]
  clear m hk hd hmk
  induction k with
  | zero => simp [div_self (scaledCentralBinom_pos d).ne']
  | succ k ih =>
    rw [show k + 1 + d = (k + d) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : d ≤ k + d), scaledCentralBinom_succ]
    have hpos : scaledCentralBinom (k + d) ≠ 0 := (scaledCentralBinom_pos (k + d)).ne'
    have h2j1 : 2 * ((k + d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2j2 : 2 * ((k + d : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have hstep :
        scaledCentralBinom d /
          (((2 * ((k + d : ℕ) : ℝ) + 1) / (2 * ((k + d : ℕ) : ℝ) + 2)) *
            scaledCentralBinom (k + d)) =
        (scaledCentralBinom d / scaledCentralBinom (k + d)) *
          (1 + 1 / (2 * ((k + d : ℕ) : ℝ) + 1)) := by
      field_simp; ring
    rw [hstep, ih]

private lemma one_add_pow_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) :
    ∀ k : ℕ, (k : ℝ) * x ≤ 1 / 2 → (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x
  | 0, _ => by simp
  | k + 1, hkx => by
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    rw [hk1] at hkx ⊢
    have hkx' : (k : ℝ) * x ≤ 1 / 2 := by nlinarith
    have ih := one_add_pow_le_one_add_two_mul hx0 k hkx'
    rw [pow_succ]
    have hmul : (1 + x) ^ k * (1 + x) ≤ (1 + 2 * (k : ℝ) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 2 * (k : ℝ) * x ^ 2 ≤ x := by
      calc
        2 * (k : ℝ) * x ^ 2 = (2 * ((k : ℝ) * x)) * x := by ring
        _ ≤ 1 * x := by nlinarith
        _ = x := one_mul x
    nlinarith

private lemma binary_cond_div_leafProb_eq {t ℓ : ℕ} (ht : 1 ≤ t) (htl : t ≤ ℓ) :
    condSubtreeLeafProb binaryCriticalOffspring t ℓ / leafProb binaryCriticalOffspring t =
      ((2 * ((ℓ - 1 : ℕ) : ℝ) + 2) / (2 * ((ℓ - 1 : ℕ) : ℝ) + 1)) *
        (scaledCentralBinom ((ℓ - 1) - (t - 1)) / scaledCentralBinom (ℓ - 1)) := by
  have hlt_pos : (leafProb binaryCriticalOffspring t) ≠ 0 := (binary_leafProb_pos ht).ne'
  rw [condSubtreeLeafProb_binary_eq ht htl, jointSubtreeLeafExpBin_eq ht htl]
  have hdiv :
      (2 * ((ℓ - t + 1 : ℕ) : ℝ) * leafProb binaryCriticalOffspring (ℓ - t + 1) *
        leafProb binaryCriticalOffspring t /
        ((2 * (ℓ : ℝ) - 1) * leafProb binaryCriticalOffspring ℓ)) /
      leafProb binaryCriticalOffspring t =
      (2 * ((ℓ - t + 1 : ℕ) : ℝ) * leafProb binaryCriticalOffspring (ℓ - t + 1)) /
        ((2 * (ℓ : ℝ) - 1) * leafProb binaryCriticalOffspring ℓ) := by
    field_simp
  rw [hdiv, binary_leafProb_eq (by omega : 1 ≤ ℓ - t + 1), binary_leafProb_eq (by omega : 1 ≤ ℓ),
    show ℓ - t + 1 - 1 = (ℓ - 1) - (t - 1) by omega,
    show 2 * (ℓ - t + 1) - 1 = 2 * ((ℓ - 1) - (t - 1)) + 1 by omega,
    show 2 * ℓ - 1 = 2 * (ℓ - 1) + 1 by omega, scaledCentralBinom, scaledCentralBinom]
  have h4a : (4 : ℝ) ^ ((ℓ - 1) - (t - 1)) = (2 : ℝ) ^ (2 * ((ℓ - 1) - (t - 1))) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have h4b : (4 : ℝ) ^ (ℓ - 1) = (2 : ℝ) ^ (2 * (ℓ - 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [h4a, h4b, pow_succ, pow_succ]
  have hcast_ℓ : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show ℓ = (ℓ - 1) + 1 by omega)
  rw [hcast_ℓ, show 2 * (((ℓ - 1 : ℕ) : ℝ) + 1) - 1 = 2 * ((ℓ - 1 : ℕ) : ℝ) + 1 by ring]
  have h1 : ((ℓ - t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((ℓ - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have h3 : 2 * ((ℓ - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (2 : ℝ) ^ (2 * ((ℓ - 1) - (t - 1))) ≠ 0 := by positivity
  have h5 : (2 : ℝ) ^ (2 * (ℓ - 1)) ≠ 0 := by positivity
  have h6 : (((2 * (ℓ - 1)).choose (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp

/-- **Theorem 1(ii) (uniform relative error bound)**: there exists $C > 0$ such that for every
$\ell \ge 2$ and every $1 \le t \le \ell / 2$,
$\left|\frac{\mathbb{P}(\mathcal{L} = t \mid L = \ell)}{\mathbb{P}(L = t)} - 1\right|
\le C\left(\ell^{-1/2} + \frac{t}{\ell}\right)$. -/
theorem theorem1_part2_uniform_ratio :
    ∃ C > 0, ∀ ℓ ≥ 2, ∀ t : ℕ, 1 ≤ t → t ≤ ℓ / 2 →
      |condSubtreeLeafProb binaryCriticalOffspring t ℓ / leafProb binaryCriticalOffspring t - 1| ≤
        C * (1 / Real.sqrt (ℓ : ℝ) + (t : ℝ) / (ℓ : ℝ)) := by
  refine ⟨4, by norm_num, fun ℓ hℓ t ht htl ↦ ?_⟩
  rw [binary_cond_div_leafProb_eq ht (by omega : t ≤ ℓ),
    scaledCentralBinom_div_eq_prod (by omega : t - 1 ≤ ℓ - 1)]
  set m := ℓ - 1
  set k := t - 1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hfac1_ge : 1 ≤ (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) := by
    rw [one_le_div h2m1_pos]; linarith
  have hfac1_le : (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) ≤ 1 + 1 / (ℓ : ℝ) := by
    have h2m1_ge : (ℓ : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : ℓ ≤ 2 * m + 1)
    calc
      (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) = 1 + 1 / (2 * (m : ℝ) + 1) := by field_simp; ring
      _ ≤ 1 + 1 / (ℓ : ℝ) := add_le_add_right (one_div_le_one_div_of_le hℓ_pos h2m1_ge) 1
  have hterm_ge : ∀ j ∈ Finset.Ico (m - k) m, (1 : ℝ) ≤ 1 + 1 / (2 * (j : ℝ) + 1) := by
    intro j _
    have : 0 ≤ 1 / (2 * (j : ℝ) + 1) := by positivity
    linarith
  have hterm_le : ∀ j ∈ Finset.Ico (m - k) m, 1 + 1 / (2 * (j : ℝ) + 1) ≤ 1 + 1 / (ℓ : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j1 : (ℓ : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast (by omega : ℓ ≤ 2 * j + 1)
    exact add_le_add_right (one_div_le_one_div_of_le hℓ_pos h2j1) 1
  have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)) :=
    calc
      (1 : ℝ) = ∏ _j ∈ Finset.Ico (m - k) m, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)) := by
        gcongr with j hj; exact hterm_ge j hj
  have hprod_le_pow :
      (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1))) ≤
        (1 + 1 / (ℓ : ℝ)) ^ k := by
    have hcard : (Finset.Ico (m - k) m).card = k := by rw [Nat.card_Ico]; omega
    calc
      (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)))
        ≤ ∏ _j ∈ Finset.Ico (m - k) m, (1 + 1 / (ℓ : ℝ)) := by
          gcongr with j hj
          rw [Finset.mem_Ico] at hj
          exact_mod_cast (by omega : ℓ ≤ 2 * j + 1)
      _ = (1 + 1 / (ℓ : ℝ)) ^ (Finset.Ico (m - k) m).card := Finset.prod_const _
      _ = (1 + 1 / (ℓ : ℝ)) ^ k := by rw [hcard]
  have hkx : (k : ℝ) * (1 / (ℓ : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hℓ_pos (by norm_num)]
    exact_mod_cast (by omega : k * 2 ≤ 1 * ℓ)
  have hprod_le :
      (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1))) ≤
        1 + 2 * (t : ℝ) / (ℓ : ℝ) := by
    have hk_le_t : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
    have hdiv_le : 2 * (k : ℝ) / (ℓ : ℝ) ≤ 2 * (t : ℝ) / (ℓ : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le_t zero_le_two) hℓ_pos.le
    calc
      (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)))
        ≤ (1 + 1 / (ℓ : ℝ)) ^ k := hprod_le_pow
      _ ≤ 1 + 2 * (k : ℝ) * (1 / (ℓ : ℝ)) :=
          one_add_pow_le_one_add_two_mul (by positivity) k hkx
      _ ≤ 1 + 2 * (t : ℝ) / (ℓ : ℝ) := by rw [mul_one_div]; linarith
  have hratio_ge :
      (1 : ℝ) ≤ ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) *
        ∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)) :=
    one_le_mul_of_one_le_of_one_le hfac1_ge hprod_ge
  have htl_half : (t : ℝ) / (ℓ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hℓ_pos (by norm_num)]
    exact_mod_cast (by omega : t * 2 ≤ 1 * ℓ)
  have h1_le_t : (1 : ℝ) / (ℓ : ℝ) ≤ (t : ℝ) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right (Nat.one_le_cast.mpr ht) hℓ_pos.le
  have hpos_rhs : (0 : ℝ) ≤ 1 + 2 * (t : ℝ) / (ℓ : ℝ) := by positivity
  have hratio_le :
      ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) *
        (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1))) ≤
      1 + 4 * (1 / Real.sqrt (ℓ : ℝ) + (t : ℝ) / (ℓ : ℝ)) := by
    have hsqrt_nn : 0 ≤ 1 / Real.sqrt (ℓ : ℝ) := by positivity
    calc
      ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) *
          (∏ j ∈ Finset.Ico (m - k) m, (1 + 1 / (2 * (j : ℝ) + 1)))
        ≤ (1 + 1 / (ℓ : ℝ)) * (1 + 2 * (t : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul hfac1_le hprod_le (zero_le_one.trans hprod_ge) (by positivity)
      _ ≤ (1 + (t : ℝ) / (ℓ : ℝ)) * (1 + 2 * (t : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_rhs
      _ = 1 + 3 * ((t : ℝ) / (ℓ : ℝ)) + 2 * ((t : ℝ) / (ℓ : ℝ)) ^ 2 := by ring
      _ ≤ 1 + 4 * ((t : ℝ) / (ℓ : ℝ)) := by nlinarith
      _ ≤ 1 + 4 * (1 / Real.sqrt (ℓ : ℝ) + (t : ℝ) / (ℓ : ℝ)) := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hratio_ge)]
  linarith

/-- **Theorem 1(ii) (little-$o$ regime)**: for any sequence $t(\ell)$ with $t(\ell) \ge 1$ for
$\ell \ge 1$ and $t(\ell)/\ell \to 0$, $\mathbb{P}(\mathcal{L} = t(\ell) \mid L = \ell) /
\mathbb{P}(L = t(\ell)) \to 1$ as $\ell \to \infty$. -/
theorem theorem1_part2_littleo {t : ℕ → ℕ}
    (ht1 : ∀ ℓ ≥ 1, 1 ≤ t ℓ)
    (hto : Tendsto (fun ℓ : ℕ ↦ (t ℓ : ℝ) / (ℓ : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun ℓ : ℕ ↦
      condSubtreeLeafProb binaryCriticalOffspring (t ℓ) ℓ /
        leafProb binaryCriticalOffspring (t ℓ)) atTop (𝓝 1) := by
  obtain ⟨C, _, hbound⟩ := theorem1_part2_uniform_ratio
  have hsqrt : Tendsto (fun ℓ : ℕ ↦ 1 / Real.sqrt (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrhs : Tendsto (fun ℓ : ℕ ↦ C * (1 / Real.sqrt (ℓ : ℝ) + (t ℓ : ℝ) / (ℓ : ℝ)))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hsqrt.add hto).const_mul C
  have hev_half : ∀ᶠ ℓ : ℕ in atTop, t ℓ ≤ ℓ / 2 := by
    filter_upwards [eventually_ge_atTop 2,
      hto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ℓ hℓ2 hlt
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [div_lt_div_iff₀ hℓ_pos (by norm_num)] at hlt
    have hnat : t ℓ * 2 < 1 * ℓ := by exact_mod_cast hlt
    omega
  have hdiff0 : Tendsto (fun ℓ : ℕ ↦
      condSubtreeLeafProb binaryCriticalOffspring (t ℓ) ℓ /
        leafProb binaryCriticalOffspring (t ℓ) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [eventually_ge_atTop 2, hev_half] with ℓ hℓ2 hhalf
    rw [Real.norm_eq_abs]; exact hbound ℓ hℓ2 (t ℓ) (ht1 ℓ (by omega)) hhalf
  simpa only [sub_add_cancel, zero_add] using hdiff0.add_const (1 : ℝ)

/-- **Theorem 1(ii) (fixed-$t$ limit)**: for every fixed $t \ge 1$,
$\lim_{\ell \to \infty} \mathbb{P}(\mathcal{L} = t \mid L = \ell) = \mathbb{P}(L = t)$. -/
theorem theorem1_part2_tendsto_fixed {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun ℓ : ℕ ↦ condSubtreeLeafProb binaryCriticalOffspring t ℓ)
      atTop (𝓝 (leafProb binaryCriticalOffspring t)) := by
  obtain ⟨C, _, hbound⟩ := theorem1_part2_uniform_ratio
  have hsqrt : Tendsto (fun ℓ : ℕ ↦ 1 / Real.sqrt (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlin : Tendsto (fun ℓ : ℕ ↦ (t : ℝ) / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs : Tendsto (fun ℓ : ℕ ↦ C * (1 / Real.sqrt (ℓ : ℝ) + (t : ℝ) / (ℓ : ℝ)))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hsqrt.add hlin).const_mul C
  have hdiff0 : Tendsto (fun ℓ : ℕ ↦
      condSubtreeLeafProb binaryCriticalOffspring t ℓ /
        leafProb binaryCriticalOffspring t - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [eventually_ge_atTop (max 2 (2 * t))] with ℓ hℓ
    rw [Real.norm_eq_abs]
    exact hbound ℓ (le_trans (le_max_left _ _) hℓ) t ht
      (by have := le_trans (le_max_right _ _) hℓ; omega)
  have hrat : Tendsto (fun ℓ : ℕ ↦
      condSubtreeLeafProb binaryCriticalOffspring t ℓ /
        leafProb binaryCriticalOffspring t) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hdiff0.add_const (1 : ℝ)
  have hmul := hrat.mul_const (leafProb binaryCriticalOffspring t)
  rw [one_mul] at hmul
  exact hmul.congr fun ℓ ↦ div_mul_cancel₀ _ (binary_leafProb_pos ht).ne'

/-- **Theorem 1(ii) (tightness)**: the sequence of conditional subtree leaf distributions
$\{\mathbb{P}(\mathcal{L} = \cdot \mid L = \ell)\}_{\ell \ge 1}$ is tight. -/
theorem theorem1_part2_tight :
    ∀ ε > 0, ∃ K : ℕ, ∀ ℓ ≥ 1,
      1 - ε ≤ ∑ t ∈ Finset.Icc 1 K, condSubtreeLeafProb binaryCriticalOffspring t ℓ := by
  intro ε hε
  have hsum1 := (hasSum_leafProb_eq_one binaryCriticalOffspring).tendsto_sum_nat
  have hIcc_tendsto :
      Tendsto (fun K : ℕ ↦ ∑ t ∈ Finset.Icc 1 K, leafProb binaryCriticalOffspring t)
        atTop (𝓝 1) := by
    refine (hsum1.comp (tendsto_add_atTop_nat 1)).congr fun K ↦ ?_
    dsimp only [Function.comp_apply]
    have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), leafProb_zero, zero_add]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hIcc_tendsto.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1)))
  have hfin_lim : ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t) →
      Tendsto (fun ℓ : ℕ ↦ ∑ t ∈ s, condSubtreeLeafProb binaryCriticalOffspring t ℓ)
        atTop (𝓝 (∑ t ∈ s, leafProb binaryCriticalOffspring t)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs; simp_rw [Finset.sum_insert ha]
      exact (theorem1_part2_tendsto_fixed (hs a (Finset.mem_insert_self a s))).add
        (ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((hfin_lim (Finset.Icc 1 K₀) fun t ht ↦ (Finset.mem_Icc.mp ht).1).eventually
      (lt_mem_nhds (hK₀ K₀ le_rfl)))
  refine ⟨max K₀ L₀, fun ℓ hℓ ↦ ?_⟩
  have hmono_of : ∀ {M : ℕ}, M ≤ max K₀ L₀ →
      ∑ t ∈ Finset.Icc 1 M, condSubtreeLeafProb binaryCriticalOffspring t ℓ ≤
        ∑ t ∈ Finset.Icc 1 (max K₀ L₀), condSubtreeLeafProb binaryCriticalOffspring t ℓ :=
    fun hM ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM)
      (fun t _ _ ↦ condSubtreeLeafProb_nonneg _ t ℓ)
  by_cases hbig : L₀ ≤ ℓ
  · linarith [hL₀ ℓ hbig, hmono_of (le_max_left K₀ L₀)]
  · have h1 := sum_condSubtreeLeafProb_eq_one binaryCriticalOffspring (binary_leafProb_pos hℓ)
    linarith [hmono_of (le_trans (Nat.le_of_not_ge hbig) (le_max_right K₀ L₀))]

/-- Conditional expected number of leaves $\mathbb{E}[\mathcal{L} \mid L = \ell] =
\sum_{t=1}^\ell t\,\mathbb{P}(\mathcal{L} = t \mid L = \ell)$ of a uniformly random subtree in
the critical binary Galton–Watson tree. -/
noncomputable def binaryCondExpSubtreeLeaves (ℓ : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 ℓ, (t : ℝ) * condSubtreeLeafProb binaryCriticalOffspring t ℓ

open scoped NNReal in
private lemma centralBinom_vandermonde (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) = (4 : ℝ) ^ n := by
  let a : ℕ → ℝ := fun k ↦ Ring.multichoose (1 / 2 : ℝ) k
  have hmc_eq : ∀ k : ℕ, ((2 * k).choose k : ℝ) = (4 : ℝ) ^ k * a k :=
    fun k ↦ Nat.cast_two_mul_choose_eq_four_pow_mul_multichoose k
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    have hc : (0 : ℝ) ≤ (2 * k).choose k := Nat.cast_nonneg _
    have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h := hmc_eq k
    nlinarith
  have hanti : ∀ (x : ℝ) (k : ℕ),
      (∑ ij ∈ Finset.antidiagonal k, a ij.1 * x ^ ij.1 * (a ij.2 * x ^ ij.2)) =
        (∑ i ∈ Finset.range (k + 1), a i * a (k - i)) * x ^ k := by
    intro x k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * x ^ i * (a j * x ^ j)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : x ^ i * x ^ (k - i) = x ^ k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc
      a i * x ^ i * (a (k - i) * x ^ (k - i)) = a i * a (k - i) * (x ^ i * x ^ (k - i)) := by ring
      _ = a i * a (k - i) * x ^ k := by rw [hpow]
  have hfps := Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose (1 / 2)
  have hhasSum : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ a k * x ^ k) (1 / (1 - x) ^ (1 / 2 : ℝ)) := by
    intro x hx
    have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
      exact hx
    have hs := hfps.hasSum hball
    rw [zero_add] at hs
    exact hs.congr_fun fun k ↦ by simp [a, smul_eq_mul, mul_comm]
  have hsum_abs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k : ℕ ↦ a k * r ^ k := fun r hr0 hr1 ↦
    (hhasSum r (by rwa [abs_of_nonneg hr0])).summable
  have hfun_eq : ∀ x : ℝ, |x| < 1 / 2 →
      (∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), a i * a (k - i)) * x ^ k) =
        ∑' k : ℕ, (1 : ℝ) * x ^ k := by
    intro x hx
    have hx1 : |x| < 1 := by linarith
    have hs := hhasSum x hx1
    have hsumm_norm : Summable fun k : ℕ ↦ ‖a k * x ^ k‖ :=
      (hsum_abs |x| (abs_nonneg x) hx1).congr fun k ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha_nonneg k), Real.norm_eq_abs]
    have hfg : Summable fun p : ℕ × ℕ ↦ (a p.1 * x ^ p.1) * (a p.2 * x ^ p.2) :=
      Summable.of_norm ((hsumm_norm.mul_of_nonneg hsumm_norm
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm)
    have hprod := hs.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs.summable hfg
    simp_rw [hanti x] at hprod
    rw [← hprod, hs.tsum_eq]
    have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx1).2]
    have hsq : (1 / (1 - x) ^ (1 / 2 : ℝ)) * (1 / (1 - x) ^ (1 / 2 : ℝ)) = 1 / (1 - x) := by
      rw [div_mul_div_comm, one_mul, ← Real.rpow_add h1x]; norm_num
    rw [hsq]
    simp_rw [one_mul]
    rw [tsum_geometric_of_abs_lt_one hx1, one_div]
  let p₁ := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ ∑ i ∈ Finset.range (k + 1), a i * a (k - i)
  let p₂ := FormalMultilinearSeries.ofScalars ℝ fun _ ↦ (1 : ℝ)
  have hr1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p₁.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_nnNorm p₁ (r := (1 / 2 : ℝ≥0)) ?_
    have hhalf := hsum_abs (1 / 2) (by norm_num) (by norm_num)
    have hsumm := hhalf.mul_of_nonneg hhalf
      (fun k ↦ mul_nonneg (ha_nonneg k) (by positivity))
      (fun k ↦ mul_nonneg (ha_nonneg k) (by positivity))
    rw [← NNReal.summable_coe]
    refine summable_of_sum_range_le
      (c := ∑' ij : ℕ × ℕ,
        a ij.1 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.1 * (a ij.2 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.2))
      (fun _ ↦ NNReal.coe_nonneg _) fun N ↦ ?_
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint Finset.antidiagonal :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hij ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))
    calc
      (∑ k ∈ Finset.range N, ((‖p₁ k‖₊ * (1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ))
        = ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
            a ij.1 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.1 * (a ij.2 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hanti ((1 / 2 : ℝ≥0) : ℝ) k]
          simp only [p₁, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
            FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg
              (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) (ha_nonneg (k - i)))]
      _ = ∑ ij ∈ (Finset.range N).biUnion Finset.antidiagonal,
            a ij.1 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.1 * (a ij.2 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.2) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' ij : ℕ × ℕ,
            a ij.1 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.1 * (a ij.2 * ((1 / 2 : ℝ≥0) : ℝ) ^ ij.2) :=
          hsumm.sum_le_tsum _ fun ij _ ↦
            mul_nonneg (mul_nonneg (ha_nonneg ij.1) (by positivity))
              (mul_nonneg (ha_nonneg ij.2) (by positivity))
  have hr2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p₂.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_nnNorm p₂ (r := (1 / 2 : ℝ≥0)) ?_
    rw [← NNReal.summable_coe]
    simpa [p₂, FormalMultilinearSeries.ofScalars_norm] using
      summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos_half : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.mpr (by norm_num)
  have hfps1 := (p₁.hasFPowerSeriesOnBall (lt_of_lt_of_le hpos_half hr1)).mono hpos_half hr1
  have hfps2 := (p₂.hasFPowerSeriesOnBall (lt_of_lt_of_le hpos_half hr2)).mono hpos_half hr2
  have hev : p₁.sum =ᶠ[𝓝 0] p₂.sum := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hpos_half] with x hx
    rw [Metric.mem_eball, edist_zero_right, ENNReal.coe_nnreal_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hx
    simpa [p₁, p₂, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, mul_comm] using hfun_eq x hx
  have hser := hfps1.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hfps2.hasFPowerSeriesAt hev
  have hconv_eq : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), a i * a (k - i) = 1 := fun k ↦ by
    have hk := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p k (fun _ ↦ (1 : ℝ))) hser
    simpa [p₁, p₂, FormalMultilinearSeries.ofScalars_apply_eq] using hk
  calc
    ∑ k ∈ Finset.range (n + 1),
        ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ)
      = ∑ k ∈ Finset.range (n + 1), (4 : ℝ) ^ n * (a k * a (n - k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [hmc_eq k, hmc_eq (n - k)]
        have hpow : (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) = (4 : ℝ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc
          (4 : ℝ) ^ k * a k * ((4 : ℝ) ^ (n - k) * a (n - k))
            = ((4 : ℝ) ^ k * (4 : ℝ) ^ (n - k)) * (a k * a (n - k)) := by ring
          _ = (4 : ℝ) ^ n * (a k * a (n - k)) := by rw [hpow]
    _ = (4 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by rw [← Finset.mul_sum]
    _ = (4 : ℝ) ^ n := by rw [hconv_eq n, mul_one]

/-- Exact closed-form conditional expected leaf count of a uniformly random subtree in a
conditioned critical binary Galton–Watson tree with $\ell \ge 1$ leaves:
$\mathbb{E}[\mathcal{L} \mid L = \ell] =
\frac{\ell}{2\ell - 1}\frac{4^{\ell - 1}}{\binom{2(\ell - 1)}{\ell - 1}}$. -/
theorem binaryCondExpSubtreeLeaves_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    binaryCondExpSubtreeLeaves ℓ =
      ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
        ((4 : ℝ) ^ (ℓ - 1) / ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
  rw [binaryCondExpSubtreeLeaves]
  have hsum :
      (∑ t ∈ Finset.Icc 1 ℓ, (t : ℝ) * condSubtreeLeafProb binaryCriticalOffspring t ℓ) =
      ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
        ((∑ t ∈ Finset.Icc 1 ℓ,
          ((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ)) /
          ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
    calc
      (∑ t ∈ Finset.Icc 1 ℓ, (t : ℝ) * condSubtreeLeafProb binaryCriticalOffspring t ℓ)
        = ∑ t ∈ Finset.Icc 1 ℓ,
            ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
              (((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ) /
                ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_Icc] at ht
          exact theorem1_mul_leaf_eq ht.1 ht.2
      _ = ((ℓ : ℝ) / (2 * (ℓ : ℝ) - 1)) *
            ((∑ t ∈ Finset.Icc 1 ℓ,
              ((2 * (t - 1)).choose (t - 1) : ℝ) * ((2 * (ℓ - t)).choose (ℓ - t) : ℝ)) /
              ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_div]
  rw [hsum]
  congr 2
  have hIcc : Finset.Icc 1 ℓ = (Finset.range ((ℓ - 1) + 1)).image (fun k ↦ k + 1) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ht ↦ ⟨t - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hcongr :
      (∑ k ∈ Finset.range ((ℓ - 1) + 1),
        ((2 * (k + 1 - 1)).choose (k + 1 - 1) : ℝ) *
          ((2 * (ℓ - (k + 1))).choose (ℓ - (k + 1)) : ℝ)) =
      ∑ k ∈ Finset.range ((ℓ - 1) + 1),
        ((2 * k).choose k : ℝ) * ((2 * ((ℓ - 1) - k)).choose ((ℓ - 1) - k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show k + 1 - 1 = k by omega, show ℓ - (k + 1) = (ℓ - 1) - k by omega]
  rw [hcongr, centralBinom_vandermonde (ℓ - 1)]

/-- **Theorem 1(ii) (conditional expectation asymptotic)**: for the critical binary
Galton–Watson tree, $\mathbb{E}[\mathcal{L} \mid L = \ell] \sim \frac{\sqrt{\pi \ell}}{2}$ as
$\ell \to \infty$. -/
theorem theorem1_part2_condExp_asymptotic :
    Tendsto
      (fun ℓ : ℕ ↦ binaryCondExpSubtreeLeaves ℓ / (Real.sqrt (Real.pi * (ℓ : ℝ)) / 2))
      atTop (𝓝 1) := by
  have hrecip_m :
      Tendsto (fun m : ℕ ↦ ((4 : ℝ) ^ m / Real.sqrt (Real.pi * m)) / ((2 * m).choose m : ℝ))
        atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun m ↦
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')).mp
      Nat.isEquivalent_two_mul_choose.symm
  have hrecip :
      Tendsto (fun ℓ : ℕ ↦ ((4 : ℝ) ^ (ℓ - 1) / Real.sqrt (Real.pi * ((ℓ - 1 : ℕ) : ℝ))) /
        ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) atTop (𝓝 1) :=
    hrecip_m.comp (tendsto_sub_atTop_nat 1)
  have hlin : Tendsto (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ)) / (2 * (ℓ : ℝ) - 1)) atTop (𝓝 1) := by
    have hev : (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ)) / (2 * (ℓ : ℝ) - 1)) =ᶠ[atTop]
        fun ℓ : ℕ ↦ (1 : ℝ) / (1 - (1 / 2 : ℝ) / (ℓ : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
      have h2ℓ_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ ℓ := Nat.ofNat_le_cast.mpr hℓ; linarith
      field_simp
    refine Tendsto.congr' hev.symm ?_
    have h0 : Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) / (ℓ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) / (ℓ : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hdiv : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((1 : ℝ) - (1 / 2 : ℝ) / (ℓ : ℝ)))
        atTop (𝓝 ((1 : ℝ) / 1)) :=
      tendsto_const_nhds.div hsub one_ne_zero
    rwa [div_one] at hdiv
  have hsqrt_ratio : Tendsto (fun ℓ : ℕ ↦ Real.sqrt (((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) atTop (𝓝 1) := by
    have hrat : Tendsto (fun ℓ : ℕ ↦ ((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) atTop (𝓝 1) := by
      have hev : (fun ℓ : ℕ ↦ ((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) =ᶠ[atTop]
          fun ℓ : ℕ ↦ 1 - 1 / (ℓ : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hℓ, Nat.cast_one]; field_simp
      refine Tendsto.congr' hev.symm ?_
      have h0 : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / (ℓ : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hrat
  have hprod :
      Tendsto (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ)) / (2 * (ℓ : ℝ) - 1)) *
        (((4 : ℝ) ^ (ℓ - 1) / Real.sqrt (Real.pi * ((ℓ - 1 : ℕ) : ℝ))) /
          ((2 * (ℓ - 1)).choose (ℓ - 1) : ℝ)) *
        Real.sqrt (((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one] using (hlin.mul hrecip).mul hsqrt_ratio
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  rw [binaryCondExpSubtreeLeaves_eq (by omega : 1 ≤ ℓ)]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_div : Real.sqrt (((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) =
      Real.sqrt (Real.pi * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt (Real.pi * (ℓ : ℝ)) := by
    rw [Real.sqrt_div hℓ1_pos.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp
  rw [hsqrt_div]
  have h2ℓ_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ := Nat.ofNat_le_cast.mpr hℓ; linarith
  have hc_ne : (((2 * (ℓ - 1)).choose (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hs1_ne : Real.sqrt (Real.pi * (ℓ : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos hℓ_pos)
  have hs2_ne : Real.sqrt (Real.pi * ((ℓ - 1 : ℕ) : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos hℓ1_pos)
  field_simp

end Papers.arxiv_2305_03690
