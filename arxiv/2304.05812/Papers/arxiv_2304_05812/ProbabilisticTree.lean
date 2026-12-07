module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.DeterministicTree
public import Papers.arxiv_2304_05812.PTrip
public import Papers.arxiv_2304_05812.ProbabilisticExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bottom-Up Probabilistic Pareto Analysis on Treelike Attack Trees

Formalizes Section 9 (*Treelike ATs, probabilistic setting*) and Appendix E of
Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`):

- **Extended expected attribute map `CdpAttackTree.evalProbSubtreeTriple`** (`EA_v`): maps each
  subtree attack `x ∈ A_v` to `(ĉ_v(x), d̂_{E,v}(x), PS_v(x, v)) ∈ PTrip`, with root projection
  recovering `Set.range P.evalExpAttr` and treelike gate decomposition.
- **Recursive incomplete probabilistic Pareto front `CdpAttackTree.incompleteProbPF`**
  (`C_U^P(v)`, Eqs. (11)–(13)): defined by well-founded recursion along reverse DAG reachability,
  with unfolding equations at `BAS`, `OR`, and `AND` nodes, finiteness, and budget-filtered range
  inclusion.
- **Correctness of bottom-up recurrence and main tree theorems**:
  - `paretoMin_incompleteProbPF_eq`: `paretoMin (C_U^P(v)) = m_U(EA_v(A_v))` unconditionally at
    every node `v` of a binary treelike cdp-AT;
  - `incompleteProbPF_eq_minU_of_ne_bas`: `C_U^P(v) = m_U(EA_v(A_v))` unconditionally at every
    non-BAS internal gate `v`;
  - `incompleteProbPF_eq_minU_of_pos_cost_prob`: `C_U^P(v) = m_U(EA_v(A_v))` at every node
    (including BAS leaves) when all BAS costs and probabilities are strictly positive, paired with
    1-node BAS counterexamples when `c(v) = 0` or `p(v) = 0`;
  - `edgc_eq_sup_incompleteProbPF`,
    `cedpf_eq_paretoMin_proj_incompleteProbPF`, and
    `cged_eq_inf_incompleteProbPF`: unconditional recovery of `EDgC`, `CEDPF`, and `CgED` from
    `C_U^P(R_T)`.
- **Deterministic-to-probabilistic reduction & double-OR example**: embedding
  `CdAttackTree.toCdpAttackTree` (`p ≡ 1`) preserving expected damage, `CEDPF`, `EDgC`, `CgED`,
  subtree triples, and incomplete Pareto fronts `incompleteDetPF` via `DTrip.toPTrip`, plus exact
  verification of the `C_U^P` column in Example 10 (`doubleOrCDP`).

## Main declarations

- `Papers.arxiv_2304_05812.CdpAttackTree.evalProbSubtreeTriple`,
  `CdpAttackTree.toAttrPair_image_range_evalProbSubtreeTriple_root`,
  `CdpAttackTree.range_evalProbSubtreeTriple_bas`,
  `CdpAttackTree.range_evalProbSubtreeTriple_and`,
  `CdpAttackTree.range_evalProbSubtreeTriple_or`
- `Papers.arxiv_2304_05812.CdpAttackTree.incompleteProbPF`,
  `CdpAttackTree.incompleteProbPF_bas`, `CdpAttackTree.incompleteProbPF_or`,
  `CdpAttackTree.incompleteProbPF_and`, `CdpAttackTree.incompleteProbPF_finite`,
  `CdpAttackTree.incompleteProbPF_subset_filterBudget`
- `Papers.arxiv_2304_05812.CdpAttackTree.paretoMin_incompleteProbPF_eq`,
  `CdpAttackTree.incompleteProbPF_eq_minU_of_ne_bas`,
  `CdpAttackTree.incompleteProbPF_eq_minU_of_pos_cost_prob`,
  `Papers.arxiv_2304_05812.incompleteProbPF_bas_ne_minU_zero_cost`,
  `Papers.arxiv_2304_05812.incompleteProbPF_bas_ne_minU_zero_prob`
- `Papers.arxiv_2304_05812.CdpAttackTree.edgc_eq_sup_incompleteProbPF`,
  `CdpAttackTree.cedpf_eq_paretoMin_proj_incompleteProbPF`,
  `CdpAttackTree.cged_eq_inf_incompleteProbPF`
- `Papers.arxiv_2304_05812.CdAttackTree.toCdpAttackTree`,
  `Papers.arxiv_2304_05812.CdAttackTree.toCdpAttackTree_incompleteProbPF`,
  `Papers.arxiv_2304_05812.higherUpLeftAT_isBinary`,
  `Papers.arxiv_2304_05812.doubleOrCDP_incompleteProbPF_left`,
  `Papers.arxiv_2304_05812.doubleOrCDP_incompleteProbPF_right`,
  `Papers.arxiv_2304_05812.doubleOrCDP_incompleteProbPF_top`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 9, Appendix E):
  - Section 9 (`C_U^P` definition and Eqs. (11)–(13), L790–801):
    `CdpAttackTree.incompleteProbPF`, `incompleteProbPF_bas`, `incompleteProbPF_or`,
    `incompleteProbPF_and`
  - Theorem 8 (L804–806, L1461–1470): `CdpAttackTree.edgc_eq_sup_incompleteProbPF`
  - Theorem 9 (L808–810, L1472–1486): `CdpAttackTree.cedpf_eq_paretoMin_proj_incompleteProbPF`,
    `CdpAttackTree.cged_eq_inf_incompleteProbPF`
  - Example 10 (L821–829): `higherUpLeftAT_isBinary`,
    `doubleOrCDP_incompleteProbPF_left`, `doubleOrCDP_incompleteProbPF_right`,
    `doubleOrCDP_incompleteProbPF_top`
  - Appendix E (L1350–1361,
    L1437–1459): `CdpAttackTree.evalProbSubtreeTriple`,
    `range_evalProbSubtreeTriple_{bas,and,or}`, `paretoMin_incompleteProbPF_eq`,
    `incompleteProbPF_eq_minU_of_ne_bas`, `incompleteProbPF_eq_minU_of_pos_cost_prob`,
    `CdAttackTree.toCdpAttackTree`

## Formalization Notes

In `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 9 Eq. (11) and Appendix E
Theorem 10, L1356–1361), for a BAS leaf `v` with `c(v) ≤ U`, Eq. (11)
defines `C_U^P(v) = {(0, 0, 0), (c(v), p(v) d(v), p(v))}` without applying `paretoMin`. When
`c(v) = 0` and `p(v) > 0`, `(0, p(v) d(v), p(v))` strictly dominates `(0, 0, 0)`, and when
`c(v) > 0` and `p(v) = 0`, `(0, 0, 0)` strictly dominates `(c(v), 0, 0)`, so `C_U^P(v)` contains
two triples whereas `m_U(EA_v(A_v))` contains one (`incompleteProbPF_bas_ne_minU_zero_cost`,
`incompleteProbPF_bas_ne_minU_zero_prob`). At every non-BAS internal node `v`, the outer `m_U` in
Eqs. (12)–(13) absorbs dominated leaf triples so `C_U^P(v) = m_U(EA_v(A_v))` holds unconditionally
(`incompleteProbPF_eq_minU_of_ne_bas`), `paretoMin (C_U^P(v)) = m_U(EA_v(A_v))` holds at every
node (`paretoMin_incompleteProbPF_eq`), and `EDgC`/`CEDPF` hold unconditionally even for 1-node
BAS trees.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

namespace CdpAttackTree

section SubtreeTriple

/-- Extended expected attribute map `EA_v(x) = (ĉ_v(x), d̂_{E,v}(x), PS_v(x, v))` evaluating an
attack `x` on the sub-attack tree `P.subtree v` as a probabilistic attribute triple in `PTrip`. -/
noncomputable def evalProbSubtreeTriple {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (v : V) (x : (P.subtree v).tree.Attack) : PTrip :=
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let _ : DecidableEq (P.tree.subtreeNodes v) := Classical.decEq _
  ⟨(P.subtree v).toCdAttackTree.totalCost x,
   (P.subtree v).expectedDamage x,
   (P.subtree v).probStructureFun x (P.subtree v).tree.root⟩

/-- Definitional unfolding of `CdpAttackTree.evalProbSubtreeTriple`. -/
lemma evalProbSubtreeTriple_def {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (v : V) (x : (P.subtree v).tree.Attack) :
    P.evalProbSubtreeTriple v x =
      let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
      let _ : DecidableEq (P.tree.subtreeNodes v) := Classical.decEq _
      ⟨(P.subtree v).toCdAttackTree.totalCost x,
       (P.subtree v).expectedDamage x,
       (P.subtree v).probStructureFun x (P.subtree v).tree.root⟩ := by rfl

/-- Cost coordinate of `evalProbSubtreeTriple` under any `Fintype` instance on `subtreeNodes v`. -/
theorem evalProbSubtreeTriple_cost {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (v : V) [Fintype (P.tree.subtreeNodes v)] (x : (P.subtree v).tree.Attack) :
    (P.evalProbSubtreeTriple v x).cost = (P.subtree v).toCdAttackTree.totalCost x := by
  rw [evalProbSubtreeTriple_def]
  exact congrArg (fun inst : Fintype (P.tree.subtreeNodes v) ↦
    @CdAttackTree.totalCost _ inst (P.subtree v).toCdAttackTree x) (Subsingleton.elim _ _)

/-- Expected-damage coordinate of `evalProbSubtreeTriple` under any `Fintype` and `DecidableEq`
instances on `subtreeNodes v`. -/
theorem evalProbSubtreeTriple_damage {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (v : V) [instF : Fintype (P.tree.subtreeNodes v)]
    [instD : DecidableEq (P.tree.subtreeNodes v)] (x : (P.subtree v).tree.Attack) :
    (P.evalProbSubtreeTriple v x).damage = (P.subtree v).expectedDamage x := by
  apply NNReal.coe_inj.mp
  let instF₀ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let instD₀ : DecidableEq (P.tree.subtreeNodes v) := Classical.decEq _
  change (@expectedDamage _ instF₀ instD₀ (P.subtree v) x : ℝ) =
    (@expectedDamage _ instF instD (P.subtree v) x : ℝ)
  rw [@expectedDamage_def _ instF₀ instD₀, @expectedDamage_def _ instF instD]
  have hF : instF₀ = instF := Subsingleton.elim _ _
  subst hF
  exact Finset.sum_congr
    (congrArg (@Finset.univ ((P.subtree v).tree.Attack)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

/-- Root-activation probability coordinate of `evalProbSubtreeTriple` under any `Fintype` and
`DecidableEq` instances on `subtreeNodes v`. -/
theorem evalProbSubtreeTriple_prob {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (v : V) [instF : Fintype (P.tree.subtreeNodes v)]
    [instD : DecidableEq (P.tree.subtreeNodes v)] (x : (P.subtree v).tree.Attack) :
    (P.evalProbSubtreeTriple v x).prob =
      (P.subtree v).probStructureFun x (P.subtree v).tree.root := by
  apply Subtype.ext
  let instF₀ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let instD₀ : DecidableEq (P.tree.subtreeNodes v) := Classical.decEq _
  change ((@probStructureFun _ instF₀ instD₀ (P.subtree v) x (P.subtree v).tree.root :
      Set.Icc (0 : ℝ) 1) : ℝ) =
    ((@probStructureFun _ instF instD (P.subtree v) x (P.subtree v).tree.root :
      Set.Icc (0 : ℝ) 1) : ℝ)
  rw [@probStructureFun_coe _ instF₀ instD₀, @probStructureFun_coe _ instF instD]
  have hF : instF₀ = instF := Subsingleton.elim _ _
  subst hF
  exact Finset.sum_congr
    (congrArg (@Finset.univ ((P.subtree v).tree.Attack)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

/-- Under the all-false attack on `P.subtree v`, `evalProbSubtreeTriple` evaluates to `(0, 0, 0)`.
-/
@[simp]
theorem evalProbSubtreeTriple_bot {V : Type*} [Fintype V] (P : CdpAttackTree V) (v : V) :
    P.evalProbSubtreeTriple v (fun _ ↦ false) = ⟨0, 0, 0⟩ := by
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let _ : DecidableEq (P.tree.subtreeNodes v) := Classical.decEq _
  refine PTrip.ext ?_ ?_ (Subtype.ext ?_)
  · rw [P.evalProbSubtreeTriple_cost v, CdAttackTree.totalCost_bot]
  · rw [P.evalProbSubtreeTriple_damage v, expectedDamage_bot]
  · rw [P.evalProbSubtreeTriple_prob v, probStructureFun_coe, Set.Icc.coe_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y ≤ fun _ ↦ false
    · have hy0 : y = fun _ ↦ false := funext fun b ↦ Bool.eq_false_iff.mpr fun h ↦ by
        have hle := hy b
        rw [h] at hle
        exact Bool.false_ne_true (hle rfl)
      subst hy0
      simp [AttackTree.structureFun_bot]
    · split_ifs
      · simp [actualizedProb_def, hy]
      · rfl

/-- The image `Set.range (P.evalProbSubtreeTriple v)` is finite for every node `v`. -/
theorem range_evalProbSubtreeTriple_finite {V : Type*} [Fintype V] (P : CdpAttackTree V) (v : V) :
    (Set.range (P.evalProbSubtreeTriple v)).Finite := by
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  exact Set.finite_range (P.evalProbSubtreeTriple v)

private lemma evalProbSubtreeTriple_root_toAttrPair {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (x : P.tree.Attack) :
    (P.evalProbSubtreeTriple P.tree.root (fun b ↦ x ⟨b.1.1, b.2⟩)).toAttrPair =
      P.evalExpAttr x := by
  let r := P.tree.root
  let _ : Fintype (P.tree.subtreeNodes r) := Fintype.ofFinite _
  let x_r : (P.subtree r).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
  let eBas : (P.subtree r).tree.Bas ≃ P.tree.Bas :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, P.tree.reachable_from_root b.1⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eNode : P.tree.subtreeNodes r ≃ V :=
    { toFun := fun w ↦ w.1
      invFun := fun w ↦ ⟨w, P.tree.reachable_from_root w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply AttrPair.ext
  · rw [PTrip.toAttrPair_cost, CdpAttackTree.evalExpAttr_cost]
    rw [P.evalProbSubtreeTriple_cost r x_r, CdAttackTree.totalCost_def, CdAttackTree.totalCost_def]
    exact Fintype.sum_equiv eBas _ _ fun _ ↦ rfl
  · rw [PTrip.toAttrPair_damage, CdpAttackTree.evalExpAttr_damage]
    apply NNReal.coe_inj.mp
    rw [P.evalProbSubtreeTriple_damage r x_r,
      P.expectedDamage_subtree_eq r x x_r (fun _ ↦ rfl),
      P.expectedDamage_eq_sum_probStructureFun x]
    exact Fintype.sum_equiv eNode _ _ fun _ ↦ rfl

/-- Projecting the root extended expected attribute range `EA_{R_T}(A_{R_T})` to `AttrPair`
recovers the global expected attribute range `Set.range P.evalExpAttr`. -/
theorem toAttrPair_image_range_evalProbSubtreeTriple_root {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) :
    PTrip.toAttrPair '' Set.range (P.evalProbSubtreeTriple P.tree.root) =
      Set.range P.evalExpAttr := by
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨x_r, rfl⟩, rfl⟩
    let x : P.tree.Attack := fun b ↦ x_r ⟨⟨b.1, P.tree.reachable_from_root b.1⟩, b.2⟩
    have hx : (fun b : (P.subtree P.tree.root).tree.Bas ↦ x ⟨b.1.1, b.2⟩) = x_r := rfl
    exact ⟨x, by rw [← P.evalProbSubtreeTriple_root_toAttrPair x, hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨P.evalProbSubtreeTriple P.tree.root (fun b ↦ x ⟨b.1.1, b.2⟩), ⟨_, rfl⟩,
      P.evalProbSubtreeTriple_root_toAttrPair x⟩

/-- At a basic attack step `v`, the extended expected attribute range `EA_v(A_v)` consists of
`(0, 0, 0)` and `(c(v), p(v) d(v), p(v))`. -/
theorem range_evalProbSubtreeTriple_bas {V : Type*} [Fintype V] (P : CdpAttackTree V)
    {v : V} (hv : P.tree.nodeType v = .bas) :
    Set.range (P.evalProbSubtreeTriple v) =
      {⟨0, 0, 0⟩,
       ⟨P.cost ⟨v, hv⟩, probNNReal (P.prob ⟨v, hv⟩) * P.damage v, P.prob ⟨v, hv⟩⟩} := by
  classical
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  have huniq_node : ∀ w : P.tree.subtreeNodes v, w = ⟨v, .refl⟩ := by
    rintro ⟨w, hvw⟩
    rcases hvw.cases_head with rfl | ⟨u, hvu, -⟩
    · rfl
    · exact False.elim (((P.tree.bas_iff_isSink v).mp hv).not_adj u hvu)
  let b₀ : (P.subtree v).tree.Bas := ⟨⟨v, .refl⟩, hv⟩
  have huniq_bas : ∀ b : (P.subtree v).tree.Bas, b = b₀ := fun b ↦
    Subtype.ext (huniq_node b.1)
  have huniv_node : (Finset.univ : Finset (P.tree.subtreeNodes v)) = {⟨v, .refl⟩} := by
    ext w; simp [huniq_node w]
  have huniv_bas : (Finset.univ : Finset (P.subtree v).tree.Bas) = {b₀} := by
    ext b; simp [huniq_bas b]
  have htrue_eval : P.evalProbSubtreeTriple v (fun _ ↦ true) =
      ⟨P.cost ⟨v, hv⟩, probNNReal (P.prob ⟨v, hv⟩) * P.damage v, P.prob ⟨v, hv⟩⟩ := by
    have hprob : (P.subtree v).probStructureFun (fun _ ↦ true) ⟨v, .refl⟩ = P.prob ⟨v, hv⟩ := by
      apply Subtype.ext
      have hb := (P.subtree v).probStructureFun_bas (fun _ ↦ true) (v := ⟨v, .refl⟩) hv
      simpa using hb
    refine PTrip.ext ?_ ?_ ?_
    · rw [P.evalProbSubtreeTriple_cost v, CdAttackTree.totalCost_def, huniv_bas,
        Finset.sum_singleton]
      rfl
    · apply NNReal.coe_inj.mp
      rw [P.evalProbSubtreeTriple_damage v, (P.subtree v).expectedDamage_eq_sum_probStructureFun,
        huniv_node, Finset.sum_singleton, hprob]
      push_cast [coe_probNNReal]
      rfl
    · rw [P.evalProbSubtreeTriple_prob v]
      exact hprob
  ext t
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    cases hx : x b₀
    · have hx0 : x = fun _ ↦ false := funext fun b ↦ by rw [huniq_bas b, hx]
      rw [hx0, evalProbSubtreeTriple_bot]
      exact .inl rfl
    · have hx1 : x = fun _ ↦ true := funext fun b ↦ by rw [huniq_bas b, hx]
      rw [hx1, htrue_eval]
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ false, P.evalProbSubtreeTriple_bot v⟩
    · exact ⟨fun _ ↦ true, htrue_eval⟩

private lemma totalCost_subtree_eq_filter {V : Type*} [Fintype V]
    (P : CdpAttackTree V) (u : V) [Fintype (P.tree.subtreeNodes u)]
    [DecidablePred (· ∈ P.tree.subtreeNodes u)]
    (x : P.tree.Attack) (x_u : (P.subtree u).tree.Attack)
    (hx : ∀ b : (P.subtree u).tree.Bas, x_u b = x ⟨b.1.1, b.2⟩) :
    (P.subtree u).toCdAttackTree.totalCost x_u =
      ∑ b ∈ Finset.univ.filter (fun b : P.tree.Bas ↦ b.1 ∈ P.tree.subtreeNodes u),
        if x b then P.cost b else 0 := by
  classical
  let emb : (P.subtree u).tree.Bas ↪ P.tree.Bas :=
    ⟨fun b ↦ ⟨b.1.1, b.2⟩,
     fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : P.tree.Bas ↦ z.1) h))⟩
  have hmap : (Finset.univ : Finset (P.subtree u).tree.Bas).map emb =
      Finset.univ.filter (fun b : P.tree.Bas ↦ b.1 ∈ P.tree.subtreeNodes u) := by
    ext ⟨w, hw⟩
    rw [Finset.mem_map, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, emb]
    exact ⟨fun ⟨b, hb⟩ ↦ by cases hb; exact b.1.2,
      fun hmem ↦ ⟨⟨⟨w, hmem⟩, hw⟩, rfl⟩⟩
  rw [CdAttackTree.totalCost_def, ← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [emb, hx b]
  rfl

private lemma totalCost_subtree_eq_add_of_isTreelike {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : P.tree.nodeType v ≠ .bas)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂)
    [Fintype (P.tree.subtreeNodes v)]
    [Fintype (P.tree.subtreeNodes v₁)]
    [Fintype (P.tree.subtreeNodes v₂)]
    (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (x₁ : (P.subtree v₁).tree.Attack)
    (x₂ : (P.subtree v₂).tree.Attack)
    (hxv : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩)
    (hx₁ : ∀ b : (P.subtree v₁).tree.Bas, x₁ b = x ⟨b.1.1, b.2⟩)
    (hx₂ : ∀ b : (P.subtree v₂).tree.Bas, x₂ b = x ⟨b.1.1, b.2⟩) :
    (P.subtree v).toCdAttackTree.totalCost x_v =
      (P.subtree v₁).toCdAttackTree.totalCost x₁ +
        (P.subtree v₂).toCdAttackTree.totalCost x₂ := by
  classical
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hdisj := (AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne).1
  rw [totalCost_subtree_eq_filter P v x x_v hxv,
    totalCost_subtree_eq_filter P v₁ x x₁ hx₁,
    totalCost_subtree_eq_filter P v₂ x x₂ hx₂]
  let S₀ := Finset.univ.filter (fun b : P.tree.Bas ↦ b.1 ∈ P.tree.subtreeNodes v)
  let S₁ := Finset.univ.filter (fun b : P.tree.Bas ↦ b.1 ∈ P.tree.subtreeNodes v₁)
  let S₂ := Finset.univ.filter (fun b : P.tree.Bas ↦ b.1 ∈ P.tree.subtreeNodes v₂)
  have hS₀ : S₀ = S₁ ∪ S₂ := by
    ext b
    rw [Finset.mem_union]
    simp only [S₀, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [AttackTree.subtreeNodes_eq_of_isBinary hch, Set.mem_insert_iff, Set.mem_union]
    exact ⟨fun h ↦ h.resolve_left (fun hbv ↦ hv (hbv ▸ b.2)), Or.inr⟩
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
  change ∑ b ∈ S₀, _ = (∑ b ∈ S₁, _) + ∑ b ∈ S₂, _
  rw [hS₀, Finset.sum_union hdisjS]

private lemma evalProbSubtreeTriple_and_of_agree {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : P.tree.nodeType v = .and)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂)
    (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (x₁ : (P.subtree v₁).tree.Attack)
    (x₂ : (P.subtree v₂).tree.Attack)
    (hxv : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩)
    (hx₁ : ∀ b : (P.subtree v₁).tree.Bas, x₁ b = x ⟨b.1.1, b.2⟩)
    (hx₂ : ∀ b : (P.subtree v₂).tree.Bas, x₂ b = x ⟨b.1.1, b.2⟩) :
    P.evalProbSubtreeTriple v x_v =
      PTrip.combAnd (P.damage v)
        (P.evalProbSubtreeTriple v₁ x₁) (P.evalProbSubtreeTriple v₂ x₂) := by
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let _ : Fintype (P.tree.subtreeNodes v₁) := Fintype.ofFinite _
  let _ : Fintype (P.tree.subtreeNodes v₂) := Fintype.ofFinite _
  have hv_ne : P.tree.nodeType v ≠ .bas := by rw [hv]; decide
  have hpv : ((P.evalProbSubtreeTriple v x_v).prob : ℝ) = (P.probStructureFun x v : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v x_v]
    exact P.probStructureFun_subtree_eq v x x_v hxv ⟨v, .refl⟩
  have hp1 : ((P.evalProbSubtreeTriple v₁ x₁).prob : ℝ) = (P.probStructureFun x v₁ : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v₁ x₁]
    exact P.probStructureFun_subtree_eq v₁ x x₁ hx₁ ⟨v₁, .refl⟩
  have hp2 : ((P.evalProbSubtreeTriple v₂ x₂).prob : ℝ) = (P.probStructureFun x v₂ : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v₂ x₂]
    exact P.probStructureFun_subtree_eq v₂ x x₂ hx₂ ⟨v₂, .refl⟩
  have hand := P.probStructureFun_and_of_isTreelike htree x hv hch hne
  refine PTrip.ext ?_ ?_ (Subtype.ext ?_)
  · rw [PTrip.combAnd_cost, P.evalProbSubtreeTriple_cost v, P.evalProbSubtreeTriple_cost v₁,
      P.evalProbSubtreeTriple_cost v₂]
    exact totalCost_subtree_eq_add_of_isTreelike P htree hv_ne hch hne x x_v x₁ x₂ hxv hx₁ hx₂
  · apply NNReal.coe_inj.mp
    rw [PTrip.combAnd_damage, P.evalProbSubtreeTriple_damage v,
      P.evalProbSubtreeTriple_damage v₁, P.evalProbSubtreeTriple_damage v₂]
    push_cast
    rw [coe_probNNReal, coe_probMul, hp1, hp2, ← hand]
    exact P.expectedDamage_eq_add_of_isTreelike htree hch hne x x_v x₁ x₂ hxv hx₁ hx₂
  · rw [PTrip.combAnd_prob, coe_probMul, hpv, hp1, hp2, hand]

private lemma evalProbSubtreeTriple_or_of_agree {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : P.tree.nodeType v = .or)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂)
    (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (x₁ : (P.subtree v₁).tree.Attack)
    (x₂ : (P.subtree v₂).tree.Attack)
    (hxv : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩)
    (hx₁ : ∀ b : (P.subtree v₁).tree.Bas, x₁ b = x ⟨b.1.1, b.2⟩)
    (hx₂ : ∀ b : (P.subtree v₂).tree.Bas, x₂ b = x ⟨b.1.1, b.2⟩) :
    P.evalProbSubtreeTriple v x_v =
      PTrip.combOr (P.damage v)
        (P.evalProbSubtreeTriple v₁ x₁) (P.evalProbSubtreeTriple v₂ x₂) := by
  let _ : Fintype (P.tree.subtreeNodes v) := Fintype.ofFinite _
  let _ : Fintype (P.tree.subtreeNodes v₁) := Fintype.ofFinite _
  let _ : Fintype (P.tree.subtreeNodes v₂) := Fintype.ofFinite _
  have hv_ne : P.tree.nodeType v ≠ .bas := by rw [hv]; decide
  have hpv : ((P.evalProbSubtreeTriple v x_v).prob : ℝ) = (P.probStructureFun x v : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v x_v]
    exact P.probStructureFun_subtree_eq v x x_v hxv ⟨v, .refl⟩
  have hp1 : ((P.evalProbSubtreeTriple v₁ x₁).prob : ℝ) = (P.probStructureFun x v₁ : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v₁ x₁]
    exact P.probStructureFun_subtree_eq v₁ x x₁ hx₁ ⟨v₁, .refl⟩
  have hp2 : ((P.evalProbSubtreeTriple v₂ x₂).prob : ℝ) = (P.probStructureFun x v₂ : ℝ) := by
    rw [P.evalProbSubtreeTriple_prob v₂ x₂]
    exact P.probStructureFun_subtree_eq v₂ x x₂ hx₂ ⟨v₂, .refl⟩
  have hor := P.probStructureFun_or_of_isTreelike htree x hv hch hne
  refine PTrip.ext ?_ ?_ (Subtype.ext ?_)
  · rw [PTrip.combOr_cost, P.evalProbSubtreeTriple_cost v, P.evalProbSubtreeTriple_cost v₁,
      P.evalProbSubtreeTriple_cost v₂]
    exact totalCost_subtree_eq_add_of_isTreelike P htree hv_ne hch hne x x_v x₁ x₂ hxv hx₁ hx₂
  · apply NNReal.coe_inj.mp
    rw [PTrip.combOr_damage, P.evalProbSubtreeTriple_damage v,
      P.evalProbSubtreeTriple_damage v₁, P.evalProbSubtreeTriple_damage v₂]
    push_cast
    rw [coe_probNNReal, coe_probStar, hp1, hp2, ← hor]
    exact P.expectedDamage_eq_add_of_isTreelike htree hch hne x x_v x₁ x₂ hxv hx₁ hx₂
  · rw [PTrip.combOr_prob, coe_probStar, hpv, hp1, hp2, hor]

/-- In a treelike cdp-AT, at an internal `AND`-gate `v` with distinct children `v₁ ≠ v₂`,
`EA_v(A_v) = EA_{v₁}(A_{v₁}) △_{d(v)} EA_{v₂}(A_{v₂})`. -/
theorem range_evalProbSubtreeTriple_and {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : P.tree.nodeType v = .and)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    Set.range (P.evalProbSubtreeTriple v) =
      PTrip.combAndSet (P.damage v)
        (Set.range (P.evalProbSubtreeTriple v₁))
        (Set.range (P.evalProbSubtreeTriple v₂)) := by
  classical
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hdisj := (AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne).1
  ext t
  simp only [Set.mem_range, PTrip.mem_combAndSet_iff]
  constructor
  · rintro ⟨x_v, rfl⟩
    let x : P.tree.Attack := fun b ↦
      if h : b.1 ∈ P.tree.subtreeNodes v then x_v ⟨⟨b.1, h⟩, b.2⟩ else false
    let x₁ : (P.subtree v₁).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    let x₂ : (P.subtree v₂).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    refine ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, ?_⟩
    exact (evalProbSubtreeTriple_and_of_agree P htree hv hch hne x x_v x₁ x₂
      (fun b ↦ by dsimp only [x]; rw [dite_eq_left b.1.2])
      (fun _ ↦ rfl)
      (fun _ ↦ rfl)).symm
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
    let x : P.tree.Attack := fun b ↦
      if h₁ : b.1 ∈ P.tree.subtreeNodes v₁ then x₁ ⟨⟨b.1, h₁⟩, b.2⟩
      else if h₂ : b.1 ∈ P.tree.subtreeNodes v₂ then x₂ ⟨⟨b.1, h₂⟩, b.2⟩
      else false
    let x_v : (P.subtree v).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    refine ⟨x_v, evalProbSubtreeTriple_and_of_agree P htree hv hch hne x x_v x₁ x₂
      (fun _ ↦ rfl)
      (fun b ↦ by dsimp only [x]; rw [dite_eq_left b.1.2])
      (fun b ↦ by
        dsimp only [x]
        rw [dite_eq_right (Set.disjoint_right.mp hdisj b.1.2), dite_eq_left b.1.2])⟩

/-- In a treelike cdp-AT, at an internal `OR`-gate `v` with distinct children `v₁ ≠ v₂`,
`EA_v(A_v) = EA_{v₁}(A_{v₁}) ▽_{d(v)} EA_{v₂}(A_{v₂})`. -/
theorem range_evalProbSubtreeTriple_or {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : P.tree.nodeType v = .or)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    Set.range (P.evalProbSubtreeTriple v) =
      PTrip.combOrSet (P.damage v)
        (Set.range (P.evalProbSubtreeTriple v₁))
        (Set.range (P.evalProbSubtreeTriple v₂)) := by
  classical
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hdisj := (AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne).1
  ext t
  simp only [Set.mem_range, PTrip.mem_combOrSet_iff]
  constructor
  · rintro ⟨x_v, rfl⟩
    let x : P.tree.Attack := fun b ↦
      if h : b.1 ∈ P.tree.subtreeNodes v then x_v ⟨⟨b.1, h⟩, b.2⟩ else false
    let x₁ : (P.subtree v₁).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    let x₂ : (P.subtree v₂).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    refine ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, ?_⟩
    exact (evalProbSubtreeTriple_or_of_agree P htree hv hch hne x x_v x₁ x₂
      (fun b ↦ by dsimp only [x]; rw [dite_eq_left b.1.2])
      (fun _ ↦ rfl)
      (fun _ ↦ rfl)).symm
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
    let x : P.tree.Attack := fun b ↦
      if h₁ : b.1 ∈ P.tree.subtreeNodes v₁ then x₁ ⟨⟨b.1, h₁⟩, b.2⟩
      else if h₂ : b.1 ∈ P.tree.subtreeNodes v₂ then x₂ ⟨⟨b.1, h₂⟩, b.2⟩
      else false
    let x_v : (P.subtree v).tree.Attack := fun b ↦ x ⟨b.1.1, b.2⟩
    refine ⟨x_v, evalProbSubtreeTriple_or_of_agree P htree hv hch hne x x_v x₁ x₂
      (fun _ ↦ rfl)
      (fun b ↦ by dsimp only [x]; rw [dite_eq_left b.1.2])
      (fun b ↦ by
        dsimp only [x]
        rw [dite_eq_right (Set.disjoint_right.mp hdisj b.1.2), dite_eq_left b.1.2])⟩

end SubtreeTriple

section IncompleteProbPF

/-- Auxiliary well-founded recursive definition of `CdpAttackTree.incompleteProbPF`. -/
noncomputable def incompleteProbPFAux {V : Type*} [Finite V] (P : CdpAttackTree V)
    (U : WithTop NNReal) : V → Set PTrip :=
  (AttackTree.wellFounded_revTransGen P.tree).fix fun v rec ↦
    if hv : P.tree.nodeType v = .bas then
      if (P.cost ⟨v, hv⟩ : WithTop NNReal) ≤ U then
        {⟨0, 0, 0⟩, ⟨P.cost ⟨v, hv⟩, probNNReal (P.prob ⟨v, hv⟩) * P.damage v, P.prob ⟨v, hv⟩⟩}
      else
        {⟨0, 0, 0⟩}
    else match P.tree.nodeType v with
    | .bas => ∅
    | .or =>
      ⋃ (v₁ : V) (hv₁ : P.tree.graph.Adj v v₁) (v₂ : V) (hv₂ : P.tree.graph.Adj v v₂)
        (_ : v₁ ≠ v₂),
        PTrip.minU U (PTrip.combOrSet (P.damage v)
          (rec v₁ (TransGen.single hv₁)) (rec v₂ (TransGen.single hv₂)))
    | .and =>
      ⋃ (v₁ : V) (hv₁ : P.tree.graph.Adj v v₁) (v₂ : V) (hv₂ : P.tree.graph.Adj v v₂)
        (_ : v₁ ≠ v₂),
        PTrip.minU U (PTrip.combAndSet (P.damage v)
          (rec v₁ (TransGen.single hv₁)) (rec v₂ (TransGen.single hv₂)))

/-- Recursive bottom-up incomplete probabilistic Pareto front `C_U^P(v) ⊆ PTrip` at node `v`
under cost budget `U ∈ [0, ∞]`. -/
noncomputable def incompleteProbPF {V : Type*} [Finite V] (P : CdpAttackTree V)
    (U : WithTop NNReal) (v : V) : Set PTrip :=
  P.incompleteProbPFAux U v

/-- Definitional unfolding of `CdpAttackTree.incompleteProbPF`. -/
lemma incompleteProbPF_def {V : Type*} [Finite V] (P : CdpAttackTree V)
    (U : WithTop NNReal) (v : V) :
    P.incompleteProbPF U v = P.incompleteProbPFAux U v := by rfl

/-- Unfolding equation for `incompleteProbPF` at a basic attack step `v`. -/
theorem incompleteProbPF_bas {V : Type*} [Finite V] (P : CdpAttackTree V)
    (U : WithTop NNReal) {v : V} (hv : P.tree.nodeType v = .bas) :
    P.incompleteProbPF U v =
      if (P.cost ⟨v, hv⟩ : WithTop NNReal) ≤ U then
        {⟨0, 0, 0⟩, ⟨P.cost ⟨v, hv⟩, probNNReal (P.prob ⟨v, hv⟩) * P.damage v, P.prob ⟨v, hv⟩⟩}
      else
        {⟨0, 0, 0⟩} := by
  rw [incompleteProbPF, incompleteProbPFAux, WellFounded.fix_eq]
  simp [hv]

/-- Unfolding equation for `incompleteProbPF` at a binary `OR`-gate `v` with distinct children
`v₁ ≠ v₂`. -/
theorem incompleteProbPF_or {V : Type*} [Fintype V] [DecidableEq V] (P : CdpAttackTree V)
    (U : WithTop NNReal) {v v₁ v₂ : V} (hv : P.tree.nodeType v = .or)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    P.incompleteProbPF U v =
      PTrip.minU U (PTrip.combOrSet (P.damage v)
        (P.incompleteProbPF U v₁) (P.incompleteProbPF U v₂)) := by
  have hv_nbas : P.tree.nodeType v ≠ .bas := by rw [hv]; decide
  have hadj : ∀ w : V, P.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂ := fun w ↦ by
    rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]
  have hv₁ : P.tree.graph.Adj v v₁ := (hadj v₁).mpr (.inl rfl)
  have hv₂ : P.tree.graph.Adj v v₂ := (hadj v₂).mpr (.inr rfl)
  have hunf : P.incompleteProbPF U v =
      ⋃ (u₁ : V) (hu₁ : P.tree.graph.Adj v u₁) (u₂ : V) (hu₂ : P.tree.graph.Adj v u₂)
        (_ : u₁ ≠ u₂),
        PTrip.minU U (PTrip.combOrSet (P.damage v)
          (P.incompleteProbPF U u₁) (P.incompleteProbPF U u₂)) := by
    rw [incompleteProbPF, incompleteProbPFAux, WellFounded.fix_eq, dite_eq_right hv_nbas]
    simp only [hv]
    rfl
  rw [hunf]
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hne', ht⟩
    rcases (hadj u₁).mp hu₁ with rfl | rfl <;> rcases (hadj u₂).mp hu₂ with rfl | rfl
    · exact absurd rfl hne'
    · exact ht
    · rwa [PTrip.combOrSet_comm] at ht
    · exact absurd rfl hne'
  · intro ht
    exact ⟨v₁, hv₁, v₂, hv₂, hne, ht⟩

/-- Unfolding equation for `incompleteProbPF` at a binary `AND`-gate `v` with distinct children
`v₁ ≠ v₂`. -/
theorem incompleteProbPF_and {V : Type*} [Fintype V] [DecidableEq V] (P : CdpAttackTree V)
    (U : WithTop NNReal) {v v₁ v₂ : V} (hv : P.tree.nodeType v = .and)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    P.incompleteProbPF U v =
      PTrip.minU U (PTrip.combAndSet (P.damage v)
        (P.incompleteProbPF U v₁) (P.incompleteProbPF U v₂)) := by
  have hv_nbas : P.tree.nodeType v ≠ .bas := by rw [hv]; decide
  have hadj : ∀ w : V, P.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂ := fun w ↦ by
    rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]
  have hv₁ : P.tree.graph.Adj v v₁ := (hadj v₁).mpr (.inl rfl)
  have hv₂ : P.tree.graph.Adj v v₂ := (hadj v₂).mpr (.inr rfl)
  have hunf : P.incompleteProbPF U v =
      ⋃ (u₁ : V) (hu₁ : P.tree.graph.Adj v u₁) (u₂ : V) (hu₂ : P.tree.graph.Adj v u₂)
        (_ : u₁ ≠ u₂),
        PTrip.minU U (PTrip.combAndSet (P.damage v)
          (P.incompleteProbPF U u₁) (P.incompleteProbPF U u₂)) := by
    rw [incompleteProbPF, incompleteProbPFAux, WellFounded.fix_eq, dite_eq_right hv_nbas]
    simp only [hv]
    rfl
  rw [hunf]
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hne', ht⟩
    rcases (hadj u₁).mp hu₁ with rfl | rfl <;> rcases (hadj u₂).mp hu₂ with rfl | rfl
    · exact absurd rfl hne'
    · exact ht
    · rwa [PTrip.combAndSet_comm] at ht
    · exact absurd rfl hne'
  · intro ht
    exact ⟨v₁, hv₁, v₂, hv₂, hne, ht⟩

/-- `P.incompleteProbPF U v` is finite for every node `v` and budget `U`. -/
theorem incompleteProbPF_finite {V : Type*} [Finite V] (P : CdpAttackTree V)
    (U : WithTop NNReal) (v : V) : (P.incompleteProbPF U v).Finite := by
  induction v using (AttackTree.wellFounded_revTransGen P.tree).induction with
  | h v ih =>
    by_cases hv : P.tree.nodeType v = .bas
    · rw [P.incompleteProbPF_bas U hv]
      split_ifs <;> simp
    · rw [incompleteProbPF, incompleteProbPFAux, WellFounded.fix_eq, dite_eq_right hv]
      cases ht : P.tree.nodeType v with
      | bas => exact absurd ht hv
      | or =>
        exact Set.finite_iUnion fun u₁ ↦ Set.finite_iUnion fun hu₁ ↦
          Set.finite_iUnion fun u₂ ↦ Set.finite_iUnion fun hu₂ ↦
            Set.finite_iUnion fun _ ↦ PTrip.minU_finite
              (PTrip.combOrSet_finite (ih u₁ (.single hu₁)) (ih u₂ (.single hu₂)))
      | and =>
        exact Set.finite_iUnion fun u₁ ↦ Set.finite_iUnion fun hu₁ ↦
          Set.finite_iUnion fun u₂ ↦ Set.finite_iUnion fun hu₂ ↦
            Set.finite_iUnion fun _ ↦ PTrip.minU_finite
              (PTrip.combAndSet_finite (ih u₁ (.single hu₁)) (ih u₂ (.single hu₂)))

private lemma incompleteProbPF_bas_eq_filterBudget {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (U : WithTop NNReal) {v : V} (hv : P.tree.nodeType v = .bas) :
    P.incompleteProbPF U v = PTrip.filterBudget U (Set.range (P.evalProbSubtreeTriple v)) := by
  rw [P.incompleteProbPF_bas U hv, P.range_evalProbSubtreeTriple_bas hv]
  ext t
  rw [PTrip.mem_filterBudget_iff]
  split_ifs with hU
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.1⟩
    rintro (rfl | rfl)
    · exact ⟨.inl rfl, bot_le⟩
    · exact ⟨.inr rfl, hU⟩
  · simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun ht ↦ ⟨.inl ht, ht ▸ bot_le⟩, ?_⟩
    rintro ⟨rfl | rfl, htU⟩
    · rfl
    · exact absurd htU hU

private lemma incompleteProbPF_aux_pair {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    paretoMin (P.incompleteProbPF U v) = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) ∧
      (P.tree.nodeType v ≠ .bas →
        P.incompleteProbPF U v = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v))) := by
  classical
  induction v using (AttackTree.wellFounded_revTransGen P.tree).induction with
  | h v ih =>
    cases hvt : P.tree.nodeType v with
    | bas =>
      refine ⟨?_, fun hne ↦ absurd rfl hne⟩
      rw [P.incompleteProbPF_bas_eq_filterBudget U hvt, PTrip.minU_def]
    | or =>
      have hv_nbas : P.tree.nodeType v ≠ .bas := by rw [hvt]; decide
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_of_isBinary hbin hv_nbas
      have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have ih₁ := (ih v₁ (.single hv₁)).1
      have ih₂ := (ih v₂ (.single hv₂)).1
      have heq : P.incompleteProbPF U v =
          PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) := by
        rw [P.incompleteProbPF_or U hvt hch hne,
          ← PTrip.filterBudget_paretoMin,
          ← PTrip.paretoMin_combOrSet_left (P.damage v) (P.incompleteProbPF_finite U v₁),
          ← PTrip.paretoMin_combOrSet_right (P.damage v) (P.incompleteProbPF_finite U v₂),
          PTrip.filterBudget_paretoMin, ih₁, ih₂,
          PTrip.minU_combOrSet_minU U (P.damage v)
            (P.range_evalProbSubtreeTriple_finite v₁) (P.range_evalProbSubtreeTriple_finite v₂),
          ← P.range_evalProbSubtreeTriple_or htree hvt hch hne]
      exact ⟨by rw [heq, PTrip.minU_def, paretoMin_paretoMin], fun _ ↦ heq⟩
    | and =>
      have hv_nbas : P.tree.nodeType v ≠ .bas := by rw [hvt]; decide
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_of_isBinary hbin hv_nbas
      have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have ih₁ := (ih v₁ (.single hv₁)).1
      have ih₂ := (ih v₂ (.single hv₂)).1
      have heq : P.incompleteProbPF U v =
          PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) := by
        rw [P.incompleteProbPF_and U hvt hch hne,
          ← PTrip.filterBudget_paretoMin,
          ← PTrip.paretoMin_combAndSet_left (P.damage v) (P.incompleteProbPF_finite U v₁),
          ← PTrip.paretoMin_combAndSet_right (P.damage v) (P.incompleteProbPF_finite U v₂),
          PTrip.filterBudget_paretoMin, ih₁, ih₂,
          PTrip.minU_combAndSet_minU U (P.damage v)
            (P.range_evalProbSubtreeTriple_finite v₁) (P.range_evalProbSubtreeTriple_finite v₂),
          ← P.range_evalProbSubtreeTriple_and htree hvt hch hne]
      exact ⟨by rw [heq, PTrip.minU_def, paretoMin_paretoMin], fun _ ↦ heq⟩

/-- On any binary treelike cdp-AT, `paretoMin (P.incompleteProbPF U v)` equals the exact
budget-restricted Pareto front `PTrip.minU U (Set.range (P.evalProbSubtreeTriple v))` at every
node `v` (including BAS leaves with zero cost or zero probability). -/
theorem paretoMin_incompleteProbPF_eq {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    paretoMin (P.incompleteProbPF U v) =
      PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) :=
  (P.incompleteProbPF_aux_pair htree hbin U v).1

/-- On any binary treelike cdp-AT, at every non-BAS internal node `v`,
`P.incompleteProbPF U v = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v))` holds
unconditionally. -/
theorem incompleteProbPF_eq_minU_of_ne_bas {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (U : WithTop NNReal)
    {v : V} (hv : P.tree.nodeType v ≠ .bas) :
    P.incompleteProbPF U v = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) :=
  (P.incompleteProbPF_aux_pair htree hbin U v).2 hv

/-- On any binary treelike cdp-AT, every triple in `P.incompleteProbPF U v` is a budget-feasible
extended expected attribute triple of `P.subtree v`. -/
theorem incompleteProbPF_subset_filterBudget {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    P.incompleteProbPF U v ⊆ PTrip.filterBudget U (Set.range (P.evalProbSubtreeTriple v)) := by
  by_cases hv : P.tree.nodeType v = .bas
  · rw [P.incompleteProbPF_bas_eq_filterBudget U hv]
  · rw [P.incompleteProbPF_eq_minU_of_ne_bas htree hbin U hv]
    exact PTrip.minU_subset_filterBudget U _

/-- When every basic attack step has strictly positive cost and strictly positive success
probability, `P.incompleteProbPF U v = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v))`
holds at every node `v` (including BAS leaves). -/
theorem incompleteProbPF_eq_minU_of_pos_cost_prob {V : Type*} [Fintype V] (P : CdpAttackTree V)
    (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary)
    (hpos : ∀ b : P.tree.Bas, 0 < P.cost b ∧ 0 < (P.prob b : ℝ))
    (U : WithTop NNReal) (v : V) :
    P.incompleteProbPF U v = PTrip.minU U (Set.range (P.evalProbSubtreeTriple v)) := by
  by_cases hv : P.tree.nodeType v = .bas
  · rw [← P.paretoMin_incompleteProbPF_eq htree hbin U v, P.incompleteProbPF_bas U hv]
    obtain ⟨hc_pos, hp_pos⟩ := hpos ⟨v, hv⟩
    split_ifs with hU
    · symm
      ext t
      rw [mem_paretoMin_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
      rcases ht with rfl | rfl
      · rintro s (rfl | rfl) hlt
        · exact lt_irrefl _ hlt
        · have hc0 : P.cost ⟨v, hv⟩ ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).1
          exact hc_pos.not_ge hc0
      · rintro s (rfl | rfl) hlt
        · have hp0 : (P.prob ⟨v, hv⟩ : ℝ) ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).2.2
          exact hp_pos.not_ge hp0
        · exact lt_irrefl _ hlt
    · symm
      ext t
      rw [mem_paretoMin_iff]
      simp only [Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1,
        fun ht ↦ ⟨ht, fun s hs hlt ↦ by rw [ht, hs] at hlt; exact lt_irrefl _ hlt⟩⟩
  · exact P.incompleteProbPF_eq_minU_of_ne_bas htree hbin U hv

end IncompleteProbPF

section MainTreeTheorems

/-- On a binary treelike cdp-AT, the maximal expected damage `P.edgc U` within budget `U` equals
`sup {d | ∃ c p, (c, d, p) ∈ C_U^P(R_T)}` unconditionally. -/
theorem edgc_eq_sup_incompleteProbPF {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (U : NNReal) :
    P.edgc U = sSup {d : NNReal | ∃ c : NNReal, ∃ p : Set.Icc (0 : ℝ) 1,
      (⟨c, d, p⟩ : PTrip) ∈ P.incompleteProbPF (U : WithTop NNReal) P.tree.root} := by
  let r := P.tree.root
  let S₁ : Set NNReal := {d : NNReal | ∃ x : P.tree.Attack,
    P.toCdAttackTree.totalCost x ≤ U ∧ P.expectedDamage x = d}
  let S₂ : Set NNReal := {d : NNReal | ∃ c : NNReal, ∃ p : Set.Icc (0 : ℝ) 1,
    (⟨c, d, p⟩ : PTrip) ∈ P.incompleteProbPF (U : WithTop NNReal) r}
  have hfin₁ : S₁.Finite :=
    (Set.finite_range P.expectedDamage).subset fun d ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hfin₂ : S₂.Finite :=
    ((P.incompleteProbPF_finite (U : WithTop NNReal) r).image PTrip.damage).subset
      fun d ⟨c, p, hcp⟩ ↦ ⟨⟨c, d, p⟩, hcp, rfl⟩
  obtain ⟨x₀, hx₀U, hx₀d⟩ := P.exists_attack_edgc U
  let x₀_r : (P.subtree r).tree.Attack := fun b ↦ x₀ ⟨b.1.1, b.2⟩
  have hproj₀ := P.evalProbSubtreeTriple_root_toAttrPair x₀
  have ht₀_mem : P.evalProbSubtreeTriple r x₀_r ∈
      PTrip.filterBudget (U : WithTop NNReal) (Set.range (P.evalProbSubtreeTriple r)) := by
    rw [PTrip.mem_filterBudget_iff]
    refine ⟨⟨x₀_r, rfl⟩, WithTop.coe_le_coe.mpr ?_⟩
    have hc : (P.evalProbSubtreeTriple r x₀_r).cost = P.toCdAttackTree.totalCost x₀ := by
      simpa [PTrip.toAttrPair_cost, CdpAttackTree.evalExpAttr_cost] using
        congrArg AttrPair.cost hproj₀
    exact hc.trans_le hx₀U
  obtain ⟨t', ht', ht'le⟩ := exists_mem_paretoMin_le
    (PTrip.filterBudget_finite (P.range_evalProbSubtreeTriple_finite r)) ht₀_mem
  have ht'_inc : t' ∈ P.incompleteProbPF (U : WithTop NNReal) r := by
    have hmin : t' ∈ paretoMin (P.incompleteProbPF (U : WithTop NNReal) r) := by
      rw [P.paretoMin_incompleteProbPF_eq htree hbin (U : WithTop NNReal) r, PTrip.minU_def]
      exact ht'
    exact paretoMin_subset _ hmin
  have ht'_S₂ : t'.damage ∈ S₂ := ⟨t'.cost, t'.prob, by cases t'; exact ht'_inc⟩
  refine le_antisymm ?_ ?_
  · have hd₀ : (P.evalProbSubtreeTriple r x₀_r).damage = P.edgc U := by
      have hd := congrArg AttrPair.damage hproj₀
      rw [PTrip.toAttrPair_damage, CdpAttackTree.evalExpAttr_damage] at hd
      exact hd.trans hx₀d
    have hd_le : P.edgc U ≤ t'.damage := hd₀ ▸ ((PTrip.le_iff _ _).mp ht'le).2.1
    exact hd_le.trans (le_csSup hfin₂.bddAbove ht'_S₂)
  · refine csSup_le ⟨t'.damage, ht'_S₂⟩ ?_
    rintro d ⟨c, p, hcp⟩
    have hfb := P.incompleteProbPF_subset_filterBudget htree hbin (U : WithTop NNReal) r hcp
    rw [PTrip.mem_filterBudget_iff] at hfb
    have hcU : c ≤ U := WithTop.coe_le_coe.mp hfb.2
    have hp_img : (⟨c, d⟩ : AttrPair) ∈
        PTrip.toAttrPair '' Set.range (P.evalProbSubtreeTriple r) :=
      ⟨⟨c, d, p⟩, hfb.1, PTrip.toAttrPair_mk c d p⟩
    rw [P.toAttrPair_image_range_evalProbSubtreeTriple_root] at hp_img
    rcases hp_img with ⟨x, hx⟩
    have hxc : P.toCdAttackTree.totalCost x = c :=
      (evalExpAttr_cost P x).symm.trans (congrArg AttrPair.cost hx)
    have hxd : P.expectedDamage x = d :=
      (evalExpAttr_damage P x).symm.trans (congrArg AttrPair.damage hx)
    rw [P.edgc_def]
    exact le_csSup hfin₁.bddAbove ⟨x, hxc.trans_le hcU, hxd⟩

/-- On a binary treelike cdp-AT, the cost-expected damage Pareto front `P.cedpf` equals
`paretoMin (π '' C_∞^P(R_T))` unconditionally. -/
theorem cedpf_eq_paretoMin_proj_incompleteProbPF {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) :
    P.cedpf = paretoMin (PTrip.toAttrPair '' P.incompleteProbPF ⊤ P.tree.root) := by
  rw [← PTrip.paretoMin_toAttrPair_image_paretoMin (P.incompleteProbPF_finite ⊤ P.tree.root),
    P.paretoMin_incompleteProbPF_eq htree hbin ⊤ P.tree.root, PTrip.minU_top,
    PTrip.paretoMin_toAttrPair_image_paretoMin (P.range_evalProbSubtreeTriple_finite P.tree.root),
    P.toAttrPair_image_range_evalProbSubtreeTriple_root, cedpf_def]

/-- On a binary treelike cdp-AT, the minimal cost `P.cged L` given expected-damage threshold `L`
is recovered directly from `P.incompleteProbPF ⊤ P.tree.root`. -/
theorem cged_eq_inf_incompleteProbPF {V : Type*} [Fintype V] [DecidableEq V]
    (P : CdpAttackTree V) (htree : P.tree.IsTreelike) (hbin : P.tree.IsBinary) (L : NNReal) :
    P.cged L = sInf ((fun c : NNReal ↦ (c : WithTop NNReal)) ''
      {c : NNReal | ∃ d : NNReal, ∃ p : Set.Icc (0 : ℝ) 1,
        L ≤ d ∧ (⟨c, d, p⟩ : PTrip) ∈ P.incompleteProbPF ⊤ P.tree.root}) := by
  refine le_antisymm ?_ ?_
  · rw [cged_def]
    refine le_sInf ?_
    rintro _ ⟨c, ⟨d, p, hdL, hcp⟩, rfl⟩
    have hfb := P.incompleteProbPF_subset_filterBudget htree hbin ⊤ P.tree.root hcp
    rw [PTrip.mem_filterBudget_iff] at hfb
    have hp_img : (⟨c, d⟩ : AttrPair) ∈
        PTrip.toAttrPair '' Set.range (P.evalProbSubtreeTriple P.tree.root) :=
      ⟨⟨c, d, p⟩, hfb.1, PTrip.toAttrPair_mk c d p⟩
    rw [P.toAttrPair_image_range_evalProbSubtreeTriple_root] at hp_img
    rcases hp_img with ⟨x, hx⟩
    have hxc : P.toCdAttackTree.totalCost x = c :=
      (evalExpAttr_cost P x).symm.trans (congrArg AttrPair.cost hx)
    have hxd : P.expectedDamage x = d :=
      (evalExpAttr_damage P x).symm.trans (congrArg AttrPair.damage hx)
    exact sInf_le ⟨x, by change L ≤ P.expectedDamage x; rwa [hxd], congrArg WithTop.some hxc⟩
  · rw [P.cged_eq_inf_cedpf L, P.cedpf_eq_paretoMin_proj_incompleteProbPF htree hbin]
    refine le_sInf ?_
    rintro _ ⟨c, ⟨d, hdL, hcd⟩, rfl⟩
    rcases paretoMin_subset _ hcd with ⟨t, ht, hteq⟩
    have htc : t.cost = c := (PTrip.toAttrPair_cost t).symm.trans (congrArg AttrPair.cost hteq)
    have htd : t.damage = d :=
      (PTrip.toAttrPair_damage t).symm.trans (congrArg AttrPair.damage hteq)
    refine sInf_le ⟨c, ⟨d, t.prob, hdL, ?_⟩, rfl⟩
    cases t
    subst htc htd
    exact ht

end MainTreeTheorems

end CdpAttackTree

section BasBoundaryCounterexamples

/-- One-node basic-attack-step attack tree on `Unit`. -/
def singleBasAT : AttackTree Unit where
  graph := ⟨fun _ _ ↦ False⟩
  root := ()
  nodeType _ := .bas
  acyclic _ h := by
    cases h with
    | single hf => exact hf
    | tail _ hf => exact hf
  reachable_from_root | () => .refl
  bas_iff_isSink | () => ⟨fun _ _ h ↦ h, fun _ ↦ rfl⟩

/-- `singleBasAT` is treelike. -/
theorem singleBasAT_isTreelike : singleBasAT.IsTreelike :=
  ⟨singleBasAT.acyclic, fun _ _ _ h₁ _ ↦ False.elim h₁⟩

/-- `singleBasAT` is binary (`0` children at its unique node). -/
theorem singleBasAT_isBinary : singleBasAT.IsBinary := fun () ↦
  .inl (Finset.card_eq_zero.mpr (by ext x; simp [AttackTree.mem_children_iff, singleBasAT]))

/-- One-node cdp-AT on `singleBasAT` with cost `c`, damage `d`, and success probability `p`. -/
def singleBasCDP (c d : NNReal) (p : Set.Icc (0 : ℝ) 1) : CdpAttackTree Unit where
  tree := singleBasAT
  cost _ := c
  damage _ := d
  prob _ := p

/-- On the 1-node BAS cdp-AT with `cost = 0`, `damage = 1`, `prob = 1` at budget `U = 0`,
`incompleteProbPF 0 () = {(0, 0, 0), (0, 1, 1)}` whereas `minU 0 (range EA_{()}) = {(0, 1, 1)}`,
showing `0 < cost` is necessary at BAS leaves. -/
theorem incompleteProbPF_bas_ne_minU_zero_cost :
    (singleBasCDP 0 1 1).incompleteProbPF 0 () ≠
      PTrip.minU 0 (Set.range ((singleBasCDP 0 1 1).evalProbSubtreeTriple ())) := by
  intro heq
  have hmemL : (⟨0, 0, 0⟩ : PTrip) ∈ (singleBasCDP 0 1 1).incompleteProbPF 0 () := by
    rw [(singleBasCDP 0 1 1).incompleteProbPF_bas 0 (v := ()) rfl]
    split_ifs <;> simp
  rw [heq, PTrip.mem_minU_iff, (singleBasCDP 0 1 1).range_evalProbSubtreeTriple_bas (v := ()) rfl]
    at hmemL
  have hdom : (⟨0, 1, 1⟩ : PTrip) ∈
      ({⟨0, 0, 0⟩,
        ⟨(singleBasCDP 0 1 1).cost ⟨(), rfl⟩,
         probNNReal ((singleBasCDP 0 1 1).prob ⟨(), rfl⟩) * (singleBasCDP 0 1 1).damage (),
         (singleBasCDP 0 1 1).prob ⟨(), rfl⟩⟩} : Set PTrip) := by
    right; ext <;> simp [singleBasCDP]
  refine hmemL.2 hdom bot_le ?_
  rw [PTrip.lt_iff]
  exact ⟨le_rfl, zero_le_one, zero_le_one, .inr (.inl zero_lt_one)⟩

/-- On the 1-node BAS cdp-AT with `cost = 1`, `damage = 1`, `prob = 0` at budget `U = 1`,
`incompleteProbPF 1 () = {(0, 0, 0), (1, 0, 0)}` whereas `minU 1 (range EA_{()}) = {(0, 0, 0)}`,
showing `0 < prob` is necessary at BAS leaves. -/
theorem incompleteProbPF_bas_ne_minU_zero_prob :
    (singleBasCDP 1 1 0).incompleteProbPF 1 () ≠
      PTrip.minU 1 (Set.range ((singleBasCDP 1 1 0).evalProbSubtreeTriple ())) := by
  intro heq
  have hmemL : (⟨1, 0, 0⟩ : PTrip) ∈ (singleBasCDP 1 1 0).incompleteProbPF 1 () := by
    rw [(singleBasCDP 1 1 0).incompleteProbPF_bas 1 (v := ()) rfl]
    have hle : (((singleBasCDP 1 1 0).cost ⟨(), rfl⟩ : NNReal) : WithTop NNReal) ≤ 1 := le_rfl
    rw [ite_eq_left hle]
    right; ext <;> simp [singleBasCDP]
  rw [heq, PTrip.mem_minU_iff, (singleBasCDP 1 1 0).range_evalProbSubtreeTriple_bas (v := ()) rfl]
    at hmemL
  refine hmemL.2 (.inl rfl) bot_le ?_
  rw [PTrip.lt_iff]
  exact ⟨zero_le_one, le_rfl, le_rfl, .inl zero_lt_one⟩

end BasBoundaryCounterexamples

namespace CdAttackTree

/-- Canonical embedding of a deterministic `CdAttackTree` into a probabilistic `CdpAttackTree` by
assigning success probability `1` to every basic attack step. -/
@[expose] def toCdpAttackTree {V : Type*} (C : CdAttackTree V) : CdpAttackTree V where
  toCdAttackTree := C
  prob _ := 1

/-- Definitional unfolding of `CdAttackTree.toCdpAttackTree`. -/
lemma toCdpAttackTree_def {V : Type*} (C : CdAttackTree V) :
    C.toCdpAttackTree = { toCdAttackTree := C, prob := fun _ ↦ 1 } := by rfl

@[simp]
theorem toCdpAttackTree_toCdAttackTree {V : Type*} (C : CdAttackTree V) :
    C.toCdpAttackTree.toCdAttackTree = C := by rfl

@[simp]
theorem toCdpAttackTree_prob {V : Type*} (C : CdAttackTree V) (b : C.tree.Bas) :
    C.toCdpAttackTree.prob b = 1 := by rfl

private lemma toCdpAttackTree_actualizedProb_cases {V : Type*} [Fintype V] (C : CdAttackTree V)
    (x y : C.toCdpAttackTree.tree.Attack) :
    (y = x → C.toCdpAttackTree.actualizedProb x y = 1) ∧
      (y ≠ x → C.toCdpAttackTree.actualizedProb x y = 0) := by
  let _ : DecidableEq V := Classical.decEq V
  refine ⟨?_, ?_⟩
  · intro hyx
    subst hyx
    rw [CdpAttackTree.actualizedProb_def, ite_eq_left le_rfl]
    refine Finset.prod_eq_one fun b hb ↦ ?_
    rw [(Finset.mem_filter.mp hb).2]
    rfl
  · intro hne
    rw [CdpAttackTree.actualizedProb_def]
    split_ifs with hle
    · have hex : ∃ b : C.toCdpAttackTree.tree.Bas, y b = false ∧ x b = true := by
        by_contra hall
        push Not at hall
        refine hne (funext fun b ↦ ?_)
        cases hyb : y b
        · exact (Bool.eq_false_iff.mpr (hall b hyb)).symm
        · exact Bool.eq_true_of_true_le (hyb ▸ hle b) |>.symm
      rcases hex with ⟨b, hyb, hxb⟩
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩)
        (by rw [hyb]; exact (ite_eq_right Bool.false_ne_true).trans (sub_self 1))
    · rfl

/-- Embedding a deterministic `CdAttackTree` with `prob ≡ 1` preserves expected damage:
`(C.toCdpAttackTree).expectedDamage x = C.totalDamage x`. -/
@[simp]
theorem toCdpAttackTree_expectedDamage {V : Type*} [Fintype V] [DecidableEq V] (C : CdAttackTree V)
    (x : C.tree.Attack) :
    C.toCdpAttackTree.expectedDamage x = C.totalDamage x := by
  apply NNReal.coe_inj.mp
  let x' : C.toCdpAttackTree.tree.Attack := x
  rw [CdpAttackTree.expectedDamage_def C.toCdpAttackTree x', Finset.sum_eq_single x']
  · rw [(toCdpAttackTree_actualizedProb_cases C x' x').1 rfl, one_mul]; rfl
  · intro y _ hyx
    rw [(toCdpAttackTree_actualizedProb_cases C x' y).2 hyx, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x') hx

/-- Embedding a deterministic `CdAttackTree` with `prob ≡ 1` identifies `evalExpAttr` with
`evalAttr`. -/
@[simp]
theorem toCdpAttackTree_evalExpAttr {V : Type*} [Fintype V] [DecidableEq V] (C : CdAttackTree V) :
    C.toCdpAttackTree.evalExpAttr = C.evalAttr := by
  funext x
  apply AttrPair.ext
  · exact (CdpAttackTree.evalExpAttr_cost C.toCdpAttackTree x).trans (C.evalAttr_cost x).symm
  · exact (CdpAttackTree.evalExpAttr_damage C.toCdpAttackTree x).trans
      ((toCdpAttackTree_expectedDamage C x).trans (C.evalAttr_damage x).symm)

/-- Embedding a deterministic `CdAttackTree` with `prob ≡ 1` preserves the Pareto front:
`(C.toCdpAttackTree).cedpf = C.cdpf`. -/
@[simp]
theorem toCdpAttackTree_cedpf {V : Type*} [Fintype V] [DecidableEq V] (C : CdAttackTree V) :
    C.toCdpAttackTree.cedpf = C.cdpf := by
  rw [CdpAttackTree.cedpf_def, C.cdpf_def, toCdpAttackTree_evalExpAttr C]
  rfl

/-- Embedding a deterministic `CdAttackTree` with `prob ≡ 1` preserves maximal damage given cost:
`(C.toCdpAttackTree).edgc U = C.dgc U`. -/
@[simp]
theorem toCdpAttackTree_edgc {V : Type*} [Fintype V] [DecidableEq V]
    (C : CdAttackTree V) (U : NNReal) :
    C.toCdpAttackTree.edgc U = C.dgc U := by
  rw [CdpAttackTree.edgc_def, CdAttackTree.dgc_def]
  congr 1; ext d
  exact exists_congr fun x ↦ and_congr Iff.rfl
    (by rw [toCdpAttackTree_expectedDamage C x])

/-- Embedding a deterministic `CdAttackTree` with `prob ≡ 1` preserves minimal cost given damage:
`(C.toCdpAttackTree).cged L = C.cgd L`. -/
@[simp]
theorem toCdpAttackTree_cged {V : Type*} [Fintype V] [DecidableEq V]
    (C : CdAttackTree V) (L : NNReal) :
    C.toCdpAttackTree.cged L = C.cgd L := by
  rw [CdpAttackTree.cged_def, CdAttackTree.cgd_def]
  congr 1; congr 1; ext x
  change L ≤ C.toCdpAttackTree.expectedDamage x ↔ L ≤ C.totalDamage x
  rw [toCdpAttackTree_expectedDamage C x]

/-- On `C.toCdpAttackTree`, `evalProbSubtreeTriple v x` agrees with the deterministic subtree
triple embedded via `DTrip.toPTrip`. -/
theorem toCdpAttackTree_evalProbSubtreeTriple {V : Type*} [Fintype V] (C : CdAttackTree V)
    (v : V) [instF : Fintype (C.tree.subtreeNodes v)] (x : (C.subtree v).tree.Attack) :
    C.toCdpAttackTree.evalProbSubtreeTriple v x =
      (DTrip.mk ((C.subtree v).totalCost x) ((C.subtree v).totalDamage x)
        ((C.subtree v).tree.structureFun x (C.subtree v).tree.root)).toPTrip := by
  let _ : Fintype (C.toCdpAttackTree.tree.subtreeNodes v) := instF
  let _ : DecidableEq (C.tree.subtreeNodes v) := Classical.decEq _
  let _ : DecidableEq (C.toCdpAttackTree.tree.subtreeNodes v) := ‹_›
  let D := C.subtree v
  refine PTrip.ext ?_ ?_ (Subtype.ext ?_)
  · rw [C.toCdpAttackTree.evalProbSubtreeTriple_cost v x, DTrip.toPTrip_cost]; rfl
  · rw [C.toCdpAttackTree.evalProbSubtreeTriple_damage v x, DTrip.toPTrip_damage]
    exact D.toCdpAttackTree_expectedDamage x
  · rw [C.toCdpAttackTree.evalProbSubtreeTriple_prob v x, DTrip.toPTrip_prob]
    let x' : D.toCdpAttackTree.tree.Attack := x
    change (D.toCdpAttackTree.probStructureFun x' D.tree.root : ℝ) = _
    rw [CdpAttackTree.probStructureFun_coe D.toCdpAttackTree x' D.tree.root,
      Finset.sum_eq_single x']
    · rw [(toCdpAttackTree_actualizedProb_cases D x' x').1 rfl]
      change (if D.tree.structureFun x D.tree.root = true then (1 : ℝ) else 0) = _
      cases D.tree.structureFun x D.tree.root <;> simp
    · intro y _ hyx
      rw [(toCdpAttackTree_actualizedProb_cases D x' y).2 hyx, ite_self]
    · intro hx; exact absurd (Finset.mem_univ x') hx

private lemma image_toPTrip_minU (U : WithTop NNReal) (X : Set DTrip) :
    DTrip.toPTrip '' DTrip.minU U X = PTrip.minU U (DTrip.toPTrip '' X) := by
  ext p
  simp only [Set.mem_image, DTrip.mem_minU_iff, PTrip.mem_minU_iff]
  constructor
  · rintro ⟨t, ⟨⟨htX, htU⟩, hmin⟩, rfl⟩
    refine ⟨⟨⟨t, htX, rfl⟩, by rwa [DTrip.toPTrip_cost]⟩, ?_⟩
    rintro _ ⟨s, hsX, rfl⟩ hsU hlt
    rw [DTrip.toPTrip_cost] at hsU
    exact hmin hsX hsU (DTrip.toPTrip_lt_iff.mp hlt)
  · rintro ⟨⟨⟨t, htX, rfl⟩, htU⟩, hmin⟩
    rw [DTrip.toPTrip_cost] at htU
    refine ⟨t, ⟨⟨htX, htU⟩, fun s hsX hsU hlt ↦ ?_⟩, rfl⟩
    exact hmin ⟨s, hsX, rfl⟩ (by rwa [DTrip.toPTrip_cost]) (DTrip.toPTrip_lt_iff.mpr hlt)

private lemma image_toPTrip_combOrSet (d : NNReal) (X Y : Set DTrip) :
    DTrip.toPTrip '' DTrip.combOrSet d X Y =
      PTrip.combOrSet d (DTrip.toPTrip '' X) (DTrip.toPTrip '' Y) := by
  ext p
  simp only [Set.mem_image, DTrip.mem_combOrSet_iff, PTrip.mem_combOrSet_iff]
  constructor
  · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨t₁.toPTrip, ⟨t₁, ht₁, rfl⟩, t₂.toPTrip, ⟨t₂, ht₂, rfl⟩,
      (DTrip.toPTrip_combOr d t₁ t₂).symm⟩
  · rintro ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨DTrip.combOr d t₁ t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, DTrip.toPTrip_combOr d t₁ t₂⟩

private lemma image_toPTrip_combAndSet (d : NNReal) (X Y : Set DTrip) :
    DTrip.toPTrip '' DTrip.combAndSet d X Y =
      PTrip.combAndSet d (DTrip.toPTrip '' X) (DTrip.toPTrip '' Y) := by
  ext p
  simp only [Set.mem_image, DTrip.mem_combAndSet_iff, PTrip.mem_combAndSet_iff]
  constructor
  · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨t₁.toPTrip, ⟨t₁, ht₁, rfl⟩, t₂.toPTrip, ⟨t₂, ht₂, rfl⟩,
      (DTrip.toPTrip_combAnd d t₁ t₂).symm⟩
  · rintro ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨DTrip.combAnd d t₁ t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, DTrip.toPTrip_combAnd d t₁ t₂⟩

/-- On a binary attack tree, embedding a deterministic `CdAttackTree` into `CdpAttackTree` with
`prob ≡ 1` causes `incompleteProbPF` to coincide with the embedded `incompleteDetPF` at every
node `v`. -/
theorem toCdpAttackTree_incompleteProbPF {V : Type*} [Fintype V] (C : CdAttackTree V)
    (hbin : C.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    C.toCdpAttackTree.incompleteProbPF U v = DTrip.toPTrip '' C.incompleteDetPF U v := by
  classical
  induction v using (AttackTree.wellFounded_revTransGen C.tree).induction with
  | h v ih =>
    cases hv : C.tree.nodeType v with
    | bas =>
      rw [C.toCdpAttackTree.incompleteProbPF_bas U hv, C.incompleteDetPF_bas U hv]
      change (if (C.cost ⟨v, hv⟩ : WithTop NNReal) ≤ U then
          ({⟨0, 0, 0⟩, ⟨C.cost ⟨v, hv⟩, probNNReal 1 * C.damage v, 1⟩} : Set PTrip)
        else ({⟨0, 0, 0⟩} : Set PTrip)) = _
      split_ifs
      · ext p
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨⟨0, 0, false⟩, .inl rfl, by ext <;> simp⟩
          · exact ⟨⟨C.cost ⟨v, hv⟩, C.damage v, true⟩, .inr rfl, by ext <;> simp⟩
        · rintro ⟨t, rfl | rfl, rfl⟩
          · exact .inl (by ext <;> simp)
          · exact .inr (by ext <;> simp)
      · ext p
        simp only [Set.mem_singleton_iff, Set.mem_image]
        exact ⟨fun hp ↦ ⟨⟨0, 0, false⟩, rfl, by subst hp; ext <;> simp⟩,
          fun ⟨t, ht, htp⟩ ↦ by subst ht htp; ext <;> simp⟩
    | or =>
      have hv_ne : C.tree.nodeType v ≠ .bas := by rw [hv]; decide
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_of_isBinary hbin hv_ne
      have hv₁ : C.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have hv₂ : C.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      rw [C.toCdpAttackTree.incompleteProbPF_or U hv hch hne,
        C.incompleteDetPF_or U hv hne hch,
        ih v₁ (TransGen.single hv₁), ih v₂ (TransGen.single hv₂),
        ← image_toPTrip_combOrSet, ← image_toPTrip_minU]
      rfl
    | and =>
      have hv_ne : C.tree.nodeType v ≠ .bas := by rw [hv]; decide
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_of_isBinary hbin hv_ne
      have hv₁ : C.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      have hv₂ : C.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
      rw [C.toCdpAttackTree.incompleteProbPF_and U hv hch hne,
        C.incompleteDetPF_and U hv hne hch,
        ih v₁ (TransGen.single hv₁), ih v₂ (TransGen.single hv₂),
        ← image_toPTrip_combAndSet, ← image_toPTrip_minU]
      rfl

end CdAttackTree

section DoubleOrExample

open CdAttackTree

private lemma higherUpLeft_children_top :
    higherUpLeftAT.children .top = {.left, .right} := by
  ext v
  simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change dummyLeftAdj .top v ↔ v = .left ∨ v = .right
  cases v <;> simp [dummyLeftAdj]

/-- `higherUpLeftAT` is binary (`2` children at `.top` and `0` children at `.left` and `.right`).
-/
theorem higherUpLeftAT_isBinary : higherUpLeftAT.IsBinary := by
  intro v
  cases v
  · right
    rw [higherUpLeft_children_top, Finset.card_pair (by decide)]
  · left
    rw [Finset.card_eq_zero]
    ext w
    simp only [AttackTree.mem_children_iff, Finset.notMem_empty, iff_false]
    intro h; change dummyLeftAdj .left w at h; cases w <;> cases h
  · left
    rw [Finset.card_eq_zero]
    ext w
    simp only [AttackTree.mem_children_iff, Finset.notMem_empty, iff_false]
    intro h; change dummyLeftAdj .right w at h; cases w <;> cases h

private lemma doubleOrCDP_cost_left : doubleOrCDP.cost ⟨.left, rfl⟩ = 1 := by rfl
private lemma doubleOrCDP_cost_right : doubleOrCDP.cost ⟨.right, rfl⟩ = 1 := by rfl
private lemma doubleOrCDP_damage_top : doubleOrCDP.damage .top = 1 := by rfl
private lemma doubleOrCDP_damage_left : doubleOrCDP.damage .left = 0 := by rfl
private lemma doubleOrCDP_damage_right : doubleOrCDP.damage .right = 0 := by rfl
private lemma doubleOrCDP_prob_left : (doubleOrCDP.prob ⟨.left, rfl⟩ : ℝ) = 0.5 := by rfl
private lemma doubleOrCDP_prob_right : (doubleOrCDP.prob ⟨.right, rfl⟩ : ℝ) = 0.5 := by rfl

/-- For `U ≥ 2`, the incomplete probabilistic Pareto front of `doubleOrCDP` at `.left` is
`{(0, 0, 0), (1, 0, 1/2)}`. -/
theorem doubleOrCDP_incompleteProbPF_left {U : WithTop NNReal}
    (hU : (2 : WithTop NNReal) ≤ U) :
    doubleOrCDP.incompleteProbPF U .left =
      {⟨0, 0, 0⟩, ⟨1, 0, ⟨1 / 2, by norm_num⟩⟩} := by
  rw [doubleOrCDP.incompleteProbPF_bas U (v := .left) rfl]
  have h1le : ((doubleOrCDP.cost ⟨.left, rfl⟩ : NNReal) : WithTop NNReal) ≤ U := by
    rw [doubleOrCDP_cost_left]
    exact (WithTop.coe_le_coe.mpr (by norm_num : (1 : NNReal) ≤ 2)).trans hU
  rw [ite_eq_left h1le]
  congr 1; congr 1
  ext <;> simp [doubleOrCDP_cost_left, doubleOrCDP_damage_left, doubleOrCDP_prob_left]
  norm_num

/-- For `U ≥ 2`, the incomplete probabilistic Pareto front of `doubleOrCDP` at `.right` is
`{(0, 0, 0), (1, 0, 1/2)}`. -/
theorem doubleOrCDP_incompleteProbPF_right {U : WithTop NNReal}
    (hU : (2 : WithTop NNReal) ≤ U) :
    doubleOrCDP.incompleteProbPF U .right =
      {⟨0, 0, 0⟩, ⟨1, 0, ⟨1 / 2, by norm_num⟩⟩} := by
  rw [doubleOrCDP.incompleteProbPF_bas U (v := .right) rfl]
  have h1le : ((doubleOrCDP.cost ⟨.right, rfl⟩ : NNReal) : WithTop NNReal) ≤ U := by
    rw [doubleOrCDP_cost_right]
    exact (WithTop.coe_le_coe.mpr (by norm_num : (1 : NNReal) ≤ 2)).trans hU
  rw [ite_eq_left h1le]
  congr 1; congr 1
  ext <;> simp [doubleOrCDP_cost_right, doubleOrCDP_damage_right, doubleOrCDP_prob_right]
  norm_num

/-- For `U ≥ 2`, the incomplete probabilistic Pareto front of `doubleOrCDP` at root `.top` is
`{(0, 0, 0), (1, 1/2, 1/2), (2, 3/4, 3/4)}`. -/
theorem doubleOrCDP_incompleteProbPF_top {U : WithTop NNReal}
    (hU : (2 : WithTop NNReal) ≤ U) :
    doubleOrCDP.incompleteProbPF U .top =
      {⟨0, 0, 0⟩,
       ⟨1, 1 / 2, ⟨1 / 2, by norm_num⟩⟩,
       ⟨2, 3 / 4, ⟨3 / 4, by norm_num⟩⟩} := by
  have hne : (DummyLeftNode.left : DummyLeftNode) ≠ .right := by decide
  rw [doubleOrCDP.incompleteProbPF_or U (v := .top) rfl higherUpLeft_children_top hne,
    doubleOrCDP_incompleteProbPF_left hU, doubleOrCDP_incompleteProbPF_right hU,
    doubleOrCDP_damage_top]
  let pHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let pThreeFourths : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
  let S : Set PTrip := {⟨0, 0, 0⟩, ⟨1, 1 / 2, pHalf⟩, ⟨2, 3 / 4, pThreeFourths⟩}
  have hcomb : PTrip.combOrSet 1
      ({⟨0, 0, 0⟩, ⟨1, 0, pHalf⟩} : Set PTrip)
      ({⟨0, 0, 0⟩, ⟨1, 0, pHalf⟩} : Set PTrip) = S := by
    ext t
    simp only [PTrip.mem_combOrSet_iff, S, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · left; ext <;> simp
      · right; left; ext <;> simp [pHalf]
      · right; left; ext <;> simp [pHalf]
      · right; right; ext <;> simp [pHalf, pThreeFourths] <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, 0, 0⟩, .inl rfl, ⟨0, 0, 0⟩, .inl rfl, by ext <;> simp⟩
      · exact ⟨⟨1, 0, pHalf⟩, .inr rfl, ⟨0, 0, 0⟩, .inl rfl,
          by ext <;> simp [pHalf]⟩
      · exact ⟨⟨1, 0, pHalf⟩, .inr rfl, ⟨1, 0, pHalf⟩, .inr rfl,
          by ext <;> simp [pHalf, pThreeFourths] <;> norm_num⟩
  have hfb : PTrip.filterBudget U S = S := by
    ext t
    rw [PTrip.mem_filterBudget_iff]
    refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
    rcases ht with rfl | rfl | rfl
    · exact bot_le
    · exact (WithTop.coe_le_coe.mpr (by norm_num : (1 : NNReal) ≤ 2)).trans hU
    · exact hU
  rw [hcomb, PTrip.minU_def, hfb]
  ext t
  rw [mem_paretoMin_iff]
  refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
  rcases ht with rfl | rfl | rfl <;> rintro s (rfl | rfl | rfl) hlt
  · exact lt_irrefl _ hlt
  · have hc : (1 : NNReal) ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).1; norm_num at hc
  · have hc : (2 : NNReal) ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).1; norm_num at hc
  · have hd : (1 / 2 : NNReal) ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).2.1
    rw [← NNReal.coe_le_coe] at hd; push_cast at hd; norm_num at hd
  · exact lt_irrefl _ hlt
  · have hc : (2 : NNReal) ≤ 1 := ((PTrip.le_iff _ _).mp hlt.le).1; norm_num at hc
  · have hd : (3 / 4 : NNReal) ≤ 0 := ((PTrip.le_iff _ _).mp hlt.le).2.1
    rw [← NNReal.coe_le_coe] at hd; push_cast at hd; norm_num at hd
  · have hd : (3 / 4 : NNReal) ≤ 1 / 2 := ((PTrip.le_iff _ _).mp hlt.le).2.1
    rw [← NNReal.coe_le_coe] at hd; push_cast at hd; norm_num at hd
  · exact lt_irrefl _ hlt

end DoubleOrExample

end Papers.arxiv_2304_05812
