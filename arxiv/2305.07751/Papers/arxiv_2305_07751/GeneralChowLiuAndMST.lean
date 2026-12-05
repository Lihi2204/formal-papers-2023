module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.EntropyAndPrivacy
public import PaperLib.Optimization.Combinatorial.SpanningTree

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# General Chow–Liu Entropy Identity and Kruskal MST Threshold Formula

Formalization of the general Chow–Liu entropy identity and optimality theorem for arbitrary
(possibly boundary-supported) tree-structured discrete distributions (`eq:clmain`), together with
Kruskal's maximum spanning tree threshold-component weight identity (`eq:mst:four`) and uniform
perturbation bound (`eq:mst:one`), from Section 5.2 and Appendix B of Bravo-Hermsdorff,
Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms
for Entropy Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- **General Chow–Liu entropy identity (`eq:clmain`)**:
  `Papers.arxiv_2305_07751.toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist`,
  `Papers.arxiv_2305_07751.edgeMutualInfo_nonneg`,
  `Papers.arxiv_2305_07751.edgeMutualInfo_le_log_card`,
  `Papers.arxiv_2305_07751.edgeMutualInfo_le_two_mul_log_card`,
  `Papers.arxiv_2305_07751.shannonEntropy_le_sum_sub_sum_edgeMutualInfo_of_tree`,
  `Papers.arxiv_2305_07751.IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo'`,
  `Papers.arxiv_2305_07751.IsTreeStructured.sum_edgeMutualInfo_le'`.
- **Kruskal MST threshold-component weight identity & perturbation bound (`eq:mst:one`,
  `eq:mst:four`)**:
  `Papers.arxiv_2305_07751.spanningTrees`,
  `Papers.arxiv_2305_07751.maxSpanningTreeWeight`,
  `Papers.arxiv_2305_07751.sum_le_maxSpanningTreeWeight`,
  `Papers.arxiv_2305_07751.exists_isSpanningTree_sum_eq_maxSpanningTreeWeight`,
  `Papers.arxiv_2305_07751.kruskalFinset_sum_eq_maxSpanningTreeWeight`,
  `Papers.arxiv_2305_07751.abs_maxSpanningTreeWeight_sub_le`,
  `Papers.arxiv_2305_07751.abs_maxSpanningTreeWeight_sub_le_card`,
  `Papers.arxiv_2305_07751.thresholdGraph`,
  `Papers.arxiv_2305_07751.maxSpanningTreeWeight_eq_sub_sum_connectedComponent`.

## Source correspondence

- Section 5.2, Equation `\eqref{eq:clmain}`:
  `IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo'`,
  `IsTreeStructured.sum_edgeMutualInfo_le'`.
- Appendix B, Equations `\eqref{eq:mst:one}` and `\eqref{eq:mst:four}`:
  `abs_maxSpanningTreeWeight_sub_le_card`,
  `maxSpanningTreeWeight_eq_sub_sum_connectedComponent`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. General Chow–Liu Entropy Identity Without Strict Positivity -/

section GeneralChowLiu

private lemma shannonEntropyRVReal_coord_eq' {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ}
    (hp : IsProbDist p) (v : Fin d) :
    shannonEntropyRVReal (fun x : Fin d → α ↦ x v) hp.toPMF.toMeasure =
      finiteShannonEntropy (nodeMarginal p v) := by
  classical
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, finiteShannonEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog ?_
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, nodeMarginal_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x v = a <;> simp [hx]

/-- Bridge identifying the coordinate mutual information
`(mutualInfoRV (fun x ↦ x i) (fun x ↦ x j) hp.toPMF.toMeasure).toReal` with
`edgeMutualInfo p s(i, j)` for any discrete probability distribution `p` (without requiring
strict positivity). -/
theorem toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ}
    (hp : IsProbDist p) (i j : Fin d) :
    (mutualInfoRV (fun x : Fin d → α ↦ x i) (fun x : Fin d → α ↦ x j)
      hp.toPMF.toMeasure).toReal = edgeMutualInfo p s(i, j) := by
  classical
  let P := hp.toPMF.toMeasure
  have hH_pair : shannonEntropyRVReal (fun x : Fin d → α ↦ (x i, x j)) P =
      ∑ a : α, ∑ b : α, Real.negMulLog (pairMarginal p i j a b) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)),
      ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, pairMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (x ∈ (fun x : Fin d → α ↦ (x i, x j)) ⁻¹' ({(a, b)} : Set (α × α))) ↔
        x i = a ∧ x j = b := by simp [Prod.ext_iff]
    by_cases hx : x i = a ∧ x j = b
    · rw [Set.indicator_of_mem (heq.mpr hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (mt heq.mp hx), ite_eq_right hx]
  rw [toReal_mutualInfoRV_eq_add_sub_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, shannonEntropyRVReal_coord_eq' hp i,
    shannonEntropyRVReal_coord_eq' hp j, hH_pair, edgeMutualInfo_mk]
  have hsum_i : finiteShannonEntropy (nodeMarginal p i) =
      ∑ a : α, ∑ b : α, pairMarginal p i j a b * (-Real.log (nodeMarginal p i a)) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_mul, sum_pairMarginal_right p i j a, Real.negMulLog]; ring
  have hsum_j : finiteShannonEntropy (nodeMarginal p j) =
      ∑ a : α, ∑ b : α, pairMarginal p i j a b * (-Real.log (nodeMarginal p j b)) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_mul, sum_pairMarginal_left p i j b, Real.negMulLog]; ring
  rw [hsum_i, hsum_j, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hpab : pairMarginal p i j a b = 0
  · rw [hpab]; simp
  · have hpab_pos : 0 < pairMarginal p i j a b :=
      lt_of_le_of_ne (pairMarginal_nonneg hp.nonneg i j a b) (Ne.symm hpab)
    have hni : 0 < nodeMarginal p i a := lt_of_lt_of_le hpab_pos (by
      rw [← sum_pairMarginal_right p i j a]
      exact Finset.single_le_sum (fun b' _ ↦ pairMarginal_nonneg hp.nonneg i j a b')
        (Finset.mem_univ b))
    have hnj : 0 < nodeMarginal p j b := lt_of_lt_of_le hpab_pos (by
      rw [← sum_pairMarginal_left p i j b]
      exact Finset.single_le_sum (fun a' _ ↦ pairMarginal_nonneg hp.nonneg i j a' b)
        (Finset.mem_univ a))
    rw [Real.negMulLog, Real.log_div hpab (mul_pos hni hnj).ne',
      Real.log_mul hni.ne' hnj.ne']; ring

/-- Pairwise edge mutual information `edgeMutualInfo q e` is nonnegative for any probability
distribution `q` (without requiring strict positivity). -/
theorem edgeMutualInfo_nonneg {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] {q : (∀ v, α v) → ℝ} (hq : IsProbDist q) (e : Sym2 V) :
    0 ≤ edgeMutualInfo q e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeMutualInfo_mk, ← Fintype.sum_prod_type', ← InformationTheory.discreteKLDiv_eq_sum
      (fun z : α u × α v ↦ pairMarginal q u v z.1 z.2)
      (fun z : α u × α v ↦ nodeMarginal q u z.1 * nodeMarginal q v z.2)]
    refine InformationTheory.discreteKLDiv_nonneg
      (fun z ↦ pairMarginal_nonneg hq.nonneg u v z.1 z.2)
      (fun z ↦ mul_nonneg (nodeMarginal_nonneg hq.nonneg u z.1)
        (nodeMarginal_nonneg hq.nonneg v z.2))
      (by rw [Fintype.sum_prod_type]; simp_rw [sum_pairMarginal_right, sum_nodeMarginal,
        hq.sum_eq_one])
      (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
        sum_nodeMarginal, hq.sum_eq_one, mul_one])
      fun ⟨a, b⟩ h0 ↦ ?_
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact le_antisymm ((le_trans (Finset.single_le_sum (fun b' _ ↦
        pairMarginal_nonneg hq.nonneg u v a b') (Finset.mem_univ b))
        (sum_pairMarginal_right q u v a).le).trans_eq ha)
        (pairMarginal_nonneg hq.nonneg u v a b)
    · exact le_antisymm ((le_trans (Finset.single_le_sum (fun a' _ ↦
        pairMarginal_nonneg hq.nonneg u v a' b) (Finset.mem_univ a))
        (sum_pairMarginal_left q u v b).le).trans_eq hb)
        (pairMarginal_nonneg hq.nonneg u v a b)

/-- Upper bound `edgeMutualInfo p s(u, v) ≤ Real.log c` for any probability distribution `p` on
`Fin d → Fin c`. -/
theorem edgeMutualInfo_le_log_card {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) (u v : Fin d) :
    edgeMutualInfo p s(u, v) ≤ Real.log c := by
  let _ : MeasurableSpace (Fin c) := ⊤
  have _ : MeasurableSingletonClass (Fin c) := ⟨fun _ ↦ trivial⟩
  set P := hp.toPMF.toMeasure
  have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
    (U := fun x : Fin d → Fin c ↦ x u) (V := fun x : Fin d → Fin c ↦ x v)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist hp u v] at hmi
  have hcond_nn : 0 ≤ condEntropyRVReal (fun x : Fin d → Fin c ↦ x u)
      (fun x : Fin d → Fin c ↦ x v) P := condEntropyRVReal_nonneg _ _ P
  have hle : shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x u) P ≤ Real.log c := by
    rw [shannonEntropyRVReal_def]
    simpa [Fintype.card_fin] using
      shannonEntropyReal_le_log_card (P.map fun x : Fin d → Fin c ↦ x u)
  linarith

/-- Upper bound `edgeMutualInfo p s(u, v) ≤ 2 * Real.log c` for any probability distribution `p`
on `Fin d → Fin c` with $c \ge 1$. -/
theorem edgeMutualInfo_le_two_mul_log_card {d c : ℕ} (hc : 1 ≤ c) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) {u v : Fin d} (_huv : u ≠ v) :
    edgeMutualInfo p s(u, v) ≤ 2 * Real.log c := by
  have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast hc)
  linarith [edgeMutualInfo_le_log_card hp u v]

private lemma sum_edgeFinset_eq_sum_erase_root' {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (root : V) (f : Sym2 V → ℝ) :
    (∑ e ∈ T.edgeFinset, f e) = ∑ v ∈ Finset.univ.erase root, f s(v, hT.treeParent root v) := by
  refine (Finset.sum_bij (fun v _ ↦ s(v, hT.treeParent root v))
    (fun v hv ↦ T.mem_edgeFinset.mpr (hT.adj_treeParent (Finset.mem_erase.mp hv).1).symm)
    ?_ ?_ fun _ _ ↦ rfl).symm
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have hc1 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₁).1).vertexLength_eq
      have hc2 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₂).1).vertexLength_eq
      rw [h2] at hc1; rw [h1] at hc1; omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp (T.mem_edgeFinset.mp he) with
        hab | hba
      · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne_root, Finset.mem_univ _⟩,
          by rw [hT.isAncestor_treeParent_of_isChild hab, Sym2.eq_swap]⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hba.ne_root, Finset.mem_univ _⟩,
          by rw [hT.isAncestor_treeParent_of_isChild hba]⟩

private lemma shannonEntropy_le_of_tree_succ {m : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin (m + 1) → α) → ℝ} (hp : IsProbDist p)
    (T' : SimpleGraph (Fin (m + 1))) [DecidableRel T'.Adj] (hT' : T'.IsTree) (root : Fin (m + 1)) :
    finiteShannonEntropy p ≤
      (∑ v : Fin (m + 1), finiteShannonEntropy (nodeMarginal p v)) -
        ∑ e ∈ T'.edgeFinset, edgeMutualInfo p e := by
  classical
  set P := hp.toPMF.toMeasure
  let D := rootedTreeDigraph T' hT' root
  have hD : D.IsAcyclic := isAcyclic_rootedTreeDigraph T' hT' root
  obtain ⟨σ₀, hσ₀⟩ := hD.exists_isTopologicalOrdering
  let eCard : Fin (m + 1) ≃ Fin (Fintype.card (Fin (m + 1))) :=
    (finCongr (Fintype.card_fin (m + 1))).symm
  let σ : Fin (m + 1) ≃ Fin (m + 1) := eCard.trans σ₀
  have hlt_of_adj : ∀ {u w : Fin (m + 1)}, D.Adj u w → σ.symm u < σ.symm w := fun huw ↦ by
    have h1 := (hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ₀) huw
    change eCard.symm (σ₀.symm _) < eCard.symm (σ₀.symm _)
    simpa [eCard] using h1
  have hσ0 : σ 0 = root := by
    by_contra hne
    have hlt := hlt_of_adj (hT'.isChild_treeParent hne)
    rw [σ.symm_apply_apply] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  let ePerm : (Fin (m + 1) → α) ≃ᵐ (Fin (m + 1) → α) :=
    ⟨⟨fun x k ↦ x (σ k), fun y w ↦ y (σ.symm w), fun x ↦ funext fun w ↦ by simp,
      fun y ↦ funext fun k ↦ by simp⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hH_perm : finiteShannonEntropy p = shannonEntropyRVReal (fun x k ↦ x (σ k)) P := by
    have hmeas : finiteShannonEntropy p = shannonEntropyReal P := by
      rw [finiteShannonEntropy_eq_sum_negMulLog, shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg Real.negMulLog ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        hp.toReal_toPMF_apply]
    rw [hmeas]
    simpa [shannonEntropyRVReal_def, ePerm] using
      (shannonEntropyRVReal_comp_equiv (P := P) ePerm measurable_id.aemeasurable).symm
  have hH_eq : finiteShannonEntropy p =
      finiteShannonEntropy (nodeMarginal p root) +
        ∑ j : Fin m,
          condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x (σ j.succ))
            (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P := by
    rw [hH_perm, shannonEntropyRVReal_pi_fin (P := P)
      (U := fun (k : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x (σ k))
      (fun _ ↦ Measurable.of_discrete.aemeasurable), Fin.sum_univ_succ]
    congr 1
    let c₀ : Fin (0 : Fin (m + 1)).val → α :=
      fun i ↦ Fin.elim0 (Fin.cast (Fin.val_zero (m + 1)) i)
    have huniq : (fun (x : Fin (m + 1) → α) (j : Fin (0 : Fin (m + 1)).val) ↦
        x (σ ⟨j.val, j.isLt.trans (0 : Fin (m + 1)).isLt⟩)) = fun _ ↦ c₀ :=
      funext fun _ ↦ funext fun i ↦ Fin.elim0 (Fin.cast (Fin.val_zero (m + 1)) i)
    rw [huniq, condEntropyRVReal_const_right c₀ Measurable.of_discrete.aemeasurable,
      hσ0, shannonEntropyRVReal_coord_eq' hp root]
  have hterm : ∀ j : Fin m,
      condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x (σ j.succ))
        (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P ≤
      finiteShannonEntropy (nodeMarginal p (σ j.succ)) -
        edgeMutualInfo p s(σ j.succ, hT'.treeParent root (σ j.succ)) := fun j ↦ by
    have hvr : σ j.succ ≠ root := fun h ↦ Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm))
    have hlt : σ.symm (hT'.treeParent root (σ j.succ)) < j.succ := by
      simpa using hlt_of_adj (hT'.isChild_treeParent hvr)
    let idx : Fin j.succ.1 := ⟨(σ.symm (hT'.treeParent root (σ j.succ))).1, hlt⟩
    have hidx : σ ⟨idx.1, idx.2.trans j.succ.isLt⟩ = hT'.treeParent root (σ j.succ) := by
      simp [idx]
    have hcomp : (fun x : Fin (m + 1) → α ↦ x (hT'.treeParent root (σ j.succ))) =
        (fun f : Fin j.succ.1 → α ↦ f idx) ∘
          (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) := by
      ext x; simp [hidx]
    have hdp := condEntropyRVReal_le_comp_right (P := P)
      (U := fun x : Fin (m + 1) → α ↦ x (σ j.succ))
      (V := fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (h := fun f : Fin j.succ.1 → α ↦ f idx) Measurable.of_discrete
    rw [← hcomp] at hdp
    have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      (U := fun x : Fin (m + 1) → α ↦ x (σ j.succ))
      (V := fun x : Fin (m + 1) → α ↦ x (hT'.treeParent root (σ j.succ)))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rw [toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist hp
      (σ j.succ) (hT'.treeParent root (σ j.succ)), shannonEntropyRVReal_coord_eq' hp] at hmi
    linarith
  have hsum_nodes : (∑ v : Fin (m + 1), finiteShannonEntropy (nodeMarginal p v)) =
      finiteShannonEntropy (nodeMarginal p root) +
        ∑ j : Fin m, finiteShannonEntropy (nodeMarginal p (σ j.succ)) := by
    rw [← σ.sum_comp (fun v ↦ finiteShannonEntropy (nodeMarginal p v)), Fin.sum_univ_succ, hσ0]
  have hsum_edges : (∑ e ∈ T'.edgeFinset, edgeMutualInfo p e) =
      ∑ j : Fin m, edgeMutualInfo p s(σ j.succ, hT'.treeParent root (σ j.succ)) := by
    rw [sum_edgeFinset_eq_sum_erase_root' hT' root]
    refine (Finset.sum_bij (fun (j : Fin m) _ ↦ σ j.succ)
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm)), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective m (σ.injective h))
      (fun v hv ↦ by
        obtain ⟨hv_ne, _⟩ := Finset.mem_erase.mp hv
        obtain ⟨k, hk⟩ := σ.surjective v
        cases k using Fin.cases with
        | zero => exact absurd (hk.symm.trans hσ0) hv_ne
        | succ j => exact ⟨j, Finset.mem_univ _, hk⟩)
      (fun _ _ ↦ rfl)).symm
  have hsum_le : ∑ j : Fin m,
      condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x (σ j.succ))
        (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P ≤
      (∑ j : Fin m, finiteShannonEntropy (nodeMarginal p (σ j.succ))) -
        ∑ j : Fin m, edgeMutualInfo p s(σ j.succ, hT'.treeParent root (σ j.succ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  linarith

/-- For any discrete probability distribution `p` on `Fin d → α` and any tree `T'` on `Fin d`
(with `root : Fin d`), `H(p) ≤ ∑ v, H(p_v) - ∑ e ∈ E(T'), I_p(e)` (without requiring strict
positivity). -/
theorem shannonEntropy_le_sum_sub_sum_edgeMutualInfo_of_tree {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (T' : SimpleGraph (Fin d)) [DecidableRel T'.Adj]
    (hT' : T'.IsTree) (root : Fin d) :
    finiteShannonEntropy p ≤
      (∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
        ∑ e ∈ T'.edgeFinset, edgeMutualInfo p e := by
  rcases d with _ | m
  · exact Fin.elim0 root
  · let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    exact shannonEntropy_le_of_tree_succ hp T' hT' root

private lemma separates_sdiff_treeParent' {d : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) {v : Fin d} (hv : v ≠ root) {S : Set (Fin d)}
    (hS : S ⊆ (hT.sector root v)ᶜ) :
    T.SetSeparates {v} (S \ {hT.treeParent root v}) {hT.treeParent root v} := by
  rw [SimpleGraph.setSeparates_iff]
  rintro a ha b ⟨hbS, _⟩ q; rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨dart, hdart, hfst, hsnd⟩ :=
    q.exists_boundary_dart (hT.sector root a) (hT.self_mem_sector root a) (hS hbS)
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp dart.adj with hchild | hpar
  · exact (hsnd (hT.isAncestor_trans hfst hchild.isAncestor)).elim
  · by_cases hfv : dart.fst = a
    · exact ⟨dart.snd, q.dart_snd_mem_support_of_mem_darts hdart,
        (hT.isAncestor_treeParent_of_isChild (hfv ▸ hpar)).symm⟩
    · have hfst_ne_root : dart.fst ≠ root := fun h ↦ hv (hT.isAncestor_root_iff.mp (h ▸ hfst))
      exact (hsnd ((hT.isAncestor_treeParent_of_isChild hpar) ▸
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hfst_ne_root).mp hfst).resolve_left
          (Ne.symm hfv))).elim

private lemma condMutualInfoRVReal_eq_zero_of_configCondIndep' {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) {v : Fin d} (B C : Finset (Fin d))
    (hdisj : Disjoint ({v} : Set (Fin d)) (B : Set (Fin d))) (hvC : v ∉ C) (hBC : Disjoint B C)
    (hCI : configCondIndep hp {v} (B : Set (Fin d)) (C : Set (Fin d))) :
    condMutualInfoRVReal (fun x : Fin d → α ↦ x v)
      (fun x : Fin d → α ↦ fun w : (B : Set (Fin d)) ↦ x w.1)
      (fun x : Fin d → α ↦ fun w : (C : Set (Fin d)) ↦ x w.1) hp.toPMF.toMeasure = 0 := by
  classical
  have _ : Nonempty α := ⟨hp.nonempty.some v⟩
  have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hp hdisj).mp hCI
  let fV : (Fin d → α) → α := fun x ↦ x v
  let fB : (Fin d → α) → (↥(B : Set (Fin d)) → α) := fun x w ↦ x (w : Fin d)
  let fC : (Fin d → α) → (↥(C : Set (Fin d)) → α) := fun x w ↦ x (w : Fin d)
  change condMutualInfoRVReal fV fB fC hp.toPMF.toMeasure = 0
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro a b c
  let x₀ : Fin d → α := fun u ↦
    if huB : u ∈ B then b ⟨u, huB⟩ else if huC : u ∈ C then c ⟨u, huC⟩ else a
  have hx₀_v : x₀ v = a := by
    have hvB : v ∉ B := Set.disjoint_singleton_left.mp hdisj
    simp [x₀, hvB, hvC]
  have hx₀_B : ∀ u (hu : u ∈ B), x₀ u = b ⟨u, hu⟩ := fun u hu ↦ by simp [x₀, hu]
  have hx₀_C : ∀ u (hu : u ∈ C), x₀ u = c ⟨u, hu⟩ := fun u hu ↦ by
    have huB : u ∉ B := Finset.disjoint_right.mp hBC hu
    simp [x₀, huB, hu]
  have hp_eq : ∀ S : Set (Fin d),
      hp.toPMF.toMeasure.real {x : Fin d → α | ∀ u ∈ S, x u = x₀ u} =
        cylinderMarginal p S x₀ := fun S ↦ by
    rw [hp.measureReal_toMeasure_toPMF_eq_sum, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ u ∈ S, y u = x₀ u
    · rw [Set.indicator_of_mem hy, ite_eq_left hy]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy]
  have hS1 : (fV ⁻¹' {a} ∩ (fB ⁻¹' {b} ∩ fC ⁻¹' {c})) =
      {x : Fin d → α | ∀ u ∈ ({v} ∪ (B : Set (Fin d)) ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fV, fB, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩ u ((rfl | huB) | huC)
      · exact h1.trans hx₀_v.symm
      · exact (h2 u huB).trans (hx₀_B u huB).symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      refine ⟨(h v (Or.inl (Or.inl rfl))).trans hx₀_v,
        fun u huB ↦ (h u (Or.inl (Or.inr huB))).trans (hx₀_B u huB),
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  have hS2 : fC ⁻¹' {c} = {x : Fin d → α | ∀ u ∈ (C : Set (Fin d)), x u = x₀ u} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, fC, funext_iff, Subtype.forall,
      Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h u huC ↦ (h u huC).trans (hx₀_C u huC).symm,
      fun h u huC ↦ (h u huC).trans (hx₀_C u huC)⟩
  have hS3 : (fV ⁻¹' {a} ∩ fC ⁻¹' {c}) =
      {x : Fin d → α | ∀ u ∈ ({v} ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fV, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h3⟩ u (rfl | huC)
      · exact h1.trans hx₀_v.symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      exact ⟨(h v (Or.inl rfl)).trans hx₀_v,
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  have hS4 : (fB ⁻¹' {b} ∩ fC ⁻¹' {c}) =
      {x : Fin d → α | ∀ u ∈ ((B : Set (Fin d)) ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fB, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h2, h3⟩ u (huB | huC)
      · exact (h2 u huB).trans (hx₀_B u huB).symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      exact ⟨fun u huB ↦ (h u (Or.inl huB)).trans (hx₀_B u huB),
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  rw [hS1, hS3, hS4, hS2, hp_eq, hp_eq, hp_eq, hp_eq]
  exact hmarg x₀

private lemma tree_structured_entropy_succ {m : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin (m + 1) → α) → ℝ} {T : SimpleGraph (Fin (m + 1))} {hT : T.IsTree}
    {root : Fin (m + 1)} (hTS : IsTreeStructured p T hT root) :
    finiteShannonEntropy p =
      (∑ v : Fin (m + 1), finiteShannonEntropy (nodeMarginal p v)) -
        ∑ v ∈ Finset.univ.erase root,
          edgeMutualInfo p s(v, hT.treeParent root v) := by
  classical
  let P := hTS.1.toPMF.toMeasure
  let D := rootedTreeDigraph T hT root
  have hD : D.IsAcyclic := isAcyclic_rootedTreeDigraph T hT root
  obtain ⟨σ₀, hσ₀⟩ := hD.exists_isTopologicalOrdering
  let eCard : Fin (m + 1) ≃ Fin (Fintype.card (Fin (m + 1))) :=
    (finCongr (Fintype.card_fin (m + 1))).symm
  let σ : Fin (m + 1) ≃ Fin (m + 1) := eCard.trans σ₀
  have hσ_lt : ∀ ⦃u v : Fin (m + 1)⦄, D.Adj u v → σ.symm u < σ.symm v := fun u v huv ↦ by
    have h1 := hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ₀ huv
    change eCard.symm (σ₀.symm _) < eCard.symm (σ₀.symm _)
    simpa [eCard] using h1
  have hσ_anc_aux : ∀ (k : ℕ) {u v : Fin (m + 1)}, T.vertexLength root v = k →
      hT.IsAncestor root u v → σ.symm u ≤ σ.symm v := by
    intro k
    induction k with
    | zero =>
      intro u v hk huv
      obtain rfl := hT.vertexLength_eq_zero_iff.mp hk
      obtain rfl := hT.isAncestor_root_iff.mp huv
      exact le_rfl
    | succ r ih =>
      intro u v hk huv
      have hvr : v ≠ root := fun h ↦ by subst h; rw [vertexLength_self] at hk; omega
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv with rfl | hanc
      · exact le_rfl
      · have hk_pa : T.vertexLength root (hT.treeParent root v) = r := by
          have := hT.vertexLength_treeParent_add_one hvr; omega
        exact (ih hk_pa hanc).trans (le_of_lt (hσ_lt (hT.isChild_treeParent hvr)))
  have hσ_anc : ∀ {u v : Fin (m + 1)}, hT.IsAncestor root u v → σ.symm u ≤ σ.symm v :=
    fun huv ↦ hσ_anc_aux _ rfl huv
  have hσ0 : σ 0 = root := by
    by_contra hne
    have hlt := hσ_lt (hT.isChild_treeParent hne)
    rw [σ.symm_apply_apply] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  let ePerm : (Fin (m + 1) → α) ≃ᵐ (Fin (m + 1) → α) :=
    ⟨⟨fun x k ↦ x (σ k), fun y w ↦ y (σ.symm w), fun x ↦ funext fun w ↦ by simp,
      fun y ↦ funext fun k ↦ by simp⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hH_perm : finiteShannonEntropy p = shannonEntropyRVReal (fun x k ↦ x (σ k)) P := by
    have hmeas : finiteShannonEntropy p = shannonEntropyReal P := by
      rw [finiteShannonEntropy_eq_sum_negMulLog, shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg Real.negMulLog ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        hTS.1.toReal_toPMF_apply]
    rw [hmeas]
    simpa [shannonEntropyRVReal_def, ePerm] using
      (shannonEntropyRVReal_comp_equiv (P := P) ePerm measurable_id.aemeasurable).symm
  have hH_eq : finiteShannonEntropy p =
      finiteShannonEntropy (nodeMarginal p root) +
        ∑ j : Fin m,
          condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x (σ j.succ))
            (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P := by
    rw [hH_perm, shannonEntropyRVReal_pi_fin (P := P)
      (U := fun (k : Fin (m + 1)) (x : Fin (m + 1) → α) ↦ x (σ k))
      (fun _ ↦ Measurable.of_discrete.aemeasurable), Fin.sum_univ_succ]
    congr 1
    let c₀ : Fin (0 : Fin (m + 1)).val → α :=
      fun i ↦ Fin.elim0 (Fin.cast (Fin.val_zero (m + 1)) i)
    have huniq : (fun (x : Fin (m + 1) → α) (j : Fin (0 : Fin (m + 1)).val) ↦
        x (σ ⟨j.val, j.isLt.trans (0 : Fin (m + 1)).isLt⟩)) = fun _ ↦ c₀ :=
      funext fun _ ↦ funext fun i ↦ Fin.elim0 (Fin.cast (Fin.val_zero (m + 1)) i)
    rw [huniq, condEntropyRVReal_const_right c₀ Measurable.of_discrete.aemeasurable,
      hσ0, shannonEntropyRVReal_coord_eq' hTS.1 root]
  have hterm : ∀ j : Fin m,
      condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x (σ j.succ))
        (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P =
      finiteShannonEntropy (nodeMarginal p (σ j.succ)) -
        edgeMutualInfo p s(σ j.succ, hT.treeParent root (σ j.succ)) := fun j ↦ by
    set v := σ j.succ
    have hvr : v ≠ root := fun h ↦ Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm))
    let S : Finset (Fin (m + 1)) :=
      Finset.univ.image fun i : Fin j.succ.1 ↦ σ ⟨i.1, i.2.trans j.succ.isLt⟩
    have hS_sub : (S : Set (Fin (m + 1))) ⊆ (hT.sector root v)ᶜ := by
      intro w hwS hanc
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hwS
      obtain ⟨i, rfl⟩ := hwS
      have hle := hσ_anc hanc
      simp only [v, Equiv.symm_apply_apply] at hle
      exact absurd hle (not_le_of_gt i.isLt)
    have hfS_bij : Function.Bijective
        (fun i : Fin j.succ.1 ↦
          (⟨σ ⟨i.1, i.2.trans j.succ.isLt⟩,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ :
            (S : Set (Fin (m + 1))))) := by
      refine ⟨fun _ _ h ↦ Fin.ext (Fin.mk.inj (σ.injective (Subtype.mk.inj h))),
        fun ⟨w, hwS⟩ ↦ ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hwS
      obtain ⟨i, rfl⟩ := hwS
      exact ⟨i, rfl⟩
    let eS : (Fin j.succ.1 → α) ≃ᵐ (∀ w : (S : Set (Fin (m + 1))), α) :=
      ⟨Equiv.piCongrLeft (fun _ : (S : Set (Fin (m + 1))) ↦ α) (Equiv.ofBijective _ hfS_bij),
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hcompS : condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
        (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) P =
        condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
          (fun x (w : (S : Set (Fin (m + 1)))) ↦ x w.1) P := by
      have hfn : (fun x : Fin (m + 1) → α ↦ fun w : (S : Set (Fin (m + 1))) ↦ x w.1) =
          eS ∘ (fun x (i : Fin j.succ.1) ↦ x (σ ⟨i.1, i.2.trans j.succ.isLt⟩)) := by
        funext x ⟨w, hwS⟩
        simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hwS
        obtain ⟨i, rfl⟩ := hwS
        simp [eS, Equiv.piCongrLeft]
      rw [hfn, condEntropyRVReal_comp_equiv_right eS
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    set pa := hT.treeParent root v
    have hpa_lt : σ.symm pa < j.succ := by simpa [v] using hσ_lt (hT.isChild_treeParent hvr)
    have hpa_S : pa ∈ S := Finset.mem_image.mpr
      ⟨⟨(σ.symm pa).1, hpa_lt⟩, Finset.mem_univ _, by simp⟩
    have hv_not_S : v ∉ S := fun hvS ↦ hS_sub hvS (hT.self_mem_sector root v)
    have hv_ne_pa : v ≠ pa := (hT.isChild_treeParent hvr).ne.symm
    have hdisj : Disjoint ({v} : Set (Fin (m + 1)))
        ((S.erase pa : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
      rw [Finset.coe_erase, Set.disjoint_singleton_left]
      exact fun h ↦ hv_not_S h.1
    have hCI : configCondIndep hTS.1 {v}
        ((S.erase pa : Finset (Fin (m + 1))) : Set (Fin (m + 1)))
        (({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
      rw [Finset.coe_erase, Finset.coe_singleton]
      exact hTS.condIndep_of_separates (separates_sdiff_treeParent' hT root hvr hS_sub)
    have hcmi0 := condMutualInfoRVReal_eq_zero_of_configCondIndep' hTS.1 (S.erase pa) {pa}
      hdisj (Finset.notMem_singleton.mpr hv_ne_pa)
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase pa S)) hCI
    rw [condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable] at hcmi0
    let ePair : ((↥((S.erase pa : Finset (Fin (m + 1))) : Set (Fin (m + 1))) → α) ×
        (↥(({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) → α)) ≃ᵐ
        (∀ w : (S : Set (Fin (m + 1))), α) :=
      ⟨{ toFun := fun fg w ↦
           if hw : w.1 = pa then fg.2 ⟨pa, Finset.mem_singleton_self pa⟩
           else fg.1 ⟨w.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw, Finset.mem_coe.mp w.2⟩)⟩
         invFun := fun f ↦
           (fun w ↦ f ⟨w.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp w.2))⟩,
            fun _ ↦ f ⟨pa, hpa_S⟩)
         left_inv := fun ⟨f, g⟩ ↦ Prod.ext
           (funext fun ⟨w, hw⟩ ↦ by
             have hw_ne : w ≠ pa := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1
             simp [hw_ne])
           (funext fun ⟨w, hw⟩ ↦ by
             obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hw); simp)
         right_inv := fun f ↦ funext fun ⟨w, hwS⟩ ↦ by
           by_cases hw : w = pa <;> simp [hw] },
        Measurable.of_discrete, Measurable.of_discrete⟩
    let eSingleton : (↥(({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) → α) ≃ᵐ α :=
      ⟨{ toFun := fun f ↦ f ⟨pa, Finset.mem_singleton_self pa⟩
         invFun := fun a _ ↦ a
         left_inv := fun f ↦ funext fun ⟨w, hw⟩ ↦ by
           obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hw); rfl
         right_inv := fun _ ↦ rfl },
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hce1 : condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
        (fun x (w : (({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) ↦ x w.1) P =
        condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v) (fun x ↦ x pa) P := by
      have hfn : (fun x : Fin (m + 1) → α ↦ x pa) = eSingleton ∘
          (fun x (w : (({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) ↦ x w.1) := rfl
      rw [hfn, condEntropyRVReal_comp_equiv_right eSingleton
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hce2 : condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
        (fun x ↦ ((fun w : ((S.erase pa : Finset (Fin (m + 1))) : Set (Fin (m + 1))) ↦ x w.1),
          (fun w : (({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) ↦ x w.1))) P =
        condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
          (fun x (w : (S : Set (Fin (m + 1)))) ↦ x w.1) P := by
      have hfn : (fun x : Fin (m + 1) → α ↦ fun w : (S : Set (Fin (m + 1))) ↦ x w.1) =
          ePair ∘ (fun x ↦
            ((fun w : ((S.erase pa : Finset (Fin (m + 1))) : Set (Fin (m + 1))) ↦ x w.1),
             (fun w : (({pa} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) ↦ x w.1))) := by
        funext x ⟨w, hwS⟩; by_cases hw : w = pa <;> simp [ePair, hw]
      rw [hfn, condEntropyRVReal_comp_equiv_right ePair
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hce1' : condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v)
        (fun x (w : (S : Set (Fin (m + 1)))) ↦ x w.1) P =
        condEntropyRVReal (fun x : Fin (m + 1) → α ↦ x v) (fun x ↦ x pa) P := by
      linarith [hcmi0, hce1, hce2]
    have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (U := fun x : Fin (m + 1) → α ↦ x v) (V := fun x : Fin (m + 1) → α ↦ x pa) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rw [toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist hTS.1 v pa,
      shannonEntropyRVReal_coord_eq' hTS.1 v] at hmi
    rw [hcompS, hce1']
    linarith
  have hsum_nodes : (∑ v : Fin (m + 1), finiteShannonEntropy (nodeMarginal p v)) =
      finiteShannonEntropy (nodeMarginal p root) +
        ∑ j : Fin m, finiteShannonEntropy (nodeMarginal p (σ j.succ)) := by
    rw [← σ.sum_comp (fun v ↦ finiteShannonEntropy (nodeMarginal p v)), Fin.sum_univ_succ, hσ0]
  have hsum_edges : (∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v)) =
      ∑ j : Fin m, edgeMutualInfo p s(σ j.succ, hT.treeParent root (σ j.succ)) := by
    refine (Finset.sum_bij (fun (j : Fin m) _ ↦ σ j.succ)
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm)), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective m (σ.injective h))
      (fun v hv ↦ by
        obtain ⟨hv_ne, _⟩ := Finset.mem_erase.mp hv
        obtain ⟨k, hk⟩ := σ.surjective v
        cases k using Fin.cases with
        | zero => exact absurd (hk.symm.trans hσ0) hv_ne
        | succ j => exact ⟨j, Finset.mem_univ _, hk⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hH_eq, hsum_nodes, hsum_edges]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  ring

/-- **General Chow–Liu entropy decomposition**: for any tree-structured distribution `p` on
`(T, root)` (without requiring strict positivity),
$H(p) = \sum_{v} H(p_{\{v\}}) - \sum_{v \neq \mathrm{root}} I(X_v; X_{\mathrm{pa}_T(v)})$. -/
theorem IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo' {d : ℕ} {α : Type*}
    [Fintype α] {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree}
    {root : Fin d} (hTS : IsTreeStructured p T hT root) :
    finiteShannonEntropy p =
      (∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
        ∑ v ∈ Finset.univ.erase root,
          edgeMutualInfo p s(v, hT.treeParent root v) := by
  rcases d with _ | m
  · exact Fin.elim0 root
  · let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    exact tree_structured_entropy_succ hTS

/-- **Chow–Liu tree optimality without strict positivity**: for any tree-structured distribution
`p` on `(T, root)` and any other tree `T'` on `Fin d`, the total edge mutual information of `T'`
is at most that of `T`. -/
theorem IsTreeStructured.sum_edgeMutualInfo_le' {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) (T' : SimpleGraph (Fin d)) [DecidableRel T'.Adj]
    (hT' : T'.IsTree) :
    (∑ e ∈ T'.edgeFinset, edgeMutualInfo p e) ≤
      ∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v) := by
  have hle := shannonEntropy_le_sum_sub_sum_edgeMutualInfo_of_tree hTS.1 T' hT' root
  have heq := hTS.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo'
  linarith

end GeneralChowLiu

/-! ### 2. Kruskal MST Threshold-Component Formula and Perturbation Stability -/

section KruskalMST

/-- The finite set of all spanning trees of a finite graph `G`, represented as edge finsets. -/
noncomputable def spanningTrees {V : Type*} (G : SimpleGraph V) [Fintype V] :
    Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V)) (fun T ↦ G.IsSpanningTree (T : Set (Sym2 V)))
    (Classical.decPred _) Finset.univ

/-- Unfolding formula for `spanningTrees`. -/
lemma spanningTrees_def {V : Type*} (G : SimpleGraph V) [Fintype V] :
    spanningTrees G =
      @Finset.filter (Finset (Sym2 V)) (fun T ↦ G.IsSpanningTree (T : Set (Sym2 V)))
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `spanningTrees G`. -/
@[simp, grind =]
lemma mem_spanningTrees {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : Finset (Sym2 V)} :
    T ∈ spanningTrees G ↔ G.IsSpanningTree (T : Set (Sym2 V)) := by
  classical simp [spanningTrees]

/-- Maximum spanning tree weight $W_{\max}(G, w)$ of a finite graph `G` with edge weights
`w : Sym2 V → ℝ`. -/
noncomputable def maxSpanningTreeWeight {V : Type*} (G : SimpleGraph V) [Fintype V]
    (w : Sym2 V → ℝ) : ℝ :=
  @dite ℝ (spanningTrees G).Nonempty (Classical.propDecidable _)
    (fun h ↦ ((spanningTrees G).image fun T ↦ ∑ e ∈ T, w e).max' (h.image _))
    (fun _ ↦ 0)

/-- Unfolding formula for `maxSpanningTreeWeight`. -/
lemma maxSpanningTreeWeight_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    (w : Sym2 V → ℝ) :
    maxSpanningTreeWeight G w =
      @dite ℝ (spanningTrees G).Nonempty (Classical.propDecidable _)
        (fun h ↦ ((spanningTrees G).image fun T ↦ ∑ e ∈ T, w e).max' (h.image _))
        (fun _ ↦ 0) :=
  rfl

/-- Every spanning tree `T` of `G` has total weight at most `maxSpanningTreeWeight G w`. -/
theorem sum_le_maxSpanningTreeWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} (w : Sym2 V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    (∑ e ∈ T, w e) ≤ maxSpanningTreeWeight G w := by
  classical
  have hmem : T ∈ spanningTrees G := mem_spanningTrees.mpr hT
  have hne : (spanningTrees G).Nonempty := ⟨T, hmem⟩
  rw [maxSpanningTreeWeight_def]
  split_ifs
  exact Finset.le_max' ((spanningTrees G).image fun T ↦ ∑ e ∈ T, w e) (∑ e ∈ T, w e)
    (Finset.mem_image_of_mem _ hmem)

/-- Any connected finite graph admits at least one spanning tree in `spanningTrees G`. -/
lemma spanningTrees_nonempty_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) : (spanningTrees G).Nonempty := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let σ : Fin (Fintype.card ↥G.edgeFinset) ≃ ↥G.edgeFinset :=
    (Fintype.equivFin ↥G.edgeFinset).symm
  exact ⟨G.kruskalFinset σ, mem_spanningTrees.mpr (hG.isSpanningTree_kruskalFinset σ)⟩

/-- For any connected finite graph `G`, there exists a spanning tree `T` achieving
`maxSpanningTreeWeight G w = ∑ e ∈ T, w e`. -/
theorem exists_isSpanningTree_sum_eq_maxSpanningTreeWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (w : Sym2 V → ℝ) :
    ∃ T : Finset (Sym2 V),
      G.IsSpanningTree (T : Set (Sym2 V)) ∧ maxSpanningTreeWeight G w = ∑ e ∈ T, w e := by
  classical
  have hne := spanningTrees_nonempty_of_connected hG
  have hmem := Finset.max'_mem ((spanningTrees G).image fun T ↦ ∑ e ∈ T, w e) (hne.image _)
  obtain ⟨T, hT, hsum⟩ := Finset.mem_image.mp hmem
  refine ⟨T, mem_spanningTrees.mp hT, ?_⟩
  rw [maxSpanningTreeWeight_def]
  split_ifs
  exact hsum.symm

/-- Kruskal's greedy spanning tree along a nonincreasing edge ordering `σ` achieves
`maxSpanningTreeWeight G w`. -/
theorem kruskalFinset_sum_eq_maxSpanningTreeWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    {w : Sym2 V → ℝ} {m : ℕ} {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Antitone fun i ↦ w (σ i)) :
    (∑ e ∈ G.kruskalFinset σ, w e) = maxSpanningTreeWeight G w := by
  refine le_antisymm
    (sum_le_maxSpanningTreeWeight w (hG.isSpanningTree_kruskalFinset σ)) ?_
  obtain ⟨T, hT, hmax⟩ := exists_isSpanningTree_sum_eq_maxSpanningTreeWeight hG w
  rw [hmax]
  exact G.sum_le_sum_kruskalFinset_of_isSpanningForest hwσ
    (hG.isSpanningForest_iff_isSpanningTree.mpr hT)

/-- **MST weight perturbation bound**: if two weight functions `w₁, w₂` on a connected finite graph
`G` differ by at most `η` on every edge of `G`, then their maximum spanning tree weights
differ by at most `(Fintype.card V - 1) * η`. -/
theorem abs_maxSpanningTreeWeight_sub_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {w₁ w₂ : Sym2 V → ℝ} {η : ℝ}
    (hw : ∀ e ∈ G.edgeSet, |w₁ e - w₂ e| ≤ η) :
    |maxSpanningTreeWeight G w₁ - maxSpanningTreeWeight G w₂| ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * η := by
  have hone : ∀ u₁ u₂ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, |u₁ e - u₂ e| ≤ η) →
      maxSpanningTreeWeight G u₁ - maxSpanningTreeWeight G u₂ ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) * η := fun u₁ u₂ hu ↦ by
    obtain ⟨T, hT, hmax⟩ := exists_isSpanningTree_sum_eq_maxSpanningTreeWeight hG u₁
    have hle := sum_le_maxSpanningTreeWeight u₂ hT
    have hsub : maxSpanningTreeWeight G u₁ - maxSpanningTreeWeight G u₂ ≤
        ∑ e ∈ T, (u₁ e - u₂ e) := by
      rw [hmax, Finset.sum_sub_distrib]; linarith
    refine hsub.trans ((Finset.sum_le_sum fun e he ↦
      (le_abs_self _).trans (hu e (hT.1 he))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hT.card_eq]
  exact abs_sub_le_iff.mpr
    ⟨hone w₁ w₂ hw, hone w₂ w₁ fun e he ↦ by rw [abs_sub_comm]; exact hw e he⟩

/-- **MST weight perturbation bound** in terms of `Fintype.card V * η`. -/
theorem abs_maxSpanningTreeWeight_sub_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {w₁ w₂ : Sym2 V → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ e ∈ G.edgeSet, |w₁ e - w₂ e| ≤ η) :
    |maxSpanningTreeWeight G w₁ - maxSpanningTreeWeight G w₂| ≤
      (Fintype.card V : ℝ) * η := by
  refine (abs_maxSpanningTreeWeight_sub_le hG hw).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card V) 1) hη

/-- The threshold subgraph `thresholdGraph w τ` on `V` retaining all edges `s(u, v)` (`u ≠ v`)
whose weight `w s(u, v)` is at least `τ`. -/
def thresholdGraph {V : Type*} (w : Sym2 V → ℝ) (τ : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ τ ≤ w s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding formula for `thresholdGraph`. -/
lemma thresholdGraph_def {V : Type*} (w : Sym2 V → ℝ) (τ : ℝ) :
    thresholdGraph w τ =
      { Adj := fun u v ↦ u ≠ v ∧ τ ≤ w s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization for `thresholdGraph`. -/
@[simp, grind =]
lemma thresholdGraph_adj {V : Type*} (w : Sym2 V → ℝ) (τ : ℝ) (u v : V) :
    (thresholdGraph w τ).Adj u v ↔ u ≠ v ∧ τ ≤ w s(u, v) :=
  Iff.rfl

private lemma edgeSet_fromEdgeSet_of_subset' {V : Type*} {G : SimpleGraph V}
    {s : Set (Sym2 V)} (hsub : s ⊆ G.edgeSet) :
    (fromEdgeSet s).edgeSet = s := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact Set.sep_eq_self_iff_mem_true.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hsub he)

/-- **Kruskal's MST threshold-component weight identity**: for any $d \ge 1$ and edge weights
$w : \mathrm{Sym2}(\mathrm{Fin}\,d) \to \{0, \varepsilon, 2\varepsilon, \ldots, M\varepsilon\}$
($\varepsilon > 0$), the maximum spanning tree weight of the complete graph $K_d$ equals
$$W_{\max}(K_d, w) = \varepsilon M d - \varepsilon \sum_{m=1}^M \eta_m,$$
where $\eta_m$ is the number of connected components of `thresholdGraph w (m * ε)`. -/
theorem maxSpanningTreeWeight_eq_sub_sum_connectedComponent {d M : ℕ} [NeZero d]
    {ε : ℝ} (hε : 0 < ε) {w : Sym2 (Fin d) → ℝ}
    (hw : ∀ e ∈ (⊤ : SimpleGraph (Fin d)).edgeSet, ∃ k ≤ M, w e = (k : ℝ) * ε) :
    maxSpanningTreeWeight (⊤ : SimpleGraph (Fin d)) w =
      ε * (M : ℝ) * (d : ℝ) -
        ε * ∑ m ∈ Finset.Icc 1 M,
          (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ) := by
  classical
  let G : SimpleGraph (Fin d) := ⊤
  have hG : G.Connected := connected_top
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone fun e : ↥G.edgeFinset ↦ w e.1
  let T := G.kruskalFinset σ
  have hT_tree : G.IsSpanningTree (T : Set (Sym2 (Fin d))) := hG.isSpanningTree_kruskalFinset σ
  have hmax : maxSpanningTreeWeight G w = ∑ e ∈ T, w e :=
    (kruskalFinset_sum_eq_maxSpanningTreeWeight hG hwσ).symm
  have hcycle : ∀ ⦃u v : Fin d⦄, s(u, v) ∈ G.edgeSet \ (T : Set (Sym2 (Fin d))) →
      ∀ p : (fromEdgeSet (T : Set (Sym2 (Fin d)))).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, w s(u, v) ≤ w f := by
    have hmin := (spanning_tree_min_cost_iff_cycle_optimality (G := G) (c := fun e ↦ -w e)
      hT_tree.1 hT_tree.2).mp fun T' hT' ↦ by
        simp only [Finset.sum_neg_distrib, neg_le_neg_iff]
        rw [← hmax]
        exact sum_le_maxSpanningTreeWeight w hT'
    intro u v huv p hp f hf
    exact neg_le_neg_iff.mp (hmin huv p hp f hf)
  have hcard_m : ∀ m ∈ Finset.Icc 1 M,
      ((T.filter fun e ↦ (m : ℝ) * ε ≤ w e).card : ℝ) =
        (d : ℝ) - (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ) := by
    intro m _
    let Tm := T.filter fun e ↦ (m : ℝ) * ε ≤ w e
    let Gm := thresholdGraph w ((m : ℝ) * ε)
    have hTm_sub : (Tm : Set (Sym2 (Fin d))) ⊆ Gm.edgeSet := by
      intro e he
      obtain ⟨heT, hwe⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (top_adj u v).mp (G.mem_edgeSet.mp (hT_tree.1 heT))
        exact Gm.mem_edgeSet.mpr ⟨huv, hwe⟩
    have hTm_acyc : (fromEdgeSet (Tm : Set (Sym2 (Fin d)))).IsAcyclic :=
      hT_tree.2.isAcyclic.anti
        (fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hreach_eq : (fromEdgeSet (Tm : Set (Sym2 (Fin d)))).Reachable = Gm.Reachable := by
      ext u v
      refine ⟨Reachable.mono ((fromEdgeSet_le (s := (Tm : Set (Sym2 (Fin d)))) (G := Gm)).mpr
        (Set.sdiff_subset.trans hTm_sub)), fun huv ↦ ?_⟩
      rcases huv with ⟨w_walk⟩
      induction w_walk with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
        refine Reachable.trans ?_ ih
        by_cases hmem : s(a, b) ∈ T
        · have hadj : (fromEdgeSet (Tm : Set (Sym2 (Fin d)))).Adj a b := by
            rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset' hTm_sub]
            exact Finset.mem_filter.mpr ⟨hmem, hab.2⟩
          exact hadj.reachable
        · obtain ⟨p, hp, _⟩ := hT_tree.2.existsUnique_path a b
          have hp_sub : ∀ f ∈ p.edges,
              f ∈ (fromEdgeSet (Tm : Set (Sym2 (Fin d)))).edgeSet := by
            intro f hf
            rw [edgeSet_fromEdgeSet_of_subset' hTm_sub]
            have hfT : f ∈ T := by
              have hf_edge : f ∈ (fromEdgeSet (T : Set (Sym2 (Fin d)))).edgeSet :=
                p.edges_subset_edgeSet hf
              rwa [edgeSet_fromEdgeSet_of_subset' hT_tree.1] at hf_edge
            have hle : w s(a, b) ≤ w f :=
              hcycle ⟨G.mem_edgeSet.mpr hab.1, hmem⟩ p hp f hf
            exact Finset.mem_filter.mpr ⟨hfT, hab.2.trans hle⟩
          exact (p.transfer _ hp_sub).reachable
    have hcomp_eq : Nat.card (fromEdgeSet (Tm : Set (Sym2 (Fin d)))).ConnectedComponent =
        Nat.card Gm.ConnectedComponent := by
      congr 1; exact congrArg Quot hreach_eq
    have hadd := card_add_card_connectedComponent_of_subset_edgeSet_fintype hTm_sub hTm_acyc
    rw [hcomp_eq, Fintype.card_fin] at hadd
    have haddR : (Tm.card : ℝ) + (Nat.card Gm.ConnectedComponent : ℝ) = (d : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hsum_comm : (∑ m ∈ Finset.Icc 1 M,
      ((T.filter fun e ↦ (m : ℝ) * ε ≤ w e).card : ℝ)) =
      ∑ e ∈ T, (w e / ε) := by
    have hrewrite : ∀ m : ℕ,
        ((T.filter fun e ↦ (m : ℝ) * ε ≤ w e).card : ℝ) =
          ∑ e ∈ T, if (m : ℝ) * ε ≤ w e then (1 : ℝ) else 0 := fun m ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨k, hkM, hwe⟩ := hw e (hT_tree.1 he)
    have hiff : ∀ m : ℕ, ((m : ℝ) * ε ≤ w e) ↔ m ≤ k := fun m ↦ by
      rw [hwe]; exact (mul_le_mul_iff_left₀ hε).trans Nat.cast_le
    have hfilter : Finset.filter (fun m : ℕ ↦ (m : ℝ) * ε ≤ w e) (Finset.Icc 1 M) =
        Finset.Icc 1 k := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, hiff m]
      exact ⟨fun ⟨⟨h1, _⟩, hmk⟩ ↦ ⟨h1, hmk⟩, fun ⟨h1, hmk⟩ ↦ ⟨⟨h1, hmk.trans hkM⟩, hmk⟩⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one, hwe, mul_div_cancel_right₀ _ hε.ne']
  have hsum_rhs : (∑ m ∈ Finset.Icc 1 M,
      ((d : ℝ) - (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ))) =
      (M : ℝ) * (d : ℝ) - ∑ m ∈ Finset.Icc 1 M,
        (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show M + 1 - 1 = M by omega, nsmul_eq_mul]
  have heq_sums : (∑ e ∈ T, (w e / ε)) =
      (M : ℝ) * (d : ℝ) - ∑ m ∈ Finset.Icc 1 M,
        (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ) := by
    rw [← hsum_comm, ← hsum_rhs]
    exact Finset.sum_congr rfl hcard_m
  rw [hmax]
  calc (∑ e ∈ T, w e)
      = ε * ∑ e ∈ T, (w e / ε) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ (mul_div_cancel₀ (w e) hε.ne').symm
    _ = ε * ((M : ℝ) * (d : ℝ) - ∑ m ∈ Finset.Icc 1 M,
          (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ)) := by rw [heq_sums]
    _ = ε * (M : ℝ) * (d : ℝ) - ε * ∑ m ∈ Finset.Icc 1 M,
          (Nat.card (thresholdGraph w ((m : ℝ) * ε)).ConnectedComponent : ℝ) := by ring

end KruskalMST

end Papers.arxiv_2305_07751
