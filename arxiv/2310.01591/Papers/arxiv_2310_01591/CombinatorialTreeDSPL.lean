module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v1), https://arxiv.org/abs/2310.01591v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.LabeledTree.RootedForestCount
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Papers.arxiv_2310_01591.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Combinatorial Tree DSPL, ER Equiprobability, and Resistance Distance

This module formalizes the structural graph-theoretic, combinatorial, probabilistic, and
electrical-resistance properties of finite tree components in subcritical Erdős–Rényi networks from
Barak Budnick, Ofer Biham, and Eytan Katzav, *The distribution of shortest path lengths on trees
of a given size in subcritical Erdős–Rényi networks* (`arXiv:2310.01591v1`, Phys. Rev. E 108,
044310, 2023), Sections I, II, and IV and Figure 2.

## Main declarations

- `isTree_unique_path`, `isTree_isBridge_of_adj`, `isTree_isCutVertex_of_two_le_degree`:
  Section I structural properties of trees (unique shortest paths, every edge is a bridge, every
  node of degree `≥ 2` is an articulation point).
- `generalizedCayleyForestCount`, `treeDSPL_eq_meirMoonTreeDistProb`,
  `treeDSPL_eq_forest_backbone_ratio`, `treeDSPL_eq_uniform_labeled_tree_prob`,
  `treeDSPL_eq_ordered_pair_uniform_prob`:
  Section II combinatorial derivation of $P(L = \ell \mid S = s)$ via backbone paths and the
  generalized Cayley forest formula $T_{s, \ell + 1} = (\ell + 1) s^{s - \ell - 2}$
  (Eqs. 29–31).
- `isIsolatedTreeComponentOn`, `erdosRenyiMeasure_real_isIsolatedTreeComponentOn`,
  `erdosRenyiMeasure_isolatedTree_equiprobable`:
  Section II exact probability $p^{s - 1} (1 - p)^{\binom{s}{2} - (s - 1)} (1 - p)^{s (N - s)}$ of
  a labeled isolated tree component in $G(N, p)$ and uniform sampling across all $s^{s - 2}$
  labeled trees (Eq. 32).
- `isTree_effectiveResistance_eq_dist`, `uniform_labeled_tree_effectiveResistance_dist`:
  Section IV equality between resistance distance and shortest-path distance on trees.
- `cayley_small_size_topology_partitions`, `fin_four_tree_topology_partition`:
  Figure 2 small-$s$ labeled tree topology partitions for $s = 1, \dots, 7$ and explicit
  star/path classification on `Fin 4`.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Finset Nat

namespace Papers.arxiv_2310_01591

/-! ### 1. Section I Structural Properties of Tree Components -/

/-- On a tree `T`, any two simple paths between `u` and `v` are equal and have length
`T.dist u v` (Section I). -/
theorem isTree_unique_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p q : T.Walk u v} (hp : p.IsPath) (hq : q.IsPath) :
    p = q ∧ p.length = T.dist u v := by
  have hp_eq : p = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
  have hq_eq : q = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hq
  refine ⟨hp_eq.trans hq_eq.symm, ?_⟩
  rw [hp_eq, hT.uniquePath_length_eq_dist u v]

/-- Every edge of a tree `T` is a bridge: removing `s(u, v)` disconnects `u` from `v`
(Section I). -/
theorem isTree_isBridge_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : T.IsBridge s(u, v) :=
  SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv

/-- On a finite tree `T`, every vertex `v` of degree at least `2` is an articulation point
(cut vertex) (Section I). -/
theorem isTree_isCutVertex_of_two_le_degree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v : V} (hdeg : 2 ≤ T.degree v) :
    T.IsCutVertex v := by
  classical
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  have hcard : 1 < (T.neighborFinset v).card := by
    rw [T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hcard
  rw [SimpleGraph.mem_neighborFinset] at hu hw
  have huv : u ≠ v := (T.ne_of_adj hu).symm
  have hwv : w ≠ v := (T.ne_of_adj hw).symm
  refine ⟨u, w, huv, hwv, hT.connected u w, fun p ↦ ?_⟩
  let q := p.toPath
  have hq_path : q.1.IsPath := q.2
  let r : T.Walk u w := Walk.cons hu.symm (Walk.cons hw Walk.nil)
  have hr_path : r.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [hwv.symm]
    · simp [huv, huw]
  have hqr : q.1 = r := (isTree_unique_path hT hq_path hr_path).1
  have hv_mem_r : v ∈ r.support := by simp [r]
  rw [← hqr] at hv_mem_r
  exact Walk.support_toPath_subset_support p hv_mem_r

/-! ### 2. Section II Combinatorial Derivation of $P(L = \ell \mid S = s)$ -/

/-- Generalized Cayley formula $T_{s, k} = k \, s^{s - k - 1}$ for $1 \le k < s$ (and $1$ for
$k \ge s$) counting labeled forests on $s$ vertices with $k$ fixed rooted tree components
(Eq. 30). -/
@[expose] def generalizedCayleyForestCount (s k : ℕ) : ℕ :=
  if k < s then k * s ^ (s - k - 1) else 1

/-- Definitional unfolding of `generalizedCayleyForestCount`. -/
theorem generalizedCayleyForestCount_def (s k : ℕ) :
    generalizedCayleyForestCount s k = if k < s then k * s ^ (s - k - 1) else 1 := rfl

/-- On a finite vertex set `V` of size `s`, the number of labeled rooted forests with a fixed
nonempty root set `R` of size `k` equals `generalizedCayleyForestCount s k` (Eq. 30). -/
theorem natCard_isRootedForest_eq_generalizedCayleyForestCount {V : Type*} [Fintype V]
    (R : Finset V) (hR1 : 1 ≤ R.card) :
    Nat.card {F : SimpleGraph V // F.IsRootedForest (R : Set V)} =
      generalizedCayleyForestCount (Fintype.card V) R.card := by
  rw [SimpleGraph.natCard_isRootedForest R hR1, generalizedCayleyForestCount_def]

/-- In the support range $s \ge 2$ and $1 \le \ell \le s - 1$, `treeDSPL s ℓ` coincides with
the Meir–Moon labeled-tree distance probability `SimpleGraph.meirMoonTreeDistProb s ℓ`
(Section II). -/
theorem treeDSPL_eq_meirMoonTreeDistProb {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ s - 1) :
    treeDSPL s ℓ = SimpleGraph.meirMoonTreeDistProb s ℓ := by
  rw [treeDSPL_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs, hℓ1, hℓs⟩ h),
    SimpleGraph.meirMoonTreeDistProb_def]

/-- Combinatorial backbone-and-forest ratio formula for $P(L = \ell \mid S = s)$: choosing
$\ell - 1$ ordered intermediate vertices on the unique backbone path between two endpoints and
attaching a labeled rooted forest counted by $T_{s, \ell + 1}$, divided by $T_s = s^{s - 2}$
(Eqs. 29–31). -/
theorem treeDSPL_eq_forest_backbone_ratio {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ1 : 1 ≤ ℓ)
    (hℓs : ℓ ≤ s - 1) :
    treeDSPL s ℓ =
      ((generalizedCayleyForestCount s (ℓ + 1) * (s - 2).choose (ℓ - 1) * (ℓ - 1)! : ℕ) : ℝ) /
        ((s ^ (s - 2) : ℕ) : ℝ) := by
  classical
  have _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  let u : Fin s := ⟨0, by omega⟩
  let v : Fin s := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hℓs' : ℓ ≤ Fintype.card (Fin s) - 1 := by simpa using hℓs
  have hnum :
      Nat.card {T : SimpleGraph (Fin s) // T.IsTree ∧ T.dist u v = ℓ} =
        generalizedCayleyForestCount s (ℓ + 1) * (s - 2).choose (ℓ - 1) * (ℓ - 1)! := by
    rw [SimpleGraph.natCard_isTree_dist_eq huv hℓ1 hℓs', Fintype.card_fin,
      generalizedCayleyForestCount_def, Nat.descFactorial_eq_factorial_mul_choose,
      show s - (ℓ + 1) - 1 = s - ℓ - 2 by omega]
    ring
  have hden : Nat.card {T : SimpleGraph (Fin s) // T.IsTree} = s ^ (s - 2) := by
    rw [SimpleGraph.natCard_isTree (Fin s), Nat.card_fin]
  have hratio := SimpleGraph.natCard_isTree_dist_eq_div_natCard_isTree huv hℓ1 hℓs'
  rw [hnum, hden, Fintype.card_fin] at hratio
  rw [treeDSPL_eq_meirMoonTreeDistProb hs hℓ1 hℓs, ← hratio]

/-- For any distinct vertices `u ≠ v` in a finite vertex set `V` of size `s`, the fraction of
labeled trees on `V` in which `T.dist u v = ℓ` equals `treeDSPL s ℓ` (Section II). -/
theorem treeDSPL_eq_uniform_labeled_tree_prob {V : Type*} [Fintype V] {s : ℕ}
    (hs : Fintype.card V = s) {u v : V} (huv : u ≠ v) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓs : ℓ ≤ s - 1) :
    (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist u v = ℓ} : ℝ) /
      (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ) = treeDSPL s ℓ := by
  subst hs
  rw [SimpleGraph.natCard_isTree_dist_eq_div_natCard_isTree huv hℓ1 hℓs,
    treeDSPL_eq_meirMoonTreeDistProb (by omega) hℓ1 hℓs]

/-- Averaging the uniform labeled-tree distance probability over all ordered pairs of distinct
vertices `(u, v) ∈ Finset.univ.offDiag` yields `treeDSPL s ℓ` (Section II). -/
theorem treeDSPL_eq_ordered_pair_uniform_prob {V : Type*} [Fintype V] {s : ℕ}
    (hs : Fintype.card V = s) (hs2 : 2 ≤ s) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ s - 1) :
    (∑ p ∈ (Finset.univ : Finset V).offDiag,
        (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist p.1 p.2 = ℓ} : ℝ) /
          (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ)) /
      (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) = treeDSPL s ℓ := by
  classical
  have hsum :
      (∑ p ∈ (Finset.univ : Finset V).offDiag,
          (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist p.1 p.2 = ℓ} : ℝ) /
            (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ)) =
        (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) * treeDSPL s ℓ := by
    calc
      (∑ p ∈ (Finset.univ : Finset V).offDiag,
          (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.dist p.1 p.2 = ℓ} : ℝ) /
            (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ))
        = ∑ _p ∈ (Finset.univ : Finset V).offDiag, treeDSPL s ℓ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [Finset.mem_offDiag] at hp
            exact treeDSPL_eq_uniform_labeled_tree_prob hs hp.2.2 hℓ1 hℓs
      _ = (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) * treeDSPL s ℓ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hmul_gt : s < s * s := by
    calc
      s = s * 1 := (Nat.mul_one s).symm
      _ < s * s := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hcard_pos : 0 < (Finset.univ : Finset V).offDiag.card := by
    rw [Finset.offDiag_card, Finset.card_univ, hs]
    omega
  have hcard_ne : (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  rw [hsum, mul_div_cancel_left₀ _ hcard_ne]

/-! ### 3. Section II Exact ER Isolated Tree Component Probability & Equiprobability -/

/-- Predicate asserting that `S` induces a copy of `T` in `G` and has no edges leaving `S`, so `S`
is an isolated component of `G` with labeled structure `T` (Section II, Eq. 32). -/
@[expose] def isIsolatedTreeComponentOn {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (T : SimpleGraph S) : Prop :=
  (∀ u : S, ∀ v : S, G.Adj u.1 v.1 ↔ T.Adj u v) ∧ (∀ u : S, ∀ w ∉ S, ¬ G.Adj u.1 w)

/-- Definitional unfolding of `isIsolatedTreeComponentOn`. -/
theorem isIsolatedTreeComponentOn_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (T : SimpleGraph S) :
    isIsolatedTreeComponentOn G S T =
      ((∀ u : S, ∀ v : S, G.Adj u.1 v.1 ↔ T.Adj u v) ∧ (∀ u : S, ∀ w ∉ S, ¬ G.Adj u.1 w)) :=
  rfl

private def embedSubEdge {V : Type*} (S : Finset V) :
    {e : Sym2 S // ¬ e.IsDiag} ↪ {e : Sym2 V // ¬ e.IsDiag} where
  toFun e := ⟨e.1.map Subtype.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he⟩
  inj' := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

private def internalPairFinset {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.map (embedSubEdge S)

private lemma mem_internalPairFinset_iff {V : Type*} [DecidableEq V] (S : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e ∈ internalPairFinset S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp only [internalPairFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e', _⟩, rfl⟩ v hv
    rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
    exact w.2
  · intro hmem
    rcases e with ⟨e, he⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    change ¬ (s(u, v)).IsDiag at he
    have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
    have huv : (⟨u, hu⟩ : S) ≠ ⟨v, hv⟩ := fun h ↦
      Sym2.mk_isDiag_iff.not.mp he (congrArg Subtype.val h)
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr huv⟩, Subtype.ext rfl⟩

private lemma card_internalPairFinset {V : Type*} [DecidableEq V] (S : Finset V) :
    (internalPairFinset S).card = S.card.choose 2 := by
  rw [internalPairFinset, Finset.card_map, Finset.card_univ, Sym2.card_subtype_not_diag,
    Fintype.card_coe]

private def treeEdgeFinsetIn {V : Type*} [DecidableEq V] (S : Finset V)
    (T : SimpleGraph S) [DecidableRel T.Adj] :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  ((Finset.univ : Finset {e : Sym2 S // ¬ e.IsDiag}).filter
    (fun e ↦ e.1 ∈ T.edgeSet)).map (embedSubEdge S)

private lemma treeEdgeFinsetIn_subset_internal {V : Type*} [DecidableEq V]
    (S : Finset V) (T : SimpleGraph S) [DecidableRel T.Adj] :
    treeEdgeFinsetIn S T ⊆ internalPairFinset S := by
  intro e he
  rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
  exact Finset.mem_map.mpr ⟨e', Finset.mem_univ e', rfl⟩

private lemma mem_treeEdgeFinsetIn_iff {V : Type*} [DecidableEq V] (S : Finset V)
    (T : SimpleGraph S) [DecidableRel T.Adj] (u v : S) (huv : u ≠ v) :
    (⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr (Subtype.val_injective.ne huv)⟩ :
        {e : Sym2 V // ¬ e.IsDiag}) ∈ treeEdgeFinsetIn S T ↔ T.Adj u v := by
  simp only [treeEdgeFinsetIn, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e', he'⟩, hmem, heq⟩
    have hmap : e'.map Subtype.val = s(u.1, v.1) := congrArg Subtype.val heq
    have he'_eq : e' = s(u, v) :=
      Sym2.map.injective Subtype.val_injective (hmap.trans rfl)
    simpa [he'_eq] using hmem
  · intro hadj
    exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, hadj, Subtype.ext rfl⟩

private lemma card_treeEdgeFinsetIn {V : Type*} [DecidableEq V] (S : Finset V)
    (T : SimpleGraph S) [DecidableRel T.Adj] :
    (treeEdgeFinsetIn S T).card = T.edgeFinset.card := by
  rw [treeEdgeFinsetIn, Finset.card_map]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    exact SimpleGraph.mem_edgeFinset.mpr he.2
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    have he_set : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    exact ⟨⟨e, T.not_isDiag_of_mem_edgeSet he_set⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_set⟩, rfl⟩

private def boundaryEdgeEmbed {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    {p : V × V // p ∈ S ×ˢ (Finset.univ \ S)} ↪ {e : Sym2 V // ¬ e.IsDiag} where
  toFun p := ⟨s(p.1.1, p.1.2), by
    rw [Sym2.mk_isDiag_iff]
    have hp := Finset.mem_product.mp p.2
    have hp2 := Finset.mem_sdiff.mp hp.2
    exact fun h ↦ hp2.2 (h ▸ hp.1)⟩
  inj' := by
    rintro ⟨⟨a₁, b₁⟩, hp₁⟩ ⟨⟨a₂, b₂⟩, hp₂⟩ h
    have ha₁ : a₁ ∈ S := (Finset.mem_product.mp hp₁).1
    have hb₁ : b₁ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₁).2).2
    have ha₂ : a₂ ∈ S := (Finset.mem_product.mp hp₂).1
    have hb₂ : b₂ ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2
    have hsym : s(a₁, b₁) = s(a₂, b₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd ha₁ hb₂

private def boundaryPairFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.map (boundaryEdgeEmbed S)

private lemma mem_boundaryPairFinset_of_mem_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∉ S) (huw : u ≠ w) :
    (⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∈
      boundaryPairFinset S := by
  have hp : (u, w) ∈ S ×ˢ (Finset.univ \ S) :=
    Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  exact Finset.mem_map.mpr ⟨⟨(u, w), hp⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private lemma card_boundaryPairFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (boundaryPairFinset S).card = S.card * (Fintype.card V - S.card) := by
  rw [boundaryPairFinset, Finset.card_map, Finset.card_univ, Fintype.card_coe, Finset.card_product,
    Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]

private lemma disjoint_internalPairFinset_boundaryPairFinset {V : Type*} [Fintype V]
    [DecidableEq V] (S : Finset V) :
    Disjoint (internalPairFinset S) (boundaryPairFinset S) := by
  rw [Finset.disjoint_left]
  intro e hin hbnd
  rw [mem_internalPairFinset_iff] at hin
  rcases Finset.mem_map.mp hbnd with ⟨⟨⟨a, b⟩, hp⟩, _, rfl⟩
  have hb : b ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
  exact hb (hin b (Sym2.mem_mk_right a b))

private lemma isIsolatedTreeComponentOn_edgeBoolEquiv_iff {V : Type*} [Fintype V] [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (S : Finset V) (T : SimpleGraph S)
    [DecidableRel T.Adj] :
    isIsolatedTreeComponentOn (edgeBoolEquiv V ω) S T ↔
      (∀ e ∈ treeEdgeFinsetIn S T, ω e = true) ∧
        (∀ e ∈ (internalPairFinset S \ treeEdgeFinsetIn S T) ∪ boundaryPairFinset S,
          ω e = false) := by
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp he with ⟨⟨e', hnd'⟩, hmem, rfl⟩
      rw [Finset.mem_filter] at hmem
      obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e'
      have hadj : T.Adj u v := hmem.2
      have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne hadj.ne
      exact ((edgeBoolEquiv_adj V ω u.1 v.1).mp ((hin u v).mpr hadj)).2
    · intro e he
      rcases Finset.mem_union.mp he with he_non | he_bnd
      · rw [Finset.mem_sdiff] at he_non
        rcases Finset.mem_map.mp he_non.1 with ⟨⟨e', hnd'⟩, _, rfl⟩
        obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e'
        change ¬ (s(u, v)).IsDiag at hnd'
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd'
        have hnadj : ¬ T.Adj u v := fun hadj ↦
          he_non.2 ((mem_treeEdgeFinsetIn_iff S T u v huv).mpr hadj)
        have hnadjG : ¬ (edgeBoolEquiv V ω).Adj u.1 v.1 := fun hG ↦ hnadj ((hin u v).mp hG)
        have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv
        cases hval : ω (embedSubEdge S ⟨s(u, v), hnd'⟩)
        · rfl
        · exfalso
          exact hnadjG ((edgeBoolEquiv_adj V ω u.1 v.1).mpr ⟨huv_val, hval⟩)
      · rcases Finset.mem_map.mp he_bnd with ⟨⟨⟨a, b⟩, hp⟩, _, rfl⟩
        have ha : a ∈ S := (Finset.mem_product.mp hp).1
        have hb : b ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        have hnadjG : ¬ (edgeBoolEquiv V ω).Adj a b := hout ⟨a, ha⟩ b hb
        cases hval : ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
        · exact hval
        · exfalso
          exact hnadjG ((edgeBoolEquiv_adj V ω a b).mpr ⟨hab, hval⟩)
  · rintro ⟨htrue, hfalse⟩
    refine ⟨?_, ?_⟩
    · intro u v
      by_cases huv : u = v
      · subst huv
        simp
      · have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv
        let e : {e : Sym2 V // ¬ e.IsDiag} :=
          ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr huv_val⟩
        rw [edgeBoolEquiv_adj]
        refine ⟨fun ⟨_, hω⟩ ↦ ?_, fun hadj ↦ ⟨huv_val, ?_⟩⟩
        · by_contra hnadj
          have he_in : e ∈ internalPairFinset S := by
            rw [mem_internalPairFinset_iff]
            intro w hw
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact u.2
            · exact v.2
          have he_not_tree : e ∉ treeEdgeFinsetIn S T := by
            rw [mem_treeEdgeFinsetIn_iff S T u v huv]
            exact hnadj
          have he_false : ω e = false :=
            hfalse e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he_in, he_not_tree⟩))
          rw [hω] at he_false
          cases he_false
        · exact htrue e ((mem_treeEdgeFinsetIn_iff S T u v huv).mpr hadj)
    · intro u w hw hadj
      have huw : u.1 ≠ w := fun h ↦ hw (h ▸ u.2)
      have hω : ω ⟨s(u.1, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ = true :=
        ((edgeBoolEquiv_adj V ω u.1 w).mp hadj).2
      have he_false : ω ⟨s(u.1, w), Sym2.mk_isDiag_iff.not.mpr huw⟩ = false :=
        hfalse _ (Finset.mem_union_right _
          (mem_boundaryPairFinset_of_mem_notMem S u.2 hw huw))
      rw [hω] at he_false
      cases he_false

private lemma bernoulliHomMeasure_real_cylinder {ι : Type*} (p : unitInterval)
    {E₁ E₂ : Finset ι} (hdisj : Disjoint E₁ E₂) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | (∀ e ∈ E₁, ω e = true) ∧
        (∀ e ∈ E₂, ω e = false)} =
      (p : ℝ) ^ E₁.card * (1 - (p : ℝ)) ^ E₂.card := by
  classical
  let E := E₁ ∪ E₂
  let U : Set ι := (E : Set ι)
  let ω₀ : U → Bool := fun e ↦ if e.1 ∈ E₁ then true else false
  have hm_dom : Measurable (U.domRestrict : (ι → Bool) → (U → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({ω₀} : Set (U → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hpre :
      {ω : ι → Bool | (∀ e ∈ E₁, ω e = true) ∧ (∀ e ∈ E₂, ω e = false)} =
        U.domRestrict ⁻¹' ({ω₀} : Set (U → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Set.domRestrict_apply, Subtype.forall, Finset.mem_coe, E, U, ω₀, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ e (he1 | he2)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he1 h)]
        exact h1 e he1
      · have hnot : e ∉ E₁ := Finset.disjoint_right.mp hdisj he2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        exact h2 e he2
    · intro h
      refine ⟨fun e he1 ↦ ?_, fun e he2 ↦ ?_⟩
      · have h' := h e (Or.inl he1)
        rwa [ite_eq_left_iff.mpr (fun h0 ↦ absurd he1 h0)] at h'
      · have hnot : e ∉ E₁ := Finset.disjoint_right.mp hdisj he2
        have h' := h e (Or.inr he2)
        rwa [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnot)] at h'
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  have hprod :
      (∏ e : U, if ω₀ e then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ e ∈ E, if e ∈ E₁ then (p : ℝ) else 1 - (p : ℝ) := by
    simpa [U, ω₀] using
      (Finset.prod_coe_sort E (fun e ↦ if e ∈ E₁ then (p : ℝ) else 1 - (p : ℝ)))
  rw [hprod, show E = E₁ ∪ E₂ from rfl, Finset.prod_union hdisj]
  have hprod1 : (∏ e ∈ E₁, if e ∈ E₁ then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ E₁.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ ite_eq_left_iff.mpr (fun h ↦ absurd he h)
  have hprod2 :
      (∏ e ∈ E₂, if e ∈ E₁ then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ E₂.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj he))
  rw [hprod1, hprod2]

/-- In the Erdős–Rényi random graph $G(N, p)$ on `V`, the probability that a fixed vertex subset
`S` of size `s` forms an isolated component with labeled tree `T` is
$p^{s - 1} (1 - p)^{\binom{s}{2} - (s - 1)} (1 - p)^{s (N - s)}$ (Section II, Eq. 32). -/
theorem erdosRenyiMeasure_real_isIsolatedTreeComponentOn {V : Type*} [Fintype V]
    (p : unitInterval) {S : Finset V} {s : ℕ} (hs : S.card = s) {T : SimpleGraph S}
    (hT : T.IsTree) :
    (ProbabilityTheory.erdosRenyiMeasure V p).real
        {G : SimpleGraph V | isIsolatedTreeComponentOn G S T} =
      (p : ℝ) ^ (s - 1) * (1 - (p : ℝ)) ^ (s.choose 2 - (s - 1)) *
        (1 - (p : ℝ)) ^ (s * (Fintype.card V - s)) := by
  classical
  rw [erdosRenyiMeasure_real_apply]
  have hpre :
      edgeBoolEquiv V ⁻¹' {G : SimpleGraph V | isIsolatedTreeComponentOn G S T} =
        {ω : {e : Sym2 V // ¬ e.IsDiag} → Bool |
          (∀ e ∈ treeEdgeFinsetIn S T, ω e = true) ∧
            (∀ e ∈ (internalPairFinset S \ treeEdgeFinsetIn S T) ∪ boundaryPairFinset S,
              ω e = false)} := by
    ext ω
    exact isIsolatedTreeComponentOn_edgeBoolEquiv_iff ω S T
  have hdisj :
      Disjoint (treeEdgeFinsetIn S T)
        ((internalPairFinset S \ treeEdgeFinsetIn S T) ∪ boundaryPairFinset S) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_sdiff,
      (disjoint_internalPairFinset_boundaryPairFinset S).mono_left
        (treeEdgeFinsetIn_subset_internal S T)⟩
  have hdisj_false :
      Disjoint (internalPairFinset S \ treeEdgeFinsetIn S T) (boundaryPairFinset S) :=
    (disjoint_internalPairFinset_boundaryPairFinset S).mono_left Finset.sdiff_subset
  have hcard_tree : (treeEdgeFinsetIn S T).card = s - 1 := by
    rw [card_treeEdgeFinsetIn]
    have hcard_eq := hT.card_edgeFinset
    rw [Fintype.card_coe, hs] at hcard_eq
    omega
  have hcard_false :
      ((internalPairFinset S \ treeEdgeFinsetIn S T) ∪ boundaryPairFinset S).card =
        (s.choose 2 - (s - 1)) + s * (Fintype.card V - s) := by
    rw [Finset.card_union_of_disjoint hdisj_false, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (treeEdgeFinsetIn_subset_internal S T),
      card_internalPairFinset, hcard_tree, card_boundaryPairFinset, hs]
  rw [hpre, bernoulliHomMeasure_real_cylinder p hdisj, hcard_tree, hcard_false, pow_add, mul_assoc]

/-- Any two labeled trees `T₁, T₂` on the same vertex subset `S` have equal probability of
occurring as an isolated tree component in $G(N, p)$, so tree components of size `s` are
sampled uniformly from the $s^{s - 2}$ labeled trees on `S` (Section II). -/
theorem erdosRenyiMeasure_isolatedTree_equiprobable {V : Type*} [Fintype V]
    (p : unitInterval) (S : Finset V) {T₁ T₂ : SimpleGraph S}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) :
    (ProbabilityTheory.erdosRenyiMeasure V p).real
        {G : SimpleGraph V | isIsolatedTreeComponentOn G S T₁} =
      (ProbabilityTheory.erdosRenyiMeasure V p).real
        {G : SimpleGraph V | isIsolatedTreeComponentOn G S T₂} := by
  rw [erdosRenyiMeasure_real_isIsolatedTreeComponentOn p rfl hT₁,
    erdosRenyiMeasure_real_isIsolatedTreeComponentOn p rfl hT₂]

/-! ### 4. Section IV Resistance Distance on Trees -/

private noncomputable def treeFirstStep {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : V :=
  (hT.uniquePath u v).getVert 1

private lemma adj_treeFirstStep {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) : T.Adj u (treeFirstStep hT u v) :=
  (hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne huv)

private lemma uniquePath_cons_treeFirstStep {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    Walk.cons (adj_treeFirstStep hT huv) (hT.uniquePath (treeFirstStep hT u v) v) =
      hT.uniquePath u v := by
  have hnil : ¬ (hT.uniquePath u v).Nil := Walk.not_nil_of_ne huv
  have htail : (hT.uniquePath u v).tail = hT.uniquePath (treeFirstStep hT u v) v :=
    hT.uniquePath_eq_of_isPath (hT.uniquePath_isPath u v).tail
  exact (congrArg (Walk.cons (adj_treeFirstStep hT huv)) htail.symm).trans
    (Walk.cons_tail_eq (hT.uniquePath u v) hnil)

private lemma dist_treeFirstStep_add_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    T.dist (treeFirstStep hT u v) v + 1 = T.dist u v := by
  rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_length_eq_dist u v,
    ← uniquePath_cons_treeFirstStep hT huv, Walk.length_cons]

private lemma dist_sub_dist_of_adj_firstStep {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x a : V} (hxa : x ≠ a) :
    (T.dist x a : ℝ) - (T.dist (treeFirstStep hT x a) a : ℝ) = 1 := by
  have hreal : (T.dist (treeFirstStep hT x a) a : ℝ) + 1 = (T.dist x a : ℝ) := by
    exact_mod_cast dist_treeFirstStep_add_one hT hxa
  linarith

private lemma dist_sub_dist_of_adj_other {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hadj : T.Adj x y) (a : V) (hother : ¬ (x ≠ a ∧ y = treeFirstStep hT x a)) :
    (T.dist x a : ℝ) - (T.dist y a : ℝ) = -1 := by
  by_cases hxa : x = a
  · subst hxa
    have hxy_ne : x ≠ y := hadj.ne
    have hpath : (Walk.cons hadj.symm Walk.nil : T.Walk y x).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [hxy_ne.symm]⟩
    have hdist_yx : T.dist y x = 1 := by
      rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hpath]
      simp
    simp [hdist_yx]
  · have hy : y ≠ treeFirstStep hT x a := fun heq ↦ hother ⟨hxa, heq⟩
    have hnot_mem : y ∉ (hT.uniquePath x a).support := by
      intro hmem
      rw [← uniquePath_cons_treeFirstStep hT hxa, Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hadj.ne rfl
      · have happ := congrArg Walk.length (hT.uniquePath_append_of_mem_support hmem')
        rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
          hT.uniquePath_length_eq_dist] at happ
        have htri : T.dist x a ≤ T.dist y a + 1 := by
          have hle := SimpleGraph.dist_le (Walk.cons hadj (hT.uniquePath y a))
          simpa [Walk.length_cons, hT.uniquePath_length_eq_dist, add_comm] using hle
        have hstep := dist_treeFirstStep_add_one hT hxa
        have hdist0 : T.dist (treeFirstStep hT x a) y = 0 := by omega
        have heq_y : treeFirstStep hT x a = y := by
          rw [← hT.uniquePath_length_eq_dist] at hdist0
          exact Walk.eq_of_length_eq_zero hdist0
        exact hy heq_y.symm
    have hcons_path : (Walk.cons hadj.symm (hT.uniquePath x a)).IsPath :=
      (Walk.cons_isPath_iff hadj.symm (hT.uniquePath x a)).mpr
        ⟨hT.uniquePath_isPath x a, hnot_mem⟩
    have hdist_ya : T.dist y a = T.dist x a + 1 := by
      rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hcons_path,
        Walk.length_cons, hT.uniquePath_length_eq_dist]
    have hreal : (T.dist y a : ℝ) = (T.dist x a : ℝ) + 1 := by exact_mod_cast hdist_ya
    linarith

private lemma sum_dist_sub_dist_neighborFinset_self {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (x : V) :
    ∑ y ∈ T.neighborFinset x, ((T.dist x x : ℝ) - (T.dist y x : ℝ)) = -(T.degree x : ℝ) := by
  have hterm :
      ∑ y ∈ T.neighborFinset x, ((T.dist x x : ℝ) - (T.dist y x : ℝ)) =
        ∑ _y ∈ T.neighborFinset x, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact dist_sub_dist_of_adj_other hT hy x (fun h ↦ h.1 rfl)
  rw [hterm, Finset.sum_const, T.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

private lemma sum_dist_sub_dist_neighborFinset_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x a : V} (hxa : x ≠ a) :
    ∑ y ∈ T.neighborFinset x, ((T.dist x a : ℝ) - (T.dist y a : ℝ)) = 2 - (T.degree x : ℝ) := by
  classical
  let w := treeFirstStep hT x a
  have hw_mem : w ∈ T.neighborFinset x := by
    rw [SimpleGraph.mem_neighborFinset]
    exact adj_treeFirstStep hT hxa
  rw [← Finset.add_sum_erase _ _ hw_mem]
  have hw_term : (T.dist x a : ℝ) - (T.dist w a : ℝ) = 1 :=
    dist_sub_dist_of_adj_firstStep hT hxa
  have herase_term :
      ∑ y ∈ (T.neighborFinset x).erase w, ((T.dist x a : ℝ) - (T.dist y a : ℝ)) =
        ∑ _y ∈ (T.neighborFinset x).erase w, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : y ≠ w := (Finset.mem_erase.mp hy).1
    have hadj : T.Adj x y := by
      rw [← SimpleGraph.mem_neighborFinset]
      exact Finset.mem_of_mem_erase hy
    exact dist_sub_dist_of_adj_other hT hadj a (fun h ↦ hy_ne h.2)
  have hdeg_pos : 1 ≤ T.degree x := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, hw_mem⟩
  have herase_card : (((T.neighborFinset x).erase w).card : ℝ) = (T.degree x : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hw_mem, T.card_neighborFinset_eq_degree,
      Nat.cast_sub hdeg_pos, Nat.cast_one]
  rw [hw_term, herase_term, Finset.sum_const, nsmul_eq_mul, herase_card]
  ring

private lemma tree_netCurrent_potential_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {R : ℝ} (hR : 0 < R) (u v x : V) :
    (T.resistorNetwork R).netCurrent
        (fun z ↦ R * ((T.dist z v : ℝ) - (T.dist z u : ℝ) + (T.dist u v : ℝ)) / 2) x =
      (1 / 2 : ℝ) *
        ((∑ y ∈ T.neighborFinset x, ((T.dist x v : ℝ) - (T.dist y v : ℝ))) -
          (∑ y ∈ T.neighborFinset x, ((T.dist x u : ℝ) - (T.dist y u : ℝ)))) := by
  let pot : V → ℝ :=
    fun z ↦ R * ((T.dist z v : ℝ) - (T.dist z u : ℝ) + (T.dist u v : ℝ)) / 2
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  have hsum_filter :
      (∑ y : V, (T.resistorNetwork R).conductance x y * (pot x - pot y)) =
        ∑ y ∈ T.neighborFinset x, R⁻¹ * (pot x - pot y) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T.neighborFinset x))]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [SimpleGraph.resistorNetwork_conductance_of_adj hR hy]
    · intro y _ hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [SimpleGraph.resistorNetwork_conductance_of_not_adj R hy, zero_mul]
  have hdiff :
      ∀ y : V, R⁻¹ * (pot x - pot y) =
        (1 / 2 : ℝ) * (((T.dist x v : ℝ) - (T.dist y v : ℝ)) -
          ((T.dist x u : ℝ) - (T.dist y u : ℝ))) := by
    intro y
    have hR_ne : R ≠ 0 := hR.ne'
    dsimp [pot]
    field_simp [hR_ne]
    ring
  rw [hsum_filter]
  simp_rw [hdiff]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- On a finite tree `T` with edge resistance `R > 0`, the effective resistance between `u` and
`v` equals `R * T.dist u v` (Section IV). -/
theorem isTree_effectiveResistance_eq_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {R : ℝ} (hR : 0 < R) (u v : V) :
    T.effectiveResistance R u v = R * (T.dist u v : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.effectiveResistance_def,
      ElectricalNetwork.ResistorNetwork.effectiveResistance_self, SimpleGraph.dist_self,
      Nat.cast_zero, mul_zero]
  · let pot : V → ℝ :=
      fun z ↦ R * ((T.dist z v : ℝ) - (T.dist z u : ℝ) + (T.dist u v : ℝ)) / 2
    have hunit : (T.resistorNetwork R).IsUnitPotential u v pot := by
      rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ huv]
      refine ⟨?_, ?_, ?_⟩
      · rw [tree_netCurrent_potential_eq hR u v u,
          sum_dist_sub_dist_neighborFinset_ne hT huv,
          sum_dist_sub_dist_neighborFinset_self hT u]
        ring
      · rw [tree_netCurrent_potential_eq hR u v v,
          sum_dist_sub_dist_neighborFinset_self hT v,
          sum_dist_sub_dist_neighborFinset_ne hT (Ne.symm huv)]
        ring
      · intro x hxu hxv
        rw [tree_netCurrent_potential_eq hR u v x,
          sum_dist_sub_dist_neighborFinset_ne hT hxv,
          sum_dist_sub_dist_neighborFinset_ne hT hxu]
        ring
    rw [SimpleGraph.effectiveResistance_def,
      ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hunit]
    dsimp [pot]
    rw [SimpleGraph.dist_self, SimpleGraph.dist_self, T.dist_comm, Nat.cast_zero]
    ring

/-- On a finite tree `T` with unit edge resistance `R = 1`, the effective resistance between `u`
and `v` equals the shortest-path distance `T.dist u v` (Section IV). -/
theorem isTree_effectiveResistance_one_eq_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) :
    T.effectiveResistance 1 u v = (T.dist u v : ℝ) := by
  simpa using isTree_effectiveResistance_eq_dist hT zero_lt_one u v

/-- On uniform random labeled trees of size `s`, the distribution of unit-edge effective
resistance between distinct vertices `u ≠ v` coincides with `treeDSPL s ℓ` (Section IV). -/
theorem uniform_labeled_tree_effectiveResistance_dist {V : Type*} [Fintype V] {s : ℕ}
    (hs : Fintype.card V = s) {u v : V} (huv : u ≠ v) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓs : ℓ ≤ s - 1) :
    (Nat.card {T : SimpleGraph V // T.IsTree ∧ T.effectiveResistance 1 u v = (ℓ : ℝ)} : ℝ) /
      (Nat.card {T : SimpleGraph V // T.IsTree} : ℝ) = treeDSPL s ℓ := by
  have heq :
      {T : SimpleGraph V // T.IsTree ∧ T.effectiveResistance 1 u v = (ℓ : ℝ)} =
        {T : SimpleGraph V // T.IsTree ∧ T.dist u v = ℓ} := by
    congr 1
    ext T
    refine and_congr_right fun hT ↦ ?_
    rw [isTree_effectiveResistance_one_eq_dist hT, Nat.cast_inj]
  rw [heq]
  exact treeDSPL_eq_uniform_labeled_tree_prob hs huv hℓ1 hℓs

/-! ### 5. Figure 2 Small-$s$ Labeled Tree Topology Partitions ($s = 1, \dots, 7$) -/

/-- Exact labeled-tree counts per unlabeled tree topology for $s = 1, \dots, 7$, summing to
Cayley's formula $T_s = s^{s - 2}$ in each row (Figure 2). -/
theorem cayley_small_size_topology_partitions :
    1 = 1 ^ 0 ∧
    1 = 2 ^ 0 ∧
    3 = 3 ^ 1 ∧
    12 + 4 = 4 ^ 2 ∧
    60 + 60 + 5 = 5 ^ 3 ∧
    360 + 360 + 360 + 90 + 120 + 6 = 6 ^ 4 ∧
    2520 + 2520 + 5040 + 840 + 630 + 2520 + 840 + 1260 + 420 + 210 + 7 = 7 ^ 5 := by
  decide

private def isBoundedConnectedFin4 (G : SimpleGraph (Fin 4)) : Prop :=
  ∀ u v : Fin 4,
    u = v ∨ G.Adj u v ∨ (∃ a : Fin 4, G.Adj u a ∧ G.Adj a v) ∨
      (∃ a b : Fin 4, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)

private instance instDecidableIsBoundedConnectedFin4 (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] : Decidable (isBoundedConnectedFin4 G) :=
  inferInstanceAs (Decidable (∀ u v : Fin 4,
    u = v ∨ G.Adj u v ∨ (∃ a : Fin 4, G.Adj u a ∧ G.Adj a v) ∨
      (∃ a b : Fin 4, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)))

private lemma connected_fin4_iff (G : SimpleGraph (Fin 4)) :
    G.Connected ↔ isBoundedConnectedFin4 G := by
  constructor
  · intro hG u v
    obtain ⟨p, hp⟩ := (hG u v).some.toPath
    have hlen_le : p.length ≤ 3 := by
      have hnodup : p.support.Nodup := hp.support_nodup
      have hcard : p.support.length ≤ Fintype.card (Fin 4) := hnodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hcard
      omega
    match p with
    | .nil => exact Or.inl rfl
    | .cons h₁ .nil => exact Or.inr (Or.inl h₁)
    | .cons h₁ (.cons h₂ .nil) => exact Or.inr (Or.inr (Or.inl ⟨_, h₁, h₂⟩))
    | .cons h₁ (.cons h₂ (.cons h₃ .nil)) =>
        exact Or.inr (Or.inr (Or.inr ⟨_, _, h₁, h₂, h₃⟩))
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
        simp [Walk.length_cons] at hlen_le
        omega
  · intro hG
    refine ⟨fun u v ↦ ?_⟩
    rcases hG u v with rfl | h₁ | ⟨a, h₁, h₂⟩ | ⟨a, b, h₁, h₂, h₃⟩
    · exact Reachable.refl u
    · exact h₁.reachable
    · exact h₁.reachable.trans h₂.reachable
    · exact h₁.reachable.trans (h₂.reachable.trans h₃.reachable)

private lemma isTree_fin4_iff (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    G.IsTree ↔ isBoundedConnectedFin4 G ∧ G.edgeFinset.card = 3 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, connected_fin4_iff, Nat.card_fin,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  refine and_congr_right fun _ ↦ ?_
  have hsub : @Fintype.card G.edgeSet _ = @Fintype.card G.edgeSet _ := by
    congr 1
  omega

private def decodeFin64Adj (k : Fin 64) (u v : Fin 4) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 => k.1.testBit 0
  | 0, 2 | 2, 0 => k.1.testBit 1
  | 0, 3 | 3, 0 => k.1.testBit 2
  | 1, 2 | 2, 1 => k.1.testBit 3
  | 1, 3 | 3, 1 => k.1.testBit 4
  | 2, 3 | 3, 2 => k.1.testBit 5
  | _, _ => false

private def decodeFin64Graph (k : Fin 64) : SimpleGraph (Fin 4) where
  Adj u v := decodeFin64Adj k u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [decodeFin64Adj]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> simp [decodeFin64Adj]⟩

private instance instDecidableRelDecodeFin64Graph (k : Fin 64) :
    DecidableRel (decodeFin64Graph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (decodeFin64Adj k u v = true))

private def encodeFin64Graph (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Fin 64 :=
  ⟨(if G.Adj 0 1 then 1 else 0) +
   (if G.Adj 0 2 then 2 else 0) +
   (if G.Adj 0 3 then 4 else 0) +
   (if G.Adj 1 2 then 8 else 0) +
   (if G.Adj 1 3 then 16 else 0) +
   (if G.Adj 2 3 then 32 else 0), by split_ifs <;> omega⟩

private lemma encodeFin64Graph_decodeFin64Graph (k : Fin 64) :
    encodeFin64Graph (decodeFin64Graph k) = k := by
  revert k
  decide

private lemma testBit_six_sum (b0 b1 b2 b3 b4 b5 : Bool) :
    let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧ n.testBit 2 = b2 ∧
    n.testBit 3 = b3 ∧ n.testBit 4 = b4 ∧ n.testBit 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma decodeFin64Graph_encodeFin64Graph (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    decodeFin64Graph (encodeFin64Graph G) = G := by
  have hbits := testBit_six_sum (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
    (decide (G.Adj 0 3)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  rcases hbits with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
  have henc0 : (encodeFin64Graph G).1.testBit 0 = decide (G.Adj 0 1) := by
    simpa [encodeFin64Graph] using hb0
  have henc1 : (encodeFin64Graph G).1.testBit 1 = decide (G.Adj 0 2) := by
    simpa [encodeFin64Graph] using hb1
  have henc2 : (encodeFin64Graph G).1.testBit 2 = decide (G.Adj 0 3) := by
    simpa [encodeFin64Graph] using hb2
  have henc3 : (encodeFin64Graph G).1.testBit 3 = decide (G.Adj 1 2) := by
    simpa [encodeFin64Graph] using hb3
  have henc4 : (encodeFin64Graph G).1.testBit 4 = decide (G.Adj 1 3) := by
    simpa [encodeFin64Graph] using hb4
  have henc5 : (encodeFin64Graph G).1.testBit 5 = decide (G.Adj 2 3) := by
    simpa [encodeFin64Graph] using hb5
  ext u v
  fin_cases u <;> fin_cases v
  · simp [decodeFin64Graph, decodeFin64Adj]
  · change ((encodeFin64Graph G).1.testBit 0 = true) ↔ G.Adj 0 1
    rw [henc0, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 1 = true) ↔ G.Adj 0 2
    rw [henc1, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 2 = true) ↔ G.Adj 0 3
    rw [henc2, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 0 = true) ↔ G.Adj 1 0
    rw [henc0, decide_eq_true_eq, G.adj_comm]
  · simp [decodeFin64Graph, decodeFin64Adj]
  · change ((encodeFin64Graph G).1.testBit 3 = true) ↔ G.Adj 1 2
    rw [henc3, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 4 = true) ↔ G.Adj 1 3
    rw [henc4, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 1 = true) ↔ G.Adj 2 0
    rw [henc1, decide_eq_true_eq, G.adj_comm]
  · change ((encodeFin64Graph G).1.testBit 3 = true) ↔ G.Adj 2 1
    rw [henc3, decide_eq_true_eq, G.adj_comm]
  · simp [decodeFin64Graph, decodeFin64Adj]
  · change ((encodeFin64Graph G).1.testBit 5 = true) ↔ G.Adj 2 3
    rw [henc5, decide_eq_true_eq]
  · change ((encodeFin64Graph G).1.testBit 2 = true) ↔ G.Adj 3 0
    rw [henc2, decide_eq_true_eq, G.adj_comm]
  · change ((encodeFin64Graph G).1.testBit 4 = true) ↔ G.Adj 3 1
    rw [henc4, decide_eq_true_eq, G.adj_comm]
  · change ((encodeFin64Graph G).1.testBit 5 = true) ↔ G.Adj 3 2
    rw [henc5, decide_eq_true_eq, G.adj_comm]
  · simp [decodeFin64Graph, decodeFin64Adj]

private def bitCount64 (k : Fin 64) : ℕ :=
  (if k.1.testBit 0 then 1 else 0) +
  (if k.1.testBit 1 then 1 else 0) +
  (if k.1.testBit 2 then 1 else 0) +
  (if k.1.testBit 3 then 1 else 0) +
  (if k.1.testBit 4 then 1 else 0) +
  (if k.1.testBit 5 then 1 else 0)

private def deg64 (k : Fin 64) (u : Fin 4) : ℕ :=
  (if decodeFin64Adj k u 0 then 1 else 0) +
  (if decodeFin64Adj k u 1 then 1 else 0) +
  (if decodeFin64Adj k u 2 then 1 else 0) +
  (if decodeFin64Adj k u 3 then 1 else 0)

private def maxDeg64 (k : Fin 64) : ℕ :=
  max (max (deg64 k 0) (deg64 k 1)) (max (deg64 k 2) (deg64 k 3))

private lemma degree_decodeFin64Graph (k : Fin 64) (u : Fin 4) :
    (decodeFin64Graph k).degree u = deg64 k u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  revert k
  fin_cases u <;> decide

private lemma edgeCard_decodeFin64Graph (k : Fin 64) :
    (decodeFin64Graph k).edgeFinset.card = bitCount64 k := by
  have hshake := (decodeFin64Graph k).sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_four] at hshake
  simp only [degree_decodeFin64Graph] at hshake
  have hsum : deg64 k 0 + deg64 k 1 + deg64 k 2 + deg64 k 3 = 2 * bitCount64 k := by
    revert k
    decide
  omega

private lemma maxDegree_decodeFin64Graph (k : Fin 64) :
    (decodeFin64Graph k).maxDegree = maxDeg64 k := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (maxDeg64 k) fun u ↦ ?_
    fin_cases u <;>
      simp only [degree_decodeFin64Graph, maxDeg64, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      omega
  · have h0 := (decodeFin64Graph k).degree_le_maxDegree 0
    have h1 := (decodeFin64Graph k).degree_le_maxDegree 1
    have h2 := (decodeFin64Graph k).degree_le_maxDegree 2
    have h3 := (decodeFin64Graph k).degree_le_maxDegree 3
    simp only [degree_decodeFin64Graph, maxDeg64] at h0 h1 h2 h3 ⊢
    omega

private def step2Bool64 (k : Fin 64) (u v : Fin 4) : Bool :=
  (decodeFin64Adj k u 0 && decodeFin64Adj k 0 v) ||
  (decodeFin64Adj k u 1 && decodeFin64Adj k 1 v) ||
  (decodeFin64Adj k u 2 && decodeFin64Adj k 2 v) ||
  (decodeFin64Adj k u 3 && decodeFin64Adj k 3 v)

private def reach3Bool64 (k : Fin 64) (u v : Fin 4) : Bool :=
  (u == v) || decodeFin64Adj k u v || step2Bool64 k u v ||
  ((decodeFin64Adj k u 0 && step2Bool64 k 0 v) ||
   (decodeFin64Adj k u 1 && step2Bool64 k 1 v) ||
   (decodeFin64Adj k u 2 && step2Bool64 k 2 v) ||
   (decodeFin64Adj k u 3 && step2Bool64 k 3 v))

private def isConn64 (k : Fin 64) : Bool :=
  reach3Bool64 k 0 1 && reach3Bool64 k 0 2 && reach3Bool64 k 0 3

private lemma isBoundedConnectedFin4_decodeFin64Graph_iff (k : Fin 64) :
    isBoundedConnectedFin4 (decodeFin64Graph k) ↔ isConn64 k = true := by
  revert k
  decide

private lemma edgeCard_and_maxDegree_congr {G₁ G₂ : SimpleGraph (Fin 4)}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card ∧ G₁.maxDegree = G₂.maxDegree := by
  subst h
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  exact ⟨rfl, rfl⟩

private lemma isTree_decodeFin64Graph (k : Fin 64) (hbnd : isConn64 k = true)
    (hbit : bitCount64 k = 3) : (decodeFin64Graph k).IsTree :=
  (isTree_fin4_iff (decodeFin64Graph k)).mpr
    ⟨(isBoundedConnectedFin4_decodeFin64Graph_iff k).mpr hbnd,
      (edgeCard_decodeFin64Graph k).trans hbit⟩

private lemma maxDegree_decodeFin64Graph_inst (k : Fin 64)
    (inst : DecidableRel (decodeFin64Graph k).Adj) :
    @SimpleGraph.maxDegree (Fin 4) (decodeFin64Graph k) _ inst = maxDeg64 k := by
  have hd : inst = instDecidableRelDecodeFin64Graph k := Subsingleton.elim _ _
  subst hd
  exact maxDegree_decodeFin64Graph k

private noncomputable def fin64TreeSubtypeEquiv (d : ℕ) :
    {k : Fin 64 // isConn64 k = true ∧ bitCount64 k = 3 ∧ maxDeg64 k = d} ≃
      {T : SimpleGraph (Fin 4) // T.IsTree ∧ ∀ [DecidableRel T.Adj], T.maxDegree = d} where
  toFun k :=
    ⟨decodeFin64Graph k.1, isTree_decodeFin64Graph k.1 k.2.1 k.2.2.1, fun {inst} ↦
      (maxDegree_decodeFin64Graph_inst k.1 inst).trans k.2.2.2⟩
  invFun T := by
    classical
    have htree := (isTree_fin4_iff T.1).mp T.2.1
    have hmax : T.1.maxDegree = d := T.2.2
    have heqG := decodeFin64Graph_encodeFin64Graph T.1
    have hcongr := edgeCard_and_maxDegree_congr heqG
    have hconn : (decodeFin64Graph (encodeFin64Graph T.1)).Connected := by
      rw [heqG]
      exact T.2.1.connected
    refine ⟨encodeFin64Graph T.1,
      (isBoundedConnectedFin4_decodeFin64Graph_iff _).mp ((connected_fin4_iff _).mp hconn),
      ?_, ?_⟩
    · rw [← edgeCard_decodeFin64Graph]
      exact hcongr.1.trans htree.2
    · rw [← maxDegree_decodeFin64Graph]
      exact hcongr.2.trans hmax
  left_inv k := by
    ext
    dsimp only
    exact congrArg Fin.val (by convert encodeFin64Graph_decodeFin64Graph k.1)
  right_inv T := by
    classical
    ext1
    dsimp only
    exact decodeFin64Graph_encodeFin64Graph T.1

/-- Explicit classification of the `16` labeled trees on `4` vertices into the `4` labeled stars
($K_{1,3}$, maximum degree `3`) and the `12` labeled paths ($P_4$, maximum degree `2`)
(Figure 2, row `s = 4`). -/
theorem fin_four_tree_topology_partition :
    Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ ∀ [DecidableRel T.Adj], T.maxDegree = 3} =
      4 ∧
    Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ ∀ [DecidableRel T.Adj], T.maxDegree = 2} =
      12 ∧
    Nat.card {T : SimpleGraph (Fin 4) // T.IsTree} = 16 := by
  have hcount : ∀ d : ℕ,
      Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ ∀ [DecidableRel T.Adj], T.maxDegree = d} =
        ((Finset.univ : Finset (Fin 64)).filter fun k ↦
          isConn64 k = true ∧ bitCount64 k = 3 ∧ maxDeg64 k = d).card := by
    intro d
    rw [← Nat.card_congr (fin64TreeSubtypeEquiv d), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htot : Nat.card {T : SimpleGraph (Fin 4) // T.IsTree} = 16 := by
    rw [SimpleGraph.natCard_isTree (Fin 4), Nat.card_fin]
    decide
  rw [hcount 3, hcount 2, htot]
  refine ⟨?_, ?_, rfl⟩ <;> decide

end Papers.arxiv_2310_01591
