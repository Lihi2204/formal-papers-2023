module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2308_08604.PathAndCycle

/-!
# $v$-Number of $1$-Clique Sums and Non-Additivity Examples

Combinatorial and algebraic $v$-number definitions, structural helpers, and non-additivity examples
for $1$-clique sums of simple graphs from Section 3 of Biswas and Mandal (`arXiv:2308.08604v1`):

- the $1$-clique sum construction `oneCliqueSum G₁ G₂ v₁ v₂` identifying `v₁` and `v₂` at
  `Sum.inl v₁`, together with adjacency simp lemmas and commutativity isomorphism
  `oneCliqueSumCommIso`;
- structural helper lemmas for `graphVSet`, `graphVNumber`, vertex subsets of $1$-clique sums,
  and cyclic shifts of `SimpleGraph.cycleGraph n`;
- failure of additivity in both directions for $1$-clique sums via `example34Graph₁`,
  `example34Graph₂` ($v(G_1) = 1, v(G_2) = 1, v(G_1 \cup_{\{x_1\}} G_2) = 3$) and two $P_3$ paths
  glued at an endpoint ($v(P_3) = 1, v(P_3 \cup_{\{x_3\}} P_3) = 1$).

## Main declarations

- `oneCliqueSum`, `oneCliqueSumCommIso`: $1$-clique sum of two simple graphs along distinguished
  vertices.
- `example34Graph₁`, `example34Graph₂`, `vNumber_example34Graph₁`, `vNumber_example34Graph₂`,
  `vNumber_oneCliqueSum_example34`, `vNumber_oneCliqueSum_example34_edgeIdeal`: concrete example
  of strict super-additivity under $1$-clique sums.
- `vNumber_pathGraph_three`, `vNumber_oneCliqueSum_example35`,
  `vNumber_oneCliqueSum_example35_edgeIdeal`: concrete example of strict sub-additivity under
  $1$-clique sums.

## Source correspondence

- `main.tex` Example 3.5:
  `example34Graph₁`, `example34Graph₂`, `vNumber_example34Graph₁`, `vNumber_example34Graph₂`,
  `vNumber_oneCliqueSum_example34`, `vNumber_oneCliqueSum_example34_edgeIdeal`.
- `main.tex` Example 3.6:
  `vNumber_pathGraph_three`, `vNumber_oneCliqueSum_example35`,
  `vNumber_oneCliqueSum_example35_edgeIdeal`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2308_08604

/-! ### 1. One-clique sums of simple graphs -/

section OneCliqueSum

variable {V₁ V₂ : Type*}

/-- The $1$-clique sum `oneCliqueSum G₁ G₂ v₁ v₂` of two simple graphs `G₁` and `G₂` along
distinguished vertices `v₁ : V₁` and `v₂ : V₂`, constructed on `V₁ ⊕ {w : V₂ // w ≠ v₂}` by
identifying `v₂` with `Sum.inl v₁`. -/
def oneCliqueSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ v₂}) where
  Adj
    | .inl u, .inl u' => G₁.Adj u u'
    | .inr w, .inr w' => G₂.Adj w.1 w'.1
    | .inl u, .inr w => u = v₁ ∧ G₂.Adj v₂ w.1
    | .inr w, .inl u => u = v₁ ∧ G₂.Adj w.1 v₂
  symm.symm
    | .inl _, .inl _ => G₁.adj_symm
    | .inr _, .inr _ => G₂.adj_symm
    | .inl _, .inr _ => fun ⟨hu, h⟩ ↦ ⟨hu, h.symm⟩
    | .inr _, .inl _ => fun ⟨hu, h⟩ ↦ ⟨hu, h.symm⟩
  loopless.irrefl
    | .inl u => G₁.loopless.irrefl u
    | .inr w => G₂.loopless.irrefl w.1

/-- Adjacency characterization in `oneCliqueSum` between two left-summand vertices. -/
@[simp]
theorem oneCliqueSum_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (u u' : V₁) :
    (oneCliqueSum G₁ G₂ v₁ v₂).Adj (Sum.inl u) (Sum.inl u') ↔ G₁.Adj u u' :=
  Iff.rfl

/-- Adjacency characterization in `oneCliqueSum` between two right-summand vertices. -/
@[simp]
theorem oneCliqueSum_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (w w' : {w : V₂ // w ≠ v₂}) :
    (oneCliqueSum G₁ G₂ v₁ v₂).Adj (Sum.inr w) (Sum.inr w') ↔ G₂.Adj w.1 w'.1 :=
  Iff.rfl

/-- Adjacency characterization in `oneCliqueSum` from a left vertex to a right vertex. -/
@[simp]
theorem oneCliqueSum_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (u : V₁) (w : {w : V₂ // w ≠ v₂}) :
    (oneCliqueSum G₁ G₂ v₁ v₂).Adj (Sum.inl u) (Sum.inr w) ↔ u = v₁ ∧ G₂.Adj v₂ w.1 :=
  Iff.rfl

/-- Adjacency characterization in `oneCliqueSum` from a right vertex to a left vertex. -/
@[simp]
theorem oneCliqueSum_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (w : {w : V₂ // w ≠ v₂}) (u : V₁) :
    (oneCliqueSum G₁ G₂ v₁ v₂).Adj (Sum.inr w) (Sum.inl u) ↔ u = v₁ ∧ G₂.Adj w.1 v₂ :=
  Iff.rfl

/-- Decidability of adjacency in `oneCliqueSum G₁ G₂ v₁ v₂` from decidability of equality on `V₁`
and adjacency on `G₁` and `G₂`. -/
instance instDecidableRelOneCliqueSumAdj [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (oneCliqueSum G₁ G₂ v₁ v₂).Adj
  | .inl u, .inl u' => ‹DecidableRel G₁.Adj› u u'
  | .inr w, .inr w' => ‹DecidableRel G₂.Adj› w.1 w'.1
  | .inl _, .inr _ => instDecidableAnd
  | .inr _, .inl _ => instDecidableAnd

/-- Canonical symmetry isomorphism `oneCliqueSum G₁ G₂ v₁ v₂ ≃g oneCliqueSum G₂ G₁ v₂ v₁`
exchanging the two summands while identifying `Sum.inl v₁` with `Sum.inl v₂`. -/
def oneCliqueSumCommIso [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    oneCliqueSum G₁ G₂ v₁ v₂ ≃g oneCliqueSum G₂ G₁ v₂ v₁ where
  toFun
    | .inl u => if h : u = v₁ then Sum.inl v₂ else Sum.inr ⟨u, h⟩
    | .inr w => Sum.inl w.1
  invFun
    | .inl w => if h : w = v₂ then Sum.inl v₁ else Sum.inr ⟨w, h⟩
    | .inr u => Sum.inl u.1
  left_inv x := by
    cases x with
    | inl u =>
      by_cases hu : u = v₁
      · subst hu; simp
      · simp [hu]
    | inr w => simp [w.2]
  right_inv y := by
    cases y with
    | inl w =>
      by_cases hw : w = v₂
      · subst hw; simp
      · simp [hw]
    | inr u => simp [u.2]
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl u' =>
        by_cases hu : u = v₁ <;> by_cases hu' : u' = v₁
        · subst hu hu'; simp
        · subst hu; simp [hu']
        · subst hu'; simp [hu]
        · simp [hu, hu']
      | inr w' =>
        by_cases hu : u = v₁
        · subst hu; simp
        · simp [hu, w'.2]
    | inr w =>
      cases y with
      | inl u' =>
        by_cases hu' : u' = v₁
        · subst hu'; simp
        · simp [hu', w.2]
      | inr w' => simp

end OneCliqueSum

/-! ### 2. Structural helpers for `graphVNumber` and `oneCliqueSum` -/

section GraphOperationsHelpers

variable {V W V₁ V₂ : Type*}

/-- If `A` is an independent set whose open neighborhood `openNeighborSet G A` is a vertex cover
of `G`, then `openNeighborSet G A` is automatically a minimal vertex cover of `G`. -/
theorem isMinimalVertexCover_openNeighborSet_of_isIndepSet {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) (hcov : G.IsVertexCover (openNeighborSet G A)) :
    G.IsMinimalVertexCover (openNeighborSet G A) := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨hcov, fun D hD hDC x hxN ↦ ?_⟩
  rw [openNeighborSet_def, Set.mem_ofPred_eq] at hxN
  obtain ⟨a, haA, hadj⟩ := hxN
  rcases hD hadj with hxD | haD
  · exact hxD
  · exfalso
    have haN : a ∈ openNeighborSet G A := hDC haD
    rw [openNeighborSet_def, Set.mem_ofPred_eq] at haN
    obtain ⟨b, hbA, hadj2⟩ := haN
    exact hA haA hbA (G.ne_of_adj hadj2) hadj2

/-- Any independent set `A` whose open neighborhood is a vertex cover belongs to `graphVSet G`. -/
theorem mem_graphVSet_of_isIndepSet_of_isVertexCover {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) (hcov : G.IsVertexCover (openNeighborSet G A)) :
    A ∈ graphVSet G := by
  rw [graphVSet_def]
  exact ⟨hA, isMinimalVertexCover_openNeighborSet_of_isIndepSet hA hcov⟩

/-- Graph isomorphisms preserve membership in `graphVSet`. -/
theorem image_mem_graphVSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A : Set V} (hA : A ∈ graphVSet G) :
    e '' A ∈ graphVSet H := by
  rw [graphVSet_def] at hA
  have hind : H.IsIndepSet (e '' A) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact hA.1 hu hv (fun huv ↦ hne (congrArg e huv)) (e.map_rel_iff.mp hadj)
  have hN : openNeighborSet H (e '' A) = e '' openNeighborSet G A := by
    ext y
    simp only [openNeighborSet_def, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, haA, rfl⟩, hadj⟩
      refine ⟨e.symm y, ⟨a, haA, ?_⟩, e.apply_symm_apply y⟩
      rw [← e.map_rel_iff, e.apply_symm_apply]; exact hadj
    · rintro ⟨x, ⟨a, haA, hadj⟩, rfl⟩
      exact ⟨e a, ⟨a, haA, rfl⟩, e.map_rel_iff.mpr hadj⟩
  have hcov : H.IsVertexCover (openNeighborSet H (e '' A)) := by
    rw [hN]; exact (SimpleGraph.isVertexCover_image_iso e).mpr hA.2.isVertexCover
  exact mem_graphVSet_of_isIndepSet_of_isVertexCover hind hcov

/-- The combinatorial $v$-number of `G` is at most the cardinality of any member of
`graphVSet G`. -/
theorem graphVNumber_le_ncard_of_mem {G : SimpleGraph V} {A : Set V}
    (hA : A ∈ graphVSet G) :
    graphVNumber G ≤ A.ncard := by
  rw [graphVNumber_def]
  exact Nat.sInf_le ⟨A, hA, rfl⟩

/-- A lower bound `k ≤ graphVNumber G` holds whenever every set in `graphVSet G` has cardinality
at least `k`. -/
theorem le_graphVNumber_of_forall [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : ∀ A ∈ graphVSet G, k ≤ A.ncard) :
    k ≤ graphVNumber G := by
  obtain ⟨A, hA, hopt⟩ := exists_optimal_indepSet_of_graphVNumber G
  rw [← hopt]
  exact hk A hA

/-- Isomorphic finite simple graphs have equal combinatorial $v$-numbers. -/
theorem graphVNumber_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    graphVNumber G = graphVNumber H := by
  apply le_antisymm
  · refine le_graphVNumber_of_forall fun B hB ↦ ?_
    rw [← Set.ncard_image_of_injective B e.symm.injective]
    exact graphVNumber_le_ncard_of_mem (image_mem_graphVSet_iso e.symm hB)
  · refine le_graphVNumber_of_forall fun A hA ↦ ?_
    rw [← Set.ncard_image_of_injective A e.injective]
    exact graphVNumber_le_ncard_of_mem (image_mem_graphVSet_iso e hA)

/-- Any finite simple graph with at least one edge has combinatorial $v$-number at least `1`. -/
theorem one_le_graphVNumber_of_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    1 ≤ graphVNumber G := by
  refine le_graphVNumber_of_forall fun A hA ↦ ?_
  by_contra! hlt
  have hemp : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp (by omega)
  rcases hA.2.isVertexCover hadj with ⟨a, haA, _⟩ | ⟨a, haA, _⟩ <;> simp [hemp] at haA

/-- If `I` is an independent set of `G` and inserting a single vertex `v` into
`openNeighborSet G I` yields a vertex cover of `G`, then `graphVNumber G ≤ I.ncard + 1`. -/
theorem graphVNumber_le_ncard_add_one_of_insert_cover {G : SimpleGraph V}
    {I : Set V} {v : V} (hI : G.IsIndepSet I)
    (hcov : G.IsVertexCover (insert v (openNeighborSet G I))) :
    graphVNumber G ≤ I.ncard + 1 := by
  by_cases hv : v ∈ openNeighborSet G I
  · have hcov' : G.IsVertexCover (openNeighborSet G I) := by
      rwa [← Set.insert_eq_of_mem hv]
    exact (graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hI hcov')).trans (Nat.le_add_right _ 1)
  · have hI' : G.IsIndepSet (insert v I) := by
      intro x hx y hy hne hadj
      rcases Set.mem_insert_iff.mp hx with hxv | hxI <;>
        rcases Set.mem_insert_iff.mp hy with hyv | hyI
      · subst hxv hyv; exact hne rfl
      · subst hxv; exact hv ⟨y, hyI, hadj⟩
      · subst hyv; exact hv ⟨x, hxI, hadj.symm⟩
      · exact hI hxI hyI hne hadj
    have hcov' : G.IsVertexCover (openNeighborSet G (insert v I)) := by
      intro x y hadj
      rcases hcov hadj with hx | hy
      · rcases Set.mem_insert_iff.mp hx with hxv | hxN
        · subst hxv; exact Or.inr ⟨x, Set.mem_insert x I, hadj.symm⟩
        · obtain ⟨a, haI, hxa⟩ := hxN
          exact Or.inl ⟨a, Set.mem_insert_of_mem v haI, hxa⟩
      · rcases Set.mem_insert_iff.mp hy with hyv | hyN
        · subst hyv; exact Or.inl ⟨y, Set.mem_insert y I, hadj⟩
        · obtain ⟨a, haI, hya⟩ := hyN
          exact Or.inr ⟨a, Set.mem_insert_of_mem v haI, hya⟩
    exact (graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hI' hcov')).trans
      ((Set.ncard_insert_le v I).trans (by omega))

/-- The left-summand trace of a vertex subset of a $1$-clique sum. -/
def sumLeftPart {v₂ : V₂} (D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})) : Set V₁ :=
  Sum.inl ⁻¹' D

/-- The right-summand subtype trace of a vertex subset of a $1$-clique sum. -/
def sumRightSubPart {v₂ : V₂} (D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})) :
    Set {w : V₂ // w ≠ v₂} :=
  Sum.inr ⁻¹' D

/-- The right-summand ambient trace in `V₂` of a vertex subset of a $1$-clique sum. -/
def sumRightPart {v₂ : V₂} (D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})) : Set V₂ :=
  Subtype.val '' sumRightSubPart D

/-- Cardinality decomposition of a subset `D` of a $1$-clique sum into its left and right traces. -/
theorem ncard_eq_sumLeftPart_add_sumRightPart [Finite V₁] [Finite V₂] {v₂ : V₂}
    (D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})) :
    D.ncard = (sumLeftPart D).ncard + (sumRightPart D).ncard := by
  have hdecomp : D = (Sum.inl '' sumLeftPart D) ∪ (Sum.inr '' sumRightSubPart D) := by
    ext x; cases x <;> simp [sumLeftPart, sumRightSubPart]
  have hdisj : Disjoint (Sum.inl '' sumLeftPart D) (Sum.inr '' sumRightSubPart D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, _, rfl⟩ ⟨w, _, h⟩
    cases h
  conv_lhs => rw [hdecomp]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    sumRightPart, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The left trace of an independent set in `oneCliqueSum G₁ G₂ v₁ v₂` is independent in `G₁`. -/
theorem isIndepSet_sumLeftPart {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} {D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})}
    (hD : (oneCliqueSum G₁ G₂ v₁ v₂).IsIndepSet D) :
    G₁.IsIndepSet (sumLeftPart D) := fun i hi j hj hij hadj ↦
  hD hi hj (fun h ↦ hij (Sum.inl.inj h)) ((oneCliqueSum_adj_inl_inl _ _ v₁ v₂ i j).mpr hadj)

/-- The right trace of an independent set in `oneCliqueSum G₁ G₂ v₁ v₂` is independent in `G₂`. -/
theorem isIndepSet_sumRightPart {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} {D : Set (V₁ ⊕ {w : V₂ // w ≠ v₂})}
    (hD : (oneCliqueSum G₁ G₂ v₁ v₂).IsIndepSet D) :
    G₂.IsIndepSet (sumRightPart D) := by
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne hadj
  exact hD hw hw' (fun h ↦ hne (congrArg Subtype.val (Sum.inr.inj h)))
    ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ w w').mpr hadj)

/-- Modular subtraction value `(a - b).val` in `Fin (k + 1)` when `a < b`. -/
theorem fin_sub_val_of_gt {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) :
    (a - b).val = k + 1 + a.val - b.val := by
  have hlt1 := a.isLt; have hlt2 := b.isLt
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]; omega

/-- Natural-number coordinate characterization of adjacency in `SimpleGraph.cycleGraph n` for
`3 ≤ n`. -/
theorem cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hu := u.isLt; have hv := v.isLt
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [fin_sub_val_of_gt huv, Fin.sub_val_of_le huv.le]; omega
  · rw [sub_self]; dsimp; omega
  · rw [Fin.sub_val_of_le hvu.le, fin_sub_val_of_gt hvu]; omega

/-- Rotational automorphism of `SimpleGraph.cycleGraph n` translating vertices by `k : Fin n`. -/
def cycleShift : (n : ℕ) → Fin n →
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n
  | 0, i => i.elim0
  | 1, _ => RelIso.refl _
  | m + 2, k =>
    { toFun := fun i ↦ i + k
      invFun := fun i ↦ i - k
      left_inv := fun i ↦ add_sub_cancel_right i k
      right_inv := fun i ↦ sub_add_cancel i k
      map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj] }

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` has combinatorial $v$-number at least `1`. -/
theorem one_le_vNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ graphVNumber (SimpleGraph.cycleGraph n) :=
  one_le_graphVNumber_of_adj (u := (⟨0, by omega⟩ : Fin n)) (v := (⟨1, by omega⟩ : Fin n))
    ((cycleGraph_adj_iff_nat hn).mpr (Or.inl (by simp)))

/-- For `3 ≤ n`, there exists an optimal set `A ∈ graphVSet (SimpleGraph.cycleGraph n)` containing
the vertex `⟨0, _⟩`. -/
theorem exists_optimal_cycleGraph_zero_mem {n : ℕ} (hn : 3 ≤ n) :
    ∃ A ∈ graphVSet (SimpleGraph.cycleGraph n),
      A.ncard = graphVNumber (SimpleGraph.cycleGraph n) ∧ ⟨0, by omega⟩ ∈ A := by
  obtain ⟨A₀, hA₀, hcard₀⟩ := exists_optimal_indepSet_of_graphVNumber (SimpleGraph.cycleGraph n)
  have h1 : 1 ≤ A₀.ncard := hcard₀ ▸ one_le_vNumber_cycleGraph hn
  obtain ⟨a, haA₀⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt h1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let e := cycleShift (m + 3) (-a)
  refine ⟨e '' A₀, image_mem_graphVSet_iso e hA₀, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ e.injective, hcard₀]
  · refine ⟨a, haA₀, ?_⟩
    change a + -a = (0 : Fin (m + 3))
    exact add_neg_cancel a

/-- Monotonicity inequality `v(P_{m-2}) ≤ v(P_m)` for path graphs when `2 ≤ m`. -/
theorem vNumber_pathGraph_sub_two_le {m : ℕ} (hm : 2 ≤ m) :
    graphVNumber (SimpleGraph.pathGraph (m - 2)) ≤ graphVNumber (SimpleGraph.pathGraph m) := by
  rw [vNumber_pathGraph (m - 2), vNumber_pathGraph m]
  split_ifs <;> omega

end GraphOperationsHelpers

/-! ### 3. Examples 3.5 and 3.6: non-additivity of $v$-number under $1$-clique sums -/

section Examples34And35

/-- First graph $G_1$ on $6$ vertices with edge ideal
$\langle x_1 x_2, x_2 x_3, x_3 x_4, x_2 x_5, x_5 x_6 \rangle$. -/
def example34Graph₁ : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> simp⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> simp⟩

/-- Second graph $G_2$ on $5$ vertices with edge ideal
$\langle x_1 x_7, x_7 x_8, x_1 x_9, x_9 x_{10} \rangle$ (with `0` corresponding to $x_1$). -/
def example34Graph₂ : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> simp⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> simp⟩

private instance : DecidableRel example34Graph₁.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)))

private instance : DecidableRel example34Graph₂.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- The graph `example34Graph₁` has combinatorial $v$-number equal to `1`, witnessed by `{1}`. -/
theorem vNumber_example34Graph₁ : graphVNumber example34Graph₁ = 1 := by
  apply le_antisymm
  · have hmem : ({(1 : Fin 6)} : Set (Fin 6)) ∈ graphVSet example34Graph₁ := by
      refine mem_graphVSet_of_isIndepSet_of_isVertexCover ?_ ?_
      · intro u hu v hv _ hadj
        simp only [Set.mem_singleton_iff] at hu hv
        subst hu hv; exact example34Graph₁.loopless.irrefl _ hadj
      · intro u v hadj
        fin_cases u <;> fin_cases v <;> simp_all [example34Graph₁, openNeighborSet_def]
    simpa using graphVNumber_le_ncard_of_mem hmem
  · exact one_le_graphVNumber_of_adj (by decide : example34Graph₁.Adj 0 1)

/-- The graph `example34Graph₂` has combinatorial $v$-number equal to `1`, witnessed by `{0}`. -/
theorem vNumber_example34Graph₂ : graphVNumber example34Graph₂ = 1 := by
  apply le_antisymm
  · have hmem : ({(0 : Fin 5)} : Set (Fin 5)) ∈ graphVSet example34Graph₂ := by
      refine mem_graphVSet_of_isIndepSet_of_isVertexCover ?_ ?_
      · intro u hu v hv _ hadj
        simp only [Set.mem_singleton_iff] at hu hv
        subst hu hv; exact example34Graph₂.loopless.irrefl _ hadj
      · intro u v hadj
        fin_cases u <;> fin_cases v <;> simp_all [example34Graph₂, openNeighborSet_def]
    simpa using graphVNumber_le_ncard_of_mem hmem
  · exact one_le_graphVNumber_of_adj (by decide : example34Graph₂.Adj 0 1)

private abbrev V34 := Fin 6 ⊕ {w : Fin 5 // w ≠ 0}

/-- Joining `example34Graph₁` and `example34Graph₂` at vertex `0` yields a $10$-vertex graph with
combinatorial $v$-number equal to `3`, illustrating strict super-additivity
$v(G_1) + v(G_2) = 2 < 3 = v(G_1 \cup_{\{x_1\}} G_2)$. -/
theorem vNumber_oneCliqueSum_example34 :
    graphVNumber (oneCliqueSum example34Graph₁ example34Graph₂ 0 0) = 3 := by
  let H : SimpleGraph V34 := oneCliqueSum example34Graph₁ example34Graph₂ 0 0
  change graphVNumber H = 3
  let v₁ : V34 := Sum.inl 1
  let v₂ : V34 := Sum.inr ⟨1, by decide⟩
  let v₃ : V34 := Sum.inr ⟨3, by decide⟩
  apply le_antisymm
  · let A : Set V34 := {v₁, v₂, v₃}
    have hA_indep : H.IsIndepSet A := by
      intro x hx y hy _ hadj
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp_all [H, v₁, v₂, v₃, example34Graph₁, example34Graph₂]
    have hA_cov : H.IsVertexCover (openNeighborSet H A) := by
      intro x y hadj
      rcases x with u | ⟨w, hw⟩ <;> rcases y with u' | ⟨w', hw'⟩
      · fin_cases u <;> fin_cases u' <;>
          simp [H, A, v₁, v₂, v₃, example34Graph₁, openNeighborSet_def] at hadj ⊢
      · fin_cases u <;> fin_cases w' <;>
          simp [H, A, v₁, v₂, v₃, example34Graph₂, openNeighborSet_def] at hadj ⊢
      · fin_cases w <;> fin_cases u' <;>
          simp [H, A, v₁, v₂, v₃, example34Graph₂, openNeighborSet_def] at hadj ⊢
      · fin_cases w <;> fin_cases w' <;>
          simp [H, A, v₁, v₂, v₃, example34Graph₂, openNeighborSet_def] at hadj ⊢
    have hcard : A.ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    exact (graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hA_indep hA_cov)).trans hcard
  · refine le_graphVNumber_of_forall fun A hA ↦ ?_
    have hS₁ : ∃ x ∈ ({Sum.inl 1, Sum.inl 2, Sum.inl 3} : Set V34), x ∈ A := by
      rcases hA.2.isVertexCover (by decide : H.Adj (Sum.inl 2) (Sum.inl 3)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩ <;>
        · rcases a with u | ⟨w, hw⟩
          · fin_cases u <;> simp [H, example34Graph₁] at ha <;> exact ⟨_, by simp, haA⟩
          · fin_cases w
            · exact absurd rfl hw
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
    have hS₂ : ∃ x ∈ ({Sum.inl 1, Sum.inl 4, Sum.inl 5} : Set V34), x ∈ A := by
      rcases hA.2.isVertexCover (by decide : H.Adj (Sum.inl 4) (Sum.inl 5)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩ <;>
        · rcases a with u | ⟨w, hw⟩
          · fin_cases u <;> simp [H, example34Graph₁] at ha <;> exact ⟨_, by simp, haA⟩
          · fin_cases w
            · exact absurd rfl hw
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
            · simp [H, example34Graph₂] at ha
    have hS₃ : ∃ x ∈ ({Sum.inl 0, Sum.inr ⟨1, by decide⟩, Sum.inr ⟨2, by decide⟩} : Set V34),
        x ∈ A := by
      rcases hA.2.isVertexCover
          (by decide : H.Adj (Sum.inr ⟨1, by decide⟩) (Sum.inr ⟨2, by decide⟩)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, example34Graph₂] at ha
          exact ⟨Sum.inl 0, by simp, haA⟩
        · fin_cases w
          · exact absurd rfl hw
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · simp [H, example34Graph₂] at ha
          · simp [H, example34Graph₂] at ha
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, example34Graph₂] at ha
        · fin_cases w
          · exact absurd rfl hw
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · simp [H, example34Graph₂] at ha
          · simp [H, example34Graph₂] at ha
    have hS₄ : ∃ x ∈ ({Sum.inl 0, Sum.inr ⟨3, by decide⟩, Sum.inr ⟨4, by decide⟩} : Set V34),
        x ∈ A := by
      rcases hA.2.isVertexCover
          (by decide : H.Adj (Sum.inr ⟨3, by decide⟩) (Sum.inr ⟨4, by decide⟩)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, example34Graph₂] at ha
          exact ⟨Sum.inl 0, by simp, haA⟩
        · fin_cases w
          · exact absurd rfl hw
          · simp [H, example34Graph₂] at ha
          · simp [H, example34Graph₂] at ha
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, example34Graph₂] at ha
        · fin_cases w
          · exact absurd rfl hw
          · simp [H, example34Graph₂] at ha
          · simp [H, example34Graph₂] at ha
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
    obtain ⟨x₁, hx₁S, hx₁A⟩ := hS₁
    obtain ⟨x₂, hx₂S, hx₂A⟩ := hS₂
    obtain ⟨x₃, hx₃S, hx₃A⟩ := hS₃
    obtain ⟨x₄, hx₄S, hx₄A⟩ := hS₄
    by_cases h0 : (Sum.inl 0 : V34) ∈ A
    · have h1_not : (Sum.inl 1 : V34) ∉ A := fun h1 ↦
        hA.1 h0 h1 (by decide) (by decide : H.Adj (Sum.inl 0) (Sum.inl 1))
      have hne12 : x₁ ≠ x₂ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S hx₂S
        rcases hx₁S with rfl | rfl | rfl
        · exact absurd hx₁A h1_not
        · rcases hx₂S with rfl | rfl | rfl <;> simp
        · rcases hx₂S with rfl | rfl | rfl <;> simp
      have hne10 : x₁ ≠ Sum.inl 0 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S
        rcases hx₁S with rfl | rfl | rfl <;> simp
      have hne20 : x₂ ≠ Sum.inl 0 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₂S
        rcases hx₂S with rfl | rfl | rfl <;> simp
      have hsub : ({Sum.inl 0, x₁, x₂} : Set V34) ⊆ A := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3 : ({Sum.inl 0, x₁, x₂} : Set V34).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne10.symm, hne20.symm]) (Set.toFinite _),
          Set.ncard_pair hne12]
      exact h3.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite A))
    · have hne34 : x₃ ≠ x₄ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₃S hx₄S
        rcases hx₃S with rfl | rfl | rfl
        · exact absurd hx₃A h0
        · rcases hx₄S with rfl | rfl | rfl <;> simp
        · rcases hx₄S with rfl | rfl | rfl <;> simp
      have hne13 : x₁ ≠ x₃ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S hx₃S
        rcases hx₁S with rfl | rfl | rfl <;> rcases hx₃S with rfl | rfl | rfl <;> simp
      have hne14 : x₁ ≠ x₄ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S hx₄S
        rcases hx₁S with rfl | rfl | rfl <;> rcases hx₄S with rfl | rfl | rfl <;> simp
      have hsub : ({x₁, x₃, x₄} : Set V34) ⊆ A := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3 : ({x₁, x₃, x₄} : Set V34).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne13, hne14]) (Set.toFinite _),
          Set.ncard_pair hne34]
      exact h3.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite A))

/-- Over any field `K`, the edge ideal of `oneCliqueSum example34Graph₁ example34Graph₂ 0 0` has
$v$-number equal to `3`. -/
theorem vNumber_oneCliqueSum_example34_edgeIdeal (K : Type*) [Field K] :
    vNumber ((oneCliqueSum example34Graph₁ example34Graph₂ 0 0).edgeIdeal K) = 3 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_oneCliqueSum_example34]

/-- The $3$-vertex path graph `SimpleGraph.pathGraph 3` has combinatorial $v$-number equal to
`1`. -/
theorem vNumber_pathGraph_three : graphVNumber (SimpleGraph.pathGraph 3) = 1 := by
  simp [vNumber_pathGraph]

private def pathThreeCliqueSumIsoPathFive :
    oneCliqueSum (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 3) ⟨2, by omega⟩ ⟨0, by omega⟩ ≃g
      SimpleGraph.pathGraph 5 where
  toFun
    | .inl u => ⟨u.val, by omega⟩
    | .inr w => ⟨w.1.val + 2, by omega⟩
  invFun i :=
    if hi : i.val < 3 then Sum.inl ⟨i.val, hi⟩
    else Sum.inr ⟨⟨i.val - 2, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv x := by
    cases x with
    | inl u =>
      have hu := u.isLt
      simp [hu]
    | inr w =>
      have hw1 := w.1.isLt
      have hw0 : w.1.val ≠ 0 := fun h ↦ w.2 (Fin.ext h)
      have hcond : ¬ (w.1.val + 2 < 3) := by omega
      simp only [hcond, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv i := by
    have hi := i.isLt
    by_cases h : i.val < 3
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      ext; dsimp; omega
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl u' => simp [SimpleGraph.pathGraph_adj]
      | inr w' =>
        have hw'0 : w'.1.val ≠ 0 := fun h ↦ w'.2 (Fin.ext h)
        simp only [oneCliqueSum_adj_inl_inr, SimpleGraph.pathGraph_adj, Fin.ext_iff]
        dsimp; omega
    | inr w =>
      cases y with
      | inl u' =>
        have hw0 : w.1.val ≠ 0 := fun h ↦ w.2 (Fin.ext h)
        simp only [oneCliqueSum_adj_inr_inl, SimpleGraph.pathGraph_adj, Fin.ext_iff]
        dsimp; omega
      | inr w' =>
        simp only [oneCliqueSum_adj_inr_inr, SimpleGraph.pathGraph_adj]
        dsimp; omega

/-- Joining two copies of `SimpleGraph.pathGraph 3` at endpoints `⟨2, _⟩` and `⟨0, _⟩` produces a
graph isomorphic to `SimpleGraph.pathGraph 5` with combinatorial $v$-number equal to `1`,
illustrating strict sub-additivity $v(P_3) + v(P_3) = 2 > 1 = v(P_3 \cup_{\{x_3\}} P_3)$. -/
theorem vNumber_oneCliqueSum_example35 :
    graphVNumber (oneCliqueSum (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 3)
      ⟨2, by omega⟩ ⟨0, by omega⟩) = 1 := by
  rw [graphVNumber_congr pathThreeCliqueSumIsoPathFive, vNumber_pathGraph]
  decide

/-- Over any field `K`, the edge ideal of the $1$-clique sum of two `SimpleGraph.pathGraph 3`
graphs at endpoints `⟨2, _⟩` and `⟨0, _⟩` has $v$-number equal to `1`. -/
theorem vNumber_oneCliqueSum_example35_edgeIdeal (K : Type*) [Field K] :
    vNumber ((oneCliqueSum (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 3)
      ⟨2, by omega⟩ ⟨0, by omega⟩).edgeIdeal K) = 1 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_oneCliqueSum_example35]

end Examples34And35

end Papers.arxiv_2308_08604
