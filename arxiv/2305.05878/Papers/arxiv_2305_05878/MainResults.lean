module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Kinkar Chandra Das, "On
   Zagreb indices of graphs", arXiv:2305.05878, https://arxiv.org/abs/2305.05878. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05878.Classes

/-!
# Main Zagreb Class Inequality, Corollaries, and Open Conjecture

Formalization (under standard Lean axioms) of the main Zagreb class comparison theorem, its two
corollaries, and the concluding open conjecture from Section 2 of Batmend Horoldagva and Kinkar
Chandra Das, *On Zagreb indices of graphs* (`arXiv:2305.05878`):

1. **Concrete witness graphs**:
   - `pathThreePlusIsolated n` ($P_3 \cup (n - 3)K_1$), `singleEdgeGraph n` ($K_2 \cup (n - 2)K_1$),
     and `pawGraph` ($K_4 - \{13, 23\}$), together with proofs that each graph and its complement
     belong to Zagreb class `C` for `3 < n` (and `n = 4` for `pawGraph`).
2. **Constructive injection (`zagrebInjection`)**:
   - Explicit injection from `zagrebClassA n ∪ zagrebClassB n` into `zagrebClassC n` for `3 < n`
     sending irregular graphs to $G^c$, positive-edge regular graphs to $G - e$, and the edgeless
     regular graph $\overline{K}_n$ to `pathThreePlusIsolated n`, together with strict
     non-surjectivity witnessed by `singleEdgeGraph n` for `4 < n` and `pawGraph` for `n = 4`.
   - This constructively repairs two gaps in the proof of Theorem `\label{1k1}` in
     `arXiv:2305.05878`: (a) the edgeless regular graph $\overline{K}_n \in B$ has no edge to
     delete and is routed to $P_3 \cup (n - 3)K_1$, and (b) the complete graph $K_n \in B$ maps to
     $K_n - e$ under single-edge deletion, so strict inequality uses $K_2 \cup (n - 2)K_1$ for
     $n > 4$ and the paw graph for $n = 4$.
3. **Main theorem and corollaries**:
   - Theorem:
     `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC` and positive-edge
     variant `theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC`.
   - Corollary:
     `corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC`,
     `corollary_card_zagrebClassA_lt_card_zagrebClassC`,
     `corollary_card_zagrebClassB_lt_card_zagrebClassC`, and
     `corollary_card_zagrebPosClassA_lt_and_card_zagrebPosClassB_lt_card_zagrebPosClassC`.
   - Unlabeled second corollary:
     `corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC`,
     `corollary_half_unlabeledGraphCount_lt_card_zagrebClassC`, and
     `corollary_half_unlabeledGraphCount_lt_card_zagrebPosClassC`.
4. **Open conjecture**:
   - `ZagrebRatioConjectureFor`, `ZagrebRatioConjecture`, `zagrebRatioConjectureFor_def`,
     `zagrebRatioConjecture_def`, and conditional consequences
     `two_mul_card_zagrebClassA_add_card_zagrebClassC_lt_of_conjecture` and
     `card_zagrebClassB_pos_of_conjecture`.

## Main declarations

- Witness graphs (`Papers.arxiv_2305_05878`): `pathThreePlusIsolated`, `singleEdgeGraph`,
  `pawGraph`, and class `C` membership theorems for each graph and its complement.
- Constructive injection (`Papers.arxiv_2305_05878`): `zagrebInjection`,
  `zagrebInjection_mem_zagrebClassC`, `zagrebInjection_injOn`.
- Main theorem (`Papers.arxiv_2305_05878`):
  `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC`,
  `theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC`.
- First corollary (`Papers.arxiv_2305_05878`):
  `corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC`,
  `corollary_card_zagrebClassA_lt_card_zagrebClassC`,
  `corollary_card_zagrebClassB_lt_card_zagrebClassC`,
  `corollary_card_zagrebPosClassA_lt_and_card_zagrebPosClassB_lt_card_zagrebPosClassC`.
- Second corollary (`Papers.arxiv_2305_05878`):
  `corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC`,
  `corollary_half_unlabeledGraphCount_lt_card_zagrebClassC`,
  `corollary_half_unlabeledGraphCount_lt_card_zagrebPosClassC`.
- Open conjecture (`Papers.arxiv_2305_05878`): `ZagrebRatioConjectureFor`,
  `ZagrebRatioConjecture`, `zagrebRatioConjectureFor_def`, `zagrebRatioConjecture_def`,
  `two_mul_card_zagrebClassA_add_card_zagrebClassC_lt_of_conjecture`,
  `card_zagrebClassB_pos_of_conjecture`.

## Source correspondence

Corresponds to `arXiv:2305.05878`, Section 2:
- Theorem `\label{1k1}`:
  `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC` and
  `theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC`.
- Corollary `\label{1k2}`:
  `corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC` and its component
  projections.
- Unlabeled second corollary: `corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC`,
  `corollary_half_unlabeledGraphCount_lt_card_zagrebClassC`, and
  `corollary_half_unlabeledGraphCount_lt_card_zagrebPosClassC`.
- Conjecture `\label{1pk1}`: `ZagrebRatioConjectureFor` and `ZagrebRatioConjecture`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2305_05878

private def isoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

private def graphIsoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    change φ a ≠ φ b ∧ ¬ H.Adj (φ a) (φ b) ↔ a ≠ b ∧ ¬ G.Adj a b
    exact and_congr φ.injective.ne_iff (not_congr φ.map_rel_iff)

private lemma compl_compl_graph {V : Type*} (G : SimpleGraph V) : Gᶜᶜ = G := by
  ext u v
  simp only [SimpleGraph.compl_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ Classical.byContradiction fun hn ↦ h ⟨hne, hn⟩,
    fun h ↦ ⟨G.ne_of_adj h, fun ⟨_, hn⟩ ↦ hn h⟩⟩

private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : #G.edgeFinset = #H.edgeFinset := by
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)

/-! ### 1. Concrete Witness Graphs -/

section WitnessGraphs

/-- The graph $P_3 \cup (n - 3)K_1$ on `Fin n`, where `i` and `j` are adjacent iff
`{i.1, j.1} = {0, 1}` or `{1, 2}`. -/
def pathThreePlusIsolated (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
    (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp_all⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega⟩

instance instDecidableRelAdjPathThreePlusIsolated (n : ℕ) :
    DecidableRel (pathThreePlusIsolated n).Adj := fun i j ↦
  if h : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then
    isTrue h
  else
    isFalse h

@[simp]
theorem pathThreePlusIsolated_adj {n : ℕ} (i j : Fin n) :
    (pathThreePlusIsolated n).Adj i j ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) :=
  Iff.rfl

private lemma degree_pathThreePlusIsolated_zero {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).degree ⟨0, by omega⟩ = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl
  have hnb : (pathThreePlusIsolated n).neighborFinset v₀ = {v₁} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, pathThreePlusIsolated_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma degree_pathThreePlusIsolated_one {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).degree ⟨1, by omega⟩ = 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl; have hv2 : v₂.1 = 2 := rfl
  have hnb : (pathThreePlusIsolated n).neighborFinset v₁ = {v₀, v₂} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, pathThreePlusIsolated_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : v₀ ≠ v₂ := by simp [Fin.ext_iff, hv0, hv2]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private lemma degree_pathThreePlusIsolated_two {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).degree ⟨2, by omega⟩ = 1 := by
  let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have hv1 : v₁.1 = 1 := rfl; have hv2 : v₂.1 = 2 := rfl
  have hnb : (pathThreePlusIsolated n).neighborFinset v₂ = {v₁} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, pathThreePlusIsolated_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma degree_pathThreePlusIsolated_of_two_lt {n : ℕ} {x : Fin n} (hx : 2 < x.1) :
    (pathThreePlusIsolated n).degree x = 0 := by
  have hnb : (pathThreePlusIsolated n).neighborFinset x = ∅ := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, pathThreePlusIsolated_adj, Finset.notMem_empty,
      iff_false]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_empty]

private lemma edgeFinset_pathThreePlusIsolated {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).edgeFinset =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨1, by omega⟩, ⟨2, by omega⟩)} := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl; have hv2 : v₂.1 = 2 := rfl
  change (pathThreePlusIsolated n).edgeFinset = {s(v₀, v₁), s(v₁, v₂)}
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathThreePlusIsolated_adj,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff]
    omega

private lemma card_edgeFinset_pathThreePlusIsolated {n : ℕ} (hn : 2 < n) :
    #(pathThreePlusIsolated n).edgeFinset = 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv2 : v₂.1 = 2 := rfl
  have hne : s(v₀, v₁) ≠ s(v₁, v₂) := by simp [Fin.ext_iff, hv0, hv2]
  have he : (pathThreePlusIsolated n).edgeFinset = {s(v₀, v₁), s(v₁, v₂)} :=
    edgeFinset_pathThreePlusIsolated hn
  rw [he, Finset.card_pair hne]

private lemma firstZagrebIndex_pathThreePlusIsolated {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).firstZagrebIndex = 6 := by
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have h10 : v₁ ∈ Finset.univ.erase v₀ :=
    Finset.mem_erase.mpr ⟨by simp [v₁, v₀, Fin.ext_iff], Finset.mem_univ v₁⟩
  have h210 : v₂ ∈ (Finset.univ.erase v₀).erase v₁ :=
    Finset.mem_erase.mpr ⟨by simp [v₂, v₁, Fin.ext_iff],
      Finset.mem_erase.mpr ⟨by simp [v₂, v₀, Fin.ext_iff], Finset.mem_univ v₂⟩⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.add_sum_erase _ _ h10, ← Finset.add_sum_erase _ _ h210]
  have hrest : ∑ x ∈ ((Finset.univ.erase v₀).erase v₁).erase v₂,
      ((pathThreePlusIsolated n).degree x : ℝ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    have h0 : x.1 ≠ 0 := fun h ↦ hx.2.2 (Fin.ext h)
    have h1 : x.1 ≠ 1 := fun h ↦ hx.2.1 (Fin.ext h)
    have h2 : x.1 ≠ 2 := fun h ↦ hx.1 (Fin.ext h)
    rw [degree_pathThreePlusIsolated_of_two_lt (by omega)]
    norm_num
  rw [hrest, degree_pathThreePlusIsolated_zero hn, degree_pathThreePlusIsolated_one hn,
    degree_pathThreePlusIsolated_two hn]
  norm_num

private lemma secondZagrebIndex_pathThreePlusIsolated {n : ℕ} (hn : 2 < n) :
    (pathThreePlusIsolated n).secondZagrebIndex = 4 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv2 : v₂.1 = 2 := rfl
  have hne : s(v₀, v₁) ≠ s(v₁, v₂) := by simp [Fin.ext_iff, hv0, hv2]
  have he : (pathThreePlusIsolated n).edgeFinset = {s(v₀, v₁), s(v₁, v₂)} :=
    edgeFinset_pathThreePlusIsolated hn
  rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, he, Finset.sum_pair hne]
  simp only [Sym2.lift_mk]
  rw [degree_pathThreePlusIsolated_zero hn, degree_pathThreePlusIsolated_one hn,
    degree_pathThreePlusIsolated_two hn]
  norm_num

/-- For `3 < n`, `pathThreePlusIsolated n` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_pathThreePlusIsolated {n : ℕ} (hn : 3 < n) :
    inZagrebClassC (pathThreePlusIsolated n) := by
  rw [inZagrebClassC_def, card_edgeFinset_pathThreePlusIsolated (by omega),
    firstZagrebIndex_pathThreePlusIsolated (by omega),
    secondZagrebIndex_pathThreePlusIsolated (by omega), Fintype.card_fin]
  norm_num
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For `3 < n`, the complement of `pathThreePlusIsolated n` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_compl_pathThreePlusIsolated {n : ℕ} (hn : 3 < n) :
    inZagrebClassC (pathThreePlusIsolated n)ᶜ := by
  rw [inZagrebClassC_def, Fintype.card_fin]
  have hsub := (pathThreePlusIsolated n).card_mul_secondZagrebIndex_compl_sub
  rw [card_edgeFinset_pathThreePlusIsolated (by omega),
    firstZagrebIndex_pathThreePlusIsolated (by omega),
    secondZagrebIndex_pathThreePlusIsolated (by omega), Fintype.card_fin] at hsub
  norm_num at hsub
  have hpos : (0 : ℝ) < 3 * ((n : ℝ) - 3) ^ 2 + 1 := by positivity
  linarith

/-- The single-edge graph $K_2 \cup (n - 2)K_1$ on `Fin n`, where `i` and `j` are adjacent iff
`{i.1, j.1} = {0, 1}`. -/
def singleEdgeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp_all⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

instance instDecidableRelAdjSingleEdgeGraph (n : ℕ) :
    DecidableRel (singleEdgeGraph n).Adj := fun i j ↦
  if h : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then
    isTrue h
  else
    isFalse h

@[simp]
theorem singleEdgeGraph_adj {n : ℕ} (i j : Fin n) :
    (singleEdgeGraph n).Adj i j ↔ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) :=
  Iff.rfl

private lemma card_edgeFinset_singleEdgeGraph {n : ℕ} (hn : 1 < n) :
    #(singleEdgeGraph n).edgeFinset = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl
  have he : (singleEdgeGraph n).edgeFinset = {s(v₀, v₁)} := by
    ext a
    induction a using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, singleEdgeGraph_adj,
        Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff]
      omega
  rw [he, Finset.card_singleton]

private lemma degree_singleEdgeGraph_of_one_lt {n : ℕ} {x : Fin n} (hx : 1 < x.1) :
    (singleEdgeGraph n).degree x = 0 := by
  have hnb : (singleEdgeGraph n).neighborFinset x = ∅ := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, singleEdgeGraph_adj, Finset.notMem_empty,
      iff_false]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_empty]

/-- For `3 < n`, `singleEdgeGraph n` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_singleEdgeGraph {n : ℕ} (hn : 3 < n) :
    inZagrebClassC (singleEdgeGraph n) := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hne : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hnot : ¬ (⊥ : SimpleGraph (Fin n)).Adj v₀ v₁ := by simp
  have hC := lemma_sup_edge_of_isRegular (V := Fin n) (by simpa using hn)
    SimpleGraph.isRegular_bot hne hnot
  have heq : (⊥ : SimpleGraph (Fin n)) ⊔ SimpleGraph.edge v₀ v₁ = singleEdgeGraph n := by
    ext i j
    simp only [SimpleGraph.sup_adj, SimpleGraph.bot_adj, SimpleGraph.edge_adj, false_or,
      singleEdgeGraph_adj, Fin.ext_iff]
    have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl
    omega
  exact (Iso.inZagrebClassC_iff (isoOfEq heq)).mp hC

/-- For `3 < n`, the complement of `singleEdgeGraph n` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_compl_singleEdgeGraph {n : ℕ} (hn : 3 < n) :
    inZagrebClassC (singleEdgeGraph n)ᶜ := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj v₀ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hC := lemma_deleteEdge_of_isRegular (V := Fin n) (by simpa using hn)
    SimpleGraph.isRegular_top hadj
  have heq : (⊤ : SimpleGraph (Fin n)).deleteEdges {s(v₀, v₁)} = (singleEdgeGraph n)ᶜ := by
    ext i j
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
      SimpleGraph.compl_adj, singleEdgeGraph_adj, Sym2.eq_iff, Fin.ext_iff]
    have hv0 : v₀.1 = 0 := rfl; have hv1 : v₁.1 = 1 := rfl
    omega
  exact (Iso.inZagrebClassC_iff (isoOfEq heq)).mp hC

/-- The paw graph on `Fin 4`, obtained from the complete graph by deleting edges `s(1, 3)` and
`s(2, 3)`. -/
def pawGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3), s(2, 3)}

instance instDecidableRelAdjPawGraph : DecidableRel pawGraph.Adj :=
  inferInstanceAs
    (DecidableRel ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3), s(2, 3)}).Adj)

private lemma degrees_pawGraph :
    pawGraph.degree 0 = 3 ∧ pawGraph.degree 1 = 2 ∧
      pawGraph.degree 2 = 2 ∧ pawGraph.degree 3 = 1 := by
  decide

private lemma firstZagrebIndex_pawGraph : pawGraph.firstZagrebIndex = 18 := by
  obtain ⟨h0, h1, h2, h3⟩ := degrees_pawGraph
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

private lemma secondZagrebIndex_pawGraph : pawGraph.secondZagrebIndex = 19 := by
  obtain ⟨h0, h1, h2, h3⟩ := degrees_pawGraph
  have hedges : pawGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2)} := by decide
  rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, hedges,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  rw [h0, h1, h2, h3]
  norm_num

/-- `pawGraph` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_pawGraph : inZagrebClassC pawGraph := by
  have hm : #pawGraph.edgeFinset = 4 := by decide
  rw [inZagrebClassC_def, hm, firstZagrebIndex_pawGraph, secondZagrebIndex_pawGraph,
    Fintype.card_fin]
  norm_num

/-- The complement of `pawGraph` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_compl_pawGraph : inZagrebClassC pawGraphᶜ := by
  have hm : #pawGraph.edgeFinset = 4 := by decide
  rw [inZagrebClassC_def, Fintype.card_fin]
  have hsub := pawGraph.card_mul_secondZagrebIndex_compl_sub
  rw [hm, firstZagrebIndex_pawGraph, secondZagrebIndex_pawGraph, Fintype.card_fin] at hsub
  norm_num at hsub ⊢
  linarith

end WitnessGraphs

/-! ### 2. Constructive Injection into Zagreb Class `C` -/

section Injection

/-- Explicit map from `SimpleGraph.UnlabeledGraph n` to `SimpleGraph.UnlabeledGraph n` sending
irregular graphs to `Gᶜ`, positive-edge regular graphs to `G.deleteEdges {e}`, and the edgeless
regular graph to `pathThreePlusIsolated n`. -/
noncomputable def zagrebInjection (n : ℕ) (hn : 3 < n) :
    SimpleGraph.UnlabeledGraph n → SimpleGraph.UnlabeledGraph n := fun C ↦ by
  classical
  let _ := hn
  let G := C.out
  exact
    if ¬ G.IsRegular then
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) Gᶜ
    else if hpos : 0 < #G.edgeFinset then
      let e := (Finset.card_pos.mp hpos).choose
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (G.deleteEdges {e})
    else
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (pathThreePlusIsolated n)

private lemma zagrebInjection_or (n : ℕ) (hn : 3 < n) (C : SimpleGraph.UnlabeledGraph n) :
    (by classical exact
      (¬ C.out.IsRegular ∧
        zagrebInjection n hn C = Quotient.mk (SimpleGraph.isoSetoid (Fin n)) C.outᶜ) ∨
      (C.out.IsRegular ∧ ∃ e : Sym2 (Fin n),
        e ∈ C.out.edgeFinset ∧
        zagrebInjection n hn C =
          Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (C.out.deleteEdges {e})) ∨
      (C.out.IsRegular ∧ C.out.edgeFinset = ∅ ∧
        zagrebInjection n hn C =
          Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (pathThreePlusIsolated n))) := by
  classical
  by_cases hreg : C.out.IsRegular
  · have hirreg : ¬ ¬ C.out.IsRegular := not_not.mpr hreg
    by_cases hpos : 0 < #C.out.edgeFinset
    · have hval : zagrebInjection n hn C =
          Quotient.mk (SimpleGraph.isoSetoid (Fin n))
            (C.out.deleteEdges {(Finset.card_pos.mp hpos).choose}) := by
        dsimp only [zagrebInjection]
        rw [ite_eq_right hirreg, dite_eq_left hpos]
      exact Or.inr (Or.inl ⟨hreg, _, (Finset.card_pos.mp hpos).choose_spec, hval⟩)
    · have hval : zagrebInjection n hn C =
          Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (pathThreePlusIsolated n) := by
        dsimp only [zagrebInjection]
        rw [ite_eq_right hirreg, dite_eq_right hpos]
      exact Or.inr (Or.inr ⟨hreg, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hpos), hval⟩)
  · have hval : zagrebInjection n hn C =
        Quotient.mk (SimpleGraph.isoSetoid (Fin n)) C.outᶜ := by
      dsimp only [zagrebInjection]
      rw [ite_eq_left hreg]
    exact Or.inl ⟨hreg, hval⟩

private lemma not_inZagrebClassC_of_mem_union {n : ℕ} {C : SimpleGraph.UnlabeledGraph n}
    (hC : C ∈ zagrebClassA n ∪ zagrebClassB n)
    (d : DecidableRel C.out.Adj) :
    ¬ @inZagrebClassC (Fin n) _ C.out d := by
  have hmk : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) C.out = C := Quotient.out_eq C
  rcases Finset.mem_union.mp hC with hA | hB
  · rw [← hmk, mem_zagrebClassA_iff, @unlabeledInZagrebClassA_mk n C.out d] at hA
    exact not_inZagrebClassC_of_inZagrebClassA hA
  · rw [← hmk, mem_zagrebClassB_iff, @unlabeledInZagrebClassB_mk n C.out d] at hB
    exact not_inZagrebClassC_of_inZagrebClassB hB

private lemma one_le_degree_of_isRegularOfDegree_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : G.IsRegularOfDegree r)
    (hpos : 0 < #G.edgeFinset) : 1 ≤ r := by
  by_contra hr0
  have hrz : r = 0 := by omega
  subst hrz
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hr.degree_eq, Finset.sum_const, nsmul_eq_mul, mul_zero] at hsum
  omega

/-- Every unlabeled graph in `zagrebClassA n ∪ zagrebClassB n` maps into `zagrebClassC n` under
`zagrebInjection n hn` when `3 < n`. -/
theorem zagrebInjection_mem_zagrebClassC {n : ℕ} (hn : 3 < n)
    {C : SimpleGraph.UnlabeledGraph n} (hC : C ∈ zagrebClassA n ∪ zagrebClassB n) :
    zagrebInjection n hn C ∈ zagrebClassC n := by
  classical
  have hmk : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) C.out = C := Quotient.out_eq C
  have hn1 : 1 < Fintype.card (Fin n) := by simpa using Nat.lt_trans (by decide : 1 < 3) hn
  have hn3 : 3 < Fintype.card (Fin n) := by simpa using hn
  rcases zagrebInjection_or n hn C with ⟨hirreg, hy⟩ | ⟨hreg, e, he, hy⟩ | ⟨_, _, hy⟩
  · rw [hy, mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
    rcases Finset.mem_union.mp hC with hA | hB
    · rw [← hmk, mem_zagrebClassA_iff, @unlabeledInZagrebClassA_mk n C.out (Classical.decRel _)]
        at hA
      exact lemma_compl_of_inZagrebClassA hn1 hA
    · rw [← hmk, mem_zagrebClassB_iff, @unlabeledInZagrebClassB_mk n C.out (Classical.decRel _)]
        at hB
      exact lemma_compl_of_not_isRegular_of_inZagrebClassB hn1 hirreg hB
  · rw [hy, mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
    exact lemma_deleteEdge_mem_of_isRegular hn3 hreg he
  · rw [hy, mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
    exact (Iso.inZagrebClassC_iff (isoOfEq rfl)).mp (inZagrebClassC_pathThreePlusIsolated hn)

private lemma degree_deleteEdge_le_degree_add_one_of_isRegular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular)
    {u v : V} (huv : G.Adj u v) (x y : V) :
    (G.deleteEdges {s(u, v)}).degree x ≤ (G.deleteEdges {s(u, v)}).degree y + 1 := by
  obtain ⟨r, hr⟩ := hreg
  rw [G.degree_deleteEdge_of_adj huv x, G.degree_deleteEdge_of_adj huv y, hr x, hr y]
  split_ifs <;> omega

private lemma not_nonempty_iso_deleteEdge_pathThreePlusIsolated {n : ℕ} (hn : 3 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hreg : G.IsRegular)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    ¬ Nonempty ((G.deleteEdges {e}) ≃g pathThreePlusIsolated n) := by
  classical
  rintro ⟨φ⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let v₁ : Fin n := ⟨1, by omega⟩
    let v₃ : Fin n := ⟨3, by omega⟩
    have hspread := degree_deleteEdge_le_degree_add_one_of_isRegular hreg huv
      (φ.symm v₁) (φ.symm v₃)
    have hdeg1 := φ.degree_eq (φ.symm v₁)
    rw [φ.apply_symm_apply] at hdeg1
    have hdeg3 := φ.degree_eq (φ.symm v₃)
    rw [φ.apply_symm_apply] at hdeg3
    have hv3 : 2 < v₃.1 := by simp [v₃]
    rw [← hdeg1, ← hdeg3, degree_pathThreePlusIsolated_one (by omega),
      degree_pathThreePlusIsolated_of_two_lt hv3] at hspread
    omega

private lemma false_of_compl_iso_deleteEdge {n : ℕ} (hn : 3 < n)
    {C₁ : SimpleGraph.UnlabeledGraph n} (hC₁ : C₁ ∈ zagrebClassA n ∪ zagrebClassB n)
    {G₂ : SimpleGraph (Fin n)} [DecidableRel G₂.Adj] (hreg₂ : G₂.IsRegular)
    {e₂ : Sym2 (Fin n)} (he₂ : e₂ ∈ G₂.edgeFinset)
    (hiso : Nonempty (C₁.outᶜ ≃g G₂.deleteEdges {e₂})) : False := by
  classical
  obtain ⟨φ⟩ := hiso
  induction e₂ using Sym2.ind with
  | _ u₂ v₂ =>
    have hadj₂ : G₂.Adj u₂ v₂ := G₂.mem_edgeFinset.mp he₂
    have hne₂ : u₂ ≠ v₂ := G₂.ne_of_adj hadj₂
    have hnot₂ : ¬ G₂ᶜ.Adj u₂ v₂ := by simp [hadj₂]
    have hsupC := lemma_sup_edge_of_isRegular (V := Fin n) (by simpa using hn)
      hreg₂.compl hne₂ hnot₂
    have heq : (G₂.deleteEdges {s(u₂, v₂)})ᶜ = G₂ᶜ ⊔ SimpleGraph.edge u₂ v₂ := by
      ext x y
      simp only [SimpleGraph.compl_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj, Sym2.eq_iff]
      tauto
    have hdelC : inZagrebClassC (G₂.deleteEdges {s(u₂, v₂)})ᶜ :=
      (Iso.inZagrebClassC_iff (isoOfEq heq)).mpr hsupC
    have hiso1 : C₁.out ≃g (G₂.deleteEdges {s(u₂, v₂)})ᶜ :=
      (isoOfEq (compl_compl_graph C₁.out)).symm.trans (graphIsoCompl φ)
    exact not_inZagrebClassC_of_mem_union hC₁ (Classical.decRel _)
      ((Iso.inZagrebClassC_iff hiso1).mpr hdelC)

private lemma false_of_compl_iso_pathThreePlusIsolated {n : ℕ} (hn : 3 < n)
    {C₁ : SimpleGraph.UnlabeledGraph n} (hC₁ : C₁ ∈ zagrebClassA n ∪ zagrebClassB n)
    (hiso : Nonempty (C₁.outᶜ ≃g pathThreePlusIsolated n)) : False := by
  classical
  obtain ⟨φ⟩ := hiso
  have hiso1 : C₁.out ≃g (pathThreePlusIsolated n)ᶜ :=
    (isoOfEq (compl_compl_graph C₁.out)).symm.trans (graphIsoCompl φ)
  exact not_inZagrebClassC_of_mem_union hC₁ (Classical.decRel _)
    ((Iso.inZagrebClassC_iff hiso1).mpr (inZagrebClassC_compl_pathThreePlusIsolated hn))

/-- `zagrebInjection n hn` is injective on `zagrebClassA n ∪ zagrebClassB n` for `3 < n`. -/
theorem zagrebInjection_injOn {n : ℕ} (hn : 3 < n) :
    Set.InjOn (zagrebInjection n hn)
      (zagrebClassA n ∪ zagrebClassB n : Finset (SimpleGraph.UnlabeledGraph n)) := by
  classical
  intro C₁ hC₁ C₂ hC₂ heq
  have hC12 : Nonempty (C₁.out ≃g C₂.out) → C₁ = C₂ := fun h ↦ by
    rw [← Quotient.out_eq C₁, ← Quotient.out_eq C₂]
    exact Quotient.sound ((SimpleGraph.isoSetoid_iff C₁.out C₂.out).mpr h)
  rcases zagrebInjection_or n hn C₁ with ⟨_, hy₁⟩ | ⟨hreg₁, e₁, he₁, hy₁⟩ | ⟨_, hempty₁, hy₁⟩ <;>
    rcases zagrebInjection_or n hn C₂ with ⟨_, hy₂⟩ | ⟨hreg₂, e₂, he₂, hy₂⟩ | ⟨_, hempty₂, hy₂⟩
  · rw [hy₁, hy₂] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff C₁.outᶜ C₂.outᶜ).mp (Quotient.exact heq)
    exact hC12 ⟨(isoOfEq (compl_compl_graph C₁.out)).symm.trans
      ((graphIsoCompl φ).trans (isoOfEq (compl_compl_graph C₂.out)))⟩
  · rw [hy₁, hy₂] at heq
    exact False.elim (false_of_compl_iso_deleteEdge hn hC₁ hreg₂ he₂
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)))
  · rw [hy₁, hy₂] at heq
    exact False.elim (false_of_compl_iso_pathThreePlusIsolated hn hC₁
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)))
  · rw [hy₁, hy₂] at heq
    exact False.elim (false_of_compl_iso_deleteEdge hn hC₂ hreg₁ he₁
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq.symm)))
  · rw [hy₁, hy₂] at heq
    obtain ⟨r₁, hr₁⟩ := hreg₁
    obtain ⟨r₂, hr₂⟩ := hreg₂
    have hr1_pos := one_le_degree_of_isRegularOfDegree_of_pos hr₁
      (Finset.card_pos.mpr ⟨_, he₁⟩)
    have hr2_pos := one_le_degree_of_isRegularOfDegree_of_pos hr₂
      (Finset.card_pos.mpr ⟨_, he₂⟩)
    have hiso : Nonempty ((C₁.out.deleteEdges {e₁}) ≃g (C₂.out.deleteEdges {e₂})) :=
      (SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        exact hC12 (SimpleGraph.IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso hr1_pos hr2_pos
          (by simpa using hn) hr₁ hr₂ (C₁.out.mem_edgeFinset.mp he₁)
          (C₂.out.mem_edgeFinset.mp he₂) hiso)
  · rw [hy₁, hy₂] at heq
    exact False.elim (not_nonempty_iso_deleteEdge_pathThreePlusIsolated hn hreg₁ he₁
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)))
  · rw [hy₁, hy₂] at heq
    exact False.elim (false_of_compl_iso_pathThreePlusIsolated hn hC₂
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq.symm)))
  · rw [hy₁, hy₂] at heq
    exact False.elim (not_nonempty_iso_deleteEdge_pathThreePlusIsolated hn hreg₂ he₂
      ((SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq.symm)))
  · have hbot₁ : C₁.out = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hm : s(u, v) ∈ C₁.out.edgeFinset := by simpa using huv
      rw [hempty₁] at hm
      simp at hm
    have hbot₂ : C₂.out = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hm : s(u, v) ∈ C₂.out.edgeFinset := by simpa using huv
      rw [hempty₂] at hm
      simp at hm
    exact hC12 ⟨isoOfEq (hbot₁.trans hbot₂.symm)⟩

private lemma singleEdgeGraph_notMem_image {n : ℕ} (hn4 : 4 < n) :
    Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (singleEdgeGraph n) ∉
      (zagrebClassA n ∪ zagrebClassB n).image (zagrebInjection n (by omega)) := by
  classical
  have hn : 3 < n := by omega
  rw [Finset.mem_image]
  rintro ⟨C, hC, heq⟩
  rcases zagrebInjection_or n hn C with ⟨_, hy⟩ | ⟨hreg, e, he, hy⟩ | ⟨_, _, hy⟩
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff C.outᶜ (singleEdgeGraph n)).mp (Quotient.exact heq)
    have hiso : C.out ≃g (singleEdgeGraph n)ᶜ :=
      (isoOfEq (compl_compl_graph C.out)).symm.trans (graphIsoCompl φ)
    exact not_inZagrebClassC_of_mem_union hC (Classical.decRel _)
      ((Iso.inZagrebClassC_iff hiso).mpr (inZagrebClassC_compl_singleEdgeGraph hn))
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)
    obtain ⟨r, hr⟩ := hreg
    have hr_pos := one_le_degree_of_isRegularOfDegree_of_pos hr (Finset.card_pos.mpr ⟨_, he⟩)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : C.out.Adj u v := C.out.mem_edgeFinset.mp he
      let x₂ : Fin n := φ.symm ⟨2, by omega⟩
      let x₃ : Fin n := φ.symm ⟨3, by omega⟩
      let x₄ : Fin n := φ.symm ⟨4, by omega⟩
      have hdeg_zero : ∀ y : Fin n, 1 < y.1 →
          (C.out.deleteEdges {s(u, v)}).degree (φ.symm y) = 0 := fun y hy ↦ by
        have hde := φ.degree_eq (φ.symm y)
        rw [φ.apply_symm_apply] at hde
        rw [← hde, degree_singleEdgeGraph_of_one_lt hy]
      have h20 : (C.out.deleteEdges {s(u, v)}).degree x₂ = 0 :=
        hdeg_zero ⟨2, by omega⟩ (by simp)
      have h30 : (C.out.deleteEdges {s(u, v)}).degree x₃ = 0 :=
        hdeg_zero ⟨3, by omega⟩ (by simp)
      have h40 : (C.out.deleteEdges {s(u, v)}).degree x₄ = 0 :=
        hdeg_zero ⟨4, by omega⟩ (by simp)
      rw [C.out.degree_deleteEdge_of_adj huv x₂, hr x₂] at h20
      rw [C.out.degree_deleteEdge_of_adj huv x₃, hr x₃] at h30
      rw [C.out.degree_deleteEdge_of_adj huv x₄, hr x₄] at h40
      have h23 : x₂ ≠ x₃ := φ.symm.injective.ne (by simp [Fin.ext_iff])
      have h24 : x₂ ≠ x₄ := φ.symm.injective.ne (by simp [Fin.ext_iff])
      have h34 : x₃ ≠ x₄ := φ.symm.injective.ne (by simp [Fin.ext_iff])
      split_ifs at h20 h30 h40 <;> omega
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)
    have hcard := card_edgeFinset_eq_of_iso φ
    rw [card_edgeFinset_pathThreePlusIsolated (by omega),
      card_edgeFinset_singleEdgeGraph (by omega)] at hcard
    omega

private lemma pawGraph_notMem_image :
    Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) pawGraph ∉
      (zagrebClassA 4 ∪ zagrebClassB 4).image (zagrebInjection 4 (by decide)) := by
  classical
  rw [Finset.mem_image]
  rintro ⟨C, hC, heq⟩
  rcases zagrebInjection_or 4 (by decide) C with ⟨_, hy⟩ | ⟨hreg, e, he, hy⟩ | ⟨_, _, hy⟩
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff C.outᶜ pawGraph).mp (Quotient.exact heq)
    have hiso : C.out ≃g pawGraphᶜ :=
      (isoOfEq (compl_compl_graph C.out)).symm.trans (graphIsoCompl φ)
    exact not_inZagrebClassC_of_mem_union hC (Classical.decRel _)
      ((Iso.inZagrebClassC_iff hiso).mpr inZagrebClassC_compl_pawGraph)
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : C.out.Adj u v := C.out.mem_edgeFinset.mp he
      have hspread := degree_deleteEdge_le_degree_add_one_of_isRegular hreg huv
        (φ.symm 0) (φ.symm 3)
      have h0 := φ.degree_eq (φ.symm 0)
      rw [φ.apply_symm_apply] at h0
      have h3 := φ.degree_eq (φ.symm 3)
      rw [φ.apply_symm_apply] at h3
      have hp0 : pawGraph.degree 0 = 3 := by decide
      have hp3 : pawGraph.degree 3 = 1 := by decide
      rw [← h0, ← h3, hp0, hp3] at hspread
      omega
  · rw [hy] at heq
    obtain ⟨φ⟩ := (SimpleGraph.isoSetoid_iff _ _).mp (Quotient.exact heq)
    have hcard := card_edgeFinset_eq_of_iso φ
    have hpaw : #pawGraph.edgeFinset = 4 := by decide
    rw [card_edgeFinset_pathThreePlusIsolated (by decide), hpaw] at hcard
    omega

end Injection

/-! ### 3. Main Theorem, Corollaries, and Open Conjecture -/

section MainResults

/-- Main theorem: for every `3 < n`, the number of unlabeled graphs of order `n` in classes `A` and
`B` is strictly less than the number of unlabeled graphs in class `C`, i.e.,
`|A_n| + |B_n| < |C_n|`. -/
theorem theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC
    {n : ℕ} (hn : 3 < n) :
    #(zagrebClassA n) + #(zagrebClassB n) < #(zagrebClassC n) := by
  classical
  let S := zagrebClassA n ∪ zagrebClassB n
  let T := S.image (zagrebInjection n hn)
  have hsub : T ⊆ zagrebClassC n :=
    Finset.image_subset_iff.mpr fun C hC ↦ zagrebInjection_mem_zagrebClassC hn hC
  have hinj : #T = #S := Finset.card_image_of_injOn (zagrebInjection_injOn hn)
  have hsunion : #S = #(zagrebClassA n) + #(zagrebClassB n) :=
    Finset.card_union_of_disjoint (disjoint_zagrebClassA_zagrebClassB n)
  have hlt : #T < #(zagrebClassC n) := by
    rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn4
    · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) pawGraph, ?_, pawGraph_notMem_image⟩)
      rw [mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
      exact inZagrebClassC_pawGraph
    · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨Quotient.mk (SimpleGraph.isoSetoid (Fin n)) (singleEdgeGraph n), ?_,
          singleEdgeGraph_notMem_image hn4⟩)
      rw [mem_zagrebClassC_iff, unlabeledInZagrebClassC_mk]
      exact inZagrebClassC_singleEdgeGraph hn
  omega

/-- Positive-edge variant of the main theorem: for every `3 < n`,
`|A_n^+| + |B_n^+| < |C_n^+|`. -/
theorem theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC
    {n : ℕ} (hn : 3 < n) :
    #(zagrebPosClassA n) + #(zagrebPosClassB n) < #(zagrebPosClassC n) := by
  have hmain := theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC hn
  have hB := card_zagrebPosClassB_add_one n
  rw [zagrebPosClassA_eq_zagrebClassA, zagrebPosClassC_eq_zagrebClassC]
  omega

/-- First corollary: for every `3 < n`, `|A_n| < |C_n|` and `|B_n| < |C_n|`. -/
theorem corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC
    {n : ℕ} (hn : 3 < n) :
    #(zagrebClassA n) < #(zagrebClassC n) ∧ #(zagrebClassB n) < #(zagrebClassC n) := by
  have hmain := theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC hn
  omega

/-- First part of the first corollary: for every `3 < n`, `|A_n| < |C_n|`. -/
theorem corollary_card_zagrebClassA_lt_card_zagrebClassC {n : ℕ} (hn : 3 < n) :
    #(zagrebClassA n) < #(zagrebClassC n) :=
  (corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC hn).1

/-- Second part of the first corollary: for every `3 < n`, `|B_n| < |C_n|`. -/
theorem corollary_card_zagrebClassB_lt_card_zagrebClassC {n : ℕ} (hn : 3 < n) :
    #(zagrebClassB n) < #(zagrebClassC n) :=
  (corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC hn).2

/-- Positive-edge variant of the first corollary: for every `3 < n`, `|A_n^+| < |C_n^+|` and
`|B_n^+| < |C_n^+|`. -/
theorem corollary_card_zagrebPosClassA_lt_and_card_zagrebPosClassB_lt_card_zagrebPosClassC
    {n : ℕ} (hn : 3 < n) :
    #(zagrebPosClassA n) < #(zagrebPosClassC n) ∧
      #(zagrebPosClassB n) < #(zagrebPosClassC n) := by
  have hmain := theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC hn
  omega

/-- Integer form of the second corollary: for every `3 < n`, `unlabeledGraphCount n < 2 * |C_n|`. -/
theorem corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC {n : ℕ} (hn : 3 < n) :
    SimpleGraph.unlabeledGraphCount n < 2 * #(zagrebClassC n) := by
  have hpart := card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC n
  have hlt := theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC hn
  omega

/-- Second corollary: for every `3 < n`, more than half of all unlabeled graphs of order `n` belong
to Zagreb class `C`, i.e., `unlabeledGraphCount n / 2 < |C_n|`. -/
theorem corollary_half_unlabeledGraphCount_lt_card_zagrebClassC {n : ℕ} (hn : 3 < n) :
    (SimpleGraph.unlabeledGraphCount n : ℝ) / 2 < (#(zagrebClassC n) : ℝ) := by
  have hnat : (SimpleGraph.unlabeledGraphCount n : ℝ) < 2 * (#(zagrebClassC n) : ℝ) := by
    exact_mod_cast corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC hn
  linarith

/-- Positive-edge variant of the second corollary: for every `3 < n`,
`unlabeledGraphCount n / 2 < |C_n^+|`. -/
theorem corollary_half_unlabeledGraphCount_lt_card_zagrebPosClassC {n : ℕ} (hn : 3 < n) :
    (SimpleGraph.unlabeledGraphCount n : ℝ) / 2 < (#(zagrebPosClassC n) : ℝ) := by
  rw [zagrebPosClassC_eq_zagrebClassC]
  exact corollary_half_unlabeledGraphCount_lt_card_zagrebClassC hn

/-- Order-`n` instance of the Zagreb ratio conjecture: `|A_n| < |B_n|`. -/
def ZagrebRatioConjectureFor (n : ℕ) : Prop :=
  #(zagrebClassA n) < #(zagrebClassB n)

/-- Open conjecture comparing Zagreb classes `A` and `B`: for every `3 < n`, `|A_n| < |B_n|`. -/
def ZagrebRatioConjecture : Prop :=
  ∀ n : ℕ, 3 < n → ZagrebRatioConjectureFor n

/-- Definitional unfolding lemma for `ZagrebRatioConjectureFor`. -/
theorem zagrebRatioConjectureFor_def (n : ℕ) :
    ZagrebRatioConjectureFor n = (#(zagrebClassA n) < #(zagrebClassB n)) :=
  rfl

/-- Definitional unfolding lemma for `ZagrebRatioConjecture`. -/
theorem zagrebRatioConjecture_def :
    ZagrebRatioConjecture = (∀ n : ℕ, 3 < n → ZagrebRatioConjectureFor n) :=
  rfl

/-- Conditional upper bound assuming `ZagrebRatioConjecture`: for `3 < n`,
`2 * |A_n| + |C_n| < unlabeledGraphCount n`. -/
theorem two_mul_card_zagrebClassA_add_card_zagrebClassC_lt_of_conjecture
    (hconj : ZagrebRatioConjecture) {n : ℕ} (hn : 3 < n) :
    2 * #(zagrebClassA n) + #(zagrebClassC n) < SimpleGraph.unlabeledGraphCount n := by
  have hAB : #(zagrebClassA n) < #(zagrebClassB n) := hconj n hn
  have hpart := card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC n
  omega

/-- Conditional positivity of `|B_n|` for `3 < n` assuming `ZagrebRatioConjecture`. -/
theorem card_zagrebClassB_pos_of_conjecture
    (hconj : ZagrebRatioConjecture) {n : ℕ} (hn : 3 < n) :
    0 < #(zagrebClassB n) := by
  have hAB : #(zagrebClassA n) < #(zagrebClassB n) := hconj n hn
  omega

end MainResults

end Papers.arxiv_2305_05878
