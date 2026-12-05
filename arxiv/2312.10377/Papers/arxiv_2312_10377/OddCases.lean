module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.SlopeSignature
public import Papers.arxiv_2312_10377.Bipartite

/-!
# Odd-Length Word-Representability of Gap-Word Subgraphs $S_m(n, k)$

This module formalizes the odd-length positive bounds for word-representability of the gap-word
simplified de Bruijn graphs $S_m(n, k)$ (`arXiv:2312.10377v1`) via homomorphisms into a
five-vertex rank-3 target graph, under standard Lean axioms:

1. **Five-vertex target digraph `H₃Digraph` and graph `H₃Graph`**:
   We construct the 5-vertex digraph `H₃Digraph` on `Fin 5` (`0 : R'`, `1 : B`,
   `2 : \overline{R}_2`, `3 : R_2`, `4 : G`) orienting `H₃Graph` (`isOrientationOf_H₃Digraph`),
   verify the rank-3 height condition `1 ≤ r₃ y - r₃ x ≤ 3` (`r₃_step_bounds`), and classify all
   4-vertex shortcutting paths in `H₃Digraph` (`H₃Digraph_four_path_cases`).
2. **General odd lengths `n ≥ 5`**:
   Using the bipartitions of $S^<_m(n, k)$ and $S^>_m(n, k)$ together with the 3-coloring of
   $S(n - 1, 2)$ applied to `gapWordSign`, `isWordRepresentable_subSimplifiedDeBruijnGraph_odd`
   shows that $S_m(n, k)$ is word-representable for all odd `n ≥ 5` and `k ≤ 2 * m * n`.
3. **Length `n = 3`**:
   Using an explicit partition $A_3 \cup B_3 \cup C_3$ of $A^3_m(4m, <)$ to 2-color $S^<_m(3, 4m)$
   and $S^>_m(3, 4m)$, `isWordRepresentable_subSimplifiedDeBruijnGraph_three` shows that $S_m(3, k)$
   is word-representable for all `k ≤ 4 * m`.

## Main declarations

- `H₃Digraph`, `H₃Digraph_def`, `H₃Digraph_adj`, `instDecidableRelH₃DigraphAdj`
- `H₃Graph`, `H₃Graph_def`, `H₃Graph_adj`, `instDecidableRelH₃GraphAdj`
- `isOrientationOf_H₃Digraph`, `r₃`, `r₃_def`, `r₃_step_bounds`, `H₃Digraph_four_path_cases`
- `isWordRepresentable_subSimplifiedDeBruijnGraph_odd`
- `isWordRepresentable_subSimplifiedDeBruijnGraph_three`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 4.3 (`\label{fig3}`): `H₃Digraph`, `H₃Graph`, `isOrientationOf_H₃Digraph`, `r₃`,
  `r₃_step_bounds`, `H₃Digraph_four_path_cases`.
- Section 4.3 (`\label{lemo2n}`): `isWordRepresentable_subSimplifiedDeBruijnGraph_odd`.
- Section 4.3 (`\label{lemma-6}`): `isWordRepresentable_subSimplifiedDeBruijnGraph_three`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Five-Vertex Target Digraph and Graph -/

section TargetGraphH3

/-- Five-vertex target digraph on `Fin 5` (`0 : R'`, `1 : B`, `2 : R̄₂`, `3 : R₂`, `4 : G`), with
arcs `u < v` excluding `(2, 3)`. -/
def H₃Digraph : Digraph (Fin 5) where
  Adj u v := u < v ∧ ¬ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `H₃Digraph`. -/
lemma H₃Digraph_def :
    H₃Digraph = ({ Adj := fun u v : Fin 5 ↦ u < v ∧ ¬ (u = 2 ∧ v = 3) } : Digraph (Fin 5)) :=
  rfl

/-- Adjacency characterization of `H₃Digraph`. -/
@[simp, grind =]
lemma H₃Digraph_adj {u v : Fin 5} :
    H₃Digraph.Adj u v ↔ u < v ∧ ¬ (u = 2 ∧ v = 3) :=
  Iff.rfl

/-- Decidability of adjacency in `H₃Digraph`. -/
instance instDecidableRelH₃DigraphAdj : DecidableRel H₃Digraph.Adj :=
  fun u v ↦ decidable_of_iff (u < v ∧ ¬ (u = 2 ∧ v = 3)) H₃Digraph_adj.symm

/-- Underlying five-vertex simple target graph on `Fin 5`, complete except for missing edge
`{2, 3}`. -/
def H₃Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hp ↦ h.2.2 ⟨hp.2, hp.1⟩, fun hp ↦ h.2.1 ⟨hp.2, hp.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `H₃Graph`. -/
lemma H₃Graph_def :
    H₃Graph =
      ({ Adj := fun u v : Fin 5 ↦ u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2)
         symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hp ↦ h.2.2 ⟨hp.2, hp.1⟩, fun hp ↦ h.2.1 ⟨hp.2, hp.1⟩⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph (Fin 5)) :=
  rfl

/-- Adjacency characterization of `H₃Graph`. -/
@[simp, grind =]
lemma H₃Graph_adj {u v : Fin 5} :
    H₃Graph.Adj u v ↔ u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2) :=
  Iff.rfl

/-- Decidability of adjacency in `H₃Graph`. -/
instance instDecidableRelH₃GraphAdj : DecidableRel H₃Graph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2)) H₃Graph_adj.symm

/-- `H₃Digraph` is a valid orientation of `H₃Graph`. -/
theorem isOrientationOf_H₃Digraph : H₃Digraph.IsOrientationOf H₃Graph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Rank function on `Fin 5` mapping `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 2`, `4 ↦ 3`. -/
def r₃ (x : Fin 5) : ℤ :=
  match x with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3

/-- Definitional unfolding of `r₃`. -/
lemma r₃_def (x : Fin 5) :
    r₃ x =
      match x with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 2
      | 4 => 3 :=
  rfl

@[simp, grind =] lemma r₃_zero : r₃ 0 = 0 := rfl
@[simp, grind =] lemma r₃_one : r₃ 1 = 1 := rfl
@[simp, grind =] lemma r₃_two : r₃ 2 = 2 := rfl
@[simp, grind =] lemma r₃_three : r₃ 3 = 2 := rfl
@[simp, grind =] lemma r₃_four : r₃ 4 = 3 := rfl

/-- Every arc `x → y` of `H₃Digraph` increases the rank `r₃` by `1`, `2`, or `3`. -/
theorem r₃_step_bounds ⦃x y : Fin 5⦄ (h : H₃Digraph.Adj x y) :
    1 ≤ r₃ y - r₃ x ∧ r₃ y - r₃ x ≤ 3 := by
  have hall : ∀ a b : Fin 5, H₃Digraph.Adj a b → 1 ≤ r₃ b - r₃ a ∧ r₃ b - r₃ a ≤ 3 := by
    decide
  exact hall x y h

/-- Every 4-vertex path `v₀ → v₁ → v₂ → v₃` with chord `v₀ → v₃` in `H₃Digraph` satisfies
`v₀ = 0`, `v₁ = 1`, `v₂ = 3 ∨ v₂ = 2`, and `v₃ = 4`. -/
theorem H₃Digraph_four_path_cases {v₀ v₁ v₂ v₃ : Fin 5}
    (h01 : H₃Digraph.Adj v₀ v₁) (h12 : H₃Digraph.Adj v₁ v₂)
    (h23 : H₃Digraph.Adj v₂ v₃) (h03 : H₃Digraph.Adj v₀ v₃) :
    v₀ = 0 ∧ v₁ = 1 ∧ (v₂ = 3 ∨ v₂ = 2) ∧ v₃ = 4 := by
  have hb : ∀ x : Fin 5, 0 ≤ r₃ x ∧ r₃ x ≤ 3 := by decide
  have s01 := r₃_step_bounds h01
  have s12 := r₃_step_bounds h12
  have s23 := r₃_step_bounds h23
  have s03 := r₃_step_bounds h03
  have b0 := hb v₀
  have b3 := hb v₃
  have hr0 : r₃ v₀ = 0 := by omega
  have hr1 : r₃ v₁ = 1 := by omega
  have hr2 : r₃ v₂ = 2 := by omega
  have hr3 : r₃ v₃ = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases v₀ <;> first | rfl | (revert hr0; decide)
  · fin_cases v₁ <;> first | rfl | (revert hr1; decide)
  · fin_cases v₂ <;> first | (left; rfl) | (right; rfl) | (revert hr2; decide)
  · fin_cases v₃ <;> first | rfl | (revert hr3; decide)

private lemma isWordRepresentable_of_hom_H₃Graph {V : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G →g H₃Graph)
    (hno4 : ∀ v₀ v₁ v₂ v₃ : V,
      G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₀ v₃ →
      φ v₀ = 0 → φ v₁ = 1 → (φ v₂ = 3 ∨ φ v₂ = 2) → φ v₃ = 4 → False) :
    G.IsWordRepresentable := by
  rw [SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable]
  refine ⟨φ.pullbackDigraph H₃Digraph,
    φ.isSemiTransitive_pullback_of_rank_three isOrientationOf_H₃Digraph r₃ r₃_step_bounds
      fun v₀ v₁ v₂ v₃ h01 h12 h23 h03 ↦ False.elim ?_⟩
  obtain ⟨hv0, hv1, hv2, hv3⟩ := H₃Digraph_four_path_cases h01.2 h12.2 h23.2 h03.2
  exact hno4 v₀ v₁ v₂ v₃ h01.1 h12.1 h23.1 h03.1 hv0 hv1 hv2 hv3

end TargetGraphH3

/-! ### 2. Shared De Bruijn and Binary Signature Helpers -/

section SharedHelpers

private lemma isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k (m n : ℕ) (hn : 1 ≤ n) :
    (subSimplifiedDeBruijnGraph m n 0).IsWordRepresentable := by
  refine ⟨1, le_rfl, [], fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
    exact Fin.elim0 (u.1.val[0]'(by rw [u.1.length_val]; omega))

private lemma deBruijnVertex_eq_of_take_eq_of_drop_eq {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {u v : DeBruijnVertex α n}
    (ht : u.val.take (n - 1) = v.val.take (n - 1)) (hd : u.val.drop 1 = v.val.drop 1) :
    u = v := by
  apply DeBruijnVertex.ext
  apply List.ext_getElem (by rw [u.length_val, v.length_val])
  intro i hi _
  rw [u.length_val] at hi
  by_cases hi' : i < n - 1
  · have hg := congrArg (fun l : List α ↦ l[i]?) ht
    have hu1 : (u.val.take (n - 1))[i]? = some (u.val[i]'(by rw [u.length_val]; omega)) := by
      rw [List.getElem?_take_of_lt hi', List.getElem?_eq_getElem (by rw [u.length_val]; omega)]
    have hv1 : (v.val.take (n - 1))[i]? = some (v.val[i]'(by rw [v.length_val]; omega)) := by
      rw [List.getElem?_take_of_lt hi', List.getElem?_eq_getElem (by rw [v.length_val]; omega)]
    rw [hu1, hv1, Option.some.injEq] at hg
    exact hg
  · have hieq : i = n - 1 := by omega
    subst hieq
    have hg := congrArg (fun l : List α ↦ l[n - 2]?) hd
    have hu1 :
        (u.val.drop 1)[n - 2]? = some (u.val[1 + (n - 2)]'(by rw [u.length_val]; omega)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [u.length_val]; omega)]
    have hv1 :
        (v.val.drop 1)[n - 2]? = some (v.val[1 + (n - 2)]'(by rw [v.length_val]; omega)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [v.length_val]; omega)]
    rw [hu1, hv1, Option.some.injEq] at hg
    have hidx : 1 + (n - 2) = n - 1 := by omega
    simpa only [hidx] using hg

private lemma gapWordSign_getElem_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : GapWordVertex m n k} (h : DeBruijnAdj (gapWordSign u) (gapWordSign v))
    {i : ℕ} (hi : i < n - 2) :
    (gapWordSign u).val[i + 1]'(by rw [DeBruijnVertex.length_val]; omega) =
      (gapWordSign v).val[i]'(by rw [DeBruijnVertex.length_val]; omega) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at h
  have hg := congrArg (fun l : List (Fin 2) ↦ l[i]?) h
  have hu1 : ((gapWordSign u).val.drop 1)[i]? =
      some ((gapWordSign u).val[1 + i]'(by rw [DeBruijnVertex.length_val]; omega)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [DeBruijnVertex.length_val]; omega)]
  have hv1 : ((gapWordSign v).val.take (n - 1 - 1))[i]? =
      some ((gapWordSign v).val[i]'(by rw [DeBruijnVertex.length_val]; omega)) := by
    rw [List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by rw [DeBruijnVertex.length_val]; omega)]
  rw [hu1, hv1, Option.some.injEq] at hg
  have hidx : i + 1 = 1 + i := by omega
  simpa only [hidx] using hg

private lemma not_mem_inc_and_dec {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (u : GapWordVertex m n k) : ¬ (u ∈ incGapWordSet m n k ∧ u ∈ decGapWordSet m n k) := by
  rintro ⟨hu, hd⟩
  rw [mem_incGapWordSet, isIncGapWord_iff] at hu
  rw [mem_decGapWordSet, isDecGapWord_iff] at hd
  have h1 := hu 0 (by rw [u.1.length_val]; omega)
  have h2 := hd 0 (by rw [u.1.length_val]; omega)
  omega

private lemma not_adj_inc_dec {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {u v : GapWordVertex m n k} (hu : u ∈ incGapWordSet m n k) (hv : v ∈ decGapWordSet m n k) :
    ¬ (subSimplifiedDeBruijnGraph m n k).Adj u v := by
  intro hadj
  have hinc := (isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu
  have hdec := (isDecGapWord_iff_forall_gapWordSign_eq_zero hm v).mp hv
  rcases tau_adj_cases (by omega : 2 ≤ n) hadj with ⟨_, huv⟩ | ⟨_, hvu⟩
  · have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) huv (i := 0) (by omega)
    have h1 : (gapWordSign u).val[1]'(by rw [DeBruijnVertex.length_val]; omega) = 1 :=
      hinc _ (List.getElem_mem _)
    have h0 : (gapWordSign v).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = 0 :=
      hdec _ (List.getElem_mem _)
    rw [h1, h0] at heq
    exact absurd heq (by decide)
  · have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) hvu (i := 0) (by omega)
    have h0 : (gapWordSign v).val[1]'(by rw [DeBruijnVertex.length_val]; omega) = 0 :=
      hdec _ (List.getElem_mem _)
    have h1 : (gapWordSign u).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = 1 :=
      hinc _ (List.getElem_mem _)
    rw [h0, h1] at heq
    exact absurd heq (by decide)

private lemma forall_eq_const_of_deBruijnAdj_self {α : Type*} {L : ℕ} (hL : 1 ≤ L)
    {w : DeBruijnVertex α L} (h : DeBruijnAdj w w) (i : ℕ) (hi : i < L) :
    w.val[i]'(by rw [w.length_val]; exact hi) =
      w.val[0]'(by rw [w.length_val]; omega) := by
  rw [deBruijnAdj_iff_drop_eq_take hL] at h
  induction i with
  | zero => rfl
  | succ i ih =>
    have hg := congrArg (fun l : List α ↦ l[i]?) h
    have hl1 : i < (w.val.drop 1).length := by simp [w.length_val]; omega
    have hl2 : i < (w.val.take (L - 1)).length := by simp [w.length_val]; omega
    simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
      List.getElem_drop, List.getElem_take, Option.some.injEq] at hg
    have hidx : w.val[i + 1]'(by rw [w.length_val]; exact hi) =
        w.val[1 + i]'(by rw [w.length_val]; omega) := by
      congr 1; omega
    exact (hidx.trans hg).trans (ih (by omega))

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma fin_five_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma inc_dec_of_gapWordSign_eq_of_adj {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {u v : GapWordVertex m n k}
    (hadj : (subSimplifiedDeBruijnGraph m n k).Adj u v) (heq : gapWordSign u = gapWordSign v) :
    (u ∈ incGapWordSet m n k ∧ v ∈ incGapWordSet m n k) ∨
      (u ∈ decGapWordSet m n k ∧ v ∈ decGapWordSet m n k) := by
  have hself : DeBruijnAdj (gapWordSign u) (gapWordSign u) := by
    rcases tau_adj_cases hn hadj with ⟨_, h⟩ | ⟨_, h⟩
    · rwa [← heq] at h
    · rwa [← heq] at h
  have hconst : ∀ i, (hi : i < n - 1) →
      (gapWordSign u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
        (gapWordSign u).val[0]'(by rw [DeBruijnVertex.length_val]; omega) :=
    forall_eq_const_of_deBruijnAdj_self (by omega) hself
  rcases fin_two_cases ((gapWordSign u).val[0]'(by rw [DeBruijnVertex.length_val]; omega)) with
      h0 | h0
  · right
    have hall : ∀ x ∈ (gapWordSign u).val, x = 0 := by
      rw [List.forall_mem_iff_getElem]
      intro i hi
      rw [DeBruijnVertex.length_val] at hi
      exact (hconst i hi).trans h0
    have hu : u ∈ decGapWordSet m n k :=
      mem_decGapWordSet.mpr ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mpr hall)
    have hv : v ∈ decGapWordSet m n k :=
      mem_decGapWordSet.mpr ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm v).mpr
        (by simpa [heq] using hall))
    exact ⟨hu, hv⟩
  · left
    have hall : ∀ x ∈ (gapWordSign u).val, x = 1 := by
      rw [List.forall_mem_iff_getElem]
      intro i hi
      rw [DeBruijnVertex.length_val] at hi
      exact (hconst i hi).trans h0
    have hu : u ∈ incGapWordSet m n k :=
      mem_incGapWordSet.mpr ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mpr hall)
    have hv : v ∈ incGapWordSet m n k :=
      mem_incGapWordSet.mpr ((isIncGapWord_iff_forall_gapWordSign_eq_one hm v).mpr
        (by simpa [heq] using hall))
    exact ⟨hu, hv⟩

end SharedHelpers

/-! ### 3. Odd Lengths `n ≥ 5` -/

section OddLengthsGeFive

private def fOdd {m n k : ℕ}
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2))
    (u : GapWordVertex m n k) : Fin 5 :=
  let cDec := cInc.comp (incDecIso m n k).symm.toHom
  if hu : u ∈ incGapWordSet m n k then
    if cInc ⟨u, hu⟩ = 1 then 3 else 0
  else if hd : u ∈ decGapWordSet m n k then
    if cDec ⟨u, hd⟩ = 1 then 2 else 0
  else
    let c := binaryWordColor (gapWordSign u).val
    if c = S0Color.red then 0
    else if c = S0Color.blue then 1
    else 4

private lemma fOdd_eq_three_iff {m n k : ℕ}
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) (u : GapWordVertex m n k) :
    fOdd cInc u = 3 ↔ ∃ hu : u ∈ incGapWordSet m n k, cInc ⟨u, hu⟩ = 1 := by
  dsimp only [fOdd]
  split_ifs with hu h1 hd h2 hr hb
  · exact ⟨fun _ ↦ ⟨hu, h1⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hc⟩ ↦ absurd hc h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩

private lemma fOdd_eq_two_iff {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) (u : GapWordVertex m n k) :
    fOdd cInc u = 2 ↔
      ∃ hd : u ∈ decGapWordSet m n k,
        (cInc.comp (incDecIso m n k).symm.toHom) ⟨u, hd⟩ = 1 := by
  dsimp only [fOdd]
  split_ifs with hu h1 hd h2 hr hb
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd ⟨hu, hd'⟩
      (not_mem_inc_and_dec hm hn u)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd ⟨hu, hd'⟩
      (not_mem_inc_and_dec hm hn u)⟩
  · exact ⟨fun _ ↦ ⟨hd, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hc⟩ ↦ absurd hc h2⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd hd' hd⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd hd' hd⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd hd' hd⟩

private lemma binaryWordColor_gapWordSign_red_of_inc {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ho : Odd n) {u : GapWordVertex m n k} (hu : u ∈ incGapWordSet m n k) :
    binaryWordColor (gapWordSign u).val = S0Color.red := by
  have he : Even (n - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  have he1 : IsEOne (gapWordSign u).val :=
    (isIncGapWord_iff_isEOne_gapWordSign hm hn ho u).mp (mem_incGapWordSet.mp hu)
  have hred : HasEvenRed (gapWordSign u).val :=
    .inr ⟨(gapWordSign u).val, [], (List.append_nil _).symm, he1, .inl rfl⟩
  rw [← simplifiedDeBruijnTwoColoring_apply (n - 1)]
  exact (simplifiedDeBruijnTwoColoring_eq_red_iff_even he (by omega) _).mpr hred

private lemma binaryWordColor_gapWordSign_red_of_dec {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ho : Odd n) {u : GapWordVertex m n k} (hd : u ∈ decGapWordSet m n k) :
    binaryWordColor (gapWordSign u).val = S0Color.red := by
  have he : Even (n - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  have he0 : IsEZero (gapWordSign u).val :=
    (isDecGapWord_iff_isEZero_gapWordSign hm hn ho u).mp (mem_decGapWordSet.mp hd)
  have hred : HasEvenRed (gapWordSign u).val :=
    .inl ⟨(gapWordSign u).val, [], (List.append_nil _).symm, he0, .inl rfl⟩
  rw [← simplifiedDeBruijnTwoColoring_apply (n - 1)]
  exact (simplifiedDeBruijnTwoColoring_eq_red_iff_even he (by omega) _).mpr hred

private lemma fOdd_eq_one_iff {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) (u : GapWordVertex m n k) :
    fOdd cInc u = 1 ↔ binaryWordColor (gapWordSign u).val = S0Color.blue := by
  dsimp only [fOdd]
  split_ifs with hu h1 hd h2 hr hb
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_inc hm hn ho hu).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_inc hm hn ho hu).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_dec hm hn ho hd).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_dec hm hn ho hd).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hr.symm.trans h) (by decide)⟩
  · exact ⟨fun _ ↦ hb, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hb⟩

private lemma fOdd_eq_four_iff {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) (u : GapWordVertex m n k) :
    fOdd cInc u = 4 ↔ binaryWordColor (gapWordSign u).val = S0Color.green := by
  dsimp only [fOdd]
  split_ifs with hu h1 hd h2 hr hb
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_inc hm hn ho hu).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_inc hm hn ho hu).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_dec hm hn ho hd).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((binaryWordColor_gapWordSign_red_of_dec hm hn ho hd).symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hr.symm.trans h) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hb.symm.trans h) (by decide)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases fin_three_cases (binaryWordColor (gapWordSign u).val) with hc | hc | hc
    · exact absurd hc hr
    · exact absurd hc hb
    · exact hc

private lemma binaryWordColor_eq_of_fOdd_eq {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) {u v : GapWordVertex m n k}
    (heq : fOdd cInc u = fOdd cInc v) :
    binaryWordColor (gapWordSign u).val = binaryWordColor (gapWordSign v).val := by
  have hcol : ∀ w : GapWordVertex m n k,
      (fOdd cInc w = 1 → binaryWordColor (gapWordSign w).val = S0Color.blue) ∧
      (fOdd cInc w = 4 → binaryWordColor (gapWordSign w).val = S0Color.green) ∧
      (fOdd cInc w ≠ 1 → fOdd cInc w ≠ 4 →
        binaryWordColor (gapWordSign w).val = S0Color.red) := by
    intro w
    refine ⟨(fOdd_eq_one_iff hm hn ho cInc w).mp, (fOdd_eq_four_iff hm hn ho cInc w).mp, ?_⟩
    intro hne1 hne4
    rcases fin_three_cases (binaryWordColor (gapWordSign w).val) with hc | hc | hc
    · exact hc
    · exact absurd ((fOdd_eq_one_iff hm hn ho cInc w).mpr hc) hne1
    · exact absurd ((fOdd_eq_four_iff hm hn ho cInc w).mpr hc) hne4
  by_cases h1 : fOdd cInc u = 1
  · exact ((hcol u).1 h1).trans ((hcol v).1 (heq.symm.trans h1)).symm
  · by_cases h4 : fOdd cInc u = 4
    · exact ((hcol u).2.1 h4).trans ((hcol v).2.1 (heq.symm.trans h4)).symm
    · exact ((hcol u).2.2 h1 h4).trans
        ((hcol v).2.2 (fun h ↦ h1 (heq.trans h)) (fun h ↦ h4 (heq.trans h))).symm

private def fOddHom {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2)) :
    subSimplifiedDeBruijnGraph m n k →g H₃Graph where
  toFun := fOdd cInc
  map_rel' {u v} hadj := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      by_cases hsign : gapWordSign u = gapWordSign v
      · rcases inc_dec_of_gapWordSign_eq_of_adj hm (by omega) hadj hsign with
            ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hne : cInc ⟨u, hu⟩ ≠ cInc ⟨v, hv⟩ := cInc.valid (by simpa using hadj)
          have hfu : fOdd cInc u = if cInc ⟨u, hu⟩ = 1 then 3 else 0 := by
            simp only [fOdd, hu, ↓reduceDIte]
          have hfv : fOdd cInc v = if cInc ⟨v, hv⟩ = 1 then 3 else 0 := by
            simp only [fOdd, hv, ↓reduceDIte]
          rw [hfu, hfv] at heq
          rcases fin_two_cases (cInc ⟨u, hu⟩) with hcu | hcu <;>
            rcases fin_two_cases (cInc ⟨v, hv⟩) with hcv | hcv <;> simp_all
        · let cDec := cInc.comp (incDecIso m n k).symm.toHom
          have hne : cDec ⟨u, hu⟩ ≠ cDec ⟨v, hv⟩ := cDec.map_rel (by simpa using hadj :
            (decSimplifiedDeBruijnGraph m n k).Adj ⟨u, hu⟩ ⟨v, hv⟩)
          have hnu : u ∉ incGapWordSet m n k := fun hi ↦
            not_mem_inc_and_dec hm (by omega) u ⟨hi, hu⟩
          have hnv : v ∉ incGapWordSet m n k := fun hi ↦
            not_mem_inc_and_dec hm (by omega) v ⟨hi, hv⟩
          have hfu : fOdd cInc u = if cDec ⟨u, hu⟩ = 1 then 2 else 0 := by
            simp only [fOdd, hnu, hu, ↓reduceDIte, cDec]
          have hfv : fOdd cInc v = if cDec ⟨v, hv⟩ = 1 then 2 else 0 := by
            simp only [fOdd, hnv, hv, ↓reduceDIte, cDec]
          rw [hfu, hfv] at heq
          rcases fin_two_cases (cDec ⟨u, hu⟩) with hcu | hcu <;>
            rcases fin_two_cases (cDec ⟨v, hv⟩) with hcv | hcv <;> simp_all
      · have hadj_s :
            (simplifiedDeBruijnGraph (Fin 2) (n - 1)).Adj (gapWordSign u) (gapWordSign v) := by
          rw [simplifiedDeBruijnGraph_adj]
          exact ⟨hsign, (tau_adj_cases (by omega : 2 ≤ n) hadj).imp (fun h ↦ h.2) (fun h ↦ h.2)⟩
        have hcol_ne := (simplifiedDeBruijnTwoColoring (n - 1)).valid hadj_s
        simp only [simplifiedDeBruijnTwoColoring_apply] at hcol_ne
        exact hcol_ne (binaryWordColor_eq_of_fOdd_eq hm hn ho cInc heq)
    · rintro ⟨hu2, hv3⟩
      obtain ⟨hd, _⟩ := (fOdd_eq_two_iff hm (by omega) cInc u).mp hu2
      obtain ⟨hi, _⟩ := (fOdd_eq_three_iff cInc v).mp hv3
      exact not_adj_inc_dec hm hn hi hd hadj.symm
    · rintro ⟨hu3, hv2⟩
      obtain ⟨hi, _⟩ := (fOdd_eq_three_iff cInc u).mp hu3
      obtain ⟨hd, _⟩ := (fOdd_eq_two_iff hm (by omega) cInc v).mp hv2
      exact not_adj_inc_dec hm hn hi hd hadj

private lemma hasEvenBlue_head_and_exists_ne_one {w : List (Fin 2)} (hpos : 0 < w.length)
    (he : Even w.length) (hb : HasEvenBlue w) :
    w[0]'hpos = 1 ∧ ∃ i, ∃ (hi : i < w.length), w[i]'hi ≠ 1 := by
  have hhd : w.head? = some 1 := by
    rcases hb with ⟨u, s, rfl, hu, _⟩ | ⟨u, s, rfl, hu, _⟩ <;> exact isAOne_append_left hu.isAOne
  have h0 : w[0]'hpos = 1 := by
    have hq := List.head?_eq_some_iff.mp hhd
    rcases hq with ⟨t, ht⟩
    simp [ht]
  refine ⟨h0, ?_⟩
  by_contra! hall
  have he1 : IsEOne w := ⟨hpos, he, fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hall i hi⟩
  have hred : HasEvenRed w := .inr ⟨w, [], (List.append_nil w).symm, he1, .inl rfl⟩
  exact not_hasEvenRed_and_hasEvenBlue w ⟨hred, hb⟩

private lemma hasEvenGreen_head_and_exists_ne_zero {w : List (Fin 2)} (hpos : 0 < w.length)
    (he : Even w.length) (hg : HasEvenGreen w) :
    w[0]'hpos = 0 ∧ ∃ i, ∃ (hi : i < w.length), w[i]'hi ≠ 0 := by
  have hhd : w.head? = some 0 := by
    rcases hg with ⟨u, s, rfl, hu, _⟩ | ⟨u, s, rfl, hu, _⟩ <;> exact isAZero_append_left hu.isAZero
  have h0 : w[0]'hpos = 0 := by
    have hq := List.head?_eq_some_iff.mp hhd
    rcases hq with ⟨t, ht⟩
    simp [ht]
  refine ⟨h0, ?_⟩
  by_contra! hall
  have he0 : IsEZero w := ⟨hpos, he, fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hall i hi⟩
  have hred : HasEvenRed w := .inl ⟨w, [], (List.append_nil w).symm, he0, .inl rfl⟩
  exact not_hasEvenRed_and_hasEvenGreen w ⟨hred, hg⟩

private lemma fOddHom_no_shortcut_inc {m n k : ℕ} (hm : 1 ≤ m) (hn : 5 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2))
    {v₀ v₁ v₂ v₃ : GapWordVertex m n k}
    (h01 : (subSimplifiedDeBruijnGraph m n k).Adj v₀ v₁)
    (h12 : (subSimplifiedDeBruijnGraph m n k).Adj v₁ v₂)
    (h23 : (subSimplifiedDeBruijnGraph m n k).Adj v₂ v₃)
    (h03 : (subSimplifiedDeBruijnGraph m n k).Adj v₀ v₃)
    (hf0 : fOdd cInc v₀ = 0) (hf1 : fOdd cInc v₁ = 1)
    (hf2 : fOdd cInc v₂ = 3) (hf3 : fOdd cInc v₃ = 4) : False := by
  have he : Even (n - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  obtain ⟨hv2_inc, _⟩ := (fOdd_eq_three_iff cInc v₂).mp hf2
  have hv2_sign : ∀ i, (hi : i < n - 1) →
      (gapWordSign v₂).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 1 :=
    fun i hi ↦ ((isIncGapWord_iff_forall_gapWordSign_eq_one hm v₂).mp hv2_inc) _
      (List.getElem_mem _)
  have hb1 : HasEvenBlue (gapWordSign v₁).val := by
    rw [← simplifiedDeBruijnTwoColoring_eq_blue_iff_even he (by omega) (gapWordSign v₁),
      simplifiedDeBruijnTwoColoring_apply]
    exact (fOdd_eq_one_iff hm (by omega) ho cInc v₁).mp hf1
  obtain ⟨hv1_0, i1, hi1, hne1⟩ :=
    hasEvenBlue_head_and_exists_ne_one (by rw [DeBruijnVertex.length_val]; omega)
      (by simpa [DeBruijnVertex.length_val] using he) hb1
  have hv1_shift : DeBruijnAdj v₂.1 v₁.1 ∧ DeBruijnAdj (gapWordSign v₂) (gapWordSign v₁) := by
    rcases tau_adj_cases (by omega : 2 ≤ n) h12 with ⟨_, h12s⟩ | h21
    · exfalso
      rw [DeBruijnVertex.length_val] at hi1
      rcases eq_or_lt_of_le (Nat.zero_le i1) with h0 | hpos
      · subst h0; exact hne1 hv1_0
      · have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) h12s (i := i1 - 1) (by omega)
        have hidx : i1 - 1 + 1 = i1 := by omega
        simp only [hidx] at heq
        exact hne1 (heq.trans (hv2_sign (i1 - 1) (by omega)))
    · exact h21
  have hv1_init : ∀ i, (hi : i < n - 2) →
      (gapWordSign v₁).val[i]'(by rw [DeBruijnVertex.length_val]; omega) = 1 := fun i hi ↦
    ((gapWordSign_getElem_of_deBruijnAdj (by omega) hv1_shift.2 hi).symm.trans
      (hv2_sign (i + 1) (by omega)))
  have hv1_last : (gapWordSign v₁).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega) = 0 := by
    rw [DeBruijnVertex.length_val] at hi1
    have hieq : i1 = n - 2 := by
      by_contra hne
      exact hne1 (hv1_init i1 (by omega))
    subst hieq
    rcases fin_two_cases ((gapWordSign v₁).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega))
        with hx | hx
    · exact hx
    · exact absurd hx hne1
  have hg3 : HasEvenGreen (gapWordSign v₃).val := by
    rw [← simplifiedDeBruijnTwoColoring_eq_green_iff_even he (by omega) (gapWordSign v₃),
      simplifiedDeBruijnTwoColoring_apply]
    exact (fOdd_eq_four_iff hm (by omega) ho cInc v₃).mp hf3
  obtain ⟨hv3_0, -⟩ :=
    hasEvenGreen_head_and_exists_ne_zero (by rw [DeBruijnVertex.length_val]; omega)
      (by simpa [DeBruijnVertex.length_val] using he) hg3
  have hv3_shift : DeBruijnAdj v₃.1 v₂.1 ∧ DeBruijnAdj (gapWordSign v₃) (gapWordSign v₂) := by
    rcases tau_adj_cases (by omega : 2 ≤ n) h23 with ⟨_, h23s⟩ | h32
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) h23s (i := 0) (by omega)
      rw [hv2_sign 1 (by omega), hv3_0] at heq
      exact absurd heq (by decide)
    · exact h32
  have hv3_tail : ∀ i, (hi : i < n - 2) →
      (gapWordSign v₃).val[i + 1]'(by rw [DeBruijnVertex.length_val]; omega) = 1 := fun i hi ↦
    (gapWordSign_getElem_of_deBruijnAdj (by omega) hv3_shift.2 hi).trans (hv2_sign i (by omega))
  rcases tau_adj_cases (by omega : 2 ≤ n) h03 with ⟨_, h03s⟩ | ⟨h30, h30s⟩ <;>
    rcases tau_adj_cases (by omega : 2 ≤ n) h01 with ⟨h01d, h01s⟩ | ⟨_, h10s⟩
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h03s (i := 0) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h01s (i := 0) (by omega)
    rw [hv3_0] at ha
    rw [hv1_init 0 (by omega)] at hb
    exact absurd (ha.symm.trans hb) (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h03s (i := 0) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h10s (i := 1) (by omega)
    simp only [Nat.zero_add] at ha
    rw [hv3_0] at ha
    rw [hv1_init 2 (by omega)] at hb
    exact absurd (ha.symm.trans hb.symm) (by decide)
  · have ht : v₀.1.val.take (n - 1) = v₂.1.val.take (n - 1) := by
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h30
      have h32d := hv3_shift.1
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h32d
      exact h30.symm.trans h32d
    have hd : v₀.1.val.drop 1 = v₂.1.val.drop 1 := by
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h01d
      have h21d := hv1_shift.1
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h21d
      exact h01d.trans h21d.symm
    have hv02 : v₀ = v₂ :=
      Subtype.ext (deBruijnVertex_eq_of_take_eq_of_drop_eq (by omega) ht hd)
    rw [hv02, hf2] at hf0
    exact absurd hf0 (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h30s (i := n - 3) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h10s (i := n - 3) (by omega)
    have hidx : n - 3 + 1 = n - 2 := by omega
    simp only [hidx] at ha hb
    have hv3_pen :
        (gapWordSign v₃).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega) = 1 := by
      simpa only [hidx] using hv3_tail (n - 3) (by omega)
    rw [hv3_pen] at ha
    rw [hv1_last] at hb
    exact absurd (ha.trans hb.symm) (by decide)

private lemma fOddHom_no_shortcut_dec {m n k : ℕ} (hm : 1 ≤ m) (hn : 5 ≤ n) (ho : Odd n)
    (cInc : (incSimplifiedDeBruijnGraph m n k).Coloring (Fin 2))
    {v₀ v₁ v₂ v₃ : GapWordVertex m n k}
    (h01 : (subSimplifiedDeBruijnGraph m n k).Adj v₀ v₁)
    (h12 : (subSimplifiedDeBruijnGraph m n k).Adj v₁ v₂)
    (h23 : (subSimplifiedDeBruijnGraph m n k).Adj v₂ v₃)
    (h03 : (subSimplifiedDeBruijnGraph m n k).Adj v₀ v₃)
    (hf0 : fOdd cInc v₀ = 0) (hf1 : fOdd cInc v₁ = 1)
    (hf2 : fOdd cInc v₂ = 2) (hf3 : fOdd cInc v₃ = 4) : False := by
  have he : Even (n - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  obtain ⟨hv2_dec, _⟩ := (fOdd_eq_two_iff hm (by omega) cInc v₂).mp hf2
  have hv2_sign : ∀ i, (hi : i < n - 1) →
      (gapWordSign v₂).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = 0 :=
    fun i hi ↦ ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm v₂).mp hv2_dec) _
      (List.getElem_mem _)
  have hb1 : HasEvenBlue (gapWordSign v₁).val := by
    rw [← simplifiedDeBruijnTwoColoring_eq_blue_iff_even he (by omega) (gapWordSign v₁),
      simplifiedDeBruijnTwoColoring_apply]
    exact (fOdd_eq_one_iff hm (by omega) ho cInc v₁).mp hf1
  obtain ⟨hv1_0, -⟩ :=
    hasEvenBlue_head_and_exists_ne_one (by rw [DeBruijnVertex.length_val]; omega)
      (by simpa [DeBruijnVertex.length_val] using he) hb1
  have hv1_shift : DeBruijnAdj v₁.1 v₂.1 ∧ DeBruijnAdj (gapWordSign v₁) (gapWordSign v₂) := by
    rcases tau_adj_cases (by omega : 2 ≤ n) h12 with h12 | ⟨_, h21s⟩
    · exact h12
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) h21s (i := 0) (by omega)
      rw [hv2_sign 1 (by omega), hv1_0] at heq
      exact absurd heq (by decide)
  have hv1_tail : ∀ i, (hi : i < n - 2) →
      (gapWordSign v₁).val[i + 1]'(by rw [DeBruijnVertex.length_val]; omega) = 0 := fun i hi ↦
    (gapWordSign_getElem_of_deBruijnAdj (by omega) hv1_shift.2 hi).trans (hv2_sign i (by omega))
  have hg3 : HasEvenGreen (gapWordSign v₃).val := by
    rw [← simplifiedDeBruijnTwoColoring_eq_green_iff_even he (by omega) (gapWordSign v₃),
      simplifiedDeBruijnTwoColoring_apply]
    exact (fOdd_eq_four_iff hm (by omega) ho cInc v₃).mp hf3
  obtain ⟨hv3_0, i3, hi3, hne3⟩ :=
    hasEvenGreen_head_and_exists_ne_zero (by rw [DeBruijnVertex.length_val]; omega)
      (by simpa [DeBruijnVertex.length_val] using he) hg3
  have hv3_shift : DeBruijnAdj v₂.1 v₃.1 ∧ DeBruijnAdj (gapWordSign v₂) (gapWordSign v₃) := by
    rcases tau_adj_cases (by omega : 2 ≤ n) h23 with h23 | ⟨_, h32s⟩
    · exact h23
    · exfalso
      rw [DeBruijnVertex.length_val] at hi3
      rcases eq_or_lt_of_le (Nat.zero_le i3) with h0 | hpos
      · subst h0; exact hne3 hv3_0
      · have heq := gapWordSign_getElem_of_deBruijnAdj (by omega) h32s (i := i3 - 1) (by omega)
        have hidx : i3 - 1 + 1 = i3 := by omega
        simp only [hidx] at heq
        exact hne3 (heq.trans (hv2_sign (i3 - 1) (by omega)))
  have hv3_init : ∀ i, (hi : i < n - 2) →
      (gapWordSign v₃).val[i]'(by rw [DeBruijnVertex.length_val]; omega) = 0 := fun i hi ↦
    ((gapWordSign_getElem_of_deBruijnAdj (by omega) hv3_shift.2 hi).symm.trans
      (hv2_sign (i + 1) (by omega)))
  have hv3_last : (gapWordSign v₃).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega) = 1 := by
    rw [DeBruijnVertex.length_val] at hi3
    have hieq : i3 = n - 2 := by
      by_contra hne
      exact hne3 (hv3_init i3 (by omega))
    subst hieq
    rcases fin_two_cases ((gapWordSign v₃).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega))
        with hx | hx
    · exact absurd hx hne3
    · exact hx
  rcases tau_adj_cases (by omega : 2 ≤ n) h01 with ⟨_, h01s⟩ | ⟨h10, h10s⟩ <;>
    rcases tau_adj_cases (by omega : 2 ≤ n) h03 with ⟨h03d, h03s⟩ | ⟨_, h30s⟩
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h01s (i := 0) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h03s (i := 0) (by omega)
    rw [hv1_0] at ha
    rw [hv3_init 0 (by omega)] at hb
    exact absurd (ha.symm.trans hb) (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h01s (i := 0) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h30s (i := 1) (by omega)
    simp only [Nat.zero_add] at ha
    rw [hv1_0] at ha
    rw [hv3_init 2 (by omega)] at hb
    exact absurd (ha.symm.trans hb.symm) (by decide)
  · have ht : v₀.1.val.take (n - 1) = v₂.1.val.take (n - 1) := by
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h10
      have h12d := hv1_shift.1
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h12d
      exact h10.symm.trans h12d
    have hd : v₀.1.val.drop 1 = v₂.1.val.drop 1 := by
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h03d
      have h23d := hv3_shift.1
      rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h23d
      exact h03d.trans h23d.symm
    have hv02 : v₀ = v₂ :=
      Subtype.ext (deBruijnVertex_eq_of_take_eq_of_drop_eq (by omega) ht hd)
    rw [hv02, hf2] at hf0
    exact absurd hf0 (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by omega) h10s (i := n - 3) (by omega)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by omega) h30s (i := n - 3) (by omega)
    have hidx : n - 3 + 1 = n - 2 := by omega
    simp only [hidx] at ha hb
    have hv1_pen :
        (gapWordSign v₁).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega) = 0 := by
      simpa only [hidx] using hv1_tail (n - 3) (by omega)
    rw [hv1_pen] at ha
    rw [hv3_last] at hb
    exact absurd (ha.trans hb.symm) (by decide)

/-- For every odd `n ≥ 5` and `k ≤ 2 * m * n`, the gap-word graph $S_m(n, k)$ is
word-representable. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_odd {m n k : ℕ}
    (ho : Odd n) (hn : 5 ≤ n) (hk : k ≤ 2 * m * n) :
    (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable := by
  by_cases hk0 : k = 0
  · subst hk0
    exact isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k m n (by omega)
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.mul_zero, Nat.zero_mul] at hk
    omega
  obtain ⟨cInc⟩ := isBipartite_incSimplifiedDeBruijnGraph (m := m) (n := n) (k := k) (by omega) hk
  refine isWordRepresentable_of_hom_H₃Graph (fOddHom hm (by omega) ho cInc) ?_
  intro v₀ v₁ v₂ v₃ h01 h12 h23 h03 hf0 hf1 hf2 hf3
  rcases hf2 with hf2 | hf2
  · exact fOddHom_no_shortcut_inc hm hn ho cInc h01 h12 h23 h03 hf0 hf1 hf2 hf3
  · exact fOddHom_no_shortcut_dec hm hn ho cInc h01 h12 h23 h03 hf0 hf1 hf2 hf3

end OddLengthsGeFive

/-! ### 4. Length `n = 3` -/

section LengthThree

private def incThreeA (m : ℕ) : Set (incGapWordSet m 3 (4 * m)) :=
  { u | (u.1.1.val[0]'(by simp)).val < m ∧ 3 * m ≤ (u.1.1.val[2]'(by simp)).val }

private def incThreeB (m : ℕ) : Set (incGapWordSet m 3 (4 * m)) :=
  { u | m ≤ (u.1.1.val[0]'(by simp)).val ∧ 3 * m ≤ (u.1.1.val[2]'(by simp)).val }

private def incThreeC (m : ℕ) : Set (incGapWordSet m 3 (4 * m)) :=
  { u | (u.1.1.val[0]'(by simp)).val < m ∧ (u.1.1.val[2]'(by simp)).val < 3 * m }

private lemma mem_incThreeC_iff {m : ℕ} (u : incGapWordSet m 3 (4 * m)) :
    u ∈ incThreeC m ↔ (u.1.1.val[2]'(by simp)).val < 3 * m := by
  refine ⟨fun h ↦ h.2, fun h2 ↦ ⟨?_, h2⟩⟩
  have hcum := u.2.getElem_add_mul_le (i := 0) (j := 2) (by omega) (by simp)
  omega

private instance instDecidableMemIncThreeC (m : ℕ) : DecidablePred (· ∈ incThreeC m) :=
  fun u ↦ decidable_of_iff ((u.1.1.val[2]'(by simp)).val < 3 * m) (mem_incThreeC_iff u).symm

private lemma incThree_partition {m : ℕ} (u : incGapWordSet m 3 (4 * m)) :
    u ∈ incThreeA m ∨ u ∈ incThreeB m ∨ u ∈ incThreeC m := by
  by_cases h0 : (u.1.1.val[0]'(by simp)).val < m
  · by_cases h2 : 3 * m ≤ (u.1.1.val[2]'(by simp)).val
    · exact .inl ⟨h0, h2⟩
    · exact .inr (.inr ⟨h0, by omega⟩)
  · right; left
    have hcum := u.2.getElem_add_mul_le (i := 0) (j := 2) (by omega) (by simp)
    exact ⟨by omega, by omega⟩

private lemma incThree_adj_ends {m : ℕ} {a b : incGapWordSet m 3 (4 * m)}
    (hab : DeBruijnAdj a.1.1 b.1.1) : a ∈ incThreeC m ∧ b ∈ incThreeB m := by
  rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at hab
  have ha1 : (a.1.1.val.drop 1)[0]? = some (a.1.1.val[1]'(by simp)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp)]
  have hb0' : (b.1.1.val.take 2)[0]? = some (b.1.1.val[0]'(by simp)) := by
    rw [List.getElem?_take_of_lt (by decide), List.getElem?_eq_getElem (by simp)]
  have ha2 : (a.1.1.val.drop 1)[1]? = some (a.1.1.val[2]'(by simp)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp)]
  have hb1' : (b.1.1.val.take 2)[1]? = some (b.1.1.val[1]'(by simp)) := by
    rw [List.getElem?_take_of_lt (by decide), List.getElem?_eq_getElem (by simp)]
  have h10 : (a.1.1.val[1]'(by simp)).val = (b.1.1.val[0]'(by simp)).val := by
    have hg := congrArg (fun l : List (Fin (4 * m)) ↦ l[0]?) hab
    rw [ha1, hb0', Option.some.injEq] at hg
    exact congrArg Fin.val hg
  have h21 : (a.1.1.val[2]'(by simp)).val = (b.1.1.val[1]'(by simp)).val := by
    have hg := congrArg (fun l : List (Fin (4 * m)) ↦ l[1]?) hab
    rw [ha2, hb1', Option.some.injEq] at hg
    exact congrArg Fin.val hg
  have ha0 := (isIncGapWord_iff.mp a.2) 0 (by simp)
  have hb0 := (isIncGapWord_iff.mp b.2) 0 (by simp)
  have hb1 := (isIncGapWord_iff.mp b.2) 1 (by simp)
  simp only [Nat.zero_add] at ha0 hb0
  simp only [Nat.reduceAdd] at hb1
  have hb2 := (b.1.1.val[2]'(by simp)).isLt
  have ha2_lt : (a.1.1.val[2]'(by simp)).val < 3 * m := by omega
  have hb0_ge : m ≤ (b.1.1.val[0]'(by simp)).val := by omega
  have hb2_ge : 3 * m ≤ (b.1.1.val[2]'(by simp)).val := by omega
  exact ⟨(mem_incThreeC_iff a).mpr ha2_lt, ⟨hb0_ge, hb2_ge⟩⟩

private lemma incThreeA_isolated {m : ℕ} {a b : incGapWordSet m 3 (4 * m)}
    (ha : a ∈ incThreeA m) : ¬ (incSimplifiedDeBruijnGraph m 3 (4 * m)).Adj a b := by
  intro hadj
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
  rcases hadj.2 with hab | hba
  · obtain ⟨haC, _⟩ := incThree_adj_ends hab
    have := ha.2; have := haC.2; omega
  · obtain ⟨_, haB⟩ := incThree_adj_ends hba
    have := ha.1; have := haB.1; omega

private def cIncThree (m : ℕ) : (incSimplifiedDeBruijnGraph m 3 (4 * m)).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun u ↦ if u ∈ incThreeC m then 1 else 0) (fun {u v} hadj ↦ by
    rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
    rcases hadj.2 with huv | hvu
    · obtain ⟨huC, hvB⟩ := incThree_adj_ends huv
      have hvC : v ∉ incThreeC m := fun h ↦ by
        have := hvB.2; have := h.2; omega
      simp [huC, hvC]
    · obtain ⟨hvC, huB⟩ := incThree_adj_ends hvu
      have huC : u ∉ incThreeC m := fun h ↦ by
        have := huB.2; have := h.2; omega
      simp [huC, hvC])

private def fThree (m : ℕ) (u : GapWordVertex m 3 (4 * m)) : Fin 5 :=
  let cDec := (cIncThree m).comp (incDecIso m 3 (4 * m)).symm.toHom
  if hu : u ∈ incGapWordSet m 3 (4 * m) then
    if cIncThree m ⟨u, hu⟩ = 1 then 3 else 0
  else if hd : u ∈ decGapWordSet m 3 (4 * m) then
    if cDec ⟨u, hd⟩ = 1 then 2 else 0
  else if (gapWordSign u).val = [1, 0] then 1
  else 4

private lemma gapWordSign_three_cases {m k : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m 3 k) :
    ((gapWordSign u).val = [1, 1] ∧ u ∈ incGapWordSet m 3 k) ∨
      ((gapWordSign u).val = [0, 0] ∧ u ∈ decGapWordSet m 3 k) ∨
      ((gapWordSign u).val = [1, 0] ∧ u ∉ incGapWordSet m 3 k ∧ u ∉ decGapWordSet m 3 k) ∨
      ((gapWordSign u).val = [0, 1] ∧ u ∉ incGapWordSet m 3 k ∧ u ∉ decGapWordSet m 3 k) := by
  have hlen : (gapWordSign u).val.length = 2 := by rw [DeBruijnVertex.length_val]
  rcases heq : (gapWordSign u).val with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [heq] at hlen
  · simp [heq] at hlen
  · fin_cases a <;> fin_cases b
    · right; left
      refine ⟨rfl, mem_decGapWordSet.mpr
        ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mpr fun x hx ↦ ?_)⟩
      rw [heq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · right; right; right
      refine ⟨rfl, fun hi ↦ ?_, fun hd ↦ ?_⟩
      · have h1 := (isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hi (0 : Fin 2)
          (by rw [heq]; simp)
        revert h1; decide
      · have h0 := (isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2)
          (by rw [heq]; simp)
        revert h0; decide
    · right; right; left
      refine ⟨rfl, fun hi ↦ ?_, fun hd ↦ ?_⟩
      · have h1 := (isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hi (0 : Fin 2)
          (by rw [heq]; simp)
        revert h1; decide
      · have h0 := (isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2)
          (by rw [heq]; simp)
        revert h0; decide
    · left
      refine ⟨rfl, mem_incGapWordSet.mpr
        ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mpr fun x hx ↦ ?_)⟩
      rw [heq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  · simp [heq] at hlen

private lemma cIncThree_eq_one_iff {m : ℕ} (u : incGapWordSet m 3 (4 * m)) :
    cIncThree m u = 1 ↔ (u.1.1.val[2]'(by simp)).val < 3 * m := by
  change (if u ∈ incThreeC m then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ (mem_incThreeC_iff u).mp h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hlt ↦ absurd ((mem_incThreeC_iff u).mpr hlt) h⟩

private lemma cDecThree_eq_one_iff {m : ℕ} (u : decGapWordSet m 3 (4 * m)) :
    ((cIncThree m).comp (incDecIso m 3 (4 * m)).symm.toHom) u = 1 ↔
      (u.1.1.val[0]'(by simp)).val < 3 * m := by
  change cIncThree m ((incDecIso m 3 (4 * m)).symm u) = 1 ↔ _
  rw [cIncThree_eq_one_iff]
  simp only [incDecIso_symm_apply, reverseVertex_val]
  have h0 : (u.1.1.val.reverse[2]'(by simp)).val = (u.1.1.val[0]'(by simp)).val := by
    rw [List.getElem_reverse]
    congr 2
    simp
  rw [h0]

private lemma fThree_eq_three_iff {m : ℕ} (u : GapWordVertex m 3 (4 * m)) :
    fThree m u = 3 ↔ ∃ hu : u ∈ incGapWordSet m 3 (4 * m), cIncThree m ⟨u, hu⟩ = 1 := by
  dsimp only [fThree]
  split_ifs with hu h1 hd h2 hs
  · exact ⟨fun _ ↦ ⟨hu, h1⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hc⟩ ↦ absurd hc h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hu', _⟩ ↦ absurd hu' hu⟩

private lemma fThree_eq_two_iff {m : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m 3 (4 * m)) :
    fThree m u = 2 ↔
      ∃ hd : u ∈ decGapWordSet m 3 (4 * m),
        ((cIncThree m).comp (incDecIso m 3 (4 * m)).symm.toHom) ⟨u, hd⟩ = 1 := by
  dsimp only [fThree]
  split_ifs with hu h1 hd h2 hs
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦
      absurd ⟨hu, hd'⟩ (not_mem_inc_and_dec hm (by decide) u)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦
      absurd ⟨hu, hd'⟩ (not_mem_inc_and_dec hm (by decide) u)⟩
  · exact ⟨fun _ ↦ ⟨hd, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hc⟩ ↦ absurd hc h2⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd hd' hd⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hd', _⟩ ↦ absurd hd' hd⟩

private lemma fThree_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m 3 (4 * m)) :
    fThree m u = 1 ↔ (gapWordSign u).val = [1, 0] := by
  dsimp only [fThree]
  split_ifs with hu _ hd _ hs
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu (0 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu (0 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun _ ↦ hs, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hs⟩

private lemma fThree_eq_four_iff {m : ℕ} (hm : 1 ≤ m) (u : GapWordVertex m 3 (4 * m)) :
    fThree m u = 4 ↔ (gapWordSign u).val = [0, 1] := by
  dsimp only [fThree]
  split_ifs with hu _ hd _ hs
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu (0 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu (0 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd
      ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hd (1 : Fin 2) (by rw [h]; simp))
      (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (hs.symm.trans h) (by decide)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases gapWordSign_three_cases hm u with ⟨_, hu'⟩ | ⟨_, hd'⟩ | ⟨h10, _⟩ | ⟨h01, _⟩
    · exact absurd hu' hu
    · exact absurd hd' hd
    · exact absurd h10 hs
    · exact h01

private lemma fThree_eq_zero_imp {m : ℕ} {u : GapWordVertex m 3 (4 * m)}
    (hf : fThree m u = 0) :
    (u ∈ incGapWordSet m 3 (4 * m) ∧ 3 * m ≤ (u.1.val[2]'(by simp)).val) ∨
      (u ∈ decGapWordSet m 3 (4 * m) ∧ 3 * m ≤ (u.1.val[0]'(by simp)).val) := by
  dsimp only [fThree] at hf
  split_ifs at hf with hu h1 hd h2 hs
  · exact absurd hf (by decide)
  · left
    refine ⟨hu, ?_⟩
    by_contra! hlt
    exact h1 ((cIncThree_eq_one_iff ⟨u, hu⟩).mpr hlt)
  · exact absurd hf (by decide)
  · right
    refine ⟨hd, ?_⟩
    by_contra! hlt
    exact h2 ((cDecThree_eq_one_iff ⟨u, hd⟩).mpr hlt)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)

private lemma gapWordSign_eq_of_fThree_eq {m : ℕ} (hm : 1 ≤ m)
    {u v : GapWordVertex m 3 (4 * m)} (hadj : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj u v)
    (heq : fThree m u = fThree m v) : gapWordSign u = gapWordSign v := by
  have hval : (gapWordSign u).val = (gapWordSign v).val := by
    rcases fin_five_cases (fThree m u) with hfu | hfu | hfu | hfu | hfu
    · rcases fThree_eq_zero_imp hfu with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
        rcases fThree_eq_zero_imp (heq.symm.trans hfu) with ⟨hv, _⟩ | ⟨hv, _⟩
      · rw [((gapWordSign_three_cases hm u).resolve_right (fun h ↦ by
            rcases h with ⟨_, hd⟩ | ⟨_, hni, _⟩ | ⟨_, hni, _⟩
            · exact not_mem_inc_and_dec hm (by decide) u ⟨hu, hd⟩
            · exact hni hu
            · exact hni hu)).1,
          ((gapWordSign_three_cases hm v).resolve_right (fun h ↦ by
            rcases h with ⟨_, hd⟩ | ⟨_, hni, _⟩ | ⟨_, hni, _⟩
            · exact not_mem_inc_and_dec hm (by decide) v ⟨hv, hd⟩
            · exact hni hv
            · exact hni hv)).1]
      · exact absurd hadj (not_adj_inc_dec hm (by decide) hu hv)
      · exact absurd hadj.symm (not_adj_inc_dec hm (by decide) hv hu)
      · rw [((gapWordSign_three_cases hm u).elim (fun ⟨_, hi⟩ ↦ absurd ⟨hi, hu⟩
            (not_mem_inc_and_dec hm (by decide) u)) (fun h ↦ h.elim id fun h' ↦ h'.elim
            (fun ⟨_, _, hnd⟩ ↦ absurd hu hnd) (fun ⟨_, _, hnd⟩ ↦ absurd hu hnd))).1,
          ((gapWordSign_three_cases hm v).elim (fun ⟨_, hi⟩ ↦ absurd ⟨hi, hv⟩
            (not_mem_inc_and_dec hm (by decide) v)) (fun h ↦ h.elim id fun h' ↦ h'.elim
            (fun ⟨_, _, hnd⟩ ↦ absurd hv hnd) (fun ⟨_, _, hnd⟩ ↦ absurd hv hnd))).1]
    · rw [(fThree_eq_one_iff hm u).mp hfu, (fThree_eq_one_iff hm v).mp (heq.symm.trans hfu)]
    · obtain ⟨hu, _⟩ := (fThree_eq_two_iff hm u).mp hfu
      obtain ⟨hv, _⟩ := (fThree_eq_two_iff hm v).mp (heq.symm.trans hfu)
      have hu' := (isDecGapWord_iff_forall_gapWordSign_eq_zero hm u).mp hu
      have hv' := (isDecGapWord_iff_forall_gapWordSign_eq_zero hm v).mp hv
      exact List.ext_getElem (by simp) fun i hi _ ↦
        (hu' _ (List.getElem_mem hi)).trans (hv' _ (List.getElem_mem _)).symm
    · obtain ⟨hu, _⟩ := (fThree_eq_three_iff u).mp hfu
      obtain ⟨hv, _⟩ := (fThree_eq_three_iff v).mp (heq.symm.trans hfu)
      have hu' := (isIncGapWord_iff_forall_gapWordSign_eq_one hm u).mp hu
      have hv' := (isIncGapWord_iff_forall_gapWordSign_eq_one hm v).mp hv
      exact List.ext_getElem (by simp) fun i hi _ ↦
        (hu' _ (List.getElem_mem hi)).trans (hv' _ (List.getElem_mem _)).symm
    · rw [(fThree_eq_four_iff hm u).mp hfu, (fThree_eq_four_iff hm v).mp (heq.symm.trans hfu)]
  exact DeBruijnVertex.ext hval

private def fThreeHom (m : ℕ) (hm : 1 ≤ m) :
    subSimplifiedDeBruijnGraph m 3 (4 * m) →g H₃Graph where
  toFun := fThree m
  map_rel' {u v} hadj := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hsign := gapWordSign_eq_of_fThree_eq hm hadj heq
      rcases inc_dec_of_gapWordSign_eq_of_adj hm (by decide : 2 ≤ 3) hadj hsign with
          ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hne := (cIncThree m).valid (by simpa using hadj :
          (incSimplifiedDeBruijnGraph m 3 (4 * m)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
        have hfu : fThree m u = if cIncThree m ⟨u, hu⟩ = 1 then 3 else 0 := by
          simp only [fThree, hu, ↓reduceDIte]
        have hfv : fThree m v = if cIncThree m ⟨v, hv⟩ = 1 then 3 else 0 := by
          simp only [fThree, hv, ↓reduceDIte]
        rw [hfu, hfv] at heq
        rcases fin_two_cases (cIncThree m ⟨u, hu⟩) with hcu | hcu <;>
          rcases fin_two_cases (cIncThree m ⟨v, hv⟩) with hcv | hcv <;> simp_all
      · let cDec := (cIncThree m).comp (incDecIso m 3 (4 * m)).symm.toHom
        have hne : cDec ⟨u, hu⟩ ≠ cDec ⟨v, hv⟩ := cDec.map_rel (by simpa using hadj :
          (decSimplifiedDeBruijnGraph m 3 (4 * m)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
        have hnu : u ∉ incGapWordSet m 3 (4 * m) := fun hi ↦
          not_mem_inc_and_dec hm (by decide) u ⟨hi, hu⟩
        have hnv : v ∉ incGapWordSet m 3 (4 * m) := fun hi ↦
          not_mem_inc_and_dec hm (by decide) v ⟨hi, hv⟩
        have hfu : fThree m u = if cDec ⟨u, hu⟩ = 1 then 2 else 0 := by
          simp only [fThree, hnu, hu, ↓reduceDIte, cDec]
        have hfv : fThree m v = if cDec ⟨v, hv⟩ = 1 then 2 else 0 := by
          simp only [fThree, hnv, hv, ↓reduceDIte, cDec]
        rw [hfu, hfv] at heq
        rcases fin_two_cases (cDec ⟨u, hu⟩) with hcu | hcu <;>
          rcases fin_two_cases (cDec ⟨v, hv⟩) with hcv | hcv <;> simp_all
    · rintro ⟨hu2, hv3⟩
      obtain ⟨hd, _⟩ := (fThree_eq_two_iff hm u).mp hu2
      obtain ⟨hi, _⟩ := (fThree_eq_three_iff v).mp hv3
      exact not_adj_inc_dec hm (by decide) hi hd hadj.symm
    · rintro ⟨hu3, hv2⟩
      obtain ⟨hi, _⟩ := (fThree_eq_three_iff u).mp hu3
      obtain ⟨hd, _⟩ := (fThree_eq_two_iff hm v).mp hv2
      exact not_adj_inc_dec hm (by decide) hi hd hadj

private lemma deBruijnAdj_three_iff {α : Type*} (a b : DeBruijnVertex α 3) :
    DeBruijnAdj a b ↔
      a.val[1]'(by simp) = b.val[0]'(by simp) ∧
      a.val[2]'(by simp) = b.val[1]'(by simp) := by
  rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)]
  constructor
  · intro h
    have h0 := congrArg (fun l : List α ↦ l[0]?) h
    have h1 := congrArg (fun l : List α ↦ l[1]?) h
    have ha0 : (a.val.drop 1)[0]? = some (a.val[1]'(by simp)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp)]
    have hb0 : (b.val.take 2)[0]? = some (b.val[0]'(by simp)) := by
      rw [List.getElem?_take_of_lt (by decide), List.getElem?_eq_getElem (by simp)]
    have ha1 : (a.val.drop 1)[1]? = some (a.val[2]'(by simp)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp)]
    have hb1 : (b.val.take 2)[1]? = some (b.val[1]'(by simp)) := by
      rw [List.getElem?_take_of_lt (by decide), List.getElem?_eq_getElem (by simp)]
    rw [ha0, hb0, Option.some.injEq] at h0
    rw [ha1, hb1, Option.some.injEq] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi2 : i < 2 := by simp at hi; omega
    simp only [List.getElem_drop, List.getElem_take]
    interval_cases i
    · exact h0
    · exact h1

private lemma fThreeHom_no_shortcut_inc {m : ℕ} (hm : 1 ≤ m)
    {v₀ v₁ v₂ v₃ : GapWordVertex m 3 (4 * m)}
    (h01 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₀ v₁)
    (h12 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₁ v₂)
    (h23 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₂ v₃)
    (h03 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₀ v₃)
    (hf0 : fThree m v₀ = 0) (hf1 : fThree m v₁ = 1)
    (hf2 : fThree m v₂ = 3) (hf3 : fThree m v₃ = 4) : False := by
  obtain ⟨hv2_inc, hc2⟩ := (fThree_eq_three_iff v₂).mp hf2
  have hv2_lt := (cIncThree_eq_one_iff ⟨v₂, hv2_inc⟩).mp hc2
  change (v₂.1.val[2]'(by simp)).val < 3 * m at hv2_lt
  have hv2_sign : (gapWordSign v₂).val = [1, 1] :=
    ((gapWordSign_three_cases hm v₂).resolve_right (fun h ↦ by
      rcases h with ⟨_, hd⟩ | ⟨_, hni, _⟩ | ⟨_, hni, _⟩
      · exact not_mem_inc_and_dec hm (by decide) v₂ ⟨hv2_inc, hd⟩
      · exact hni hv2_inc
      · exact hni hv2_inc)).1
  have hv1_sign : (gapWordSign v₁).val = [1, 0] := (fThree_eq_one_iff hm v₁).mp hf1
  have hv3_sign : (gapWordSign v₃).val = [0, 1] := (fThree_eq_four_iff hm v₃).mp hf3
  have hv1_shift : DeBruijnAdj v₂.1 v₁.1 := by
    rcases tau_adj_cases (by decide : 2 ≤ 3) h12 with ⟨_, h12s⟩ | ⟨h21, _⟩
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h12s (i := 0) (by decide)
      simp only [hv1_sign, hv2_sign, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd heq (by decide)
    · exact h21
  have hv3_shift : DeBruijnAdj v₃.1 v₂.1 := by
    rcases tau_adj_cases (by decide : 2 ≤ 3) h23 with ⟨_, h23s⟩ | ⟨h32, _⟩
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h23s (i := 0) (by decide)
      simp only [hv2_sign, hv3_sign, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd heq (by decide)
    · exact h32
  rcases tau_adj_cases (by decide : 2 ≤ 3) h03 with ⟨h03d, h03s⟩ | ⟨h30d, h30s⟩ <;>
    rcases tau_adj_cases (by decide : 2 ≤ 3) h01 with ⟨h01d, h01s⟩ | ⟨h10d, h10s⟩
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h03s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h01s (i := 0) (by decide)
    simp only [hv3_sign, List.getElem_cons_zero] at ha
    simp only [hv1_sign, List.getElem_cons_zero] at hb
    exact absurd (ha.symm.trans hb) (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h03s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h10s (i := 0) (by decide)
    simp only [hv3_sign, List.getElem_cons_zero] at ha
    simp only [hv1_sign, List.getElem_cons_zero, List.getElem_cons_succ] at hb
    have h0_val : (gapWordSign v₀).val = [0, 0] := by
      have hlen : (gapWordSign v₀).val.length = 2 := by rw [DeBruijnVertex.length_val]
      rcases heq : (gapWordSign v₀).val with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
      · simp [heq] at hlen
      · simp [heq] at hlen
      · simp only [heq, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
        rw [ha, ← hb]
      · simp [heq] at hlen
    have hv0_dec : v₀ ∈ decGapWordSet m 3 (4 * m) :=
      mem_decGapWordSet.mpr ((isDecGapWord_iff_forall_gapWordSign_eq_zero hm v₀).mpr fun x hx ↦ by
        rw [h0_val] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl)
    have hv0_ge : 3 * m ≤ (v₀.1.val[0]'(by simp)).val := by
      rcases fThree_eq_zero_imp hf0 with ⟨hi, _⟩ | ⟨_, hge⟩
      · exact absurd ⟨hi, hv0_dec⟩ (not_mem_inc_and_dec hm (by decide) v₀)
      · exact hge
    have hv0_eq := ((deBruijnAdj_three_iff v₁.1 v₀.1).mp h10d).1.symm.trans
      ((deBruijnAdj_three_iff v₂.1 v₁.1).mp hv1_shift).2.symm
    have hv0_val_eq : (v₀.1.val[0]'(by simp)).val = (v₂.1.val[2]'(by simp)).val :=
      congrArg Fin.val hv0_eq
    omega
  · have ht : v₀.1.val.take 2 = v₂.1.val.take 2 := by
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h30d
      have h32d := hv3_shift
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h32d
      exact h30d.symm.trans h32d
    have hd : v₀.1.val.drop 1 = v₂.1.val.drop 1 := by
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h01d
      have h21d := hv1_shift
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h21d
      exact h01d.trans h21d.symm
    have hv02 : v₀ = v₂ := Subtype.ext (deBruijnVertex_eq_of_take_eq_of_drop_eq (by decide) ht hd)
    rw [hv02, hf2] at hf0
    exact absurd hf0 (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h30s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h10s (i := 0) (by decide)
    simp only [hv3_sign, List.getElem_cons_zero, List.getElem_cons_succ] at ha
    simp only [hv1_sign, List.getElem_cons_zero, List.getElem_cons_succ] at hb
    exact absurd (ha.trans hb.symm) (by decide)

private lemma fThreeHom_no_shortcut_dec {m : ℕ} (hm : 1 ≤ m)
    {v₀ v₁ v₂ v₃ : GapWordVertex m 3 (4 * m)}
    (h01 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₀ v₁)
    (h12 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₁ v₂)
    (h23 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₂ v₃)
    (h03 : (subSimplifiedDeBruijnGraph m 3 (4 * m)).Adj v₀ v₃)
    (hf0 : fThree m v₀ = 0) (hf1 : fThree m v₁ = 1)
    (hf2 : fThree m v₂ = 2) (hf3 : fThree m v₃ = 4) : False := by
  obtain ⟨hv2_dec, hc2⟩ := (fThree_eq_two_iff hm v₂).mp hf2
  have hv2_lt := (cDecThree_eq_one_iff ⟨v₂, hv2_dec⟩).mp hc2
  change (v₂.1.val[0]'(by simp)).val < 3 * m at hv2_lt
  have hv2_sign : (gapWordSign v₂).val = [0, 0] :=
    ((gapWordSign_three_cases hm v₂).elim (fun ⟨_, hi⟩ ↦ absurd ⟨hi, hv2_dec⟩
      (not_mem_inc_and_dec hm (by decide) v₂)) (fun h ↦ h.elim id fun h' ↦ h'.elim
      (fun ⟨_, _, hnd⟩ ↦ absurd hv2_dec hnd) (fun ⟨_, _, hnd⟩ ↦ absurd hv2_dec hnd))).1
  have hv1_sign : (gapWordSign v₁).val = [1, 0] := (fThree_eq_one_iff hm v₁).mp hf1
  have hv3_sign : (gapWordSign v₃).val = [0, 1] := (fThree_eq_four_iff hm v₃).mp hf3
  have hv1_shift : DeBruijnAdj v₁.1 v₂.1 := by
    rcases tau_adj_cases (by decide : 2 ≤ 3) h12 with ⟨h12, _⟩ | ⟨_, h21s⟩
    · exact h12
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h21s (i := 0) (by decide)
      simp only [hv1_sign, hv2_sign, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd heq (by decide)
  have hv3_shift : DeBruijnAdj v₂.1 v₃.1 := by
    rcases tau_adj_cases (by decide : 2 ≤ 3) h23 with ⟨h23, _⟩ | ⟨_, h32s⟩
    · exact h23
    · exfalso
      have heq := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h32s (i := 0) (by decide)
      simp only [hv2_sign, hv3_sign, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact absurd heq (by decide)
  rcases tau_adj_cases (by decide : 2 ≤ 3) h01 with ⟨h01d, h01s⟩ | ⟨h10d, h10s⟩ <;>
    rcases tau_adj_cases (by decide : 2 ≤ 3) h03 with ⟨h03d, h03s⟩ | ⟨h30d, h30s⟩
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h01s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h03s (i := 0) (by decide)
    simp only [hv1_sign, List.getElem_cons_zero] at ha
    simp only [hv3_sign, List.getElem_cons_zero] at hb
    exact absurd (ha.symm.trans hb) (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h01s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h30s (i := 0) (by decide)
    simp only [hv1_sign, List.getElem_cons_zero] at ha
    simp only [hv3_sign, List.getElem_cons_zero, List.getElem_cons_succ] at hb
    have h0_val : (gapWordSign v₀).val = [1, 1] := by
      have hlen : (gapWordSign v₀).val.length = 2 := by rw [DeBruijnVertex.length_val]
      rcases heq : (gapWordSign v₀).val with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
      · simp [heq] at hlen
      · simp [heq] at hlen
      · simp only [heq, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
        rw [ha, ← hb]
      · simp [heq] at hlen
    have hv0_inc : v₀ ∈ incGapWordSet m 3 (4 * m) :=
      mem_incGapWordSet.mpr ((isIncGapWord_iff_forall_gapWordSign_eq_one hm v₀).mpr fun x hx ↦ by
        rw [h0_val] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl)
    have hv0_ge : 3 * m ≤ (v₀.1.val[2]'(by simp)).val := by
      rcases fThree_eq_zero_imp hf0 with ⟨_, hge⟩ | ⟨hd, _⟩
      · exact hge
      · exact absurd ⟨hv0_inc, hd⟩ (not_mem_inc_and_dec hm (by decide) v₀)
    have hv0_eq := ((deBruijnAdj_three_iff v₀.1 v₁.1).mp h01d).2.trans
      ((deBruijnAdj_three_iff v₁.1 v₂.1).mp hv1_shift).1
    have hv0_val_eq : (v₀.1.val[2]'(by simp)).val = (v₂.1.val[0]'(by simp)).val :=
      congrArg Fin.val hv0_eq
    omega
  · have ht : v₀.1.val.take 2 = v₂.1.val.take 2 := by
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h10d
      have h12d := hv1_shift
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h12d
      exact h10d.symm.trans h12d
    have hd : v₀.1.val.drop 1 = v₂.1.val.drop 1 := by
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h03d
      have h23d := hv3_shift
      rw [deBruijnAdj_iff_drop_eq_take (by decide : 1 ≤ 3)] at h23d
      exact h03d.trans h23d.symm
    have hv02 : v₀ = v₂ := Subtype.ext (deBruijnVertex_eq_of_take_eq_of_drop_eq (by decide) ht hd)
    rw [hv02, hf2] at hf0
    exact absurd hf0 (by decide)
  · have ha := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h10s (i := 0) (by decide)
    have hb := gapWordSign_getElem_of_deBruijnAdj (by decide : 2 ≤ 3) h30s (i := 0) (by decide)
    simp only [hv1_sign, List.getElem_cons_zero, List.getElem_cons_succ] at ha
    simp only [hv3_sign, List.getElem_cons_zero, List.getElem_cons_succ] at hb
    exact absurd (ha.trans hb.symm) (by decide)

/-- For every `k ≤ 4 * m`, the gap-word graph $S_m(3, k)$ is word-representable. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_three {m k : ℕ} (hk : k ≤ 4 * m) :
    (subSimplifiedDeBruijnGraph m 3 k).IsWordRepresentable := by
  by_cases hk0 : k = 0
  · subst hk0
    exact isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k m 3 (by decide)
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.mul_zero] at hk
    omega
  refine SimpleGraph.IsWordRepresentable.of_embedding (subSimplifiedDeBruijnGraphEmbLe m 3 hk) ?_
  refine isWordRepresentable_of_hom_H₃Graph (fThreeHom m hm) ?_
  intro v₀ v₁ v₂ v₃ h01 h12 h23 h03 hf0 hf1 hf2 hf3
  rcases hf2 with hf2 | hf2
  · exact fThreeHom_no_shortcut_inc hm h01 h12 h23 h03 hf0 hf1 hf2 hf3
  · exact fThreeHom_no_shortcut_dec hm h01 h12 h23 h03 hf0 hf1 hf2 hf3

end LengthThree

end Papers.arxiv_2312_10377
