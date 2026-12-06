module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BalancedMatrix.Duality
public import Papers.arxiv_2305_03540.Defs

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Closed-Neighborhood Balanced Matrices and $S$-Perfection

Defines the `{0, 1}` closed-neighborhood matrix `closedNeighborMatrix` of a simple graph inside
`namespace Papers.arxiv_2305_03540`, proves that graphs with balanced closed-neighborhood matrix
are $S$-perfect via Fulkerson–Hoffman–Oppenheim packing–covering duality, and shows that every
acyclic graph has a balanced closed-neighborhood matrix (hence is $S$-perfect).

## Main declarations

- `closedNeighborMatrix`, `closedNeighborMatrix_def`, `closedNeighborMatrix_apply_eq_one_iff`,
  `isZeroOne_closedNeighborMatrix`, `isSymm_closedNeighborMatrix`.
- `isSPerfect_of_isBalanced_closedNeighborMatrix`: balanced closed-neighborhood matrix implies
  $S$-perfection.
- `isBalanced_closedNeighborMatrix_of_isAcyclic`, `isSPerfect_of_isAcyclic`: acyclic graphs
  (forests) have balanced closed-neighborhood matrices and are $S$-perfect.

## Source correspondence

Supports the main theorem and acyclic base cases of Ravindra, Ghosh, and Abraham,
*Odd sun-free Triangulated Graphs are $S$-perfect* (`main.tex`,
`arXiv:2305.03540v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

section BalancedNeighborhood

variable {V : Type*}

/-- The closed-neighborhood `{0, 1}` matrix of `G`: entry `(u, v)` is `1` if
`v ∈ G.closedNeighborSet u` and `0` otherwise. -/
noncomputable def closedNeighborMatrix (G : SimpleGraph V) : Matrix V V ℤ := by
  classical exact Matrix.of fun u v ↦ if v ∈ G.closedNeighborSet u then 1 else 0

lemma closedNeighborMatrix_def (G : SimpleGraph V) :
    closedNeighborMatrix G = by
      classical exact Matrix.of fun u v ↦ if v ∈ G.closedNeighborSet u then 1 else 0 := rfl

@[simp]
lemma closedNeighborMatrix_apply_eq_one_iff (G : SimpleGraph V) (u v : V) :
    closedNeighborMatrix G u v = 1 ↔ v ∈ G.closedNeighborSet u := by
  classical simp only [closedNeighborMatrix, Matrix.of_apply]; split_ifs with h <;> simp [h]

/-- `closedNeighborMatrix G` is a `{0, 1}` matrix. -/
theorem isZeroOne_closedNeighborMatrix (G : SimpleGraph V) :
    (closedNeighborMatrix G).IsZeroOne := by
  classical intro u v; simp only [closedNeighborMatrix, Matrix.of_apply]; split_ifs <;> simp

/-- `closedNeighborMatrix G` is symmetric. -/
theorem isSymm_closedNeighborMatrix (G : SimpleGraph V) :
    (closedNeighborMatrix G).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, closedNeighborMatrix, Matrix.of_apply,
    mem_closedNeighborSet, eq_comm, adj_comm]

/-- Every graph whose closed-neighborhood matrix is balanced is $S$-perfect. -/
theorem isSPerfect_of_isBalanced_closedNeighborMatrix {G : SimpleGraph V}
    (hG : (closedNeighborMatrix G).IsBalanced) : IsSPerfect G := by
  intro S; let H := G.induce (S : Set V)
  have hH_bal : (closedNeighborMatrix H).IsBalanced := by
    have heq : closedNeighborMatrix H =
        (closedNeighborMatrix G).submatrix Subtype.val Subtype.val := by
      classical ext u v; simp [H, closedNeighborMatrix, mem_closedNeighborSet]
    exact heq ▸ hG.submatrix Subtype.val_injective Subtype.val_injective
  obtain ⟨T, D, hT_pack, hD_cov, hcard⟩ :=
    hH_bal.exists_zeroOne_symm_packing_eq_covering (isSymm_closedNeighborMatrix H) fun u ↦
      ⟨u, (closedNeighborMatrix_apply_eq_one_iff H u u).mpr (H.self_mem_closedNeighborSet u)⟩
  have hT_ind : IsSIndepSet H (T : Set S) := fun x hx y hy hne ↦ Set.disjoint_left.mpr
    fun z hzx hzy ↦ by
      have hrev {a : S} (h : z ∈ H.closedNeighborSet a) :
          closedNeighborMatrix H z a = 1 :=
        (closedNeighborMatrix_apply_eq_one_iff H z a).mpr ((H.mem_closedNeighborSet z a).mpr
          (((H.mem_closedNeighborSet a z).mp h).imp Eq.symm Adj.symm))
      have hlt :=
        (Finset.one_lt_card (s := T.filter fun j ↦ closedNeighborMatrix H z j = 1)).mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, hrev hzx⟩, y, Finset.mem_filter.mpr ⟨hy, hrev hzy⟩, hne⟩
      have hcard1 := hT_pack z; omega
  have hD_dom : H.IsDominatingSet (D : Set S) := fun u hu ↦ by
    obtain ⟨j, hjD, hj1⟩ := hD_cov u
    rcases (H.mem_closedNeighborSet u j).mp
      ((closedNeighborMatrix_apply_eq_one_iff H u j).mp hj1) with rfl | hadj
    exacts [(hu hjD).elim, ⟨j, hjD, hadj⟩]
  exact dominationNumber_eq_sIndepNumber_of_le
    ((H.dominationNumber_le_of_isDominatingSet hD_dom).trans
      (hcard.symm.trans_le (card_le_sIndepNumber_of_isSIndepSet hT_ind)))

private lemma fin_ne_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (show i + 1 = i + 0 by simpa using h.symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma fin_ne_add_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 + 1 := by
  intro h; have hv := congrArg Fin.val
    (add_left_cancel (show i + (1 + 1) = i + 0 by simpa [add_assoc] using h.symm))
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma fin_sub_one_ne {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i - 1 ≠ i := fun h ↦
  fin_ne_add_one hk i (by have := congrArg (· + 1) h; rwa [sub_add_cancel] at this)

/-- The closed-neighborhood matrix of every acyclic graph is balanced. -/
theorem isBalanced_closedNeighborMatrix_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) :
    (closedNeighborMatrix G).IsBalanced := by
  classical
  refine ⟨isZeroOne_closedNeighborMatrix G, fun k f g hC ↦ ?_⟩
  have hk : 3 ≤ k := hC.2.1; let _ : NeZero k := ⟨by omega⟩
  rw [Matrix.isOddCycleSubmatrix_iff_add_one] at hC; rcases hC with ⟨_, _, hf, hg, hent⟩
  have hmem (i j : Fin k) : g j ∈ G.closedNeighborSet (f i) ↔ j = i ∨ j = i + 1 := by
    rw [← closedNeighborMatrix_apply_eq_one_iff G, hent i j]; split_ifs with h <;> simp [h]
  let S : Finset V := Finset.univ.image f ∪ Finset.univ.image g
  let H := G.induce (S : Set V)
  have hH_acyc : H.IsAcyclic := fun _ c hc ↦
    hG _ (hc.map (f := (Embedding.induce (S : Set V)).toHom) Subtype.coe_injective)
  have hSne : Nonempty S := ⟨⟨f ⟨0, by omega⟩, Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
  obtain ⟨⟨x, hxS⟩, hdeg⟩ := hH_acyc.exists_degree_le_one
  have two_nbrs {a b : V} (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : False := by
    have hlt : 1 < H.degree ⟨x, hxS⟩ := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨⟨a, haS⟩, (H.mem_neighborFinset _ _).mpr hxa,
        ⟨b, hbS⟩, (H.mem_neighborFinset _ _).mpr hxb, fun h ↦ hab (congrArg Subtype.val h)⟩
    omega
  have f_in (i : Fin k) : f i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have g_in (i : Fin k) : g i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  have f_contra (i : Fin k) (hxf : x = f i) : False := by
    subst hxf; have hi_ne := fin_ne_add_one hk i
    have hne_m1 : i + 1 ≠ i - 1 := fun h ↦
      fin_ne_add_two hk (i - 1) (by rw [sub_add_cancel]; exact h.symm)
    have hi_cl : g i ∈ G.closedNeighborSet (f i) := (hmem i i).mpr (Or.inl rfl)
    have hi1_cl : g (i + 1) ∈ G.closedNeighborSet (f i) := (hmem i (i + 1)).mpr (Or.inr rfl)
    by_cases h1 : g i = f i
    · have hadj1 : G.Adj (f i) (f (i - 1)) := by
        have hm := (hmem (i - 1) i).mpr (Or.inr (sub_add_cancel i 1).symm)
        rw [h1, G.mem_closedNeighborSet] at hm
        exact (hm.resolve_left (hf.ne (fin_sub_one_ne hk i).symm)).symm
      refine two_nbrs (f_in (i - 1)) (g_in (i + 1)) (fun heq ↦ ?_) hadj1
        (((G.mem_closedNeighborSet _ _).mp hi1_cl).resolve_left (h1 ▸ hg.ne hi_ne.symm))
      rcases (hmem (i - 1) (i + 1)).mp (heq ▸ G.self_mem_closedNeighborSet _) with hm | hm
      exacts [hne_m1 hm, hi_ne (hm.trans (sub_add_cancel i 1)).symm]
    · by_cases h2 : g (i + 1) = f i
      · have hadj2 : G.Adj (f i) (f (i + 1)) := by
          have hm := (hmem (i + 1) (i + 1)).mpr (Or.inl rfl)
          rw [h2, G.mem_closedNeighborSet] at hm; exact (hm.resolve_left (hf.ne hi_ne)).symm
        refine two_nbrs (g_in i) (f_in (i + 1)) (fun heq ↦ ?_)
          (((G.mem_closedNeighborSet _ _).mp hi_cl).resolve_left h1) hadj2
        rcases (hmem (i + 1) i).mp (heq.symm ▸ G.self_mem_closedNeighborSet _) with hm | hm
        exacts [hi_ne hm, hne_m1 (eq_sub_of_add_eq hm.symm)]
      · exact two_nbrs (g_in i) (g_in (i + 1)) (hg.ne hi_ne)
          (((G.mem_closedNeighborSet _ _).mp hi_cl).resolve_left h1)
          (((G.mem_closedNeighborSet _ _).mp hi1_cl).resolve_left h2)
  rcases Finset.mem_union.mp hxS with hxf | hxg
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxf; exact f_contra i hi.symm
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxg
    by_cases h1 : g i = f i
    · exact f_contra i (hi.symm.trans h1)
    · by_cases h2 : g i = f (i - 1)
      · exact f_contra (i - 1) (hi.symm.trans h2)
      · exact two_nbrs (f_in i) (f_in (i - 1)) (hf.ne (fin_sub_one_ne hk i).symm)
          (hi ▸ (((G.mem_closedNeighborSet _ _).mp
            ((hmem i i).mpr (Or.inl rfl))).resolve_left h1).symm)
          (hi ▸ (((G.mem_closedNeighborSet _ _).mp
            ((hmem (i - 1) i).mpr (Or.inr (sub_add_cancel i 1).symm))).resolve_left h2).symm)

/-- Every acyclic graph (forest) is $S$-perfect. -/
theorem isSPerfect_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) : IsSPerfect G :=
  isSPerfect_of_isBalanced_closedNeighborMatrix
    (isBalanced_closedNeighborMatrix_of_isAcyclic hG)

end BalancedNeighborhood

end Papers.arxiv_2305_03540
