module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2304_02864.Distance

import Mathlib.Data.Finset.Fin

/-!
# Odd Girth of Odd Graphs

This module proves that for `2 < k` and `Fintype.card V = 2 * k + 1`, the odd graph
`SimpleGraph.generalizedJohnsonGraph V k 0` is nonbipartite and has extended odd girth and
natural-number odd girth equal to `2 * k + 1`:

1. **Lower bound**: any odd simple cycle in `generalizedJohnsonGraph V k 0` starts with two
   edges meeting at an intermediate vertex `A₁`, forcing `(A₀.1 ∩ A₂.1).card = k - 1`; applying
   the odd-walk lower bound to the remaining walk from `A₂` to `A₀` yields `2 * k + 1 ≤ w.length`.
2. **Upper bound and nonbipartiteness**: on `Fin (2 * k + 1)`, three interval `k`-subsets `A`, `B`,
   `C` satisfy `(A.1 ∩ B.1).card = (B.1 ∩ C.1).card = k / 2` and `(C.1 ∩ A.1).card = 0`, giving
   shortest walks of length `k` from `A` to `B` and `B` to `C` and an edge between `C` and `A`,
   hence a closed walk of length `2 * k + 1`. Transporting along `Fintype.equivFinOfCardEq`
   establishes nonbipartiteness and the matching upper bound.

## Main declarations

- `Papers.arxiv_2304_02864.not_isBipartite_oddGraph`
- `Papers.arxiv_2304_02864.eoddGirth_oddGraph`
- `Papers.arxiv_2304_02864.oddGirth_oddGraph`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex`:
- Lemma `\label{poljakLem}` (lines 492–505):
  `Papers.arxiv_2304_02864.not_isBipartite_oddGraph`,
  `Papers.arxiv_2304_02864.eoddGirth_oddGraph`,
  `Papers.arxiv_2304_02864.oddGirth_oddGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

section Helpers

private def finVertex {n k : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, m < n) (hk : S.card = k) :
    {s : Finset (Fin n) // s.card = k} :=
  ⟨S.attachFin hS, by simp [hk]⟩

private lemma finVertex_card_inter {n k : ℕ} {S T : Finset ℕ}
    (hS : ∀ m ∈ S, m < n) (hT : ∀ m ∈ T, m < n) (hkS : S.card = k) (hkT : T.card = k) :
    ((finVertex S hS hkS).1 ∩ (finVertex T hT hkT).1).card = (S ∩ T).card := by
  change (S.attachFin hS ∩ T.attachFin hT).card = (S ∩ T).card
  rw [← Finset.card_map Fin.valEmbedding, Finset.map_inter,
    Finset.map_valEmbedding_attachFin, Finset.map_valEmbedding_attachFin]

private lemma two_mul_add_one_le_eoddGirth_oddGraph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (generalizedJohnsonGraph V k 0).eoddGirth := by
  rw [le_eoddGirth]
  intro A₀ w hw hodd
  have h3le : 3 ≤ w.length := hw.three_le_length
  obtain ⟨t, ht⟩ := hodd
  have ht1 : 1 ≤ t := by omega
  match w with
  | .nil => simp at h3le
  | .cons _ .nil => simp at h3le
  | .cons _ (.cons _ .nil) => simp at h3le
  | .cons h01 (.cons h12 (.cons h23 w'')) =>
    rename_i A₁ A₂ A₃
    let w' : (generalizedJohnsonGraph V k 0).Walk A₂ A₀ := .cons h23 w''
    have hnodup := hw.support_nodup
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
    have hne02 : A₀ ≠ A₂ := fun heq ↦ hnodup.2.1 (heq ▸ w''.end_mem_support)
    have hki : k ≠ 0 := by omega
    have h01' : (A₀.1 ∩ A₁.1).card = 0 :=
      (generalizedJohnsonGraph_adj_iff_of_ne hki A₀ A₁).mp h01
    have h12' : (A₁.1 ∩ A₂.1).card = 0 :=
      (generalizedJohnsonGraph_adj_iff_of_ne hki A₁ A₂).mp h12
    have hsub0 : A₀.1 ⊆ A₁.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h01'))
    have hsub2 : A₂.1 ⊆ A₁.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by
        rw [Finset.inter_comm]
        exact h12')))
    have hunion_le : (A₀.1 ∪ A₂.1).card ≤ (A₁.1ᶜ).card :=
      Finset.card_le_card (Finset.union_subset hsub0 hsub2)
    have hcompl : (A₁.1ᶜ).card = k + 1 := by
      rw [Finset.card_compl, A₁.2, hcard]
      omega
    have hu := Finset.card_union_add_card_inter A₀.1 A₂.1
    rw [A₀.2, A₂.2] at hu
    have hle_k : (A₀.1 ∩ A₂.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A₀.2
    have hne_k : (A₀.1 ∩ A₂.1).card ≠ k := fun heq ↦ hne02 (Subtype.ext <|
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, A₀.2])).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, A₂.2])))
    have hinter_eq : (A₀.1 ∩ A₂.1).card = k - 1 := by omega
    have hlen' : w'.length = 2 * (t - 1) + 1 := by
      simp only [w', Walk.length_cons] at ht ⊢
      omega
    have hceil := ceilDiv_le_of_walk_length_eq_two_mul_add_one (V := V) (k := k) (i := 0)
      (by omega) (by omega) (by omega) w' hlen'
    have hΔ : 2 * k + 1 - 2 * k + 2 * 0 = 1 := by omega
    rw [hcard, Finset.inter_comm A₂.1 A₀.1, hinter_eq, hΔ, Nat.sub_zero,
      _root_.ceilDiv_one] at hceil
    have hle_len : 2 * k + 1 ≤ (Walk.cons h01 (Walk.cons h12 (.cons h23 w''))).length := by
      rw [ht]
      omega
    exact_mod_cast hle_len

private lemma exists_odd_walk_oddGraph_fin {k : ℕ} (hk : 2 < k) :
    ∃ (a : {s : Finset (Fin (2 * k + 1)) // s.card = k})
      (w : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).Walk a a),
      w.length = 2 * k + 1 := by
  let d := k / 2
  let SA := Finset.Ico 0 k
  let SB := Finset.Ico (k - d) (2 * k - d)
  let SC := Finset.Ico (2 * (k - d)) (2 * (k - d) + k)
  have hAlt : ∀ m ∈ SA, m < 2 * k + 1 := fun m hm ↦ by
    simp only [SA, Finset.mem_Ico] at hm
    omega
  have hBlt : ∀ m ∈ SB, m < 2 * k + 1 := fun m hm ↦ by
    simp only [SB, Finset.mem_Ico] at hm
    omega
  have hClt : ∀ m ∈ SC, m < 2 * k + 1 := fun m hm ↦ by
    simp only [SC, Finset.mem_Ico] at hm
    omega
  have hAcard : SA.card = k := by
    simp only [SA, Nat.card_Ico]
    omega
  have hBcard : SB.card = k := by
    simp only [SB, Nat.card_Ico]
    omega
  have hCcard : SC.card = k := by
    simp only [SC, Nat.card_Ico]
    omega
  let A := finVertex SA hAlt hAcard
  let B := finVertex SB hBlt hBcard
  let C := finVertex SC hClt hCcard
  have hAB_inter : SA ∩ SB = Finset.Ico (k - d) k := by
    ext x
    simp only [SA, SB, Finset.mem_inter, Finset.mem_Ico]
    omega
  have hBC_inter : SB ∩ SC = Finset.Ico (2 * (k - d)) (2 * k - d) := by
    ext x
    simp only [SB, SC, Finset.mem_inter, Finset.mem_Ico]
    omega
  have hCA_inter : SC ∩ SA = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    simp only [SC, SA, Finset.mem_inter, Finset.mem_Ico] at hx
    omega
  have hAB_card : (A.1 ∩ B.1).card = d := by
    rw [finVertex_card_inter, hAB_inter, Nat.card_Ico]
    omega
  have hBC_card : (B.1 ∩ C.1).card = d := by
    rw [finVertex_card_inter, hBC_inter, Nat.card_Ico]
    omega
  have hCA_card : (C.1 ∩ A.1).card = 0 := by
    rw [finVertex_card_inter, hCA_inter, Finset.card_empty]
  have h2k : 2 * k ≤ Fintype.card (Fin (2 * k + 1)) := by
    rw [Fintype.card_fin]
    omega
  have hne : ¬ (Fintype.card (Fin (2 * k + 1)) = 2 * k ∧ 0 = 0) := by
    rw [Fintype.card_fin]
    omega
  have hedAB : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).edist A B = k := by
    rw [edist_generalizedJohnsonGraph_of_lt_inter (by omega) h2k hne (by omega),
      Fintype.card_fin, hAB_card]
    have hΔ : 2 * k + 1 - 2 * k + 2 * 0 = 1 := by omega
    rw [hΔ, Nat.sub_zero, _root_.ceilDiv_one, _root_.ceilDiv_one]
    congr 1
    omega
  have hedBC : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).edist B C = k := by
    rw [edist_generalizedJohnsonGraph_of_lt_inter (by omega) h2k hne (by omega),
      Fintype.card_fin, hBC_card]
    have hΔ : 2 * k + 1 - 2 * k + 2 * 0 = 1 := by omega
    rw [hΔ, Nat.sub_zero, _root_.ceilDiv_one, _root_.ceilDiv_one]
    congr 1
    omega
  have hadjCA : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).Adj C A :=
    (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ 0) C A).mpr hCA_card
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hedAB
  obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe hedBC
  refine ⟨A, p.append (q.append (.cons hadjCA .nil)), ?_⟩
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp, hq]
  omega

private lemma exists_odd_walk_oddGraph {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    ∃ (a : {s : Finset V // s.card = k})
      (w : (generalizedJohnsonGraph V k 0).Walk a a),
      w.length = 2 * k + 1 := by
  obtain ⟨a, w, hlen⟩ := exists_odd_walk_oddGraph_fin hk
  let iso := (generalizedJohnsonGraphIso (Fintype.equivFinOfCardEq hcard) k 0).symm
  exact ⟨iso a, w.map iso.toHom, by simp [hlen]⟩

end Helpers

/-! ### Odd Girth of Odd Graphs -/

section OddGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `2 < k` and `Fintype.card V = 2 * k + 1`, the odd graph `generalizedJohnsonGraph V k 0`
is not bipartite. -/
theorem not_isBipartite_oddGraph {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    ¬ (generalizedJohnsonGraph V k 0).IsBipartite := by
  obtain ⟨a, w, hlen⟩ := exists_odd_walk_oddGraph hk hcard
  intro hbip
  have heven := isBipartite_iff_forall_walk_even.mp hbip a w
  exact (Nat.not_even_iff_odd.mpr ⟨k, hlen⟩) heven

/-- For `2 < k` and `Fintype.card V = 2 * k + 1`, the extended odd girth of the odd graph
`generalizedJohnsonGraph V k 0` equals `2 * k + 1`. -/
theorem eoddGirth_oddGraph {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    (generalizedJohnsonGraph V k 0).eoddGirth = ((2 * k + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (two_mul_add_one_le_eoddGirth_oddGraph hk hcard)
  obtain ⟨_, w, hlen⟩ := exists_odd_walk_oddGraph hk hcard
  have hle := w.eoddGirth_le_length_of_odd ⟨k, hlen⟩
  rwa [hlen] at hle

/-- For `2 < k` and `Fintype.card V = 2 * k + 1`, the odd graph `generalizedJohnsonGraph V k 0`
is not bipartite and has odd girth `2 * k + 1`. -/
theorem oddGirth_oddGraph {k : ℕ} (hk : 2 < k) (hcard : Fintype.card V = 2 * k + 1) :
    ¬ (generalizedJohnsonGraph V k 0).IsBipartite ∧
      (generalizedJohnsonGraph V k 0).oddGirth = 2 * k + 1 := by
  refine ⟨not_isBipartite_oddGraph hk hcard, ?_⟩
  rw [oddGirth_def, eoddGirth_oddGraph hk hcard, ENat.toNat_natCast]

end OddGraph

end Papers.arxiv_2304_02864
