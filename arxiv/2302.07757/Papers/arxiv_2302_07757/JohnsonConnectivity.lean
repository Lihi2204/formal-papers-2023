module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs

import Papers.arxiv_2302_07757.Preliminaries

/-!
# White Sets, Zero Forcing, Degree, and Connectivity for Generalized Johnson Graphs

Construction and connectivity infrastructure for the upper bound in Subsection 4.1 of
`arXiv:2302.07757` (*On the diameter and
zero forcing number of some graph classes in the Johnson, Grassmann and Hamming association
scheme*):

1. **White set construction and cardinality**: `genJohnsonWhite n k s` (with definitional
   unfolding `genJohnsonWhite_def` and membership lemma `mem_genJohnsonWhite`) and its size
   $\binom{n - 2(k - s)}{s}$ (`card_genJohnsonWhite`).
2. **Zero forcing property**: `genJohnsonWhite_isZeroForcingSet`, showing that the complement
   $B = \mathcal{W}^c$ is a zero forcing set of `genJohnsonGraph n k S` whenever
   $S \subseteq \{0, \dots, k - 1\}$ is nonempty, $s = \min(S)$, and $n \ge 2k - s$.
3. **Minimum degree at least 2 and induced connectivity**: `genJohnsonGraph_deg_ge_two` and
   `genJohnsonB_induce_connected` under the sharp condition `S ≠ {0} ∨ 2 * k + 1 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_07757.genJohnsonWhite`, `genJohnsonWhite_def`, `mem_genJohnsonWhite`
- `Papers.arxiv_2302_07757.card_genJohnsonWhite`
- `Papers.arxiv_2302_07757.genJohnsonWhite_isZeroForcingSet`
- `Papers.arxiv_2302_07757.genJohnsonGraph_deg_ge_two`
- `Papers.arxiv_2302_07757.genJohnsonB_induce_connected`

## Source correspondence

- `main.tex`, Subsection 4.1 (,
  , lines 496–515).

## Formalization Notes

- For `S = {0}` and `n = 2 * k`, $J_{\{0\}}(2k, k) = K(2k, k)$ is a matching of disjoint edges:
  every vertex has degree `1` and the black set `B` is disconnected for `k ≥ 2`, so both
  `genJohnsonGraph_deg_ge_two` and `genJohnsonB_induce_connected` require the sharp hypothesis
  `S ≠ {0} ∨ 2 * k + 1 ≤ n`.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Adjacency, Degree, and Walk Helpers -/

section ConnectivityHelpers

private lemma one_lt_choose_of_pos_of_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    1 < m.choose r := by
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
  · simpa using hrm
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have h1 : 1 ≤ m'.choose (r' + 1) := Nat.choose_pos (by omega)
    have h2 : 1 ≤ m'.choose r' := Nat.choose_pos (by omega)
    omega

private lemma union_inter_eq_left {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hAB : A ⊆ B) (hCB : Disjoint C B) : (A ∪ C) ∩ B = A := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAB,
    Finset.disjoint_iff_inter_eq_empty.mp hCB, Finset.union_empty]

private lemma exists_ne_zero_of_ne_singleton {S : Finset ℕ} (h0 : 0 ∈ S) (hSne : S ≠ {0}) :
    ∃ r ∈ S, r ≠ 0 := by
  by_contra hnone; push Not at hnone; apply hSne; ext x
  simp only [Finset.mem_singleton]; exact ⟨hnone x, fun hx ↦ hx ▸ h0⟩

private lemma genJohnsonGraph_adj_of_inter_card {n k r : ℕ} {S : Finset ℕ}
    (hrS : r ∈ S) (hrk : r < k) {x y : {s : Finset (Fin n) // s.card = k}}
    (hcard : (x.1 ∩ y.1).card = r) :
    (genJohnsonGraph n k S).Adj x y := by
  refine ⟨fun heq ↦ ?_, by rwa [hcard]⟩
  have hk : (x.1 ∩ y.1).card = k := by rw [← heq, Finset.inter_self, x.2]
  omega

private lemma genJohnsonGraph_adj_of_disjoint {n k : ℕ} {S : Finset ℕ}
    (h0S : 0 ∈ S) (hk : 0 < k) {x y : {s : Finset (Fin n) // s.card = k}}
    (hdisj : Disjoint x.1 y.1) :
    (genJohnsonGraph n k S).Adj x y :=
  genJohnsonGraph_adj_of_inter_card h0S hk
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty])

private lemma chain_in_induce_of_steps {V : Type*} {G : SimpleGraph V} {B : Set V}
    {u z w : V} (hu : u ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (huz : G.Adj u z) (hzw : G.Adj z w) :
    (G.induce B).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  (Adj.reachable (show (G.induce B).Adj ⟨u, hu⟩ ⟨z, hz⟩ from huz)).trans
    (Adj.reachable (show (G.induce B).Adj ⟨z, hz⟩ ⟨w, hw⟩ from hzw))

private lemma genJohnsonGraph_deg_ge_two_of_mem {n k : ℕ} {S : Finset ℕ}
    {r : ℕ} (hrS : r ∈ S) (hrk : r < k) (hn : 2 * k - r ≤ n)
    (hcond : 1 ≤ r ∨ 2 * k + 1 ≤ n)
    (v : {s : Finset (Fin n) // s.card = k}) :
    ∃ w₁ w₂ : {s : Finset (Fin n) // s.card = k},
      w₁ ≠ w₂ ∧ (genJohnsonGraph n k S).Adj v w₁ ∧ (genJohnsonGraph n k S).Adj v w₂ := by
  have hcomp_card : (Finset.univ \ v.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ v.1), Finset.card_univ, Fintype.card_fin,
      v.2]
  let mkW (A C : Finset (Fin n)) (hA : A ⊆ v.1) (hC : C ⊆ Finset.univ \ v.1)
      (hAc : A.card = r) (hCc : C.card = k - r) : {s : Finset (Fin n) // s.card = k} :=
    ⟨A ∪ C, by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono hA hC), hAc, hCc]; omega⟩
  have hinter : ∀ {A C : Finset (Fin n)},
      A ⊆ v.1 → C ⊆ Finset.univ \ v.1 → (A ∪ C) ∩ v.1 = A := fun hA hC ↦
    union_inter_eq_left hA (Finset.disjoint_sdiff.mono_right hC).symm
  have hdiff : ∀ {A C : Finset (Fin n)},
      A ⊆ v.1 → C ⊆ Finset.univ \ v.1 → (A ∪ C) \ v.1 = C := fun hA hC ↦ by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA, Finset.empty_union,
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_sdiff.mono_right hC).symm]
  rcases hcond with hr1 | hn2k
  · obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq
      (show k - r ≤ (Finset.univ \ v.1).card by rw [hcomp_card]; omega)
    obtain ⟨A₁, hA₁m, A₂, hA₂m, hAne⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_powersetCard, v.2]; exact one_lt_choose_of_pos_of_lt hr1 hrk :
        1 < (v.1.powersetCard r).card)
    rw [Finset.mem_powersetCard] at hA₁m hA₂m
    refine ⟨mkW A₁ C hA₁m.1 hC_sub hA₁m.2 hC_card, mkW A₂ C hA₂m.1 hC_sub hA₂m.2 hC_card,
      fun heq ↦ hAne ?_,
      genJohnsonGraph_adj_of_inter_card hrS hrk
        (by rw [Finset.inter_comm, hinter hA₁m.1 hC_sub, hA₁m.2]),
      genJohnsonGraph_adj_of_inter_card hrS hrk
        (by rw [Finset.inter_comm, hinter hA₂m.1 hC_sub, hA₂m.2])⟩
    have h1 := congrArg (fun z : {s : Finset (Fin n) // s.card = k} ↦ z.1 ∩ v.1) heq
    dsimp only [mkW] at h1; rwa [hinter hA₁m.1 hC_sub, hinter hA₂m.1 hC_sub] at h1
  · obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (hrk.le.trans_eq v.2.symm)
    obtain ⟨C₁, hC₁m, C₂, hC₂m, hCne⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_powersetCard, hcomp_card]; exact one_lt_choose_of_pos_of_lt (by omega)
        (by omega) : 1 < ((Finset.univ \ v.1).powersetCard (k - r)).card)
    rw [Finset.mem_powersetCard] at hC₁m hC₂m
    refine ⟨mkW A C₁ hA_sub hC₁m.1 hA_card hC₁m.2, mkW A C₂ hA_sub hC₂m.1 hA_card hC₂m.2,
      fun heq ↦ hCne ?_,
      genJohnsonGraph_adj_of_inter_card hrS hrk
        (by rw [Finset.inter_comm, hinter hA_sub hC₁m.1, hA_card]),
      genJohnsonGraph_adj_of_inter_card hrS hrk
        (by rw [Finset.inter_comm, hinter hA_sub hC₂m.1, hA_card])⟩
    have h1 := congrArg (fun z : {s : Finset (Fin n) // s.card = k} ↦ z.1 \ v.1) heq
    dsimp only [mkW] at h1; rwa [hdiff hA_sub hC₁m.1, hdiff hA_sub hC₂m.1] at h1

/-- For `S ⊆ {0, ..., k - 1}` nonempty with `n ≥ 2 * k - S.min' hS_ne` and
`S ≠ {0} ∨ 2 * k + 1 ≤ n`, every vertex of `genJohnsonGraph n k S` has degree at least `2`. -/
theorem genJohnsonGraph_deg_ge_two {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hn : 2 * k - S.min' hS_ne ≤ n) (hcond : S ≠ {0} ∨ 2 * k + 1 ≤ n)
    (v : {s : Finset (Fin n) // s.card = k}) :
    ∃ w₁ w₂ : {s : Finset (Fin n) // s.card = k},
      w₁ ≠ w₂ ∧ (genJohnsonGraph n k S).Adj v w₁ ∧ (genJohnsonGraph n k S).Adj v w₂ := by
  set s := S.min' hS_ne
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  by_cases hs1 : 1 ≤ s
  · exact genJohnsonGraph_deg_ge_two_of_mem hs_mem hs_lt hn (Or.inl hs1) v
  · rcases hcond with hSne | hn2k
    · obtain ⟨r, hrS, hr0⟩ := exists_ne_zero_of_ne_singleton ((show s = 0 by omega) ▸ hs_mem) hSne
      exact genJohnsonGraph_deg_ge_two_of_mem hrS (Finset.mem_range.mp (hS_sub hrS))
        (by omega) (Or.inl (by omega)) v
    · exact genJohnsonGraph_deg_ge_two_of_mem hs_mem hs_lt hn (Or.inr hn2k) v

end ConnectivityHelpers

/-! ### 2. White Set Construction, Cardinality, and Zero Forcing -/

section GenJohnsonWhite

private def genJohnsonL (n k s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < k - s

private def genJohnsonR (n k s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ k - s ≤ i.1 ∧ i.1 < 2 * (k - s)

private lemma card_genJohnsonL {n k s : ℕ} (hn : k - s ≤ n) :
    (genJohnsonL n k s).card = k - s := by
  rw [← Fintype.card_fin (k - s)]
  refine (Finset.card_bij (fun j _ ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_)).symm
  exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma card_genJohnsonR {n k s : ℕ} (hn : 2 * (k - s) ≤ n) :
    (genJohnsonR n k s).card = k - s := by
  rw [← Fintype.card_fin (k - s)]
  refine (Finset.card_bij (fun j _ ↦ ⟨(k - s) + j.1, by omega⟩) ?_ ?_ ?_).symm
  · intro j _; simp only [genJohnsonR, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro _ _ _ _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
  · intro i hi; simp only [genJohnsonR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - (k - s), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma disjoint_genJohnsonL_R (n k s : ℕ) :
    Disjoint (genJohnsonL n k s) (genJohnsonR n k s) := by
  rw [Finset.disjoint_left]; intro x hxL hxR
  simp only [genJohnsonL, genJohnsonR, Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
  omega

/-- The white vertex set $\mathcal{W} = \{v \subseteq \mathrm{Fin}\, n : |v| = k,\;
\{0, \dots, k - s - 1\} \subseteq v,\; v \cap \{k - s, \dots, 2(k - s) - 1\} = \emptyset\}$
used in the zero forcing upper bound for `genJohnsonGraph n k S`. -/
def genJohnsonWhite (n k s : ℕ) : Finset {v : Finset (Fin n) // v.card = k} :=
  Finset.univ.filter fun v ↦
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k - s) ⊆ v.1 ∧
      Disjoint v.1 (Finset.univ.filter fun i : Fin n ↦ k - s ≤ i.1 ∧ i.1 < 2 * (k - s))

/-- Definitional unfolding of `genJohnsonWhite`. -/
lemma genJohnsonWhite_def (n k s : ℕ) :
    genJohnsonWhite n k s =
      Finset.univ.filter (fun v : {v : Finset (Fin n) // v.card = k} ↦
        (Finset.univ.filter fun i : Fin n ↦ i.1 < k - s) ⊆ v.1 ∧
          Disjoint v.1
            (Finset.univ.filter fun i : Fin n ↦ k - s ≤ i.1 ∧ i.1 < 2 * (k - s))) := by
  rfl

private lemma mem_genJohnsonWhite_LR {n k s : ℕ} {v : {v : Finset (Fin n) // v.card = k}} :
    v ∈ genJohnsonWhite n k s ↔ genJohnsonL n k s ⊆ v.1 ∧ Disjoint v.1 (genJohnsonR n k s) := by
  rw [genJohnsonWhite_def, Finset.mem_filter, and_iff_right (Finset.mem_univ v)]; rfl

/-- Membership characterization for `genJohnsonWhite`. -/
@[simp, grind =]
lemma mem_genJohnsonWhite {n k s : ℕ} {v : {v : Finset (Fin n) // v.card = k}} :
    v ∈ genJohnsonWhite n k s ↔
      (∀ i : Fin n, i.1 < k - s → i ∈ v.1) ∧
        (∀ i : Fin n, k - s ≤ i.1 → i.1 < 2 * (k - s) → i ∉ v.1) := by
  rw [mem_genJohnsonWhite_LR, Finset.subset_iff, Finset.disjoint_right]
  simp only [genJohnsonL, genJohnsonR, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

private lemma mem_genJohnsonB_iff {n k s : ℕ} (z : {v : Finset (Fin n) // v.card = k}) :
    z ∈ ((genJohnsonWhite n k s : Set _)ᶜ) ↔
      ¬ genJohnsonL n k s ⊆ z.1 ∨ (z.1 ∩ genJohnsonR n k s).Nonempty := by
  rw [Set.mem_compl_iff, Finset.mem_coe, mem_genJohnsonWhite_LR, not_and,
    Finset.not_disjoint_iff_nonempty_inter]
  tauto

/-- Cardinality of `genJohnsonWhite n k s`: when `s ≤ k` and `2 * (k - s) ≤ n`,
`|(genJohnsonWhite n k s)| = \binom{n - 2(k - s)}{s}`. -/
theorem card_genJohnsonWhite {n k s : ℕ} (hs : s ≤ k) (hn : 2 * (k - s) ≤ n) :
    (genJohnsonWhite n k s).card = (n - 2 * (k - s)).choose s := by
  let L := genJohnsonL n k s; let R := genJohnsonR n k s
  let U : Finset (Fin n) := Finset.univ \ (L ∪ R)
  have hLcard : L.card = k - s := card_genJohnsonL (by omega)
  have hRcard : R.card = k - s := card_genJohnsonR hn
  have hdisjLR : Disjoint L R := disjoint_genJohnsonL_R n k s
  have hUcard : U.card = n - 2 * (k - s) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisjLR, hLcard, hRcard]; omega
  have hdisj_LA : ∀ A ∈ U.powersetCard s, Disjoint L A := fun A hA ↦
    Finset.disjoint_left.mpr fun x hxL hxA ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hA).1 hxA)).2
        (Finset.mem_union_left _ hxL)
  let e : {v : {v : Finset (Fin n) // v.card = k} // v ∈ genJohnsonWhite n k s} ≃
      {A : Finset (Fin n) // A ∈ U.powersetCard s} :=
    { toFun := fun v ↦ ⟨v.1.1 \ L, by
        have hv := mem_genJohnsonWhite_LR.mp v.2
        rw [Finset.mem_powersetCard]
        refine ⟨fun t ht ↦ ?_, by rw [Finset.card_sdiff_of_subset hv.1, v.1.2, hLcard]; omega⟩
        rw [Finset.mem_sdiff] at ht; rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨Finset.mem_univ _, fun hLR ↦ hLR.elim ht.2 (Finset.disjoint_left.mp hv.2 ht.1)⟩⟩
      invFun := fun A ↦ ⟨⟨L ∪ A.1, by
        rw [Finset.card_union_of_disjoint (hdisj_LA A.1 A.2), hLcard,
          (Finset.mem_powersetCard.mp A.2).2]; omega⟩, mem_genJohnsonWhite_LR.mpr
        ⟨Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hdisjLR,
          Finset.disjoint_left.mpr fun t htA htR ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp A.2).1 htA)).2
              (Finset.mem_union_right _ htR)⟩⟩⟩
      left_inv := fun v ↦ Subtype.ext <| Subtype.ext <|
        Finset.union_sdiff_of_subset (mem_genJohnsonWhite_LR.mp v.2).1
      right_inv := fun A ↦ Subtype.ext <| by
        simp [Finset.sdiff_eq_self_of_disjoint (hdisj_LA A.1 A.2).symm] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    hUcard]

/-- For `S ⊆ {0, ..., k - 1}` nonempty with `s = S.min' hS_ne` and `n ≥ 2 * k - s`, the
complement of `genJohnsonWhite n k s` is a zero forcing set of `genJohnsonGraph n k S`. -/
theorem genJohnsonWhite_isZeroForcingSet {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hn : 2 * k - S.min' hS_ne ≤ n) :
    (genJohnsonGraph n k S).IsZeroForcingSet
      ((genJohnsonWhite n k (S.min' hS_ne) : Set {v : Finset (Fin n) // v.card = k})ᶜ) := by
  set s := S.min' hS_ne
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  let L := genJohnsonL n k s; let R := genJohnsonR n k s
  let W := genJohnsonWhite n k s
  let B : Set {v : Finset (Fin n) // v.card = k} := (W : Set _)ᶜ
  have hLcard : L.card = k - s := card_genJohnsonL (by omega)
  have hRcard : R.card = k - s := card_genJohnsonR (by omega)
  let w : {v : Finset (Fin n) // v.card = k} → {v : Finset (Fin n) // v.card = k} :=
    fun v ↦ if hv : v ∈ W then
      ⟨R ∪ (v.1 \ L), by
        have hv' := mem_genJohnsonWhite_LR.mp hv
        rw [Finset.card_union_of_disjoint (hv'.2.symm.mono_right Finset.sdiff_subset), hRcard,
          Finset.card_sdiff_of_subset hv'.1, v.2, hLcard]; omega⟩
    else v
  refine (genJohnsonGraph n k S).isZeroForcingSet_of_isForcingSeq
    (isForcingSeq_map_of_forall_zeroForces W.nodup_toList w fun v hv ↦ ?_) ?_
  · rw [Finset.mem_toList] at hv
    obtain ⟨hvL, hvR⟩ := mem_genJohnsonWhite_LR.mp hv
    have hw_eq : (w v).1 = R ∪ (v.1 \ L) := by simp [w, hv]
    have hLne : L.Nonempty := by rw [← Finset.card_pos, hLcard]; omega
    have hwB : w v ∈ B := by
      change w v ∈ (genJohnsonWhite n k s : Set _)ᶜ; rw [mem_genJohnsonB_iff]
      refine Or.inl fun hLsub ↦ ?_; obtain ⟨ℓ, hℓ⟩ := hLne; have hℓw := hLsub hℓ
      rw [hw_eq, Finset.mem_union, Finset.mem_sdiff] at hℓw
      exact hℓw.elim (Finset.disjoint_left.mp (disjoint_genJohnsonL_R n k s) hℓ) (fun h ↦ h.2 hℓ)
    have hvnB : v ∉ B := by simpa only [B, Set.mem_compl_iff, Finset.mem_coe, not_not] using hv
    have hint_eq : (w v).1 ∩ v.1 = v.1 \ L := by
      rw [hw_eq, Finset.union_comm]; exact union_inter_eq_left Finset.sdiff_subset hvR.symm
    have hadj : (genJohnsonGraph n k S).Adj (w v) v :=
      genJohnsonGraph_adj_of_inter_card hs_mem hs_lt
        (by rw [hint_eq, Finset.card_sdiff_of_subset hvL, v.2, hLcard, Nat.sub_sub_self hs_lt.le])
    refine ((genJohnsonGraph n k S).zeroForces_iff B (w v) v).mpr
      ⟨hwB, hvnB, hadj, fun u hau huB ↦ ?_⟩
    obtain ⟨huL, huR⟩ := mem_genJohnsonWhite_LR.mp
      (by simpa only [B, Set.mem_compl_iff, Finset.mem_coe, not_not] using huB)
    have hwu_int : (w v).1 ∩ u.1 = (v.1 \ L) ∩ (u.1 \ L) := by
      rw [hw_eq, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp huR.symm, Finset.empty_union]
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    by_contra huv
    have hdiff_ne : v.1 \ L ≠ u.1 \ L := fun heq ↦ huv <| Subtype.ext <| by
      rw [← Finset.union_sdiff_of_subset hvL, ← Finset.union_sdiff_of_subset huL, heq]
    have hlt_card : ((w v).1 ∩ u.1).card < s := by
      rw [hwu_int]
      have hss : (v.1 \ L) ∩ (u.1 \ L) ⊂ v.1 \ L :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hdiff_ne <|
          Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by
            rw [Finset.card_sdiff_of_subset hvL, Finset.card_sdiff_of_subset huL, v.2, u.2])⟩
      calc ((v.1 \ L) ∩ (u.1 \ L)).card < (v.1 \ L).card := Finset.card_lt_card hss
        _ = s := by rw [Finset.card_sdiff_of_subset hvL, v.2, hLcard]; omega
    exact Nat.not_lt_of_ge (Finset.min'_le S _ ((genJohnsonGraph_adj _ _).mp hau).2) hlt_card
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList,
      Set.mem_univ, iff_true, Set.mem_compl_iff, Finset.mem_coe]
    by_cases hv : v ∈ W
    · exact Or.inr ⟨(w v, v), ⟨v, hv, rfl⟩, rfl⟩
    · exact Or.inl hv

end GenJohnsonWhite

/-! ### 3. Connectivity of the Black Set -/

section GenJohnsonConnectivity

private lemma mem_genJohnsonWhite_zero_iff {n k : ℕ} (hk : k ≤ n)
    (z : {v : Finset (Fin n) // v.card = k}) :
    z ∈ (genJohnsonWhite n k 0 : Set _) ↔ z.1 = genJohnsonL n k 0 := by
  have hLcard : (genJohnsonL n k 0).card = k := by rw [card_genJohnsonL (by omega), Nat.sub_zero]
  rw [Finset.mem_coe, mem_genJohnsonWhite_LR]
  refine ⟨fun ⟨hLz, _⟩ ↦ (Finset.eq_of_subset_of_card_le hLz (by rw [hLcard, z.2])).symm,
    fun heq ↦ ⟨heq ▸ Finset.Subset.rfl, heq ▸ disjoint_genJohnsonL_R n k 0⟩⟩

private lemma exists_insert_diff_one {n k : ℕ}
    {u v : {s : Finset (Fin n) // s.card = k}} (hdiff1 : (u.1 \ v.1).card = 1) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ u.1 ∩ v.1 ∧ b ∉ u.1 ∩ v.1 ∧
      u.1 = insert a (u.1 ∩ v.1) ∧ v.1 = insert b (u.1 ∩ v.1) := by
  have hk1 : 1 ≤ k := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := u.1) (t := v.1))
    rw [u.2, hdiff1] at this; exact this
  have hAcard : (u.1 ∩ v.1).card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1; rw [u.2, hdiff1] at h; omega
  have hv_diff : (v.1 \ u.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [v.2, Finset.inter_comm, hAcard] at h; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hv_diff
  have ha := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
  have hb := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
  refine ⟨a, b, fun h ↦ hb.2 (h ▸ ha.1), fun h ↦ ha.2 (Finset.mem_inter.mp h).2,
    fun h ↦ hb.2 (Finset.mem_inter.mp h).1, ?_, ?_⟩
  · ext x; simp only [Finset.mem_insert, Finset.mem_inter]
    exact ⟨fun hx ↦ if h : x ∈ v.1 then Or.inr ⟨hx, h⟩ else
      Or.inl (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hx, h⟩)),
      by rintro (rfl | ⟨hx, _⟩); exacts [ha.1, hx]⟩
  · ext x; simp only [Finset.mem_insert, Finset.mem_inter]
    exact ⟨fun hx ↦ if h : x ∈ u.1 then Or.inr ⟨h, hx⟩ else
      Or.inl (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hx, h⟩)),
      by rintro (rfl | ⟨_, hx⟩); exacts [hb.1, hx]⟩

private lemma card_sdiff_insert_pair {n k : ℕ} {a b : Fin n} {A : Finset (Fin n)}
    (hab : a ≠ b) (haA : a ∉ A) (hbA : b ∉ A) (hAcard : A.card = k - 1) (hk1 : 1 ≤ k) :
    (Finset.univ \ insert a (insert b A)).card = n - (k + 1) := by
  have hcard_ins : (insert a (insert b A)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haA]), Finset.card_insert_of_notMem hbA,
      hAcard]; omega
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hcard_ins]

private lemma genJohnsonB_adj_diff_one_zero_of_ne {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hs0 : S.min' hS_ne = 0) (hk2 : 2 ≤ k) (hn : 2 * k ≤ n) (hSne : S ≠ {0})
    {u v : {v : Finset (Fin n) // v.card = k}}
    (hu : u ∈ ((genJohnsonWhite n k 0 : Set _)ᶜ))
    (hv : v ∈ ((genJohnsonWhite n k 0 : Set _)ᶜ))
    (hdiff1 : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce ((genJohnsonWhite n k 0 : Set _)ᶜ)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  let B : Set {v : Finset (Fin n) // v.card = k} := (genJohnsonWhite n k 0 : Set _)ᶜ
  have hAcard : (u.1 ∩ v.1).card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1; rw [u.2, hdiff1] at h; omega
  by_cases hk1S : k - 1 ∈ S
  · exact Adj.reachable (show ((genJohnsonGraph n k S).induce B).Adj ⟨u, hu⟩ ⟨v, hv⟩ from
      genJohnsonGraph_adj_of_inter_card hk1S (by omega) hAcard)
  · obtain ⟨r, hrS, hr0⟩ := exists_ne_zero_of_ne_singleton (hs0 ▸ Finset.min'_mem S hS_ne) hSne
    have hrk : r < k := Finset.mem_range.mp (hS_sub hrS)
    have hr_le : r ≤ k - 2 := by have : r ≠ k - 1 := fun h ↦ hk1S (h ▸ hrS); omega
    let U : Finset (Fin n) := Finset.univ \ (u.1 ∪ v.1)
    have hUcard : U.card = n - (k + 1) := by
      have hunion : (u.1 ∪ v.1).card = k + 1 := by
        have h := Finset.card_union_add_card_inter u.1 v.1; rw [u.2, v.2, hAcard] at h; omega
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hunion]
    obtain ⟨A₁, hA₁m, A₂, hA₂m, hAne⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_powersetCard, hAcard]
      exact one_lt_choose_of_pos_of_lt (by omega) (by omega) :
        1 < ((u.1 ∩ v.1).powersetCard r).card)
    rw [Finset.mem_powersetCard] at hA₁m hA₂m
    obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq
      (show k - r ≤ U.card by rw [hUcard]; omega)
    have hCu : Disjoint C u.1 :=
      (Finset.disjoint_sdiff.symm.mono_left hC_sub).mono_right Finset.subset_union_left
    have hCv : Disjoint C v.1 :=
      (Finset.disjoint_sdiff.symm.mono_left hC_sub).mono_right Finset.subset_union_right
    let mkZ (A' : Finset (Fin n)) (hA' : A' ⊆ u.1 ∩ v.1) (hA'c : A'.card = r) :
        {v : Finset (Fin n) // v.card = k} :=
      ⟨A' ∪ C, by
        rw [Finset.card_union_of_disjoint
          (hCu.symm.mono_left (hA'.trans Finset.inter_subset_left)), hA'c, hC_card]; omega⟩
    have hstep : ∀ (A' : Finset (Fin n)) (hA' : A' ⊆ u.1 ∩ v.1) (hA'c : A'.card = r),
        mkZ A' hA' hA'c ∈ B → ((genJohnsonGraph n k S).induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      fun A' hA' hA'c hzB ↦ chain_in_induce_of_steps hu hzB hv
        (genJohnsonGraph_adj_of_inter_card hrS hrk (by
          rw [Finset.inter_comm, show (mkZ A' hA' hA'c).1 ∩ u.1 = A' from
            union_inter_eq_left (hA'.trans Finset.inter_subset_left) hCu, hA'c]))
        (genJohnsonGraph_adj_of_inter_card hrS hrk (by
          rw [show (mkZ A' hA' hA'c).1 ∩ v.1 = A' from
            union_inter_eq_left (hA'.trans Finset.inter_subset_right) hCv, hA'c]))
    by_cases hz₁B : mkZ A₁ hA₁m.1 hA₁m.2 ∈ B
    · exact hstep A₁ hA₁m.1 hA₁m.2 hz₁B
    · refine hstep A₂ hA₂m.1 hA₂m.2 fun hz₂ ↦ hAne ?_
      have heq : (mkZ A₁ hA₁m.1 hA₁m.2).1 ∩ u.1 = (mkZ A₂ hA₂m.1 hA₂m.2).1 ∩ u.1 := by
        rw [(mem_genJohnsonWhite_zero_iff (by omega) _).mp (by simpa [B] using hz₁B),
          (mem_genJohnsonWhite_zero_iff (by omega) _).mp hz₂]
      rwa [union_inter_eq_left (hA₁m.1.trans Finset.inter_subset_left) hCu,
        union_inter_eq_left (hA₂m.1.trans Finset.inter_subset_left) hCu] at heq

private lemma genJohnsonB_adj_diff_one_zero_of_gt {n k : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hs0 : S.min' hS_ne = 0) (hk2 : 2 ≤ k) (hn2k : 2 * k + 1 ≤ n)
    {u v : {v : Finset (Fin n) // v.card = k}}
    (hu : u ∈ ((genJohnsonWhite n k 0 : Set _)ᶜ))
    (hv : v ∈ ((genJohnsonWhite n k 0 : Set _)ᶜ))
    (hdiff1 : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce ((genJohnsonWhite n k 0 : Set _)ᶜ)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  let L := genJohnsonL n k 0
  let B : Set {v : Finset (Fin n) // v.card = k} := (genJohnsonWhite n k 0 : Set _)ᶜ
  have hs_mem : 0 ∈ S := hs0 ▸ Finset.min'_mem S hS_ne
  obtain ⟨a, b, hab, haA, hbA, hu_eq, hv_eq⟩ := exists_insert_diff_one hdiff1
  set A := u.1 ∩ v.1
  have hAcard : A.card = k - 1 := by
    have h := congrArg Finset.card hu_eq; rw [u.2, Finset.card_insert_of_notMem haA] at h; omega
  let U : Finset (Fin n) := Finset.univ \ insert a (insert b A)
  have hUcard : U.card = n - (k + 1) := card_sdiff_insert_pair hab haA hbA hAcard (by omega)
  have hLcard : L.card = k := by rw [card_genJohnsonL (by omega), Nat.sub_zero]
  by_cases hUL : ∃ Z ⊆ U, Z.card = k ∧ Z ≠ L
  · obtain ⟨Z, hZU, hZk, hZL⟩ := hUL
    have hzB : (⟨Z, hZk⟩ : {v : Finset (Fin n) // v.card = k}) ∈ B :=
      fun hz ↦ hZL ((mem_genJohnsonWhite_zero_iff (by omega) ⟨Z, hZk⟩).mp hz)
    have hdisj_sub : ∀ {S₁ : Finset (Fin n)}, S₁ ⊆ insert a (insert b A) → Disjoint Z S₁ :=
      fun hS₁ ↦ (Finset.disjoint_sdiff.symm.mono_left hZU).mono_right hS₁
    exact chain_in_induce_of_steps hu hzB hv
      (genJohnsonGraph_adj_of_disjoint hs_mem (by omega)
        (hdisj_sub (hu_eq ▸ Finset.insert_subset_insert a (Finset.subset_insert b A))).symm)
      (genJohnsonGraph_adj_of_disjoint hs_mem (by omega)
        (hdisj_sub (hv_eq ▸ Finset.subset_insert a (insert b A))))
  · push Not at hUL
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp (by rw [hLcard]; omega)
    have hU_eq_L : U = L := by
      obtain ⟨Z, hZU, hZk⟩ := Finset.exists_subset_card_eq (show k ≤ U.card by rw [hUcard]; omega)
      have hZL : Z = L := hUL Z hZU hZk; subst hZL
      by_contra hne_UL
      obtain ⟨x, hxU, hxL⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hZU, Ne.symm hne_UL⟩)
      have hZ'k : (insert x (L.erase ℓ₀)).card = k := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hxL (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hℓ₀, hLcard]; omega
      exact hxL ((hUL _ (Finset.insert_subset hxU ((Finset.erase_subset _ _).trans hZU)) hZ'k) ▸
        Finset.mem_insert_self _ _)
    have hdisj_L_ins : Disjoint L (insert a (insert b A)) := hU_eq_L ▸ Finset.disjoint_sdiff.symm
    let L' := L.erase ℓ₀
    have hL'card : L'.card = k - 1 := by rw [Finset.card_erase_of_mem hℓ₀, hLcard]
    have haL : a ∉ L := Finset.disjoint_right.mp hdisj_L_ins (Finset.mem_insert_self _ _)
    have hbL : b ∉ L := Finset.disjoint_right.mp hdisj_L_ins
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hAL : Disjoint A L := hdisj_L_ins.symm.mono_left
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have hAL' : Disjoint A L' := hAL.mono_right (Finset.erase_subset _ _)
    let z₁ : {v : Finset (Fin n) // v.card = k} := ⟨insert b L', by
      rw [Finset.card_insert_of_notMem (fun h ↦ hbL (Finset.mem_of_mem_erase h)), hL'card]; omega⟩
    let z₂ : {v : Finset (Fin n) // v.card = k} := ⟨insert ℓ₀ A, by
      rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hAL hℓ₀), hAcard]; omega⟩
    let z₃ : {v : Finset (Fin n) // v.card = k} := ⟨insert a L', by
      rw [Finset.card_insert_of_notMem (fun h ↦ haL (Finset.mem_of_mem_erase h)), hL'card]; omega⟩
    have hz_memB : ∀ {z : {v : Finset (Fin n) // v.card = k}} (x : Fin n),
        x ∈ z.1 → x ∉ L → z ∈ B := fun x hxz hxL hz ↦ by
      have heq : _ = L := (mem_genJohnsonWhite_zero_iff (by omega) _).mp hz; exact hxL (heq ▸ hxz)
    have hz₁B : z₁ ∈ B := hz_memB b (Finset.mem_insert_self _ _) hbL
    have hz₃B : z₃ ∈ B := hz_memB a (Finset.mem_insert_self _ _) haL
    have hz₂B : z₂ ∈ B := by
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [hAcard]; omega)
      exact hz_memB a₀ (Finset.mem_insert_of_mem ha₀) (Finset.disjoint_left.mp hAL ha₀)
    have hd_insL' : ∀ {x y : Fin n} (hxy : x ≠ y) (hxL : x ∉ L) (hyA : y ∉ A),
        Disjoint (insert x A) (insert y L') := fun hxy hxL hyA ↦
      Finset.disjoint_insert_left.mpr ⟨fun h ↦ (Finset.mem_insert.mp h).elim hxy
        (fun h' ↦ hxL (Finset.mem_of_mem_erase h')), Finset.disjoint_insert_right.mpr ⟨hyA, hAL'⟩⟩
    have hd_insℓ : ∀ {x : Fin n} (hxL : x ∉ L) (hxA : x ∉ A),
        Disjoint (insert x L') (insert ℓ₀ A) := fun hxL hxA ↦
      Finset.disjoint_insert_left.mpr ⟨fun h ↦ (Finset.mem_insert.mp h).elim
        (fun h' ↦ hxL (h' ▸ hℓ₀)) hxA,
        Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase _ _, hAL'.symm⟩⟩
    exact (chain_in_induce_of_steps hu hz₁B hz₂B
      (genJohnsonGraph_adj_of_disjoint hs_mem (by omega) (hu_eq ▸ hd_insL' hab haL hbA))
      (genJohnsonGraph_adj_of_disjoint hs_mem (by omega) (hd_insℓ hbL hbA))).trans
      (chain_in_induce_of_steps hz₂B hz₃B hv
        (genJohnsonGraph_adj_of_disjoint hs_mem (by omega) (hd_insℓ haL haA).symm)
        (genJohnsonGraph_adj_of_disjoint hs_mem (by omega)
          (hv_eq ▸ (hd_insL' hab.symm hbL haA).symm)))

private lemma genJohnsonB_adj_diff_one_edge {n k : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hs1 : S.min' hS_ne = 1) (hk3 : 3 ≤ k) (hn : n = 2 * k - 1)
    {u v : {v : Finset (Fin n) // v.card = k}}
    (hu : u ∈ ((genJohnsonWhite n k 1 : Set _)ᶜ))
    (hv : v ∈ ((genJohnsonWhite n k 1 : Set _)ᶜ))
    (hdiff1 : (u.1 \ v.1).card = 1)
    (hRA : genJohnsonR n k 1 ⊆ u.1 ∩ v.1) :
    ((genJohnsonGraph n k S).induce ((genJohnsonWhite n k 1 : Set _)ᶜ)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  let R := genJohnsonR n k 1
  let B : Set {v : Finset (Fin n) // v.card = k} := (genJohnsonWhite n k 1 : Set _)ᶜ
  have hs_mem : (1 : ℕ) ∈ S := hs1 ▸ Finset.min'_mem S hS_ne
  have hRcard : R.card = k - 1 := card_genJohnsonR (by omega)
  obtain ⟨a, b, hab, haA, hbA, hu_eq, hv_eq⟩ := exists_insert_diff_one hdiff1
  have hAcard : (u.1 ∩ v.1).card = k - 1 := by
    have h := congrArg Finset.card hu_eq; rw [u.2, Finset.card_insert_of_notMem haA] at h; omega
  have hRA_eq : R = u.1 ∩ v.1 := Finset.eq_of_subset_of_card_le hRA (by rw [hRcard, hAcard])
  obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by rw [hRcard]; omega : 0 < R.card)
  obtain ⟨r', hr'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hrR, hRcard]; omega : 0 < (R.erase r).card)
  have hr_nu : r ∈ u.1 := hu_eq ▸ Finset.mem_insert_of_mem (hRA hrR)
  have hr_nv : r ∈ v.1 := hv_eq ▸ Finset.mem_insert_of_mem (hRA hrR)
  have card_compl : ∀ (S₁ : Finset (Fin n)), S₁.card = k → r ∈ S₁ →
      (insert r (Finset.univ \ S₁)).card = k := fun S₁ hSc hrS₁ ↦ by
    rw [Finset.card_insert_of_notMem (by simp [hrS₁]),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSc]
    omega
  have ha_nR : a ∉ R := fun h ↦ haA (hRA_eq ▸ h)
  have hb_nR : b ∉ R := fun h ↦ hbA (hRA_eq ▸ h)
  have hau : a ∈ u.1 := hu_eq ▸ Finset.mem_insert_self _ _
  have hbv : b ∈ v.1 := hv_eq ▸ Finset.mem_insert_self _ _
  have hW₀c : (insert a (insert b (R.erase r))).card = k := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim
          hab (fun h' ↦ ha_nR (Finset.mem_of_mem_erase h'))),
      Finset.card_insert_of_notMem (fun h ↦ hb_nR (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hrR, hRcard]; omega
  let z₁ : {v : Finset (Fin n) // v.card = k} :=
    ⟨insert r (Finset.univ \ u.1), card_compl u.1 u.2 hr_nu⟩
  let w₀ : {v : Finset (Fin n) // v.card = k} := ⟨insert a (insert b (R.erase r)), hW₀c⟩
  let z' : {v : Finset (Fin n) // v.card = k} :=
    ⟨insert r (Finset.univ \ v.1), card_compl v.1 v.2 hr_nv⟩
  have hz₁B : z₁ ∈ B := (mem_genJohnsonB_iff z₁).mpr
    (Or.inr ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hrR⟩⟩)
  have hw₀B : w₀ ∈ B := (mem_genJohnsonB_iff w₀).mpr (Or.inr ⟨r', Finset.mem_inter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr'), Finset.mem_of_mem_erase hr'⟩⟩)
  have hz'B : z' ∈ B := (mem_genJohnsonB_iff z').mpr
    (Or.inr ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hrR⟩⟩)
  have hint_compl : ∀ (S₁ : Finset (Fin n)) (x y : Fin n), x ∈ S₁ → y ∉ S₁ → r ∈ S₁ →
      x ∉ R → R.erase r ⊆ S₁ →
      (insert r (Finset.univ \ S₁)) ∩ insert x (insert y (R.erase r)) = {y} := by
    intro S₁ x y hxS hyS hrS₁ hxR hRS₁
    ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr hyS, Or.inr (Or.inl rfl)⟩⟩
    rintro ⟨rfl | htS, rfl | rfl | ⟨htr, htR⟩⟩
    · exact False.elim (hxR hrR)
    · rfl
    · exact False.elim (htr rfl)
    · exact False.elim (htS hxS)
    · rfl
    · exact False.elim (htS (hRS₁ (Finset.mem_erase.mpr ⟨htr, htR⟩)))
  have hinter_self : ∀ {S₁ : Finset (Fin n)}, r ∈ S₁ → (insert r (Finset.univ \ S₁)) ∩ S₁ = {r} :=
    fun hrS₁ ↦ by
      rw [Finset.insert_inter_of_mem hrS₁,
        Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint]; rfl
  have hint_z₁w₀ : z₁.1 ∩ w₀.1 = {b} :=
    hint_compl u.1 a b hau (fun h ↦ hbA (Finset.mem_inter.mpr ⟨h, hbv⟩)) hr_nu ha_nR
      ((Finset.erase_subset _ _).trans (hRA_eq ▸ Finset.inter_subset_left))
  have hint_w₀z' : w₀.1 ∩ z'.1 = {a} := by
    change insert a (insert b (R.erase r)) ∩ insert r (Finset.univ \ v.1) = {a}
    rw [Finset.inter_comm, Finset.insert_comm a b]
    exact hint_compl v.1 b a hbv (fun h ↦ haA (Finset.mem_inter.mpr ⟨hau, h⟩)) hr_nv hb_nR
      ((Finset.erase_subset _ _).trans (hRA_eq ▸ Finset.inter_subset_right))
  exact (chain_in_induce_of_steps hu hz₁B hw₀B
    (genJohnsonGraph_adj_of_inter_card hs_mem (by omega)
      (by rw [Finset.inter_comm, hinter_self hr_nu, Finset.card_singleton]))
    (genJohnsonGraph_adj_of_inter_card hs_mem (by omega)
      (by rw [hint_z₁w₀, Finset.card_singleton]))).trans
    (chain_in_induce_of_steps hw₀B hz'B hv
      (genJohnsonGraph_adj_of_inter_card hs_mem (by omega)
        (by rw [hint_w₀z', Finset.card_singleton]))
      (genJohnsonGraph_adj_of_inter_card hs_mem (by omega)
        (by rw [hinter_self hr_nv, Finset.card_singleton])))

private lemma genJohnsonB_adj_diff_one_pos {n k s : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hs_eq : S.min' hS_ne = s) (hspos : 0 < s) (hslt1 : s < k - 1)
    (hn : 2 * k - s ≤ n)
    {u v : {v : Finset (Fin n) // v.card = k}}
    (hu : u ∈ ((genJohnsonWhite n k s : Set _)ᶜ))
    (hv : v ∈ ((genJohnsonWhite n k s : Set _)ᶜ))
    (hdiff1 : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce ((genJohnsonWhite n k s : Set _)ᶜ)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  let R := genJohnsonR n k s
  let B : Set {v : Finset (Fin n) // v.card = k} := (genJohnsonWhite n k s : Set _)ᶜ
  have hs_mem : s ∈ S := hs_eq ▸ Finset.min'_mem S hS_ne
  have hs_lt : s < k := by omega
  have hRcard : R.card = k - s := card_genJohnsonR (by omega)
  obtain ⟨a, b, hab, haA, hbA, hu_eq, hv_eq⟩ := exists_insert_diff_one hdiff1
  set A := u.1 ∩ v.1
  have hAcard : A.card = k - 1 := by
    have h := congrArg Finset.card hu_eq; rw [u.2, Finset.card_insert_of_notMem haA] at h; omega
  let U : Finset (Fin n) := Finset.univ \ insert a (insert b A)
  have hUsub_disj : Disjoint (insert a (insert b A)) U := Finset.disjoint_sdiff
  have hUcard : U.card = n - (k + 1) := card_sdiff_insert_pair hab haA hbA hAcard (by omega)
  have hU_k_s_1 : k - s - 1 ≤ U.card := by rw [hUcard]; omega
  have hA_s_1 : s - 1 ≤ A.card := by rw [hAcard]; omega
  have hau : a ∈ u.1 := hu_eq ▸ Finset.mem_insert_self _ _
  have hbv : b ∈ v.1 := hv_eq ▸ Finset.mem_insert_self _ _
  have hav : a ∉ v.1 := fun h ↦ haA (Finset.mem_inter.mpr ⟨hau, h⟩)
  have hbu : b ∉ u.1 := fun h ↦ hbA (Finset.mem_inter.mpr ⟨h, hbv⟩)
  have make_typeB : ∀ (A₀ C₀ : Finset (Fin n)),
      A₀ ⊆ A → A₀.card = s - 1 → C₀ ⊆ U → C₀.card = k - s - 1 →
      (∀ hc : (insert a (insert b (A₀ ∪ C₀))).card = k,
        (⟨insert a (insert b (A₀ ∪ C₀)), hc⟩ : {v : Finset (Fin n) // v.card = k}) ∈ B) →
      ((genJohnsonGraph n k S).induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro A₀ C₀ hA₀ hA₀c hC₀ hC₀c hzB
    have hdisj_AC : Disjoint A₀ C₀ := (hUsub_disj.mono_right hC₀).mono_left
      (hA₀.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
    have hna : a ∉ A₀ ∪ C₀ := fun h ↦ (Finset.mem_union.mp h).elim (fun h ↦ haA (hA₀ h))
      (Finset.disjoint_left.mp hUsub_disj (Finset.mem_insert_self _ _) ∘ (hC₀ ·))
    have hnb : b ∉ A₀ ∪ C₀ := fun h ↦ (Finset.mem_union.mp h).elim (fun h ↦ hbA (hA₀ h))
      (Finset.disjoint_left.mp hUsub_disj
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ∘ (hC₀ ·))
    have hZc : (insert a (insert b (A₀ ∪ C₀))).card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hna]), Finset.card_insert_of_notMem hnb,
        Finset.card_union_of_disjoint hdisj_AC, hA₀c, hC₀c]; omega
    have hCu : Disjoint C₀ u.1 := (hUsub_disj.symm.mono_left hC₀).mono_right
      (by rw [hu_eq]; exact Finset.insert_subset_insert a (Finset.subset_insert b A))
    have hCv : Disjoint C₀ v.1 := (hUsub_disj.symm.mono_left hC₀).mono_right
      (by rw [hv_eq]; exact Finset.subset_insert a (insert b A))
    have hzu : (insert a (insert b (A₀ ∪ C₀))) ∩ u.1 = insert a A₀ := by
      rw [Finset.insert_inter_of_mem hau, Finset.insert_inter_of_notMem hbu,
        union_inter_eq_left (hA₀.trans (hu_eq ▸ Finset.subset_insert _ _)) hCu]
    have hzv : (insert a (insert b (A₀ ∪ C₀))) ∩ v.1 = insert b A₀ := by
      rw [Finset.insert_inter_of_notMem hav, Finset.insert_inter_of_mem hbv,
        union_inter_eq_left (hA₀.trans (hv_eq ▸ Finset.subset_insert _ _)) hCv]
    exact chain_in_induce_of_steps hu (hzB hZc) hv
      (genJohnsonGraph_adj_of_inter_card hs_mem hs_lt (by
        rw [Finset.inter_comm]; change (insert a (insert b (A₀ ∪ C₀)) ∩ u.1).card = s
        rw [hzu, Finset.card_insert_of_notMem (fun h ↦ haA (hA₀ h)), hA₀c]; omega))
      (genJohnsonGraph_adj_of_inter_card hs_mem hs_lt (by
        change (insert a (insert b (A₀ ∪ C₀)) ∩ v.1).card = s
        rw [hzv, Finset.card_insert_of_notMem (fun h ↦ hbA (hA₀ h)), hA₀c]; omega))
  by_cases habR : a ∈ R ∨ b ∈ R
  · obtain ⟨A₀, hA₀, hA₀c⟩ := Finset.exists_subset_card_eq hA_s_1
    obtain ⟨C₀, hC₀, hC₀c⟩ := Finset.exists_subset_card_eq hU_k_s_1
    refine make_typeB A₀ C₀ hA₀ hA₀c hC₀ hC₀c fun _ ↦ (mem_genJohnsonB_iff _).mpr (Or.inr ?_)
    exact habR.elim (fun h ↦ ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩)
      (fun h ↦ ⟨b, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩⟩)
  · push Not at habR
    by_cases hUR : (U ∩ R).Nonempty
    · obtain ⟨r, hr⟩ := hUR; rw [Finset.mem_inter] at hr
      obtain ⟨A₀, hA₀, hA₀c⟩ := Finset.exists_subset_card_eq hA_s_1
      obtain ⟨C₀', hC₀', hC₀'c⟩ := Finset.exists_subset_card_eq
        (show k - s - 1 - 1 ≤ (U.erase r).card by rw [Finset.card_erase_of_mem hr.1]; omega)
      refine make_typeB A₀ (insert r C₀') hA₀ hA₀c
        (Finset.insert_subset hr.1 (hC₀'.trans (Finset.erase_subset _ _)))
        (by rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hC₀' h)).1 rfl),
          hC₀'c]; omega) fun _ ↦ (mem_genJohnsonB_iff _).mpr (Or.inr ⟨r, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_insert_self _ _))), hr.2⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hUR
      have hRA : R ⊆ A := fun r hrR ↦ by
        have hr_ins : r ∈ insert a (insert b A) := by
          by_contra hnot
          exact Finset.disjoint_left.mp hUR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hrR
        rcases Finset.mem_insert.mp hr_ins with rfl | hr2
        · exact False.elim (habR.1 hrR)
        · exact (Finset.mem_insert.mp hr2).elim (fun h ↦ False.elim (habR.2 (h ▸ hrR))) id
      obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by rw [hRcard]; omega : 0 < R.card)
      by_cases hs2 : 2 ≤ s
      · obtain ⟨A₀', hA₀', hA₀'c⟩ := Finset.exists_subset_card_eq
          (show s - 1 - 1 ≤ (A.erase r).card by rw [Finset.card_erase_of_mem (hRA hrR)]; omega)
        obtain ⟨C₀, hC₀, hC₀c⟩ := Finset.exists_subset_card_eq hU_k_s_1
        refine make_typeB (insert r A₀') C₀
          (Finset.insert_subset (hRA hrR) (hA₀'.trans (Finset.erase_subset _ _)))
          (by rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hA₀' h)).1 rfl),
            hA₀'c]; omega) hC₀ hC₀c fun _ ↦ (mem_genJohnsonB_iff _).mpr (Or.inr
              ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_insert_self _ _))), hrR⟩⟩)
      · obtain rfl : s = 1 := by omega
        by_cases hn2k : 2 * k ≤ n
        · obtain ⟨C₀, hC₀, hC₀c⟩ := Finset.exists_subset_card_eq
            (show k - 1 ≤ U.card by rw [hUcard]; omega)
          have hrU : r ∉ C₀ := fun hrC ↦ Finset.disjoint_left.mp hUsub_disj
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hRA hrR))) (hC₀ hrC)
          let z : {v : Finset (Fin n) // v.card = k} :=
            ⟨insert r C₀, by rw [Finset.card_insert_of_notMem hrU, hC₀c]; omega⟩
          have hzB : z ∈ B := (mem_genJohnsonB_iff z).mpr
            (Or.inr ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hrR⟩⟩)
          have hzu : z.1 ∩ u.1 = {r} := by
            change (insert r C₀) ∩ u.1 = {r}
            rw [Finset.insert_inter_of_mem (hu_eq ▸ Finset.mem_insert_of_mem (hRA hrR)),
              Finset.disjoint_iff_inter_eq_empty.mp ((hUsub_disj.symm.mono_left hC₀).mono_right
                (by rw [hu_eq]; exact Finset.insert_subset_insert a (Finset.subset_insert b A)))]
            rfl
          have hzv : z.1 ∩ v.1 = {r} := by
            change (insert r C₀) ∩ v.1 = {r}
            rw [Finset.insert_inter_of_mem (hv_eq ▸ Finset.mem_insert_of_mem (hRA hrR)),
              Finset.disjoint_iff_inter_eq_empty.mp ((hUsub_disj.symm.mono_left hC₀).mono_right
                (by rw [hv_eq]; exact Finset.subset_insert a (insert b A)))]; rfl
          exact chain_in_induce_of_steps hu hzB hv
            (genJohnsonGraph_adj_of_inter_card hs_mem hs_lt
              (by rw [Finset.inter_comm, hzu, Finset.card_singleton]))
            (genJohnsonGraph_adj_of_inter_card hs_mem hs_lt (by rw [hzv, Finset.card_singleton]))
        · exact genJohnsonB_adj_diff_one_edge hS_ne hs_eq (by omega) (by omega) hu hv hdiff1 hRA

private lemma genJohnsonB_adj_diff_one_reachable {n k s : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty) (hs_eq : S.min' hS_ne = s)
    (hn : 2 * k - s ≤ n) (hcond : S ≠ {0} ∨ 2 * k + 1 ≤ n)
    {u v : {v : Finset (Fin n) // v.card = k}}
    (hu : u ∈ ((genJohnsonWhite n k s : Set _)ᶜ))
    (hv : v ∈ ((genJohnsonWhite n k s : Set _)ᶜ))
    (hdiff1 : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce ((genJohnsonWhite n k s : Set _)ᶜ)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hs_mem : s ∈ S := hs_eq ▸ Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  have hAcard : (u.1 ∩ v.1).card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1; rw [u.2, hdiff1] at h; omega
  by_cases hsk1 : s = k - 1
  · exact Adj.reachable (show ((genJohnsonGraph n k S).induce
        ((genJohnsonWhite n k s : Set _)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from
      genJohnsonGraph_adj_of_inter_card hs_mem hs_lt (hAcard.trans hsk1.symm))
  · have hslt1 : s < k - 1 := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · rcases hcond with hSne | hn2k
      · exact genJohnsonB_adj_diff_one_zero_of_ne hS_sub hS_ne hs_eq (by omega) (by omega) hSne
          hu hv hdiff1
      · exact genJohnsonB_adj_diff_one_zero_of_gt hS_ne hs_eq (by omega) hn2k hu hv hdiff1
    · exact genJohnsonB_adj_diff_one_pos hS_ne hs_eq hspos hslt1 hn hu hv hdiff1

/-- For `S ⊆ {0, ..., k - 1}` nonempty with `s = S.min' hS_ne`, `n ≥ 2 * k - s`, and
`S ≠ {0} ∨ 2 * k + 1 ≤ n`, the subgraph of `genJohnsonGraph n k S` induced on the complement of
`genJohnsonWhite n k s` is connected. -/
theorem genJohnsonB_induce_connected {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hn : 2 * k - S.min' hS_ne ≤ n) (hcond : S ≠ {0} ∨ 2 * k + 1 ≤ n) :
    ((genJohnsonGraph n k S).induce
      ((genJohnsonWhite n k (S.min' hS_ne) :
        Set {v : Finset (Fin n) // v.card = k})ᶜ)).Connected := by
  set s := S.min' hS_ne
  let L := genJohnsonL n k s; let R := genJohnsonR n k s
  let B : Set {v : Finset (Fin n) // v.card = k} := (genJohnsonWhite n k s : Set _)ᶜ
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub (Finset.min'_mem S hS_ne))
  have hBne : B.Nonempty := by
    have hLcard : L.card = k - s := card_genJohnsonL (by omega)
    have hRcard : R.card = k - s := card_genJohnsonR (by omega)
    have hcomp_card : (Finset.univ \ (L ∪ R)).card = n - 2 * (k - s) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (disjoint_genJohnsonL_R n k s), hLcard, hRcard]; omega
    obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq
      (show s ≤ (Finset.univ \ (L ∪ R)).card by rw [hcomp_card]; omega)
    let b₀ : {v : Finset (Fin n) // v.card = k} := ⟨R ∪ T₀, by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxR hxT ↦
        (Finset.mem_sdiff.mp (hT₀sub hxT)).2 (Finset.mem_union_right _ hxR)),
        hRcard, hT₀card]; omega⟩
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hRcard]; omega : 0 < R.card)
    exact ⟨b₀, (mem_genJohnsonB_iff b₀).mpr
      (Or.inr ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hr, hr⟩⟩)⟩
  have hreach_all : ∀ d : ℕ, ∀ u v : {v : Finset (Fin n) // v.card = k},
      (hu : u ∈ B) → (hv : v ∈ B) → (u.1 \ v.1).card = d →
      ((genJohnsonGraph n k S).induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v hu hv hd
      rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
      · have huv : u = v := Subtype.ext <| Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega)))
          (by rw [u.2, v.2])
        subst huv; exact Reachable.refl _
      · exact genJohnsonB_adj_diff_one_reachable hS_sub hS_ne rfl hn hcond hu hv hd
      · have hv_diff_ge2 : 2 ≤ (v.1 \ u.1).card := by
          have hu1 := Finset.card_sdiff_add_card_inter u.1 v.1
          have hv1 := Finset.card_sdiff_add_card_inter v.1 u.1
          rw [u.2] at hu1; rw [v.2, Finset.inter_comm] at hv1; omega
        have erase_pos : ∀ (S₁ : Finset (Fin n)) (x : Fin n),
            2 ≤ S₁.card → 0 < (S₁.erase x).card := fun S₁ x h2 ↦ by
          by_cases h : x ∈ S₁
          · rw [Finset.card_erase_of_mem h]; omega
          · have := Finset.card_le_card (s := S₁) (t := S₁.erase x)
              fun y hy ↦ Finset.mem_erase.mpr ⟨fun heq ↦ h (heq ▸ hy), hy⟩
            omega
        have hstep_ab : ∃ a ∈ u.1 \ v.1, ∃ b ∈ v.1 \ u.1,
            ∀ hc : (insert b (u.1.erase a)).card = k,
              (⟨insert b (u.1.erase a), hc⟩ : {v : Finset (Fin n) // v.card = k}) ∈ B := by
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (u.1 \ v.1).card)
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < (v.1 \ u.1).card)
          rcases (mem_genJohnsonB_iff u).mp hu with huL | huR
          · obtain ⟨ℓ, hℓL, hℓu⟩ := Finset.not_subset.mp huL
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (erase_pos (v.1 \ u.1) ℓ hv_diff_ge2)
            refine ⟨a₀, ha₀, b, Finset.mem_of_mem_erase hb, fun hc ↦ (mem_genJohnsonB_iff _).mpr
              (Or.inl fun hsub ↦ ?_)⟩
            rcases Finset.mem_insert.mp (hsub hℓL) with rfl | hℓ_er
            · exact (Finset.mem_erase.mp hb).1 rfl
            · exact hℓu (Finset.mem_of_mem_erase hℓ_er)
          · obtain ⟨r, hr⟩ := huR; rw [Finset.mem_inter] at hr
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (erase_pos (u.1 \ v.1) r (by omega))
            exact ⟨a, Finset.mem_of_mem_erase ha, b₀, hb₀, fun hc ↦ (mem_genJohnsonB_iff _).mpr
              (Or.inr ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp ha).1 h.symm, hr.1⟩), hr.2⟩⟩)⟩
        obtain ⟨a, ha, b, hb, hu'B⟩ := hstep_ab
        have hau : a ∈ u.1 := (Finset.mem_sdiff.mp ha).1
        have hbv : b ∈ v.1 := (Finset.mem_sdiff.mp hb).1
        have hbu : b ∉ u.1 := (Finset.mem_sdiff.mp hb).2
        have hc_u' : (insert b (u.1.erase a)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hbu (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hau, u.2]; omega
        let u' : {v : Finset (Fin n) // v.card = k} := ⟨insert b (u.1.erase a), hc_u'⟩
        have hdiff_uu' : (u.1 \ u'.1).card = 1 := by
          rw [show u.1 \ u'.1 = {a} by
            ext x; simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton]
            exact ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hxa ↦ hnot (Or.inr ⟨hxa, hx⟩),
              by rintro rfl; exact ⟨hau, fun h ↦
                h.elim (fun h ↦ hbu (h ▸ hau)) (fun h ↦ h.1 rfl)⟩⟩, Finset.card_singleton]
        have hdiff_u'v : (u'.1 \ v.1).card = d - 1 := by
          rw [show u'.1 \ v.1 = (u.1 \ v.1).erase a by
            ext x; simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            exact ⟨by
                rintro ⟨rfl | ⟨hxa, hxu⟩, hxv⟩
                exacts [False.elim (hxv hbv), ⟨hxa, hxu, hxv⟩],
              fun ⟨hxa, hxu, hxv⟩ ↦ ⟨Or.inr ⟨hxa, hxu⟩, hxv⟩⟩,
            Finset.card_erase_of_mem ha, hd]
        exact (genJohnsonB_adj_diff_one_reachable hS_sub hS_ne rfl hn hcond hu (hu'B hc_u')
          hdiff_uu').trans (ih (d - 1) (by omega) u' v (hu'B hc_u') hv hdiff_u'v)
  obtain ⟨b₀, hb₀⟩ := hBne
  exact { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hreach_all (u.1 \ v.1).card u v hu hv rfl
          nonempty := ⟨⟨b₀, hb₀⟩⟩ }

end GenJohnsonConnectivity

end Papers.arxiv_2302_07757
