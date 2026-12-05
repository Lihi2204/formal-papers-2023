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

import Papers.arxiv_2302_07757.KneserWhiteSets
import Papers.arxiv_2302_07757.Preliminaries

/-!
# Zero Forcing Numbers of Generalized Kneser Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Theorems  and  in Subsection 4.1 of
`arXiv:2302.07757` (*On the diameter and zero forcing number of some graph classes in the Johnson,
Grassmann and Hamming association scheme*):

1. `zeroForcing_genKneserGraph_ge`: lower bound
   $Z(J_{\{0,\dots,t\}}(n,k)) \ge \binom{n}{k} - \binom{2k - 2t}{k - t}$ for $n \ge 2k + 1$ and
   $0 \le t < k$, proved via Z-Grundy domination and Füredi's skew Bollobás inequality
   (`skew_bollobas_finset`).
2. `zeroForcing_genKneserGraph_le`: upper bound
   $Z(J_S(n,k)) \le Z_t(J_S(n,k)) \le Z_c(J_S(n,k)) \le \binom{n}{k} - \binom{2k - 2t}{k - t}$
   for $S \subseteq \{0, \dots, k-2\}$, $t = \max(S)$, and $n \ge \max(3k - 2t + 1, 2k + 1)$,
   with equality throughout when $S = \{0, \dots, t\}$.

## Main declarations

- `Papers.arxiv_2302_07757.zeroForcing_genKneserGraph_ge`
- `Papers.arxiv_2302_07757.zeroForcing_genKneserGraph_le`

## Source correspondence

- `main.tex`, Subsection 4.1 (, lines
  522–531; , lines 535–560).

## Formalization Notes

None (see `Papers/arxiv_2302_07757/Preliminaries.lean` for the $t \le \min(r, s)$ boundary note
on ).
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Lower Bound -/

section LowerBound

/-- **Theorem **: for `t < k`, `2 * k + 1 ≤ n`, and
`S = Finset.range (t + 1)`, `n.choose k - (2 * k - 2 * t).choose (k - t) ≤ Z(J_S(n, k))`. -/
theorem zeroForcing_genKneserGraph_ge {n k t : ℕ} (htk : t < k) (hn : 2 * k + 1 ≤ n) :
    n.choose k - (2 * k - 2 * t).choose (k - t) ≤
      (genJohnsonGraph n k (Finset.range (t + 1))).zeroForcingNumber := by
  let G := genJohnsonGraph n k (Finset.range (t + 1))
  obtain ⟨seq, hseq, hseq_len⟩ := G.exists_isZGrundySeq_length_eq
  let m := seq.length
  let w : Fin m → {v : Finset (Fin n) // v.card = k} := fun i ↦ (hseq i).choose
  have hw_spec : ∀ i : Fin m, w i ∈ G.zGrundyFootprint seq i :=
    fun i ↦ (hseq i).choose_spec
  let X : Fin m → Finset (Fin n) := fun i ↦ (seq[i]).1
  let Y : Fin m → Finset (Fin n) := fun i ↦ (w i).1
  have hXcard : ∀ i, (X i).card = k := fun i ↦ (seq[i]).2
  have hYcard : ∀ i, (Y i).card = k := fun i ↦ (w i).2
  have hdiag : ∀ i : Fin m, (X i ∩ Y i).card ≤ t := by
    intro i
    have hmem := (G.mem_zGrundyFootprint_iff seq i (w i)).mp (hw_spec i)
    have hadj := ((genJohnsonGraph_adj _ _).mp hmem.1).2
    rw [Finset.mem_range] at hadj
    exact Nat.lt_succ_iff.mp hadj
  have hoff : ∀ i j : Fin m, i < j → t + 1 ≤ (X i ∩ Y j).card := by
    intro i j hij
    have hmem := (G.mem_zGrundyFootprint_iff seq j (w j)).mp (hw_spec j)
    have hnot := hmem.2 i hij
    have hne : seq[i] ≠ w j := hnot.1.symm
    have hnadj : ¬ G.Adj seq[i] (w j) := hnot.2
    have hnotS : (X i ∩ Y j).card ∉ Finset.range (t + 1) := fun hm ↦ hnadj ⟨hne, hm⟩
    rw [Finset.mem_range, not_lt] at hnotS
    exact hnotS
  have hm_le : G.zGrundyDominationNumber ≤ (2 * k - 2 * t).choose (k - t) := by
    have hsb := skew_bollobas_finset (r := k) (s := k) (t := t) (m := m)
      htk.le htk.le hXcard hYcard hdiag hoff
    have h1 : k + k - 2 * t = 2 * k - 2 * t := by omega
    rw [h1] at hsb
    exact hseq_len ▸ hsb
  have hno_underflow : (2 * k - 2 * t).choose (k - t) ≤ n.choose k :=
    choose_two_mul_sub_le_choose htk.le hn
  have hsum_eq : n.choose k - (2 * k - 2 * t).choose (k - t) +
      (2 * k - 2 * t).choose (k - t) = n.choose k :=
    Nat.sub_add_cancel hno_underflow
  have hdual : G.zGrundyDominationNumber + G.zeroForcingNumber = n.choose k := by
    rw [← card_genJohnsonGraph_vert n k]
    exact G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  change _ ≤ G.zeroForcingNumber
  omega

end LowerBound

/-! ### 2. Black Leader Set, Cardinality, and Nonemptiness -/

section BlackSet

private def blackSetKneser (n k t : ℕ) : Set {v : Finset (Fin n) // v.card = k} :=
  {v | v.1 ∉ whiteOne n k t ∪ whiteTwo n k t}

private lemma mem_blackSetKneser {n k t : ℕ} (v : {v : Finset (Fin n) // v.card = k}) :
    v ∈ blackSetKneser n k t ↔ v.1 ∉ whiteOne n k t ∪ whiteTwo n k t := Iff.rfl

private lemma card_eq_of_mem_white_union {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteOne n k t ∪ whiteTwo n k t) : A.card = k := by
  rcases Finset.mem_union.mp hA with h1 | h2
  · exact ((mem_whiteOne_iff htk hn).mp h1).1
  · exact ((mem_whiteTwo_iff htk hn).mp h2).1

private def whiteVertsKneser {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    Finset {v : Finset (Fin n) // v.card = k} :=
  (whiteOne n k t ∪ whiteTwo n k t).attach.image
    fun A ↦ ⟨A.1, card_eq_of_mem_white_union htk hn A.2⟩

private lemma mem_whiteVertsKneser {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (v : {v : Finset (Fin n) // v.card = k}) :
    v ∈ whiteVertsKneser htk hn ↔ v.1 ∈ whiteOne n k t ∪ whiteTwo n k t := by
  rw [whiteVertsKneser, Finset.mem_image]
  exact ⟨fun ⟨A, _, h⟩ ↦ h ▸ A.2, fun hv ↦ ⟨⟨v.1, hv⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩

private lemma blackSetKneser_ncard {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (blackSetKneser n k t).ncard = n.choose k - (2 * k - 2 * t).choose (k - t) := by
  have hcompl : (whiteVertsKneser htk hn : Set {v : Finset (Fin n) // v.card = k})ᶜ =
      blackSetKneser n k t := by
    ext v
    simp only [Set.mem_compl_iff, Finset.mem_coe, mem_whiteVertsKneser htk hn,
      mem_blackSetKneser]
  have hcard : (whiteVertsKneser htk hn).card = (2 * k - 2 * t).choose (k - t) := by
    rw [whiteVertsKneser, Finset.card_image_of_injective _ (fun A B h ↦
      Subtype.ext (by simpa using congrArg Subtype.val h)),
      Finset.card_attach, card_whiteOne_union_whiteTwo htk hn]
  rw [← hcompl, Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    card_genJohnsonGraph_vert, hcard]

private lemma blackSetKneser_nonempty {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (blackSetKneser n k t).Nonempty := by
  let xt : Fin n := ⟨t, by omega⟩
  let xlast : Fin n := ⟨n - 1, by omega⟩
  have hne : xt ≠ xlast := fun h ↦ by
    have hv := congrArg (Fin.val (n := n)) h
    dsimp [xt, xlast] at hv
    omega
  let pool : Finset (Fin n) := (Finset.univ.erase xt).erase xlast
  have hpool_card : k - 2 ≤ pool.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hpool_card
  have hxlast_nR : xlast ∉ R := fun h ↦ Finset.notMem_erase xlast _ (hRsub h)
  have hxt_nR : xt ∉ R := fun h ↦ Finset.notMem_erase xt _ (Finset.mem_of_mem_erase (hRsub h))
  have hVcard : (insert xt (insert xlast R)).card = k := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hxt_nR]),
      Finset.card_insert_of_notMem hxlast_nR, hRcard]
    omega
  let v : {v : Finset (Fin n) // v.card = k} := ⟨insert xt (insert xlast R), hVcard⟩
  refine ⟨v, ?_⟩
  rw [mem_blackSetKneser, Finset.mem_union]
  rintro (h1 | h2)
  · have hsub := ((mem_whiteOne_iff_subset htk hn).mp h1).2.2
    rcases Finset.mem_union.mp (hsub (Finset.mem_insert_self _ _)) with hT | hP
    · rw [mem_tailSet] at hT; dsimp [xt] at hT; omega
    · rw [mem_finPrefix] at hP; dsimp [xt] at hP; omega
  · have hsub := ((mem_whiteTwo_iff htk hn).mp h2).2.1
    have hxlast_P := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [mem_finPrefix] at hxlast_P; dsimp [xlast] at hxlast_P; omega

end BlackSet

/-! ### 3. Zero Forcing Verification for `blackSetKneser` -/

section ZeroForcingProof

private lemma blackSetKneser_isZeroForcingSet {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range (k - 1)) (hS_ne : S.Nonempty)
    (hn : max (3 * k - 2 * S.max' hS_ne + 1) (2 * k + 1) ≤ n) :
    (genJohnsonGraph n k S).IsZeroForcingSet (blackSetKneser n k (S.max' hS_ne)) := by
  let t := S.max' hS_ne
  have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
  have ht_lt : t < k - 1 := Finset.mem_range.mp (hS_sub ht_mem)
  have htk : t + 2 ≤ k := by omega
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hle_t : ∀ m ∈ S, m ≤ t := fun m hm ↦ Finset.le_max' S m hm
  let G := genJohnsonGraph n k S
  let B := blackSetKneser n k t
  let W₁ : Finset {v : Finset (Fin n) // v.card = k} :=
    Finset.univ.filter fun v ↦ v.1 ∈ whiteOne n k t
  let W₂ : Finset {v : Finset (Fin n) // v.card = k} :=
    Finset.univ.filter fun v ↦ v.1 ∈ whiteTwo n k t
  let l₁ : List {v : Finset (Fin n) // v.card = k} := W₁.toList
  let l₂ : List {v : Finset (Fin n) // v.card = k} := W₂.toList
  let w₁ : {v : Finset (Fin n) // v.card = k} → {v : Finset (Fin n) // v.card = k} :=
    fun v ↦ if hv : v.1 ∈ whiteOne n k t then
      ⟨pivotOne n k t v.1, pivotOne_card htk hn2 hv⟩
    else v
  let w₂ : {v : Finset (Fin n) // v.card = k} → {v : Finset (Fin n) // v.card = k} :=
    fun v ↦ if hv : v.1 ∈ whiteTwo n k t then
      ⟨pivotTwo n k t v.1, pivotTwo_card htk hn2 hv⟩
    else v
  let L₁ := l₁.map fun v ↦ (w₁ v, v)
  let L₂ := l₂.map fun v ↦ (w₂ v, v)
  have hL₁ : G.IsForcingSeq B L₁ := by
    refine isForcingSeq_map_of_forall_zeroForces W₁.nodup_toList w₁ fun v hv ↦ ?_
    rw [Finset.mem_toList, Finset.mem_filter] at hv
    have hv1 : v.1 ∈ whiteOne n k t := hv.2
    have hw_eq : w₁ v = ⟨pivotOne n k t v.1, pivotOne_card htk hn2 hv1⟩ := by simp [w₁, hv1]
    have hwB : w₁ v ∈ B := by
      dsimp only [B]
      rw [hw_eq, mem_blackSetKneser]
      exact pivotOne_notMem_white htk hn hv1
    have hvB : v ∉ B := by
      dsimp only [B]
      rw [mem_blackSetKneser, not_not]
      exact Finset.mem_union_left _ hv1
    have hne : w₁ v ≠ v := fun h ↦ hvB (h ▸ hwB)
    have hadj : G.Adj (w₁ v) v := by
      rw [genJohnsonGraph_adj]
      refine ⟨hne, ?_⟩
      rw [hw_eq, pivotOne_inter_self htk hn2 hv1, finPrefix_card (by omega)]
      exact ht_mem
    rw [G.zeroForces_iff]
    refine ⟨hwB, hvB, hadj, fun u hadj_u huB ↦ ?_⟩
    dsimp only [B] at huB
    rw [mem_blackSetKneser, not_not] at huB
    have hmemS := ((genJohnsonGraph_adj _ _).mp hadj_u).2
    have hle : (pivotOne n k t v.1 ∩ u.1).card ≤ t := by
      have hcard := hle_t _ hmemS
      rwa [hw_eq] at hcard
    exact Subtype.ext (eq_of_pivotOne_inter_card_le htk hn2 hv1 huB hle)
  let B₁ := B ∪ {v | v ∈ L₁.map Prod.snd}
  have hB₁_eq : B₁ = {v | v.1 ∉ whiteTwo n k t} := by
    have hmap : L₁.map Prod.snd = l₁ := by simp [L₁, Function.comp_def]
    ext v
    simp only [B₁, Set.mem_union, Set.mem_ofPred_eq, hmap, l₁, Finset.mem_toList,
      W₁, Finset.mem_filter, Finset.mem_univ, true_and, B, mem_blackSetKneser, Finset.mem_union,
      not_or]
    constructor
    · rintro (⟨_, hnv2⟩ | hv1)
      · exact hnv2
      · exact Finset.disjoint_left.mp (disjoint_whiteOne_whiteTwo htk hn2) hv1
    · intro hnv2
      by_cases hv1 : v.1 ∈ whiteOne n k t
      · exact Or.inr hv1
      · exact Or.inl ⟨hv1, hnv2⟩
  have hL₂ : G.IsForcingSeq B₁ L₂ := by
    refine isForcingSeq_map_of_forall_zeroForces W₂.nodup_toList w₂ fun v hv ↦ ?_
    rw [Finset.mem_toList, Finset.mem_filter] at hv
    have hv2 : v.1 ∈ whiteTwo n k t := hv.2
    have hw_eq : w₂ v = ⟨pivotTwo n k t v.1, pivotTwo_card htk hn2 hv2⟩ := by simp [w₂, hv2]
    have hwB₁ : w₂ v ∈ B₁ := by
      rw [hB₁_eq, Set.mem_ofPred_eq, hw_eq]
      exact pivotTwo_notMem_whiteTwo htk hn2 hv2
    have hvB₁ : v ∉ B₁ := by
      rw [hB₁_eq, Set.mem_ofPred_eq, not_not]
      exact hv2
    have hne : w₂ v ≠ v := fun h ↦ hvB₁ (h ▸ hwB₁)
    have hadj : G.Adj (w₂ v) v := by
      rw [genJohnsonGraph_adj]
      refine ⟨hne, ?_⟩
      rw [hw_eq, pivotTwo_inter_self htk hn2 hv2, finPrefix_card (by omega)]
      exact ht_mem
    rw [G.zeroForces_iff]
    refine ⟨hwB₁, hvB₁, hadj, fun u hadj_u huB₁ ↦ ?_⟩
    rw [hB₁_eq, Set.mem_ofPred_eq, not_not] at huB₁
    have hmemS := ((genJohnsonGraph_adj _ _).mp hadj_u).2
    have hle : (pivotTwo n k t v.1 ∩ u.1).card ≤ t := by
      have hcard := hle_t _ hmemS
      rwa [hw_eq] at hcard
    exact Subtype.ext (eq_of_pivotTwo_inter_card_le htk hn2 hv2 huB₁ hle)
  have hL : G.IsForcingSeq B (L₁ ++ L₂) := isForcingSeq_append hL₁ hL₂
  have huniv : B ∪ {v | v ∈ (L₁ ++ L₂).map Prod.snd} = Set.univ := by
    have hmap₂ : L₂.map Prod.snd = l₂ := by simp [L₂, Function.comp_def]
    ext v
    simp only [List.map_append, List.mem_append, Set.mem_univ, iff_true]
    change v ∈ B ∨ v ∈ L₁.map Prod.snd ∨ v ∈ L₂.map Prod.snd
    rw [← or_assoc]
    have hmemB₁ : v ∈ B₁ ↔ v.1 ∉ whiteTwo n k t := by rw [hB₁_eq, Set.mem_ofPred_eq]
    have hmemL₂ : v ∈ L₂.map Prod.snd ↔ v.1 ∈ whiteTwo n k t := by simp [hmap₂, l₂, W₂]
    by_cases hv2 : v.1 ∈ whiteTwo n k t
    · exact Or.inr (hmemL₂.mpr hv2)
    · exact Or.inl (hmemB₁.mpr hv2)
  exact G.isZeroForcingSet_of_isForcingSeq hL huniv

end ZeroForcingProof

/-! ### 4. Connectivity of `G[B]` and Minimum Degree -/

section ConnectivityAndDegree

private lemma induce_blackSetKneser_diff_one_reachable
    {n k t : ℕ} {S : Finset ℕ} (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    (u v : {s : Finset (Fin n) // s.card = k})
    (hu : u ∈ blackSetKneser n k t) (hv : v ∈ blackSetKneser n k t)
    (hd : (u.1 \ v.1).card = 1) :
    ((genJohnsonGraph n k S).induce (blackSetKneser n k t)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have ht_mem : t ∈ S := ht_eq ▸ Finset.max'_mem S hS_ne
  have hinter_card : (u.1 ∩ v.1).card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1
    rw [hd, u.2] at h
    omega
  have hunion_card : (u.1 ∪ v.1).card = k + 1 := by
    have h := Finset.card_union_add_card_inter u.1 v.1
    rw [u.2, v.2, hinter_card] at h
    omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (by omega : t ≤ (u.1 ∩ v.1).card)
  let R := Finset.univ \ (u.1 ∪ v.1)
  have hRcard : R.card = n - (k + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hunion_card]
  have hIunion : I ⊆ u.1 ∪ v.1 :=
    hIsub.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hdisj : Disjoint I R := Finset.disjoint_sdiff.mono_left hIunion
  have hRcond : 2 * k - 2 * t < R.card ∨
      (R.card = 2 * k - 2 * t ∧
        ∃ x ∉ I ∪ R, x ∈ tailSet n k t ∪ finPrefix n (2 * k - t)) := by
    by_cases hgt : 3 * k - 2 * t + 1 < n
    · exact Or.inl (by omega)
    · have hn_eq : n = 3 * k - 2 * t + 1 := by omega
      refine Or.inr ⟨by omega, ?_⟩
      have hdiff_pos : 0 < ((u.1 ∪ v.1) \ I).card := by
        rw [Finset.card_sdiff_of_subset hIunion, hunion_card, hIcard]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
      rw [Finset.mem_sdiff] at hx
      refine ⟨x, fun hIR ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hIR with hxI | hxR
        · exact hx.2 hxI
        · exact (Finset.mem_sdiff.mp hxR).2 hx.1
      · rw [Finset.mem_union, mem_tailSet, mem_finPrefix]
        by_cases hxP : x.1 < 2 * k - t
        · exact Or.inr hxP
        · left
          omega
  obtain ⟨J, hJmem, hJblack⟩ := exists_avoid_white_union htk hn2 hIcard hdisj hRcond
  rw [Finset.mem_powersetCard] at hJmem
  have hdisj_IJ : Disjoint I J := hdisj.mono_right hJmem.1
  have hw_card : (I ∪ J).card = k := by
    rw [Finset.card_union_of_disjoint hdisj_IJ, hIcard, hJmem.2]
    omega
  let w : {s : Finset (Fin n) // s.card = k} := ⟨I ∪ J, hw_card⟩
  have hwB : w ∈ blackSetKneser n k t := hJblack
  have huw_inter : u.1 ∩ w.1 = I := by
    ext x
    simp only [w, Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hxI ↦ ⟨(Finset.mem_inter.mp (hIsub hxI)).1, Or.inl hxI⟩⟩
    rintro ⟨hxu, hxI | hxJ⟩
    · exact hxI
    · exact False.elim ((Finset.mem_sdiff.mp (hJmem.1 hxJ)).2 (Finset.mem_union_left _ hxu))
  have hwv_inter : w.1 ∩ v.1 = I := by
    ext x
    simp only [w, Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hxI ↦ ⟨Or.inl hxI, (Finset.mem_inter.mp (hIsub hxI)).2⟩⟩
    rintro ⟨hxI | hxJ, hxv⟩
    · exact hxI
    · exact False.elim ((Finset.mem_sdiff.mp (hJmem.1 hxJ)).2 (Finset.mem_union_right _ hxv))
  have hadj_uw : (genJohnsonGraph n k S).Adj u w := by
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hcard : (u.1 ∩ w.1).card = k := by rw [← heq, Finset.inter_self, u.2]
      rw [huw_inter, hIcard] at hcard; omega
    · rw [huw_inter, hIcard]; exact ht_mem
  have hadj_wv : (genJohnsonGraph n k S).Adj w v := by
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hcard : (w.1 ∩ v.1).card = k := by rw [← heq, Finset.inter_self, w.2]
      rw [hwv_inter, hIcard] at hcard; omega
    · rw [hwv_inter, hIcard]; exact ht_mem
  exact (Adj.reachable (show ((genJohnsonGraph n k S).induce (blackSetKneser n k t)).Adj
      ⟨u, hu⟩ ⟨w, hwB⟩ from hadj_uw)).trans
    (Adj.reachable (show ((genJohnsonGraph n k S).induce (blackSetKneser n k t)).Adj
      ⟨w, hwB⟩ ⟨v, hv⟩ from hadj_wv))

private lemma induce_blackSetKneser_connected
    {n k t : ℕ} {S : Finset ℕ} (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n) :
    ((genJohnsonGraph n k S).induce (blackSetKneser n k t)).Connected := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hreach_all : ∀ d : ℕ, ∀ u v : {s : Finset (Fin n) // s.card = k},
      ∀ (hu : u ∈ blackSetKneser n k t) (hv : v ∈ blackSetKneser n k t),
      (u.1 \ v.1).card = d →
      ((genJohnsonGraph n k S).induce (blackSetKneser n k t)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v hu hv hd
      rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
      · have h0 : (u.1 \ v.1).card = 0 := by omega
        have huv : u = v := Subtype.ext <|
          Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.card_eq_zero.mp h0)) (by rw [u.2, v.2])
        subst huv
        exact Reachable.refl _
      · exact induce_blackSetKneser_diff_one_reachable htk hS_ne ht_eq hn u v hu hv hd
      · obtain ⟨a, ha, b, hb, hu'_b⟩ :=
          exists_swap_notMem_white htk hn u.2 v.2 hu (by omega : 2 ≤ (u.1 \ v.1).card)
        have hau : a ∈ u.1 := (Finset.mem_sdiff.mp ha).1
        have hbv : b ∈ v.1 := (Finset.mem_sdiff.mp hb).1
        have hbu : b ∉ u.1 := (Finset.mem_sdiff.mp hb).2
        have hc_u' : (insert b (u.1.erase a)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hbu (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hau, u.2]
          omega
        let u' : {s : Finset (Fin n) // s.card = k} := ⟨insert b (u.1.erase a), hc_u'⟩
        have hu' : u' ∈ blackSetKneser n k t := hu'_b
        have hdiff_uu' : (u.1 \ u'.1).card = 1 := by
          have heq : u.1 \ u'.1 = {a} := by
            ext x
            simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton]
            refine ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hxa ↦ hnot (Or.inr ⟨hxa, hx⟩), ?_⟩
            rintro rfl
            exact ⟨hau, fun h ↦ h.elim (fun h ↦ hbu (h ▸ hau)) (fun h ↦ h.1 rfl)⟩
          rw [heq, Finset.card_singleton]
        have hdiff_u'v : (u'.1 \ v.1).card = d - 1 := by
          have heq : u'.1 \ v.1 = (u.1 \ v.1).erase a := by
            ext x
            simp only [u', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            refine ⟨?_, fun ⟨hxa, hxu, hxv⟩ ↦ ⟨Or.inr ⟨hxa, hxu⟩, hxv⟩⟩
            rintro ⟨rfl | ⟨hxa, hxu⟩, hxv⟩
            · exact False.elim (hxv hbv)
            · exact ⟨hxa, hxu, hxv⟩
          rw [heq, Finset.card_erase_of_mem ha, hd]
        have hr1 := induce_blackSetKneser_diff_one_reachable htk hS_ne ht_eq hn u u' hu hu'
          hdiff_uu'
        exact hr1.trans (ih (d - 1) (by omega) u' v hu' hv hdiff_u'v)
  obtain ⟨b₀, hb₀⟩ := blackSetKneser_nonempty (n := n) (k := k) (t := t) htk hn2
  exact {
    preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hreach_all (u.1 \ v.1).card u v hu hv rfl
    nonempty := ⟨⟨b₀, hb₀⟩⟩
  }

private lemma genKneser_deg_ge_two {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne) (hn2 : 2 * k + 1 ≤ n)
    (v : {s : Finset (Fin n) // s.card = k}) :
    ∃ w₁ w₂ : {s : Finset (Fin n) // s.card = k},
      w₁ ≠ w₂ ∧ (genJohnsonGraph n k S).Adj v w₁ ∧ (genJohnsonGraph n k S).Adj v w₂ := by
  have ht_mem : t ∈ S := ht_eq ▸ Finset.max'_mem S hS_ne
  have hcomp_card : (Finset.univ \ v.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ v.1), Finset.card_univ, Fintype.card_fin,
      v.2]
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (by omega : t ≤ v.1.card)
  have hcomp_gt : 1 < ((Finset.univ \ v.1).powersetCard (k - t)).card := by
    rw [Finset.card_powersetCard, hcomp_card]
    have hlt := choose_lt_choose_of_lt (r := k - t) (a := k - t) (b := n - k)
      (by omega) le_rfl (by omega)
    rwa [Nat.choose_self] at hlt
  obtain ⟨C₁, hC₁m, C₂, hC₂m, hCne⟩ := Finset.one_lt_card.mp hcomp_gt
  rw [Finset.mem_powersetCard] at hC₁m hC₂m
  have hdisj₁ : Disjoint A C₁ := Finset.disjoint_sdiff.mono hA_sub hC₁m.1
  have hdisj₂ : Disjoint A C₂ := Finset.disjoint_sdiff.mono hA_sub hC₂m.1
  let w₁ : {s : Finset (Fin n) // s.card = k} :=
    ⟨A ∪ C₁, by rw [Finset.card_union_of_disjoint hdisj₁, hA_card, hC₁m.2]; omega⟩
  let w₂ : {s : Finset (Fin n) // s.card = k} :=
    ⟨A ∪ C₂, by rw [Finset.card_union_of_disjoint hdisj₂, hA_card, hC₂m.2]; omega⟩
  have hdiff : ∀ {C : Finset (Fin n)}, C ⊆ Finset.univ \ v.1 → (A ∪ C) \ v.1 = C := by
    intro C hC; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxv⟩ ↦ hx.elim (fun hxA ↦ absurd (hA_sub hxA) hxv) id,
      fun hxC ↦ ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hC hxC)).2⟩⟩
  have hint : ∀ {C : Finset (Fin n)}, C ⊆ Finset.univ \ v.1 → (A ∪ C) ∩ v.1 = A := by
    intro C hC; ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxv⟩ ↦ hx.elim id fun hxC ↦ absurd hxv (Finset.mem_sdiff.mp (hC hxC)).2,
      fun hxA ↦ ⟨Or.inl hxA, hA_sub hxA⟩⟩
  have hdiff₁ : w₁.1 \ v.1 = C₁ := hdiff hC₁m.1
  have hdiff₂ : w₂.1 \ v.1 = C₂ := hdiff hC₂m.1
  have hint₁ : w₁.1 ∩ v.1 = A := hint hC₁m.1
  have hint₂ : w₂.1 ∩ v.1 = A := hint hC₂m.1
  refine ⟨w₁, w₂, fun heq ↦ hCne ?_, ?_, ?_⟩
  · have h1 : w₁.1 \ v.1 = w₂.1 \ v.1 :=
      congrArg (fun z : {s : Finset (Fin n) // s.card = k} ↦ z.1 \ v.1) heq
    rwa [hdiff₁, hdiff₂] at h1
  · refine ⟨fun heq ↦ ?_, ?_⟩
    · have hc : (w₁.1 ∩ v.1).card = k := by rw [← heq, Finset.inter_self, v.2]
      rw [hint₁, hA_card] at hc; omega
    · rw [Finset.inter_comm, hint₁, hA_card]; exact ht_mem
  · refine ⟨fun heq ↦ ?_, ?_⟩
    · have hc : (w₂.1 ∩ v.1).card = k := by rw [← heq, Finset.inter_self, v.2]
      rw [hint₂, hA_card] at hc; omega
    · rw [Finset.inter_comm, hint₂, hA_card]; exact ht_mem

end ConnectivityAndDegree

/-! ### 5. Main Upper Bound and Tightness Theorem -/

section UpperBound

/-- **Theorem **: for `S ⊆ Finset.range (k - 1)` nonempty with
`t = S.max' hS_ne` and `max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n`,
`Z(G) ≤ Z_t(G) ≤ Z_c(G) ≤ n.choose k - (2 * k - 2 * t).choose (k - t)` where
`G = genJohnsonGraph n k S`, and equality holds throughout when `S = Finset.range (t + 1)`. -/
theorem zeroForcing_genKneserGraph_le {n k : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range (k - 1)) (hS_ne : S.Nonempty)
    (hn : max (3 * k - 2 * S.max' hS_ne + 1) (2 * k + 1) ≤ n) :
    let t := S.max' hS_ne
    let G := genJohnsonGraph n k S
    let bound := n.choose k - (2 * k - 2 * t).choose (k - t)
    (G.zeroForcingNumber ≤ totalZeroForcingNumber G ∧
      totalZeroForcingNumber G ≤ connectedZeroForcingNumber G ∧
      connectedZeroForcingNumber G ≤ bound) ∧
      (S = Finset.range (t + 1) →
        G.zeroForcingNumber = bound ∧
        totalZeroForcingNumber G = bound ∧
        connectedZeroForcingNumber G = bound) := by
  intro t G bound
  have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
  have ht_lt : t < k - 1 := Finset.mem_range.mp (hS_sub ht_mem)
  have htk : t + 2 ≤ k := by omega
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  let B := blackSetKneser n k t
  have hB_zf : G.IsZeroForcingSet B := blackSetKneser_isZeroForcingSet hS_sub hS_ne hn
  have hB_conn : (G.induce B).Connected := induce_blackSetKneser_connected htk hS_ne rfl hn
  have hB_ne : B.Nonempty := blackSetKneser_nonempty htk hn2
  have hB_card : B.ncard = bound := blackSetKneser_ncard htk hn2
  have : Nonempty {v : Finset (Fin n) // v.card = k} := let ⟨v, _⟩ := hB_ne; ⟨v⟩
  have hdeg := genKneser_deg_ge_two (n := n) (k := k) (t := t) htk hS_ne rfl hn2
  have hnoiso : ∀ v : {v : Finset (Fin n) // v.card = k}, ∃ w, G.Adj v w := fun v ↦
    let ⟨w₁, _, _, hw₁, _⟩ := hdeg v
    ⟨w₁, hw₁⟩
  have hG_conn : G.Connected :=
    connected_of_isZeroForcingSet_of_induce_connected hB_ne hB_zf hB_conn
  have hge2 : ∀ C, IsConnectedZeroForcingSet G C → 2 ≤ C.ncard := fun C hC ↦
    two_le_ncard_of_isZeroForcingSet_of_deg_ge_two hdeg C
      ((isConnectedZeroForcingSet_iff G C).mp hC).1
  have hZ_le_Zt : G.zeroForcingNumber ≤ totalZeroForcingNumber G :=
    zeroForcingNumber_le_totalZeroForcingNumber hnoiso
  have hZt_le_Zc : totalZeroForcingNumber G ≤ connectedZeroForcingNumber G :=
    totalZeroForcingNumber_le_connectedZeroForcingNumber hG_conn hge2
  have hZc_le : connectedZeroForcingNumber G ≤ bound :=
    hB_card ▸ connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet
      ((isConnectedZeroForcingSet_iff G B).mpr ⟨hB_zf, hB_conn⟩)
  refine ⟨⟨hZ_le_Zt, hZt_le_Zc, hZc_le⟩, fun hS_eq ↦ ?_⟩
  have hge := zeroForcing_genKneserGraph_ge (n := n) (k := k) (t := t) (by omega) hn2
  rw [← hS_eq] at hge
  change bound ≤ G.zeroForcingNumber at hge
  exact ⟨by omega, by omega, by omega⟩

end UpperBound

end Papers.arxiv_2302_07757
