module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid4xmSpecial

/-!
# $3$-Neighbor Bootstrap Percolation in $4 \times m$ Grids: Alternating Chains and Claim 15

Formalizes the $3$-column alternating gadget blocks `blockX`, `blockY`, chains `altChainXY`,
and Claim 15 for $m \equiv 2 \pmod{3}$ (`arXiv:2307.14033v1`, Section 3.3).

## Main declarations

- `Papers.arxiv_2307_14033.blockX`, `Papers.arxiv_2307_14033.blockY`,
  `Papers.arxiv_2307_14033.altChainXY`, `Papers.arxiv_2307_14033.col0Four`.
- `Papers.arxiv_2307_14033.targetFourMod2`, `Papers.arxiv_2307_14033.grid4_claim15`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim15}`: `Papers.arxiv_2307_14033.grid4_claim15`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 2. Alternating `X`/`Y` Chains and Claims 15–17 -/

section Grid4xmGeneralUpper

/-- Five-vertex gadget $X_c = \{a_{c+1}, c_{c+1}, b_{c+2}, d_{c+2}, a_{c+3}\}$ (`0`-indexed
starting at column `c`). Empty when `m ≤ c + 2`. -/
def blockX (m c : ℕ) : Finset (Fin 4 × Fin m) :=
  if h : c + 2 < m then
    {(0, ⟨c, by omega⟩), (2, ⟨c, by omega⟩), (1, ⟨c + 1, by omega⟩),
     (3, ⟨c + 1, by omega⟩), (0, ⟨c + 2, h⟩)}
  else ∅

lemma blockX_def (m c : ℕ) :
    blockX m c =
      if h : c + 2 < m then
        {(0, ⟨c, by omega⟩), (2, ⟨c, by omega⟩), (1, ⟨c + 1, by omega⟩),
         (3, ⟨c + 1, by omega⟩), (0, ⟨c + 2, h⟩)}
      else ∅ := rfl

/-- Five-vertex gadget $Y_c = \{b_{c+1}, d_{c+1}, a_{c+2}, c_{c+2}, d_{c+3}\}$ (`0`-indexed
starting at column `c`). Empty when `m ≤ c + 2`. -/
def blockY (m c : ℕ) : Finset (Fin 4 × Fin m) :=
  if h : c + 2 < m then
    {(1, ⟨c, by omega⟩), (3, ⟨c, by omega⟩), (0, ⟨c + 1, by omega⟩),
     (2, ⟨c + 1, by omega⟩), (3, ⟨c + 2, h⟩)}
  else ∅

lemma blockY_def (m c : ℕ) :
    blockY m c =
      if h : c + 2 < m then
        {(1, ⟨c, by omega⟩), (3, ⟨c, by omega⟩), (0, ⟨c + 1, by omega⟩),
         (2, ⟨c + 1, by omega⟩), (3, ⟨c + 2, h⟩)}
      else ∅ := rfl

/-- Alternating sequence $X_1 Y_4 X_7 \dots$ of `numBlocks` blocks starting at column `start`. -/
def altChainXY (m start numBlocks : ℕ) : Finset (Fin 4 × Fin m) :=
  (Finset.range numBlocks).biUnion fun t ↦
    if t % 2 = 0 then blockX m (start + 3 * t) else blockY m (start + 3 * t)

lemma altChainXY_def (m start numBlocks : ℕ) :
    altChainXY m start numBlocks =
      (Finset.range numBlocks).biUnion fun t ↦
        if t % 2 = 0 then blockX m (start + 3 * t) else blockY m (start + 3 * t) := rfl

lemma card_blockX {m c : ℕ} (h : c + 2 < m) : (blockX m c).card = 5 := by
  simp only [blockX, h, ↓reduceDIte]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp [Prod.ext_iff, Fin.ext_iff]

lemma card_blockY {m c : ℕ} (h : c + 2 < m) : (blockY m c).card = 5 := by
  simp only [blockY, h, ↓reduceDIte]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp [Prod.ext_iff, Fin.ext_iff]

private lemma mem_blockX_cols {m c : ℕ} {v : Fin 4 × Fin m} (hv : v ∈ blockX m c) :
    c ≤ v.2.val ∧ v.2.val ≤ c + 2 := by
  dsimp only [blockX] at hv
  split_ifs at hv with h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  · simp at hv

private lemma mem_blockY_cols {m c : ℕ} {v : Fin 4 × Fin m} (hv : v ∈ blockY m c) :
    c ≤ v.2.val ∧ v.2.val ≤ c + 2 := by
  dsimp only [blockY] at hv
  split_ifs at hv with h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  · simp at hv

lemma mem_altChainXY_cols {m start numBlocks : ℕ} {v : Fin 4 × Fin m}
    (hv : v ∈ altChainXY m start numBlocks) :
    start ≤ v.2.val ∧ v.2.val < start + 3 * numBlocks := by
  simp only [altChainXY, Finset.mem_biUnion, Finset.mem_range] at hv
  obtain ⟨t, ht, hvt⟩ := hv
  split_ifs at hvt with hev
  · obtain ⟨h1, h2⟩ := mem_blockX_cols hvt
    omega
  · obtain ⟨h1, h2⟩ := mem_blockY_cols hvt
    omega

/-- Exact cardinality of `Papers.arxiv_2307_14033.altChainXY m start numBlocks`
(`5 * numBlocks`) when `start + 3 * numBlocks ≤ m`. -/
lemma card_altChainXY {m start numBlocks : ℕ} (h : start + 3 * numBlocks ≤ m) :
    (altChainXY m start numBlocks).card = 5 * numBlocks := by
  rw [altChainXY, Finset.card_biUnion]
  · calc ∑ t ∈ Finset.range numBlocks,
          (if t % 2 = 0 then blockX m (start + 3 * t) else blockY m (start + 3 * t)).card
        = ∑ _t ∈ Finset.range numBlocks, 5 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          split_ifs with hev
          · exact card_blockX (by omega)
          · exact card_blockY (by omega)
      _ = 5 * numBlocks := by simp [Nat.mul_comm]
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hrange1 : start + 3 * t₁ ≤ v.2.val ∧ v.2.val ≤ start + 3 * t₁ + 2 := by
      dsimp only at hv1
      split_ifs at hv1
      · exact mem_blockX_cols hv1
      · exact mem_blockY_cols hv1
    have hrange2 : start + 3 * t₂ ≤ v.2.val ∧ v.2.val ≤ start + 3 * t₂ + 2 := by
      dsimp only at hv2
      split_ifs at hv2
      · exact mem_blockX_cols hv2
      · exact mem_blockY_cols hv2
    omega

private lemma blockX_mem {m c : ℕ} (h : c + 2 < m) {S : Finset (Fin 4 × Fin m)}
    (hX : blockX m c ⊆ S) :
    (0, ⟨c, by omega⟩) ∈ S ∧ (2, ⟨c, by omega⟩) ∈ S ∧ (1, ⟨c + 1, by omega⟩) ∈ S ∧
      (3, ⟨c + 1, by omega⟩) ∈ S ∧ (0, ⟨c + 2, h⟩) ∈ S := by
  simp only [blockX, h, ↓reduceDIte] at hX
  exact ⟨hX (by simp), hX (by simp), hX (by simp), hX (by simp), hX (by simp)⟩

private lemma blockY_mem {m c : ℕ} (h : c + 2 < m) {S : Finset (Fin 4 × Fin m)}
    (hY : blockY m c ⊆ S) :
    (1, ⟨c, by omega⟩) ∈ S ∧ (3, ⟨c, by omega⟩) ∈ S ∧ (0, ⟨c + 1, by omega⟩) ∈ S ∧
      (2, ⟨c + 1, by omega⟩) ∈ S ∧ (3, ⟨c + 2, h⟩) ∈ S := by
  simp only [blockY, h, ↓reduceDIte] at hY
  exact ⟨hY (by simp), hY (by simp), hY (by simp), hY (by simp), hY (by simp)⟩

lemma blockX_inner {m c : ℕ} (h : c + 2 < m) {S : Finset (Fin 4 × Fin m)}
    (hX : blockX m c ⊆ S) :
    (0, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (1, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (2, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (2, ⟨c + 1, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) := by
  obtain ⟨ha0, hc0, hb1, hd1, _⟩ := blockX_mem h hX
  have ha0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ ha0
  have hc0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hc0
  have hb1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hb1
  have hd1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hd1
  have hb0' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
    (by omega) (Or.inr rfl) ha0' hc0' hb1'
  have hc1' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
    (by omega) (Or.inl rfl) hb1' hd1' hc0'
  exact ⟨ha0', hb0', hc0', hc1'⟩

private lemma blockY_inner {m c : ℕ} (h : c + 2 < m) {S : Finset (Fin 4 × Fin m)}
    (hY : blockY m c ⊆ S) :
    (1, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (2, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (3, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
      (1, ⟨c + 1, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) := by
  obtain ⟨hb0, hd0, ha1, hc1, _⟩ := blockY_mem h hY
  have hb0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hb0
  have hd0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hd0
  have ha1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ ha1
  have hc1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hc1
  have hc0' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
    (by omega) (Or.inr rfl) hb0' hd0' hc1'
  have hb1' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
    (by omega) (Or.inl rfl) ha1' hc1' hb0'
  exact ⟨hb0', hc0', hd0', hb1'⟩

/-- Predicate asserting all four vertices in column `j` lie in the $3$-bootstrap closure of `S`. -/
def ColFull (m : ℕ) (S : Finset (Fin 4 × Fin m)) (j : ℕ) : Prop :=
  ∀ r : Fin 4, ∀ hj : j < m, (r, ⟨j, hj⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)

private lemma blockX_prop {m c : ℕ} (hc1 : 1 ≤ c) (hc3 : c + 3 < m) {S : Finset (Fin 4 × Fin m)}
    (hprev : ColFull m S (c - 1)) (hX : blockX m c ⊆ S)
    (hr1 : (1, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _))
    (hr2 : (2, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _))
    (hr3 : (3, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)) :
    ColFull m S c ∧ ColFull m S (c + 1) ∧ ColFull m S (c + 2) := by
  obtain ⟨ha0, hc0, hb1, hd1, ha2⟩ := blockX_mem (by omega) hX
  obtain ⟨ha0', hb0', hc0', hc1'⟩ := blockX_inner (by omega) hX
  have hb1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hb1
  have hd1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hd1
  have ha2' := subset_percolationClosure (rectGridGraph 4 m) 3 _ ha2
  have hd0' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr rfl) (by omega) (hprev 3 (by omega)) hd1' hc0'
  have ha1' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) ha0' ha2' hb1'
  have hb2' := mem_closure_col4 1 0 (Or.inr rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hb1' hr1 ha2'
  have hc2' := mem_closure_col4 2 1 (Or.inr rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hc1' hr2 hb2'
  have hd2' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hd1' hr3 hc2'
  refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · fin_cases r <;> assumption
  · fin_cases r <;> assumption
  · fin_cases r <;> assumption

private lemma blockY_prop {m c : ℕ} (hc1 : 1 ≤ c) (hc3 : c + 3 < m) {S : Finset (Fin 4 × Fin m)}
    (hprev : ColFull m S (c - 1)) (hY : blockY m c ⊆ S)
    (hr0 : (0, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _))
    (hr1 : (1, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _))
    (hr2 : (2, ⟨c + 3, hc3⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)) :
    ColFull m S c ∧ ColFull m S (c + 1) ∧ ColFull m S (c + 2) := by
  obtain ⟨hb0, hd0, ha1, hc1, hd2⟩ := blockY_mem (by omega) hY
  obtain ⟨hb0', hc0', hd0', hb1'⟩ := blockY_inner (by omega) hY
  have ha1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ ha1
  have hc1' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hc1
  have hd2' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hd2
  have ha0' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr rfl) (by omega) (hprev 0 (by omega)) ha1' hb0'
  have hd1' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hd0' hd2' hc1'
  have hc2' := mem_closure_col4 2 3 (Or.inl rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hc1' hr2 hd2'
  have hb2' := mem_closure_col4 1 2 (Or.inl rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) hb1' hr1 hc2'
  have ha2' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inr rfl) (by omega) ha1' hr0 hb2'
  refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · fin_cases r <;> assumption
  · fin_cases r <;> assumption
  · fin_cases r <;> assumption

private lemma altChainXY_step_cols {m numBlocks : ℕ} (hbound : 1 + 3 * numBlocks < m)
    {S : Finset (Fin 4 × Fin m)} (hchain : altChainXY m 1 numBlocks ⊆ S)
    (hright : if numBlocks % 2 = 0 then
        (0, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (1, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)
      else
        (1, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (3, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _))
    {t : ℕ} (ht : t < numBlocks) (hcol_prev : ColFull m S (3 * t)) :
    ColFull m S (1 + 3 * t) ∧ ColFull m S (1 + 3 * t + 1) ∧ ColFull m S (1 + 3 * t + 2) := by
  have hblk : ∀ u < numBlocks,
      (if u % 2 = 0 then blockX m (1 + 3 * u) else blockY m (1 + 3 * u)) ⊆ S := fun u hu ↦
    Finset.Subset.trans (Finset.subset_biUnion_of_mem
      (fun v ↦ if v % 2 = 0 then blockX m (1 + 3 * v) else blockY m (1 + 3 * v))
      (Finset.mem_range.mpr hu)) hchain
  have hsub := hblk t ht
  by_cases hev : t % 2 = 0
  · simp only [hev, ↓reduceIte] at hsub
    have hr123 : (1, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (3, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) := by
      by_cases hlast : t + 1 = numBlocks
      · have hnot : ¬ numBlocks % 2 = 0 := by omega
        simp only [hnot, ↓reduceIte] at hright
        refine ⟨?_, ?_, ?_⟩
        · convert hright.1 using 2; exact Fin.ext (by dsimp; omega)
        · convert hright.2.1 using 2; exact Fin.ext (by dsimp; omega)
        · convert hright.2.2 using 2; exact Fin.ext (by dsimp; omega)
      · have hnext := hblk (t + 1) (by omega)
        have hnext_odd : ¬ (t + 1) % 2 = 0 := by omega
        simp only [hnext_odd, ↓reduceIte] at hnext
        obtain ⟨hb, hc, hd, _⟩ := blockY_inner (by omega) hnext
        refine ⟨?_, ?_, ?_⟩
        · convert hb using 2
        · convert hc using 2
        · convert hd using 2
    exact blockX_prop (c := 1 + 3 * t) (by omega) (by omega)
      (by simpa [Nat.add_sub_cancel_left] using hcol_prev) hsub hr123.1 hr123.2.1 hr123.2.2
  · simp only [hev, ↓reduceIte] at hsub
    have hr012 : (0, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (1, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * t + 3, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (S : Set _) := by
      by_cases hlast : t + 1 = numBlocks
      · have hevN : numBlocks % 2 = 0 := by omega
        simp only [hevN, ↓reduceIte] at hright
        refine ⟨?_, ?_, ?_⟩
        · convert hright.1 using 2; exact Fin.ext (by dsimp; omega)
        · convert hright.2.1 using 2; exact Fin.ext (by dsimp; omega)
        · convert hright.2.2 using 2; exact Fin.ext (by dsimp; omega)
      · have hnext := hblk (t + 1) (by omega)
        have hnext_ev : (t + 1) % 2 = 0 := by omega
        simp only [hnext_ev, ↓reduceIte] at hnext
        obtain ⟨ha, hb, hc, _⟩ := blockX_inner (by omega) hnext
        refine ⟨?_, ?_, ?_⟩
        · convert ha using 2
        · convert hb using 2
        · convert hc using 2
    exact blockY_prop (c := 1 + 3 * t) (by omega) (by omega)
      (by simpa [Nat.add_sub_cancel_left] using hcol_prev) hsub hr012.1 hr012.2.1 hr012.2.2

lemma altChainXY_prop {m numBlocks : ℕ} (hbound : 1 + 3 * numBlocks < m)
    {S : Finset (Fin 4 × Fin m)}
    (hcol0 : ColFull m S 0)
    (hchain : altChainXY m 1 numBlocks ⊆ S)
    (hright : if numBlocks % 2 = 0 then
        (0, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (1, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)
      else
        (1, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (2, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _) ∧
        (3, ⟨1 + 3 * numBlocks, hbound⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)) :
    ∀ j ≤ 3 * numBlocks, ColFull m S j := by
  have hstep : ∀ t ≤ numBlocks, ColFull m S (3 * t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hcol0
    | succ t ih =>
      intro ht
      have hcols := altChainXY_step_cols hbound hchain hright (by omega) (ih (by omega))
      rw [show 3 * (t + 1) = 1 + 3 * t + 2 by omega]
      exact hcols.2.2
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hcol0
  · obtain ⟨t, ht_eq⟩ : ∃ t, (j - 1) / 3 = t := ⟨_, rfl⟩
    have ht_lt : t < numBlocks := by omega
    have hcols := altChainXY_step_cols hbound hchain hright ht_lt (hstep t (by omega))
    have hj_cases : j = 1 + 3 * t ∨ j = 1 + 3 * t + 1 ∨ j = 1 + 3 * t + 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact hcols.1
    · exact hcols.2.1
    · exact hcols.2.2

/-- Initial boundary-column vertices in column `0` of `Fin 4 × Fin m` (`0 < m`). -/
def col0Four (m : ℕ) (hm : 0 < m) : Finset (Fin 4 × Fin m) :=
  {(0, ⟨0, hm⟩), (1, ⟨0, hm⟩), (3, ⟨0, hm⟩)}

lemma card_col0Four {m : ℕ} (hm : 0 < m) : (col0Four m hm).card = 3 := by
  simp only [col0Four]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp [Prod.ext_iff, Fin.ext_iff]

lemma col0Full_of_row2_col1 {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin 4 × Fin m)}
    (h0 : col0Four m (by omega) ⊆ S)
    (h21 : (2, ⟨1, by omega⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 (S : Set _)) :
    ColFull m S 0 := by
  simp only [col0Four, Finset.insert_subset_iff, Finset.singleton_subset_iff] at h0
  obtain ⟨ha0, hb0, hd0⟩ := h0
  have ha0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ ha0
  have hb0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hb0
  have hd0' := subset_percolationClosure (rectGridGraph 4 m) 3 _ hd0
  have hc0' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
    (by omega) (Or.inr rfl) hb0' hd0' h21
  intro r _
  fin_cases r <;> assumption

lemma disjoint_col0Four_altChainXY {m numBlocks : ℕ} (hm : 0 < m) :
    Disjoint (col0Four m hm) (altChainXY m 1 numBlocks) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have h1 := mem_altChainXY_cols hv2
  simp only [col0Four, Finset.mem_insert, Finset.mem_singleton] at hv1
  rcases hv1 with rfl | rfl | rfl <;> (dsimp at h1; omega)

lemma disjoint_col0Four_altChainXY_tail {m numBlocks tailStart : ℕ} (hm : 0 < m)
    (hle : 1 + 3 * numBlocks ≤ tailStart) (T : Finset (Fin 4 × Fin m))
    (hT : ∀ v ∈ T, tailStart ≤ v.2.val) :
    Disjoint (col0Four m hm ∪ altChainXY m 1 numBlocks) T := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv_tail := hT v hv2
  rw [Finset.mem_union] at hv1
  rcases hv1 with hv1 | hv1
  · simp only [col0Four, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | rfl | rfl <;> (dsimp at hv_tail; omega)
  · have h1 := mem_altChainXY_cols hv1
    omega

/-- Upper-bound finset construction on `Fin 4 × Fin m` (defined for all `m : ℕ`, returning `∅` when
`m < 2`; $3$-percolates with cardinality `5 * (m + 1) / 3 + 2` when `5 ≤ m` and `m % 3 = 2`). -/
def targetFourMod2 (m : ℕ) : Finset (Fin 4 × Fin m) :=
  if hm : 2 ≤ m then
    col0Four m (by omega) ∪ altChainXY m 1 ((m - 2) / 3) ∪
      {(0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (2, ⟨m - 1, by omega⟩),
        (3, ⟨m - 1, by omega⟩)}
  else ∅

lemma targetFourMod2_def (m : ℕ) :
    targetFourMod2 m =
      if hm : 2 ≤ m then
        {(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩)} ∪
          altChainXY m 1 ((m - 2) / 3) ∪
          {(0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (2, ⟨m - 1, by omega⟩),
            (3, ⟨m - 1, by omega⟩)}
      else ∅ := rfl

lemma card_targetFourMod2 {m : ℕ} (hm : 5 ≤ m) (hmod : m % 3 = 2) :
    (targetFourMod2 m).card = 5 * (m + 1) / 3 + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
  have hm2 : 2 ≤ m := by omega
  simp only [targetFourMod2, hm2, ↓reduceDIte]
  have hd2 := disjoint_col0Four_altChainXY_tail (numBlocks := (m - 2) / 3) (tailStart := m - 1)
    (by omega) (by omega)
    ({(0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (2, ⟨m - 1, by omega⟩),
      (3, ⟨m - 1, by omega⟩)} : Finset (Fin 4 × Fin m)) fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (dsimp; omega)
  rw [Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (disjoint_col0Four_altChainXY (by omega)),
    card_col0Four, card_altChainXY (by omega)]
  have h4 : ({(0, (⟨m - 1, by omega⟩ : Fin m)), (1, ⟨m - 1, by omega⟩),
      (2, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)} : Finset (Fin 4 × Fin m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals simp [Prod.ext_iff, Fin.ext_iff]
  rw [h4]
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 5 := by
    rw [hk, show 5 * (3 * k + 2 + 1) = 3 * (5 * k + 5) by omega, Nat.mul_div_right _ (by decide)]
  have hk' : (m - 2) / 3 = k := by omega
  omega

/-- If `5 ≤ m` and `m % 3 = 2`, then
`percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2`. -/
theorem grid4_claim15 {m : ℕ} (hm : 5 ≤ m) (hmod : m % 3 = 2) :
    percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hm2 : 2 ≤ m := by omega
  have hperc : IsPercolatingSet (rectGridGraph 4 m) 3 (targetFourMod2 m : Set (Fin 4 × Fin m)) := by
    rw [isPercolatingSet_iff]
    refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
    have hsub0 : col0Four m (by omega) ⊆ targetFourMod2 m := fun x hx ↦ by
      simp only [targetFourMod2, hm2, ↓reduceDIte, Finset.mem_union]; exact Or.inl (Or.inl hx)
    have hsub_chain : altChainXY m 1 k ⊆ targetFourMod2 m := fun x hx ↦ by
      have hk' : (m - 2) / 3 = k := by omega
      simp only [targetFourMod2, hm2, ↓reduceDIte, Finset.mem_union, hk']
      exact Or.inl (Or.inr hx)
    have hsub_last : ∀ r' : Fin 4,
        (r', ⟨m - 1, by omega⟩) ∈ targetFourMod2 m := by
      intro r'
      simp only [targetFourMod2, hm2, ↓reduceDIte, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      right; fin_cases r' <;> simp
    have hblk0 : blockX m 1 ⊆ targetFourMod2 m := by
      refine Finset.Subset.trans ?_ hsub_chain
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using hx⟩
    obtain ⟨_, _, hc1, _⟩ := blockX_inner (by omega) hblk0
    have hcol0 := col0Full_of_row2_col1 hm2 hsub0 hc1
    have hlast_cl : ∀ r' : Fin 4,
        (r', ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) := fun r' ↦ by
      have hmem := hsub_last r'
      convert subset_percolationClosure (rectGridGraph 4 m) 3 _ hmem using 2
      exact Fin.ext (by dsimp; omega)
    have hright : if k % 2 = 0 then
        (0, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) ∧
        (1, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) ∧
        (2, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _)
      else
        (1, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) ∧
        (2, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) ∧
        (3, ⟨1 + 3 * k, by omega⟩) ∈
          percolationClosure (rectGridGraph 4 m) 3 (targetFourMod2 m : Set _) := by
      split_ifs
      · exact ⟨hlast_cl 0, hlast_cl 1, hlast_cl 2⟩
      · exact ⟨hlast_cl 1, hlast_cl 2, hlast_cl 3⟩
    have hall := altChainXY_prop (by omega) hcol0 hsub_chain hright
    by_cases hj : j.val ≤ 3 * k
    · exact hall j.val hj r j.isLt
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      exact subset_percolationClosure (rectGridGraph 4 m) 3 _ (hsub_last r)
  rw [boxProd_percolationNumber_eq_rectGrid]
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
    (card_targetFourMod2 hm hmod)

end Grid4xmGeneralUpper

end Papers.arxiv_2307_14033
