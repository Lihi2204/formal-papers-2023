module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim

/-!
# $3$-Neighbor Bootstrap Percolation in $5 \times m$ Grids: Canonical Constructions

Formalizes the shifted-chain helper and the canonical odd-$m$ and even-$m$ $3$-percolating
constructions (`targetOdd5`, `targetEven5`) in $P_5 \mathbin{\square} P_m$ (`arXiv:2307.14033v1`,
Section 3.2 `\label{S:5xm}`).

## Main declarations

- `Papers.arxiv_2307_14033.exists_mem_chain_shift`: shifted-chain intersection lemma.
- `Papers.arxiv_2307_14033.targetOdd5`, `Papers.arxiv_2307_14033.card_targetOdd5`,
  `Papers.arxiv_2307_14033.isPercolatingSet_targetOdd5`.
- `Papers.arxiv_2307_14033.targetEven5`, `Papers.arxiv_2307_14033.card_targetEven5`,
  `Papers.arxiv_2307_14033.isPercolatingSet_targetEven5`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  Section 3.2 constructions for odd and even $m \ge 5$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Canonical Percolating Sets for Odd and Even `m ≥ 5` -/

section Grid5xmConstructions

private lemma mem_closure_col_5 {m : ℕ} {A : Set (Fin 5 × Fin m)}
    (r : Fin 5) (rn : Fin 5) (hrn : (r : ℕ) + 1 = rn ∨ (rn : ℕ) + 1 = r)
    {c c₁ c₂ : ℕ} (hc : c < m) (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (h1 : c₁ + 1 = c ∨ c + 1 = c₁) (h2 : c₂ + 1 = c ∨ c + 1 = c₂) (h12 : c₁ ≠ c₂)
    (hm1 : (r, ⟨c₁, hc₁⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A)
    (hm2 : (r, ⟨c₂, hc₂⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A)
    (hm3 : (rn, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A) :
    (r, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A :=
  mem_percolationClosure_of_three_neighbors
    (by
      intro h; have hv := congrArg (fun x ↦ x.2.val) h; dsimp at hv; exact h12 hv)
    (by
      intro h; have := congrArg (fun x ↦ x.1.val) h; dsimp at this
      rcases hrn with h' | h' <;> omega)
    (by
      intro h; have := congrArg (fun x ↦ x.1.val) h; dsimp at this
      rcases hrn with h' | h' <;> omega)
    (rectGrid_adj_col r (Or.symm h1))
    (rectGrid_adj_col r (Or.symm h2))
    (rectGrid_adj_row ⟨c, hc⟩ hrn)
    hm1 hm2 hm3

private lemma mem_closure_row_adj_col_5 {m : ℕ} {A : Set (Fin 5 × Fin m)}
    (r r₁ r₂ : Fin 5) (h12 : r₁ ≠ r₂)
    (hr1 : (r : ℕ) + 1 = r₁ ∨ (r₁ : ℕ) + 1 = r)
    (hr2 : (r : ℕ) + 1 = r₂ ∨ (r₂ : ℕ) + 1 = r)
    {c c' : ℕ} (hc : c < m) (hc' : c' < m) (hcc : c' + 1 = c ∨ c + 1 = c')
    (hm1 : (r₁, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A)
    (hm2 : (r₂, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A)
    (hm3 : (r, ⟨c', hc'⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A) :
    (r, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 A :=
  mem_percolationClosure_of_three_neighbors
    (by intro h; have := congrArg Prod.fst h; exact h12 this)
    (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega)
    (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega)
    (rectGrid_adj_row ⟨c, hc⟩ hr1)
    (rectGrid_adj_row ⟨c, hc⟩ hr2)
    (rectGrid_adj_col r (Or.symm hcc))
    hm1 hm2 hm3

/-- Shifting a vertex-disjoint chain in `Fin 5 × Fin w` rightward by `j` columns into
`Fin 5 × Fin m` yields a vertex in any $3$-percolating finset `S` whenever the shifted endpoints
lie on the boundary. -/
lemma exists_mem_chain_shift {m w : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set _))
    {j : ℕ} (L : List (Fin 5 × Fin w)) (hj : ∀ p ∈ L, j + p.2.val < m)
    (hlen : 2 ≤ L.length) (hnodup : L.Nodup)
    (hc : L.IsChain (rectGridGraph 5 w).Adj)
    (hhead : isGridBoundary ((L.head (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.head (List.ne_nil_of_length_pos (by omega))).2.val,
        hj _ (List.head_mem _)⟩ : Fin m)))
    (hlast : isGridBoundary ((L.getLast (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.getLast (List.ne_nil_of_length_pos (by omega))).2.val,
        hj _ (List.getLast_mem _)⟩ : Fin m))) :
    ∃ p ∈ L, ∃ hpm : j + p.2.val < m, (p.1, (⟨j + p.2.val, hpm⟩ : Fin m)) ∈ S := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hm_pos : 0 < m := by
    have h0 := hj (L.head hne) (List.head_mem hne)
    omega
  let f : Fin 5 × Fin w → Fin 5 × Fin m :=
    fun p ↦ (p.1, ⟨min (j + p.2.val) (m - 1), by omega⟩)
  have hf_snd : ∀ p ∈ L, (f p).2.val = j + p.2.val := by
    intro p hp; have := hj p hp; dsimp [f]; omega
  let L' : List (Fin 5 × Fin m) := L.map f
  have hlen' : 2 ≤ L'.length := by simp [L', hlen]
  have hnodup' : L'.Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a ha b hb hab
    have h1 : a.1 = b.1 := congrArg (fun p ↦ p.1) hab
    have h2 : (f a).2.val = (f b).2.val := congrArg (fun q ↦ q.2.val) hab
    rw [hf_snd a ha, hf_snd b hb] at h2
    exact Prod.ext h1 (Fin.ext (by omega))
  have hc' : L'.IsChain (rectGridGraph 5 m).Adj := by
    have hmap : ∀ xs : List (Fin 5 × Fin w), (∀ p ∈ xs, j + p.2.val < m) →
        xs.IsChain (rectGridGraph 5 w).Adj → (xs.map f).IsChain (rectGridGraph 5 m).Adj := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons x rest ih =>
        intro hxs hch
        rcases rest with _ | ⟨y, ys⟩
        · simp
        · rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          rw [List.isChain_cons_cons] at hch
          refine ⟨?_, ih (fun p hp ↦ hxs p (List.mem_cons_of_mem x hp)) hch.2⟩
          have hadj := rectGridGraph_adj_iff.mp hch.1
          rw [rectGridGraph_adj_iff]
          have hx_le := hxs x (by simp)
          have hy_le := hxs y (by simp)
          rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · left; refine ⟨h1, ?_⟩; dsimp [f]; omega
          · right; refine ⟨Fin.ext ?_, h1⟩; dsimp [f]; rw [h2]
    exact hmap L hj hc
  have hhd_eq : L'.head (List.ne_nil_of_length_pos (by omega)) = f (L.head hne) :=
    List.head_map (by simp [hne])
  have hlt_eq : L'.getLast (List.ne_nil_of_length_pos (by omega)) = f (L.getLast hne) :=
    List.getLast_map (by simp [hne])
  have hhead' : isGridBoundary (L'.head (List.ne_nil_of_length_pos (by omega))) := by
    rw [hhd_eq]
    convert hhead using 2
    exact Fin.ext (hf_snd _ (List.head_mem hne))
  have hlast' : isGridBoundary (L'.getLast (List.ne_nil_of_length_pos (by omega))) := by
    rw [hlt_eq]
    convert hlast using 2
    exact Fin.ext (hf_snd _ (List.getLast_mem hne))
  obtain ⟨x, hxL', hxS⟩ :=
    exists_mem_of_isPercolatingSet_three_of_chain L' hlen' hnodup' hc' hhead' hlast' hS
  rw [List.mem_map] at hxL'
  obtain ⟨p, hpL, hpf⟩ := hxL'
  refine ⟨p, hpL, hj p hpL, ?_⟩
  have hpf_eq : (p.1, (⟨j + p.2.val, hj p hpL⟩ : Fin m)) = x := by
    rw [← hpf]
    exact Prod.ext rfl (Fin.ext (hf_snd p hpL).symm)
  exact hpf_eq ▸ hxS

/-- Canonical finset $S_{\mathrm{odd}}$ on `Fin 5 × Fin m` (defined for all `m : ℕ`;
$3$-percolates in `rectGridGraph 5 m` with cardinality `2 * m + 2` whenever `5 ≤ m` is odd). -/
def targetOdd5 (m : ℕ) : Finset (Fin 5 × Fin m) :=
  Finset.univ.filter fun v ↦
    if v.2.val = 0 ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
    else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
    else v.1 = 1 ∨ v.1 = 3

lemma targetOdd5_def (m : ℕ) :
    targetOdd5 m = Finset.univ.filter fun v ↦
      if v.2.val = 0 ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
      else v.1 = 1 ∨ v.1 = 3 := rfl

@[simp, grind =]
lemma mem_targetOdd5_iff {m : ℕ} {v : Fin 5 × Fin m} :
    v ∈ targetOdd5 m ↔
      (if v.2.val = 0 ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
      else v.1 = 1 ∨ v.1 = 3) := by
  simp [targetOdd5_def]

private lemma card_targetOdd5_col {m : ℕ} {j : ℕ} (hj : j < m) :
    gridColCard (targetOdd5 m) j = if j = 0 ∨ j + 1 = m then 3 else 2 := by
  rw [gridColCard_lt _ hj]
  have hsub : targetOdd5 m ∩ gridColFinset ⟨j, hj⟩ =
      if j = 0 ∨ j + 1 = m then {(0, ⟨j, hj⟩), (2, ⟨j, hj⟩), (4, ⟨j, hj⟩)}
      else if j % 2 = 0 then {(0, ⟨j, hj⟩), (4, ⟨j, hj⟩)}
      else {(1, ⟨j, hj⟩), (3, ⟨j, hj⟩)} := by
    ext ⟨r, c⟩
    rw [Finset.mem_inter, mem_targetOdd5_iff, mem_gridColFinset]
    dsimp only
    by_cases hc : c = ⟨j, hj⟩
    · subst hc
      by_cases hend : j = 0 ∨ j + 1 = m <;> by_cases hev : j % 2 = 0 <;>
        simp only [hend, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, and_true]
    · by_cases hend : j = 0 ∨ j + 1 = m
      · simp [hend, hc, Prod.ext_iff]
      · by_cases hev : j % 2 = 0 <;> simp [hend, hev, hc, Prod.ext_iff]
  rw [hsub]
  split_ifs <;> simp [Prod.ext_iff]

/-- Exact cardinality of `Papers.arxiv_2307_14033.targetOdd5 m` for `5 ≤ m`: `2 * m + 2`. -/
theorem card_targetOdd5 {m : ℕ} (hm : 5 ≤ m) : (targetOdd5 m).card = 2 * m + 2 := by
  rw [card_eq_sum_Ico_gridColCard]
  have hsplit1 : Finset.Ico 0 m = {0} ∪ Finset.Ico 1 (m - 1) ∪ {m - 1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint {0} (Finset.Ico 1 (m - 1)) := by simp
  have hd2 : Disjoint ({0} ∪ Finset.Ico 1 (m - 1)) {m - 1} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  rw [hsplit1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
    Finset.sum_singleton, card_targetOdd5_col (by omega), card_targetOdd5_col (by omega)]
  have hterm : ∑ j ∈ Finset.Ico 1 (m - 1), gridColCard (targetOdd5 m) j =
      ∑ _j ∈ Finset.Ico 1 (m - 1), 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [card_targetOdd5_col (by omega)]
    have hnot : ¬ (j = 0 ∨ j + 1 = m) := by omega
    simp [hnot]
  rw [hterm, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hlast : m - 1 = 0 ∨ m - 1 + 1 = m := Or.inr (by omega)
  simp [hlast]
  omega

/-- For odd `5 ≤ m`, `Papers.arxiv_2307_14033.targetOdd5 m` is a $3$-percolating set of
`rectGridGraph 5 m`. -/
theorem isPercolatingSet_targetOdd5 {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    IsPercolatingSet (rectGridGraph 5 m) 3 (targetOdd5 m : Set (Fin 5 × Fin m)) := by
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
  have hmem : ∀ v ∈ targetOdd5 m,
      v ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) :=
    fun v hv ↦ subset_percolationClosure (rectGridGraph 5 m) 3 _ hv
  have hrow04_even : ∀ c : ℕ, (hc : c < m) → c % 2 = 0 →
      (0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) ∧
        (4, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc hev
    by_cases hend : c = 0 ∨ c + 1 = m
    · exact ⟨hmem _ (by simp [hend]), hmem _ (by simp [hend])⟩
    · exact ⟨hmem _ (by simp [hend, hev]), hmem _ (by simp [hend, hev])⟩
  have hrow13_odd : ∀ c : ℕ, (hc : c < m) → c % 2 = 1 →
      (1, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) ∧
        (3, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc _
    have hm1_even : (m - 1) % 2 = 0 := by rcases hodd with ⟨k, rfl⟩; omega
    have hnot : ¬ (c = 0 ∨ c + 1 = m) := by omega
    have hnev : ¬ c % 2 = 0 := by omega
    exact ⟨hmem _ (by simp [hnot, hnev]), hmem _ (by simp [hnot, hnev])⟩
  have hrow0_all : ∀ c : ℕ, (hc : c < m) →
      (0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc
    by_cases hev : c % 2 = 0
    · exact (hrow04_even c hc hev).1
    · have hm1_even : (m - 1) % 2 = 0 := by rcases hodd with ⟨k, rfl⟩; omega
      have hlt : c + 1 < m := by omega
      exact mem_closure_col_5 0 1 (Or.inl rfl) hc (by omega) hlt (Or.inl (by omega)) (Or.inr rfl)
        (by omega) (hrow04_even (c - 1) (by omega) (by omega)).1
        (hrow04_even (c + 1) hlt (by omega)).1 (hrow13_odd c hc (by omega)).1
  have hrow4_all : ∀ c : ℕ, (hc : c < m) →
      (4, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc
    by_cases hev : c % 2 = 0
    · exact (hrow04_even c hc hev).2
    · have hm1_even : (m - 1) % 2 = 0 := by rcases hodd with ⟨k, rfl⟩; omega
      have hlt : c + 1 < m := by omega
      exact mem_closure_col_5 4 3 (Or.inr rfl) hc (by omega) hlt (Or.inl (by omega)) (Or.inr rfl)
        (by omega) (hrow04_even (c - 1) (by omega) (by omega)).2
        (hrow04_even (c + 1) hlt (by omega)).2 (hrow13_odd c hc (by omega)).2
  have hrow1_all : ∀ c : ℕ, (hc : c < m) →
      (1, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc
    by_cases hco : c % 2 = 1
    · exact (hrow13_odd c hc hco).1
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exact mem_closure_row_adj_col_5 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) hc
          (by omega) (Or.inr rfl) (hrow0_all 0 hc) (hmem _ (by simp))
          (hrow13_odd 1 (by omega) rfl).1
      · by_cases hlast : c + 1 = m
        · exact mem_closure_row_adj_col_5 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) hc
            (by omega) (Or.inl (by omega)) (hrow0_all c hc) (hmem _ (by simp [hlast]))
            (hrow13_odd (c - 1) (by omega) (by omega)).1
        · exact mem_closure_col_5 1 0 (Or.inr rfl) hc (by omega) (by omega)
            (Or.inl (by omega)) (Or.inr rfl) (by omega)
            (hrow13_odd (c - 1) (by omega) (by omega)).1
            (hrow13_odd (c + 1) (by omega) (by omega)).1 (hrow0_all c hc)
  have hrow3_all : ∀ c : ℕ, (hc : c < m) →
      (3, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c hc
    by_cases hco : c % 2 = 1
    · exact (hrow13_odd c hc hco).2
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exact mem_closure_row_adj_col_5 3 2 4 (by decide) (Or.inr rfl) (Or.inl rfl) hc
          (by omega) (Or.inr rfl) (hmem _ (by simp)) (hrow4_all 0 hc)
          (hrow13_odd 1 (by omega) rfl).2
      · by_cases hlast : c + 1 = m
        · exact mem_closure_row_adj_col_5 3 2 4 (by decide) (Or.inr rfl) (Or.inl rfl) hc
            (by omega) (Or.inl (by omega)) (hmem _ (by simp [hlast])) (hrow4_all c hc)
            (hrow13_odd (c - 1) (by omega) (by omega)).2
        · exact mem_closure_col_5 3 4 (Or.inl rfl) hc (by omega) (by omega)
            (Or.inl (by omega)) (Or.inr rfl) (by omega)
            (hrow13_odd (c - 1) (by omega) (by omega)).2
            (hrow13_odd (c + 1) (by omega) (by omega)).2 (hrow4_all c hc)
  have hrow2_all : ∀ c : ℕ, (hc : c < m) →
      (2, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetOdd5 m : Set _) := by
    intro c
    induction c with
    | zero => intro hc; exact hmem _ (by simp)
    | succ c ih =>
      intro hc
      exact mem_closure_row_adj_col_5 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) hc
        (by omega) (Or.inl rfl) (hrow1_all (c + 1) hc) (hrow3_all (c + 1) hc) (ih (by omega))
  fin_cases r
  · exact hrow0_all j.val j.isLt
  · exact hrow1_all j.val j.isLt
  · exact hrow2_all j.val j.isLt
  · exact hrow3_all j.val j.isLt
  · exact hrow4_all j.val j.isLt

/-- Canonical $3$-percolating finset $S_{\mathrm{even}}$ on `Fin 5 × Fin m` for even `5 ≤ m`. -/
def targetEven5 (m : ℕ) : Finset (Fin 5 × Fin m) :=
  Finset.univ.filter fun v ↦
    if v.2.val = 0 ∨ v.2.val + 2 = m ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
    else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
    else v.1 = 1 ∨ v.1 = 3

lemma targetEven5_def (m : ℕ) :
    targetEven5 m = Finset.univ.filter fun v ↦
      if v.2.val = 0 ∨ v.2.val + 2 = m ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
      else v.1 = 1 ∨ v.1 = 3 := rfl

@[simp, grind =]
lemma mem_targetEven5_iff {m : ℕ} {v : Fin 5 × Fin m} :
    v ∈ targetEven5 m ↔
      (if v.2.val = 0 ∨ v.2.val + 2 = m ∨ v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 4
      else v.1 = 1 ∨ v.1 = 3) := by
  simp [targetEven5_def]

private lemma card_targetEven5_col {m : ℕ} {j : ℕ} (hj : j < m) :
    gridColCard (targetEven5 m) j =
      if j = 0 ∨ j + 2 = m ∨ j + 1 = m then 3 else 2 := by
  rw [gridColCard_lt _ hj]
  have hsub : targetEven5 m ∩ gridColFinset ⟨j, hj⟩ =
      if j = 0 ∨ j + 2 = m ∨ j + 1 = m then {(0, ⟨j, hj⟩), (2, ⟨j, hj⟩), (4, ⟨j, hj⟩)}
      else if j % 2 = 0 then {(0, ⟨j, hj⟩), (4, ⟨j, hj⟩)}
      else {(1, ⟨j, hj⟩), (3, ⟨j, hj⟩)} := by
    ext ⟨r, c⟩
    rw [Finset.mem_inter, mem_targetEven5_iff, mem_gridColFinset]
    dsimp only
    by_cases hc : c = ⟨j, hj⟩
    · subst hc
      by_cases hend : j = 0 ∨ j + 2 = m ∨ j + 1 = m <;> by_cases hev : j % 2 = 0 <;>
        simp only [hend, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, and_true]
    · by_cases hend : j = 0 ∨ j + 2 = m ∨ j + 1 = m
      · simp [hend, hc, Prod.ext_iff]
      · by_cases hev : j % 2 = 0 <;> simp [hend, hev, hc, Prod.ext_iff]
  rw [hsub]
  split_ifs <;> simp [Prod.ext_iff]

/-- Exact cardinality of `Papers.arxiv_2307_14033.targetEven5 m` for `5 ≤ m`: `2 * m + 3`. -/
theorem card_targetEven5 {m : ℕ} (hm : 5 ≤ m) : (targetEven5 m).card = 2 * m + 3 := by
  rw [card_eq_sum_Ico_gridColCard]
  have hsplit : Finset.Ico 0 m =
      ({0} ∪ Finset.Ico 1 (m - 2)) ∪ ({m - 2} ∪ {m - 1}) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint {0} (Finset.Ico 1 (m - 2)) := by simp
  have hd2 : Disjoint ({m - 2} : Finset ℕ) {m - 1} := by simp; omega
  have hd3 : Disjoint ({0} ∪ Finset.Ico 1 (m - 2)) ({m - 2} ∪ {m - 1}) := by
    simp only [Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    card_targetEven5_col (by omega), card_targetEven5_col (by omega),
    card_targetEven5_col (by omega)]
  have hterm : ∑ j ∈ Finset.Ico 1 (m - 2), gridColCard (targetEven5 m) j =
      ∑ _j ∈ Finset.Ico 1 (m - 2), 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [card_targetEven5_col (by omega)]
    have hnot : ¬ (j = 0 ∨ j + 2 = m ∨ j + 1 = m) := by omega
    simp [hnot]
  rw [hterm, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hm2 : (m - 2 = 0 ∨ m - 2 + 2 = m ∨ m - 2 + 1 = m) := Or.inr (Or.inl (by omega))
  have hm1 : (m - 1 = 0 ∨ m - 1 + 2 = m ∨ m - 1 + 1 = m) := Or.inr (Or.inr (by omega))
  simp [hm2, hm1]
  omega

/-- For even `5 ≤ m`, `Papers.arxiv_2307_14033.targetEven5 m` is a $3$-percolating set of
`rectGridGraph 5 m`. -/
theorem isPercolatingSet_targetEven5 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) :
    IsPercolatingSet (rectGridGraph 5 m) 3 (targetEven5 m : Set (Fin 5 × Fin m)) := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
  have hmem : ∀ v ∈ targetEven5 m,
      v ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) :=
    fun v hv ↦ subset_percolationClosure (rectGridGraph 5 m) 3 _ hv
  have hrow04_even : ∀ c : ℕ, (hc : c < m) → c % 2 = 0 →
      (0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) ∧
        (4, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc hev
    by_cases hend : c = 0 ∨ c + 2 = m ∨ c + 1 = m
    · exact ⟨hmem _ (by simp [hend]), hmem _ (by simp [hend])⟩
    · exact ⟨hmem _ (by simp [hend, hev]), hmem _ (by simp [hend, hev])⟩
  have hrow13_odd : ∀ c : ℕ, (hc : c + 2 < m) → c % 2 = 1 →
      (1, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) ∧
        (3, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc _
    have hnot : ¬ (c = 0 ∨ c + 2 = m ∨ c + 1 = m) := by omega
    have hnev : ¬ c % 2 = 0 := by omega
    exact ⟨hmem _ (by simp [hnot, hnev]), hmem _ (by simp [hnot, hnev])⟩
  have hm1_in :
      (0, ⟨m - 1, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) ∧
        (2, ⟨m - 1, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) ∧
        (4, ⟨m - 1, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) :=
    ⟨hmem _ (by simp [show m - 1 + 1 = m by omega]),
      hmem _ (by simp [show m - 1 + 1 = m by omega]),
      hmem _ (by simp [show m - 1 + 1 = m by omega])⟩
  have hm2_even : (m - 2) % 2 = 0 := by rcases heven with ⟨k, rfl⟩; omega
  have hrow0_all : ∀ c : ℕ, (hc : c < m) →
      (0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc
    by_cases hev : c % 2 = 0
    · exact (hrow04_even c hc hev).1
    · by_cases hlast : c + 1 = m
      · have hcm : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hcm]; exact hm1_in.1
      · have hlt : c + 2 < m := by omega
        exact mem_closure_col_5 0 1 (Or.inl rfl) hc (by omega) (by omega) (Or.inl (by omega))
          (Or.inr rfl) (by omega) (hrow04_even (c - 1) (by omega) (by omega)).1
          (hrow04_even (c + 1) (by omega) (by omega)).1 (hrow13_odd c hlt (by omega)).1
  have hrow4_all : ∀ c : ℕ, (hc : c < m) →
      (4, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc
    by_cases hev : c % 2 = 0
    · exact (hrow04_even c hc hev).2
    · by_cases hlast : c + 1 = m
      · have hcm : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hcm]; exact hm1_in.2.2
      · have hlt : c + 2 < m := by omega
        exact mem_closure_col_5 4 3 (Or.inr rfl) hc (by omega) (by omega) (Or.inl (by omega))
          (Or.inr rfl) (by omega) (hrow04_even (c - 1) (by omega) (by omega)).2
          (hrow04_even (c + 1) (by omega) (by omega)).2 (hrow13_odd c hlt (by omega)).2
  have hm2_in :
      (1, ⟨m - 2, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) ∧
        (3, ⟨m - 2, by omega⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) :=
    ⟨mem_closure_row_adj_col_5 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) (hrow0_all (m - 2) (by omega))
        (hmem _ (by simp [show m - 2 + 2 = m by omega]))
        (hrow13_odd (m - 3) (by omega) (by omega)).1,
      mem_closure_row_adj_col_5 3 2 4 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) (hmem _ (by simp [show m - 2 + 2 = m by omega]))
        (hrow4_all (m - 2) (by omega))
        (hrow13_odd (m - 3) (by omega) (by omega)).2⟩
  have hrow1_all : ∀ c : ℕ, (hc : c < m) →
      (1, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc
    by_cases hlt2 : c + 2 < m
    · by_cases hco : c % 2 = 1
      · exact (hrow13_odd c hlt2 hco).1
      · rcases Nat.eq_zero_or_pos c with rfl | hcpos
        · exact mem_closure_row_adj_col_5 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) hc
            (by omega) (Or.inr rfl) (hrow0_all 0 hc) (hmem _ (by simp))
            (hrow13_odd 1 (by omega) rfl).1
        · exact mem_closure_col_5 1 0 (Or.inr rfl) hc (by omega) (by omega)
            (Or.inl (by omega)) (Or.inr rfl) (by omega)
            (hrow13_odd (c - 1) (by omega) (by omega)).1
            (by
              by_cases hpen : c + 3 < m
              · exact (hrow13_odd (c + 1) hpen (by omega)).1
              · have hfeq : (⟨c + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfeq]; exact hm2_in.1)
            (hrow0_all c hc)
    · by_cases hm2 : c = m - 2
      · have hfeq : (⟨c, hc⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm2_in.1
      · have hfeq : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfeq]
        exact mem_closure_row_adj_col_5 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
          (by omega) (Or.inl (by omega)) hm1_in.1 hm1_in.2.1 hm2_in.1
  have hrow3_all : ∀ c : ℕ, (hc : c < m) →
      (3, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c hc
    by_cases hlt2 : c + 2 < m
    · by_cases hco : c % 2 = 1
      · exact (hrow13_odd c hlt2 hco).2
      · rcases Nat.eq_zero_or_pos c with rfl | hcpos
        · exact mem_closure_row_adj_col_5 3 2 4 (by decide) (Or.inr rfl) (Or.inl rfl) hc
            (by omega) (Or.inr rfl) (hmem _ (by simp)) (hrow4_all 0 hc)
            (hrow13_odd 1 (by omega) rfl).2
        · exact mem_closure_col_5 3 4 (Or.inl rfl) hc (by omega) (by omega)
            (Or.inl (by omega)) (Or.inr rfl) (by omega)
            (hrow13_odd (c - 1) (by omega) (by omega)).2
            (by
              by_cases hpen : c + 3 < m
              · exact (hrow13_odd (c + 1) hpen (by omega)).2
              · have hfeq : (⟨c + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfeq]; exact hm2_in.2)
            (hrow4_all c hc)
    · by_cases hm2 : c = m - 2
      · have hfeq : (⟨c, hc⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm2_in.2
      · have hfeq : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfeq]
        exact mem_closure_row_adj_col_5 3 2 4 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
          (by omega) (Or.inl (by omega)) hm1_in.2.1 hm1_in.2.2 hm2_in.2
  have hrow2_all : ∀ c : ℕ, (hc : c < m) →
      (2, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 5 m) 3 (targetEven5 m : Set _) := by
    intro c
    induction c with
    | zero => intro hc; exact hmem _ (by simp)
    | succ c ih =>
      intro hc
      exact mem_closure_row_adj_col_5 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) hc
        (by omega) (Or.inl rfl) (hrow1_all (c + 1) hc) (hrow3_all (c + 1) hc) (ih (by omega))
  fin_cases r
  · exact hrow0_all j.val j.isLt
  · exact hrow1_all j.val j.isLt
  · exact hrow2_all j.val j.isLt
  · exact hrow3_all j.val j.isLt
  · exact hrow4_all j.val j.isLt

end Grid5xmConstructions

end Papers.arxiv_2307_14033
