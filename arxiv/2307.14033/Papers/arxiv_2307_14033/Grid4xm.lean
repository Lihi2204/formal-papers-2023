module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid4xmLower
public import Papers.arxiv_2307_14033.Grid4xmSpecial
public import Papers.arxiv_2307_14033.Grid4xmChain

/-!
# $3$-Neighbor Bootstrap Percolation in $4 \times m$ Grids: Upper Bounds and Theorem 2.3

Formalizes Claims 16–17, Theorem 3.6, and Theorem 2.3 of Jaka Hedžet and Michael A.
Henning (`arXiv:2307.14033v1`, 2023-07-26).

## Main declarations

- `Papers.arxiv_2307_14033.targetFourMod1`, `Papers.arxiv_2307_14033.targetFourMod0`.
- `Papers.arxiv_2307_14033.grid4_claim16`, `Papers.arxiv_2307_14033.grid4_claim17`.
- `Papers.arxiv_2307_14033.grid4_upper_bound`,
  `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_four`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim16}`: `Papers.arxiv_2307_14033.grid4_claim16`
  - `\label{c:claim17}`: `Papers.arxiv_2307_14033.grid4_claim17`
  - `\label{thm:4xm-upper}`: `Papers.arxiv_2307_14033.grid4_upper_bound`
  - `\label{thm:4xm}`: `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_four`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Claims 16 and 17 -/

section Grid4xmGeneralUpper

/-- Tail vertices in the last three columns for `m % 3 = 1` (`4 ≤ m`). -/
def tailMod1 (m : ℕ) (hm : 4 ≤ m) : Finset (Fin 4 × Fin m) :=
  if m % 6 = 1 then
    {(1, ⟨m - 3, by omega⟩), (3, ⟨m - 3, by omega⟩),
     (0, ⟨m - 2, by omega⟩), (2, ⟨m - 2, by omega⟩),
     (0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)}
  else
    {(0, ⟨m - 3, by omega⟩), (2, ⟨m - 3, by omega⟩),
     (1, ⟨m - 2, by omega⟩), (3, ⟨m - 2, by omega⟩),
     (0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)}

private lemma card_tailMod1 {m : ℕ} (hm : 4 ≤ m) : (tailMod1 m hm).card = 7 := by
  dsimp only [tailMod1]
  split_ifs
  all_goals
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals
      first
      | (simp [Prod.ext_iff, Fin.ext_iff]; done)
      | (simp [Prod.ext_iff, Fin.ext_iff]; omega)

private lemma mem_tailMod1_cols {m : ℕ} (hm : 4 ≤ m) {v : Fin 4 × Fin m} (hv : v ∈ tailMod1 m hm) :
    m - 3 ≤ v.2.val := by
  dsimp only [tailMod1] at hv
  split_ifs at hv
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)

/-- Upper-bound finset construction on `Fin 4 × Fin m` (defined for all `m : ℕ`, returning `∅` when
`m < 4`; $3$-percolates with cardinality `5 * (m + 1) / 3 + 2` when `4 ≤ m` and `m % 3 = 1`). -/
def targetFourMod1 (m : ℕ) : Finset (Fin 4 × Fin m) :=
  if hm : 4 ≤ m then
    col0Four m (by omega) ∪ altChainXY m 1 ((m - 4) / 3) ∪ tailMod1 m hm
  else ∅

lemma targetFourMod1_def (m : ℕ) :
    targetFourMod1 m =
      if hm : 4 ≤ m then
        {(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩)} ∪
          altChainXY m 1 ((m - 4) / 3) ∪
          (if m % 6 = 1 then
            {(1, ⟨m - 3, by omega⟩), (3, ⟨m - 3, by omega⟩),
             (0, ⟨m - 2, by omega⟩), (2, ⟨m - 2, by omega⟩),
             (0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)}
          else
            {(0, ⟨m - 3, by omega⟩), (2, ⟨m - 3, by omega⟩),
             (1, ⟨m - 2, by omega⟩), (3, ⟨m - 2, by omega⟩),
             (0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)})
      else ∅ := rfl

lemma card_targetFourMod1 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 1) :
    (targetFourMod1 m).card = 5 * (m + 1) / 3 + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
  simp only [targetFourMod1, hm, ↓reduceDIte]
  have hd2 := disjoint_col0Four_altChainXY_tail (numBlocks := (m - 4) / 3) (tailStart := m - 3)
    (by omega) (by omega) (tailMod1 m hm) fun _ hv ↦ mem_tailMod1_cols hm hv
  rw [Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (disjoint_col0Four_altChainXY (by omega)),
    card_col0Four, card_altChainXY (by omega), card_tailMod1 hm]
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 3 := by
    rw [hk, show 5 * (3 * k + 1 + 1) = 3 * (5 * k + 3) + 1 by omega, Nat.mul_add_div (by decide)]
  have hdiv2 : (m - 4) / 3 = k - 1 := by omega
  omega

/-- If `4 ≤ m` and `m % 3 = 1`, then
`percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2`. -/
theorem grid4_claim16 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 1) :
    percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hperc : IsPercolatingSet (rectGridGraph 4 m) 3 (targetFourMod1 m : Set (Fin 4 × Fin m)) := by
    rw [isPercolatingSet_iff]
    refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
    let S := targetFourMod1 m
    let cl := percolationClosure (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m))
    have hmem : ∀ v ∈ S, v ∈ cl := fun v hv ↦ subset_percolationClosure (rectGridGraph 4 m) 3 _ hv
    have hsub0 : col0Four m (by omega) ⊆ S := fun x hx ↦ by
      simp only [S, targetFourMod1, hm, ↓reduceDIte, Finset.mem_union]
      exact Or.inl (Or.inl hx)
    have hsub_chain : altChainXY m 1 (k - 1) ⊆ S := fun x hx ↦ by
      have hk' : (m - 4) / 3 = k - 1 := by omega
      simp only [S, targetFourMod1, hm, ↓reduceDIte, Finset.mem_union, hk']
      exact Or.inl (Or.inr hx)
    have hsub_tail : tailMod1 m hm ⊆ S := fun x hx ↦ by
      simp only [S, targetFourMod1, hm, ↓reduceDIte, Finset.mem_union]
      exact Or.inr hx
    by_cases hmod6 : m % 6 = 1
    · have hk2 : 2 ≤ k := by omega
      have htail := hsub_tail
      simp only [tailMod1, hmod6, ↓reduceIte, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at htail
      obtain ⟨hb3, hd3, ha2, hc2, ha1, hb1, hd1⟩ := htail
      have hb3' := hmem _ hb3; have hd3' := hmem _ hd3
      have ha2' := hmem _ ha2; have hc2' := hmem _ hc2
      have ha1' := hmem _ ha1; have hb1' := hmem _ hb1; have hd1' := hmem _ hd1
      have hc3' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inr (by omega)) hb3' hd3' hc2'
      have hblk0 : blockX m 1 ⊆ S := by
        refine Finset.Subset.trans ?_ hsub_chain
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using hx⟩
      obtain ⟨_, _, hc_col1, _⟩ := blockX_inner (by omega) hblk0
      have hcol0 := col0Full_of_row2_col1 (by omega) hsub0 hc_col1
      have hright : if (k - 1) % 2 = 0 then
          (0, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl
        else
          (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (3, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl := by
        have hodd : ¬ (k - 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · convert hb3' using 2; exact Fin.ext (by dsimp; omega)
        · convert hc3' using 2; exact Fin.ext (by dsimp; omega)
        · convert hd3' using 2; exact Fin.ext (by dsimp; omega)
      have hall := altChainXY_prop (by omega) hcol0 hsub_chain hright
      have hcol_m4 : ColFull m S (m - 4) := hall (m - 4) (by omega)
      have ha3' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) (hcol_m4 0 (by omega)) ha2' hb3'
      have hb2' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) ha2' hc2' hb3'
      have hc1' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) hb1' hd1' hc2'
      have hd2' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) hd3' hd1' hc2'
      by_cases hj : j.val ≤ 3 * (k - 1)
      · exact hall j.val hj r j.isLt
      · have hj_cases : j.val = m - 3 ∨ j.val = m - 2 ∨ j.val = m - 1 := by omega
        rcases hj_cases with h | h | h
        · have hj_eq : j = ⟨m - 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
    · have htail := hsub_tail
      simp only [tailMod1, hmod6, ↓reduceIte, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at htail
      obtain ⟨ha3, hc3, hb2, hd2, ha1, hb1, hd1⟩ := htail
      have ha3' := hmem _ ha3; have hc3' := hmem _ hc3
      have hb2' := hmem _ hb2; have hd2' := hmem _ hd2
      have ha1' := hmem _ ha1; have hb1' := hmem _ hb1; have hd1' := hmem _ hd1
      have hb3' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inr (by omega)) ha3' hc3' hb2'
      have hc_col1 : (2, ⟨1, by omega⟩) ∈ cl := by
        rcases Nat.eq_or_lt_of_le hk1 with hkeq1 | hkgt1
        · convert hc3' using 2; exact Fin.ext (by dsimp; omega)
        · have hblk0 : blockX m 1 ⊆ S := by
            refine Finset.Subset.trans ?_ hsub_chain
            intro x hx
            exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using hx⟩
          exact (blockX_inner (by omega) hblk0).2.2.1
      have hcol0 := col0Full_of_row2_col1 (by omega) hsub0 hc_col1
      have hright : if (k - 1) % 2 = 0 then
          (0, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl
        else
          (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (3, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl := by
        have hev : (k - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · convert ha3' using 2; exact Fin.ext (by dsimp; omega)
        · convert hb3' using 2; exact Fin.ext (by dsimp; omega)
        · convert hc3' using 2; exact Fin.ext (by dsimp; omega)
      have hall := altChainXY_prop (by omega) hcol0 hsub_chain hright
      have hcol_m4 : ColFull m S (m - 4) := hall (m - 4) (by omega)
      have hd3' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) (hcol_m4 3 (by omega)) hd2' hc3'
      have hc2' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) hb2' hd2' hc3'
      have hc1' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) hb1' hd1' hc2'
      have ha2' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) ha3' ha1' hb2'
      by_cases hj : j.val ≤ 3 * (k - 1)
      · exact hall j.val hj r j.isLt
      · have hj_cases : j.val = m - 3 ∨ j.val = m - 2 ∨ j.val = m - 1 := by omega
        rcases hj_cases with h | h | h
        · have hj_eq : j = ⟨m - 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
  rw [boxProd_percolationNumber_eq_rectGrid]
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
    (card_targetFourMod1 hm hmod)

/-- Tail vertices in the last two columns for `m % 3 = 0` (`m ≥ 6`). -/
def tailMod0 (m : ℕ) (hm : 6 ≤ m) : Finset (Fin 4 × Fin m) :=
  if m % 6 = 0 then
    {(1, ⟨m - 2, by omega⟩), (3, ⟨m - 2, by omega⟩),
     (0, ⟨m - 1, by omega⟩), (2, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)}
  else
    {(0, ⟨m - 2, by omega⟩), (2, ⟨m - 2, by omega⟩),
     (0, ⟨m - 1, by omega⟩), (1, ⟨m - 1, by omega⟩), (3, ⟨m - 1, by omega⟩)}

private lemma card_tailMod0 {m : ℕ} (hm : 6 ≤ m) : (tailMod0 m hm).card = 5 := by
  dsimp only [tailMod0]
  split_ifs
  all_goals
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals
      first
      | (simp [Prod.ext_iff, Fin.ext_iff]; done)
      | (simp [Prod.ext_iff, Fin.ext_iff]; omega)

private lemma mem_tailMod0_cols {m : ℕ} (hm : 6 ≤ m) {v : Fin 4 × Fin m} (hv : v ∈ tailMod0 m hm) :
    m - 2 ≤ v.2.val := by
  dsimp only [tailMod0] at hv
  split_ifs at hv
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)

/-- Upper-bound construction for `m % 3 = 0` (`m ≥ 6`). -/
def targetFourMod0 (m : ℕ) : Finset (Fin 4 × Fin m) :=
  if hm : 6 ≤ m then
    col0Four m (by omega) ∪ altChainXY m 1 (m / 3 - 1) ∪ tailMod0 m hm
  else ∅

lemma card_targetFourMod0 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 3 = 0) :
    (targetFourMod0 m).card = 5 * (m + 1) / 3 + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
  simp only [targetFourMod0, hm, ↓reduceDIte]
  have hd2 := disjoint_col0Four_altChainXY_tail (numBlocks := m / 3 - 1) (tailStart := m - 2)
    (by omega) (by omega) (tailMod0 m hm) fun _ hv ↦ mem_tailMod0_cols hm hv
  rw [Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (disjoint_col0Four_altChainXY (by omega)),
    card_col0Four, card_altChainXY (by omega), card_tailMod0 hm]
  have hdiv : 5 * (m + 1) / 3 = 5 * k + 1 := by
    rw [hk, show 5 * (3 * k + 1) = 3 * (5 * k + 1) + 2 by omega, Nat.mul_add_div (by decide)]
  have hdiv2 : m / 3 - 1 = k - 1 := by omega
  omega

/-- If `4 ≤ m` and `m % 3 = 0`, then
`percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2`. -/
theorem grid4_claim17 {m : ℕ} (hm : 4 ≤ m) (hmod : m % 3 = 0) :
    percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤ 5 * (m + 1) / 3 + 2 := by
  have hm6 : 6 ≤ m := by omega
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hperc : IsPercolatingSet (rectGridGraph 4 m) 3 (targetFourMod0 m : Set (Fin 4 × Fin m)) := by
    rw [isPercolatingSet_iff]
    refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
    let S := targetFourMod0 m
    let cl := percolationClosure (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m))
    have hmem : ∀ v ∈ S, v ∈ cl := fun v hv ↦ subset_percolationClosure (rectGridGraph 4 m) 3 _ hv
    have hsub0 : col0Four m (by omega) ⊆ S := fun x hx ↦ by
      simp only [S, targetFourMod0, hm6, ↓reduceDIte, Finset.mem_union]
      exact Or.inl (Or.inl hx)
    have hsub_chain : altChainXY m 1 (k - 1) ⊆ S := fun x hx ↦ by
      have hk' : m / 3 - 1 = k - 1 := by omega
      simp only [S, targetFourMod0, hm6, ↓reduceDIte, Finset.mem_union, hk']
      exact Or.inl (Or.inr hx)
    have hsub_tail : tailMod0 m hm6 ⊆ S := fun x hx ↦ by
      simp only [S, targetFourMod0, hm6, ↓reduceDIte, Finset.mem_union]
      exact Or.inr hx
    have hblk0 : blockX m 1 ⊆ S := by
      refine Finset.Subset.trans ?_ hsub_chain
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using hx⟩
    obtain ⟨_, _, hc_col1, _⟩ := blockX_inner (by omega) hblk0
    have hcol0 := col0Full_of_row2_col1 (by omega) hsub0 hc_col1
    by_cases hmod6 : m % 6 = 0
    · have htail := hsub_tail
      simp only [tailMod0, hmod6, ↓reduceIte, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at htail
      obtain ⟨hb2, hd2, ha1, hc1, hd1⟩ := htail
      have hb2' := hmem _ hb2; have hd2' := hmem _ hd2
      have ha1' := hmem _ ha1; have hc1' := hmem _ hc1; have hd1' := hmem _ hd1
      have hc2' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inr (by omega)) hb2' hd2' hc1'
      have hright : if (k - 1) % 2 = 0 then
          (0, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl
        else
          (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (3, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl := by
        have hodd : ¬ (k - 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · convert hb2' using 2; exact Fin.ext (by dsimp; omega)
        · convert hc2' using 2; exact Fin.ext (by dsimp; omega)
        · convert hd2' using 2; exact Fin.ext (by dsimp; omega)
      have hall := altChainXY_prop (by omega) hcol0 hsub_chain hright
      have hcol_m3 : ColFull m S (m - 3) := hall (m - 3) (by omega)
      have ha2' := mem_closure_col4 0 1 (Or.inl rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) (hcol_m3 0 (by omega)) ha1' hb2'
      have hb1' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) ha1' hc1' hb2'
      by_cases hj : j.val ≤ 3 * (k - 1)
      · exact hall j.val hj r j.isLt
      · have hj_cases : j.val = m - 2 ∨ j.val = m - 1 := by omega
        rcases hj_cases with h | h
        · have hj_eq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
    · have htail := hsub_tail
      simp only [tailMod0, hmod6, ↓reduceIte, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at htail
      obtain ⟨ha2, hc2, ha1, hb1, hd1⟩ := htail
      have ha2' := hmem _ ha2; have hc2' := hmem _ hc2
      have ha1' := hmem _ ha1; have hb1' := hmem _ hb1; have hd1' := hmem _ hd1
      have hb2' := mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inr (by omega)) ha2' hc2' hb1'
      have hright : if (k - 1) % 2 = 0 then
          (0, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl
        else
          (1, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧ (2, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl ∧
          (3, ⟨1 + 3 * (k - 1), by omega⟩) ∈ cl := by
        have hev : (k - 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · convert ha2' using 2; exact Fin.ext (by dsimp; omega)
        · convert hb2' using 2; exact Fin.ext (by dsimp; omega)
        · convert hc2' using 2; exact Fin.ext (by dsimp; omega)
      have hall := altChainXY_prop (by omega) hcol0 hsub_chain hright
      have hcol_m3 : ColFull m S (m - 3) := hall (m - 3) (by omega)
      have hd2' := mem_closure_col4 3 2 (Or.inr rfl) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) (hcol_m3 3 (by omega)) hd1' hc2'
      have hc1' := mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by omega)
        (by omega) (Or.inl (by omega)) hb1' hd1' hc2'
      by_cases hj : j.val ≤ 3 * (k - 1)
      · exact hall j.val hj r j.isLt
      · have hj_cases : j.val = m - 2 ∨ j.val = m - 1 := by omega
        rcases hj_cases with h | h
        · have hj_eq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
        · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; fin_cases r <;> assumption
  rw [boxProd_percolationNumber_eq_rectGrid]
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
    (card_targetFourMod0 hm6 hmod)

end Grid4xmGeneralUpper

/-! ### 3. Theorem 3.6 and Theorem 2.3 -/

section Grid4xmMain

/-- For all `4 ≤ m`, the $3$-percolation number of `pathGraph 4 □ pathGraph m` is at most
`5 * (m + 1) / 3 + 1` when `m ∈ {5, 7, 11}`, and at most `5 * (m + 1) / 3 + 2` otherwise. -/
theorem grid4_upper_bound {m : ℕ} (hm : 4 ≤ m) :
    percolationNumber (pathGraph 4 □ pathGraph m) 3 ≤
      if m ∈ ({5, 7, 11} : Set ℕ) then 5 * (m + 1) / 3 + 1 else 5 * (m + 1) / 3 + 2 := by
  split_ifs with hmem
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [boxProd_percolationNumber_eq_rectGrid]
      have h := percolationNumber_le_of_isPercolatingSet
        isPercolatingSet_targetFour5
      rw [card_targetFour5] at h
      exact h
    · rw [boxProd_percolationNumber_eq_rectGrid]
      have h := percolationNumber_le_of_isPercolatingSet
        isPercolatingSet_targetFour7
      rw [card_targetFour7] at h
      exact h
    · rw [boxProd_percolationNumber_eq_rectGrid]
      have h := percolationNumber_le_of_isPercolatingSet
        isPercolatingSet_targetFour11
      rw [card_targetFour11] at h
      exact h
  · have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact grid4_claim17 hm h
    · exact grid4_claim16 hm h
    · exact grid4_claim15 (by omega) h

/-- For all `4 ≤ m`, the $3$-percolation number of `pathGraph 4 □ pathGraph m` equals
`5 * (m + 1) / 3 + Φ` for some `Φ ∈ {1, 2}`, with `Φ = 1` whenever `m ∈ {5, 7, 11}`. -/
theorem percolationNumber_three_pathBox_four {m : ℕ} (hm : 4 ≤ m) :
    ∃ Φ : ℕ, (Φ = 1 ∨ Φ = 2) ∧
      percolationNumber (pathGraph 4 □ pathGraph m) 3 = 5 * (m + 1) / 3 + Φ ∧
      (m ∈ ({5, 7, 11} : Set ℕ) → Φ = 1) := by
  have hlo := grid4_lower_bound hm
  have hup := grid4_upper_bound hm
  by_cases hmem : m ∈ ({5, 7, 11} : Set ℕ)
  · simp only [hmem, ↓reduceIte] at hup
    refine ⟨1, Or.inl rfl, by omega, fun _ ↦ rfl⟩
  · simp only [hmem, ↓reduceIte] at hup
    by_cases heq1 : percolationNumber (pathGraph 4 □ pathGraph m) 3 = 5 * (m + 1) / 3 + 1
    · exact ⟨1, Or.inl rfl, heq1, fun h ↦ (hmem h).elim⟩
    · exact ⟨2, Or.inr rfl, by omega, fun h ↦ (hmem h).elim⟩

end Grid4xmMain

end Papers.arxiv_2307_14033
