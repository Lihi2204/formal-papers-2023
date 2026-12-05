module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "A solution to the
   7-prince's tour problem", arXiv:2307.16868 (v1), https://arxiv.org/abs/2307.16868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16868.EvenStripFactor
public import Papers.arxiv_2307_16868.SmallBoards

/-!
# Asymptotic $k$-Prince Tours and the General Open Problem

Frobenius/Sylvester decomposition for $n \ge (k - 1)(3k - 2)$, vertical stacking and $4$-cycle
merging of $(2k - 1) \times 2n$ and $2k \times 2n$ horizontal strip cycle factors into a spanning
cycle factor on `squareBoard (2 * n)`, Mella's asymptotic $k$-prince tour theorem (with the
generalized $k$-knight monotonicity remark), and formalization of the general open problem with
its necessity bounds and verified regimes. Proved under standard Lean axioms.

## Main declarations

- **Decomposition & full-board cycle factor**: `three_mul_le_two_mul_and_three_le_of_le`,
  `exists_nat_add_mul_eq_of_ge`, `exists_fullBoardCycleFactor`.
- **Main asymptotic theorems**: `existsClosedTourSeq_princeGraph_of_genKnightGraph`,
  `existsClosedTourSeq_princeGraph_asymptotic`, `existsOpenTourSeq_princeGraph_asymptotic`,
  `isHamiltonian_princeGraph_asymptotic`.
- **Open problem**: `princesTourOpenProblem`, `princesTourOpenProblem_iff_isHamiltonian`,
  `odd_and_le_two_mul_sub_one_of_existsClosedTourSeq`, `existsClosedTourSeq_princeGraph_one_all`,
  `princesTourOpenProblem_small_boards`, `princesTourOpenProblem_large_boards`.

## Source correspondence (`main.tex`, `arXiv:2307.16868v1`)

- Generalized $k$-knight reduction (`main.tex:114`), unnumbered asymptotic $k$-prince tour theorem
  (`main.tex:115-117`), and Open Problem `OP` (`main.tex:119-121`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16868

open Combinatorics.Chessboard

/-! ### Frobenius/Sylvester decomposition and strip-bound inequalities -/

section FrobeniusBounds

private lemma mul_two_mul_sub_one_le_mul_three_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) * (2 * k - 1) ≤ (k - 1) * (3 * k - 2) :=
  Nat.mul_le_mul_left (k - 1) (by omega)

/-- For `3 ≤ k` and `(k - 1) * (3 * k - 2) ≤ n`, we have `3 * k ≤ 2 * n` and `3 ≤ n`. -/
theorem three_mul_le_two_mul_and_three_le_of_le {n k : ℕ} (hk : 3 ≤ k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) : 3 * k ≤ 2 * n ∧ 3 ≤ n := by
  have hk2 : 2 ≤ k - 1 := by omega
  have h1 : 2 * (3 * k - 2) ≤ (k - 1) * (3 * k - 2) := Nat.mul_le_mul_right _ hk2
  have h2 : 14 ≤ 2 * (3 * k - 2) := by omega
  omega

/-- Frobenius/Sylvester decomposition for `2 * k - 1` and `k`: every `n ≥ (k - 1) * (2 * k - 1)`
with `1 ≤ k` satisfies `n = a * (2 * k - 1) + b * k` for some `a b : ℕ`. -/
theorem exists_nat_add_mul_eq_of_ge {n k : ℕ} (hk : 1 ≤ k)
    (hle : (k - 1) * (2 * k - 1) ≤ n) :
    ∃ a b : ℕ, n = a * (2 * k - 1) + b * k := by
  by_cases hr : n % k = 0
  · refine ⟨0, n / k, ?_⟩
    have hdm := Nat.div_add_mod n k; rw [hr, add_zero, mul_comm] at hdm; omega
  · have hr_pos : 0 < n % k := Nat.pos_of_ne_zero hr
    have hr_lt : n % k < k := Nat.mod_lt n (by omega)
    let a := k - n % k
    have ha_pos : 1 ≤ a := by omega
    have ha_mul : a * (2 * k - 1) ≤ n :=
      (Nat.mul_le_mul_right (2 * k - 1) (by omega : a ≤ k - 1)).trans hle
    have hk_le : k ≤ 2 * a * k := Nat.le_mul_of_pos_left k (by omega)
    have ha_le2 : a ≤ a * (2 * k) := Nat.le_mul_of_pos_right a (by omega)
    have hmul_eq : 2 * a * k = a * (2 * k) := by ring
    have h1 : (2 * a - 1) * k + n % k = a * (2 * k - 1) := by
      rw [Nat.mul_sub_right_distrib (2 * a) 1 k, one_mul,
        Nat.mul_sub_left_distrib a (2 * k) 1, mul_one, hmul_eq]
      omega
    have hdm : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
    have h2a_le : 2 * a - 1 ≤ n / k :=
      Nat.le_of_mul_le_mul_right (by omega : (2 * a - 1) * k ≤ (n / k) * k) (by omega)
    refine ⟨a, n / k - (2 * a - 1), ?_⟩
    rw [Nat.mul_sub_right_distrib (n / k) (2 * a - 1) k]
    have h3 : (2 * a - 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k h2a_le
    omega

end FrobeniusBounds

/-! ### Full-board spanning cycle factor by vertical strip stacking -/

section FullBoardCycleFactor

private def stripRow0 (a k idx : ℕ) : ℕ :=
  if idx < 2 * a then idx * (2 * k - 1)
  else (2 * a) * (2 * k - 1) + (idx - 2 * a) * (2 * k)

private lemma stripRow0_lt {a k idx : ℕ} (h : idx < 2 * a) :
    stripRow0 a k idx = idx * (2 * k - 1) := by
  dsimp only [stripRow0]; simp only [h, ↓reduceIte]

private lemma stripRow0_ge {a k idx : ℕ} (h : 2 * a ≤ idx) :
    stripRow0 a k idx = (2 * a) * (2 * k - 1) + (idx - 2 * a) * (2 * k) := by
  dsimp only [stripRow0]; simp only [show ¬ idx < 2 * a by omega, ↓reduceIte]

private lemma stripRow0_succ_of_lt {a k idx : ℕ} (h : idx < 2 * a) :
    stripRow0 a k (idx + 1) = stripRow0 a k idx + (2 * k - 1) := by
  rw [stripRow0_lt h]
  by_cases h1 : idx + 1 < 2 * a
  · rw [stripRow0_lt h1, Nat.add_mul, one_mul]
  · have heq : idx + 1 = 2 * a := by omega
    rw [heq, stripRow0_ge le_rfl, Nat.sub_self, zero_mul, add_zero, ← heq, Nat.add_mul, one_mul]

private lemma stripRow0_succ_of_ge {a k idx : ℕ} (h : 2 * a ≤ idx) :
    stripRow0 a k (idx + 1) = stripRow0 a k idx + 2 * k := by
  rw [stripRow0_ge h, stripRow0_ge (by omega : 2 * a ≤ idx + 1),
    show idx + 1 - 2 * a = (idx - 2 * a) + 1 by omega, Nat.add_mul, one_mul, add_assoc]

private lemma stripRow0_le_of_le {a k : ℕ} :
    ∀ {i j : ℕ}, i ≤ j → stripRow0 a k i ≤ stripRow0 a k j := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i j _
    by_cases hj : j < 2 * a
    · rw [stripRow0_succ_of_lt hj]; omega
    · rw [stripRow0_succ_of_ge (by omega)]; omega

/-- Existence of a spanning cycle factor on `squareBoard (2 * n)` in `princeGraph k` for all
odd `k ≥ 3` and `n ≥ (k - 1) * (3 * k - 2)`. -/
theorem exists_fullBoardCycleFactor {n k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) :
    ∃ τ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn Finset.univ τ := by
  classical
  have ⟨hkn, hn3⟩ := three_mul_le_two_mul_and_three_le_of_le hk3 hle
  have hle_frob : (k - 1) * (2 * k - 1) ≤ n :=
    (mul_two_mul_sub_one_le_mul_three_mul_sub_two (by omega)).trans hle
  obtain ⟨a, b, hab⟩ := exists_nat_add_mul_eq_of_ge (by omega) hle_frob
  have h2n : 2 * n = (2 * a) * (2 * k - 1) + b * (2 * k) := by rw [hab]; ring
  let m := 2 * a + b
  have hm : 1 ≤ m := by
    by_contra hm0
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    omega
  have hrow_end : stripRow0 a k m = 2 * n := by
    rw [stripRow0_ge (by omega : 2 * a ≤ m), show m - 2 * a = b by omega, ← h2n]
  have hrow_odd : ∀ idx, idx < 2 * a → idx < m →
      stripRow0 a k idx + (2 * k - 1) ≤ 2 * n := fun idx hodd _ ↦ by
    rw [← stripRow0_succ_of_lt hodd, ← hrow_end]
    exact stripRow0_le_of_le (by omega)
  have hrow_even : ∀ idx, 2 * a ≤ idx → idx < m →
      stripRow0 a k idx + 2 * k ≤ 2 * n := fun idx heven hlt ↦ by
    rw [← stripRow0_succ_of_ge heven, ← hrow_end]
    exact stripRow0_le_of_le (by omega)
  let G := princeGraph k (squareBoard (2 * n))
  let S : ℕ → Finset (squareBoard (2 * n)) := fun idx ↦
    if idx < 2 * a then oddStripSet n k (stripRow0 a k idx)
    else evenStripSet n k (stripRow0 a k idx)
  have hstrip_ex : ∀ idx : ℕ, ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      ∀ (hm_idx : idx < m), G.IsCycleFactorOn (S idx) σ ∧
        (∀ hodd : idx < 2 * a, let r0 := stripRow0 a k idx;
          have hrb := hrow_odd idx hodd hm_idx
          SimpleGraph.HasCycleEdge σ (boardPt (2 * n) (r0 + k - 1) 5 (by omega) (by omega))
            (boardPt (2 * n) r0 4 (by omega) (by omega)) ∧
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + 2 * k - 2) 5 (by omega) (by omega))
            (boardPt (2 * n) (r0 + k - 1) 4 (by omega) (by omega)) ∧
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + 2 * k - 2) 3 (by omega) (by omega))
            (boardPt (2 * n) (r0 + k - 1) 2 (by omega) (by omega))) ∧
        (∀ heven : 2 * a ≤ idx, let r0 := stripRow0 a k idx;
          have hrb := hrow_even idx heven hm_idx
          SimpleGraph.HasCycleEdge σ (boardPt (2 * n) r0 2 (by omega) (by omega))
            (boardPt (2 * n) r0 (k + 2) (by omega) (by omega)) ∧
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + 2 * k - 1) (k + 1) (by omega) (by omega))
            (boardPt (2 * n) (r0 + 2 * k - 1) (2 * k + 1) (by omega) (by omega))) := by
    intro idx
    by_cases hm_idx : idx < m
    · by_cases hodd : idx < 2 * a
      · obtain ⟨σ, hcf, he1, he2, he3⟩ :=
          exists_oddStripFactor hk3 hk_odd hn3 (hrow_odd idx hodd hm_idx)
        refine ⟨σ, fun _ ↦ ⟨?_, fun _ ↦ ⟨he1, he2, he3⟩, fun h' ↦ absurd h' (by omega)⟩⟩
        simpa [S, hodd, G] using hcf
      · obtain ⟨σ, hcf, he1, he2⟩ :=
          exists_evenStripFactor hk3 hk_odd hkn (hrow_even idx (by omega) hm_idx)
        refine ⟨σ, fun _ ↦ ⟨?_, fun h' ↦ absurd h' hodd, fun _ ↦ ⟨he1, he2⟩⟩⟩
        simpa [S, hodd, G] using hcf
    · exact ⟨1, fun h' ↦ absurd h' hm_idx⟩
  choose σ hσ using hstrip_ex
  let dflt : squareBoard (2 * n) := boardPt (2 * n) 0 0 (by omega) (by omega)
  let uL : ℕ → squareBoard (2 * n) := fun idx ↦
    if h : idx + 1 < m then let r0 := stripRow0 a k idx;
      if h1 : idx + 1 < 2 * a then boardPt (2 * n) (r0 + 2 * k - 2) 5
        (by have := hrow_odd idx (by omega) (by omega); omega) (by omega)
      else if h2 : idx + 1 = 2 * a then boardPt (2 * n) (r0 + 2 * k - 2) 3
        (by have := hrow_odd idx (by omega) (by omega); omega) (by omega)
      else boardPt (2 * n) (r0 + 2 * k - 1) (k + 1)
        (by have := hrow_even idx (by omega) (by omega); omega) (by omega)
    else dflt
  let vL : ℕ → squareBoard (2 * n) := fun idx ↦
    if h : idx + 1 < m then let r0 := stripRow0 a k idx;
      if h1 : idx + 1 < 2 * a then boardPt (2 * n) (r0 + k - 1) 4
        (by have := hrow_odd idx (by omega) (by omega); omega) (by omega)
      else if h2 : idx + 1 = 2 * a then boardPt (2 * n) (r0 + k - 1) 2
        (by have := hrow_odd idx (by omega) (by omega); omega) (by omega)
      else boardPt (2 * n) (r0 + 2 * k - 1) (2 * k + 1)
        (by have := hrow_even idx (by omega) (by omega); omega) (by omega)
    else dflt
  let uR : ℕ → squareBoard (2 * n) := fun idx ↦
    if h : idx + 1 < m then let r1 := stripRow0 a k (idx + 1);
      if h1 : idx + 1 < 2 * a then boardPt (2 * n) (r1 + k - 1) 5
        (by have := hrow_odd (idx + 1) h1 h; omega) (by omega)
      else if h2 : idx + 1 = 2 * a then boardPt (2 * n) r1 (k + 2)
        (by have := hrow_even (idx + 1) (by omega) h; omega) (by omega)
      else boardPt (2 * n) r1 2 (by have := hrow_even (idx + 1) (by omega) h; omega) (by omega)
    else dflt
  let vR : ℕ → squareBoard (2 * n) := fun idx ↦
    if h : idx + 1 < m then let r1 := stripRow0 a k (idx + 1);
      if h1 : idx + 1 < 2 * a then
        boardPt (2 * n) r1 4 (by have := hrow_odd (idx + 1) h1 h; omega) (by omega)
      else if h2 : idx + 1 = 2 * a then
        boardPt (2 * n) r1 2 (by have := hrow_even (idx + 1) (by omega) h; omega) (by omega)
      else boardPt (2 * n) r1 (k + 2)
        (by have := hrow_even (idx + 1) (by omega) h; omega) (by omega)
    else dflt
  have hdisj_lt : ∀ i j, i < j → Disjoint (S i) (S j) := fun i j hij ↦ by
    have hle_row : stripRow0 a k (i + 1) ≤ stripRow0 a k j := stripRow0_le_of_le hij
    by_cases hj : j < 2 * a
    · have hi : i < 2 * a := by omega
      simp only [S, hi, hj, ↓reduceIte]
      rw [stripRow0_succ_of_lt hi] at hle_row; exact oddStripSet_disjoint_of_le (Or.inl hle_row)
    · by_cases hi : i < 2 * a
      · simp only [S, hi, hj, ↓reduceIte]
        rw [stripRow0_succ_of_lt hi] at hle_row
        exact oddStripSet_disjoint_evenStripSet_of_le (Or.inl hle_row)
      · simp only [S, hi, hj, ↓reduceIte]
        rw [stripRow0_succ_of_ge (by omega)] at hle_row
        exact evenStripSet_disjoint_of_le (Or.inl hle_row)
  obtain ⟨τ, hτ, _⟩ := exists_isCycleFactorOn_biUnion_chain m hm S σ uL vL uR vR
    (fun i hi ↦ (hσ i hi).1)
    (fun i j _ _ hne ↦ by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hdisj_lt i j hij
      · exact (hdisj_lt j i hji).symm)
    (fun i hi ↦ by
      simp only [uL, hi, ↓reduceDIte]
      split_ifs with h1 h2
      · simp only [S, show i < 2 * a by omega, ↓reduceIte, boardPt_mem_oddStripSet_iff]; omega
      · simp only [S, show i < 2 * a by omega, ↓reduceIte, boardPt_mem_oddStripSet_iff]; omega
      · simp only [S, show ¬ i < 2 * a by omega, ↓reduceIte, boardPt_mem_evenStripSet_iff]; omega)
    (fun i hi ↦ by
      simp only [uL, vL, hi, ↓reduceDIte]
      split_ifs with h1 h2
      · exact hasCycleEdge_boardPt_of_eq ((hσ i (by omega)).2.1 (by omega)).2.1 rfl rfl rfl rfl
      · exact hasCycleEdge_boardPt_of_eq ((hσ i (by omega)).2.1 (by omega)).2.2 rfl rfl rfl rfl
      · exact hasCycleEdge_boardPt_of_eq ((hσ i (by omega)).2.2 (by omega)).2 rfl rfl rfl rfl)
    (fun i hi ↦ by
      simp only [uR, hi, ↓reduceDIte]
      split_ifs with h1 h2 <;>
        simp only [S, h1, ↓reduceIte, boardPt_mem_oddStripSet_iff,
          boardPt_mem_evenStripSet_iff] <;> omega)
    (fun i hi ↦ by
      simp only [uR, vR, hi, ↓reduceDIte]
      split_ifs with h1 h2
      · exact hasCycleEdge_boardPt_of_eq ((hσ (i + 1) hi).2.1 h1).1 rfl rfl rfl rfl
      · exact hasCycleEdge_boardPt_of_eq ((hσ (i + 1) hi).2.2 (by omega)).1.symm rfl rfl rfl rfl
      · exact hasCycleEdge_boardPt_of_eq ((hσ (i + 1) hi).2.2 (by omega)).1 rfl rfl rfl rfl)
    (fun i hi ↦ by
      simp only [uL, uR, hi, ↓reduceDIte, G]
      split_ifs with h1 h2
      · have := stripRow0_succ_of_lt (a := a) (k := k) (by omega : i < 2 * a)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega
      · have := stripRow0_succ_of_lt (a := a) (k := k) (by omega : i < 2 * a)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega
      · have := stripRow0_succ_of_ge (a := a) (k := k) (by omega : 2 * a ≤ i)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun i hi ↦ by
      simp only [vL, vR, hi, ↓reduceDIte, G]
      split_ifs with h1 h2
      · have := stripRow0_succ_of_lt (a := a) (k := k) (by omega : i < 2 * a)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega
      · have := stripRow0_succ_of_lt (a := a) (k := k) (by omega : i < 2 * a)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega
      · have := stripRow0_succ_of_ge (a := a) (k := k) (by omega : 2 * a ≤ i)
        apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun i hi heq ↦ by
      simp only [uR, vR, uL, vL, show i + 1 < m by omega, show i + 1 + 1 < m by omega,
        ↓reduceDIte] at heq
      split_ifs at heq with h1 h2 h3 h4 <;> first | omega | exact sym2_boardPt_ne (by omega) heq)
  have hcover : (Finset.range m).biUnion S = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
    have huB := mem_squareBoard_iff.mp u.2
    let r := (u.1.1 - 1).toNat
    by_cases hsplit : r < (2 * a) * (2 * k - 1)
    · have hpos : 0 < 2 * k - 1 := by omega
      let idx := r / (2 * k - 1)
      have hidx_lt : idx < 2 * a := by
        rw [Nat.div_lt_iff_lt_mul hpos]; simpa [Nat.mul_comm] using hsplit
      have hdm : idx * (2 * k - 1) + r % (2 * k - 1) = r := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod r (2 * k - 1)
      have hmod : r % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt r hpos
      refine ⟨idx, by omega, ?_⟩
      simp only [S, hidx_lt, ↓reduceIte, mem_oddStripSet_iff, stripRow0_lt hidx_lt]; omega
    · let r' := r - (2 * a) * (2 * k - 1)
      have hpos : 0 < 2 * k := by omega
      let t := r' / (2 * k)
      have ht_lt : t < b := by
        rw [Nat.div_lt_iff_lt_mul hpos]; simpa [Nat.mul_comm] using (by omega : r' < b * (2 * k))
      have hdm : t * (2 * k) + r' % (2 * k) = r' := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod r' (2 * k)
      have hmod : r' % (2 * k) < 2 * k := Nat.mod_lt r' hpos
      let idx := 2 * a + t
      have hge : 2 * a ≤ idx := Nat.le_add_right (2 * a) t
      have hnot : ¬ idx < 2 * a := Nat.not_lt.mpr hge
      refine ⟨idx, Nat.add_lt_add_left ht_lt (2 * a), ?_⟩
      change u ∈ (if idx < 2 * a then oddStripSet n k (stripRow0 a k idx)
        else evenStripSet n k (stripRow0 a k idx))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mem_evenStripSet_iff, stripRow0_ge hge,
        show idx - 2 * a = t by omega]
      have hr_eq : (2 * a) * (2 * k - 1) + r' = r := by dsimp only [r']; omega
      omega
  rw [hcover] at hτ
  exact ⟨τ, hτ⟩

end FullBoardCycleFactor

/-! ### Mella's asymptotic $k$-prince tour theorem and generalized $k$-knight remark -/

section MainTheorem

/-- Any closed tour of the generalized $k$-knight ($k \ge 1$) on a finite board $B$ yields a
closed $k$-prince tour on $B$. -/
theorem existsClosedTourSeq_princeGraph_of_genKnightGraph {k : ℕ} (hk : 1 ≤ k)
    {B : Set (ℤ × ℤ)} [Fintype B] :
    ExistsClosedTourSeq (genKnightGraph k B) → ExistsClosedTourSeq (princeGraph k B) :=
  ExistsClosedTourSeq.mono (genKnightGraph_le_princeGraph hk B)

/-- Mella's asymptotic theorem: for every `n ≥ 1` and odd `k` satisfying
`(k - 1) * (3 * k - 2) ≤ n`, there exists a closed `k`-prince tour on `squareBoard (2 * n)`. -/
theorem existsClosedTourSeq_princeGraph_asymptotic {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) :
    ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n))) := by
  rcases hk with ⟨m, rfl⟩
  rcases m with _ | m
  · exact existsClosedTourSeq_onePrince_two_mul hn
  · obtain ⟨τ, hτ⟩ := exists_fullBoardCycleFactor (by omega) ⟨m + 1, rfl⟩ hle
    exact existsClosedTourSeq_of_isCycleFactorOn hτ

/-- Open-tour corollary of Mella's asymptotic theorem for `n ≥ 1`, odd `k`, and
`(k - 1) * (3 * k - 2) ≤ n`. -/
theorem existsOpenTourSeq_princeGraph_asymptotic {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) :
    ExistsOpenTourSeq (princeGraph k (squareBoard (2 * n))) :=
  existsOpenTourSeq_of_existsClosedTourSeq (existsClosedTourSeq_princeGraph_asymptotic hn hk hle)

/-- Hamiltonicity formulation of Mella's asymptotic theorem: `princeGraph k (squareBoard (2 * n))`
is Hamiltonian for every `n ≥ 1` and odd `k` with `(k - 1) * (3 * k - 2) ≤ n`. -/
theorem isHamiltonian_princeGraph_asymptotic {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) :
    (princeGraph k (squareBoard (2 * n))).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (squareBoard (2 * n)) := by
    rw [card_squareBoard, sq]; nlinarith
  exact (existsClosedTourSeq_iff_isHamiltonian hcard).mp
    (existsClosedTourSeq_princeGraph_asymptotic hn hk hle)

end MainTheorem

/-! ### The general open problem and verified regimes -/

section OpenProblem

/-- The general $k$-prince tour open problem: does `princeGraph k (squareBoard (2 * n))` admit a
closed tour sequence for every `n ≥ 1` and every odd `k ≤ 2 * n - 1`? -/
def princesTourOpenProblem : Prop :=
  ∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
    ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n)))

/-- Definitional unfolding of `princesTourOpenProblem`. -/
theorem princesTourOpenProblem_def :
    princesTourOpenProblem =
      (∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
        ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n)))) := by
  rfl

/-- Logical equivalence unfolding `princesTourOpenProblem`. -/
theorem princesTourOpenProblem_iff :
    princesTourOpenProblem ↔
      ∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
        ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n))) := by
  rfl

/-- Equivalence of `princesTourOpenProblem` with `SimpleGraph.IsHamiltonian`. -/
theorem princesTourOpenProblem_iff_isHamiltonian :
    princesTourOpenProblem ↔
      ∀ n k : ℕ, 1 ≤ n → Odd k → k ≤ 2 * n - 1 →
        (princeGraph k (squareBoard (2 * n))).IsHamiltonian := by
  rw [princesTourOpenProblem_def]
  constructor <;> intro h n k hn hk hkle
  · have hcard : 3 ≤ Fintype.card (squareBoard (2 * n)) := by
      rw [card_squareBoard, sq]; nlinarith
    exact (existsClosedTourSeq_iff_isHamiltonian hcard).mp (h n k hn hk hkle)
  · have hcard : 3 ≤ Fintype.card (squareBoard (2 * n)) := by
      rw [card_squareBoard, sq]; nlinarith
    exact (existsClosedTourSeq_iff_isHamiltonian hcard).mpr (h n k hn hk hkle)

/-- Necessity of the hypotheses in `princesTourOpenProblem`: any closed `k`-prince tour on
`squareBoard (2 * n)` with `1 ≤ n` forces `Odd k` and `k ≤ 2 * n - 1`. -/
theorem odd_and_le_two_mul_sub_one_of_existsClosedTourSeq {n k : ℕ} (hn : 1 ≤ n)
    (h : ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n)))) :
    Odd k ∧ k ≤ 2 * n - 1 := by
  have hk_odd : Odd k := by
    by_contra hnot
    exact not_existsClosedTourSeq_princeGraph_squareBoard_of_even
      (Nat.not_odd_iff_even.mp hnot) (by omega) h
  refine ⟨hk_odd, ?_⟩
  by_contra hgt
  have hlarge : 2 * ((2 * n) / 2) < k := by
    obtain ⟨m, rfl⟩ := hk_odd
    omega
  exact not_existsClosedTourSeq_princeGraph_of_large (by omega) hlarge h

/-- Unconditional confirmation of the `k = 1` case of `princesTourOpenProblem` for all
`n ≥ 1`. -/
theorem existsClosedTourSeq_princeGraph_one_all {n : ℕ} (hn : 1 ≤ n) :
    ExistsClosedTourSeq (princeGraph 1 (squareBoard (2 * n))) :=
  existsClosedTourSeq_onePrince_two_mul hn

/-- Confirmation of `princesTourOpenProblem` on all small boards `1 ≤ n ≤ 4`. -/
theorem princesTourOpenProblem_small_boards {n k : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hk : Odd k)
    (hkle : k ≤ 2 * n - 1) :
    ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n))) :=
  existsClosedTourSeq_princeGraph_small_two_mul ⟨hn1, hn4⟩ hk hkle

/-- Confirmation of `princesTourOpenProblem` in the asymptotic regime
`(k - 1) * (3 * k - 2) ≤ n`, showing both `k ≤ 2 * n - 1` and tour existence. -/
theorem princesTourOpenProblem_large_boards {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (hle : (k - 1) * (3 * k - 2) ≤ n) :
    k ≤ 2 * n - 1 ∧ ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n))) := by
  refine ⟨?_, existsClosedTourSeq_princeGraph_asymptotic hn hk hle⟩
  rcases hk with ⟨m, rfl⟩
  rcases m with _ | m
  · omega
  · have ⟨hkn, _⟩ := three_mul_le_two_mul_and_three_le_of_le (by omega) hle
    omega

end OpenProblem

end Papers.arxiv_2307_16868
