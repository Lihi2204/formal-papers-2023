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


public import Papers.arxiv_2307_16868.OddStripFactor

/-!
# Even-Height Strip Cycle Factors for $k$-Prince Tours

Constructive cycle factors for `(2 * k) × (2 * n)` horizontal strips (`exists_evenStripFactor`)
in `princeGraph k (squareBoard (2 * n))` for odd `k ≥ 3` and `3 * k ≤ 2 * n`, built from `k^2`
spliced ladder cycles and preserving the top and bottom edges needed for vertical strip stacking.
Proved under standard Lean axioms.

## Main declarations

- **Even-height strip factor**: `exists_evenStripFactor` (spanning cycle factor on
  `evenStripSet n k r0` with preserved top splicing edge `(r0, 2) -- (r0, k + 2)` and bottom
  splicing edge `(r0 + 2 * k - 1, k + 1) -- (r0 + 2 * k - 1, 2 * k + 1)`).

## Source correspondence (`main.tex`, `arXiv:2307.16868v1`)

- Constructive even-height horizontal strip building blocks used in the proof of the unnumbered
  asymptotic $k$-prince tour theorem (`main.tex:115-117`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16868

open Combinatorics.Chessboard

/-! ### Horizontal `(2 * k) × (2 * n)` strip cycle factor -/

section EvenStripFactor

private def evenColCount (n k j : ℕ) : ℕ :=
  (2 * n - j + k - 1) / k

private lemma three_le_evenColCount {n k j : ℕ} (hk : 3 ≤ k) (hkn : 3 * k ≤ 2 * n)
    (hj : j < k) : 3 ≤ evenColCount n k j := by
  rw [evenColCount, Nat.le_div_iff_mul_le (by omega)]; omega

private lemma add_mul_lt_of_lt_evenColCount {n k j q : ℕ} (hk : 3 ≤ k)
    (hj : j < k) (hq : q < evenColCount n k j) : j + q * k < 2 * n := by
  have h1 : (q + 1) * k ≤ 2 * n - j + k - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hq
  rw [Nat.add_mul, one_mul] at h1; omega

private lemma div_lt_evenColCount {n k c : ℕ} (hk : 3 ≤ k) (hc : c < 2 * n) :
    c / k < evenColCount n k (c % k) := by
  rw [evenColCount, Nat.lt_div_iff_mul_lt (by omega)]
  have hdm := Nat.div_add_mod c k
  have hm := Nat.mod_lt c (by omega : 0 < k)
  rw [Nat.mul_comm] at hdm; omega

private def evenLadderPt (n k r0 i j idx : ℕ) : ℕ × ℕ :=
  let M := evenColCount n k j
  if idx < M then (r0 + i, j + idx * k)
  else (r0 + i + k, j + (2 * M - 1 - idx) * k)

private lemma evenLadderPt_lt {n k r0 i j idx : ℕ} (h : idx < evenColCount n k j) :
    evenLadderPt n k r0 i j idx = (r0 + i, j + idx * k) := by
  dsimp only [evenLadderPt]; simp only [h, ↓reduceIte]

private lemma evenLadderPt_ge {n k r0 i j idx : ℕ} (h : evenColCount n k j ≤ idx) :
    evenLadderPt n k r0 i j idx =
      (r0 + i + k, j + (2 * evenColCount n k j - 1 - idx) * k) := by
  dsimp only [evenLadderPt]; simp only [show ¬ idx < evenColCount n k j by omega, ↓reduceIte]

private def evenLadderCoords (n k r0 i j : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun idx : Fin (2 * evenColCount n k j) ↦ evenLadderPt n k r0 i j idx.val

private lemma evenLadderPt_bounds {n k r0 i j idx : ℕ} (hk : 3 ≤ k)
    (hj : j < k) (hidx : idx < 2 * evenColCount n k j) :
    ((evenLadderPt n k r0 i j idx).1 = r0 + i ∨
        (evenLadderPt n k r0 i j idx).1 = r0 + i + k) ∧
      (evenLadderPt n k r0 i j idx).2 < 2 * n ∧
      (evenLadderPt n k r0 i j idx).2 % k = j := by
  by_cases hlt : idx < evenColCount n k j
  · rw [evenLadderPt_lt hlt]
    refine ⟨Or.inl rfl, add_mul_lt_of_lt_evenColCount hk hj hlt, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · rw [evenLadderPt_ge (by omega)]
    refine ⟨Or.inr rfl, add_mul_lt_of_lt_evenColCount hk hj (by omega), ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private lemma evenLadderPt_injOn {n k r0 i j idx1 idx2 : ℕ} (hk : 3 ≤ k)
    (h1 : idx1 < 2 * evenColCount n k j) (h2 : idx2 < 2 * evenColCount n k j)
    (heq : evenLadderPt n k r0 i j idx1 = evenLadderPt n k r0 i j idx2) :
    idx1 = idx2 := by
  dsimp only [evenLadderPt] at heq
  split_ifs at heq <;> simp only [Prod.ext_iff] at heq
  · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega)
  · exfalso; omega
  · exfalso; omega
  · have hmul : (2 * evenColCount n k j - 1 - idx1) * k =
        (2 * evenColCount n k j - 1 - idx2) * k := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul; omega

private lemma evenLadderCoords_nodup {n k r0 i j : ℕ} (hk : 3 ≤ k) :
    (evenLadderCoords n k r0 i j).Nodup :=
  List.nodup_ofFn.mpr fun a b heq ↦ Fin.ext (evenLadderPt_injOn hk a.isLt b.isLt heq)

private lemma evenLadderCoords_mem_iff {n k r0 i j r c : ℕ} (hk : 3 ≤ k)
    (hj : j < k) :
    (r, c) ∈ evenLadderCoords n k r0 i j ↔
      (r = r0 + i ∨ r = r0 + i + k) ∧ c < 2 * n ∧ c % k = j := by
  rw [evenLadderCoords, List.mem_ofFn]
  constructor
  · rintro ⟨⟨idx, hidx⟩, h⟩
    have hb := evenLadderPt_bounds (r0 := r0) (i := i) hk hj hidx
    rwa [h] at hb
  · rintro ⟨hr, hc, hmod⟩
    have hq : c / k < evenColCount n k j := by rw [← hmod]; exact div_lt_evenColCount hk hc
    have hpos : 0 < evenColCount n k j := Nat.zero_lt_of_lt hq
    have hc_eq : j + (c / k) * k = c := by
      have hdm := Nat.div_add_mod c k; rw [hmod, mul_comm] at hdm; omega
    rcases hr with rfl | rfl
    · refine ⟨⟨c / k, by omega⟩, ?_⟩
      dsimp only; rw [evenLadderPt_lt hq, hc_eq]
    · have hlt : 2 * evenColCount n k j - 1 - c / k < 2 * evenColCount n k j := by
        rw [Nat.sub_sub]; exact Nat.sub_lt (by linarith) (Nat.add_pos_left zero_lt_one _)
      have hle : evenColCount n k j ≤ 2 * evenColCount n k j - 1 - c / k := by
        rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by linarith)
      have hsub_eq : 2 * evenColCount n k j - 1 - (2 * evenColCount n k j - 1 - c / k) = c / k :=
        Nat.sub_sub_self (Nat.le_sub_one_of_lt (by linarith))
      refine ⟨⟨2 * evenColCount n k j - 1 - c / k, hlt⟩, ?_⟩
      dsimp only
      rw [evenLadderPt_ge hle, hsub_eq, hc_eq]

private lemma evenLadderPt_adj {n k r0 i j idx : ℕ} (hk : 3 ≤ k) (hkn : 3 * k ≤ 2 * n)
    (hj : j < k) (hidx : idx < 2 * evenColCount n k j) :
    let M := evenColCount n k j
    let p := evenLadderPt n k r0 i j idx
    let q := evenLadderPt n k r0 i j ((idx + 1) % (2 * M))
    (p.1 ≠ q.1 ∨ p.2 ≠ q.2) ∧ |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = (k : ℤ) := by
  have hM : 3 ≤ evenColCount n k j := three_le_evenColCount hk hkn hj
  dsimp only
  by_cases h1 : idx + 1 < evenColCount n k j
  · rw [Nat.mod_eq_of_lt (by omega), evenLadderPt_lt (by omega), evenLadderPt_lt h1,
      pair_dist_iff, Nat.add_mul, one_mul]
    split_ifs <;> omega
  · by_cases h2 : idx + 1 = evenColCount n k j
    · rw [Nat.mod_eq_of_lt (by omega), evenLadderPt_lt (by omega), evenLadderPt_ge (by omega),
        show 2 * evenColCount n k j - 1 - (idx + 1) = idx by omega, pair_dist_iff]
      split_ifs <;> omega
    · by_cases h3 : idx + 1 < 2 * evenColCount n k j
      · rw [Nat.mod_eq_of_lt h3, evenLadderPt_ge (by omega), evenLadderPt_ge (by omega),
          show 2 * evenColCount n k j - 1 - idx =
            (2 * evenColCount n k j - 1 - (idx + 1)) + 1 by omega,
          pair_dist_iff, Nat.add_mul, one_mul]
        split_ifs <;> omega
      · have hlast : idx = 2 * evenColCount n k j - 1 := by omega
        have hwrap : (2 * evenColCount n k j - 1 + 1) % (2 * evenColCount n k j) = 0 := by
          rw [show 2 * evenColCount n k j - 1 + 1 = 2 * evenColCount n k j by omega, Nat.mod_self]
        rw [hlast, hwrap, evenLadderPt_ge (by omega), evenLadderPt_lt (by omega), pair_dist_iff]
        have hsub : 2 * evenColCount n k j - 1 - (2 * evenColCount n k j - 1) = 0 := by omega
        rw [hsub, zero_mul]
        split_ifs <;> omega

private def evenLadderSet (n k r0 i j : ℕ) : Finset (squareBoard (2 * n)) :=
  (evenStripSet n k r0).filter fun u ↦
    (u.1.1 = ((r0 + i : ℕ) : ℤ) + 1 ∨ u.1.1 = ((r0 + i + k : ℕ) : ℤ) + 1) ∧
      (u.1.2 - 1).toNat % k = j

private lemma mem_evenLadderSet_iff {n k r0 i j : ℕ} {u : squareBoard (2 * n)} :
    u ∈ evenLadderSet n k r0 i j ↔
      ((r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + 2 * k : ℕ) : ℤ)) ∧
        (u.1.1 = ((r0 + i : ℕ) : ℤ) + 1 ∨ u.1.1 = ((r0 + i + k : ℕ) : ℤ) + 1) ∧
        (u.1.2 - 1).toNat % k = j := by
  simp [evenLadderSet, mem_evenStripSet_iff]

private lemma boardPt_mem_evenLadderSet {n k r0 i j r c : ℕ} (hi : i < k)
    (hr : r = r0 + i ∨ r = r0 + i + k) (hc : c % k = j)
    (hrb : r < 2 * n) (hcb : c < 2 * n) :
    boardPt (2 * n) r c hrb hcb ∈ evenLadderSet n k r0 i j := by
  rw [mem_evenLadderSet_iff, boardPt_val]
  refine ⟨by rcases hr with rfl | rfl <;> omega, ?_, ?_⟩
  · rcases hr with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  · simpa [show ((c : ℤ) + 1 - 1).toNat = c by omega] using hc

private lemma evenLadderSet_disjoint {n k r0 i1 j1 i2 j2 : ℕ}
    (hi1 : i1 < k) (hi2 : i2 < k) (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    Disjoint (evenLadderSet n k r0 i1 j1) (evenLadderSet n k r0 i2 j2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_evenLadderSet_iff] at hu1 hu2
  rcases hne with hi | hj
  · rcases hu1.2.1 with h1 | h1 <;> rcases hu2.2.1 with h2 | h2 <;> omega
  · exact hj (hu1.2.2.symm.trans hu2.2.2)

private lemma exists_evenLadderFactor {n k r0 i j : ℕ} (hk : 3 ≤ k) (hkn : 3 * k ≤ 2 * n)
    (hr : r0 + 2 * k ≤ 2 * n) (hi : i < k) (hj : j < k) :
    ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn (evenLadderSet n k r0 i j) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) (j + k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i) (j + k) (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) (j + 2 * k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) (j + k) (by omega) (by omega))
          (boardPt (2 * n) (r0 + i + k) (j + 2 * k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i + k) (j + k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) j (by omega) (by omega)) := by
  set M := evenColCount n k j
  have hM : 3 ≤ M := three_le_evenColCount hk hkn hj
  let L := evenLadderCoords n k r0 i j
  have hlen : L.length = 2 * M := List.length_ofFn
  have hbounds : ∀ p ∈ L, p.1 < 2 * n ∧ p.2 < 2 * n := fun p hp ↦ by
    have hm := (evenLadderCoords_mem_iff hk hj).mp hp; omega
  have hadj : ∀ (idx : ℕ) (hidx : idx < L.length),
      let p := L[idx]
      let q := L[(idx + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))
      (p.1 ≠ q.1 ∨ p.2 ≠ q.2) ∧ |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = (k : ℤ) := by
    intro idx hidx
    have hidx' : idx < 2 * M := hlen ▸ hidx
    simp only [L, evenLadderCoords, List.length_ofFn, List.getElem_ofFn]
    exact evenLadderPt_adj hk hkn hj hidx'
  have hS : ∀ u : squareBoard (2 * n),
      u ∈ evenLadderSet n k r0 i j ↔ ((u.1.1 - 1).toNat, (u.1.2 - 1).toNat) ∈ L := by
    intro u; rw [mem_evenLadderSet_iff, evenLadderCoords_mem_iff hk hj]
    have huB := mem_squareBoard_iff.mp u.2; omega
  obtain ⟨σ, hσ, hedge⟩ := isCycleFactorOn_squareBoard_of_coords L (by omega)
    (evenLadderCoords_nodup hk) hbounds hadj (evenLadderSet n k r0 i j) hS
  have hget : ∀ (idx : ℕ) (hidx : idx < L.length), L[idx]'hidx = evenLadderPt n k r0 i j idx :=
    fun idx hidx ↦ by simp only [L, evenLadderCoords, List.getElem_ofFn]
  have hmod : ∀ (idx : ℕ) (hidx : idx + 1 < 2 * M), (idx + 1) % L.length = idx + 1 :=
    fun idx hidx ↦ by rw [hlen]; exact Nat.mod_eq_of_lt hidx
  refine ⟨σ, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · refine hedge _ _ _ _ ⟨0, by omega, ?_, ?_⟩
    · rw [hget 0 (by omega), evenLadderPt_lt (by omega), zero_mul, add_zero]
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod 0 (by omega), evenLadderPt_lt (by omega),
        zero_add, one_mul]
  · refine hedge _ _ _ _ ⟨1, by omega, ?_, ?_⟩
    · rw [hget 1 (by omega), evenLadderPt_lt (by omega), one_mul]
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod 1 (by omega), evenLadderPt_lt (by omega)]
  · refine (hedge _ _ _ _ ⟨2 * M - 3, by omega, ?_, ?_⟩).symm
    · rw [hget (2 * M - 3) (by omega), evenLadderPt_ge (by omega),
        show 2 * M - 1 - (2 * M - 3) = 2 by omega]
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod (2 * M - 3) (by omega),
        evenLadderPt_ge (by omega), show 2 * M - 1 - (2 * M - 3 + 1) = 1 by omega, one_mul]
  · refine (hedge _ _ _ _ ⟨2 * M - 2, by omega, ?_, ?_⟩).symm
    · rw [hget (2 * M - 2) (by omega), evenLadderPt_ge (by omega),
        show 2 * M - 1 - (2 * M - 2) = 1 by omega, one_mul]
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod (2 * M - 2) (by omega),
        evenLadderPt_ge (by omega), show 2 * M - 1 - (2 * M - 2 + 1) = 0 by omega,
        zero_mul, add_zero]
  · refine hedge _ _ _ _ ⟨2 * M - 1, by omega, ?_, ?_⟩
    · rw [hget (2 * M - 1) (by omega), evenLadderPt_ge (by omega), Nat.sub_self, zero_mul,
        add_zero]
    · rw [hget _ (Nat.mod_lt _ (by omega)),
        show (2 * M - 1 + 1) % L.length = 0 by
          rw [hlen, show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self],
        evenLadderPt_lt (by omega), zero_mul, add_zero]

private def evenDiagSet (n k r0 d : ℕ) : Finset (squareBoard (2 * n)) :=
  (Finset.range k).biUnion fun j ↦ evenLadderSet n k r0 ((d + j) % k) j

private lemma boardPt_mem_evenDiagSet {n k r0 d j r c : ℕ} (hk : 0 < k) (hj : j < k)
    (hr : r = r0 + (d + j) % k ∨ r = r0 + (d + j) % k + k) (hc : c % k = j)
    (hrb : r < 2 * n) (hcb : c < 2 * n) :
    boardPt (2 * n) r c hrb hcb ∈ evenDiagSet n k r0 d :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
    boardPt_mem_evenLadderSet (Nat.mod_lt _ hk) hr hc hrb hcb⟩

private lemma evenDiagSet_disjoint {n k r0 d1 d2 : ℕ} (hk : 3 ≤ k) (hd1 : d1 < k) (hd2 : d2 < k)
    (hne : d1 ≠ d2) : Disjoint (evenDiagSet n k r0 d1) (evenDiagSet n k r0 d2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [evenDiagSet, Finset.mem_biUnion] at hu1 hu2
  obtain ⟨j1, hj1, hm1⟩ := hu1; obtain ⟨j2, hj2, hm2⟩ := hu2
  rw [Finset.mem_range] at hj1 hj2
  rw [mem_evenLadderSet_iff] at hm1 hm2
  obtain rfl : j1 = j2 := hm1.2.2.symm.trans hm2.2.2
  have extract : ∀ d, (u.1.1 = ((r0 + (d + j1) % k : ℕ) : ℤ) + 1 ∨
      u.1.1 = ((r0 + (d + j1) % k + k : ℕ) : ℤ) + 1) →
      (u.1.1 - 1 - r0).toNat % k = (d + j1) % k := by
    intro d hd
    have hlt := Nat.mod_lt (d + j1) (by omega : 0 < k)
    rcases hd with h | h
    · rw [h, show (((r0 + (d + j1) % k : ℕ) : ℤ) + 1 - 1 - r0).toNat = (d + j1) % k by omega]
      exact Nat.mod_eq_of_lt hlt
    · rw [h, show (((r0 + (d + j1) % k + k : ℕ) : ℤ) + 1 - 1 - r0).toNat =
          (d + j1) % k + k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hlt
  have heq : (d1 + j1) % k = (d2 + j1) % k :=
    (extract d1 hm1.2.1).symm.trans (extract d2 hm2.2.1)
  by_cases ha : d1 + j1 < k <;> by_cases hb : d2 + j1 < k
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at heq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega

private lemma exists_evenDiagFactor {n k r0 d : ℕ} (hk : 3 ≤ k) (hkn : 3 * k ≤ 2 * n)
    (hr : r0 + 2 * k ≤ 2 * n) (hd : d < k) :
    ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn (evenDiagSet n k r0 d) σ ∧
        (∀ (j : ℕ) (hj : j + 1 < k), (d + j) % k = 1 →
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + 1) j (by omega) (by omega))
            (boardPt (2 * n) (r0 + 1) (j + k) (by omega) (by omega))) ∧
        (∀ (j : ℕ) (hj0 : 0 < j) (hj : j < k), (d + j) % k = 0 →
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + k) j (by omega) (by omega))
            (boardPt (2 * n) r0 j (by omega) (by omega))) ∧
        (d = k - 2 →
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) r0 2 (by omega) (by omega))
            (boardPt (2 * n) r0 (k + 2) (by omega) (by omega)) ∧
          SimpleGraph.HasCycleEdge σ
            (boardPt (2 * n) (r0 + 2 * k - 1) (k + 1) (by omega) (by omega))
            (boardPt (2 * n) (r0 + 2 * k - 1) (2 * k + 1) (by omega) (by omega))) := by
  classical
  let G := princeGraph k (squareBoard (2 * n))
  let S : ℕ → Finset (squareBoard (2 * n)) := fun j ↦ evenLadderSet n k r0 ((d + j) % k) j
  have hlad_ex : ∀ j : ℕ, ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      ∀ (hj : j < k) (hi : (d + j) % k < k),
        let i := (d + j) % k
        G.IsCycleFactorOn (S j) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) (j + k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i) (j + k) (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) (j + 2 * k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) (j + k) (by omega) (by omega))
          (boardPt (2 * n) (r0 + i + k) (j + 2 * k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i + k) (j + k) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + i + k) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + i) j (by omega) (by omega)) := by
    intro j
    by_cases h : j < k
    · obtain ⟨σ, h1, h2, h3, h4, h5, h6⟩ :=
        exists_evenLadderFactor (r0 := r0) hk hkn hr (Nat.mod_lt _ (by omega)) h
      exact ⟨σ, fun _ _ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨1, fun h' _ ↦ absurd h' h⟩
  choose σ hσ using hlad_ex
  let dflt : squareBoard (2 * n) := boardPt (2 * n) r0 0 (by omega) (by omega)
  let uL : ℕ → squareBoard (2 * n) := fun j ↦
    if h : j < k then
      if hm : (d + j) % k < k - 1 then
        boardPt (2 * n) (r0 + (d + j) % k + k) j (by omega) (by omega)
      else boardPt (2 * n) (r0 + k - 1) (j + k) (by omega) (by omega)
    else dflt
  let vL : ℕ → squareBoard (2 * n) := fun j ↦
    if h : j < k then
      if hm : (d + j) % k < k - 1 then
        boardPt (2 * n) (r0 + (d + j) % k + k) (j + k) (by omega) (by omega)
      else boardPt (2 * n) (r0 + k - 1) (j + 2 * k) (by omega) (by omega)
    else dflt
  let uR : ℕ → squareBoard (2 * n) := fun j ↦
    if h : j + 1 < k then
      if hm : (d + j) % k < k - 1 then
        boardPt (2 * n) (r0 + (d + j) % k + 1) (j + 1) (by omega) (by omega)
      else boardPt (2 * n) r0 (j + 1 + k) (by omega) (by omega)
    else dflt
  let vR : ℕ → squareBoard (2 * n) := fun j ↦
    if h : j + 1 < k then
      if hm : (d + j) % k < k - 1 then
        boardPt (2 * n) (r0 + (d + j) % k + 1 + k) (j + 1) (by omega) (by omega)
      else boardPt (2 * n) r0 (j + 1 + 2 * k) (by omega) (by omega)
    else dflt
  have hnext : ∀ j : ℕ, (d + (j + 1)) % k =
      if (d + j) % k < k - 1 then (d + j) % k + 1 else 0 := by
    intro j
    have hm : (d + j) % k < k := Nat.mod_lt _ (by omega)
    rw [show d + (j + 1) = (d + j) + 1 by omega, Nat.add_mod]
    by_cases hlt : (d + j) % k < k - 1
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < k)]
      exact Nat.mod_eq_of_lt (by omega)
    · have heq : (d + j) % k = k - 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), Nat.mod_eq_of_lt (by omega : 1 < k), heq,
        show k - 1 + 1 = k by omega, Nat.mod_self]
  obtain ⟨τ, hτ, hpres⟩ := exists_isCycleFactorOn_biUnion_chain k (by omega) S σ uL vL uR vR
    (fun j hj ↦ (hσ j hj (Nat.mod_lt _ (by omega))).1)
    (fun j1 j2 _ _ hne ↦ evenLadderSet_disjoint (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Or.inr hne))
    (fun j hj ↦ by
      have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
      simp only [uL, show j < k by omega, ↓reduceDIte]
      split_ifs with hm
      · exact boardPt_mem_evenLadderSet hmlt (Or.inr rfl)
          (Nat.mod_eq_of_lt (by omega : j < k)) _ _
      · refine boardPt_mem_evenLadderSet hmlt (Or.inl (by omega)) ?_ _ _
        rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega : j < k))
    (fun j hj ↦ by
      have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
      simp only [uL, vL, show j < k by omega, ↓reduceDIte]
      split_ifs with hm
      · exact (hσ j (by omega) hmlt).2.2.2.2.1
      · exact hasCycleEdge_boardPt_of_eq (hσ j (by omega) hmlt).2.2.1
          (by omega) rfl (by omega) rfl)
    (fun j hj ↦ by
      have hmlt1 : (d + (j + 1)) % k < k := Nat.mod_lt _ (by omega)
      simp only [uR, hj, ↓reduceDIte, S]
      have hn := hnext j
      split_ifs with hm <;> simp only [hm, ↓reduceIte] at hn
      · exact boardPt_mem_evenLadderSet hmlt1 (Or.inl (by omega))
          (Nat.mod_eq_of_lt (by omega)) _ _
      · refine boardPt_mem_evenLadderSet hmlt1 (Or.inl (by omega)) ?_ _ _
        rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega))
    (fun j hj ↦ by
      have hmlt1 : (d + (j + 1)) % k < k := Nat.mod_lt _ (by omega)
      simp only [uR, vR, hj, ↓reduceDIte]
      have hn := hnext j
      split_ifs with hm <;> simp only [hm, ↓reduceIte] at hn
      · exact hasCycleEdge_boardPt_of_eq (hσ (j + 1) hj hmlt1).2.2.2.2.2.symm
          (by omega) rfl (by omega) rfl
      · exact hasCycleEdge_boardPt_of_eq (hσ (j + 1) hj hmlt1).2.2.1
          (by omega) rfl (by omega) rfl)
    (fun j hj ↦ by
      have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
      simp only [uL, uR, hj, show j < k by omega, ↓reduceDIte, G]
      split_ifs <;> apply princeGraph_adj_boardPt_nat (by omega) <;> split_ifs <;> omega)
    (fun j hj ↦ by
      have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
      simp only [vL, vR, hj, show j < k by omega, ↓reduceDIte, G]
      split_ifs <;> apply princeGraph_adj_boardPt_nat (by omega) <;> split_ifs <;> omega)
    (fun j hj heq ↦ by
      simp only [uR, vR, uL, vL, show j + 1 < k by omega, ↓reduceDIte] at heq
      have hn := hnext j
      split_ifs at heq with h1 h2 h2 <;> simp only [h1, ↓reduceIte] at hn
      · exact sym2_boardPt_ne (by omega) heq
      · exact sym2_boardPt_ne (by omega) heq
      · exact sym2_boardPt_ne (by omega) heq
      · omega)
  change G.IsCycleFactorOn (evenDiagSet n k r0 d) τ at hτ
  refine ⟨τ, hτ, ?_, ?_, ?_⟩
  · intro j hj1 hmod1
    have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
    refine hpres j (by omega) _ _
      (boardPt_mem_evenLadderSet hmlt (Or.inl (by omega)) (Nat.mod_eq_of_lt (by omega)) _ _)
      (boardPt_mem_evenLadderSet hmlt (Or.inl (by omega))
        (by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)) _ _)
      (hasCycleEdge_boardPt_of_eq (hσ j (by omega) hmlt).2.1 (by omega) rfl (by omega) rfl)
      (fun hpos heq ↦ by
        simp only [uR, vR, show j - 1 + 1 < k by omega, ↓reduceDIte] at heq
        have hn := hnext (j - 1)
        rw [show j - 1 + 1 = j by omega, hmod1] at hn
        split_ifs at heq with hi <;> [exact sym2_boardPt_ne (by omega) heq;
          (simp only [hi, ↓reduceIte] at hn; omega)])
      (fun hlt heq ↦ by
        simp only [uL, vL, show j < k by omega, ↓reduceDIte, hmod1,
          show 1 < k - 1 by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
  · intro j hj0 hjk hmod0
    have hmlt : (d + j) % k < k := Nat.mod_lt _ (by omega)
    refine hpres j hjk _ _
      (boardPt_mem_evenLadderSet hmlt (Or.inr (by omega)) (Nat.mod_eq_of_lt hjk) _ _)
      (boardPt_mem_evenLadderSet hmlt (Or.inl (by omega)) (Nat.mod_eq_of_lt hjk) _ _)
      (hasCycleEdge_boardPt_of_eq (hσ j hjk hmlt).2.2.2.2.2 (by omega) rfl (by omega) rfl)
      (fun hpos heq ↦ by
        simp only [uR, vR, show j - 1 + 1 < k by omega, ↓reduceDIte] at heq
        have hn := hnext (j - 1)
        rw [show j - 1 + 1 = j by omega, hmod0] at hn
        split_ifs at heq with hi <;> [(simp only [hi, ↓reduceIte] at hn; omega);
          exact sym2_boardPt_ne (by omega) heq])
      (fun hlt heq ↦ by
        simp only [uL, vL, hjk, ↓reduceDIte, hmod0, show 0 < k - 1 by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
  · rintro rfl
    have hm2 : (k - 2 + 2) % k = 0 := by rw [show k - 2 + 2 = k by omega, Nat.mod_self]
    have hm1 : (k - 2 + 1) % k = k - 1 := by
      rw [Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)]; omega
    refine ⟨?_, ?_⟩
    · refine hpres 2 (by omega) _ _
        (boardPt_mem_evenLadderSet (Nat.mod_lt _ (by omega)) (Or.inl (by omega))
          (Nat.mod_eq_of_lt (by omega)) _ _)
        (boardPt_mem_evenLadderSet (Nat.mod_lt _ (by omega)) (Or.inl (by omega))
          (by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)) _ _)
        (hasCycleEdge_boardPt_of_eq (hσ 2 (by omega) (Nat.mod_lt _ (by omega))).2.1
          (by omega) rfl (by omega) (by omega))
        (fun _ heq ↦ by
          simp only [uR, vR, show 2 - 1 + 1 < k by omega, ↓reduceDIte, hm1, lt_irrefl,
            ↓reduceDIte] at heq
          exact sym2_boardPt_ne (by omega) heq)
        (fun hlt heq ↦ by
          simp only [uL, vL, show 2 < k by omega, ↓reduceDIte, hm2,
            show 0 < k - 1 by omega, ↓reduceDIte] at heq
          exact sym2_boardPt_ne (by omega) heq)
    · refine hpres 1 (by omega) _ _
        (boardPt_mem_evenLadderSet (Nat.mod_lt _ (by omega)) (Or.inr (by omega))
          (by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)) _ _)
        (boardPt_mem_evenLadderSet (Nat.mod_lt _ (by omega)) (Or.inr (by omega))
          (by rw [show 2 * k + 1 = 1 + k * 2 by ring, Nat.add_mul_mod_self_left]
              exact Nat.mod_eq_of_lt (by omega)) _ _)
        (hasCycleEdge_boardPt_of_eq (hσ 1 (by omega) (Nat.mod_lt _ (by omega))).2.2.2.1
          (by omega) (by omega) (by omega) (by omega))
        (fun _ heq ↦ by
          have hm0 : (k - 2 + 0) % k = k - 2 := Nat.mod_eq_of_lt (by omega)
          simp only [uR, vR, show 1 - 1 + 1 < k by omega, ↓reduceDIte, hm0,
            show k - 2 < k - 1 by omega, ↓reduceDIte] at heq
          exact sym2_boardPt_ne (by omega) heq)
        (fun hlt heq ↦ by
          simp only [uL, vL, show 1 < k by omega, ↓reduceDIte, hm1, lt_irrefl,
            ↓reduceDIte] at heq
          exact sym2_boardPt_ne (by omega) heq)

private def diagIdx (k t : ℕ) : ℕ := (k - (2 * t) % k) % k

private def bridgeCol (k t : ℕ) : ℕ := (2 * t + 1) % k

private lemma diagIdx_lt {k : ℕ} (hk : 0 < k) (t : ℕ) : diagIdx k t < k :=
  Nat.mod_lt _ hk

private lemma diagIdx_injOn {k t1 t2 : ℕ} (hk_odd : Odd k) (ht1 : t1 < k) (ht2 : t2 < k)
    (heq : diagIdx k t1 = diagIdx k t2) : t1 = t2 := by
  have hk : 0 < k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  have hsub : ∀ a b : ℕ, a < k → b < k → (k - a) % k = (k - b) % k → a = b := by
    intro a b ha hb h
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · subst ha0; rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · subst hb0; rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have hm : (2 * t1) % k = (2 * t2) % k :=
    hsub _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) heq
  by_cases ha : 2 * t1 < k <;> by_cases hb : 2 * t2 < k
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm; omega
  · obtain ⟨m, rfl⟩ := hk_odd
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · obtain ⟨m, rfl⟩ := hk_odd
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega

private lemma bridgeCol_lt_pred {k t : ℕ} (hk_odd : Odd k) (ht : t + 1 < k) :
    bridgeCol k t < k - 1 := by
  dsimp only [bridgeCol]
  obtain ⟨m, rfl⟩ := hk_odd
  by_cases hlt : 2 * t + 1 < 2 * m + 1
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma diagIdx_add_bridgeCol {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    (diagIdx k t + bridgeCol k t) % k = 1 := by
  dsimp only [diagIdx, bridgeCol]
  have h1 : (2 * t) % k < k := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (2 * t) k
  rw [Nat.mod_add_mod, Nat.add_mod_mod,
    show k - (2 * t) % k + (2 * t + 1) = k * (2 * t / k) + (k + 1) by omega,
    Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma diagIdx_succ_add_bridgeCol {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    (diagIdx k (t + 1) + (bridgeCol k t + 1)) % k = 0 := by
  dsimp only [diagIdx, bridgeCol]
  have h1 : (2 * (t + 1)) % k < k := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (2 * (t + 1)) k
  rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_add_mod (2 * t + 1) k 1, ← Nat.add_mod,
    show k - (2 * (t + 1)) % k + (2 * t + 1 + 1) = k + k * (2 * (t + 1) / k) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_self]

private lemma biUnion_evenDiagSet {n k r0 : ℕ} (hk : 3 ≤ k) (hk_odd : Odd k) :
    (Finset.range k).biUnion (fun t ↦ evenDiagSet n k r0 (diagIdx k t)) =
      evenStripSet n k r0 := by
  let f : Fin k → Fin k := fun t ↦ ⟨diagIdx k t.val, diagIdx_lt (by omega) t.val⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (diagIdx_injOn hk_odd a.isLt b.isLt (congrArg Fin.val hab))
  have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hinj).surjective
  ext u
  rw [Finset.mem_biUnion, mem_evenStripSet_iff]
  constructor
  · rintro ⟨t, _, ht⟩
    rw [evenDiagSet, Finset.mem_biUnion] at ht
    obtain ⟨j, _, hj⟩ := ht
    exact (mem_evenLadderSet_iff.mp hj).1
  · intro hu
    let c := (u.1.2 - 1).toNat; let j := c % k
    let r := (u.1.1 - 1).toNat; let i := (r - r0) % k; let d := (k + i - j) % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have hi : i < k := Nat.mod_lt _ (by omega)
    obtain ⟨⟨t, ht⟩, hft⟩ := hsurj ⟨d, Nat.mod_lt _ (by omega)⟩
    refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
    rw [evenDiagSet, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj, mem_evenLadderSet_iff.mpr ⟨hu, ?_, rfl⟩⟩
    have hdj : (diagIdx k t + j) % k = i := by
      rw [show diagIdx k t = d from congrArg Fin.val hft]
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hi
    rw [hdj]
    by_cases hlt : r - r0 < k
    · left; have : i = r - r0 := Nat.mod_eq_of_lt hlt; omega
    · right
      have : i = r - r0 - k := by
        rw [show i = (r - r0) % k from rfl, Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega

/-- Existence of a cycle factor on the `(2 * k) × (2 * n)` horizontal strip `evenStripSet` for
every odd `k ≥ 3`, `3 * k ≤ 2 * n`, and `r0 + 2 * k ≤ 2 * n`, preserving the top and bottom
splicing edges required for vertical strip stacking. -/
theorem exists_evenStripFactor {n k r0 : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hkn : 3 * k ≤ 2 * n) (hr : r0 + 2 * k ≤ 2 * n) :
    ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn (evenStripSet n k r0) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) r0 2 (by omega) (by omega))
          (boardPt (2 * n) r0 (k + 2) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 1) (k + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + 2 * k - 1) (2 * k + 1) (by omega) (by omega)) := by
  classical
  let G := princeGraph k (squareBoard (2 * n))
  let S : ℕ → Finset (squareBoard (2 * n)) := fun t ↦ evenDiagSet n k r0 (diagIdx k t)
  have hdiag_ex : ∀ t : ℕ, ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (∀ (j : ℕ) (hj : j + 1 < k), (diagIdx k t + j) % k = 1 →
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 1) j (by omega) (by omega))
          (boardPt (2 * n) (r0 + 1) (j + k) (by omega) (by omega))) ∧
      (∀ (j : ℕ) (hj0 : 0 < j) (hj : j < k), (diagIdx k t + j) % k = 0 →
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k) j (by omega) (by omega))
          (boardPt (2 * n) r0 j (by omega) (by omega))) ∧
      (diagIdx k t = k - 2 →
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) r0 2 (by omega) (by omega))
          (boardPt (2 * n) r0 (k + 2) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 1) (k + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + 2 * k - 1) (2 * k + 1) (by omega) (by omega))) ∧
      G.IsCycleFactorOn (S t) σ := by
    intro t
    obtain ⟨σ, h1, h2, h3, h4⟩ :=
      exists_evenDiagFactor hk3 hkn hr (diagIdx_lt (by omega) t)
    exact ⟨σ, h2, h3, h4, h1⟩
  choose σ hσ using hdiag_ex
  let dflt : squareBoard (2 * n) := boardPt (2 * n) r0 0 (by omega) (by omega)
  let uL : ℕ → squareBoard (2 * n) := fun t ↦
    if h : t + 1 < k then
      boardPt (2 * n) (r0 + 1) (bridgeCol k t) (by omega)
        (by have := bridgeCol_lt_pred hk_odd h; omega)
    else dflt
  let vL : ℕ → squareBoard (2 * n) := fun t ↦
    if h : t + 1 < k then
      boardPt (2 * n) (r0 + 1) (bridgeCol k t + k) (by omega)
        (by have := bridgeCol_lt_pred hk_odd h; omega)
    else dflt
  let uR : ℕ → squareBoard (2 * n) := fun t ↦
    if h : t + 1 < k then
      boardPt (2 * n) (r0 + k) (bridgeCol k t + 1) (by omega)
        (by have := bridgeCol_lt_pred hk_odd h; omega)
    else dflt
  let vR : ℕ → squareBoard (2 * n) := fun t ↦
    if h : t + 1 < k then
      boardPt (2 * n) r0 (bridgeCol k t + 1) (by omega)
        (by have := bridgeCol_lt_pred hk_odd h; omega)
    else dflt
  obtain ⟨τ, hτ, hpres⟩ := exists_isCycleFactorOn_biUnion_chain k (by omega) S σ uL vL uR vR
    (fun t _ ↦ (hσ t).2.2.2)
    (fun t1 t2 ht1 ht2 hne ↦ evenDiagSet_disjoint hk3 (diagIdx_lt (by omega) t1)
      (diagIdx_lt (by omega) t2) fun heq ↦ hne (diagIdx_injOn hk_odd ht1 ht2 heq))
    (fun t ht ↦ by
      have hblt := bridgeCol_lt_pred hk_odd ht
      simp only [uL, ht, ↓reduceDIte]
      exact boardPt_mem_evenDiagSet (by omega) (by omega)
        (by rw [diagIdx_add_bridgeCol hk3 t]; exact Or.inl rfl)
        (Nat.mod_eq_of_lt (by omega)) _ _)
    (fun t ht ↦ by
      simp only [uL, vL, ht, ↓reduceDIte]
      exact (hσ t).1 (bridgeCol k t) (by have := bridgeCol_lt_pred hk_odd ht; omega)
        (diagIdx_add_bridgeCol hk3 t))
    (fun t ht ↦ by
      have hblt := bridgeCol_lt_pred hk_odd ht
      simp only [uR, ht, ↓reduceDIte]
      exact boardPt_mem_evenDiagSet (by omega) (by omega)
        (by rw [diagIdx_succ_add_bridgeCol hk3 t]; exact Or.inr rfl)
        (Nat.mod_eq_of_lt (by omega)) _ _)
    (fun t ht ↦ by
      have hblt := bridgeCol_lt_pred hk_odd ht
      simp only [uR, vR, ht, ↓reduceDIte]
      exact (hσ (t + 1)).2.1 (bridgeCol k t + 1) (by omega) (by omega)
        (diagIdx_succ_add_bridgeCol hk3 t))
    (fun t ht ↦ by
      simp only [uL, uR, ht, ↓reduceDIte, G]
      apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun t ht ↦ by
      simp only [vL, vR, ht, ↓reduceDIte, G]
      apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun t ht heq ↦ by
      simp only [uR, vR, uL, vL, show t + 1 < k by omega, show t + 1 + 1 < k by omega,
        ↓reduceDIte] at heq
      exact sym2_boardPt_ne (by omega) heq)
  rw [biUnion_evenDiagSet hk3 hk_odd] at hτ
  have hd1 : diagIdx k 1 = k - 2 := by
    dsimp only [diagIdx]
    rw [Nat.mod_eq_of_lt (by omega : 2 * 1 < k), Nat.mod_eq_of_lt (by omega)]
  have hm2 : (diagIdx k 1 + 2) % k = 0 := by
    rw [hd1, show k - 2 + 2 = k by omega, Nat.mod_self]
  have hm1 : (diagIdx k 1 + 1) % k = k - 1 := by
    rw [hd1, show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨τ, hτ, ?_, ?_⟩
  · refine hpres 1 (by omega) _ _
      (boardPt_mem_evenDiagSet (j := 2) (by omega) (by omega) (by rw [hm2]; exact Or.inl rfl)
        (Nat.mod_eq_of_lt (by omega : 2 < k)) _ _)
      (boardPt_mem_evenDiagSet (j := 2) (by omega) (by omega) (by rw [hm2]; exact Or.inl rfl)
        (by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega : 2 < k)) _ _)
      ((hσ 1).2.2.1 hd1).1
      (fun _ heq ↦ by
        simp only [uR, vR, show 1 - 1 + 1 < k by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
      (fun hlt heq ↦ by
        simp only [uL, vL, hlt, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
  · refine hpres 1 (by omega) _ _
      (boardPt_mem_evenDiagSet (j := 1) (by omega) (by omega)
        (by rw [hm1]; exact Or.inr (by omega))
        (by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega : 1 < k)) _ _)
      (boardPt_mem_evenDiagSet (j := 1) (by omega) (by omega)
        (by rw [hm1]; exact Or.inr (by omega))
        (by rw [show 2 * k + 1 = 1 + k * 2 by ring, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega : 1 < k)) _ _)
      ((hσ 1).2.2.1 hd1).2
      (fun _ heq ↦ by
        simp only [uR, vR, show 1 - 1 + 1 < k by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
      (fun hlt heq ↦ by
        simp only [uL, vL, hlt, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)

end EvenStripFactor

end Papers.arxiv_2307_16868
