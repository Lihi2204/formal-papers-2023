module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import Papers.arxiv_2307_01967.ConcatDAWG

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# Orthogonal Vectors Reduction for Generalized MAWs (`main.tex:858-863` Barrier)

Constructs an exact polynomial-alphabet, linear-length reduction from the Orthogonal Vectors
problem (`Cslib.Complexity.OV`) to generalized minimal absent words `MAW(𝒮_B)` for `k = d + 4`
strings and bit vector `B = 1 0^{d+3}`:
* Given `A, B : List (List Bool)` with `N = max |A| |B|` and `d = OV.dim (A, B)`, the family
  `ovStrings A B : Fin (d + 4) → List ℕ` has total length `n ≤ (6 d + 29) N + 2` over integer
  alphabet `[0, 11 N + 2)`.
* `MAW(ovStrings A B, ovBitVec d)` is in exact bijection with the orthogonal pairs
  `{(r, s) | OV.Orthogonal A[r] B[s]}` (`ov_reduction_mem_maw_iff`).
* In particular, `MAW(ovStrings A B, ovBitVec d)` is nonempty iff `(A, B) ∈ Cslib.Complexity.OV`
  (`ov_reduction_nonempty_iff`).

Consequently, any algorithm achieving Theorem 3's claimed `O(n ⌈k / log n⌉ + |MAW(𝒮_B)|)` time
bound (`main.tex:858-863`) for arbitrary bit vectors `B` would decide `OV` on `N` vectors in
dimension `d = c log N` in `O(N log N)` time, refuting the Orthogonal Vectors Hypothesis (and
hence SETH).

## Main definitions

* `Papers.arxiv_2307_01967.ovStrings`, `ovBitVec`: the `(d + 4)`-string family and bit vector
  `B = 1 0^{d+3}` encoding an OV instance `(A, B)`.

## Main results

* `ovStrings_totalLen_le`: `totalLen (ovStrings A B) ≤ (6 * d + 29) * max |A| |B| + 2`.
* `ovStrings_alphabet_lt`: all characters lie in `[0, 11 * max |A| |B| + 2)`.
* `ov_reduction_mem_maw_iff`: exact characterization of `MAW(ovStrings A B, ovBitVec d)`.
* `ov_reduction_nonempty_iff`: `(MAW(ovStrings A B, ovBitVec d)).Nonempty ↔ (A, B) ∈ OV`.
-/

public section

namespace Papers.arxiv_2307_01967

/-- Pivot character `x = 0` in the OV reduction alphabet. -/
@[expose] def ovPivot : ℕ := 0

/-- Left character `a_r = 1 + r` for vector `A[r]`. -/
@[expose] def ovLeft (r : ℕ) : ℕ := 1 + r

/-- Right character `b_s = 1 + N + s` for vector `B[s]`. -/
@[expose] def ovRight (N s : ℕ) : ℕ := 1 + N + s

/-- Left-block separator `p_r = 1 + 2N + r` in `S_0`. -/
@[expose] def ovSepP (N r : ℕ) : ℕ := 1 + 2 * N + r

/-- Right-block separator `q_s = 1 + 3N + s` in `S_0`. -/
@[expose] def ovSepQ (N s : ℕ) : ℕ := 1 + 3 * N + s

/-- Separator `g_t = 1 + 4N + t` used only in the length-2 killer string `S_{d+1}`. -/
@[expose] def ovSepG (N t : ℕ) : ℕ := 1 + 4 * N + t

/-- Separator `d_t = 2 + 8N + t` used in coordinate and cleanup strings. -/
@[expose] def ovSepD (N t : ℕ) : ℕ := 2 + 8 * N + t

/-- Main string `S_0`: `a_0 x p_0 ⋯ a_{N_A-1} x p_{N_A-1} q_0 x b_0 ⋯ q_{N_B-1} x b_{N_B-1}`. -/
@[expose] def ovMainString (A B : List (List Bool)) : List ℕ :=
  (List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepP (max A.length B.length) r]) ++
  (List.range B.length).flatMap
    (fun s => [ovSepQ (max A.length B.length) s, ovPivot, ovRight (max A.length B.length) s])

/-- Coordinate string `S_{j+1}` for coordinate `j < d`: encodes all `a_r x` with `A[r][j] = true`
and all `x b_s` with `B[s][j] = true`. -/
@[expose] def ovCoordString (A B : List (List Bool)) (j : ℕ) : List ℕ :=
  (List.range A.length).flatMap (fun r =>
    if (A.getD r []).getD j false then [ovLeft r, ovPivot, ovSepD (max A.length B.length) r]
    else []) ++
  (List.range B.length).flatMap (fun s =>
    if (B.getD s []).getD j false then
      [ovPivot, ovRight (max A.length B.length) s,
       ovSepD (max A.length B.length) (max A.length B.length + s)]
    else [])

/-- Length-1 and length-2 killer string `S_{d+1}`: every character `c < 1 + 4N` of `Σ_1`
separated by a fresh `g_c`, so every pair `[c₁, c₂]` with `c₁, c₂ < 1 + 4N` is in `MAW(S_{d+1})`. -/
@[expose] def ovLen2Killer (N : ℕ) : List ℕ :=
  (List.range (1 + 4 * N)).flatMap (fun t => [t, ovSepG N t])

/-- Cleanup string `S_{d+2}`: kills all `g_t` (length 1) and all `[c, x, p_r]` (length 3). -/
@[expose] def ovPKiller (A B : List (List Bool)) : List ℕ :=
  (List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepD (max A.length B.length) r]) ++
  (List.range B.length).flatMap (fun s =>
    [ovSepQ (max A.length B.length) s, ovPivot,
     ovSepD (max A.length B.length) (max A.length B.length + s)]) ++
  (List.range A.length).flatMap (fun r =>
    [ovPivot, ovSepP (max A.length B.length) r,
     ovSepD (max A.length B.length) (2 * max A.length B.length + r)])

/-- Cleanup string `S_{d+3}`: kills all `[q_s, x, b_t]` (length 3). -/
@[expose] def ovQKiller (A B : List (List Bool)) : List ℕ :=
  (List.range B.length).flatMap
    (fun s => [ovSepQ (max A.length B.length) s, ovPivot, ovSepD (max A.length B.length) s]) ++
  (List.range B.length).flatMap (fun s =>
    [ovPivot, ovRight (max A.length B.length) s,
     ovSepD (max A.length B.length) (max A.length B.length + s)])

/-- Complete `(d + 4)`-string family for the OV reduction (`d = OV.dim (A, B)`). -/
@[expose] def ovStrings (A B : List (List Bool)) :
    Fin (Cslib.Complexity.OV.dim (A, B) + 4) → List ℕ :=
  fun i =>
    let d := Cslib.Complexity.OV.dim (A, B)
    let N := max A.length B.length
    if i.val = 0 then ovMainString A B
    else if i.val ≤ d then ovCoordString A B (i.val - 1)
    else if i.val = d + 1 then ovLen2Killer N
    else if i.val = d + 2 then ovPKiller A B
    else ovQKiller A B

/-- Bit vector `B = 1 0^{d+3}` selecting `MAW(S_0) \ ⋃_{i ≥ 1} MAW(S_i)`. -/
@[expose] def ovBitVec (d : ℕ) : Fin (d + 4) → Bool :=
  fun i => decide (i.val = 0)

/-! ### Evaluation API lemmas for OV reduction gadgets -/

/-- Value of `ovPivot`. -/
theorem ovPivot_val : ovPivot = 0 := rfl

/-- Evaluation equation for `ovLeft`. -/
theorem ovLeft_val (r : ℕ) : ovLeft r = 1 + r := rfl

/-- Evaluation equation for `ovRight`. -/
theorem ovRight_val (N s : ℕ) : ovRight N s = 1 + N + s := rfl

/-- Evaluation equation for `ovSepP`. -/
theorem ovSepP_val (N r : ℕ) : ovSepP N r = 1 + 2 * N + r := rfl

/-- Evaluation equation for `ovSepQ`. -/
theorem ovSepQ_val (N s : ℕ) : ovSepQ N s = 1 + 3 * N + s := rfl

/-- Evaluation equation for `ovSepG`. -/
theorem ovSepG_val (N t : ℕ) : ovSepG N t = 1 + 4 * N + t := rfl

/-- Evaluation equation for `ovSepD`. -/
theorem ovSepD_val (N t : ℕ) : ovSepD N t = 2 + 8 * N + t := rfl

/-- Evaluation equation for `ovMainString`. -/
theorem ovMainString_val (A B : List (List Bool)) :
    ovMainString A B =
      (List.range A.length).flatMap
          (fun r => [ovLeft r, ovPivot, ovSepP (max A.length B.length) r]) ++
        (List.range B.length).flatMap
          (fun s => [ovSepQ (max A.length B.length) s, ovPivot,
            ovRight (max A.length B.length) s]) := rfl

/-- Evaluation equation for `ovCoordString`. -/
theorem ovCoordString_val (A B : List (List Bool)) (j : ℕ) :
    ovCoordString A B j =
      (List.range A.length).flatMap (fun r =>
        if (A.getD r []).getD j false then [ovLeft r, ovPivot, ovSepD (max A.length B.length) r]
        else []) ++
      (List.range B.length).flatMap (fun s =>
        if (B.getD s []).getD j false then
          [ovPivot, ovRight (max A.length B.length) s,
           ovSepD (max A.length B.length) (max A.length B.length + s)]
        else []) := rfl

/-- Evaluation equation for `ovLen2Killer`. -/
theorem ovLen2Killer_val (N : ℕ) :
    ovLen2Killer N = (List.range (1 + 4 * N)).flatMap (fun t => [t, ovSepG N t]) := rfl

/-- Evaluation equation for `ovPKiller`. -/
theorem ovPKiller_val (A B : List (List Bool)) :
    ovPKiller A B =
      (List.range A.length).flatMap
          (fun r => [ovLeft r, ovPivot, ovSepD (max A.length B.length) r]) ++
        (List.range B.length).flatMap (fun s =>
          [ovSepQ (max A.length B.length) s, ovPivot,
           ovSepD (max A.length B.length) (max A.length B.length + s)]) ++
        (List.range A.length).flatMap (fun r =>
          [ovPivot, ovSepP (max A.length B.length) r,
           ovSepD (max A.length B.length) (2 * max A.length B.length + r)]) := rfl

/-- Evaluation equation for `ovQKiller`. -/
theorem ovQKiller_val (A B : List (List Bool)) :
    ovQKiller A B =
      (List.range B.length).flatMap
          (fun s => [ovSepQ (max A.length B.length) s, ovPivot,
            ovSepD (max A.length B.length) s]) ++
        (List.range B.length).flatMap (fun s =>
          [ovPivot, ovRight (max A.length B.length) s,
           ovSepD (max A.length B.length) (max A.length B.length + s)]) := rfl

/-- Pointwise evaluation of `ovStrings`. -/
theorem ovStrings_apply (A B : List (List Bool)) (i : Fin (Cslib.Complexity.OV.dim (A, B) + 4)) :
    ovStrings A B i =
      let d := Cslib.Complexity.OV.dim (A, B)
      let N := max A.length B.length
      if i.val = 0 then ovMainString A B
      else if i.val ≤ d then ovCoordString A B (i.val - 1)
      else if i.val = d + 1 then ovLen2Killer N
      else if i.val = d + 2 then ovPKiller A B
      else ovQKiller A B := rfl

/-- Pointwise evaluation of `ovBitVec`. -/
theorem ovBitVec_apply (d : ℕ) (i : Fin (d + 4)) :
    ovBitVec d i = decide (i.val = 0) := rfl

private theorem flatMap_range_infix (f : ℕ → List ℕ) {m r : ℕ} (hr : r < m) :
    f r <:+: (List.range m).flatMap f := by
  have hmem : r ∈ List.range m := List.mem_range.mpr hr
  obtain ⟨p, t, hpt⟩ := List.append_of_mem hmem
  refine ⟨p.flatMap f, t.flatMap f, ?_⟩
  rw [hpt]
  simp [List.flatMap_append]

private theorem length_flatMap_le {f : ℕ → List ℕ} {c n : ℕ} (hf : ∀ i, (f i).length ≤ c) :
    ((List.range n).flatMap f).length ≤ c * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      Nat.mul_succ]
    have := hf n
    omega

/-- Total string length bound for the OV reduction:
`totalLen (ovStrings A B) ≤ (6 * d + 29) * max |A| |B| + 2`. -/
theorem ovStrings_totalLen_le (A B : List (List Bool)) :
    totalLen (ovStrings A B) ≤
      (6 * Cslib.Complexity.OV.dim (A, B) + 29) * max A.length B.length + 2 := by
  set d := Cslib.Complexity.OV.dim (A, B)
  set N := max A.length B.length with hN_def
  have hA : A.length ≤ N := le_max_left _ _
  have hB : B.length ≤ N := le_max_right _ _
  have hlen0 : (ovMainString A B).length ≤ 6 * N := by
    unfold ovMainString
    simp only [← hN_def, List.length_append]
    have h1 := length_flatMap_le (f := fun r => [ovLeft r, ovPivot, ovSepP N r]) (c := 3)
      (n := A.length) (fun _ => le_rfl)
    have h2 := length_flatMap_le (f := fun s => [ovSepQ N s, ovPivot, ovRight N s]) (c := 3)
      (n := B.length) (fun _ => le_rfl)
    omega
  have hlenC : ∀ j, (ovCoordString A B j).length ≤ 6 * N := by
    intro j
    unfold ovCoordString
    simp only [← hN_def, List.length_append]
    have h1 := length_flatMap_le
      (f := fun r => if (A.getD r []).getD j false then [ovLeft r, ovPivot, ovSepD N r] else [])
      (c := 3) (n := A.length) (fun r => by split_ifs <;> simp)
    have h2 := length_flatMap_le
      (f := fun s => if (B.getD s []).getD j false then
        [ovPivot, ovRight N s, ovSepD N (N + s)] else [])
      (c := 3) (n := B.length) (fun s => by split_ifs <;> simp)
    omega
  have hlen2 : (ovLen2Killer N).length ≤ 8 * N + 2 := by
    unfold ovLen2Killer
    have h1 := length_flatMap_le (f := fun t => [t, ovSepG N t]) (c := 2) (n := 1 + 4 * N)
      (fun _ => le_rfl)
    omega
  have hlenP : (ovPKiller A B).length ≤ 9 * N := by
    unfold ovPKiller
    simp only [← hN_def, List.length_append]
    have h1 := length_flatMap_le (f := fun r => [ovLeft r, ovPivot, ovSepD N r]) (c := 3)
      (n := A.length) (fun _ => le_rfl)
    have h2 := length_flatMap_le (f := fun s => [ovSepQ N s, ovPivot, ovSepD N (N + s)]) (c := 3)
      (n := B.length) (fun _ => le_rfl)
    have h3 := length_flatMap_le (f := fun r => [ovPivot, ovSepP N r, ovSepD N (2 * N + r)])
      (c := 3) (n := A.length) (fun _ => le_rfl)
    omega
  have hlenQ : (ovQKiller A B).length ≤ 6 * N := by
    unfold ovQKiller
    simp only [← hN_def, List.length_append]
    have h1 := length_flatMap_le (f := fun s => [ovSepQ N s, ovPivot, ovSepD N s]) (c := 3)
      (n := B.length) (fun _ => le_rfl)
    have h2 := length_flatMap_le (f := fun s => [ovPivot, ovRight N s, ovSepD N (N + s)]) (c := 3)
      (n := B.length) (fun _ => le_rfl)
    omega
  rw [totalLen_eq_sum]
  let bnd : ℕ → ℕ := fun k =>
    if k = 0 then 6 * N
    else if k ≤ d then 6 * N
    else if k = d + 1 then 8 * N + 2
    else if k = d + 2 then 9 * N
    else 6 * N
  have hbound : ∀ i : Fin (d + 4), (ovStrings A B i).length ≤ bnd i.val := by
    intro i
    unfold ovStrings
    dsimp only [bnd]
    split_ifs
    · exact hlen0
    · exact hlenC _
    · exact hlen2
    · exact hlenP
    · exact hlenQ
  have hsum_le : (∑ i : Fin (d + 4), (ovStrings A B i).length) ≤
      ∑ i : Fin (d + 4), bnd i.val := Finset.sum_le_sum fun i _ => hbound i
  have hsum_eval : (∑ i : Fin (d + 4), bnd i.val) = (6 * d + 29) * N + 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have htail : (∑ i : Fin (d + 1), bnd i.val) = (d + 1) * (6 * N) := by
      have hall : ∀ i : Fin (d + 1), bnd i.val = 6 * N := by
        intro i
        have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
        dsimp only [bnd]
        by_cases h0 : i.val = 0 <;> simp [h0, hi]
      rw [Finset.sum_congr rfl fun i _ => hall i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hcast : ∀ x : Fin (d + 1), (x.castSucc.castSucc.castSucc : Fin (d + 4)).val = x.val :=
      fun _ => rfl
    simp only [hcast, Fin.val_last, Fin.val_castSucc, htail]
    have hb1 : bnd (d + 1) = 8 * N + 2 := by
      have h1 : ¬ d + 1 = 0 := by omega
      have h2 : ¬ d + 1 ≤ d := by omega
      simp only [bnd, h1, h2, ↓reduceIte]
    have hb2 : bnd (d + 2) = 9 * N := by
      have h1 : ¬ d + 2 = 0 := by omega
      have h2 : ¬ d + 2 ≤ d := by omega
      have h3 : ¬ d + 2 = d + 1 := by omega
      simp only [bnd, h1, h2, h3, ↓reduceIte]
    have hb3 : bnd (d + 3) = 6 * N := by
      have h1 : ¬ d + 3 = 0 := by omega
      have h2 : ¬ d + 3 ≤ d := by omega
      have h3 : ¬ d + 3 = d + 1 := by omega
      have h4 : ¬ d + 3 = d + 2 := by omega
      simp only [bnd, h1, h2, h3, h4, ↓reduceIte]
    rw [hb1, hb2, hb3]
    ring
  exact hsum_le.trans_eq hsum_eval

/-- All characters appearing in `ovStrings A B` lie in `[0, 11 * max |A| |B| + 2)`. -/
theorem ovStrings_alphabet_lt (A B : List (List Bool))
    (i : Fin (Cslib.Complexity.OV.dim (A, B) + 4))
    (c : ℕ) (hc : c ∈ ovStrings A B i) : c < 11 * max A.length B.length + 2 := by
  set N := max A.length B.length
  have hA : A.length ≤ N := le_max_left _ _
  have hB : B.length ≤ N := le_max_right _ _
  unfold ovStrings at hc
  dsimp only at hc
  split_ifs at hc
  · unfold ovMainString at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩ <;>
      simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovRight] <;> omega
  · unfold ovCoordString at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨r, hr, hmem⟩ | ⟨s, hs, hmem⟩
    · split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp only [ovLeft, ovPivot, ovSepD] <;> omega
      · simp at hmem
    · split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp only [ovPivot, ovRight, ovSepD] <;> omega
      · simp at hmem
  · unfold ovLen2Killer at hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨t, ht, rfl | rfl⟩
    · omega
    · simp only [ovSepG]; omega
  · unfold ovPKiller at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩) |
      ⟨r, hr, rfl | rfl | rfl⟩ <;> simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovSepD] <;> omega
  · unfold ovQKiller at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨s, hs, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩ <;>
      simp only [ovSepQ, ovPivot, ovRight, ovSepD] <;> omega

/-! ### Exact Helper Lemmas for Substrings of Block-Structured Strings -/

private theorem mem_maw_pair_iff {S : List ℕ} {a b : ℕ} :
    [a, b] ∈ maw S ↔ ¬ [a, b] <:+: S ∧ [a] <:+: S ∧ [b] <:+: S := by
  simpa using (mem_maw_cons_append_iff (S := S) (a := a) (u := []) (b := b))

private theorem mem_maw_triple_iff {S : List ℕ} {a b c : ℕ} :
    [a, b, c] ∈ maw S ↔ ¬ [a, b, c] <:+: S ∧ [a, b] <:+: S ∧ [b, c] <:+: S := by
  simpa using (mem_maw_cons_append_iff (S := S) (a := a) (u := [b]) (b := c))

private theorem infix_flatMap_block3 {α : Type*} (f : α → ℕ × ℕ × ℕ)
    {l : List α} {w : List ℕ} (hw : w ≠ [])
    (hin : w <:+: l.flatMap (fun t => [(f t).1, (f t).2.1, (f t).2.2])) :
    ∃ (t : α) (ts : List α), t ∈ l ∧ (∀ x ∈ ts, x ∈ l) ∧
      ∃ p q, p.length < 3 ∧
        p ++ w ++ q = [(f t).1, (f t).2.1, (f t).2.2] ++
          ts.flatMap (fun x => [(f x).1, (f x).2.1, (f x).2.2]) := by
  induction l with
  | nil => simp [hw] at hin
  | cons t ts ih =>
    rw [List.flatMap_cons] at hin
    obtain ⟨p, q, hpq⟩ := hin
    by_cases hlt : p.length < 3
    · exact ⟨t, ts, List.mem_cons_self, fun x hx => List.mem_cons_of_mem t hx, p, q, hlt, hpq⟩
    · rcases p with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, p₃⟩⟩⟩
      · simp at hlt
      · simp at hlt
      · simp at hlt
      · simp only [List.cons_append, List.cons.injEq] at hpq
        obtain ⟨t', ts', ht', hts', p', q', hlen', hEq'⟩ :=
          ih ⟨p₃, q, by simpa [List.append_assoc] using hpq.2.2.2⟩
        exact ⟨t', ts', List.mem_cons_of_mem t ht', fun x hx => List.mem_cons_of_mem t (hts' x hx),
          p', q', hlen', hEq'⟩

private theorem pair_infix_triples {l : List (ℕ × ℕ × ℕ)} {a b : ℕ}
    (hsep : (∀ t ∈ l, t.2.2 ≠ a) ∨ (∀ t ∈ l, t.1 ≠ b))
    (hin : [a, b] <:+: l.flatMap (fun t => [t.1, t.2.1, t.2.2])) :
    ∃ t ∈ l, (a = t.1 ∧ b = t.2.1) ∨ (a = t.2.1 ∧ b = t.2.2) := by
  obtain ⟨t, ts, ht, hts, p, q, hlen, hpq⟩ := infix_flatMap_block3 id (List.cons_ne_nil _ _) hin
  rcases p with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, p₃⟩⟩⟩
  · simp only [id, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    exact ⟨t, ht, Or.inl ⟨hpq.1, hpq.2.1⟩⟩
  · simp only [id, List.cons_append, List.nil_append, List.cons.injEq] at hpq
    exact ⟨t, ht, Or.inr ⟨hpq.2.1, hpq.2.2.1⟩⟩
  · simp only [id, List.cons_append, List.nil_append, List.cons.injEq] at hpq
    rcases hsep with hA | hB
    · exact absurd hpq.2.2.1.symm (hA t ht)
    · cases ts with
      | nil => simp at hpq
      | cons t' ts' =>
        simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hpq
        exact absurd hpq.2.2.2.1.symm (hB t' (hts t' List.mem_cons_self))
  · simp at hlen; omega

private theorem triple_infix_triples {l : List (ℕ × ℕ × ℕ)} {a b c : ℕ}
    (hsepA : ∀ t ∈ l, t.2.2 ≠ a) (hsepB : ∀ t ∈ l, t.2.2 ≠ b)
    (hin : [a, b, c] <:+: l.flatMap (fun t => [t.1, t.2.1, t.2.2])) :
    ∃ t ∈ l, a = t.1 ∧ b = t.2.1 ∧ c = t.2.2 := by
  obtain ⟨t, _, ht, _, p, q, hlen, hpq⟩ := infix_flatMap_block3 id (List.cons_ne_nil _ _) hin
  rcases p with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, p₃⟩⟩⟩
  · simp only [id, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    exact ⟨t, ht, hpq.1, hpq.2.1, hpq.2.2.1⟩
  · simp only [id, List.cons_append, List.nil_append, List.cons.injEq] at hpq
    exact absurd hpq.2.2.1.symm (hsepB t ht)
  · simp only [id, List.cons_append, List.nil_append, List.cons.injEq] at hpq
    exact absurd hpq.2.2.1.symm (hsepA t ht)
  · simp at hlen; omega

private theorem ovLen2Killer_not_infix_pair {N c₁ c₂ : ℕ}
    (h₁ : c₁ < 1 + 4 * N) (h₂ : c₂ < 1 + 4 * N) :
    ¬ ([c₁, c₂] : List ℕ) <:+: ovLen2Killer N := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < 1 + 4 * N) →
      ¬ ([c₁, c₂] : List ℕ) <:+: l.flatMap (fun t => [t, ovSepG N t]) := by
    intro l hl hin
    induction l with
    | nil => simp at hin
    | cons t ts ih =>
      rw [List.flatMap_cons] at hin
      obtain ⟨p, q, hpq⟩ := hin
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
        have : ovSepG N t = c₂ := hpq.2.1.symm
        simp only [ovSepG] at this; omega
      | cons p₀ p₁ =>
        cases p₁ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpq
          have : ovSepG N t = c₁ := hpq.2.1.symm
          simp only [ovSepG] at this; omega
        | cons p₁ p₂ =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          exact ih (fun x hx => hl x (List.mem_cons_of_mem t hx))
            ⟨p₂, q, by simpa [List.append_assoc] using hpq.2.2⟩
  exact haux (List.range (1 + 4 * N)) (fun _ hx => List.mem_range.mp hx)

private theorem ovMainString_triples_eq (A B : List (List Bool)) :
    ovMainString A B =
      ((List.range A.length).map
          (fun r => (ovLeft r, ovPivot, ovSepP (max A.length B.length) r)) ++
       (List.range B.length).map
         (fun s => (ovSepQ (max A.length B.length) s, ovPivot,
           ovRight (max A.length B.length) s))).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) := by
  simp [ovMainString, List.flatMap_append, List.flatMap_map]

private theorem ovCoordString_triples_eq (A B : List (List Bool)) (j : ℕ) :
    ovCoordString A B j =
      (((List.range A.length).filter (fun r => (A.getD r []).getD j false)).map
          (fun r => (ovLeft r, ovPivot, ovSepD (max A.length B.length) r)) ++
       ((List.range B.length).filter (fun s => (B.getD s []).getD j false)).map
          (fun s => (ovPivot, ovRight (max A.length B.length) s,
            ovSepD (max A.length B.length) (max A.length B.length + s)))).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) := by
  have hfil : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → List ℕ),
      l.flatMap (fun x => if p x then f x else []) = (l.filter p).flatMap f := by
    intro l p f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      split_ifs <;> simp [ih]
  simp only [ovCoordString, List.flatMap_append, List.flatMap_map, hfil]

private theorem ovPKiller_triples_eq (A B : List (List Bool)) :
    ovPKiller A B =
      ((List.range A.length).map (fun r => (ovLeft r, ovPivot, ovSepD (max A.length B.length) r)) ++
       (List.range B.length).map (fun s =>
         (ovSepQ (max A.length B.length) s, ovPivot,
          ovSepD (max A.length B.length) (max A.length B.length + s))) ++
       (List.range A.length).map (fun r =>
         (ovPivot, ovSepP (max A.length B.length) r,
          ovSepD (max A.length B.length) (2 * max A.length B.length + r)))).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) := by
  simp [ovPKiller, List.flatMap_append, List.flatMap_map]

private theorem ovQKiller_triples_eq (A B : List (List Bool)) :
    ovQKiller A B =
      ((List.range B.length).map
          (fun s => (ovSepQ (max A.length B.length) s, ovPivot,
            ovSepD (max A.length B.length) s)) ++
       (List.range B.length).map (fun s =>
         (ovPivot, ovRight (max A.length B.length) s,
          ovSepD (max A.length B.length) (max A.length B.length + s)))).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) := by
  simp [ovQKiller, List.flatMap_append, List.flatMap_map]

/-- Every character other than `ovPivot = 0` occurs at most once in `ovMainString A B`, so
every length-2 substring of `ovMainString A B` occurs at most once. -/
private theorem ovMainString_unique_len2 (A B : List (List Bool)) :
    ∀ i j, i + 2 ≤ (ovMainString A B).length → j + 2 ≤ (ovMainString A B).length →
      ((ovMainString A B).drop i).take 2 = ((ovMainString A B).drop j).take 2 → i = j := by
  set N := max A.length B.length
  have hA : A.length ≤ N := le_max_left _ _
  have hB : B.length ≤ N := le_max_right _ _
  have hflat : ∀ (g : ℕ → List ℕ) (hg : ∀ t, (g t).length = 3) (n k : ℕ) (hk : k < 3 * n),
      ((List.range n).flatMap g)[k]'(by
        have hl : ((List.range n).flatMap g).length = 3 * n := by
          rw [List.length_flatMap]
          have hm : ((List.range n).map fun t => (g t).length) = List.replicate n 3 := by
            apply List.ext_getElem (by simp); intro i _ _; simp [hg]
          rw [hm, List.sum_replicate, smul_eq_mul]; omega
        omega) = (g (k / 3))[k % 3]'(by rw [hg]; omega) := by
    intro g hg n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      have hlen_n : ((List.range n).flatMap g).length = 3 * n := by
        rw [List.length_flatMap]
        have hm : ((List.range n).map fun t => (g t).length) = List.replicate n 3 := by
          apply List.ext_getElem (by simp); intro i _ _; simp [hg]
        rw [hm, List.sum_replicate, smul_eq_mul]; omega
      have hsplit : (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hkn : k < 3 * n
      · have h1 : ((List.range (n + 1)).flatMap g)[k]'(by
            rw [hsplit, List.length_append, hlen_n, hg]; omega) =
            ((List.range n).flatMap g ++ g n)[k]'(by
              rw [List.length_append, hlen_n, hg]; omega) := by simp only [hsplit]
        rw [h1, List.getElem_append_left (by omega)]
        exact ih k hkn
      · have h1 : ((List.range (n + 1)).flatMap g)[k]'(by
            rw [hsplit, List.length_append, hlen_n, hg]; omega) =
            ((List.range n).flatMap g ++ g n)[k]'(by
              rw [List.length_append, hlen_n, hg]; omega) := by simp only [hsplit]
        rw [h1, List.getElem_append_right (by omega)]
        have hd : k / 3 = n := by omega
        have hmod : k - 3 * n = k % 3 := by omega
        simp only [hlen_n, hd, hmod]
  have hlenA : ((List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepP N r])).length =
      3 * A.length := by
    rw [List.length_flatMap]
    have hm : ((List.range A.length).map
        fun r => ([ovLeft r, ovPivot, ovSepP N r] : List ℕ).length) =
        List.replicate A.length 3 := by apply List.ext_getElem (by simp); intro i _ _; simp
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have hlenB :
      ((List.range B.length).flatMap (fun s => [ovSepQ N s, ovPivot, ovRight N s])).length =
      3 * B.length := by
    rw [List.length_flatMap]
    have hm : ((List.range B.length).map
        fun s => ([ovSepQ N s, ovPivot, ovRight N s] : List ℕ).length) =
        List.replicate B.length 3 := by apply List.ext_getElem (by simp); intro i _ _; simp
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have hlenM : (ovMainString A B).length = 3 * A.length + 3 * B.length := by
    unfold ovMainString; rw [List.length_append, hlenA, hlenB]
  have hget : ∀ k (hk : k < (ovMainString A B).length),
      (ovMainString A B)[k] =
        if k < 3 * A.length then
          if k % 3 = 0 then ovLeft (k / 3) else if k % 3 = 1 then ovPivot else ovSepP N (k / 3)
        else
          let j := k - 3 * A.length
          if j % 3 = 0 then ovSepQ N (j / 3)
          else if j % 3 = 1 then ovPivot else ovRight N (j / 3) := by
    intro k hk
    have hk' : k < 3 * A.length + 3 * B.length := hlenM ▸ hk
    have hsplit : (ovMainString A B)[k] =
        ((List.range A.length).flatMap (fun r => [ovLeft r, ovPivot, ovSepP N r]) ++
         (List.range B.length).flatMap (fun s => [ovSepQ N s, ovPivot, ovRight N s]))[k]'(by
          rw [List.length_append, hlenA, hlenB]; exact hk') := rfl
    rw [hsplit]
    by_cases hlt : k < 3 * A.length
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left (by omega), hflat _ (fun _ => rfl) A.length k hlt]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h]
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp only [hlenA]
      rw [hflat _ (fun _ => rfl) B.length (k - 3 * A.length) (by omega)]
      have hmod : (k - 3 * A.length) % 3 = 0 ∨ (k - 3 * A.length) % 3 = 1 ∨
          (k - 3 * A.length) % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h]
  have hnonpiv_inj :
      ∀ p q (hp : p < (ovMainString A B).length) (hq : q < (ovMainString A B).length),
      (ovMainString A B)[p] = (ovMainString A B)[q] → (ovMainString A B)[p] ≠ ovPivot → p = q := by
    intro p q hp hq heq hne
    have hp' : p < 3 * A.length + 3 * B.length := hlenM ▸ hp
    have hq' : q < 3 * A.length + 3 * B.length := hlenM ▸ hq
    rw [hget p hp, hget q hq] at heq
    rw [hget p hp] at hne
    by_cases hpA : p < 3 * A.length <;> by_cases hqA : q < 3 * A.length
    · simp only [hpA, hqA, ↓reduceIte] at heq hne
      split_ifs at heq hne <;> simp only [ovLeft, ovPivot, ovSepP] at heq hne <;> omega
    · simp only [hpA, hqA, ↓reduceIte] at heq hne
      split_ifs at heq hne <;>
        simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovRight] at heq hne <;> omega
    · simp only [hpA, hqA, ↓reduceIte] at heq hne
      split_ifs at heq hne <;>
        simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovRight] at heq hne <;> omega
    · simp only [hpA, hqA, ↓reduceIte] at heq hne
      split_ifs at heq hne <;> simp only [ovSepQ, ovPivot, ovRight] at heq hne <;> omega
  intro i j hi hj heq
  have hi0 : i < (ovMainString A B).length := by omega
  have hi1 : i + 1 < (ovMainString A B).length := by omega
  have hj0 : j < (ovMainString A B).length := by omega
  have hj1 : j + 1 < (ovMainString A B).length := by omega
  have heq0 : (ovMainString A B)[i] = (ovMainString A B)[j] := by
    have h := congrArg (fun l => l[0]?) heq
    simp only [List.getElem?_take_of_lt (by omega : 0 < 2), List.getElem?_drop,
      Nat.add_zero, List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hj0,
      Option.some.injEq] at h
    exact h
  have heq1 : (ovMainString A B)[i + 1] = (ovMainString A B)[j + 1] := by
    have h := congrArg (fun l => l[1]?) heq
    simp only [List.getElem?_take_of_lt (by omega : 1 < 2), List.getElem?_drop,
      List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hj1, Option.some.injEq] at h
    exact h
  by_cases hpiv : (ovMainString A B)[i] = ovPivot
  · have hne1 : (ovMainString A B)[i + 1] ≠ ovPivot := by
      have hi' : i < 3 * A.length + 3 * B.length := hlenM ▸ hi0
      rw [hget i hi0] at hpiv
      rw [hget (i + 1) hi1]
      by_cases hA1 : i < 3 * A.length
      · simp only [hA1, ↓reduceIte] at hpiv
        have him : i % 3 = 1 := by
          split_ifs at hpiv <;> simp only [ovLeft, ovPivot, ovSepP] at hpiv <;> omega
        have hA2 : i + 1 < 3 * A.length := by omega
        have hm0 : ¬ (i + 1) % 3 = 0 := by omega
        have hm1 : ¬ (i + 1) % 3 = 1 := by omega
        simp only [hA2, hm0, hm1, ↓reduceIte, ovSepP, ovPivot]; omega
      · simp only [hA1, ↓reduceIte] at hpiv
        have him : (i - 3 * A.length) % 3 = 1 := by
          split_ifs at hpiv <;> simp only [ovSepQ, ovPivot, ovRight] at hpiv <;> omega
        have hA2 : ¬ i + 1 < 3 * A.length := by omega
        have hm0 : ¬ (i + 1 - 3 * A.length) % 3 = 0 := by omega
        have hm1 : ¬ (i + 1 - 3 * A.length) % 3 = 1 := by omega
        simp only [hA2, ↓reduceIte]
        simp only [hm0, hm1, ↓reduceIte, ovRight, ovPivot]; omega
    have := hnonpiv_inj (i + 1) (j + 1) hi1 hj1 heq1 hne1
    omega
  · exact hnonpiv_inj i j hi0 hj0 heq0 hpiv

/-- **Exact Orthogonal Vectors Reduction Theorem (`main.tex:858-863` barrier)**:
For every OV instance `(A, B)` of `List (List Bool)` pairs, the generalized MAW set
`MAW(ovStrings A B, ovBitVec)` equals the exact set of triples `[ovLeft r, ovPivot, ovRight N s]`
for orthogonal pairs `(A[r], B[s])`. -/
theorem ov_reduction_mem_maw_iff (A B : List (List Bool)) {w : List ℕ} :
    w ∈ mawFamily (ovStrings A B) (ovBitVec (Cslib.Complexity.OV.dim (A, B))) ↔
      ∃ (r : Fin A.length) (s : Fin B.length),
        w = [ovLeft r.val, ovPivot, ovRight (max A.length B.length) s.val] ∧
        Cslib.Complexity.OV.Orthogonal A[r.val] B[s.val] := by
  set d := Cslib.Complexity.OV.dim (A, B) with hd_def
  set N := max A.length B.length with hN_def
  have hA : A.length ≤ N := le_max_left _ _
  have hB : B.length ≤ N := le_max_right _ _
  let iMain : Fin (d + 4) := ⟨0, by omega⟩
  let iLen2 : Fin (d + 4) := ⟨d + 1, by omega⟩
  let iPK : Fin (d + 4) := ⟨d + 2, by omega⟩
  let iQK : Fin (d + 4) := ⟨d + 3, by omega⟩
  have hS_main : ovStrings A B iMain = ovMainString A B := by
    unfold ovStrings; dsimp only [iMain]; simp
  have hS_len2 : ovStrings A B iLen2 = ovLen2Killer N := by
    unfold ovStrings
    have h1 : ¬ d + 1 = 0 := by omega
    have h2 : ¬ d + 1 ≤ d := by omega
    simp only [iLen2, ← hd_def, ← hN_def, h1, h2, ↓reduceIte]
  have hS_pk : ovStrings A B iPK = ovPKiller A B := by
    unfold ovStrings
    have h1 : ¬ d + 2 = 0 := by omega
    have h2 : ¬ d + 2 ≤ d := by omega
    have h3 : ¬ d + 2 = d + 1 := by omega
    simp only [iPK, ← hd_def, h1, h2, h3, ↓reduceIte]
  have hS_qk : ovStrings A B iQK = ovQKiller A B := by
    unfold ovStrings
    have h1 : ¬ d + 3 = 0 := by omega
    have h2 : ¬ d + 3 ≤ d := by omega
    have h3 : ¬ d + 3 = d + 1 := by omega
    have h4 : ¬ d + 3 = d + 2 := by omega
    simp only [iQK, ← hd_def, h1, h2, h3, h4, ↓reduceIte]
  have hS_coord : ∀ j (hj : j < d),
      ovStrings A B ⟨j + 1, by omega⟩ = ovCoordString A B j := by
    intro j hj
    unfold ovStrings
    have h1 : ¬ j + 1 = 0 := by omega
    have h2 : j + 1 ≤ d := by omega
    simp only [← hd_def, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hnot_main : ∀ r s, r < A.length → s < B.length →
      ¬ ([ovLeft r, ovPivot, ovRight N s] : List ℕ) <:+: ovMainString A B := by
    intro r s hr hs hin
    rw [ovMainString_triples_eq] at hin
    obtain ⟨t, ht, h1, h2, h3⟩ := triple_infix_triples
      (fun t ht => by
        simp only [List.mem_append, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩ <;>
          simp only [ovLeft, ovSepP, ovRight] <;> omega)
      (fun t ht => by
        simp only [List.mem_append, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩ <;>
          simp only [ovPivot, ovSepP, ovRight] <;> omega)
      hin
    simp only [List.mem_append, List.mem_map, List.mem_range] at ht
    rcases ht with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩
    · simp only [ovRight, ovSepP] at h3; omega
    · simp only [ovLeft, ovSepQ] at h1; omega
  have hnot_coord : ∀ j r s, r < A.length → s < B.length →
      ¬ ([ovLeft r, ovPivot, ovRight N s] : List ℕ) <:+: ovCoordString A B j := by
    intro j r s hr hs hin
    rw [ovCoordString_triples_eq] at hin
    obtain ⟨t, ht, h1, h2, h3⟩ := triple_infix_triples
      (fun t ht => by
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
        rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', _⟩, rfl⟩ <;>
          simp only [ovLeft, ovSepD] <;> omega)
      (fun t ht => by
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
        rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', _⟩, rfl⟩ <;>
          simp only [ovPivot, ovSepD] <;> omega)
      hin
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
    rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', _⟩, rfl⟩
    · simp only [ovRight, ovSepD] at h3; omega
    · simp only [ovLeft, ovPivot] at h1; omega
  have hleft_coord : ∀ j r (hr : r < A.length),
      ([ovLeft r, ovPivot] : List ℕ) <:+: ovCoordString A B j ↔ A[r].getD j false = true := by
    intro j r hr
    constructor
    · intro hin
      rw [ovCoordString_triples_eq] at hin
      obtain ⟨t, ht, hres⟩ := pair_infix_triples
        (Or.inl fun t ht => by
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
          rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', _⟩, rfl⟩ <;>
            simp only [ovLeft, ovSepD] <;> omega) hin
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
      rcases ht with ⟨r', ⟨hr', hbit⟩, rfl⟩ | ⟨s', ⟨hs', hbit⟩, rfl⟩
      · rcases hres with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hr_eq : r = r' := by simp only [ovLeft] at h1; omega
          subst hr_eq
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] using hbit
        · simp only [ovLeft, ovPivot] at h1; omega
      · rcases hres with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp only [ovLeft, ovPivot] at h1; omega
        · simp only [ovPivot, ovSepD] at h2; omega
    · intro hbit
      have hmem : (ovLeft r, ovPivot, ovSepD N r) ∈
          ((List.range A.length).filter (fun r' => (A.getD r' []).getD j false)).map
            (fun r' => (ovLeft r', ovPivot, ovSepD N r')) := by
        simp only [List.mem_map, List.mem_filter, List.mem_range]
        refine ⟨r, ⟨hr, ?_⟩, rfl⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] using hbit
      rw [ovCoordString_triples_eq]
      let L2 := ((List.range B.length).filter (fun s' => (B.getD s' []).getD j false)).map
        (fun s' => (ovPivot, ovRight N s', ovSepD N (N + s')))
      obtain ⟨p, q, hpq⟩ := List.append_of_mem (List.mem_append_left L2 hmem)
      refine ⟨p.flatMap (fun t => [t.1, t.2.1, t.2.2]),
        [ovSepD N r] ++ q.flatMap (fun t => [t.1, t.2.1, t.2.2]), ?_⟩
      change _ = (_ ++ L2).flatMap (fun t => [t.1, t.2.1, t.2.2])
      rw [hpq]; simp [List.flatMap_append, List.append_assoc]
  have hright_coord : ∀ j s (hs : s < B.length),
      ([ovPivot, ovRight N s] : List ℕ) <:+: ovCoordString A B j ↔ B[s].getD j false = true := by
    intro j s hs
    constructor
    · intro hin
      rw [ovCoordString_triples_eq] at hin
      obtain ⟨t, ht, hres⟩ := pair_infix_triples
        (Or.inl fun t ht => by
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
          rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', _⟩, rfl⟩ <;>
            simp only [ovPivot, ovSepD] <;> omega) hin
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ht
      rcases ht with ⟨r', ⟨hr', _⟩, rfl⟩ | ⟨s', ⟨hs', hbit⟩, rfl⟩
      · rcases hres with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp only [ovPivot, ovLeft] at h1; omega
        · simp only [ovRight, ovSepD] at h2; omega
      · rcases hres with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hs_eq : s = s' := by simp only [ovRight] at h2; omega
          subst hs_eq
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] using hbit
        · simp only [ovPivot, ovRight] at h1; omega
    · intro hbit
      have hmem : (ovPivot, ovRight N s, ovSepD N (N + s)) ∈
          ((List.range B.length).filter (fun s' => (B.getD s' []).getD j false)).map
            (fun s' => (ovPivot, ovRight N s', ovSepD N (N + s'))) := by
        simp only [List.mem_map, List.mem_filter, List.mem_range]
        refine ⟨s, ⟨hs, ?_⟩, rfl⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] using hbit
      rw [ovCoordString_triples_eq]
      let L1 := ((List.range A.length).filter (fun r' => (A.getD r' []).getD j false)).map
        (fun r' => (ovLeft r', ovPivot, ovSepD N r'))
      obtain ⟨p, q, hpq⟩ := List.append_of_mem (List.mem_append_right L1 hmem)
      refine ⟨p.flatMap (fun t => [t.1, t.2.1, t.2.2]),
        [ovSepD N (N + s)] ++ q.flatMap (fun t => [t.1, t.2.1, t.2.2]), ?_⟩
      change _ = (L1 ++ _).flatMap (fun t => [t.1, t.2.1, t.2.2])
      rw [hpq]; simp [List.flatMap_append, List.append_assoc]
  have hdim_A : ∀ (r : Fin A.length), A[r.val].length ≤ d := by
    intro r
    have hmem : A[r.val] ∈ A ++ B := List.mem_append_left _ (List.getElem_mem r.isLt)
    exact Turing.MultiTapeTM.le_listMax (f := List.length) hmem
  constructor
  · intro hw
    obtain ⟨hw1, hw2⟩ := mem_mawFamily_iff.mp hw
    have hw_main : w ∈ maw (ovMainString A B) := hS_main ▸ hw1 iMain rfl
    have hw_len_le3 : w.length ≤ 3 :=
      length_le_of_unique_substrings (L := 2) (ovMainString_unique_len2 A B) hw_main
    have hw_ne : w ≠ [] := ne_nil_of_mem_maw hw_main
    have hlen_ne1 : w.length ≠ 1 := by
      intro hlen1
      cases w with
      | nil => contradiction
      | cons c l =>
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
        subst hl
        have hc_not_main : c ∉ ovMainString A B := mem_maw_singleton_iff.mp hw_main
        by_cases hc_g : 1 + 4 * N ≤ c ∧ c < 2 + 8 * N
        · have hc_not_pk : c ∉ ovPKiller A B := by
            intro hmem
            unfold ovPKiller at hmem
            simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with (⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩) |
              ⟨r, hr, rfl | rfl | rfl⟩ <;>
                simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovSepD] at hc_g <;> omega
          have : [c] ∈ maw (ovStrings A B iPK) := by
            rw [hS_pk]; exact mem_maw_singleton_iff.mpr hc_not_pk
          exact hw2 iPK (by simp [ovBitVec, iPK]) this
        · by_cases hc_in_l2 : c ∈ ovLen2Killer N
          · have hc_not_pk : c ∉ ovPKiller A B := by
              intro hmem
              unfold ovPKiller at hmem
              simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
                List.not_mem_nil, or_false] at hmem
              rcases hmem with (⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩) |
                ⟨r, hr, rfl | rfl | rfl⟩
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨r, hr, by simp⟩)
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨r, hr, by simp⟩)
              · unfold ovLen2Killer at hc_in_l2
                simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                  or_false] at hc_in_l2
                rcases hc_in_l2 with ⟨t, ht, hEq | hEq⟩
                · simp only [ovSepD] at hEq; omega
                · simp only [ovSepD, ovSepG] at hEq; omega
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨s, hs, by simp⟩)
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inr ⟨s, hs, by simp⟩)
              · unfold ovLen2Killer at hc_in_l2
                simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                  or_false] at hc_in_l2
                rcases hc_in_l2 with ⟨t, ht, hEq | hEq⟩
                · simp only [ovSepD] at hEq; omega
                · simp only [ovSepD, ovSepG] at hEq; omega
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨r, hr, by simp⟩)
              · exact hc_not_main (by
                  unfold ovMainString; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨r, hr, by simp⟩)
              · unfold ovLen2Killer at hc_in_l2
                simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                  or_false] at hc_in_l2
                rcases hc_in_l2 with ⟨t, ht, hEq | hEq⟩
                · simp only [ovSepD] at hEq; omega
                · simp only [ovSepD, ovSepG] at hEq; omega
            have : [c] ∈ maw (ovStrings A B iPK) := by
              rw [hS_pk]; exact mem_maw_singleton_iff.mpr hc_not_pk
            exact hw2 iPK (by simp [ovBitVec, iPK]) this
          · have : [c] ∈ maw (ovStrings A B iLen2) := by
              rw [hS_len2]; exact mem_maw_singleton_iff.mpr hc_in_l2
            exact hw2 iLen2 (by simp [ovBitVec, iLen2]) this
    have hlen_ne2 : w.length ≠ 2 := by
      intro hlen2
      match w with
      | [c₁, c₂] =>
        have hc1_in : c₁ ∈ ovMainString A B := by
          have h := (mem_maw_iff_dropLast_tail.mp hw_main).2.2.1
          obtain ⟨p, t, hpt⟩ := h
          rw [← hpt]; simp
        have hc2_in : c₂ ∈ ovMainString A B := by
          have h := (mem_maw_iff_dropLast_tail.mp hw_main).2.2.2
          obtain ⟨p, t, hpt⟩ := h
          rw [← hpt]; simp
        have hlt_main : ∀ c, c ∈ ovMainString A B → c < 1 + 4 * N := by
          intro c hc
          unfold ovMainString at hc
          simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with ⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩ <;>
            simp only [ovLeft, ovPivot, ovSepP, ovSepQ, ovRight] <;> omega
        have hc1_lt := hlt_main c₁ hc1_in
        have hc2_lt := hlt_main c₂ hc2_in
        have hmem_l2 : ∀ c, c < 1 + 4 * N → [c] <:+: ovLen2Killer N := by
          intro c hc
          have h1 : [c, ovSepG N c] <:+: ovLen2Killer N := by
            unfold ovLen2Killer; exact flatMap_range_infix (fun t => [t, ovSepG N t]) hc
          exact (show [c] <:+: [c, ovSepG N c] from ⟨[], [ovSepG N c], rfl⟩).trans h1
        have hmaw_l2 : [c₁, c₂] ∈ maw (ovStrings A B iLen2) := by
          rw [hS_len2, mem_maw_pair_iff]
          exact ⟨ovLen2Killer_not_infix_pair hc1_lt hc2_lt, hmem_l2 c₁ hc1_lt, hmem_l2 c₂ hc2_lt⟩
        exact hw2 iLen2 (by simp [ovBitVec, iLen2]) hmaw_l2
    have hlen3 : w.length = 3 := by
      have : 0 < w.length := List.length_pos_of_ne_nil hw_ne; omega
    match w with
    | [c₁, c₂, c₃] =>
      obtain ⟨hnot3, h12, h23⟩ := mem_maw_triple_iff.mp hw_main
      have hc2_piv : c₂ = ovPivot := by
        by_contra hne
        obtain ⟨p₁, t₁, h₁⟩ := h12
        obtain ⟨p₂, t₂, h₂⟩ := h23
        have hp1_lt : p₁.length + 1 < (ovMainString A B).length := by
          rw [← h₁]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hp2_lt : p₂.length < (ovMainString A B).length := by
          rw [← h₂]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hget1 : (ovMainString A B)[p₁.length + 1] = c₂ := by
          have : (p₁ ++ [c₁, c₂] ++ t₁)[p₁.length + 1]'(by simp) = c₂ := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
            simp
          simp only [← h₁]; exact this
        have hget2 : (ovMainString A B)[p₂.length] = c₂ := by simp [← h₂]
        have hp_eq : p₁.length + 1 = p₂.length := by
          have hnodup_nonpiv : ∀ (i j : ℕ) (hi : i < (ovMainString A B).length)
              (hj : j < (ovMainString A B).length),
              (ovMainString A B)[i] = (ovMainString A B)[j] →
              (ovMainString A B)[i] ≠ ovPivot → i = j := by
            intro i j hi hj heq hne_p
            by_contra hij
            have hnod : ((ovMainString A B).filter (· ≠ ovPivot)).Nodup := by
              have hf : (ovMainString A B).filter (· ≠ ovPivot) =
                  (List.range A.length).flatMap (fun r => [ovLeft r, ovSepP N r]) ++
                  (List.range B.length).flatMap (fun s => [ovSepQ N s, ovRight N s]) := by
                have hfl : ∀ (l : List ℕ) (f : ℕ → List ℕ),
                    (l.flatMap f).filter (· ≠ ovPivot) =
                    l.flatMap (fun x => (f x).filter (· ≠ ovPivot)) := by
                  intro l f; induction l with
                  | nil => simp
                  | cons x xs ih => simp only [List.flatMap_cons, List.filter_append, ih]
                unfold ovMainString
                simp only [← hN_def]
                rw [List.filter_append, hfl, hfl]
                congr 1
                · congr 1; funext r
                  simp [ovLeft, ovPivot, ovSepP]
                · congr 1; funext s
                  simp [ovSepQ, ovPivot, ovRight]
              rw [hf, List.nodup_append]
              have hnod_pairs : ∀ (f g : ℕ → ℕ) (n : ℕ),
                  (∀ a b, a < n → b < n → f a = f b → a = b) →
                  (∀ a b, a < n → b < n → g a = g b → a = b) →
                  (∀ a b, a < n → b < n → f a ≠ g b) →
                  ((List.range n).flatMap (fun k => [f k, g k])).Nodup := by
                intro f g n hfi hgi hfg
                rw [List.nodup_flatMap]
                refine ⟨fun k hk => ?_, ?_⟩
                · simp only [List.mem_range] at hk
                  simp [hfg k k hk hk]
                · rw [List.pairwise_iff_getElem]
                  intro p q hp hq hpq
                  simp only [List.length_range] at hp hq
                  dsimp only [Function.onFun]
                  simp only [List.getElem_range]
                  rw [List.disjoint_left]
                  intro x hx₁ hx₂
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
                  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
                  · have := hfi p q hp hq h; omega
                  · exact hfg p q hp hq h
                  · exact hfg q p hq hp h.symm
                  · have := hgi p q hp hq h; omega
              refine ⟨hnod_pairs ovLeft (ovSepP N) A.length
                (fun a b _ _ h => by simp [ovLeft] at h; omega)
                (fun a b _ _ h => by simp [ovSepP] at h; omega)
                (fun a b ha _ h => by simp [ovLeft, ovSepP] at h; omega),
                hnod_pairs (ovSepQ N) (ovRight N) B.length
                (fun a b _ _ h => by simp [ovSepQ] at h; omega)
                (fun a b _ _ h => by simp [ovRight] at h; omega)
                (fun a b _ hb h => by simp [ovSepQ, ovRight] at h; omega),
                fun x hx₁ y hy₂ hxy => ?_⟩
              subst hxy
              simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                or_false] at hx₁ hy₂
              obtain ⟨r, hr, h1⟩ := hx₁
              obtain ⟨s, hs, h2⟩ := hy₂
              rcases h1 with rfl | rfl <;> rcases h2 with h3 | h3 <;>
                simp only [ovLeft, ovSepP, ovSepQ, ovRight] at h3 <;> omega
            have hcnt : 2 ≤ (ovMainString A B).count (ovMainString A B)[i] := by
              wlog hlt : i < j generalizing i j
              · exact heq ▸ this j i hj hi heq.symm (heq ▸ hne_p) (Ne.symm hij) (by omega)
              set x := (ovMainString A B)[i]
              have hc1 : 1 ≤ ((ovMainString A B).take (i + 1)).count x := by
                rw [List.one_le_count_iff]
                have hi_t : i < ((ovMainString A B).take (i + 1)).length := by
                  rw [List.length_take]; omega
                have hgt : ((ovMainString A B).take (i + 1))[i]'hi_t = x := List.getElem_take
                exact hgt ▸ List.getElem_mem hi_t
              have hc2 : 1 ≤ ((ovMainString A B).drop (i + 1)).count x := by
                rw [List.one_le_count_iff, heq]
                have hj_d : j - (i + 1) < ((ovMainString A B).drop (i + 1)).length := by
                  rw [List.length_drop]; omega
                have hgd : ((ovMainString A B).drop (i + 1))[j - (i + 1)] =
                    (ovMainString A B)[j] := by rw [List.getElem_drop]; congr 1; omega
                exact hgd ▸ List.getElem_mem hj_d
              have hcnt_eq : (ovMainString A B).count x =
                  ((ovMainString A B).take (i + 1)).count x +
                  ((ovMainString A B).drop (i + 1)).count x := by
                rw [← List.count_append, List.take_append_drop]
              omega
            have hcnt_f : ((ovMainString A B).filter (· ≠ ovPivot)).count (ovMainString A B)[i] =
                (ovMainString A B).count (ovMainString A B)[i] := by
              rw [List.count_filter]
              simp only [decide_eq_true hne_p]
            have hle1 :
                ((ovMainString A B).filter (· ≠ ovPivot)).count (ovMainString A B)[i] ≤ 1 :=
              List.nodup_iff_count_le_one.mp hnod _
            omega
          exact hnodup_nonpiv (p₁.length + 1) p₂.length hp1_lt hp2_lt
            (hget1.trans hget2.symm) (hget1 ▸ hne)
        have hinf3 : [c₁, c₂, c₃] <:+: ovMainString A B := by
          refine ⟨p₁, t₂, ?_⟩
          have hpre : (ovMainString A B).take (p₁.length + 1) = p₁ ++ [c₁] := by
            have h1' : ovMainString A B = (p₁ ++ [c₁]) ++ ([c₂] ++ t₁) := by
              rw [← h₁]; simp [List.append_assoc]
            have hlen1 : (p₁ ++ [c₁]).length = p₁.length + 1 := by simp
            rw [h1', ← hlen1, List.take_left]
          have hdrop : (ovMainString A B).drop (p₁.length + 1) = [c₂, c₃] ++ t₂ := by
            rw [hp_eq, ← h₂, List.append_assoc, List.drop_left]
          have hrecon : ovMainString A B = (p₁ ++ [c₁]) ++ ([c₂, c₃] ++ t₂) := by
            rw [← hpre, ← hdrop, List.take_append_drop]
          rw [hrecon]; simp [List.append_assoc]
        exact hnot3 hinf3
      subst hc2_piv
      rw [ovMainString_triples_eq] at h12 h23
      obtain ⟨t₁, ht₁, h12_res⟩ := pair_infix_triples
        (Or.inr fun t ht => by
          simp only [List.mem_append, List.mem_map, List.mem_range] at ht
          rcases ht with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩ <;>
            simp only [ovLeft, ovSepQ, ovPivot] <;> omega) h12
      obtain ⟨t₂, ht₂, h23_res⟩ := pair_infix_triples
        (Or.inl fun t ht => by
          simp only [List.mem_append, List.mem_map, List.mem_range] at ht
          rcases ht with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩ <;>
            simp only [ovSepP, ovRight, ovPivot] <;> omega) h23
      have hc1_cases : (∃ r < A.length, c₁ = ovLeft r) ∨ (∃ s < B.length, c₁ = ovSepQ N s) := by
        simp only [List.mem_append, List.mem_map, List.mem_range] at ht₁
        rcases ht₁ with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩
        · rcases h12_res with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl ⟨r', hr', h1⟩
          · simp only [ovPivot, ovSepP] at h2; omega
        · rcases h12_res with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inr ⟨s', hs', h1⟩
          · simp only [ovPivot, ovRight] at h2; omega
      have hc3_cases : (∃ r < A.length, c₃ = ovSepP N r) ∨ (∃ s < B.length, c₃ = ovRight N s) := by
        simp only [List.mem_append, List.mem_map, List.mem_range] at ht₂
        rcases ht₂ with ⟨r', hr', rfl⟩ | ⟨s', hs', rfl⟩
        · rcases h23_res with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp only [ovPivot, ovLeft] at h1; omega
          · exact Or.inl ⟨r', hr', h2⟩
        · rcases h23_res with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp only [ovPivot, ovSepQ] at h1; omega
          · exact Or.inr ⟨s', hs', h2⟩
      rcases hc3_cases with ⟨r', hr', rfl⟩ | ⟨s, hs, rfl⟩
      · exfalso
        have hnot_pk : ¬ ([c₁, ovPivot, ovSepP N r'] : List ℕ) <:+: ovPKiller A B := by
          intro hin
          rw [ovPKiller_triples_eq] at hin
          obtain ⟨t, ht, h1, h2, h3⟩ := triple_infix_triples
            (fun t ht => by
              simp only [List.mem_append, List.mem_map, List.mem_range] at ht
              rcases ht with (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨a, _, rfl⟩ <;>
              rcases hc1_cases with ⟨r₀, hr₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩ <;>
                simp only [ovLeft, ovSepQ, ovSepD] <;> omega)
            (fun t ht => by
              simp only [List.mem_append, List.mem_map, List.mem_range] at ht
              rcases ht with (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨a, _, rfl⟩ <;>
                simp only [ovPivot, ovSepD] <;> omega) hin
          simp only [List.mem_append, List.mem_map, List.mem_range] at ht
          rcases ht with (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨a, _, rfl⟩ <;>
            simp only [ovSepP, ovSepD] at h3 <;> omega
        have hc1_pk : ([c₁, ovPivot] : List ℕ) <:+: ovPKiller A B := by
          unfold ovPKiller; simp only [← hN_def]
          rcases hc1_cases with ⟨r₀, hr₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
          · exact (show [ovLeft r₀, ovPivot] <:+: [ovLeft r₀, ovPivot, ovSepD N r₀] from
              ⟨[], [ovSepD N r₀], rfl⟩).trans
                ((flatMap_range_infix (fun r => [ovLeft r, ovPivot, ovSepD N r]) hr₀).trans
                  (List.infix_append_left.trans List.infix_append_left))
          · exact (show [ovSepQ N s₀, ovPivot] <:+: [ovSepQ N s₀, ovPivot, ovSepD N (N + s₀)] from
              ⟨[], [ovSepD N (N + s₀)], rfl⟩).trans
                ((flatMap_range_infix (fun s => [ovSepQ N s, ovPivot, ovSepD N (N + s)]) hs₀).trans
                  (List.infix_append_right.trans List.infix_append_left))
        have hc3_pk : ([ovPivot, ovSepP N r'] : List ℕ) <:+: ovPKiller A B := by
          unfold ovPKiller; simp only [← hN_def]
          exact (show [ovPivot, ovSepP N r'] <:+: [ovPivot, ovSepP N r', ovSepD N (2 * N + r')] from
            ⟨[], [ovSepD N (2 * N + r')], rfl⟩).trans
              ((flatMap_range_infix
                (fun r => [ovPivot, ovSepP N r, ovSepD N (2 * N + r)]) hr').trans
                  List.infix_append_right)
        have hmaw_pk : [c₁, ovPivot, ovSepP N r'] ∈ maw (ovStrings A B iPK) := by
          rw [hS_pk, mem_maw_triple_iff]; exact ⟨hnot_pk, hc1_pk, hc3_pk⟩
        exact hw2 iPK (by simp [ovBitVec, iPK]) hmaw_pk
      rcases hc1_cases with ⟨r, hr, rfl⟩ | ⟨s', hs', rfl⟩
      · refine ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl, ?_⟩
        rw [Cslib.Complexity.OV.orthogonal_iff_forall_lt]
        intro j hj
        have hjd : j < d := lt_of_lt_of_le hj (hdim_A ⟨r, hr⟩)
        by_contra hboth
        push Not at hboth
        have hA_true : A[r].getD j false = true := by
          cases h : A[r].getD j false <;> simp_all
        have hB_true : B[s].getD j false = true := by
          cases h : B[s].getD j false <;> simp_all
        let ij : Fin (d + 4) := ⟨j + 1, by omega⟩
        have hmaw_j : [ovLeft r, ovPivot, ovRight N s] ∈ maw (ovStrings A B ij) := by
          rw [hS_coord j hjd, mem_maw_triple_iff]
          exact ⟨hnot_coord j r s hr hs,
            (hleft_coord j r hr).mpr hA_true, (hright_coord j s hs).mpr hB_true⟩
        exact hw2 ij (by simp [ovBitVec, ij]) hmaw_j
      · exfalso
        have hnot_qk : ¬ ([ovSepQ N s', ovPivot, ovRight N s] : List ℕ) <:+: ovQKiller A B := by
          intro hin
          rw [ovQKiller_triples_eq] at hin
          obtain ⟨t, ht, _, _, h3⟩ := triple_infix_triples
            (fun t ht => by
              simp only [List.mem_append, List.mem_map, List.mem_range] at ht
              rcases ht with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> simp only [ovSepQ, ovSepD] <;> omega)
            (fun t ht => by
              simp only [List.mem_append, List.mem_map, List.mem_range] at ht
              rcases ht with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;>
                simp only [ovPivot, ovSepD] <;> omega) hin
          simp only [List.mem_append, List.mem_map, List.mem_range] at ht
          rcases ht with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> simp only [ovRight, ovSepD] at h3 <;> omega
        have hq_qk : ([ovSepQ N s', ovPivot] : List ℕ) <:+: ovQKiller A B := by
          unfold ovQKiller; simp only [← hN_def]
          exact (show [ovSepQ N s', ovPivot] <:+: [ovSepQ N s', ovPivot, ovSepD N s'] from
            ⟨[], [ovSepD N s'], rfl⟩).trans
              ((flatMap_range_infix (fun s => [ovSepQ N s, ovPivot, ovSepD N s]) hs').trans
                List.infix_append_left)
        have hb_qk : ([ovPivot, ovRight N s] : List ℕ) <:+: ovQKiller A B := by
          unfold ovQKiller; simp only [← hN_def]
          exact (show [ovPivot, ovRight N s] <:+: [ovPivot, ovRight N s, ovSepD N (N + s)] from
            ⟨[], [ovSepD N (N + s)], rfl⟩).trans
              ((flatMap_range_infix (fun s => [ovPivot, ovRight N s, ovSepD N (N + s)]) hs).trans
                List.infix_append_right)
        have hmaw_qk : [ovSepQ N s', ovPivot, ovRight N s] ∈ maw (ovStrings A B iQK) := by
          rw [hS_qk, mem_maw_triple_iff]; exact ⟨hnot_qk, hq_qk, hb_qk⟩
        exact hw2 iQK (by simp [ovBitVec, iQK]) hmaw_qk
  · rintro ⟨r, s, rfl, horth⟩
    rw [mem_mawFamily_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi0 : i = iMain := by
        ext; change i.val = 0; simpa [ovBitVec] using hi
      subst hi0
      rw [hS_main, mem_maw_triple_iff]
      refine ⟨hnot_main r.val s.val r.isLt s.isLt, ?_, ?_⟩
      · unfold ovMainString; simp only [← hN_def]
        exact (show [ovLeft r.val, ovPivot] <:+: [ovLeft r.val, ovPivot, ovSepP N r.val] from
          ⟨[], [ovSepP N r.val], rfl⟩).trans
            ((flatMap_range_infix (fun r => [ovLeft r, ovPivot, ovSepP N r]) r.isLt).trans
              List.infix_append_left)
      · unfold ovMainString; simp only [← hN_def]
        exact (show [ovPivot, ovRight N s.val] <:+: [ovSepQ N s.val, ovPivot, ovRight N s.val] from
          ⟨[ovSepQ N s.val], [], rfl⟩).trans
            ((flatMap_range_infix (fun s => [ovSepQ N s, ovPivot, ovRight N s]) s.isLt).trans
              List.infix_append_right)
    · have hi_ne0 : i.val ≠ 0 := by simpa [ovBitVec] using hi
      by_cases hic : i.val ≤ d
      · have hj : i.val - 1 < d := by omega
        have hi_eq : i = ⟨i.val - 1 + 1, by omega⟩ := by ext; dsimp only; omega
        rw [hi_eq, hS_coord (i.val - 1) hj, mem_maw_triple_iff]
        rintro ⟨_, hL, hR⟩
        have hA1 := (hleft_coord (i.val - 1) r.val r.isLt).mp hL
        have hB1 := (hright_coord (i.val - 1) s.val s.isLt).mp hR
        rcases horth (i.val - 1) with h0 | h0
        · rw [h0] at hA1; cases hA1
        · rw [h0] at hB1; cases hB1
      · by_cases hi1 : i.val = d + 1
        · have hi_eq : i = iLen2 := by ext; exact hi1
          rw [hi_eq, hS_len2, mem_maw_triple_iff]
          rintro ⟨_, hL, _⟩
          exact ovLen2Killer_not_infix_pair (by simp only [ovLeft]; omega)
            (by simp only [ovPivot]; omega) hL
        · by_cases hi2 : i.val = d + 2
          · have hi_eq : i = iPK := by ext; exact hi2
            rw [hi_eq, hS_pk, mem_maw_triple_iff]
            rintro ⟨_, _, hR⟩
            have hmem : ovRight N s.val ∈ ovPKiller A B := by
              obtain ⟨p, t, hpt⟩ := hR; rw [← hpt]; simp
            unfold ovPKiller at hmem
            simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with (⟨r', hr', h | h | h⟩ | ⟨s', hs', h | h | h⟩) |
              ⟨r', hr', h | h | h⟩ <;>
              simp only [ovRight, ovLeft, ovPivot, ovSepP, ovSepQ, ovSepD] at h <;> omega
          · have hi3 : i.val = d + 3 := by omega
            have hi_eq : i = iQK := by ext; exact hi3
            rw [hi_eq, hS_qk, mem_maw_triple_iff]
            rintro ⟨_, hL, _⟩
            have hmem : ovLeft r.val ∈ ovQKiller A B := by
              obtain ⟨p, t, hpt⟩ := hL; rw [← hpt]; simp
            unfold ovQKiller at hmem
            simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with ⟨s', hs', h | h | h⟩ | ⟨s', hs', h | h | h⟩ <;>
              simp only [ovLeft, ovSepQ, ovPivot, ovRight, ovSepD] at h <;> omega

/-- **OV Decision Equivalence (`main.tex:858-863` barrier)**:
`MAW(ovStrings A B, ovBitVec)` is nonempty iff `(A, B) ∈ Cslib.Complexity.OV`. -/
theorem ov_reduction_nonempty_iff (A B : List (List Bool)) :
    (mawFamily (ovStrings A B) (ovBitVec (Cslib.Complexity.OV.dim (A, B)))).Nonempty ↔
      (A, B) ∈ Cslib.Complexity.OV := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨r, s, _, horth⟩ := (ov_reduction_mem_maw_iff A B).mp hw
    exact ⟨A[r.val], List.getElem_mem r.isLt, B[s.val], List.getElem_mem s.isLt, horth⟩
  · rintro ⟨a, ha, b, hb, horth⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb
    exact ⟨[ovLeft r, ovPivot, ovRight (max A.length B.length) s],
      (ov_reduction_mem_maw_iff A B).mpr ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl, horth⟩⟩

end Papers.arxiv_2307_01967
