module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Lower-Bound Block Gadget (`arXiv:2309.07964v2`, Section 3)

Repaired single-block lower-bound graph `H(m, M)` (`m ≥ 2` chords, `M` parallel length-`2`
spine paths per step) and the half-arc fault lower bounds used to construct multi-`k`
lower-bound graphs.

## Main declarations

- `Papers.arxiv_2309_07964.blockHeight`, `Papers.arxiv_2309_07964.blockSpineLen`, and
  `Papers.arxiv_2309_07964.blockMidIdx`: height `h = (m + 1) / 2 + 1`, spine length
  `2 ^ (h + 1) - 1`, and midpoint index `2 ^ h - 1`.
- `Papers.arxiv_2309_07964.blockGraph`: repaired block gadget `H(m, M)` on `BlockVert m M`.
- `Papers.arxiv_2309_07964.blockChordSet`: the `m`-element fault set of all chords in `H(m, M)`.
- `Papers.arxiv_2309_07964.block_left_faults_ge` and
  `Papers.arxiv_2309_07964.block_right_faults_ge`: any fault set `F'` (`F'.card < M`) for which
  a walk across the left or right half-arc of `H(m, M)` remains shortest must contain at least
  `m - 1` chords of `H(m, M)`.

## Source correspondence

Corresponds to the single-block gadget `G_f` in `main.tex`
(`arXiv:2309.07964v2`, Section 3, `\label{2subpath}` and `\label{lem:halfarc}`).

## Formalization Notes

See `README.md#formalization-notes` for the indexing and spine-multiplicity repairs
incorporated into `blockGraph`.
-/

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section BlockGadget

/-- Height parameter `h = (m + 1) / 2 + 1` for the lower-bound block graph with `m` chords. -/
def blockHeight (m : ℕ) : ℕ := (m + 1) / 2 + 1

lemma blockHeight_def (m : ℕ) : blockHeight m = (m + 1) / 2 + 1 := rfl

lemma two_le_blockHeight {m : ℕ} (hm : 2 ≤ m) : 2 ≤ blockHeight m := by
  rw [blockHeight_def]
  omega

/-- Number of spine vertices `N = 2 ^ (h + 1) - 1` in the lower-bound block graph. -/
def blockSpineLen (m : ℕ) : ℕ := 2 ^ (blockHeight m + 1) - 1

lemma blockSpineLen_def (m : ℕ) : blockSpineLen m = 2 ^ (blockHeight m + 1) - 1 := rfl

/-- Zero-based spine midpoint index `2 ^ h - 1` (corresponding to `1`-based vertex `2 ^ h`). -/
def blockMidIdx (m : ℕ) : ℕ := 2 ^ blockHeight m - 1

lemma blockMidIdx_def (m : ℕ) : blockMidIdx m = 2 ^ blockHeight m - 1 := rfl

private lemma pow_two_ge_of_le {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) hab

private lemma pow_two_lt_of_lt {a b : ℕ} (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) hab

lemma eight_le_pow_blockHeight_succ {m : ℕ} (hm : 2 ≤ m) : 8 ≤ 2 ^ (blockHeight m + 1) :=
  calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (blockHeight m + 1) := pow_two_ge_of_le (by have := two_le_blockHeight hm; omega)

lemma seven_le_blockSpineLen {m : ℕ} (hm : 2 ≤ m) : 7 ≤ blockSpineLen m := by
  rw [blockSpineLen_def]
  have := eight_le_pow_blockHeight_succ hm
  omega

lemma blockMidIdx_lt_blockSpineLen (m : ℕ) :
    blockMidIdx m < blockSpineLen m := by
  rw [blockMidIdx_def, blockSpineLen_def]
  have h1 : 2 ^ blockHeight m < 2 ^ (blockHeight m + 1) := pow_two_lt_of_lt (by omega)
  have h2 : 1 ≤ 2 ^ blockHeight m := Nat.one_le_two_pow
  omega

lemma two_mul_blockMidIdx (m : ℕ) :
    2 * blockMidIdx m = blockSpineLen m - 1 := by
  rw [blockMidIdx_def, blockSpineLen_def]
  have h1 : 1 ≤ 2 ^ blockHeight m := Nat.one_le_two_pow
  have h2 : 2 ^ (blockHeight m + 1) = 2 * 2 ^ blockHeight m := by ring
  omega

/-- Vertex type of the lower-bound block graph `H(m, M)`: `Sum.inl i` are the `N` spine vertices
and `Sum.inr (i, r)` are the `M` parallel subdivision midpoints on each of the `N - 1` steps. -/
abbrev BlockVert (m M : ℕ) : Type :=
  Fin (blockSpineLen m) ⊕ (Fin (blockSpineLen m - 1) × Fin M)

/-- Ordered `(u, v)` spine index pair (`u < v`) for the `idx`-th chord (`idx : Fin m`) of `H(m, M)`:
the first `h - 1` indices encode `E₁` and the remaining `m - (h - 1)` encode `E₂`. -/
def blockChordPair (m : ℕ) (hm : 2 ≤ m) (idx : Fin m) :
    Fin (blockSpineLen m) × Fin (blockSpineLen m) :=
  let h := blockHeight m
  let num1 := h - 1
  if hlt : idx.1 < num1 then
    let c := idx.1
    (⟨2 ^ c - 1, by
      have hsp : blockSpineLen m = 2 ^ (blockHeight m + 1) - 1 := blockSpineLen_def m
      change blockSpineLen m = 2 ^ (h + 1) - 1 at hsp
      have hlt' : 2 ^ c < 2 ^ (h + 1) := pow_two_lt_of_lt (by omega)
      have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega⟩,
     ⟨2 ^ (h + 1) - 2 ^ (c + 2) - 1, by
      have hsp : blockSpineLen m = 2 ^ (blockHeight m + 1) - 1 := blockSpineLen_def m
      change blockSpineLen m = 2 ^ (h + 1) - 1 at hsp
      have hle : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [hsp, hpow]
      have hpos_c : 1 ≤ 2 ^ (c + 2) := Nat.one_le_two_pow
      have hA_le : 2 * 2 ^ h - 2 ^ (c + 2) ≤ 2 * 2 ^ h - 1 :=
        Nat.sub_le_sub_left hpos_c (2 * 2 ^ h)
      have hA_pos : 0 < 2 * 2 ^ h - 2 ^ (c + 2) := Nat.sub_pos_of_lt (by omega)
      exact lt_of_lt_of_le (Nat.sub_lt hA_pos Nat.zero_lt_one) hA_le⟩)
  else
    let c := (idx.1 - num1) + (if m % 2 = 0 then 0 else 1)
    (⟨2 ^ (c + 2) - 1, by
      have hsp : blockSpineLen m = 2 ^ (blockHeight m + 1) - 1 := blockSpineLen_def m
      change blockSpineLen m = 2 ^ (h + 1) - 1 at hsp
      have hh : h = (m + 1) / 2 + 1 := blockHeight_def m
      have h2 : 2 ≤ h := two_le_blockHeight hm
      have hcb : c ≤ h - 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [c, hm2] <;> omega
      have hle : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
      have hlt' : 2 ^ h < 2 ^ (h + 1) := pow_two_lt_of_lt (by omega)
      have hpos : 1 ≤ 2 ^ (c + 2) := Nat.one_le_two_pow
      omega⟩,
     ⟨2 ^ (h + 1) - 2 ^ c - 1, by
      have hsp : blockSpineLen m = 2 ^ (blockHeight m + 1) - 1 := blockSpineLen_def m
      change blockSpineLen m = 2 ^ (h + 1) - 1 at hsp
      have hh : h = (m + 1) / 2 + 1 := blockHeight_def m
      have h2 : 2 ≤ h := two_le_blockHeight hm
      have hcb : c ≤ h - 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [c, hm2] <;> omega
      have hle2 : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
      have hle3 : 2 ^ (h - 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [hsp, hpow]
      have hpos_c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have hA_le : 2 * 2 ^ h - 2 ^ c ≤ 2 * 2 ^ h - 1 := Nat.sub_le_sub_left hpos_c (2 * 2 ^ h)
      have hA_pos : 0 < 2 * 2 ^ h - 2 ^ c := Nat.sub_pos_of_lt (by omega)
      exact lt_of_lt_of_le (Nat.sub_lt hA_pos Nat.zero_lt_one) hA_le⟩)

lemma blockChordPair_fst_lt_snd (m : ℕ) (hm : 2 ≤ m) (idx : Fin m) :
    (blockChordPair m hm idx).1.1 < (blockChordPair m hm idx).2.1 := by
  dsimp only [blockChordPair]
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hh_def : h = (m + 1) / 2 + 1 := hh ▸ blockHeight_def m
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  split_ifs with hlt hm2
  · set c := idx.1
    have hlt' : c + 1 < h := by omega
    have h1 : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
    have h2 : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have h3 : 2 ^ (h - 2) < 2 ^ h := pow_two_lt_of_lt (by omega)
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hpos1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    change 2 ^ c - 1 < 2 ^ (blockHeight m + 1) - 2 ^ (c + 2) - 1
    rw [hh, hpow]
    omega
  · set c := idx.1 - (blockHeight m - 1) + 0
    have hcb : c ≤ h - 2 := by omega
    have h1 : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have h2 : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
    have h3 : 2 ^ (h - 2) < 2 ^ h := pow_two_lt_of_lt (by omega)
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hpos1 : 1 ≤ 2 ^ (c + 2) := Nat.one_le_two_pow
    change 2 ^ (c + 2) - 1 < 2 ^ (blockHeight m + 1) - 2 ^ c - 1
    rw [hh, hpow]
    omega
  · set c := idx.1 - (blockHeight m - 1) + 1
    have hcb : c ≤ h - 2 := by omega
    have h1 : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have h2 : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
    have h3 : 2 ^ (h - 2) < 2 ^ h := pow_two_lt_of_lt (by omega)
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hpos1 : 1 ≤ 2 ^ (c + 2) := Nat.one_le_two_pow
    change 2 ^ (c + 2) - 1 < 2 ^ (blockHeight m + 1) - 2 ^ c - 1
    rw [hh, hpow]
    omega

lemma blockChordPair_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (blockChordPair m hm) := by
  intro idx₁ idx₂ heq
  have hfst := congrArg (fun p ↦ p.1.1) heq
  have hsnd := congrArg (fun p ↦ p.2.1) heq
  dsimp only [blockChordPair] at hfst hsnd
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hh_def : h = (m + 1) / 2 + 1 := hh ▸ blockHeight_def m
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  by_cases h1 : idx₁.1 < blockHeight m - 1 <;> by_cases h2 : idx₂.1 < blockHeight m - 1
  · simp only [h1, ↓reduceDIte, h2] at hfst
    have hpos1 : 1 ≤ 2 ^ idx₁.1 := Nat.one_le_two_pow
    have hpos2 : 1 ≤ 2 ^ idx₂.1 := Nat.one_le_two_pow
    have hpow : 2 ^ idx₁.1 = 2 ^ idx₂.1 := by omega
    exact Fin.ext (Nat.pow_right_injective (by omega) hpow)
  · simp only [h1, ↓reduceDIte, h2] at hfst hsnd
    set c₁ := idx₁.1
    obtain ⟨c₂, hc₂_eq⟩ :
        ∃ c₂, (idx₂.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) = c₂ := ⟨_, rfl⟩
    have hc₁ : c₁ + 1 < h := by omega
    have hc₂ : c₂ ≤ h - 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [← hc₂_eq, hm2] <;> omega
    have hle1 : 2 ^ (c₁ + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have hle2 : 2 ^ c₂ ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have hpowh : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hp1 : 1 ≤ 2 ^ c₁ := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ (c₂ + 2) := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
      simp only [hm2, Nat.one_ne_zero, ↓reduceIte, Nat.add_zero] at hfst hsnd hc₂_eq
    · rw [hc₂_eq] at hfst hsnd
      rw [hh, hpowh] at hsnd
      have hfa : 2 ^ c₁ = 2 ^ (c₂ + 2) := by omega
      have hfb : 2 ^ (c₁ + 2) = 2 ^ c₂ := by omega
      have hc_eq1 : c₁ = c₂ + 2 := Nat.pow_right_injective (by omega) hfa
      have hc_eq2 : c₁ + 2 = c₂ := Nat.pow_right_injective (by omega) hfb
      omega
    · rw [hc₂_eq] at hfst hsnd
      rw [hh, hpowh] at hsnd
      have hfa : 2 ^ c₁ = 2 ^ (c₂ + 2) := by omega
      have hfb : 2 ^ (c₁ + 2) = 2 ^ c₂ := by omega
      have hc_eq1 : c₁ = c₂ + 2 := Nat.pow_right_injective (by omega) hfa
      have hc_eq2 : c₁ + 2 = c₂ := Nat.pow_right_injective (by omega) hfb
      omega
  · simp only [h1, ↓reduceDIte, h2] at hfst hsnd
    obtain ⟨c₁, hc₁_eq⟩ :
        ∃ c₁, (idx₁.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) = c₁ := ⟨_, rfl⟩
    set c₂ := idx₂.1
    have hc₁ : c₁ ≤ h - 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [← hc₁_eq, hm2] <;> omega
    have hc₂ : c₂ + 1 < h := by omega
    have hle1 : 2 ^ c₁ ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have hle2 : 2 ^ (c₂ + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
    have hpowh : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hp1 : 1 ≤ 2 ^ (c₁ + 2) := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
      simp only [hm2, Nat.one_ne_zero, ↓reduceIte, Nat.add_zero] at hfst hsnd hc₁_eq
    · rw [hc₁_eq] at hfst hsnd
      rw [hh, hpowh] at hsnd
      have hfa : 2 ^ (c₁ + 2) = 2 ^ c₂ := by omega
      have hfb : 2 ^ c₁ = 2 ^ (c₂ + 2) := by omega
      have hc_eq1 : c₁ + 2 = c₂ := Nat.pow_right_injective (by omega) hfa
      have hc_eq2 : c₁ = c₂ + 2 := Nat.pow_right_injective (by omega) hfb
      omega
    · rw [hc₁_eq] at hfst hsnd
      rw [hh, hpowh] at hsnd
      have hfa : 2 ^ (c₁ + 2) = 2 ^ c₂ := by omega
      have hfb : 2 ^ c₁ = 2 ^ (c₂ + 2) := by omega
      have hc_eq1 : c₁ + 2 = c₂ := Nat.pow_right_injective (by omega) hfa
      have hc_eq2 : c₁ = c₂ + 2 := Nat.pow_right_injective (by omega) hfb
      omega
  · simp only [h1, ↓reduceDIte, h2] at hfst
    obtain ⟨c₁, hc₁_eq⟩ :
        ∃ c₁, (idx₁.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) = c₁ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂_eq⟩ :
        ∃ c₂, (idx₂.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) = c₂ := ⟨_, rfl⟩
    have hp1 : 1 ≤ 2 ^ (c₁ + 2) := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ (c₂ + 2) := Nat.one_le_two_pow
    have hp1_2 :
        2 ^ ((idx₁.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) + 2) = 2 ^ (c₁ + 2) :=
      congrArg (fun t ↦ 2 ^ (t + 2)) hc₁_eq
    have hp2_2 :
        2 ^ ((idx₂.1 - (blockHeight m - 1)) + (if m % 2 = 0 then 0 else 1) + 2) = 2 ^ (c₂ + 2) :=
      congrArg (fun t ↦ 2 ^ (t + 2)) hc₂_eq
    rw [hp1_2, hp2_2] at hfst
    have hpow : 2 ^ (c₁ + 2) = 2 ^ (c₂ + 2) := by omega
    have hc_eq : c₁ + 2 = c₂ + 2 := Nat.pow_right_injective (by omega) hpow
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
      simp only [hm2, ↓reduceIte, add_zero] at hc₁_eq hc₂_eq <;>
      exact Fin.ext (by omega)

/-- Edge in `BlockVert m M` corresponding to chord index `idx : Fin m`. -/
def blockChordEdge (m M : ℕ) (hm : 2 ≤ m) (idx : Fin m) : Sym2 (BlockVert m M) :=
  let p := blockChordPair m hm idx
  s(Sum.inl p.1, Sum.inl p.2)

lemma blockChordEdge_injective (m M : ℕ) (hm : 2 ≤ m) :
    Function.Injective (blockChordEdge m M hm) := by
  intro idx₁ idx₂ h
  dsimp only [blockChordEdge] at h
  have h1 := blockChordPair_fst_lt_snd m hm idx₁
  have h2 := blockChordPair_fst_lt_snd m hm idx₂
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : (blockChordPair m hm idx₁).1 = (blockChordPair m hm idx₂).1 := Sum.inl.inj ha
    have hb' : (blockChordPair m hm idx₁).2 = (blockChordPair m hm idx₂).2 := Sum.inl.inj hb
    exact blockChordPair_injective m hm (Prod.ext ha' hb')
  · have ha' : (blockChordPair m hm idx₁).1 = (blockChordPair m hm idx₂).2 := Sum.inl.inj ha
    have hb' : (blockChordPair m hm idx₁).2 = (blockChordPair m hm idx₂).1 := Sum.inl.inj hb
    omega

/-- Adjacency predicate for the lower-bound block graph `H(m, M)`:
parallel length-`2` spine paths `spine i — mid i r — spine (i + 1)` together with the `m` chords. -/
def blockAdj (m M : ℕ) (hm : 2 ≤ m) (x y : BlockVert m M) : Prop :=
  (∃ (i : Fin (blockSpineLen m - 1)) (r : Fin M),
    ((x = Sum.inl ⟨i.1, by omega⟩ ∧ y = Sum.inr (i, r)) ∨
     (x = Sum.inr (i, r) ∧ y = Sum.inl ⟨i.1, by omega⟩) ∨
     (x = Sum.inl ⟨i.1 + 1, by omega⟩ ∧ y = Sum.inr (i, r)) ∨
     (x = Sum.inr (i, r) ∧ y = Sum.inl ⟨i.1 + 1, by omega⟩))) ∨
  (∃ idx : Fin m, s(x, y) = blockChordEdge m M hm idx)

/-- The repaired block graph `H(m, M)` on `BlockVert m M` (`m ≥ 2`, `M ≥ 1`). -/
def blockGraph (m M : ℕ) (hm : 2 ≤ m) : SimpleGraph (BlockVert m M) where
  Adj := blockAdj m M hm
  symm := ⟨by
    intro x y h
    rcases h with ⟨i, r, h1 | h2 | h3 | h4⟩ | ⟨idx, h⟩
    · exact Or.inl ⟨i, r, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩
    · exact Or.inl ⟨i, r, Or.inl ⟨h2.2, h2.1⟩⟩
    · exact Or.inl ⟨i, r, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩
    · exact Or.inl ⟨i, r, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩
    · exact Or.inr ⟨idx, by rw [Sym2.eq_swap]; exact h⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨i, r, h1 | h2 | h3 | h4⟩ | ⟨idx, h⟩
    · rw [h1.1] at h1; cases h1.2
    · rw [h2.1] at h2; cases h2.2
    · rw [h3.1] at h3; cases h3.2
    · rw [h4.1] at h4; cases h4.2
    · dsimp only [blockChordEdge] at h
      have hlt := blockChordPair_fst_lt_snd m hm idx
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (blockChordPair m hm idx).1 = (blockChordPair m hm idx).2 :=
          Sum.inl.inj (h1.symm.trans h2)
        omega
      · have h1' : (blockChordPair m hm idx).2 = (blockChordPair m hm idx).1 :=
          Sum.inl.inj (h1.symm.trans h2)
        omega⟩

lemma blockGraph_adj_spine_left {m M : ℕ} (hm : 2 ≤ m)
    (i : Fin (blockSpineLen m - 1)) (r : Fin M) :
    (blockGraph m M hm).Adj (Sum.inl ⟨i.1, by omega⟩) (Sum.inr (i, r)) :=
  Or.inl ⟨i, r, Or.inl ⟨rfl, rfl⟩⟩

lemma blockGraph_adj_spine_right {m M : ℕ} (hm : 2 ≤ m)
    (i : Fin (blockSpineLen m - 1)) (r : Fin M) :
    (blockGraph m M hm).Adj (Sum.inr (i, r)) (Sum.inl ⟨i.1 + 1, by omega⟩) :=
  Or.inl ⟨i, r, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

lemma blockGraph_adj_chord {m M : ℕ} (hm : 2 ≤ m) (idx : Fin m) :
    (blockGraph m M hm).Adj
      (Sum.inl (blockChordPair m hm idx).1) (Sum.inl (blockChordPair m hm idx).2) :=
  Or.inr ⟨idx, rfl⟩

/-- The `m`-element fault set of all chords in `blockGraph m M`. -/
def blockChordSet (m M : ℕ) (hm : 2 ≤ m) : Finset (Sym2 (BlockVert m M)) :=
  Finset.univ.image (blockChordEdge m M hm)

lemma blockChordSet_def (m M : ℕ) (hm : 2 ≤ m) :
    blockChordSet m M hm = Finset.univ.image (blockChordEdge m M hm) := rfl

lemma card_blockChordSet (m M : ℕ) (hm : 2 ≤ m) :
    (blockChordSet m M hm).card = m := by
  rw [blockChordSet, Finset.card_image_of_injective _ (blockChordEdge_injective m M hm),
    Finset.card_fin]

end BlockGadget

section BlockShortcuts

private lemma exists_surviving_step_walk {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    (i : Fin (blockSpineLen m - 1)) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨i.1 + 1, by omega⟩),
      w.length = 2 := by
  classical
  let hit : Sym2 (BlockVert m M) → Finset (Fin M) := fun e ↦
    Finset.univ.filter fun r ↦
      e = s(Sum.inl ⟨i.1, by omega⟩, Sum.inr (i, r)) ∨
      e = s(Sum.inr (i, r), Sum.inl ⟨i.1 + 1, by omega⟩)
  have hcard1 : ∀ e, (hit e).card ≤ 1 := fun e ↦ by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg Prod.snd (Sum.inr.inj h2)
    · cases h1
    · cases h1
    · exact congrArg Prod.snd (Sum.inr.inj h2)
    · cases h1
    · exact congrArg Prod.snd (Sum.inr.inj h1)
    · exact congrArg Prod.snd (Sum.inr.inj h1)
    · cases h1
  have hlt : (F'.biUnion hit).card < (Finset.univ : Finset (Fin M)).card := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans ?_) (by simpa using hM)
    simpa using Finset.sum_le_sum fun e (_ : e ∈ F') ↦ hcard1 e
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have h1 : s(Sum.inl ⟨i.1, by omega⟩, Sum.inr (i, r)) ∉ (F' : Set (Sym2 (BlockVert m M))) :=
    fun hmem ↦ hr (Finset.mem_biUnion.mpr ⟨_, hmem, by simp [hit]⟩)
  have h2 : s(Sum.inr (i, r), Sum.inl ⟨i.1 + 1, by omega⟩) ∉ (F' : Set (Sym2 (BlockVert m M))) :=
    fun hmem ↦ hr (Finset.mem_biUnion.mpr ⟨_, hmem, by simp [hit]⟩)
  have hadj1 : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨i.1, by omega⟩) (Sum.inr (i, r)) :=
    (SimpleGraph.deleteEdges_adj).mpr ⟨blockGraph_adj_spine_left hm i r, h1⟩
  have hadj2 : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inr (i, r)) (Sum.inl ⟨i.1 + 1, by omega⟩) :=
    (SimpleGraph.deleteEdges_adj).mpr ⟨blockGraph_adj_spine_right hm i r, h2⟩
  exact ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), rfl⟩

private lemma exists_surviving_spine_walk_of_le {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M) :
    ∀ d a b : ℕ, b - a = d → (hab : a ≤ b) → (hb : b < blockSpineLen m) →
      ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
          (Sum.inl ⟨a, by omega⟩) (Sum.inl ⟨b, hb⟩),
        w.length = 2 * (b - a)
  | 0, a, b, hd, hab, hb => by
    have heq : a = b := by omega
    subst heq
    exact ⟨Walk.nil, by simp⟩
  | d + 1, a, b, hd, hab, hb => by
    have hab1 : a + 1 ≤ b := by omega
    obtain ⟨w₁, hw₁⟩ := exists_surviving_step_walk hm F' hM ⟨a, by omega⟩
    obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_of_le hm F' hM d (a + 1) b (by omega) hab1 hb
    exact ⟨w₁.append w₂, by rw [Walk.length_append, hw₁, hw₂]; omega⟩

private lemma exists_surviving_spine_walk_le {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    {a b : ℕ} (hab : a ≤ b) (hb : b < blockSpineLen m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨a, by omega⟩) (Sum.inl ⟨b, hb⟩),
      w.length = 2 * (b - a) :=
  exists_surviving_spine_walk_of_le hm F' hM (b - a) a b rfl hab hb

private lemma exists_surviving_spine_walk_ge {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    {a b : ℕ} (hba : b ≤ a) (ha : a < blockSpineLen m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, by omega⟩),
      w.length = 2 * (a - b) := by
  obtain ⟨w, hw⟩ := exists_surviving_spine_walk_of_le hm F' hM (a - b) b a rfl hba ha
  exact ⟨w.reverse, by simp [hw]⟩

private lemma chord1_lt_m {m c : ℕ} (hc : c + 1 < blockHeight m) : c < m := by
  have hh : blockHeight m = (m + 1) / 2 + 1 := blockHeight_def m
  omega

private lemma chord2_lt_m {m c : ℕ} (hm : 2 ≤ m) (hc : c + 1 < blockHeight m) :
    (blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)) < m := by
  have hh : blockHeight m = (m + 1) / 2 + 1 := blockHeight_def m
  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2] <;> omega

private lemma blockChordPair_left {m : ℕ} (hm : 2 ≤ m) (c : ℕ) (hc : c + 1 < blockHeight m) :
    let h := blockHeight m
    ∃ h1 : 2 ^ c - 1 < blockSpineLen m,
    ∃ h2 : 2 ^ (h + 1) - 2 ^ (c + 2) - 1 < blockSpineLen m,
      blockChordPair m hm ⟨c, chord1_lt_m hc⟩ =
        (⟨2 ^ c - 1, h1⟩, ⟨2 ^ (h + 1) - 2 ^ (c + 2) - 1, h2⟩) := by
  intro h
  have hlt : (⟨c, chord1_lt_m hc⟩ : Fin m).1 < h - 1 := by simp [h]; omega
  have h1 : 2 ^ c - 1 < blockSpineLen m := by
    have := (blockChordPair m hm ⟨c, chord1_lt_m hc⟩).1.2
    simpa [blockChordPair, hlt, h] using this
  have h2 : 2 ^ (h + 1) - 2 ^ (c + 2) - 1 < blockSpineLen m := by
    have := (blockChordPair m hm ⟨c, chord1_lt_m hc⟩).2.2
    simpa [blockChordPair, hlt, h] using this
  refine ⟨h1, h2, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp [blockChordPair, hlt, h]

private lemma blockChordPair_right {m : ℕ} (hm : 2 ≤ m) (c : ℕ)
    (hc_lo : (if m % 2 = 0 then 0 else 1) ≤ c) (hc : c + 1 < blockHeight m) :
    let h := blockHeight m
    let idx : Fin m := ⟨(h - 1) + (c - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hc⟩
    ∃ h1 : 2 ^ (c + 2) - 1 < blockSpineLen m,
    ∃ h2 : 2 ^ (h + 1) - 2 ^ c - 1 < blockSpineLen m,
      blockChordPair m hm idx =
        (⟨2 ^ (c + 2) - 1, h1⟩, ⟨2 ^ (h + 1) - 2 ^ c - 1, h2⟩) := by
  intro h idx
  have hnlt : ¬ idx.1 < h - 1 := by simp [idx, h]
  have hceq : (idx.1 - (h - 1)) + (if m % 2 = 0 then 0 else 1) = c := by simp [idx, h]; omega
  have h1 : 2 ^ (c + 2) - 1 < blockSpineLen m := by
    have := (blockChordPair m hm idx).1.2
    simpa [blockChordPair, hnlt, h, hceq] using this
  have h2 : 2 ^ (h + 1) - 2 ^ c - 1 < blockSpineLen m := by
    have := (blockChordPair m hm idx).2.2
    simpa [blockChordPair, hnlt, h, hceq] using this
  refine ⟨h1, h2, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp [blockChordPair, hnlt, h, hceq]

private lemma chord1_notMem_shortcut_left {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    (c : ℕ) (hc : c + 1 < blockHeight m)
    (hnot : blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∉ F')
    {x : ℕ} (hxm : blockMidIdx m ≤ x) (hx : x < blockSpineLen m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨0, by have := seven_le_blockSpineLen hm; omega⟩) (Sum.inl ⟨x, hx⟩),
      w.length + 7 ≤ 2 * (x + 1) := by
  obtain ⟨hu1_lt, hu2_lt, hpair⟩ := blockChordPair_left hm c hc
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hc_h : c + 1 < h := hh ▸ hc
  set u1 := 2 ^ c - 1
  set u2 := 2 ^ (h + 1) - 2 ^ (c + 2) - 1
  have hu2_lt' : u2 < blockSpineLen m := by dsimp only [u2]; rw [← hh]; exact hu2_lt
  have hpair' : blockChordPair m hm ⟨c, chord1_lt_m hc⟩ = (⟨u1, hu1_lt⟩, ⟨u2, hu2_lt'⟩) := by
    subst hh
    exact hpair
  have hadj_raw : (blockGraph m M hm).Adj (Sum.inl ⟨u1, hu1_lt⟩) (Sum.inl ⟨u2, hu2_lt'⟩) := by
    have hraw := blockGraph_adj_chord (M := M) hm ⟨c, chord1_lt_m hc⟩
    rwa [hpair'] at hraw
  have hadj : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨u1, hu1_lt⟩) (Sum.inl ⟨u2, hu2_lt'⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadj_raw, ?_⟩
    simpa [blockChordEdge, hpair'] using hnot
  obtain ⟨w₁, hw₁⟩ := exists_surviving_spine_walk_le hm F' hM (Nat.zero_le u1) hu1_lt
  have hmid : blockMidIdx m = 2 ^ h - 1 := by rw [blockMidIdx_def, hh]
  have hsp : blockSpineLen m = 2 ^ (h + 1) - 1 := by rw [blockSpineLen_def, hh]
  have hxm' : 2 ^ h - 1 ≤ x := by rw [← hmid]; exact hxm
  have hpos_c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hpow_c2 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
  have hpow_h : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hle_c2 : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
  have hle_c : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
  have hpow_hm2 : 2 ^ h = 4 * 2 ^ (h - 2) := by
    have h2 : 2 ≤ h := hh ▸ two_le_blockHeight hm
    calc
      2 ^ h = 2 ^ ((h - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (h - 2) := by ring
  by_cases hux : u2 ≤ x
  · obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_le hm F' hM hux hx
    refine ⟨w₁.append (Walk.cons hadj w₂), ?_⟩
    rw [Walk.length_append, Walk.length_cons, hw₁, hw₂]
    omega
  · obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_ge hm F' hM (by omega : x ≤ u2) hu2_lt'
    refine ⟨w₁.append (Walk.cons hadj w₂), ?_⟩
    rw [Walk.length_append, Walk.length_cons, hw₁, hw₂]
    omega

private lemma chord2_two_notMem_shortcut_left {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    (a b : ℕ) (hab : a < b) (ha_lo : (if m % 2 = 0 then 0 else 1) ≤ a)
    (hb : b + 1 < blockHeight m)
    (hnot_a : blockChordEdge m M hm
      ⟨(blockHeight m - 1) + (a - (if m % 2 = 0 then 0 else 1)),
        chord2_lt_m hm (by omega)⟩ ∉ F')
    (hnot_b : blockChordEdge m M hm
      ⟨(blockHeight m - 1) + (b - (if m % 2 = 0 then 0 else 1)),
        chord2_lt_m hm hb⟩ ∉ F')
    {x : ℕ} (hxm : blockMidIdx m ≤ x) (hx : x < blockSpineLen m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨0, by have := seven_le_blockSpineLen hm; omega⟩) (Sum.inl ⟨x, hx⟩),
      w.length + 6 ≤ 2 * (x + 1) := by
  obtain ⟨hua1_lt, hua2_lt, hpair_a⟩ := blockChordPair_right hm a ha_lo (by omega)
  obtain ⟨hub1_lt, hub2_lt, hpair_b⟩ := blockChordPair_right hm b (by omega) hb
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hb_h : b + 1 < h := hh ▸ hb
  set ua1 := 2 ^ (a + 2) - 1
  set ua2 := 2 ^ (h + 1) - 2 ^ a - 1
  set ub1 := 2 ^ (b + 2) - 1
  set ub2 := 2 ^ (h + 1) - 2 ^ b - 1
  have hua2_lt' : ua2 < blockSpineLen m := by dsimp only [ua2]; rw [← hh]; exact hua2_lt
  have hub2_lt' : ub2 < blockSpineLen m := by dsimp only [ub2]; rw [← hh]; exact hub2_lt
  have hpair_a' : blockChordPair m hm
      ⟨(blockHeight m - 1) + (a - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm (by omega)⟩ =
      (⟨ua1, hua1_lt⟩, ⟨ua2, hua2_lt'⟩) := by
    subst hh
    exact hpair_a
  have hpair_b' : blockChordPair m hm
      ⟨(blockHeight m - 1) + (b - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hb⟩ =
      (⟨ub1, hub1_lt⟩, ⟨ub2, hub2_lt'⟩) := by
    subst hh
    exact hpair_b
  have hadja_raw : (blockGraph m M hm).Adj (Sum.inl ⟨ua1, hua1_lt⟩) (Sum.inl ⟨ua2, hua2_lt'⟩) := by
    have hraw := blockGraph_adj_chord (M := M) hm
      ⟨(blockHeight m - 1) + (a - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm (by omega)⟩
    rwa [hpair_a'] at hraw
  have hadjb_raw : (blockGraph m M hm).Adj (Sum.inl ⟨ub2, hub2_lt'⟩) (Sum.inl ⟨ub1, hub1_lt⟩) := by
    have hraw := (blockGraph_adj_chord (M := M) hm
      ⟨(blockHeight m - 1) + (b - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hb⟩).symm
    rwa [hpair_b'] at hraw
  have hadja : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨ua1, hua1_lt⟩) (Sum.inl ⟨ua2, hua2_lt'⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadja_raw, ?_⟩
    simpa [blockChordEdge, hpair_a'] using hnot_a
  have hadjb : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨ub2, hub2_lt'⟩) (Sum.inl ⟨ub1, hub1_lt⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadjb_raw, ?_⟩
    rw [Sym2.eq_swap]
    simpa [blockChordEdge, hpair_b'] using hnot_b
  have hmid : blockMidIdx m = 2 ^ h - 1 := by rw [blockMidIdx_def, hh]
  have hsp : blockSpineLen m = 2 ^ (h + 1) - 1 := by rw [blockSpineLen_def, hh]
  have hxm' : 2 ^ h - 1 ≤ x := by rw [← hmid]; exact hxm
  have hpos_a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hpos_b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hpow_a2 : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
  have hpow_b2 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  have hlt_ab : 2 ^ a < 2 ^ b := pow_two_lt_of_lt hab
  have hle_b2 : 2 ^ (b + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
  have hle_a : 2 ^ a ≤ 2 ^ h := pow_two_ge_of_le (by omega)
  have hle_b : 2 ^ b ≤ 2 ^ h := pow_two_ge_of_le (by omega)
  have hpow_h : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  obtain ⟨w₁, hw₁⟩ := exists_surviving_spine_walk_le hm F' hM (Nat.zero_le ua1) hua1_lt
  obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_ge hm F' hM (by omega : ub2 ≤ ua2) hua2_lt'
  obtain ⟨w₃, hw₃⟩ := exists_surviving_spine_walk_le hm F' hM (by omega : ub1 ≤ x) hx
  refine ⟨w₁.append (Walk.cons hadja (w₂.append (Walk.cons hadjb w₃))), ?_⟩
  rw [Walk.length_append, Walk.length_cons, Walk.length_append, Walk.length_cons, hw₁, hw₂, hw₃]
  omega

private lemma chord2_notMem_shortcut_right {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    (c : ℕ) (hc_lo : (if m % 2 = 0 then 0 else 1) ≤ c) (hc : c + 1 < blockHeight m)
    (hnot : blockChordEdge m M hm
      ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)),
        chord2_lt_m hm hc⟩ ∉ F')
    {x : ℕ} (hxm : x ≤ blockMidIdx m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨x, lt_of_le_of_lt hxm (blockMidIdx_lt_blockSpineLen m)⟩)
        (Sum.inl ⟨blockSpineLen m - 1, by have := seven_le_blockSpineLen hm; omega⟩),
      w.length + 7 ≤ 2 * (blockSpineLen m - x) := by
  obtain ⟨hu1_lt, hu2_lt, hpair⟩ := blockChordPair_right hm c hc_lo hc
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hc_h : c + 1 < h := hh ▸ hc
  set u1 := 2 ^ (c + 2) - 1
  set u2 := 2 ^ (h + 1) - 2 ^ c - 1
  have hu2_lt' : u2 < blockSpineLen m := by dsimp only [u2]; rw [← hh]; exact hu2_lt
  have hpair' : blockChordPair m hm
      ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hc⟩ =
      (⟨u1, hu1_lt⟩, ⟨u2, hu2_lt'⟩) := by
    subst hh
    exact hpair
  have hend_lt : blockSpineLen m - 1 < blockSpineLen m := by
    have := seven_le_blockSpineLen hm; omega
  have hadj_raw : (blockGraph m M hm).Adj (Sum.inl ⟨u1, hu1_lt⟩) (Sum.inl ⟨u2, hu2_lt'⟩) := by
    have hraw := blockGraph_adj_chord (M := M) hm
      ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hc⟩
    rwa [hpair'] at hraw
  have hadj : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨u1, hu1_lt⟩) (Sum.inl ⟨u2, hu2_lt'⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadj_raw, ?_⟩
    simpa [blockChordEdge, hpair'] using hnot
  have hmid : blockMidIdx m = 2 ^ h - 1 := by rw [blockMidIdx_def, hh]
  have hsp : blockSpineLen m = 2 ^ (h + 1) - 1 := by rw [blockSpineLen_def, hh]
  have hxm' : x ≤ 2 ^ h - 1 := by rw [← hmid]; exact hxm
  have hpos_c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hpow_c2 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
  have hpow_h : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hle_c2 : 2 ^ (c + 2) ≤ 2 ^ h := pow_two_ge_of_le (by omega)
  have hle_c : 2 ^ c ≤ 2 ^ (h - 2) := pow_two_ge_of_le (by omega)
  have hpow_hm2 : 2 ^ h = 4 * 2 ^ (h - 2) := by
    have h2 : 2 ≤ h := hh ▸ two_le_blockHeight hm
    calc
      2 ^ h = 2 ^ ((h - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (h - 2) := by ring
  obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_le hm F' hM
    (by omega : u2 ≤ blockSpineLen m - 1) hend_lt
  by_cases hxu : x ≤ u1
  · obtain ⟨w₁, hw₁⟩ := exists_surviving_spine_walk_le hm F' hM hxu hu1_lt
    refine ⟨w₁.append (Walk.cons hadj w₂), ?_⟩
    rw [Walk.length_append, Walk.length_cons, hw₁, hw₂, hsp]
    omega
  · obtain ⟨w₁, hw₁⟩ := exists_surviving_spine_walk_ge hm F' hM (by omega : u1 ≤ x)
      (lt_of_le_of_lt hxm (blockMidIdx_lt_blockSpineLen m))
    refine ⟨w₁.append (Walk.cons hadj w₂), ?_⟩
    rw [Walk.length_append, Walk.length_cons, hw₁, hw₂, hsp]
    omega

private lemma chord1_two_notMem_shortcut_right {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    (a b : ℕ) (hab : a < b) (hb : b + 1 < blockHeight m)
    (hnot_a : blockChordEdge m M hm ⟨a, chord1_lt_m (by omega)⟩ ∉ F')
    (hnot_b : blockChordEdge m M hm ⟨b, chord1_lt_m hb⟩ ∉ F')
    {x : ℕ} (hxm : x ≤ blockMidIdx m) :
    ∃ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
        (Sum.inl ⟨x, lt_of_le_of_lt hxm (blockMidIdx_lt_blockSpineLen m)⟩)
        (Sum.inl ⟨blockSpineLen m - 1, by have := seven_le_blockSpineLen hm; omega⟩),
      w.length + 6 ≤ 2 * (blockSpineLen m - x) := by
  obtain ⟨hua1_lt, hua2_lt, hpair_a⟩ := blockChordPair_left hm a (by omega)
  obtain ⟨hub1_lt, hub2_lt, hpair_b⟩ := blockChordPair_left hm b hb
  obtain ⟨h, hh⟩ : ∃ h, blockHeight m = h := ⟨blockHeight m, rfl⟩
  have hb_h : b + 1 < h := hh ▸ hb
  set ua1 := 2 ^ a - 1
  set ua2 := 2 ^ (h + 1) - 2 ^ (a + 2) - 1
  set ub1 := 2 ^ b - 1
  set ub2 := 2 ^ (h + 1) - 2 ^ (b + 2) - 1
  have hua2_lt' : ua2 < blockSpineLen m := by dsimp only [ua2]; rw [← hh]; exact hua2_lt
  have hub2_lt' : ub2 < blockSpineLen m := by dsimp only [ub2]; rw [← hh]; exact hub2_lt
  have hpair_a' : blockChordPair m hm ⟨a, chord1_lt_m (by omega)⟩ =
      (⟨ua1, hua1_lt⟩, ⟨ua2, hua2_lt'⟩) := by
    subst hh
    exact hpair_a
  have hpair_b' : blockChordPair m hm ⟨b, chord1_lt_m hb⟩ =
      (⟨ub1, hub1_lt⟩, ⟨ub2, hub2_lt'⟩) := by
    subst hh
    exact hpair_b
  have hend_lt : blockSpineLen m - 1 < blockSpineLen m := by
    have := seven_le_blockSpineLen hm; omega
  have hadjb_raw : (blockGraph m M hm).Adj (Sum.inl ⟨ub2, hub2_lt'⟩) (Sum.inl ⟨ub1, hub1_lt⟩) := by
    have hraw := (blockGraph_adj_chord (M := M) hm ⟨b, chord1_lt_m hb⟩).symm
    rwa [hpair_b'] at hraw
  have hadja_raw : (blockGraph m M hm).Adj (Sum.inl ⟨ua1, hua1_lt⟩) (Sum.inl ⟨ua2, hua2_lt'⟩) := by
    have hraw := blockGraph_adj_chord (M := M) hm ⟨a, chord1_lt_m (by omega)⟩
    rwa [hpair_a'] at hraw
  have hadjb : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨ub2, hub2_lt'⟩) (Sum.inl ⟨ub1, hub1_lt⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadjb_raw, ?_⟩
    rw [Sym2.eq_swap]
    simpa [blockChordEdge, hpair_b'] using hnot_b
  have hadja : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Adj
      (Sum.inl ⟨ua1, hua1_lt⟩) (Sum.inl ⟨ua2, hua2_lt'⟩) := by
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨hadja_raw, ?_⟩
    simpa [blockChordEdge, hpair_a'] using hnot_a
  have hmid : blockMidIdx m = 2 ^ h - 1 := by rw [blockMidIdx_def, hh]
  have hsp : blockSpineLen m = 2 ^ (h + 1) - 1 := by rw [blockSpineLen_def, hh]
  have hxm' : x ≤ 2 ^ h - 1 := by rw [← hmid]; exact hxm
  have hpos_a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hpos_b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpos_h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hpow_a2 : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
  have hpow_b2 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  have hlt_ab : 2 ^ a < 2 ^ b := pow_two_lt_of_lt hab
  have hle_b2 : 4 * 2 ^ b ≤ 2 ^ h := hpow_b2 ▸ pow_two_ge_of_le (by omega)
  have hle_a2 : 4 * 2 ^ a ≤ 2 ^ h := hpow_a2 ▸ pow_two_ge_of_le (by omega)
  have hpow_h : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hua1_eq : ua1 = 2 ^ a - 1 := rfl
  have hua2_eq : ua2 = 2 * 2 ^ h - 4 * 2 ^ a - 1 := by dsimp only [ua2]; rw [hpow_h, hpow_a2]
  have hub1_eq : ub1 = 2 ^ b - 1 := rfl
  have hub2_eq : ub2 = 2 * 2 ^ h - 4 * 2 ^ b - 1 := by dsimp only [ub2]; rw [hpow_h, hpow_b2]
  have hx_ub2 : x ≤ ub2 := by omega
  have hua1_ub1 : ua1 ≤ ub1 := by omega
  have hua2_end : ua2 ≤ blockSpineLen m - 1 := by rw [hsp, hpow_h]; omega
  obtain ⟨w₁, hw₁⟩ := exists_surviving_spine_walk_le hm F' hM hx_ub2 hub2_lt'
  obtain ⟨w₂, hw₂⟩ := exists_surviving_spine_walk_ge hm F' hM hua1_ub1 hub1_lt
  obtain ⟨w₃, hw₃⟩ := exists_surviving_spine_walk_le hm F' hM hua2_end hend_lt
  refine ⟨w₁.append (Walk.cons hadjb (w₂.append (Walk.cons hadja w₃))), ?_⟩
  rw [Walk.length_append, Walk.length_cons, Walk.length_append, Walk.length_cons, hw₁, hw₂, hw₃,
    hsp, hpow_h, hua1_eq, hua2_eq, hub1_eq, hub2_eq]
  omega

private lemma block_left_chords_card_le {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M)))
    (h1 : ∀ (c : ℕ) (hc : c + 1 < blockHeight m),
      blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∈ F')
    (h2 : ∃ c₀, (if m % 2 = 0 then 0 else 1) ≤ c₀ ∧ c₀ + 1 < blockHeight m ∧
      ∀ (c : ℕ), (if m % 2 = 0 then 0 else 1) ≤ c → ∀ (hc : c + 1 < blockHeight m), c ≠ c₀ →
        blockChordEdge m M hm
          ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)),
            chord2_lt_m hm hc⟩ ∈ F') :
    m - 1 ≤ (F' ∩ blockChordSet m M hm).card := by
  classical
  obtain ⟨c₀, hc₀_lo, hc₀_hi, hc₀⟩ := h2
  let idx₀ : Fin m :=
    ⟨(blockHeight m - 1) + (c₀ - (if m % 2 = 0 then 0 else 1)), chord2_lt_m hm hc₀_hi⟩
  have hsub : (blockChordSet m M hm).erase (blockChordEdge m M hm idx₀) ⊆
      F' ∩ blockChordSet m M hm := by
    intro e he
    rw [Finset.mem_erase] at he
    have he_img : e ∈ Finset.univ.image (blockChordEdge m M hm) := by
      simpa [blockChordSet_def] using he.2
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he_img
    refine Finset.mem_inter.mpr ⟨?_, he.2⟩
    by_cases hlt : idx.1 < blockHeight m - 1
    · exact h1 idx.1 (by omega)
    · set base := if m % 2 = 0 then 0 else 1
      set c := (idx.1 - (blockHeight m - 1)) + base
      have hc_lo : base ≤ c := by omega
      have hh : blockHeight m = (m + 1) / 2 + 1 := blockHeight_def m
      have hc_hi : c + 1 < blockHeight m := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [base, c, hm2] <;> omega
      have hne : c ≠ c₀ := fun heq ↦ he.1 (congrArg (blockChordEdge m M hm) (Fin.ext (by
        dsimp [idx₀]; omega)))
      have heq_idx : idx = ⟨(blockHeight m - 1) + (c - base), chord2_lt_m hm hc_hi⟩ :=
        Fin.ext (by dsimp [c]; omega)
      rw [heq_idx]
      exact hc₀ c hc_lo hc_hi hne
  have hcard_er : m - 1 ≤ ((blockChordSet m M hm).erase (blockChordEdge m M hm idx₀)).card := by
    have hmem : blockChordEdge m M hm idx₀ ∈ blockChordSet m M hm := by
      rw [blockChordSet_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ idx₀)
    rw [Finset.card_erase_of_mem hmem, card_blockChordSet m M hm]
  exact hcard_er.trans (Finset.card_le_card hsub)

private lemma block_right_chords_card_le {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M)))
    (h2 : ∀ (c : ℕ), (if m % 2 = 0 then 0 else 1) ≤ c → ∀ (hc : c + 1 < blockHeight m),
      blockChordEdge m M hm
        ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)),
          chord2_lt_m hm hc⟩ ∈ F')
    (h1 : ∃ c₀, c₀ + 1 < blockHeight m ∧
      ∀ (c : ℕ) (hc : c + 1 < blockHeight m), c ≠ c₀ →
        blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∈ F') :
    m - 1 ≤ (F' ∩ blockChordSet m M hm).card := by
  classical
  obtain ⟨c₀, hc₀_hi, hc₀⟩ := h1
  let idx₀ : Fin m := ⟨c₀, chord1_lt_m hc₀_hi⟩
  have hsub : (blockChordSet m M hm).erase (blockChordEdge m M hm idx₀) ⊆
      F' ∩ blockChordSet m M hm := by
    intro e he
    rw [Finset.mem_erase] at he
    have he_img : e ∈ Finset.univ.image (blockChordEdge m M hm) := by
      simpa [blockChordSet_def] using he.2
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he_img
    refine Finset.mem_inter.mpr ⟨?_, he.2⟩
    by_cases hlt : idx.1 < blockHeight m - 1
    · have hne : idx.1 ≠ c₀ := fun heq ↦ he.1 (congrArg (blockChordEdge m M hm) (Fin.ext heq))
      exact hc₀ idx.1 (by omega) hne
    · set base := if m % 2 = 0 then 0 else 1
      set c := (idx.1 - (blockHeight m - 1)) + base
      have hc_lo : base ≤ c := by omega
      have hh : blockHeight m = (m + 1) / 2 + 1 := blockHeight_def m
      have hc_hi : c + 1 < blockHeight m := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [base, c, hm2] <;> omega
      have heq_idx : idx = ⟨(blockHeight m - 1) + (c - base), chord2_lt_m hm hc_hi⟩ :=
        Fin.ext (by dsimp [c]; omega)
      rw [heq_idx]
      exact h2 c hc_lo hc_hi
  have hcard_er : m - 1 ≤ ((blockChordSet m M hm).erase (blockChordEdge m M hm idx₀)).card := by
    have hmem : blockChordEdge m M hm idx₀ ∈ blockChordSet m M hm := by
      rw [blockChordSet_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ idx₀)
    rw [Finset.card_erase_of_mem hmem, card_blockChordSet m M hm]
  exact hcard_er.trans (Finset.card_le_card hsub)

lemma block_left_faults_ge {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    {x : ℕ} (hxm : blockMidIdx m ≤ x) (hx : x < blockSpineLen m)
    (hmin : ∀ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
      (Sum.inl ⟨0, by have := seven_le_blockSpineLen hm; omega⟩) (Sum.inl ⟨x, hx⟩),
      2 * x ≤ w.length) :
    m - 1 ≤ (F' ∩ blockChordSet m M hm).card := by
  have h1 : ∀ (c : ℕ) (hc : c + 1 < blockHeight m),
      blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∈ F' := by
    intro c hc
    by_contra hnot
    obtain ⟨w, hw⟩ := chord1_notMem_shortcut_left hm F' hM c hc hnot hxm hx
    have hle := hmin w
    omega
  have h2 : ∃ c₀, (if m % 2 = 0 then 0 else 1) ≤ c₀ ∧ c₀ + 1 < blockHeight m ∧
      ∀ (c : ℕ), (if m % 2 = 0 then 0 else 1) ≤ c → ∀ (hc : c + 1 < blockHeight m), c ≠ c₀ →
        blockChordEdge m M hm
          ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)),
            chord2_lt_m hm hc⟩ ∈ F' := by
    set base := if m % 2 = 0 then 0 else 1
    have hbase_lt : base + 1 < blockHeight m := by
      have hh := blockHeight_def m
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [base, hm2] <;> omega
    by_cases hex : ∃ c, base ≤ c ∧ ∃ hc : c + 1 < blockHeight m,
        blockChordEdge m M hm ⟨(blockHeight m - 1) + (c - base), chord2_lt_m hm hc⟩ ∉ F'
    · obtain ⟨c₀, hc₀_lo, hc₀_hi, hc₀_not⟩ := hex
      refine ⟨c₀, hc₀_lo, hc₀_hi, fun c hc_lo hc_hi hne ↦ ?_⟩
      by_contra hc_not
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨w, hw⟩ := chord2_two_notMem_shortcut_left hm F' hM c c₀ hlt hc_lo hc₀_hi
          hc_not hc₀_not hxm hx
        have hle := hmin w
        omega
      · obtain ⟨w, hw⟩ := chord2_two_notMem_shortcut_left hm F' hM c₀ c hgt hc₀_lo hc_hi
          hc₀_not hc_not hxm hx
        have hle := hmin w
        omega
    · push Not at hex
      exact ⟨base, le_rfl, hbase_lt, fun c hc_lo hc_hi _ ↦ hex c hc_lo hc_hi⟩
  exact block_left_chords_card_le hm F' h1 h2

lemma block_right_faults_ge {m M : ℕ} (hm : 2 ≤ m)
    (F' : Finset (Sym2 (BlockVert m M))) (hM : F'.card < M)
    {x : ℕ} (hxm : x ≤ blockMidIdx m)
    (hmin : ∀ w : ((blockGraph m M hm).deleteEdges (F' : Set (Sym2 (BlockVert m M)))).Walk
      (Sum.inl ⟨x, lt_of_le_of_lt hxm (blockMidIdx_lt_blockSpineLen m)⟩)
      (Sum.inl ⟨blockSpineLen m - 1, by have := seven_le_blockSpineLen hm; omega⟩),
      2 * (blockSpineLen m - 1 - x) ≤ w.length) :
    m - 1 ≤ (F' ∩ blockChordSet m M hm).card := by
  have h2 : ∀ (c : ℕ), (if m % 2 = 0 then 0 else 1) ≤ c → ∀ (hc : c + 1 < blockHeight m),
      blockChordEdge m M hm
        ⟨(blockHeight m - 1) + (c - (if m % 2 = 0 then 0 else 1)),
          chord2_lt_m hm hc⟩ ∈ F' := by
    intro c hc_lo hc_hi
    by_contra hnot
    obtain ⟨w, hw⟩ := chord2_notMem_shortcut_right hm F' hM c hc_lo hc_hi hnot hxm
    have hle := hmin w
    omega
  have h1 : ∃ c₀, c₀ + 1 < blockHeight m ∧
      ∀ (c : ℕ) (hc : c + 1 < blockHeight m), c ≠ c₀ →
        blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∈ F' := by
    have h0_lt : 0 + 1 < blockHeight m := by have := two_le_blockHeight hm; omega
    by_cases hex : ∃ c, ∃ hc : c + 1 < blockHeight m,
        blockChordEdge m M hm ⟨c, chord1_lt_m hc⟩ ∉ F'
    · obtain ⟨c₀, hc₀_hi, hc₀_not⟩ := hex
      refine ⟨c₀, hc₀_hi, fun c hc_hi hne ↦ ?_⟩
      by_contra hc_not
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨w, hw⟩ := chord1_two_notMem_shortcut_right hm F' hM c c₀ hlt hc₀_hi
          hc_not hc₀_not hxm
        have hle := hmin w
        omega
      · obtain ⟨w, hw⟩ := chord1_two_notMem_shortcut_right hm F' hM c₀ c hgt hc_hi
          hc₀_not hc_not hxm
        have hle := hmin w
        omega
    · push Not at hex
      exact ⟨0, h0_lt, fun c hc_hi _ ↦ hex c hc_hi⟩
  exact block_right_chords_card_le hm F' h2 h1

end BlockShortcuts

end

end Papers.arxiv_2309_07964
