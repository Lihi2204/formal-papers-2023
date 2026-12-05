/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Doron Zeilberger, "Using Symbolic
   Computation to Explore Generalized Dyck Paths and Their Areas", arXiv:2305.09030v1,
   https://arxiv.org/abs/2305.09030v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09030.WalkOps

/-!
# First-Return and Last-Visit Decompositions

First-return and last-visit decomposition equivalences for `GenDyckWalk` (`decompPosPos`,
`decompPosZero`, `decompZeroPos`, `decompZeroZeroSuccNotMem`, `decompZeroZeroSuccMem`),
uniqueness and emptiness lemmas at length `0`, and exact `twiceArea` identities.

## Main declarations

- `Papers.«arxiv-2305.09030».decompPosPos`,
  `Papers.«arxiv-2305.09030».decompPosZero`,
  `Papers.«arxiv-2305.09030».decompZeroPos`,
  `Papers.«arxiv-2305.09030».decompZeroZeroSuccNotMem`,
  `Papers.«arxiv-2305.09030».decompZeroZeroSuccMem`: first-return and last-visit decompositions
  for `GenDyckWalk`.

## Source correspondence

Formalizes the first-return and last-visit walk decompositions and area relations from
`main.tex` (`arXiv:2305.09030`, lines 313–353 and 440–480).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset

/-! ### Injectivity of first-return and last-visit concatenations -/

private theorem first_append_inj {S : Finset ℤ} {n m a b : ℕ}
    (hpos : 0 < a ∨ ∀ k : Fin (m + 1), StrictGenDyckWalk S k a 0 → 0 < k.1)
    {k₁ k₂ : Fin (m + 1)}
    {u₁ : StrictGenDyckWalk S k₁ a 0} {u₂ : GenDyckWalk S (n - k₁) 0 b}
    {v₁ : StrictGenDyckWalk S k₂ a 0} {v₂ : GenDyckWalk S (n - k₂) 0 b}
    (hk₁ : k₁.1 ≤ n) (hk₂ : k₂.1 ≤ n)
    (heq : (u₁.1.append u₂).castLen (Nat.add_sub_of_le hk₁) =
      (v₁.1.append v₂).castLen (Nat.add_sub_of_le hk₂)) :
    (⟨k₁, u₁, u₂⟩ :
      Σ k : Fin (m + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 b) =
      ⟨k₂, v₁, v₂⟩ := by
  have hk_lt_absurd : ∀ {j₁ j₂ : Fin (m + 1)}
      {x₁ : StrictGenDyckWalk S j₁ a 0} {x₂ : GenDyckWalk S (n - j₁) 0 b}
      {y₁ : StrictGenDyckWalk S j₂ a 0} {y₂ : GenDyckWalk S (n - j₂) 0 b}
      (hj₁ : j₁.1 ≤ n) (hj₂ : j₂.1 ≤ n),
      (x₁.1.append x₂).castLen (Nat.add_sub_of_le hj₁) =
        (y₁.1.append y₂).castLen (Nat.add_sub_of_le hj₂) →
      j₁.1 < j₂.1 → False := by
    intro j₁ j₂ x₁ x₂ y₁ y₂ hj₁ hj₂ hxy hlt
    have hv := congrArg (fun w ↦ w.vertexHeight j₁.1) hxy
    simp only [GenDyckWalk.vertexHeight_castLen] at hv
    rw [GenDyckWalk.vertexHeight_append_left x₁.1 x₂ le_rfl, x₁.1.vertexHeight_self,
      GenDyckWalk.vertexHeight_append_left y₁.1 y₂ (Nat.le_of_lt hlt)] at hv
    rcases Nat.eq_zero_or_pos j₁.1 with hj0 | hjp
    · rcases hpos with ha | hstrict
      · rw [hj0, y₁.1.vertexHeight_zero] at hv; omega
      · exact absurd hj0 (Nat.ne_of_gt (hstrict j₁ x₁))
    · have hpos_y : 0 < y₁.1.vertexHeight j₁.1 :=
        ((GenDyckWalk.isStrict_iff y₁.1).mp y₁.2).2.2 j₁.1 hjp hlt
      omega
  have hk_eq : k₁ = k₂ := Fin.ext (le_antisymm
    (Nat.le_of_not_lt fun hlt ↦ hk_lt_absurd hk₂ hk₁ heq.symm hlt)
    (Nat.le_of_not_lt fun hlt ↦ hk_lt_absurd hk₁ hk₂ heq hlt))
  subst hk_eq
  obtain ⟨h1, h2⟩ := GenDyckWalk.append_inj (GenDyckWalk.castLen_inj _ heq)
  congr 1; exact Prod.ext (Subtype.ext h1) h2

private theorem last_append_inj {S : Finset ℤ} {n b : ℕ} (hb : 0 < b)
    {k₁ k₂ : Fin (n + 1)}
    {u₁ : GenDyckWalk S (n - k₁) 0 0} {u₂ : StrictGenDyckWalk S k₁ 0 b}
    {v₁ : GenDyckWalk S (n - k₂) 0 0} {v₂ : StrictGenDyckWalk S k₂ 0 b}
    (heq : (u₁.append u₂.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp k₁.isLt)) =
      (v₁.append v₂.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp k₂.isLt))) :
    (⟨k₁, u₁, u₂⟩ :
      Σ k : Fin (n + 1), GenDyckWalk S (n - k) 0 0 × StrictGenDyckWalk S k 0 b) =
      ⟨k₂, v₁, v₂⟩ := by
  have hk_lt_absurd : ∀ {j₁ j₂ : Fin (n + 1)}
      {x₁ : GenDyckWalk S (n - j₁) 0 0} {x₂ : StrictGenDyckWalk S j₁ 0 b}
      {y₁ : GenDyckWalk S (n - j₂) 0 0} {y₂ : StrictGenDyckWalk S j₂ 0 b},
      (x₁.append x₂.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp j₁.isLt)) =
        (y₁.append y₂.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp j₂.isLt)) →
      j₁.1 < j₂.1 → False := by
    intro j₁ j₂ x₁ x₂ y₁ y₂ hxy hlt
    have hv := congrArg (fun w ↦ w.vertexHeight (n - j₁.1)) hxy
    simp only [GenDyckWalk.vertexHeight_castLen] at hv
    have hsplit : n - j₁.1 = (n - j₂.1) + (j₂.1 - j₁.1) := by
      have h1 := Nat.lt_succ_iff.mp j₁.isLt
      have h2 := Nat.lt_succ_iff.mp j₂.isLt
      omega
    rw [GenDyckWalk.vertexHeight_append_left x₁ x₂.1 le_rfl, x₁.vertexHeight_self,
      hsplit, GenDyckWalk.vertexHeight_append_right y₁ y₂.1] at hv
    rcases Nat.lt_or_eq_of_le (show j₂.1 - j₁.1 ≤ j₂.1 by omega) with hlt' | heq'
    · have hpos : 0 < y₂.1.vertexHeight (j₂.1 - j₁.1) :=
        ((GenDyckWalk.isStrict_iff y₂.1).mp y₂.2).2.2 _ (by omega) hlt'
      omega
    · rw [heq', y₂.1.vertexHeight_self] at hv
      omega
  have hk_eq : k₁ = k₂ := Fin.ext (le_antisymm
    (Nat.le_of_not_lt fun hlt ↦ hk_lt_absurd heq.symm hlt)
    (Nat.le_of_not_lt fun hlt ↦ hk_lt_absurd heq hlt))
  subst hk_eq
  obtain ⟨h1, h2⟩ := GenDyckWalk.append_inj (GenDyckWalk.castLen_inj _ heq)
  congr 1; exact Prod.ext h1 (Subtype.ext h2)

/-! ### First-return decompositions with `0 < a` (`PosPos` and `PosZero`) -/

private def firstZeroPos {S : Finset ℤ} {n a b : ℕ}
    (w : GenDyckWalk S n a b) (ha : 0 < a)
    (hz : ∃ k : Fin (n + 1), w.vertexHeight k = 0) :
    Σ k : Fin (n + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 b :=
  let Z := Finset.univ.filter fun k : Fin (n + 1) ↦ w.vertexHeight k = 0
  let hZ : Z.Nonempty := let ⟨k, hk⟩ := hz; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin (n + 1) := Z.min' hZ
  have hk₀_zero : w.vertexHeight k₀ = 0 := (Finset.mem_filter.mp (Z.min'_mem hZ)).2
  have hk₀_pos : 0 < k₀.1 := by
    by_contra hle
    have hk0 : k₀.1 = 0 := by omega
    rw [hk0, w.vertexHeight_zero] at hk₀_zero
    omega
  have hk₀_min : ∀ j : ℕ, 0 < j → j < k₀.1 → 0 < w.vertexHeight j := by
    intro j hj1 hj2
    by_contra hjz
    have hj_lt : j < n + 1 := Nat.lt_trans hj2 k₀.isLt
    have hj_mem : (⟨j, hj_lt⟩ : Fin (n + 1)) ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    exact Nat.not_lt.mpr (Z.min'_le _ hj_mem) hj2
  have hk₀_le : k₀.1 ≤ n := Nat.lt_succ_iff.mp k₀.isLt
  let w₁ : GenDyckWalk S k₀.1 a 0 := (w.take k₀.1 hk₀_le).castBounds rfl hk₀_zero
  have hw₁_strict : w₁.IsStrict := by
    rw [GenDyckWalk.isStrict_iff]
    refine ⟨hk₀_pos, fun ha0 _ ↦ by omega, fun j hj1 hj2 ↦ ?_⟩
    rw [GenDyckWalk.vertexHeight_castBounds, GenDyckWalk.vertexHeight_take w hk₀_le (by omega)]
    exact hk₀_min j hj1 hj2
  let w₂ : GenDyckWalk S (n - k₀.1) 0 b := (w.drop k₀.1 hk₀_le).castBounds hk₀_zero rfl
  ⟨k₀, ⟨w₁, hw₁_strict⟩, w₂⟩

private theorem take_castBounds_append_drop_castBounds {S : Finset ℤ} {n a c b : ℕ}
    (w : GenDyckWalk S n a b) (k : ℕ) (hk : k ≤ n) (hc : w.vertexHeight k = c) :
    (((w.take k hk).castBounds rfl hc).append
      ((w.drop k hk).castBounds hc rfl)).castLen (Nat.add_sub_of_le hk) = w := by
  ext i
  rw [GenDyckWalk.steps_castLen]
  by_cases hi : (i : ℕ) < k
  · have h := GenDyckWalk.steps_append_left ((w.take k hk).castBounds rfl hc)
      ((w.drop k hk).castBounds hc rfl) ⟨i.1, hi⟩
    have hcast : Fin.castAdd (n - k) (⟨i.1, hi⟩ : Fin k) =
        ⟨i.1, (Nat.add_sub_of_le hk).symm ▸ i.2⟩ := by
      ext; rfl
    rw [← hcast, h, GenDyckWalk.steps_castBounds, GenDyckWalk.steps_take]
  · have h := GenDyckWalk.steps_append_right ((w.take k hk).castBounds rfl hc)
      ((w.drop k hk).castBounds hc rfl) ⟨i.1 - k, by omega⟩
    have hnat : Fin.natAdd k (⟨i.1 - k, by omega⟩ : Fin (n - k)) =
        ⟨i.1, (Nat.add_sub_of_le hk).symm ▸ i.2⟩ := by
      ext; simp; omega
    rw [← hnat, h, GenDyckWalk.steps_castBounds, GenDyckWalk.steps_drop]
    congr 1; ext; dsimp only; omega

private theorem firstZeroPos_spec {S : Finset ℤ} {n a b : ℕ}
    (w : GenDyckWalk S n a b) (ha : 0 < a)
    (hz : ∃ k : Fin (n + 1), w.vertexHeight k = 0) :
    let p := firstZeroPos w ha hz
    (p.2.1.1.append p.2.2).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.isLt)) = w :=
  take_castBounds_append_drop_castBounds w _ _ _

/-- First-return decomposition for `GenDyckWalk S n a b` with `0 < a` and `0 < b`. -/
def decompPosPos (S : Finset ℤ) (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    GenDyckWalk S n a b ≃
      (Σ k : Fin (n + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 b) ⊕
        GenDyckWalk S n (a - 1) (b - 1) where
  toFun w :=
    if hz : ∃ k : Fin (n + 1), w.vertexHeight k = 0 then
      Sum.inl (firstZeroPos w ha hz)
    else
      Sum.inr (w.lower fun k hk ↦ by
        have hne : w.vertexHeight k ≠ 0 := fun h0 ↦ hz ⟨⟨k, Nat.lt_succ_of_le hk⟩, h0⟩
        omega)
  invFun
    | Sum.inl ⟨k, w₁, w₂⟩ =>
      (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
    | Sum.inr w' => (w'.lift 1).castBounds (by omega) (by omega)
  left_inv w := by
    dsimp only
    split_ifs with hz
    · exact firstZeroPos_spec w ha hz
    · ext i; simp
  right_inv
    | Sum.inl ⟨k, w₁, w₂⟩ => by
      dsimp only
      set w := (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
      have hz : ∃ j : Fin (n + 1), w.vertexHeight j = 0 := ⟨k, by
        rw [GenDyckWalk.vertexHeight_castLen, GenDyckWalk.vertexHeight_append_left w₁.1 w₂ le_rfl,
          w₁.1.vertexHeight_self]⟩
      split_ifs
      congr 1
      refine first_append_inj (Or.inl ha) (Nat.lt_succ_iff.mp (firstZeroPos w ha hz).1.isLt)
        (Nat.lt_succ_iff.mp k.isLt) (firstZeroPos_spec w ha hz)
    | Sum.inr w' => by
      dsimp only
      have hnz : ¬∃ k : Fin (n + 1),
          ((w'.lift 1).castBounds (by omega : a - 1 + 1 = a)
            (by omega : b - 1 + 1 = b)).vertexHeight k = 0 := by
        rintro ⟨k, hk⟩
        rw [GenDyckWalk.vertexHeight_castBounds, GenDyckWalk.vertexHeight_lift] at hk
        omega
      split_ifs
      congr 1; ext i; simp

theorem twiceArea_decompPosPos_inl {S : Finset ℤ} {n a b : ℕ} {ha : 0 < a} {hb : 0 < b}
    {w : GenDyckWalk S n a b} {k : Fin (n + 1)}
    {w₁ : StrictGenDyckWalk S k a 0} {w₂ : GenDyckWalk S (n - k) 0 b}
    (h : decompPosPos S n a b ha hb w = Sum.inl ⟨k, w₁, w₂⟩) :
    w.twiceArea = w₁.1.twiceArea + w₂.twiceArea := by
  have hw := congrArg (decompPosPos S n a b ha hb).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w₁.1.append w₂).castLen _ at hw
  rw [hw, GenDyckWalk.twiceArea_castLen, GenDyckWalk.twiceArea_append]

theorem twiceArea_decompPosPos_inr {S : Finset ℤ} {n a b : ℕ} {ha : 0 < a} {hb : 0 < b}
    {w : GenDyckWalk S n a b} {w' : GenDyckWalk S n (a - 1) (b - 1)}
    (h : decompPosPos S n a b ha hb w = Sum.inr w') :
    w.twiceArea = w'.twiceArea + 2 * n := by
  have hw := congrArg (decompPosPos S n a b ha hb).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w'.lift 1).castBounds _ _ at hw
  rw [hw, GenDyckWalk.twiceArea_castBounds, GenDyckWalk.twiceArea_lift, mul_one]

/-- First-return decomposition for `GenDyckWalk S n a 0` with `0 < a`. -/
def decompPosZero (S : Finset ℤ) (n a : ℕ) (ha : 0 < a) :
    GenDyckWalk S n a 0 ≃
      Σ k : Fin (n + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 0 where
  toFun w := firstZeroPos w ha ⟨Fin.last n, by simp⟩
  invFun p := (p.2.1.1.append p.2.2).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.isLt))
  left_inv w := firstZeroPos_spec w ha ⟨Fin.last n, by simp⟩
  right_inv p := by
    rcases p with ⟨k, w₁, w₂⟩
    dsimp only
    set w := (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
    refine first_append_inj (Or.inl ha)
      (Nat.lt_succ_iff.mp (firstZeroPos w ha ⟨Fin.last n, by simp⟩).1.isLt)
      (Nat.lt_succ_iff.mp k.isLt) (firstZeroPos_spec w ha ⟨Fin.last n, by simp⟩)

theorem twiceArea_decompPosZero {S : Finset ℤ} {n a : ℕ} {ha : 0 < a}
    {w : GenDyckWalk S n a 0} {k : Fin (n + 1)}
    {w₁ : StrictGenDyckWalk S k a 0} {w₂ : GenDyckWalk S (n - k) 0 0}
    (h : decompPosZero S n a ha w = ⟨k, w₁, w₂⟩) :
    w.twiceArea = w₁.1.twiceArea + w₂.twiceArea := by
  have hw := congrArg (decompPosZero S n a ha).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w₁.1.append w₂).castLen _ at hw
  rw [hw, GenDyckWalk.twiceArea_castLen, GenDyckWalk.twiceArea_append]

/-! ### Last-visit decomposition for `a = 0, 0 < b` (`ZeroPos`) -/

private def lastZeroPos {S : Finset ℤ} {n b : ℕ}
    (w : GenDyckWalk S n 0 b) (hb : 0 < b) :
    Σ k : Fin (n + 1), GenDyckWalk S (n - k) 0 0 × StrictGenDyckWalk S k 0 b :=
  let Z := Finset.univ.filter fun m : Fin (n + 1) ↦ w.vertexHeight m = 0
  have h0_mem : (0 : Fin (n + 1)) ∈ Z := by simp [Z]
  let hZ : Z.Nonempty := ⟨0, h0_mem⟩
  let m₀ : Fin (n + 1) := Z.max' hZ
  have hm₀_zero : w.vertexHeight m₀ = 0 := (Finset.mem_filter.mp (Z.max'_mem hZ)).2
  have hm₀_lt : m₀.1 < n := by
    by_contra hge
    have hm₀_le : m₀.1 ≤ n := Nat.lt_succ_iff.mp m₀.isLt
    have hmn : m₀.1 = n := by omega
    rw [hmn, w.vertexHeight_self] at hm₀_zero
    omega
  let k : Fin (n + 1) := ⟨n - m₀.1, by omega⟩
  have hk_val : k.1 = n - m₀.1 := rfl
  have hmk : n - k.1 = m₀.1 := by omega
  let w₁ : GenDyckWalk S (n - k.1) 0 0 :=
    ((w.take m₀.1 (Nat.le_of_lt hm₀_lt)).castBounds rfl hm₀_zero).castLen hmk.symm
  let w₂ : GenDyckWalk S k.1 0 b :=
    ((w.drop m₀.1 (Nat.le_of_lt hm₀_lt)).castBounds hm₀_zero rfl).castLen hk_val.symm
  have hw₂_strict : w₂.IsStrict := by
    rw [GenDyckWalk.isStrict_iff]
    refine ⟨by omega, fun _ hb0 ↦ by omega, fun j hj1 hj2 ↦ ?_⟩
    rw [GenDyckWalk.vertexHeight_castLen, GenDyckWalk.vertexHeight_castBounds,
      GenDyckWalk.vertexHeight_drop w (Nat.le_of_lt hm₀_lt)]
    by_contra hjz
    have hj_lt : m₀.1 + j < n + 1 := by omega
    have hj_mem : (⟨m₀.1 + j, hj_lt⟩ : Fin (n + 1)) ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hle := Z.le_max' _ hj_mem
    exact Nat.not_lt.mpr hle (by change m₀.1 < m₀.1 + j; omega)
  ⟨k, w₁, ⟨w₂, hw₂_strict⟩⟩

private theorem take_castBounds_castLen_append_drop {S : Finset ℤ} {n a b m k : ℕ}
    (w : GenDyckWalk S n a b) (hm : m ≤ n) (hmk : n - k = m) (hk : k = n - m)
    (hz : w.vertexHeight m = 0) (hle : k ≤ n) :
    ((((w.take m hm).castBounds rfl hz).castLen hmk.symm).append
      (((w.drop m hm).castBounds hz rfl).castLen hk.symm)).castLen
        (Nat.sub_add_cancel hle) = w := by
  ext i
  rw [GenDyckWalk.steps_castLen]
  by_cases hi : (i : ℕ) < n - k
  · have h := GenDyckWalk.steps_append_left
      (((w.take m hm).castBounds rfl hz).castLen hmk.symm)
      (((w.drop m hm).castBounds hz rfl).castLen hk.symm) ⟨i.1, hi⟩
    have hcast : Fin.castAdd k (⟨i.1, hi⟩ : Fin (n - k)) =
        ⟨i.1, (Nat.sub_add_cancel hle).symm ▸ i.2⟩ := by
      ext; rfl
    rw [← hcast, h, GenDyckWalk.steps_castLen, GenDyckWalk.steps_castBounds,
      GenDyckWalk.steps_take]
  · have h := GenDyckWalk.steps_append_right
      (((w.take m hm).castBounds rfl hz).castLen hmk.symm)
      (((w.drop m hm).castBounds hz rfl).castLen hk.symm) ⟨i.1 - (n - k), by omega⟩
    have hnat : Fin.natAdd (n - k) (⟨i.1 - (n - k), by omega⟩ : Fin k) =
        ⟨i.1, (Nat.sub_add_cancel hle).symm ▸ i.2⟩ := by
      ext; simp; omega
    rw [← hnat, h, GenDyckWalk.steps_castLen, GenDyckWalk.steps_castBounds,
      GenDyckWalk.steps_drop]
    congr 1; ext; dsimp only; omega

private theorem lastZeroPos_spec {S : Finset ℤ} {n b : ℕ}
    (w : GenDyckWalk S n 0 b) (hb : 0 < b) :
    let p := lastZeroPos w hb
    (p.2.1.append p.2.2.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.1.isLt)) = w := by
  dsimp only [lastZeroPos]
  exact take_castBounds_castLen_append_drop w _ (by omega) rfl _ (by omega)

/-- Last-visit decomposition for `GenDyckWalk S n 0 b` with `0 < b`. -/
def decompZeroPos (S : Finset ℤ) (n b : ℕ) (hb : 0 < b) :
    GenDyckWalk S n 0 b ≃
      Σ k : Fin (n + 1), GenDyckWalk S (n - k) 0 0 × StrictGenDyckWalk S k 0 b where
  toFun w := lastZeroPos w hb
  invFun p := (p.2.1.append p.2.2.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.1.isLt))
  left_inv w := lastZeroPos_spec w hb
  right_inv p := by
    rcases p with ⟨k, w₁, w₂⟩
    exact last_append_inj hb (lastZeroPos_spec
      ((w₁.append w₂.1).castLen (Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.isLt))) hb)

theorem twiceArea_decompZeroPos {S : Finset ℤ} {n b : ℕ} {hb : 0 < b}
    {w : GenDyckWalk S n 0 b} {k : Fin (n + 1)}
    {w₁ : GenDyckWalk S (n - k) 0 0} {w₂ : StrictGenDyckWalk S k 0 b}
    (h : decompZeroPos S n b hb w = ⟨k, w₁, w₂⟩) :
    w.twiceArea = w₁.twiceArea + w₂.1.twiceArea := by
  have hw := congrArg (decompZeroPos S n b hb).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w₁.append w₂.1).castLen _ at hw
  rw [hw, GenDyckWalk.twiceArea_castLen, GenDyckWalk.twiceArea_append]

/-! ### Length-`0` uniqueness and `a = b = 0` first-return decompositions -/

/-- There is a unique length-`0` generalized Dyck walk from `(0, 0)` to `(0, 0)`. -/
instance uniqueZeroZeroZero (S : Finset ℤ) : Unique (GenDyckWalk S 0 0 0) where
  default := GenDyckWalk.empty S 0
  uniq w := by ext i; exact i.elim0

/-- No length-`0` generalized Dyck walk can connect distinct heights `a ≠ b`. -/
theorem isEmptyZeroDistinct {S : Finset ℤ} {a b : ℕ} (h : a ≠ b) :
    IsEmpty (GenDyckWalk S 0 a b) := by
  refine ⟨fun w ↦ h ?_⟩
  have hf := w.final_eq
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hf
  exact Int.ofNat.inj hf

private def firstReturnZeroZero {S : Finset ℤ} {n : ℕ}
    (w : GenDyckWalk S (n + 1) 0 0) (hw1 : 0 < w.vertexHeight 1) :
    Σ k : Fin (n + 2), StrictGenDyckWalk S k 0 0 × GenDyckWalk S (n + 1 - k) 0 0 :=
  let Z := Finset.univ.filter fun k : Fin (n + 2) ↦ 0 < k.1 ∧ w.vertexHeight k = 0
  have hlast : Fin.last (n + 1) ∈ Z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  let hZ : Z.Nonempty := ⟨Fin.last (n + 1), hlast⟩
  let k₀ : Fin (n + 2) := Z.min' hZ
  have hk₀_mem := Finset.mem_filter.mp (Z.min'_mem hZ)
  have hk₀_pos : 0 < k₀.1 := hk₀_mem.2.1
  have hk₀_zero : w.vertexHeight k₀ = 0 := hk₀_mem.2.2
  have hk₀_ge2 : 2 ≤ k₀.1 := by
    by_contra hlt
    have hk1 : k₀.1 = 1 := by omega
    rw [hk1] at hk₀_zero
    omega
  have hk₀_min : ∀ j : ℕ, 0 < j → j < k₀.1 → 0 < w.vertexHeight j := by
    intro j hj1 hj2
    by_contra hjz
    have hj_lt : j < n + 2 := Nat.lt_trans hj2 k₀.isLt
    have hj_mem : (⟨j, hj_lt⟩ : Fin (n + 2)) ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, by dsimp only; omega⟩
    exact Nat.not_lt.mpr (Z.min'_le _ hj_mem) hj2
  have hk₀_le : k₀.1 ≤ n + 1 := Nat.lt_succ_iff.mp k₀.isLt
  let w₁ : GenDyckWalk S k₀.1 0 0 := (w.take k₀.1 hk₀_le).castBounds rfl hk₀_zero
  have hw₁_strict : w₁.IsStrict := by
    rw [GenDyckWalk.isStrict_iff]
    refine ⟨hk₀_pos, fun _ _ ↦ hk₀_ge2, fun j hj1 hj2 ↦ ?_⟩
    rw [GenDyckWalk.vertexHeight_castBounds, GenDyckWalk.vertexHeight_take w hk₀_le (by omega)]
    exact hk₀_min j hj1 hj2
  let w₂ : GenDyckWalk S (n + 1 - k₀.1) 0 0 := (w.drop k₀.1 hk₀_le).castBounds hk₀_zero rfl
  ⟨k₀, ⟨w₁, hw₁_strict⟩, w₂⟩

private theorem firstReturnZeroZero_spec {S : Finset ℤ} {n : ℕ}
    (w : GenDyckWalk S (n + 1) 0 0) (hw1 : 0 < w.vertexHeight 1) :
    let p := firstReturnZeroZero w hw1
    (p.2.1.1.append p.2.2).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.isLt)) = w :=
  take_castBounds_append_drop_castBounds w _ _ _

private theorem vertexHeight_one_pos_of_zero_not_mem {S : Finset ℤ} {n : ℕ}
    (h0 : (0 : ℤ) ∉ S) (w : GenDyckWalk S (n + 1) 0 0) :
    0 < w.vertexHeight 1 := by
  have h1 := w.intCast_vertexHeight_succ (k := 0) (Nat.zero_lt_succ n)
  rw [w.vertexHeight_zero, Nat.cast_zero, zero_add] at h1
  rw [show (0 : ℤ) + w.steps ⟨0, Nat.zero_lt_succ n⟩ = w.steps 0 from zero_add _] at h1
  have hs : w.steps 0 ≠ 0 := fun hz ↦ h0 (hz ▸ w.step_mem 0)
  by_contra hle
  have hv0 : w.vertexHeight 1 = 0 := by omega
  rw [hv0, Nat.cast_zero] at h1
  exact hs h1.symm

/-- First-return decomposition for nonempty `GenDyckWalk S (n + 1) 0 0` when `0 ∉ S`. -/
def decompZeroZeroSuccNotMem (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S) (n : ℕ) :
    GenDyckWalk S (n + 1) 0 0 ≃
      Σ k : Fin (n + 2), StrictGenDyckWalk S k 0 0 × GenDyckWalk S (n + 1 - k) 0 0 where
  toFun w := firstReturnZeroZero w (vertexHeight_one_pos_of_zero_not_mem h0 w)
  invFun p := (p.2.1.1.append p.2.2).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.isLt))
  left_inv w := firstReturnZeroZero_spec w (vertexHeight_one_pos_of_zero_not_mem h0 w)
  right_inv p := by
    rcases p with ⟨k, w₁, w₂⟩
    dsimp only
    set w := (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
    refine first_append_inj (Or.inr fun _ u ↦ ((GenDyckWalk.isStrict_iff u.1).mp u.2).1)
      (Nat.lt_succ_iff.mp
        (firstReturnZeroZero w (vertexHeight_one_pos_of_zero_not_mem h0 w)).1.isLt)
      (Nat.lt_succ_iff.mp k.isLt)
      (firstReturnZeroZero_spec w (vertexHeight_one_pos_of_zero_not_mem h0 w))

theorem twiceArea_decompZeroZeroSuccNotMem {S : Finset ℤ} {h0 : (0 : ℤ) ∉ S} {n : ℕ}
    {w : GenDyckWalk S (n + 1) 0 0} {k : Fin (n + 2)}
    {w₁ : StrictGenDyckWalk S k 0 0} {w₂ : GenDyckWalk S (n + 1 - k) 0 0}
    (h : decompZeroZeroSuccNotMem S h0 n w = ⟨k, w₁, w₂⟩) :
    w.twiceArea = w₁.1.twiceArea + w₂.twiceArea := by
  have hw := congrArg (decompZeroZeroSuccNotMem S h0 n).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w₁.1.append w₂).castLen _ at hw
  rw [hw, GenDyckWalk.twiceArea_castLen, GenDyckWalk.twiceArea_append]

/-- First-return decomposition for nonempty `GenDyckWalk S (n + 1) 0 0` when `0 ∈ S`. -/
def decompZeroZeroSuccMem (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S) (n : ℕ) :
    GenDyckWalk S (n + 1) 0 0 ≃
      GenDyckWalk S n 0 0 ⊕
        Σ k : Fin (n + 2), StrictGenDyckWalk S k 0 0 × GenDyckWalk S (n + 1 - k) 0 0 where
  toFun w :=
    if h : w.vertexHeight 1 = 0 then
      Sum.inl ((w.drop 1 (by omega)).castBounds h rfl)
    else
      Sum.inr (firstReturnZeroZero w (Nat.pos_of_ne_zero h))
  invFun
    | Sum.inl w' => GenDyckWalk.cons 0 h0 rfl w'
    | Sum.inr ⟨k, w₁, w₂⟩ =>
      (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
  left_inv w := by
    dsimp only
    split_ifs with h
    · have hs0 : w.steps 0 = 0 := by
        have h1 := w.intCast_vertexHeight_succ (k := 0) (Nat.zero_lt_succ n)
        rw [w.vertexHeight_zero, h, Nat.cast_zero, zero_add] at h1
        exact h1.symm
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [GenDyckWalk.steps_cons_zero, hs0]
      · simp only [GenDyckWalk.steps_cons_succ, GenDyckWalk.steps_castBounds,
          GenDyckWalk.steps_drop]
        congr 1; ext; simp [Fin.val_succ, Nat.add_comm]
    · exact firstReturnZeroZero_spec w (Nat.pos_of_ne_zero h)
  right_inv
    | Sum.inl w' => by
      dsimp only
      have h1 : (GenDyckWalk.cons 0 h0 rfl w').vertexHeight 1 = 0 := by
        rw [GenDyckWalk.vertexHeight_cons_succ, w'.vertexHeight_zero]
      split_ifs with h'
      · congr 1; ext i
        simp only [GenDyckWalk.steps_castBounds, GenDyckWalk.steps_drop]
        have hidx : (⟨1 + i.1, by omega⟩ : Fin (n + 1)) = i.succ := by
          ext; simp [Fin.val_succ, Nat.add_comm]
        rw [hidx, GenDyckWalk.steps_cons_succ]
      · exact absurd h1 h'
    | Sum.inr ⟨k, w₁, w₂⟩ => by
      dsimp only
      set w := (w₁.1.append w₂).castLen (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt))
      have hk2 : 2 ≤ k.1 := ((GenDyckWalk.isStrict_iff w₁.1).mp w₁.2).2.1 rfl rfl
      have hw1 : 0 < w.vertexHeight 1 := by
        rw [GenDyckWalk.vertexHeight_castLen,
          GenDyckWalk.vertexHeight_append_left w₁.1 w₂ (by omega)]
        exact ((GenDyckWalk.isStrict_iff w₁.1).mp w₁.2).2.2 1 (by omega) (by omega)
      split_ifs with h'
      · omega
      · congr 1
        refine first_append_inj (Or.inr fun _ u ↦ ((GenDyckWalk.isStrict_iff u.1).mp u.2).1)
          (Nat.lt_succ_iff.mp (firstReturnZeroZero w (Nat.pos_of_ne_zero h')).1.isLt)
          (Nat.lt_succ_iff.mp k.isLt) (firstReturnZeroZero_spec w (Nat.pos_of_ne_zero h'))

theorem twiceArea_decompZeroZeroSuccMem_inl {S : Finset ℤ} {h0 : (0 : ℤ) ∈ S} {n : ℕ}
    {w : GenDyckWalk S (n + 1) 0 0} {w' : GenDyckWalk S n 0 0}
    (h : decompZeroZeroSuccMem S h0 n w = Sum.inl w') :
    w.twiceArea = w'.twiceArea := by
  have hw := congrArg (decompZeroZeroSuccMem S h0 n).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = GenDyckWalk.cons 0 h0 rfl w' at hw
  rw [hw, GenDyckWalk.twiceArea_cons]
  simp only [zero_add]

theorem twiceArea_decompZeroZeroSuccMem_inr {S : Finset ℤ} {h0 : (0 : ℤ) ∈ S} {n : ℕ}
    {w : GenDyckWalk S (n + 1) 0 0} {k : Fin (n + 2)}
    {w₁ : StrictGenDyckWalk S k 0 0} {w₂ : GenDyckWalk S (n + 1 - k) 0 0}
    (h : decompZeroZeroSuccMem S h0 n w = Sum.inr ⟨k, w₁, w₂⟩) :
    w.twiceArea = w₁.1.twiceArea + w₂.twiceArea := by
  have hw := congrArg (decompZeroZeroSuccMem S h0 n).symm h
  rw [Equiv.symm_apply_apply] at hw
  change w = (w₁.1.append w₂).castLen _ at hw
  rw [hw, GenDyckWalk.twiceArea_castLen, GenDyckWalk.twiceArea_append]

end Papers.arxiv_2305_09030
