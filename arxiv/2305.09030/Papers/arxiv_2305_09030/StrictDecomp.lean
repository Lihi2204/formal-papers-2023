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
# Step Decompositions for Strict Generalized Dyck Walks

First-step, last-step, and endpoint-step decomposition equivalences for `StrictGenDyckWalk`
(`strictDecompZeroPos`, `strictDecompPosZero`, `strictDecompZeroZero`), emptiness lemmas for
lengths `0` and `1`, and exact `twiceArea` identities.

## Main declarations

- `Papers.«arxiv-2305.09030».isEmpty_strict_zero`,
  `Papers.«arxiv-2305.09030».isEmpty_strict_zero_zero_one`: emptiness of trivial strict walk types.
- `Papers.«arxiv-2305.09030».strictDecompZeroPos`,
  `Papers.«arxiv-2305.09030».strictDecompPosZero`,
  `Papers.«arxiv-2305.09030».strictDecompZeroZero`: step decompositions for `StrictGenDyckWalk`.

## Source correspondence

Formalizes the strict-walk step decompositions and area identities from
`main.tex` (`arXiv:2305.09030`, lines 357–393 and 486–526).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset

/-- No strict generalized Dyck walk can have length `0`. -/
theorem isEmpty_strict_zero (S : Finset ℤ) (a b : ℕ) :
    IsEmpty (StrictGenDyckWalk S 0 a b) :=
  ⟨fun w ↦ Nat.lt_irrefl 0 ((GenDyckWalk.isStrict_iff w.1).mp w.2).1⟩

/-- No strict generalized Dyck walk of length `1` can start and end at `y = 0`. -/
theorem isEmpty_strict_zero_zero_one (S : Finset ℤ) :
    IsEmpty (StrictGenDyckWalk S 1 0 0) :=
  ⟨fun w ↦ by have h := ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.1 rfl rfl; omega⟩

/-- First-step decomposition for strict walks of length `n + 1` from `0` to `b > 0`. -/
def strictDecompZeroPos (S : Finset ℤ) (n b : ℕ) (hb : 0 < b) :
    StrictGenDyckWalk S (n + 1) 0 b ≃
      Σ i : ↥(posSteps S), GenDyckWalk S n (i.1.toNat - 1) (b - 1) where
  toFun w :=
    let s := w.1.steps 0
    have hs_pos : 0 < s := by
      have h1 := w.1.intCast_vertexHeight_succ (k := 0) (Nat.zero_lt_succ n)
      rw [w.1.vertexHeight_zero, Nat.cast_zero] at h1
      simp only [zero_add] at h1
      change (w.1.vertexHeight 1 : ℤ) = w.1.steps ⟨0, Nat.zero_lt_succ n⟩ at h1
      have hs0 : w.1.steps ⟨0, Nat.zero_lt_succ n⟩ = s := rfl
      cases n with
      | zero =>
        rw [w.1.vertexHeight_self] at h1
        omega
      | succ m =>
        have hpos := ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 1 (by omega) (by omega)
        omega
    have hs_mem : s ∈ posSteps S := mem_posSteps.mpr ⟨w.1.step_mem 0, hs_pos⟩
    have hvh1 : w.1.vertexHeight 1 = s.toNat := by
      have h1 := w.1.intCast_vertexHeight_succ (k := 0) (Nat.zero_lt_succ n)
      rw [w.1.vertexHeight_zero, Nat.cast_zero] at h1
      simp only [zero_add] at h1
      have hs0 : w.1.steps ⟨0, Nat.zero_lt_succ n⟩ = s := rfl
      omega
    have hlow : ∀ k ≤ n, 1 ≤ (w.1.drop 1 (by omega)).vertexHeight k := by
      intro k hk
      rw [GenDyckWalk.vertexHeight_drop w.1 (by omega) k]
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · have hself := w.1.vertexHeight_self
        rw [show 1 + k = k + 1 by omega, hself]
        exact hb
      · exact ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 (1 + k) (by omega) (by omega)
    let w' : GenDyckWalk S n (s.toNat - 1) (b - 1) :=
      ((w.1.drop 1 (by omega)).lower hlow).castBounds (by rw [hvh1]) rfl
    ⟨⟨s, hs_mem⟩, w'⟩
  invFun p :=
    let i := p.1
    let w' := p.2
    have hi := mem_posSteps.mp i.2
    have hi_pos : (0 : ℤ) < i.1 := hi.2
    have hi_cast : ((0 : ℕ) : ℤ) + i.1 = (i.1.toNat : ℤ) := by omega
    have hi_sub : i.1.toNat - 1 + 1 = i.1.toNat := by omega
    let w₁ : GenDyckWalk S n i.1.toNat b := (w'.lift 1).castBounds hi_sub (by omega)
    let w := GenDyckWalk.cons i.1 hi.1 hi_cast w₁
    have hw_strict : w.IsStrict := by
      rw [GenDyckWalk.isStrict_iff]
      refine ⟨Nat.zero_lt_succ n, fun _ hb0 ↦ by omega, fun k hk1 hk2 ↦ ?_⟩
      cases k with
      | zero => omega
      | succ k' =>
        rw [GenDyckWalk.vertexHeight_cons_succ, GenDyckWalk.vertexHeight_castBounds,
          GenDyckWalk.vertexHeight_lift]
        omega
    ⟨w, hw_strict⟩
  left_inv w := by
    ext1; ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [GenDyckWalk.steps_cons_zero]
    · rw [GenDyckWalk.steps_cons_succ, GenDyckWalk.steps_castBounds,
        GenDyckWalk.steps_lift]
      dsimp only
      rw [GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lower, GenDyckWalk.steps_drop]
      congr 1; ext; simp [Fin.val_succ, Nat.add_comm]
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, w'⟩
    dsimp only
    have hi_pos : 0 < i := (mem_posSteps.mp hi).2
    have hi_sub : i.toNat - 1 + 1 = i.toNat := by omega
    have hb_sub : b - 1 + 1 = b := by omega
    have hi0 :
        (GenDyckWalk.cons i (mem_posSteps.mp hi).1 (by omega : (0 : ℤ) + i = i.toNat)
          ((w'.lift 1).castBounds hi_sub hb_sub)).steps 0 = i :=
      GenDyckWalk.steps_cons_zero _ _ _ _
    have hsub : ∀ {i₁ i₂ : ↥(posSteps S)} (heq : i₁ = i₂)
        {u : GenDyckWalk S n (i₁.1.toNat - 1) (b - 1)}
        {v : GenDyckWalk S n (i₂.1.toNat - 1) (b - 1)},
        (∀ k : Fin n, u.steps k = v.steps k) →
        (⟨i₁, u⟩ : Σ x : ↥(posSteps S), GenDyckWalk S n (x.1.toNat - 1) (b - 1)) = ⟨i₂, v⟩ := by
      rintro i₁ i₂ rfl u v hu
      congr 1; ext k; exact hu k
    refine hsub (Subtype.ext hi0) fun k ↦ ?_
    simp only [GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lower, GenDyckWalk.steps_drop]
    have hidx : (⟨1 + k.1, by omega⟩ : Fin (n + 1)) = k.succ := by
      ext; simp [Fin.val_succ, Nat.add_comm]
    rw [hidx, GenDyckWalk.steps_cons_succ, GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lift]

theorem twiceArea_strictDecompZeroPos {S : Finset ℤ} {n b : ℕ} {hb : 0 < b}
    {w : StrictGenDyckWalk S (n + 1) 0 b}
    {i : ↥(posSteps S)} {w' : GenDyckWalk S n (i.1.toNat - 1) (b - 1)}
    (h : strictDecompZeroPos S n b hb w = ⟨i, w'⟩) :
    w.1.twiceArea = i.1.toNat + w'.twiceArea + 2 * n := by
  have hi_pos : 0 < i.1 := (mem_posSteps.mp i.2).2
  have hw := congrArg (strictDecompZeroPos S n b hb).symm h
  rw [Equiv.symm_apply_apply] at hw
  have hw1 := congrArg Subtype.val hw
  change w.1 = GenDyckWalk.cons i.1 _ _ ((w'.lift 1).castBounds _ _) at hw1
  rw [hw1, GenDyckWalk.twiceArea_cons, GenDyckWalk.twiceArea_castBounds,
    GenDyckWalk.twiceArea_lift, zero_add, mul_one]
  dsimp only
  omega

/-- Last-step decomposition for strict walks of length `n + 1` from `a > 0` to `0`. -/
def strictDecompPosZero (S : Finset ℤ) (n a : ℕ) (ha : 0 < a) :
    StrictGenDyckWalk S (n + 1) a 0 ≃
      Σ j : ↥(negSteps S), GenDyckWalk S n (a - 1) ((-j.1).toNat - 1) where
  toFun w :=
    let s := w.1.steps (Fin.last n)
    have hvn : 0 < w.1.vertexHeight n := by
      cases n with
      | zero => rw [w.1.vertexHeight_zero]; exact ha
      | succ m => exact ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 (m + 1) (by omega) (by omega)
    have hs_eq : (0 : ℤ) = (w.1.vertexHeight n : ℤ) + s := by
      have h1 := w.1.intCast_vertexHeight_succ (k := n) (Nat.lt_succ_self n)
      rw [w.1.vertexHeight_self, Nat.cast_zero] at h1
      exact h1
    have hs_neg : s < 0 := by omega
    have hs_mem : s ∈ negSteps S := mem_negSteps.mpr ⟨w.1.step_mem (Fin.last n), hs_neg⟩
    have hlow : ∀ k ≤ n, 1 ≤ (w.1.take n (Nat.le_succ n)).vertexHeight k := by
      intro k hk
      rw [GenDyckWalk.vertexHeight_take w.1 (Nat.le_succ n) hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · rw [w.1.vertexHeight_zero]; exact ha
      · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact hvn
        · exact ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 k hkp (by omega)
    let w' : GenDyckWalk S n (a - 1) ((-s).toNat - 1) :=
      ((w.1.take n (Nat.le_succ n)).lower hlow).castBounds rfl (by omega)
    ⟨⟨s, hs_mem⟩, w'⟩
  invFun p :=
    let j := p.1
    let w' := p.2
    have hj := mem_negSteps.mp j.2
    have hj_neg : j.1 < 0 := hj.2
    have hj_cast : ((-j.1).toNat : ℤ) + j.1 = ((0 : ℕ) : ℤ) := by omega
    have hj_sub : (-j.1).toNat - 1 + 1 = (-j.1).toNat := by omega
    let w₁ : GenDyckWalk S n a (-j.1).toNat := (w'.lift 1).castBounds (by omega) hj_sub
    let w := w₁.snoc j.1 hj.1 hj_cast
    have hw_strict : w.IsStrict := by
      rw [GenDyckWalk.isStrict_iff]
      refine ⟨Nat.zero_lt_succ n, fun ha0 _ ↦ by omega, fun k hk1 hk2 ↦ ?_⟩
      rw [GenDyckWalk.vertexHeight_snoc_of_le _ _ _ _ (by omega),
        GenDyckWalk.vertexHeight_castBounds, GenDyckWalk.vertexHeight_lift]
      omega
    ⟨w, hw_strict⟩
  left_inv w := by
    ext1; ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [GenDyckWalk.steps_snoc_last]
    · simp only [GenDyckWalk.steps_snoc_castSucc, GenDyckWalk.steps_castBounds,
        GenDyckWalk.steps_lift, GenDyckWalk.steps_lower, GenDyckWalk.steps_take]
      rfl
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, w'⟩
    dsimp only
    have hj_neg : j < 0 := (mem_negSteps.mp hj).2
    have ha_sub : a - 1 + 1 = a := by omega
    have hj_sub : (-j).toNat - 1 + 1 = (-j).toNat := by omega
    have hj_last :
        (((w'.lift 1).castBounds ha_sub hj_sub).snoc
          j (mem_negSteps.mp hj).1 (by omega : ((-j).toNat : ℤ) + j = ((0 : ℕ) : ℤ))).steps
          (Fin.last n) = j :=
      GenDyckWalk.steps_snoc_last _ _ _ _
    have hsub : ∀ {j₁ j₂ : ↥(negSteps S)} (heq : j₁ = j₂)
        {u : GenDyckWalk S n (a - 1) ((-j₁.1).toNat - 1)}
        {v : GenDyckWalk S n (a - 1) ((-j₂.1).toNat - 1)},
        (∀ k : Fin n, u.steps k = v.steps k) →
        (⟨j₁, u⟩ : Σ x : ↥(negSteps S), GenDyckWalk S n (a - 1) ((-x.1).toNat - 1)) =
          ⟨j₂, v⟩ := by
      rintro j₁ j₂ rfl u v hu
      congr 1; ext k; exact hu k
    refine hsub (Subtype.ext hj_last) fun k ↦ ?_
    simp only [GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lower, GenDyckWalk.steps_take]
    have hk_eq : (⟨k.1, lt_of_lt_of_le k.isLt (Nat.le_succ n)⟩ : Fin (n + 1)) = k.castSucc :=
      rfl
    rw [hk_eq, GenDyckWalk.steps_snoc_castSucc, GenDyckWalk.steps_castBounds,
      GenDyckWalk.steps_lift]

theorem twiceArea_strictDecompPosZero {S : Finset ℤ} {n a : ℕ} {ha : 0 < a}
    {w : StrictGenDyckWalk S (n + 1) a 0}
    {j : ↥(negSteps S)} {w' : GenDyckWalk S n (a - 1) ((-j.1).toNat - 1)}
    (h : strictDecompPosZero S n a ha w = ⟨j, w'⟩) :
    w.1.twiceArea = (-j.1).toNat + w'.twiceArea + 2 * n := by
  have hj_neg : j.1 < 0 := (mem_negSteps.mp j.2).2
  have hw := congrArg (strictDecompPosZero S n a ha).symm h
  rw [Equiv.symm_apply_apply] at hw
  have hw1 := congrArg Subtype.val hw
  change w.1 = ((w'.lift 1).castBounds _ _).snoc j.1 _ _ at hw1
  rw [hw1, GenDyckWalk.twiceArea_snoc, GenDyckWalk.twiceArea_castBounds,
    GenDyckWalk.twiceArea_lift, mul_one]
  dsimp only
  omega

/-- First-and-last-step decomposition for strict walks of length `n + 2` from `0` to `0`. -/
def strictDecompZeroZero (S : Finset ℤ) (n : ℕ) :
    StrictGenDyckWalk S (n + 2) 0 0 ≃
      Σ (i : ↥(posSteps S)) (j : ↥(negSteps S)),
        GenDyckWalk S n (i.1.toNat - 1) ((-j.1).toNat - 1) where
  toFun w :=
    let si := w.1.steps 0
    have hv1 : 0 < w.1.vertexHeight 1 :=
      ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 1 (by omega) (by omega)
    have hsi_eq : (w.1.vertexHeight 1 : ℤ) = si := by
      have h1 := w.1.intCast_vertexHeight_succ (k := 0) (by omega)
      rw [w.1.vertexHeight_zero, Nat.cast_zero, zero_add] at h1
      rw [show (0 : ℤ) + w.1.steps ⟨0, by omega⟩ = w.1.steps 0 from zero_add _] at h1
      exact h1
    have hsi_mem : si ∈ posSteps S := mem_posSteps.mpr ⟨w.1.step_mem 0, by omega⟩
    let sj := w.1.steps (Fin.last (n + 1))
    have hvn1 : 0 < w.1.vertexHeight (n + 1) :=
      ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 (n + 1) (by omega) (by omega)
    have hsj_eq : (0 : ℤ) = (w.1.vertexHeight (n + 1) : ℤ) + sj := by
      have h1 := w.1.intCast_vertexHeight_succ (k := n + 1) (by omega)
      rw [w.1.vertexHeight_self, Nat.cast_zero] at h1
      exact h1
    have hsj_mem : sj ∈ negSteps S :=
      mem_negSteps.mpr ⟨w.1.step_mem (Fin.last (n + 1)), by omega⟩
    let mid := (w.1.take (n + 1) (by omega)).drop 1 (by omega)
    have hlow : ∀ k ≤ n, 1 ≤ mid.vertexHeight k := by
      intro k hk
      rw [GenDyckWalk.vertexHeight_drop _ (by omega),
        GenDyckWalk.vertexHeight_take w.1 (by omega) (by omega)]
      exact ((GenDyckWalk.isStrict_iff w.1).mp w.2).2.2 (1 + k) (by omega) (by omega)
    have hmid_a : mid.vertexHeight 0 - 1 = si.toNat - 1 := by
      rw [GenDyckWalk.vertexHeight_drop _ (by omega),
        GenDyckWalk.vertexHeight_take w.1 (by omega) (by omega), add_zero]
      omega
    have hmid_b : mid.vertexHeight n - 1 = (-sj).toNat - 1 := by
      rw [GenDyckWalk.vertexHeight_drop _ (by omega),
        GenDyckWalk.vertexHeight_take w.1 (by omega) (by omega), show 1 + n = n + 1 by omega]
      omega
    let w' : GenDyckWalk S n (si.toNat - 1) ((-sj).toNat - 1) :=
      (mid.lower hlow).castBounds
        (by simpa [GenDyckWalk.vertexHeight_zero] using hmid_a)
        (by simpa [GenDyckWalk.vertexHeight_self] using hmid_b)
    ⟨⟨si, hsi_mem⟩, ⟨sj, hsj_mem⟩, w'⟩
  invFun p :=
    let i := p.1
    let j := p.2.1
    let w' := p.2.2
    have hi := mem_posSteps.mp i.2
    have hj := mem_negSteps.mp j.2
    have hi_pos : (0 : ℤ) < i.1 := hi.2
    have hj_neg : j.1 < 0 := hj.2
    have hi_cast : ((0 : ℕ) : ℤ) + i.1 = (i.1.toNat : ℤ) := by omega
    have hj_cast : ((-j.1).toNat : ℤ) + j.1 = ((0 : ℕ) : ℤ) := by omega
    have hi_sub : i.1.toNat - 1 + 1 = i.1.toNat := by omega
    have hj_sub : (-j.1).toNat - 1 + 1 = (-j.1).toNat := by omega
    let w₁ : GenDyckWalk S n i.1.toNat (-j.1).toNat := (w'.lift 1).castBounds hi_sub hj_sub
    let w := (GenDyckWalk.cons i.1 hi.1 hi_cast w₁).snoc j.1 hj.1 hj_cast
    have hw_strict : w.IsStrict := by
      rw [GenDyckWalk.isStrict_iff]
      refine ⟨by omega, fun _ _ ↦ by omega, fun k hk1 hk2 ↦ ?_⟩
      cases k with
      | zero => omega
      | succ k' =>
        rw [GenDyckWalk.vertexHeight_snoc_of_le _ _ _ _ (by omega),
          GenDyckWalk.vertexHeight_cons_succ, GenDyckWalk.vertexHeight_castBounds,
          GenDyckWalk.vertexHeight_lift]
        omega
    ⟨w, hw_strict⟩
  left_inv w := by
    ext1; ext m
    refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · simp [GenDyckWalk.steps_snoc_last]
    · rw [GenDyckWalk.steps_snoc_castSucc]
      refine Fin.cases ?_ (fun l ↦ ?_) k
      · simp only [GenDyckWalk.steps_cons_zero]; rfl
      · simp only [GenDyckWalk.steps_cons_succ, GenDyckWalk.steps_castBounds,
          GenDyckWalk.steps_lift, GenDyckWalk.steps_lower, GenDyckWalk.steps_drop,
          GenDyckWalk.steps_take]
        congr 1; ext; simp [Fin.val_succ, Fin.val_castSucc]; omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩, w'⟩
    dsimp only
    have hi_pos : (0 : ℤ) < i := (mem_posSteps.mp hi).2
    have hj_neg : j < 0 := (mem_negSteps.mp hj).2
    have hi_sub : i.toNat - 1 + 1 = i.toNat := by omega
    have hj_sub : (-j).toNat - 1 + 1 = (-j).toNat := by omega
    let w := (GenDyckWalk.cons i (mem_posSteps.mp hi).1 (by omega : (0 : ℤ) + i = i.toNat)
      ((w'.lift 1).castBounds hi_sub hj_sub)).snoc j (mem_negSteps.mp hj).1
      (by omega : ((-j).toNat : ℤ) + j = (0 : ℕ))
    have hi0 : w.steps 0 = i := by
      change w.steps (0 : Fin (n + 1)).castSucc = i
      rw [GenDyckWalk.steps_snoc_castSucc, GenDyckWalk.steps_cons_zero]
    have hjL : w.steps (Fin.last (n + 1)) = j := GenDyckWalk.steps_snoc_last _ _ _ _
    have hsub : ∀ {i₁ i₂ : ↥(posSteps S)} (hi_eq : i₁ = i₂)
        {j₁ j₂ : ↥(negSteps S)} (hj_eq : j₁ = j₂)
        {u : GenDyckWalk S n (i₁.1.toNat - 1) ((-j₁.1).toNat - 1)}
        {v : GenDyckWalk S n (i₂.1.toNat - 1) ((-j₂.1).toNat - 1)},
        (∀ m : Fin n, u.steps m = v.steps m) →
        (⟨i₁, j₁, u⟩ :
          Σ (a : ↥(posSteps S)) (b : ↥(negSteps S)),
            GenDyckWalk S n (a.1.toNat - 1) ((-b.1).toNat - 1)) = ⟨i₂, j₂, v⟩ := by
      rintro i₁ i₂ rfl j₁ j₂ rfl u v hu
      congr 2; ext m; exact hu m
    refine hsub (Subtype.ext hi0) (Subtype.ext hjL) fun m ↦ ?_
    simp only [GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lower, GenDyckWalk.steps_drop,
      GenDyckWalk.steps_take]
    have hm : (⟨(⟨1 + m.1, by omega⟩ : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) =
        m.succ.castSucc := by
      ext; simp [Fin.val_castSucc, Fin.val_succ, Nat.add_comm]
    change w.steps (⟨(⟨1 + m.1, by omega⟩ : Fin (n + 1)).1, by omega⟩) = w'.steps m
    rw [hm]
    simp only [w, GenDyckWalk.steps_snoc_castSucc, GenDyckWalk.steps_cons_succ,
      GenDyckWalk.steps_castBounds, GenDyckWalk.steps_lift]

theorem twiceArea_strictDecompZeroZero {S : Finset ℤ} {n : ℕ}
    {w : StrictGenDyckWalk S (n + 2) 0 0} {i : ↥(posSteps S)} {j : ↥(negSteps S)}
    {w' : GenDyckWalk S n (i.1.toNat - 1) ((-j.1).toNat - 1)}
    (h : strictDecompZeroZero S n w = ⟨i, j, w'⟩) :
    w.1.twiceArea = i.1.toNat + (-j.1).toNat + w'.twiceArea + 2 * n := by
  have hi_pos : 0 < i.1 := (mem_posSteps.mp i.2).2
  have hj_neg : j.1 < 0 := (mem_negSteps.mp j.2).2
  have hw := congrArg (strictDecompZeroZero S n).symm h
  rw [Equiv.symm_apply_apply] at hw
  have hw1 := congrArg Subtype.val hw
  change w.1 = (GenDyckWalk.cons i.1 _ _ ((w'.lift 1).castBounds _ _)).snoc j.1 _ _ at hw1
  rw [hw1, GenDyckWalk.twiceArea_snoc, GenDyckWalk.twiceArea_cons,
    GenDyckWalk.twiceArea_castBounds, GenDyckWalk.twiceArea_lift, zero_add, mul_one]
  dsimp only
  omega

end Papers.arxiv_2305_09030
