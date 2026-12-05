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

public import Papers.arxiv_2305_09030.Walks

import Mathlib.Tactic.Ring

/-!
# Constructors, Shifts, and Step Operations on Generalized Dyck Walks

Structural constructors and transformations on `GenDyckWalk` (`empty`, `castLen`, `castBounds`,
`append`, `take`, `drop`, `lift`, `lower`, `cons`, `snoc`), together with positive/negative step
filters `posSteps` and `negSteps`, vertex-height lemmas, injectivity principles, and exact
`twiceArea` identities.

## Main declarations

- `Papers.«arxiv-2305.09030».GenDyckWalk.empty`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.castLen`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.castBounds`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.append`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.take`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.drop`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.lift`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.lower`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.cons`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.snoc`: basic walk constructors and transformations.
- `Papers.«arxiv-2305.09030».posSteps`, `Papers.«arxiv-2305.09030».negSteps`: positive and
  negative step subsets of `S`.

## Source correspondence

Formalizes the walk-shifting, step-removal, and concatenation operations underlying the
decompositions in `main.tex` (`arXiv:2305.09030`, lines 313–393
and 440–526).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset

namespace GenDyckWalk

/-! ### Prefix-sum helpers -/

private theorem sum_prefix_total {n k : ℕ} (f : Fin n → ℤ) (hk : n ≤ k) :
    (∑ i : Fin n, if (i : ℕ) < k then f i else 0) = ∑ i : Fin n, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

private theorem sum_fin_take {n k j : ℕ} (hk : k ≤ n) (hjk : j ≤ k) (f : Fin n → ℤ) :
    (∑ i : Fin k, if (i : ℕ) < j then f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ else 0) =
      ∑ i : Fin n, if (i : ℕ) < j then f i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, lt_of_lt_of_le hi hjk⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fin_split {n k : ℕ} (hk : k ≤ n) (j : ℕ) (f : Fin n → ℤ) :
    (∑ i : Fin n, if (i : ℕ) < k + j then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin (n - k), if (i : ℕ) < j then f ⟨k + i.1, by omega⟩ else 0 := by
  have hcast :
      (∑ i : Fin n, if (i : ℕ) < k + j then f i else 0) =
        ∑ i : Fin (k + (n - k)),
          if (i : ℕ) < k + j then f ⟨i.1, by omega⟩ else 0 :=
    Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hk).symm) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add]
  congr 1
  · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (sum_fin_take hk le_rfl f)
    have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + j := by omega
    simp [Fin.val_castAdd, h1, h2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.val_natAdd]

/-! ### Empty, length/endpoint casts, and concatenation -/

/-- The empty walk of length `0` staying at `(0, a)`. -/
def empty (S : Finset ℤ) (a : ℕ) : GenDyckWalk S 0 a a where
  steps := Fin.elim0
  step_mem i := i.elim0
  height_nonneg _ _ := by simp
  final_eq := by simp

theorem twiceArea_empty (S : Finset ℤ) (a : ℕ) : (empty S a).twiceArea = 0 :=
  twiceArea_zero _

@[simp] theorem vertexHeight_empty (S : Finset ℤ) (a k : ℕ) :
    (empty S a).vertexHeight k = a :=
  vertexHeight_eq_of_le _ (Nat.zero_le k)

/-- Cast the length of a generalized Dyck walk along a proof `n₁ = n₂`. -/
def castLen {S : Finset ℤ} {n₁ n₂ a b : ℕ} (h : n₁ = n₂)
    (w : GenDyckWalk S n₁ a b) : GenDyckWalk S n₂ a b where
  steps i := w.steps ⟨i.1, h ▸ i.2⟩
  step_mem i := w.step_mem ⟨i.1, h ▸ i.2⟩
  height_nonneg k hk := by subst h; exact w.height_nonneg k hk
  final_eq := by subst h; exact w.final_eq

@[simp] theorem steps_castLen {S : Finset ℤ} {n₁ n₂ a b : ℕ} (h : n₁ = n₂)
    (w : GenDyckWalk S n₁ a b) (i : Fin n₂) :
    (w.castLen h).steps i = w.steps ⟨i.1, h ▸ i.2⟩ := by
  subst h; unfold castLen; rfl

@[simp] theorem castLen_rfl {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.castLen rfl = w := by
  ext i; simp

@[simp] theorem castLen_castLen {S : Finset ℤ} {n₁ n₂ n₃ a b : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (w : GenDyckWalk S n₁ a b) :
    (w.castLen h₁).castLen h₂ = w.castLen (h₁.trans h₂) := by
  subst h₁ h₂; ext i; simp

theorem castLen_inj {S : Finset ℤ} {n₁ n₂ a b : ℕ} (h : n₁ = n₂)
    {w₁ w₂ : GenDyckWalk S n₁ a b} (heq : w₁.castLen h = w₂.castLen h) : w₁ = w₂ := by
  subst h; simpa using heq

@[simp] theorem vertexHeight_castLen {S : Finset ℤ} {n₁ n₂ a b : ℕ} (h : n₁ = n₂)
    (w : GenDyckWalk S n₁ a b) (k : ℕ) :
    (w.castLen h).vertexHeight k = w.vertexHeight k := by
  subst h; simp

@[simp] theorem twiceArea_castLen {S : Finset ℤ} {n₁ n₂ a b : ℕ} (h : n₁ = n₂)
    (w : GenDyckWalk S n₁ a b) :
    (w.castLen h).twiceArea = w.twiceArea := by
  subst h; simp

/-- Cast the endpoint heights of a generalized Dyck walk along `a₁ = a₂` and `b₁ = b₂`. -/
def castBounds {S : Finset ℤ} {n a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (w : GenDyckWalk S n a₁ b₁) : GenDyckWalk S n a₂ b₂ where
  steps := w.steps
  step_mem := w.step_mem
  height_nonneg := ha ▸ w.height_nonneg
  final_eq := ha ▸ hb ▸ w.final_eq

@[simp] theorem steps_castBounds {S : Finset ℤ} {n a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (w : GenDyckWalk S n a₁ b₁) (i : Fin n) :
    (w.castBounds ha hb).steps i = w.steps i := by
  unfold castBounds; rfl

@[simp] theorem castBounds_rfl {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.castBounds rfl rfl = w := by
  ext i; simp

@[simp] theorem castBounds_castBounds {S : Finset ℤ} {n a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
    (w : GenDyckWalk S n a₁ b₁) :
    (w.castBounds ha₁ hb₁).castBounds ha₂ hb₂ =
      w.castBounds (ha₁.trans ha₂) (hb₁.trans hb₂) := by
  ext i; simp

theorem castBounds_inj {S : Finset ℤ} {n a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {w₁ w₂ : GenDyckWalk S n a₁ b₁} (heq : w₁.castBounds ha hb = w₂.castBounds ha hb) :
    w₁ = w₂ := by
  ext i
  simpa [steps_castBounds] using congrArg (fun w ↦ w.steps i) heq

@[simp] theorem vertexHeight_castBounds {S : Finset ℤ} {n a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (w : GenDyckWalk S n a₁ b₁) (k : ℕ) :
    (w.castBounds ha hb).vertexHeight k = w.vertexHeight k := by
  subst ha hb; simp

@[simp] theorem twiceArea_castBounds {S : Finset ℤ} {n a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (w : GenDyckWalk S n a₁ b₁) :
    (w.castBounds ha hb).twiceArea = w.twiceArea := by
  subst ha hb; simp

private theorem append_sum_split {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) (k : ℕ) :
    (a : ℤ) + ∑ i : Fin (m + n),
      (if (i : ℕ) < k then
        (if h : (i : ℕ) < m then w₁.steps ⟨i.1, h⟩ else w₂.steps ⟨i.1 - m, by omega⟩)
      else 0) =
      if k ≤ m then (a : ℤ) + ∑ i : Fin m, if (i : ℕ) < k then w₁.steps i else 0
      else (c : ℤ) + ∑ i : Fin n, if (i : ℕ) < k - m then w₂.steps i else 0 := by
  rw [Fin.sum_univ_add]
  have hL :
      (∑ i : Fin m,
        if ((Fin.castAdd n i : Fin (m + n)) : ℕ) < k then
          (if h : ((Fin.castAdd n i : Fin (m + n)) : ℕ) < m then
            w₁.steps ⟨(Fin.castAdd n i : Fin (m + n)).1, h⟩
          else w₂.steps ⟨(Fin.castAdd n i : Fin (m + n)).1 - m, by omega⟩)
        else 0) =
        ∑ i : Fin m, if (i : ℕ) < k then w₁.steps i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.val_castAdd, i.isLt]
  have hR :
      (∑ i : Fin n,
        if ((Fin.natAdd m i : Fin (m + n)) : ℕ) < k then
          (if h : ((Fin.natAdd m i : Fin (m + n)) : ℕ) < m then
            w₁.steps ⟨(Fin.natAdd m i : Fin (m + n)).1, h⟩
          else w₂.steps ⟨(Fin.natAdd m i : Fin (m + n)).1 - m, by omega⟩)
        else 0) =
        ∑ i : Fin n, if (i : ℕ) < k - m then w₂.steps i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬m + (i : ℕ) < m := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  rw [hL, hR]
  split_ifs with hkm
  · have hzero : (∑ i : Fin n, if (i : ℕ) < k - m then w₂.steps i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : k - m = 0 := by omega
      simp [this]
    rw [hzero, add_zero]
  · have hfull : (∑ i : Fin m, if (i : ℕ) < k then w₁.steps i else 0) = ∑ i : Fin m, w₁.steps i :=
      sum_prefix_total _ (by omega)
    rw [hfull, ← add_assoc, w₁.final_eq]

/-- Concatenate a walk from `a` to `c` of length `m` with a walk from `c` to `b` of length `n`. -/
def append {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) : GenDyckWalk S (m + n) a b where
  steps i := if h : (i : ℕ) < m then w₁.steps ⟨i.1, h⟩ else w₂.steps ⟨i.1 - m, by omega⟩
  step_mem i := by
    split_ifs
    · exact w₁.step_mem _
    · exact w₂.step_mem _
  height_nonneg k _ := by
    rw [append_sum_split w₁ w₂ k]
    split_ifs
    · exact w₁.prefixSum_nonneg k
    · exact w₂.prefixSum_nonneg (k - m)
  final_eq := by
    rw [← sum_prefix_total _ le_rfl, append_sum_split w₁ w₂ (m + n)]
    split_ifs with hkm
    · have hn : n = 0 := by omega
      subst hn
      rw [sum_prefix_total w₁.steps (by omega), w₁.final_eq]
      have h2 := w₂.final_eq
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h2
      exact h2
    · rw [sum_prefix_total w₂.steps (by omega), w₂.final_eq]

@[simp] theorem steps_append_left {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) (i : Fin m) :
    (w₁.append w₂).steps (Fin.castAdd n i) = w₁.steps i := by
  unfold append
  simp [Fin.val_castAdd, i.isLt]

@[simp] theorem steps_append_right {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) (i : Fin n) :
    (w₁.append w₂).steps (Fin.natAdd m i) = w₂.steps i := by
  unfold append
  have hnot : ¬m + (i : ℕ) < m := by omega
  simp [Fin.val_natAdd, hnot]

theorem vertexHeight_append_left {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) {k : ℕ} (hk : k ≤ m) :
    (w₁.append w₂).vertexHeight k = w₁.vertexHeight k := by
  have h : (((w₁.append w₂).vertexHeight k : ℕ) : ℤ) = (w₁.vertexHeight k : ℤ) := by
    rw [(w₁.append w₂).intCast_vertexHeight k, w₁.intCast_vertexHeight k]
    unfold append
    dsimp only
    have hsp := append_sum_split w₁ w₂ k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hsp
    exact hsp
  exact Int.ofNat.inj h

theorem vertexHeight_append_right {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) (k : ℕ) :
    (w₁.append w₂).vertexHeight (m + k) = w₂.vertexHeight k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [add_zero, vertexHeight_append_left w₁ w₂ le_rfl, w₁.vertexHeight_self,
      w₂.vertexHeight_zero]
  · have h : (((w₁.append w₂).vertexHeight (m + k) : ℕ) : ℤ) = (w₂.vertexHeight k : ℤ) := by
      rw [(w₁.append w₂).intCast_vertexHeight (m + k), w₂.intCast_vertexHeight k]
      unfold append
      dsimp only
      have hsp := append_sum_split w₁ w₂ (m + k)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left] at hsp
      exact hsp
    exact Int.ofNat.inj h

@[simp] theorem twiceArea_append {S : Finset ℤ} {m n a c b : ℕ}
    (w₁ : GenDyckWalk S m a c) (w₂ : GenDyckWalk S n c b) :
    (w₁.append w₂).twiceArea = w₁.twiceArea + w₂.twiceArea := by
  rw [twiceArea_def, twiceArea_def, twiceArea_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castAdd]
    rw [vertexHeight_append_left w₁ w₂ (Nat.le_of_lt i.isLt),
      vertexHeight_append_left w₁ w₂ i.isLt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_natAdd]
    rw [vertexHeight_append_right w₁ w₂ i.1,
      show m + (i : ℕ) + 1 = m + (i.1 + 1) by omega,
      vertexHeight_append_right w₁ w₂ (i.1 + 1)]

theorem append_inj {S : Finset ℤ} {m n a c b : ℕ}
    {w₁ w₁' : GenDyckWalk S m a c} {w₂ w₂' : GenDyckWalk S n c b}
    (h : w₁.append w₂ = w₁'.append w₂') : w₁ = w₁' ∧ w₂ = w₂' := by
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrArg (fun w ↦ w.steps (Fin.castAdd n i)) h
    simpa [steps_append_left] using hi
  · ext i
    have hi := congrArg (fun w ↦ w.steps (Fin.natAdd m i)) h
    simpa [steps_append_right] using hi

/-! ### Prefix (`take`) and suffix (`drop`) splits -/

/-- The prefix of `w` consisting of its first `k` steps (`k ≤ n`). -/
def take {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) (hk : k ≤ n) :
    GenDyckWalk S k a (w.vertexHeight k) where
  steps i := w.steps ⟨i.1, lt_of_lt_of_le i.isLt hk⟩
  step_mem i := w.step_mem _
  height_nonneg j hj := by
    rw [sum_fin_take hk hj]
    exact w.prefixSum_nonneg j
  final_eq := by
    rw [← sum_prefix_total _ le_rfl, sum_fin_take hk le_rfl, w.intCast_vertexHeight k]

@[simp] theorem steps_take {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    (w.take k hk).steps i = w.steps ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ := by
  unfold take; rfl

theorem vertexHeight_take {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    {k : ℕ} (hk : k ≤ n) {j : ℕ} (hj : j ≤ k) :
    (w.take k hk).vertexHeight j = w.vertexHeight j := by
  have h : (((w.take k hk).vertexHeight j : ℕ) : ℤ) = (w.vertexHeight j : ℤ) := by
    rw [intCast_vertexHeight, intCast_vertexHeight]
    simp only [steps_take]
    congr 1
    exact sum_fin_take hk hj w.steps
  exact Int.ofNat.inj h

/-- The suffix of `w` obtained by dropping the first `k` steps (`k ≤ n`). -/
def drop {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) (hk : k ≤ n) :
    GenDyckWalk S (n - k) (w.vertexHeight k) b where
  steps i := w.steps ⟨k + i.1, by omega⟩
  step_mem i := w.step_mem _
  height_nonneg j _ := by
    have hsp := sum_fin_split hk j w.steps
    have hnonneg := w.prefixSum_nonneg (k + j)
    rw [w.intCast_vertexHeight k]
    linarith
  final_eq := by
    rw [← sum_prefix_total _ le_rfl]
    have hsp := sum_fin_split hk (n - k) w.steps
    rw [sum_prefix_total w.steps (by omega)] at hsp
    have hfin := w.final_eq
    rw [w.intCast_vertexHeight k]
    linarith

@[simp] theorem steps_drop {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (k : ℕ) (hk : k ≤ n) (i : Fin (n - k)) :
    (w.drop k hk).steps i = w.steps ⟨k + i.1, by omega⟩ := by
  unfold drop; rfl

theorem vertexHeight_drop {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    {k : ℕ} (hk : k ≤ n) (j : ℕ) :
    (w.drop k hk).vertexHeight j = w.vertexHeight (k + j) := by
  have h : (((w.drop k hk).vertexHeight j : ℕ) : ℤ) = (w.vertexHeight (k + j) : ℤ) := by
    rw [(w.drop k hk).intCast_vertexHeight j, w.intCast_vertexHeight (k + j),
      w.intCast_vertexHeight k]
    simp only [steps_drop]
    have hsp := sum_fin_split hk j w.steps
    linarith
  exact Int.ofNat.inj h

theorem castLen_append_take_drop {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (k : ℕ) (hk : k ≤ n) :
    ((w.take k hk).append (w.drop k hk)).castLen (Nat.add_sub_of_le hk) = w := by
  ext i
  rw [steps_castLen]
  by_cases hi : (i : ℕ) < k
  · have h := steps_append_left (w.take k hk) (w.drop k hk) ⟨i.1, hi⟩
    have hcast :
        Fin.castAdd (n - k) (⟨i.1, hi⟩ : Fin k) = ⟨i.1, (Nat.add_sub_of_le hk).symm ▸ i.2⟩ := by
      ext; rfl
    rw [← hcast, h, steps_take]
  · have h := steps_append_right (w.take k hk) (w.drop k hk) ⟨i.1 - k, by omega⟩
    have hnat : Fin.natAdd k (⟨i.1 - k, by omega⟩ : Fin (n - k)) =
        ⟨i.1, (Nat.add_sub_of_le hk).symm ▸ i.2⟩ := by
      ext; simp; omega
    rw [← hnat, h, steps_drop]
    congr 1; ext; dsimp only; omega

theorem twiceArea_take_add_drop {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (k : ℕ) (hk : k ≤ n) :
    (w.take k hk).twiceArea + (w.drop k hk).twiceArea = w.twiceArea := by
  rw [← twiceArea_append, ← twiceArea_castLen (Nat.add_sub_of_le hk), castLen_append_take_drop]

/-! ### Vertical lift, lowering, and single-step `cons`/`snoc` -/

/-- Vertically shift a generalized Dyck walk upward by `c : ℕ`. -/
def lift {S : Finset ℤ} {n a b : ℕ} (c : ℕ)
    (w : GenDyckWalk S n a b) : GenDyckWalk S n (a + c) (b + c) where
  steps := w.steps
  step_mem := w.step_mem
  height_nonneg k hk := by
    have h := w.height_nonneg k hk
    push_cast
    omega
  final_eq := by
    have h := w.final_eq
    push_cast
    omega

@[simp] theorem steps_lift {S : Finset ℤ} {n a b : ℕ} (c : ℕ)
    (w : GenDyckWalk S n a b) (i : Fin n) :
    (w.lift c).steps i = w.steps i := by
  unfold lift; rfl

theorem lift_inj {S : Finset ℤ} {n a b : ℕ} (c : ℕ)
    {w₁ w₂ : GenDyckWalk S n a b} (heq : w₁.lift c = w₂.lift c) : w₁ = w₂ := by
  ext i
  simpa [steps_lift] using congrArg (fun w ↦ w.steps i) heq

@[simp] theorem vertexHeight_lift {S : Finset ℤ} {n a b : ℕ} (c : ℕ)
    (w : GenDyckWalk S n a b) (k : ℕ) :
    (w.lift c).vertexHeight k = w.vertexHeight k + c := by
  have h : (((w.lift c).vertexHeight k : ℕ) : ℤ) = ((w.vertexHeight k + c : ℕ) : ℤ) := by
    rw [(w.lift c).intCast_vertexHeight k]
    simp only [steps_lift]
    push_cast
    rw [w.intCast_vertexHeight k]
    ring
  exact Int.ofNat.inj h

@[simp] theorem twiceArea_lift {S : Finset ℤ} {n a b : ℕ} (c : ℕ)
    (w : GenDyckWalk S n a b) :
    (w.lift c).twiceArea = w.twiceArea + 2 * c * n := by
  rw [twiceArea_def, twiceArea_def]
  simp only [vertexHeight_lift]
  have hsum :
      (∑ i : Fin n, (w.vertexHeight i + c + (w.vertexHeight (i + 1) + c))) =
        ∑ i : Fin n, ((w.vertexHeight i + w.vertexHeight (i + 1)) + 2 * c) :=
    Finset.sum_congr rfl fun _ _ ↦ by omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Vertically lower a walk staying in `y ≥ 1` by `1` unit. -/
def lower {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (h : ∀ k ≤ n, 1 ≤ w.vertexHeight k) : GenDyckWalk S n (a - 1) (b - 1) where
  steps := w.steps
  step_mem := w.step_mem
  height_nonneg k hk := by
    have ha : 1 ≤ a := by simpa using h 0 (Nat.zero_le n)
    have hk1 := h k hk
    have hcast := w.intCast_vertexHeight k
    omega
  final_eq := by
    have ha : 1 ≤ a := by simpa using h 0 (Nat.zero_le n)
    have hb : 1 ≤ b := by simpa using h n le_rfl
    have hfin := w.final_eq
    omega

@[simp] theorem steps_lower {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (h : ∀ k ≤ n, 1 ≤ w.vertexHeight k) (i : Fin n) :
    (w.lower h).steps i = w.steps i := by
  unfold lower; rfl

theorem vertexHeight_lower {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (h : ∀ k ≤ n, 1 ≤ w.vertexHeight k) (k : ℕ) :
    (w.lower h).vertexHeight k = w.vertexHeight k - 1 := by
  have ha : 1 ≤ a := by simpa using h 0 (Nat.zero_le n)
  by_cases hk : k ≤ n
  · have hk1 := h k hk
    have hcast : (((w.lower h).vertexHeight k : ℕ) : ℤ) = ((w.vertexHeight k - 1 : ℕ) : ℤ) := by
      rw [(w.lower h).intCast_vertexHeight k, Nat.cast_sub hk1, w.intCast_vertexHeight k]
      simp only [steps_lower]
      omega
    exact Int.ofNat.inj hcast
  · rw [vertexHeight_eq_of_le _ (by omega), vertexHeight_eq_of_le _ (by omega)]

theorem twiceArea_lower {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (h : ∀ k ≤ n, 1 ≤ w.vertexHeight k) :
    (w.lower h).twiceArea + 2 * n = w.twiceArea := by
  have ha : 1 ≤ a := by simpa using h 0 (Nat.zero_le n)
  have hb : 1 ≤ b := by simpa using h n le_rfl
  have hlift : ((w.lower h).lift 1).castBounds (by omega) (by omega) = w := by
    ext i; simp
  have haa := congrArg GenDyckWalk.twiceArea hlift
  rw [twiceArea_castBounds, twiceArea_lift, mul_one] at haa
  exact haa

/-- Prepend a single step `s ∈ S` from `(0, a)` to `(1, a')` to a walk from `(0, a')` to `b`. -/
def cons {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) :
    GenDyckWalk S (n + 1) a b where
  steps := Fin.cons (α := fun _ ↦ ℤ) s w.steps
  step_mem i := Fin.cases hs w.step_mem i
  height_nonneg k _ := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [Fin.sum_univ_succ]
      have hhd : (if ((0 : Fin (n + 1)) : ℕ) < k' + 1 then
          Fin.cons (α := fun _ ↦ ℤ) s w.steps 0 else 0) = s := by
        simp [Fin.cons_zero]
      have htl : (∑ i : Fin n, if ((i.succ : Fin (n + 1)) : ℕ) < k' + 1 then
          Fin.cons (α := fun _ ↦ ℤ) s w.steps i.succ else 0) =
          ∑ i : Fin n, if (i : ℕ) < k' then w.steps i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_succ, Fin.cons_succ]
      rw [hhd, htl, ← add_assoc, ha']
      exact w.prefixSum_nonneg k'
  final_eq := by
    rw [Fin.sum_univ_succ, Fin.cons_zero, ← add_assoc, ha']
    simpa [Fin.cons_succ] using w.final_eq

@[simp] theorem steps_cons_zero {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) :
    (cons s hs ha' w).steps 0 = s := by
  unfold cons; rfl

@[simp] theorem steps_cons_succ {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) (i : Fin n) :
    (cons s hs ha' w).steps i.succ = w.steps i := by
  unfold cons; rfl

theorem cons_inj {S : Finset ℤ} {n a a' b : ℕ} {s : ℤ} {hs : s ∈ S}
    {ha' : (a : ℤ) + s = (a' : ℤ)} {w₁ w₂ : GenDyckWalk S n a' b}
    (heq : cons s hs ha' w₁ = cons s hs ha' w₂) : w₁ = w₂ := by
  ext i
  simpa [steps_cons_succ] using congrArg (fun w ↦ w.steps i.succ) heq

theorem vertexHeight_cons_zero {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) :
    (cons s hs ha' w).vertexHeight 0 = a :=
  vertexHeight_zero _

@[simp] theorem vertexHeight_cons_succ {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) (k : ℕ) :
    (cons s hs ha' w).vertexHeight (k + 1) = w.vertexHeight k := by
  have h : (((cons s hs ha' w).vertexHeight (k + 1) : ℕ) : ℤ) = (w.vertexHeight k : ℤ) := by
    rw [(cons s hs ha' w).intCast_vertexHeight (k + 1), w.intCast_vertexHeight k,
      Fin.sum_univ_succ]
    have hhd : (if ((0 : Fin (n + 1)) : ℕ) < k + 1 then
        (cons s hs ha' w).steps 0 else 0) = s := by
      simp
    have htl : (∑ i : Fin n, if ((i.succ : Fin (n + 1)) : ℕ) < k + 1 then
        (cons s hs ha' w).steps i.succ else 0) =
        ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_succ]
    rw [hhd, htl, ← add_assoc, ha']
  exact Int.ofNat.inj h

@[simp] theorem twiceArea_cons {S : Finset ℤ} {n a a' b : ℕ} (s : ℤ) (hs : s ∈ S)
    (ha' : (a : ℤ) + s = (a' : ℤ)) (w : GenDyckWalk S n a' b) :
    (cons s hs ha' w).twiceArea = a + a' + w.twiceArea := by
  rw [twiceArea_def, twiceArea_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, vertexHeight_cons_succ, Fin.val_succ]
  rw [vertexHeight_zero, w.vertexHeight_zero]

/-- Append a single step `s ∈ S` from `(n, b')` to `(n + 1, b)` after a walk from `a` to `b'`. -/
def snoc {S : Finset ℤ} {n a b' b : ℕ} (w : GenDyckWalk S n a b')
    (s : ℤ) (hs : s ∈ S) (hb : (b' : ℤ) + s = (b : ℤ)) :
    GenDyckWalk S (n + 1) a b where
  steps := Fin.snoc (α := fun _ ↦ ℤ) w.steps s
  step_mem i := Fin.lastCases (by simpa using hs) (fun j ↦ by simpa using w.step_mem j) i
  height_nonneg k _ := by
    by_cases hkn : k ≤ n
    · rw [Fin.sum_univ_castSucc]
      have hlast : (if ((Fin.last n : Fin (n + 1)) : ℕ) < k then
          Fin.snoc (α := fun _ ↦ ℤ) w.steps s (Fin.last n) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_last] at h; omega
      have hinit : (∑ i : Fin n, if ((i.castSucc : Fin (n + 1)) : ℕ) < k then
          Fin.snoc (α := fun _ ↦ ℤ) w.steps s i.castSucc else 0) =
          ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Fin.val_castSucc]
          rw [Fin.snoc_castSucc]
      rw [hlast, add_zero, hinit]
      exact w.height_nonneg k hkn
    · have hkn' : k = n + 1 := by omega
      subst hkn'
      rw [sum_prefix_total _ le_rfl, Fin.sum_univ_castSucc, Fin.snoc_last]
      have hinit : (∑ i : Fin n, Fin.snoc (α := fun _ ↦ ℤ) w.steps s i.castSucc) =
          ∑ i : Fin n, w.steps i :=
        Finset.sum_congr rfl fun i _ ↦ Fin.snoc_castSucc (α := fun _ ↦ ℤ) s w.steps i
      rw [hinit, ← add_assoc, w.final_eq, hb]
      exact Int.natCast_nonneg b
  final_eq := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    have hinit : (∑ i : Fin n, Fin.snoc (α := fun _ ↦ ℤ) w.steps s i.castSucc) =
        ∑ i : Fin n, w.steps i :=
      Finset.sum_congr rfl fun i _ ↦ Fin.snoc_castSucc (α := fun _ ↦ ℤ) s w.steps i
    rw [hinit, ← add_assoc, w.final_eq, hb]

@[simp] theorem steps_snoc_castSucc {S : Finset ℤ} {n a b' b : ℕ}
    (w : GenDyckWalk S n a b') (s : ℤ) (hs : s ∈ S) (hb : (b' : ℤ) + s = (b : ℤ))
    (i : Fin n) :
    (w.snoc s hs hb).steps i.castSucc = w.steps i := by
  unfold snoc
  exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) s w.steps i

@[simp] theorem steps_snoc_last {S : Finset ℤ} {n a b' b : ℕ}
    (w : GenDyckWalk S n a b') (s : ℤ) (hs : s ∈ S) (hb : (b' : ℤ) + s = (b : ℤ)) :
    (w.snoc s hs hb).steps (Fin.last n) = s := by
  unfold snoc
  exact Fin.snoc_last (α := fun _ ↦ ℤ) s w.steps

theorem snoc_inj {S : Finset ℤ} {n a b' b : ℕ} {w₁ w₂ : GenDyckWalk S n a b'}
    {s : ℤ} {hs : s ∈ S} {hb : (b' : ℤ) + s = (b : ℤ)}
    (heq : w₁.snoc s hs hb = w₂.snoc s hs hb) : w₁ = w₂ := by
  ext i
  simpa [steps_snoc_castSucc] using congrArg (fun w ↦ w.steps i.castSucc) heq

theorem vertexHeight_snoc_of_le {S : Finset ℤ} {n a b' b : ℕ}
    (w : GenDyckWalk S n a b') (s : ℤ) (hs : s ∈ S) (hb : (b' : ℤ) + s = (b : ℤ))
    {k : ℕ} (hk : k ≤ n) :
    (w.snoc s hs hb).vertexHeight k = w.vertexHeight k := by
  have h : (((w.snoc s hs hb).vertexHeight k : ℕ) : ℤ) = (w.vertexHeight k : ℤ) := by
    rw [intCast_vertexHeight, intCast_vertexHeight, Fin.sum_univ_castSucc]
    have hlast : (if ((Fin.last n : Fin (n + 1)) : ℕ) < k then
        (w.snoc s hs hb).steps (Fin.last n) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_last] at h; omega
    have hinit : (∑ i : Fin n, if ((i.castSucc : Fin (n + 1)) : ℕ) < k then
        (w.snoc s hs hb).steps i.castSucc else 0) =
        ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]
    rw [hlast, add_zero, hinit]
  exact Int.ofNat.inj h

@[simp] theorem twiceArea_snoc {S : Finset ℤ} {n a b' b : ℕ}
    (w : GenDyckWalk S n a b') (s : ℤ) (hs : s ∈ S) (hb : (b' : ℤ) + s = (b : ℤ)) :
    (w.snoc s hs hb).twiceArea = w.twiceArea + b' + b := by
  rw [twiceArea_def, twiceArea_def, Fin.sum_univ_castSucc]
  have hinit :
      (∑ i : Fin n,
        ((w.snoc s hs hb).vertexHeight (i.castSucc : Fin (n + 1)) +
          (w.snoc s hs hb).vertexHeight ((i.castSucc : Fin (n + 1)) + 1))) =
        ∑ i : Fin n, (w.vertexHeight i + w.vertexHeight (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc]
    rw [vertexHeight_snoc_of_le w s hs hb (Nat.le_of_lt i.isLt),
      vertexHeight_snoc_of_le w s hs hb i.isLt]
  rw [hinit]
  simp only [Fin.val_last]
  rw [vertexHeight_snoc_of_le w s hs hb le_rfl, w.vertexHeight_self, vertexHeight_self]
  omega

end GenDyckWalk

/-! ### Positive and negative step subsets -/

/-- The finite subset of strictly positive steps in `S`. -/
def posSteps (S : Finset ℤ) : Finset ℤ :=
  S.filter (0 < ·)

@[simp] theorem mem_posSteps {S : Finset ℤ} {i : ℤ} :
    i ∈ posSteps S ↔ i ∈ S ∧ 0 < i := by
  unfold posSteps; exact Finset.mem_filter

/-- The finite subset of strictly negative steps in `S`. -/
def negSteps (S : Finset ℤ) : Finset ℤ :=
  S.filter (· < 0)

@[simp] theorem mem_negSteps {S : Finset ℤ} {j : ℤ} :
    j ∈ negSteps S ↔ j ∈ S ∧ j < 0 := by
  unfold negSteps; exact Finset.mem_filter

end Papers.arxiv_2305_09030
