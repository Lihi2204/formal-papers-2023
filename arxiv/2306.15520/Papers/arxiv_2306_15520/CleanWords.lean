module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.GroupWordCount

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Clean Words and Boundary Decompositions for Free-Group Counting Functions

Shared list-replication helpers in `WordCount`, clean words with respect to a generator `a₁` in
`FreeGroup α`, power-evaluation linearity on clean words, and prefix/suffix
boundary operators `deltaHead` and `deltaLast` with one-sided and two-sided boundary
decompositions.

## Main declarations

- `Papers.arxiv_2306_15520.WordCount.list_ne_replicate_of_head?_ne`,
  `Papers.arxiv_2306_15520.WordCount.list_ne_replicate_of_getLast?_ne`,
  `Papers.arxiv_2306_15520.WordCount.list_reverse_flatten_replicate`,
  `Papers.arxiv_2306_15520.WordCount.list_exists_flatten_replicate_eq_append`.
- `Papers.arxiv_2306_15520.FreeGroup.IsCleanWord`,
  `Papers.arxiv_2306_15520.FreeGroup.isCleanWord_def`,
  `Papers.arxiv_2306_15520.FreeGroup.isCleanWord_iff`.
- `Papers.arxiv_2306_15520.FreeGroup.toWord_inv_of_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.toWord_mul_eq_append`,
  `Papers.arxiv_2306_15520.FreeGroup.toWord_mul_of_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.toWord_inv_of_pow_mul`,
  `Papers.arxiv_2306_15520.FreeGroup.toWord_mul_inv_of_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.toWord_pow_eq_flatten`.
- `Papers.arxiv_2306_15520.FreeGroup.cleanWord_mul_pow_eval`,
  `Papers.arxiv_2306_15520.FreeGroup.inv_pow_mul_cleanWord_eval`,
  `Papers.arxiv_2306_15520.FreeGroup.inv_zpow_mul_cleanWord_eval`.
- `Papers.arxiv_2306_15520.FreeGroup.deltaHead`,
  `Papers.arxiv_2306_15520.FreeGroup.deltaHead_def`,
  `Papers.arxiv_2306_15520.FreeGroup.deltaLast`,
  `Papers.arxiv_2306_15520.FreeGroup.deltaLast_def`,
  `Papers.arxiv_2306_15520.FreeGroup.eval_of_mul_eq_add_deltaHead`,
  `Papers.arxiv_2306_15520.FreeGroup.eval_mul_inv_of_eq_add_deltaLast`,
  `Papers.arxiv_2306_15520.FreeGroup.eval_of_mul_mul_inv_of_eq`.

## Source correspondence

- `\label{prop:1}` (`main.tex`):
  `FreeGroup.IsCleanWord`, `FreeGroup.cleanWord_mul_pow_eval`,
  `FreeGroup.inv_pow_mul_cleanWord_eval`, `FreeGroup.inv_zpow_mul_cleanWord_eval`.
- `\label{lemm:find}` (`main.tex`):
  `FreeGroup.deltaHead`, `FreeGroup.deltaLast`,
  `FreeGroup.eval_of_mul_eq_add_deltaHead`,
  `FreeGroup.eval_mul_inv_of_eq_add_deltaLast`,
  `FreeGroup.eval_of_mul_mul_inv_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace WordCount

section ListHelpers

/-- A nonempty list whose first element is not `c` cannot equal `List.replicate m c`. -/
theorem list_ne_replicate_of_head?_ne {β : Type*} {c : β} {z : List β}
    (hz : z ≠ []) (hhead : z.head? ≠ some c) : ∀ m : ℕ, z ≠ List.replicate m c := by
  intro m hm
  cases m with
  | zero => exact hz hm
  | succ _ => apply hhead; rw [hm, List.replicate_succ, List.head?_cons]

/-- A nonempty list whose last element is not `c` cannot equal `List.replicate m c`. -/
theorem list_ne_replicate_of_getLast?_ne {β : Type*} {c : β} {z : List β}
    (hz : z ≠ []) (hlast : z.getLast? ≠ some c) : ∀ m : ℕ, z ≠ List.replicate m c := by
  intro m hm
  cases m with | zero => exact hz hm | succ _ => apply hlast; rw [hm, List.getLast?_replicate]; simp

/-- Reversing the concatenation of `k` copies of `L` equals concatenating `k` copies of
`L.reverse`. -/
theorem list_reverse_flatten_replicate {β : Type*} (k : ℕ) (L : List β) :
    (List.replicate k L).flatten.reverse = (List.replicate k L.reverse).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
      List.replicate_succ', List.flatten_append, List.flatten_singleton]

/-- Concatenating `n + 1` copies of `A ++ B` ends with `B`. -/
theorem list_exists_flatten_replicate_eq_append {β : Type*} (A B : List β) (n : ℕ) :
    ∃ p : List β, (List.replicate (n + 1) (A ++ B)).flatten = p ++ B := by
  induction n with
  | zero => exact ⟨A, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ B ++ A, by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, hp]; simp⟩

end ListHelpers

end WordCount

namespace FreeGroup

section CleanWords

variable {α : Type*}

/-- A non-identity reduced word in `_root_.FreeGroup α` is clean with respect to `a₁` if neither
its first nor its last letter is `a₁` or `a₁⁻¹`. -/
def IsCleanWord (a₁ : α) (w : _root_.FreeGroup α) : Prop := by
  classical exact
    w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, true) ∧ w.toWord.head? ≠ some (a₁, false) ∧
      w.toWord.getLast? ≠ some (a₁, true) ∧ w.toWord.getLast? ≠ some (a₁, false)

/-- Definitional unfolding of `FreeGroup.IsCleanWord`. -/
theorem isCleanWord_def (a₁ : α) (w : _root_.FreeGroup α) :
    IsCleanWord a₁ w = by
      classical exact
        w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, true) ∧ w.toWord.head? ≠ some (a₁, false) ∧
          w.toWord.getLast? ≠ some (a₁, true) ∧ w.toWord.getLast? ≠ some (a₁, false) := by rfl

/-- Characterization of `FreeGroup.IsCleanWord` with an explicit `DecidableEq α` instance. -/
@[simp, grind =] theorem isCleanWord_iff [DecidableEq α] (a₁ : α) (w : _root_.FreeGroup α) :
    IsCleanWord a₁ w ↔
      w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, true) ∧ w.toWord.head? ≠ some (a₁, false) ∧
        w.toWord.getLast? ≠ some (a₁, true) ∧ w.toWord.getLast? ≠ some (a₁, false) := by
  rw [isCleanWord_def]; congr!

/-- Reduced word of `(of a)⁻¹ ^ n`. -/
theorem toWord_inv_of_pow [DecidableEq α] (a : α) (n : ℕ) :
    ((_root_.FreeGroup.of a)⁻¹ ^ n).toWord = List.replicate n (a, false) := by
  rw [inv_pow, _root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of_pow]
  simp [_root_.FreeGroup.invRev, List.map_replicate]

private lemma isReduced_append_replicate {L₁ : List (α × Bool)}
    (h₁ : _root_.FreeGroup.IsReduced L₁) {c : α × Bool} (hlast : L₁.getLast? ≠ some (c.1, !c.2))
    (n : ℕ) : _root_.FreeGroup.IsReduced (L₁ ++ List.replicate n c) := by
  classical
  refine List.isChain_append.mpr
    ⟨h₁, _root_.FreeGroup.isReduced_iff_reduce_eq.mpr (_root_.FreeGroup.reduce_replicate n c),
      fun x hx y hy hfst ↦ ?_⟩
  rw [Option.mem_def] at hx hy
  have hyc : y = c := by
    cases n with
    | zero => simp at hy
    | succ _ => rw [List.replicate_succ, List.head?_cons, Option.some.injEq] at hy; exact hy.symm
  subst hyc; by_contra hsnd; apply hlast; rw [hx, Option.some.injEq]
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; cases x₂ <;> cases y₂ <;> simp_all

private lemma isReduced_replicate_append {L₂ : List (α × Bool)}
    (h₂ : _root_.FreeGroup.IsReduced L₂) {c : α × Bool} (hhead : L₂.head? ≠ some (c.1, !c.2))
    (n : ℕ) : _root_.FreeGroup.IsReduced (List.replicate n c ++ L₂) := by
  classical
  refine List.isChain_append.mpr
    ⟨_root_.FreeGroup.isReduced_iff_reduce_eq.mpr (_root_.FreeGroup.reduce_replicate n c), h₂,
      fun x hx y hy hfst ↦ ?_⟩
  rw [Option.mem_def] at hx hy
  have hxc : x = c := by
    cases n with
    | zero => simp at hx
    | succ _ => rw [List.getLast?_replicate] at hx; simp at hx; exact hx.symm
  subst hxc; by_contra hsnd; apply hhead; rw [hy, Option.some.injEq]
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; cases x₂ <;> cases y₂ <;> simp_all

/-- Reduced word of a product `u * v` when no cancellation occurs at the boundary. -/
theorem toWord_mul_eq_append [DecidableEq α] {u v : _root_.FreeGroup α}
    (hjoin : ∀ a ∈ u.toWord.getLast?, ∀ b ∈ v.toWord.head?, a.1 = b.1 → a.2 = b.2) :
    (u * v).toWord = u.toWord ++ v.toWord := by
  rw [_root_.FreeGroup.toWord_mul]
  exact (show _root_.FreeGroup.IsReduced (u.toWord ++ v.toWord) from
    List.isChain_append.mpr
      ⟨_root_.FreeGroup.isReduced_toWord, _root_.FreeGroup.isReduced_toWord, hjoin⟩).reduce_eq

/-- Reduced word of `w * of a ^ L` when `w` does not end with `a⁻¹`. -/
theorem toWord_mul_of_pow [DecidableEq α] {a : α} {w : _root_.FreeGroup α}
    (hlast : w.toWord.getLast? ≠ some (a, false)) (L : ℕ) :
    (w * _root_.FreeGroup.of a ^ L).toWord = w.toWord ++ List.replicate L (a, true) := by
  rw [_root_.FreeGroup.toWord_mul, _root_.FreeGroup.toWord_of_pow]
  exact (isReduced_append_replicate _root_.FreeGroup.isReduced_toWord hlast L).reduce_eq

/-- Reduced word of `(of a)⁻¹ ^ L * w` when `w` does not start with `a`. -/
theorem toWord_inv_of_pow_mul [DecidableEq α] {a : α} {w : _root_.FreeGroup α}
    (hhead : w.toWord.head? ≠ some (a, true)) (L : ℕ) :
    ((_root_.FreeGroup.of a)⁻¹ ^ L * w).toWord = List.replicate L (a, false) ++ w.toWord := by
  rw [_root_.FreeGroup.toWord_mul, toWord_inv_of_pow]
  exact (isReduced_replicate_append _root_.FreeGroup.isReduced_toWord hhead L).reduce_eq

/-- Reduced word of `w * (of a)⁻¹ ^ L` when `w` does not end with `a`. -/
theorem toWord_mul_inv_of_pow [DecidableEq α] {a : α} {w : _root_.FreeGroup α}
    (hlast : w.toWord.getLast? ≠ some (a, true)) (L : ℕ) :
    (w * (_root_.FreeGroup.of a)⁻¹ ^ L).toWord = w.toWord ++ List.replicate L (a, false) := by
  rw [_root_.FreeGroup.toWord_mul, toWord_inv_of_pow]
  exact (isReduced_append_replicate _root_.FreeGroup.isReduced_toWord hlast L).reduce_eq

/-- Reduced word of `u ^ k` when `u.toWord` is cyclically reduced. -/
theorem toWord_pow_eq_flatten [DecidableEq α] {u : _root_.FreeGroup α}
    (hu : _root_.FreeGroup.IsCyclicallyReduced u.toWord) (k : ℕ) :
    (u ^ k).toWord = (List.replicate k u.toWord).flatten := by
  rw [_root_.FreeGroup.toWord_pow, (hu.flatten_replicate k).isReduced.reduce_eq]

private lemma isCyclicallyReduced_mul_of_pow [DecidableEq α] {a₁ : α} {w : _root_.FreeGroup α}
    (hw : IsCleanWord a₁ w) {L : ℕ} (hL1 : 1 ≤ L) :
    _root_.FreeGroup.IsCyclicallyReduced (w * _root_.FreeGroup.of a₁ ^ L).toWord := by
  rcases (isCleanWord_iff a₁ w).mp hw with ⟨hw1, _, hw_hf, _, hw_lf⟩
  have hword := toWord_mul_of_pow hw_lf L
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw1
  have hL0 : L ≠ 0 := by omega
  refine ⟨_root_.FreeGroup.isReduced_toWord, fun x hx y hy hfst ↦ ?_⟩
  rw [hword, Option.mem_def, List.getLast?_append_of_ne_nil _ (by simp [hL0]),
    List.getLast?_replicate] at hx
  simp only [hL0, ↓reduceIte, Option.some.injEq] at hx
  rw [hword, Option.mem_def, List.head?_append_of_ne_nil _ hne] at hy
  subst hx; by_contra hsnd; apply hw_hf; rw [hy, Option.some.injEq]
  rcases y with ⟨y₁, y₂⟩; cases y₂ <;> simp_all

private lemma isCyclicallyReduced_inv_of_pow_mul [DecidableEq α] {a₁ : α}
    {w : _root_.FreeGroup α} (hw : IsCleanWord a₁ w) {L : ℕ} (hL1 : 1 ≤ L) :
    _root_.FreeGroup.IsCyclicallyReduced ((_root_.FreeGroup.of a₁)⁻¹ ^ L * w).toWord := by
  rcases (isCleanWord_iff a₁ w).mp hw with ⟨hw1, hw_ht, _, hw_lt, _⟩
  have hword := toWord_inv_of_pow_mul hw_ht L
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw1
  have hL0 : L ≠ 0 := by omega
  refine ⟨_root_.FreeGroup.isReduced_toWord, fun x hx y hy hfst ↦ ?_⟩
  rw [hword, Option.mem_def, List.getLast?_append_of_ne_nil _ hne] at hx
  rw [hword, Option.mem_def, List.head?_append_of_ne_nil _ (by simp [hL0])] at hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL0
  rw [List.replicate_succ, List.head?_cons, Option.some.injEq] at hy
  subst hy; by_contra hsnd; apply hw_lt; rw [hx, Option.some.injEq]
  rcases x with ⟨x₁, x₂⟩; cases x₂ <;> simp_all

/-- For a clean word `w` with respect to `a₁`, evaluating a linear combination of elementary
counting functions whose patterns satisfy `u ≠ 1`, `u₁ ≠ a₁`, `u_{fin} ≠ a₁⁻¹`, and `|u| ≤ L` at
`(w * a₁ ^ L) ^ k` equals `k` times its value at `w * a₁ ^ L`. -/
theorem cleanWord_mul_pow_eval {𝕜 α : Type*} [Semiring 𝕜] [DecidableEq α] {a₁ : α}
    {s : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hs : ∀ u ∈ s, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false))
    {L : ℕ} (hL1 : 1 ≤ L) (hL : ∀ u ∈ s, u.toWord.length ≤ L)
    {w : _root_.FreeGroup α} (hw : IsCleanWord a₁ w) (k : ℕ) :
    (∑ u ∈ s, c u • elemCount 𝕜 u) ((w * _root_.FreeGroup.of a₁ ^ L) ^ k) =
      (k : 𝕜) * (∑ u ∈ s, c u • elemCount 𝕜 u) (w * _root_.FreeGroup.of a₁ ^ L) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases hs u hu with ⟨hu1, hu_ht, _⟩
  have hne : u.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hu1
  have hrep := WordCount.list_ne_replicate_of_head?_ne hne hu_ht
  have hw' := (isCleanWord_iff a₁ w).mp hw
  have hword := toWord_mul_of_pow hw'.2.2.2.2 L
  have hpow := toWord_pow_eq_flatten (isCyclicallyReduced_mul_of_pow hw hL1) k
  rw [elemCount_eq_cast, elemCount_eq_cast, hpow, hword,
    WordCount.elemWordCount_replicate_flatten hne (hL u hu) hrep k, List.append_assoc,
    WordCount.elemWordCount_replicate_append_of_head?_ne hne hu_ht]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hnat_mul : ∀ a : ℕ, a + m * a = (m + 1) * a := fun a ↦ by ring
    rw [hnat_mul, Nat.cast_mul, ← mul_assoc, ← Nat.cast_comm (m + 1) (c u), mul_assoc]

/-- For a clean word `w` with respect to `a₁`, evaluating a linear combination of elementary
counting functions whose patterns satisfy `u ≠ 1`, `u₁ ≠ a₁`, `u_{fin} ≠ a₁⁻¹`, and `|u| ≤ L` at
`((a₁⁻¹) ^ L * w) ^ k` equals `k` times its value at `(a₁⁻¹) ^ L * w`. -/
theorem inv_pow_mul_cleanWord_eval {𝕜 α : Type*} [Semiring 𝕜] [DecidableEq α] {a₁ : α}
    {s : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hs : ∀ u ∈ s, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false))
    {L : ℕ} (hL1 : 1 ≤ L) (hL : ∀ u ∈ s, u.toWord.length ≤ L)
    {w : _root_.FreeGroup α} (hw : IsCleanWord a₁ w) (k : ℕ) :
    (∑ u ∈ s, c u • elemCount 𝕜 u) (((_root_.FreeGroup.of a₁)⁻¹ ^ L * w) ^ k) =
      (k : 𝕜) * (∑ u ∈ s, c u • elemCount 𝕜 u) ((_root_.FreeGroup.of a₁)⁻¹ ^ L * w) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases hs u hu with ⟨hu1, _, hu_lf⟩
  have hne : u.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hu1
  have hne_rev : u.toWord.reverse ≠ [] := by simp [hne]
  have hhead_rev : u.toWord.reverse.head? ≠ some (a₁, false) := by
    simpa [List.head?_reverse] using hu_lf
  have hrep := WordCount.list_ne_replicate_of_head?_ne hne_rev hhead_rev
  have hw' := (isCleanWord_iff a₁ w).mp hw
  have hword := toWord_inv_of_pow_mul hw'.2.1 L
  have hpow := toWord_pow_eq_flatten (isCyclicallyReduced_inv_of_pow_mul hw hL1) k
  have hrev_w : List.replicate L (a₁, false) ++ w.toWord.reverse ++ List.replicate L (a₁, false) =
      (List.replicate L (a₁, false) ++ w.toWord ++ List.replicate L (a₁, false)).reverse := by
    simp [List.append_assoc]
  have hmid_rev : WordCount.elemWordCount u.toWord.reverse
      (List.replicate L (a₁, false) ++ w.toWord.reverse ++ List.replicate L (a₁, false)) =
      WordCount.elemWordCount u.toWord (List.replicate L (a₁, false) ++ w.toWord) := by
    rw [hrev_w, WordCount.elemWordCount_reverse,
      WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hu_lf]
  have hfst_rev : WordCount.elemWordCount u.toWord.reverse
      (w.toWord.reverse ++ List.replicate L (a₁, false)) =
      WordCount.elemWordCount u.toWord (List.replicate L (a₁, false) ++ w.toWord) := by
    rw [← WordCount.elemWordCount_reverse u.toWord (List.replicate L (a₁, false) ++ w.toWord),
      List.reverse_append, List.reverse_replicate]
  rw [elemCount_eq_cast, elemCount_eq_cast, hpow, hword,
    ← WordCount.elemWordCount_reverse u.toWord
      (List.replicate k (List.replicate L (a₁, false) ++ w.toWord)).flatten,
    WordCount.list_reverse_flatten_replicate, List.reverse_append, List.reverse_replicate,
    WordCount.elemWordCount_replicate_flatten hne_rev (by simpa using hL u hu) hrep k,
    hfst_rev, hmid_rev]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hnat_mul : ∀ a : ℕ, a + m * a = (m + 1) * a := fun a ↦ by ring
    rw [hnat_mul, Nat.cast_mul, ← mul_assoc, ← Nat.cast_comm (m + 1) (c u), mul_assoc]

/-- Integer-power variant of `inv_pow_mul_cleanWord_eval` using `of a₁ ^ (-(L : ℤ))`. -/
theorem inv_zpow_mul_cleanWord_eval {𝕜 α : Type*} [Semiring 𝕜] [DecidableEq α] {a₁ : α}
    {s : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hs : ∀ u ∈ s, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false))
    {L : ℕ} (hL1 : 1 ≤ L) (hL : ∀ u ∈ s, u.toWord.length ≤ L)
    {w : _root_.FreeGroup α} (hw : IsCleanWord a₁ w) (k : ℕ) :
    (∑ u ∈ s, c u • elemCount 𝕜 u) ((_root_.FreeGroup.of a₁ ^ (-(L : ℤ)) * w) ^ k) =
      (k : 𝕜) * (∑ u ∈ s, c u • elemCount 𝕜 u) (_root_.FreeGroup.of a₁ ^ (-(L : ℤ)) * w) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    inv_pow_mul_cleanWord_eval c hs hL1 hL hw k

end CleanWords

section DeltaBoundary

variable {α : Type*}

/-- Sum of coefficients `c v` over `v ∈ s` with `2 ≤ |v| ≤ |w|` occurring as a prefix of `w`. -/
noncomputable def deltaHead (𝕜 : Type*) [Semiring 𝕜] (s : Finset (_root_.FreeGroup α))
    (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) : 𝕜 := by
  classical
  exact ∑ v ∈ s.filter (fun v ↦ 2 ≤ v.toWord.length ∧ v.toWord.length ≤ w.toWord.length),
    c v * (if v.toWord <+: w.toWord then 1 else 0)

/-- Definitional unfolding of `FreeGroup.deltaHead`. -/
theorem deltaHead_def (𝕜 : Type*) [Semiring 𝕜] (s : Finset (_root_.FreeGroup α))
    (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) :
    deltaHead 𝕜 s c w = by
      classical
      exact ∑ v ∈ s.filter (fun v ↦ 2 ≤ v.toWord.length ∧ v.toWord.length ≤ w.toWord.length),
        c v * (if v.toWord <+: w.toWord then 1 else 0) := by rfl

/-- Sum of coefficients `c v` over patterns `v ∈ s` with `2 ≤ |v| ≤ |w|` that occur as a
suffix of `w`. -/
noncomputable def deltaLast (𝕜 : Type*) [Semiring 𝕜] (s : Finset (_root_.FreeGroup α))
    (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) : 𝕜 := by
  classical
  exact ∑ v ∈ s.filter (fun v ↦ 2 ≤ v.toWord.length ∧ v.toWord.length ≤ w.toWord.length),
    c v * (if v.toWord <:+ w.toWord then 1 else 0)

/-- Definitional unfolding of `FreeGroup.deltaLast`. -/
theorem deltaLast_def (𝕜 : Type*) [Semiring 𝕜] (s : Finset (_root_.FreeGroup α))
    (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) :
    deltaLast 𝕜 s c w = by
      classical
      exact ∑ v ∈ s.filter (fun v ↦ 2 ≤ v.toWord.length ∧ v.toWord.length ≤ w.toWord.length),
        c v * (if v.toWord <:+ w.toWord then 1 else 0) := by rfl

private lemma sum_filter_len_le_eq [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α)
    (P : _root_.FreeGroup α → Prop) [DecidablePred P]
    (hP : ∀ v, P v → v.toWord.length ≤ w.toWord.length) :
    ∑ v ∈ s.filter (fun v ↦ 2 ≤ v.toWord.length ∧ v.toWord.length ≤ w.toWord.length),
        c v * (if P v then 1 else 0) =
      ∑ v ∈ s, c v * (if 2 ≤ v.toWord.length ∧ P v then 1 else 0) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h2 : 2 ≤ v.toWord.length <;> by_cases hv : P v <;> simp [h2, hv, hP v]

private lemma deltaHead_eq_sum [DecidableEq α] (𝕜 : Type*) [Semiring 𝕜]
    (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) :
    deltaHead 𝕜 s c w =
      ∑ v ∈ s, c v * (if 2 ≤ v.toWord.length ∧ v.toWord <+: w.toWord then 1 else 0) := by
  rw [deltaHead_def]
  convert sum_filter_len_le_eq s c w (fun v ↦ v.toWord <+: w.toWord) (fun _ h ↦ h.length_le)

private lemma deltaLast_eq_sum [DecidableEq α] (𝕜 : Type*) [Semiring 𝕜]
    (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜) (w : _root_.FreeGroup α) :
    deltaLast 𝕜 s c w =
      ∑ v ∈ s, c v * (if 2 ≤ v.toWord.length ∧ v.toWord <:+ w.toWord then 1 else 0) := by
  rw [deltaLast_def]
  convert sum_filter_len_le_eq s c w (fun v ↦ v.toWord <:+ w.toWord) (fun _ h ↦ h.length_le)

private lemma toWord_of_mul_eq_cons [DecidableEq α] {a : α} {w : _root_.FreeGroup α}
    (hw : w.toWord.head? ≠ some (a, false)) :
    (_root_.FreeGroup.of a * w).toWord = (a, true) :: w.toWord := by
  rw [_root_.FreeGroup.of, _root_.FreeGroup.toWord_mk_mul_eq, Bool.not_true,
    ite_eq_right_iff.mpr fun h ↦ (hw h).elim]

private lemma toWord_mul_inv_of_eq_concat [DecidableEq α] {a : α} {w : _root_.FreeGroup α}
    (hw : w.toWord.getLast? ≠ some (a, true)) :
    (w * (_root_.FreeGroup.of a)⁻¹).toWord = w.toWord ++ [(a, false)] := by
  rw [_root_.FreeGroup.of, _root_.FreeGroup.inv_mk, _root_.FreeGroup.invRev,
    List.map_singleton, List.reverse_singleton]
  simp only [Bool.not_true]
  rw [_root_.FreeGroup.toWord_mul_mk_eq, Bool.not_false,
    ite_eq_right_iff.mpr fun h ↦ (hw h).elim, List.concat_eq_append]

private lemma list_elemWordCount_concat [DecidableEq α] (v L : List α) (b : α) :
    WordCount.elemWordCount v (L ++ [b]) =
      (if v <:+ L ++ [b] then 1 else 0) + WordCount.elemWordCount v L := by
  have hrev : (L ++ [b]).reverse = b :: L.reverse := by simp
  rw [← WordCount.elemWordCount_reverse v (L ++ [b]), hrev, WordCount.elemWordCount_cons]
  simp only [← hrev, List.reverse_prefix, WordCount.elemWordCount_reverse]

private lemma list_suffix_cons_iff {β : Type*} (u : List β) (a : β) (t : List β)
    (hu : u ≠ []) : u <:+ a :: t ↔ u = a :: t ∨ u <:+ t := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | nil => exact Or.inl (by simpa using hr)
    | cons _ r' => rw [List.cons_append] at hr; injection hr with _ hr'; exact Or.inr ⟨r', hr'⟩
  · rintro (rfl | ⟨r, hr⟩)
    · exact List.suffix_rfl
    · exact ⟨a :: r, by rw [List.cons_append, hr]⟩

/-- Prefix boundary decomposition for evaluating `f = ∑ v ∈ s, c v • elemCount 𝕜 v` on
`of a₂ * w` when no cancellation occurs at the left boundary. -/
theorem eval_of_mul_eq_add_deltaHead {𝕜 α : Type*} [Semiring 𝕜] [DecidableEq α]
    {a₂ : α} (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜)
    {w : _root_.FreeGroup α} (hw : w.toWord.head? ≠ some (a₂, false)) :
    (∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂ * w) =
      (∑ v ∈ s, c v • elemCount 𝕜 v) w +
        (∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂) +
        deltaHead 𝕜 s c (_root_.FreeGroup.of a₂ * w) := by
  rw [deltaHead_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [elemCount_eq_cast, elemCount_eq_cast, elemCount_eq_cast,
    toWord_of_mul_eq_cons hw, _root_.FreeGroup.toWord_of, WordCount.elemWordCount_cons]
  by_cases hv0 : v.toWord = []
  · simp [hv0, mul_add, add_comm]
  · by_cases hv1 : v.toWord.length = 1
    · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hv1
      have hpre1 : [b] <+: (a₂, true) :: w.toWord ↔ b = (a₂, true) := by simp
      rw [hb, WordCount.elemWordCount_cons, WordCount.elemWordCount_nil_right, add_zero]
      simp only [hpre1, List.length_singleton, Nat.not_ofNat_le_one, false_and, ↓reduceIte,
        mul_zero, add_zero]
      by_cases hba : b = (a₂, true) <;> simp [hba, mul_add, add_comm]
    · have h2 : 2 ≤ v.toWord.length := by have := List.length_pos_iff.mpr hv0; omega
      have hlt : ([(a₂, true)] : List (α × Bool)).length < v.toWord.length := by simp; omega
      rw [WordCount.elemWordCount_eq_zero_of_length_lt hv0 hlt]
      simp only [h2, true_and, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_zero, zero_add, mul_add, add_comm]

/-- Suffix boundary decomposition for evaluating `f = ∑ v ∈ s, c v • elemCount 𝕜 v` on
`w * (of a₂)⁻¹` when no cancellation occurs at the right boundary. -/
theorem eval_mul_inv_of_eq_add_deltaLast {𝕜 α : Type*} [Semiring 𝕜] [DecidableEq α]
    {a₂ : α} (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜)
    {w : _root_.FreeGroup α} (hw : w.toWord.getLast? ≠ some (a₂, true)) :
    (∑ v ∈ s, c v • elemCount 𝕜 v) (w * (_root_.FreeGroup.of a₂)⁻¹) =
      (∑ v ∈ s, c v • elemCount 𝕜 v) w +
        (∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂)⁻¹ +
        deltaLast 𝕜 s c (w * (_root_.FreeGroup.of a₂)⁻¹) := by
  rw [deltaLast_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [elemCount_eq_cast, elemCount_eq_cast, elemCount_eq_cast,
    toWord_mul_inv_of_eq_concat hw, _root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of,
    show _root_.FreeGroup.invRev [(a₂, true)] = [(a₂, false)] from rfl,
    list_elemWordCount_concat]
  by_cases hv0 : v.toWord = []
  · simp [hv0, mul_add, add_comm]
  · by_cases hv1 : v.toWord.length = 1
    · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hv1
      have hsuf1 : [b] <:+ w.toWord ++ [(a₂, false)] ↔ b = (a₂, false) := by
        rw [← List.reverse_prefix, List.reverse_append, List.reverse_singleton,
          List.reverse_singleton, List.singleton_append]; simp
      have hsingle_f : WordCount.elemWordCount [b] [(a₂, false)] =
          if b = (a₂, false) then 1 else 0 := by
        rw [← List.nil_append [(a₂, false)], list_elemWordCount_concat,
          WordCount.elemWordCount_nil_right, add_zero]
        simp only [← List.reverse_prefix]; simp
      rw [hb, hsingle_f]
      simp only [List.length_singleton, Nat.not_ofNat_le_one, false_and, ↓reduceIte,
        mul_zero, add_zero, hsuf1]
      by_cases hba : b = (a₂, false) <;> simp [hba, mul_add, add_comm]
    · have h2 : 2 ≤ v.toWord.length := by have := List.length_pos_iff.mpr hv0; omega
      have hlt : ([(a₂, false)] : List (α × Bool)).length < v.toWord.length := by simp; omega
      rw [WordCount.elemWordCount_eq_zero_of_length_lt hv0 hlt]
      simp only [h2, true_and, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_zero, zero_add, mul_add, add_comm]

/-- Two-sided boundary decomposition for evaluating `f = ∑ v ∈ s, c v • elemCount 𝕜 v` on
`of a₂ * w * (of a₂)⁻¹` when `w ≠ 1` and no boundary cancellation occurs. -/
theorem eval_of_mul_mul_inv_of_eq {𝕜 α : Type*} [Ring 𝕜] [DecidableEq α]
    {a₂ : α} (s : Finset (_root_.FreeGroup α)) (c : _root_.FreeGroup α → 𝕜)
    {w : _root_.FreeGroup α} (hw1 : w ≠ 1) (hw_head : w.toWord.head? ≠ some (a₂, false))
    (hw_last : w.toWord.getLast? ≠ some (a₂, true)) :
    (∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹) =
      (∑ v ∈ s, c v • elemCount 𝕜 v) w +
        ((∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂) +
          deltaHead 𝕜 s c (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹)) +
        ((∑ v ∈ s, c v • elemCount 𝕜 v) (_root_.FreeGroup.of a₂)⁻¹ +
          deltaLast 𝕜 s c (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹)) -
        (if _root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹ ∈ s then
          c (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹) else 0) := by
  let w' := _root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw1
  have hmul_last : (_root_.FreeGroup.of a₂ * w).toWord.getLast? ≠ some (a₂, true) := by
    rw [toWord_of_mul_eq_cons hw_head, List.getLast?_cons_of_ne_nil hne]; exact hw_last
  have hw'_word : w'.toWord = (a₂, true) :: (w.toWord ++ [(a₂, false)]) := by
    rw [show w' = (_root_.FreeGroup.of a₂ * w) * (_root_.FreeGroup.of a₂)⁻¹ from rfl,
      toWord_mul_inv_of_eq_concat hmul_last, toWord_of_mul_eq_cons hw_head, List.cons_append]
  have hlast_eq : (if w' ∈ s then c w' else 0) = ∑ v ∈ s, c v * (if v = w' then 1 else 0) := by
    have hsum : (∑ v ∈ s, c v * (if v = w' then (1 : 𝕜) else 0)) =
        ∑ v ∈ s, if v = w' then c v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq']
  rw [deltaHead_eq_sum, deltaLast_eq_sum, hlast_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [elemCount_eq_cast, elemCount_eq_cast, elemCount_eq_cast, elemCount_eq_cast,
    hw'_word, _root_.FreeGroup.toWord_of, _root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of,
    show _root_.FreeGroup.invRev [(a₂, true)] = [(a₂, false)] from rfl,
    WordCount.elemWordCount_cons, list_elemWordCount_concat]
  by_cases hv0 : v.toWord = []
  · have hvw' : v ≠ w' := fun h ↦ by
      have := congrArg (fun z : _root_.FreeGroup α ↦ z.toWord.length) h
      rw [hv0, hw'_word] at this; simp at this
    simp [hv0, hvw', mul_add]; abel
  · by_cases hv1 : v.toWord.length = 1
    · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hv1
      have hvw' : v ≠ w' := fun h ↦ by
        have := congrArg (fun z : _root_.FreeGroup α ↦ z.toWord.length) h
        rw [hb, hw'_word] at this; simp only [List.length_cons, List.length_append] at this; omega
      have hpre1 : [b] <+: (a₂, true) :: (w.toWord ++ [(a₂, false)]) ↔ b = (a₂, true) := by simp
      have hsuf1 : [b] <:+ w.toWord ++ [(a₂, false)] ↔ b = (a₂, false) := by
        rw [← List.reverse_prefix, List.reverse_append, List.reverse_singleton,
          List.reverse_singleton, List.singleton_append]; simp
      have hsingle_f : WordCount.elemWordCount [b] [(a₂, false)] =
          if b = (a₂, false) then 1 else 0 := by
        rw [← List.nil_append [(a₂, false)], list_elemWordCount_concat,
          WordCount.elemWordCount_nil_right, add_zero]
        simp only [← List.reverse_prefix]; simp
      have hpre2 : [b] <+: [(a₂, true)] ↔ b = (a₂, true) := by simp
      rw [hb, WordCount.elemWordCount_cons, WordCount.elemWordCount_nil_right, add_zero, hsingle_f]
      simp only [List.length_singleton, Nat.not_ofNat_le_one, false_and, ↓reduceIte,
        hvw', mul_zero, add_zero, sub_zero, hpre1, hsuf1, hpre2]
      by_cases hbt : b = (a₂, true) <;> by_cases hbf : b = (a₂, false) <;>
        simp [hbt, hbf, mul_add] <;> abel
    · have h2 : 2 ≤ v.toWord.length := by have := List.length_pos_iff.mpr hv0; omega
      have hlt1 : ([(a₂, true)] : List (α × Bool)).length < v.toWord.length := by simp; omega
      have hlt2 : ([(a₂, false)] : List (α × Bool)).length < v.toWord.length := by simp; omega
      rw [WordCount.elemWordCount_eq_zero_of_length_lt hv0 hlt1,
        WordCount.elemWordCount_eq_zero_of_length_lt hv0 hlt2]
      have hsuf_split :
          (if v.toWord <:+ ((a₂, true) :: (w.toWord ++ [(a₂, false)])) then (1 : 𝕜) else 0) =
            (if v = w' then 1 else 0) +
              (if v.toWord <:+ (w.toWord ++ [(a₂, false)]) then 1 else 0) := by
        have hiff := list_suffix_cons_iff v.toWord (a₂, true) (w.toWord ++ [(a₂, false)]) hv0
        have hveq : v.toWord = (a₂, true) :: (w.toWord ++ [(a₂, false)]) ↔ v = w' := by
          rw [← hw'_word, _root_.FreeGroup.toWord_inj]
        rw [hveq] at hiff
        by_cases hvw' : v = w'
        · have hnot : ¬ (v.toWord <:+ (w.toWord ++ [(a₂, false)])) := fun h ↦ by
            have hl := h.length_le
            have hl2 : v.toWord.length = ((a₂, true) :: (w.toWord ++ [(a₂, false)])).length := by
              rw [hvw', hw'_word]
            simp only [List.length_cons, List.length_append] at hl hl2; omega
          have hsuf_lhs := hiff.mpr (Or.inl hvw')
          split_ifs; simp_all
        · by_cases hsuf_sub : v.toWord <:+ (w.toWord ++ [(a₂, false)])
          · have hsuf_lhs := hiff.mpr (Or.inr hsuf_sub)
            split_ifs; simp_all
          · have hnot_lhs : ¬ (v.toWord <:+ (a₂, true) :: (w.toWord ++ [(a₂, false)])) := by
              rw [hiff]; tauto
            split_ifs; simp_all
      simp only [h2, true_and, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_zero]
      rw [hsuf_split]; simp only [mul_add, zero_add]; abel

end DeltaBoundary

end FreeGroup

end Papers.arxiv_2306_15520
