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

public import Papers.arxiv_2306_15520.WordCount
public import PaperLib.GroupTheory.BoundedCohomology.Brooks

/-!
# Elementary Word-Counting Functions on Signed Lists and Free Groups

Elementary overlapping subword-counting functions `p_v(w)` on reduced words of `FreeGroup α`
(with `p_1(v) = |red(v)|`), reduced left and right extension relations, and comparison with
`FreeGroup.subwordCount` and `FreeGroup.brooksQuasimorphism`.

## Main declarations

- `Papers.arxiv_2306_15520.WordCount.elemWordCount_eq_freeGroup_subwordCount`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_invRev`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_cons_sum_isReduced`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_append_sum_isReduced`.
- `Papers.arxiv_2306_15520.FreeGroup.elemCount`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_sub_inv_real_eq_brooksQuasimorphism`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_one_eq_sum`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_left_ext_identity`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_right_ext_identity`.

## Source correspondence

- `\label{eq:cdef}` (`main.tex`):
  `FreeGroup.elemCount`, `FreeGroup.elemCount_sub_inv_real_eq_brooksQuasimorphism`.
- `\label{lemm:cbas}` (`main.tex`):
  `FreeGroup.elemCount_one_eq_sum`.
- `\label{lem:ext}`, `\label{def:ind}` (`main.tex`):
  `WordCount.elemWordCount_cons_sum_isReduced`, `WordCount.elemWordCount_append_sum_isReduced`,
  `FreeGroup.elemCount_left_ext_identity`, `FreeGroup.elemCount_right_ext_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace WordCount

section FreeGroupSigned

variable {α : Type*}

/-- For nonempty signed words `v`, `WordCount.elemWordCount v w` agrees with
`FreeGroup.subwordCount v w`. -/
theorem elemWordCount_eq_freeGroup_subwordCount [DecidableEq α] {v : List (α × Bool)}
    (hv : v ≠ []) (w : List (α × Bool)) :
    elemWordCount v w = _root_.FreeGroup.subwordCount v w := by
  rw [elemWordCount_def, ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
  rw [_root_.FreeGroup.subwordCount_def]
  congr 1
  exact List.filter_congr fun x _ ↦ by simp

/-- Formal free-group word inversion `FreeGroup.invRev` preserves `elemWordCount`. -/
theorem elemWordCount_invRev [DecidableEq α] (v w : List (α × Bool)) :
    elemWordCount (_root_.FreeGroup.invRev v) (_root_.FreeGroup.invRev w) =
      elemWordCount v w := by
  by_cases hv : v = []
  · subst hv; simp
  · have hinv : _root_.FreeGroup.invRev v ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [hv] at this
    rw [elemWordCount_eq_freeGroup_subwordCount hinv, elemWordCount_eq_freeGroup_subwordCount hv,
      _root_.FreeGroup.subwordCount_invRev]

private lemma mem_tails_suffix : ∀ {w t : List (α × Bool)}, t ∈ w.tails → ∃ u, u ++ t = w
  | [], t, ht => by
    simp only [List.tails, List.mem_singleton] at ht; exact ⟨[], by simp [ht]⟩
  | a :: w, t, ht => by
    simp only [List.tails, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨[], rfl⟩
    · obtain ⟨u, hu⟩ := mem_tails_suffix ht
      exact ⟨a :: u, by rw [List.cons_append, hu]⟩

/-- Reduced left-extension identity on signed lists: when `w` is reduced, no occurrence of
`a :: v'` can be preceded by `(a.1, !a.2)`. -/
theorem elemWordCount_cons_sum_isReduced [Fintype α] [DecidableEq α] {a : α × Bool}
    {v' w : List (α × Bool)} (hw : _root_.FreeGroup.IsReduced w) :
    elemWordCount (a :: v') w =
      (if (a :: v') <+: w then 1 else 0) +
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a.1, !a.2)),
          elemWordCount (s :: a :: v') w := by
  rw [elemWordCount_cons_sum (List.cons_ne_nil a v')]
  have hzero : elemWordCount ((a.1, !a.2) :: a :: v') w = 0 := by
    rw [elemWordCount_def, ite_eq_right_iff.mpr (by simp), List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro t ht hpre
    rw [decide_eq_true_iff] at hpre
    obtain ⟨u, hu⟩ := mem_tails_suffix ht
    obtain ⟨r, hr⟩ := hpre
    have hinfix : ((a.1, !a.2) :: a :: v') <:+: w :=
      ⟨u, r, by rw [← hu, ← hr, List.append_assoc]⟩
    have hred := hw.infix hinfix
    rw [_root_.FreeGroup.isReduced_cons_cons] at hred
    have hfalse := hred.1 rfl
    cases a.2 <;> simp at hfalse
  have hsum : ∑ s : α × Bool, elemWordCount (s :: a :: v') w =
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a.1, !a.2)),
        elemWordCount (s :: a :: v') w := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : α × Bool ↦ s ≠ (a.1, !a.2))]
    have hrest :
        (Finset.univ.filter fun s : α × Bool ↦ ¬s ≠ (a.1, !a.2)) = {(a.1, !a.2)} := by
      ext s; simp
    rw [hrest, Finset.sum_singleton, hzero, add_zero]
  rw [hsum]

/-- Reduced right-extension identity on signed lists: when `w` is reduced, no occurrence of
`v' ++ [b]` can be followed by `(b.1, !b.2)`. -/
theorem elemWordCount_append_sum_isReduced [Fintype α] [DecidableEq α] {v' : List (α × Bool)}
    {b : α × Bool} {w : List (α × Bool)} (hw : _root_.FreeGroup.IsReduced w) :
    elemWordCount (v' ++ [b]) w =
      (if (v' ++ [b]) <:+ w then 1 else 0) +
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (b.1, !b.2)),
          elemWordCount (v' ++ [b] ++ [s]) w := by
  rw [elemWordCount_append_sum (by simp)]
  have hzero : elemWordCount (v' ++ [b] ++ [(b.1, !b.2)]) w = 0 := by
    rw [elemWordCount_def, ite_eq_right_iff.mpr (by simp), List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro t ht hpre
    rw [decide_eq_true_iff] at hpre
    obtain ⟨u, hu⟩ := mem_tails_suffix ht
    obtain ⟨r, hr⟩ := hpre
    have hinfix : [b, (b.1, !b.2)] <:+: w :=
      ⟨u ++ v', r, by rw [← hu, ← hr]; simp [List.append_assoc]⟩
    have hred := hw.infix hinfix
    rw [_root_.FreeGroup.isReduced_cons_cons] at hred
    have hfalse := hred.1 rfl
    cases b.2 <;> simp at hfalse
  have hsum : ∑ s : α × Bool, elemWordCount (v' ++ [b] ++ [s]) w =
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (b.1, !b.2)),
        elemWordCount (v' ++ [b] ++ [s]) w := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : α × Bool ↦ s ≠ (b.1, !b.2))]
    have hrest :
        (Finset.univ.filter fun s : α × Bool ↦ ¬s ≠ (b.1, !b.2)) = {(b.1, !b.2)} := by
      ext s; simp
    rw [hrest, Finset.sum_singleton, hzero, add_zero]
  rw [hsum]

end FreeGroupSigned

end WordCount

namespace FreeGroup

section ElementaryCount

variable {α : Type*}

/-- Elementary `w`-counting function `p_w(v)` on reduced words of `FreeGroup α` with values in a
semiring `𝕜` (taking `p_1(v) = v.toWord.length`). -/
noncomputable def elemCount (𝕜 : Type*) [Semiring 𝕜] (w v : _root_.FreeGroup α) : 𝕜 := by
  classical exact (WordCount.elemWordCount w.toWord v.toWord : 𝕜)

/-- Definitional unfolding of `FreeGroup.elemCount`. -/
theorem elemCount_def (𝕜 : Type*) [Semiring 𝕜] (w v : _root_.FreeGroup α) :
    elemCount 𝕜 w v =
      by classical exact (WordCount.elemWordCount w.toWord v.toWord : 𝕜) := by rfl

/-- Cast characterization of `FreeGroup.elemCount` in terms of `WordCount.elemWordCount`. -/
theorem elemCount_eq_cast [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    (w v : _root_.FreeGroup α) :
    elemCount 𝕜 w v = (WordCount.elemWordCount w.toWord v.toWord : 𝕜) := by
  rw [elemCount_def]; congr!

/-- For the identity element `1`, `elemCount 𝕜 1 v` equals the reduced length
`(v.toWord.length : 𝕜)`. -/
@[simp] theorem elemCount_one_left {𝕜 : Type*} [Semiring 𝕜] [DecidableEq α]
    (v : _root_.FreeGroup α) :
    elemCount 𝕜 1 v = (v.toWord.length : 𝕜) := by
  rw [elemCount_eq_cast, _root_.FreeGroup.toWord_one, WordCount.elemWordCount_nil_left]

/-- Every element `w` has `0` occurrences in the identity `1`. -/
@[simp] theorem elemCount_one_right {𝕜 : Type*} [Semiring 𝕜] (w : _root_.FreeGroup α) :
    elemCount 𝕜 w 1 = 0 := by
  classical
  rw [elemCount_eq_cast, _root_.FreeGroup.toWord_one, WordCount.elemWordCount_nil_right,
    Nat.cast_zero]

/-- Inverting both the pattern and the argument preserves `elemCount`:
`elemCount 𝕜 w v⁻¹ = elemCount 𝕜 w⁻¹ v`. -/
@[simp] theorem elemCount_inv {𝕜 : Type*} [Semiring 𝕜] (w v : _root_.FreeGroup α) :
    elemCount 𝕜 w v⁻¹ = elemCount 𝕜 w⁻¹ v := by
  classical
  simp only [elemCount_eq_cast, _root_.FreeGroup.toWord_inv]
  conv_lhs =>
    rw [← _root_.FreeGroup.invRev_invRev (L₁ := w.toWord), WordCount.elemWordCount_invRev]

/-- Every non-identity element `w ≠ 1` occurs once in itself. -/
theorem elemCount_self {𝕜 : Type*} [Semiring 𝕜] {w : _root_.FreeGroup α} (hw : w ≠ 1) :
    elemCount 𝕜 w w = 1 := by
  classical
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_self hne, Nat.cast_one]

/-- If `v.toWord.length < w.toWord.length`, then `elemCount 𝕜 w v = 0`. -/
theorem elemCount_eq_zero_of_length_lt {𝕜 : Type*} [Semiring 𝕜] [DecidableEq α]
    {w v : _root_.FreeGroup α} (hlen : v.toWord.length < w.toWord.length) :
    elemCount 𝕜 w v = 0 := by
  have hne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_zero_of_length_lt hne hlen, Nat.cast_zero]

/-- If `v.toWord.length ≤ w.toWord.length` and `w ≠ v`, then `elemCount 𝕜 w v = 0`. -/
theorem elemCount_eq_zero_of_length_le_of_ne {𝕜 : Type*} [Semiring 𝕜] [DecidableEq α]
    {w v : _root_.FreeGroup α} (hlen : v.toWord.length ≤ w.toWord.length) (hne : w ≠ v) :
    elemCount 𝕜 w v = 0 := by
  have hne_vw : w.toWord ≠ v.toWord := fun h ↦ hne (_root_.FreeGroup.toWord_injective h)
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_zero_of_length_le_of_ne hlen hne_vw,
    Nat.cast_zero]

/-- For `w ≠ 1`, the real elementary counting function `elemCount ℝ w v` equals
`(FreeGroup.subwordCount w.toWord v.toWord : ℝ)`. -/
theorem elemCount_real_eq_subwordCount [DecidableEq α] {w : _root_.FreeGroup α} (hw : w ≠ 1)
    (v : _root_.FreeGroup α) :
    elemCount ℝ w v = (_root_.FreeGroup.subwordCount w.toWord v.toWord : ℝ) := by
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_freeGroup_subwordCount hne]

/-- For `w ≠ 1`, `elemCount ℝ w v - elemCount ℝ w⁻¹ v` equals the Brooks counting quasimorphism
`FreeGroup.brooksQuasimorphism w.toWord v`. -/
theorem elemCount_sub_inv_real_eq_brooksQuasimorphism [DecidableEq α] {w : _root_.FreeGroup α}
    (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    elemCount ℝ w v - elemCount ℝ w⁻¹ v = _root_.FreeGroup.brooksQuasimorphism w.toWord v := by
  have hwinv : w⁻¹ ≠ 1 := inv_ne_one.mpr hw
  rw [elemCount_real_eq_subwordCount hw, elemCount_real_eq_subwordCount hwinv,
    _root_.FreeGroup.toWord_inv, _root_.FreeGroup.brooksQuasimorphism_def]
  congr!

/-- Over a finite alphabet `α`, `elemCount 𝕜 1 v` equals the sum of signed-letter counts
`∑ s : α × Bool, elemCount 𝕜 (mk [s]) v`. -/
theorem elemCount_one_eq_sum [Fintype α] {𝕜 : Type*} [Semiring 𝕜] (v : _root_.FreeGroup α) :
    elemCount 𝕜 1 v = ∑ s : α × Bool, elemCount 𝕜 (_root_.FreeGroup.mk [s]) v := by
  classical
  simp only [elemCount_eq_cast, _root_.FreeGroup.toWord_one, _root_.FreeGroup.toWord_mk,
    _root_.FreeGroup.reduce_singleton]
  rw [WordCount.elemWordCount_nil_eq_sum_singleton, Nat.cast_sum]

/-- Reduced left-extension relation on `FreeGroup α`: for `w ≠ 1`,
`elemCount R w v - ∑ s ≠ w₁⁻¹, elemCount R (mk [s] * w) v` is `1` if `w.toWord <+: v.toWord` and
`0` otherwise. -/
theorem elemCount_left_ext_identity [Fintype α] [DecidableEq α] {R : Type*} [Ring R]
    {w : _root_.FreeGroup α} (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    elemCount R w v -
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
          elemCount R (_root_.FreeGroup.mk [s] * w) v =
      if w.toWord <+: v.toWord then 1 else 0 := by
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw
  cases hword : w.toWord with
  | nil => exact (hne hword).elim
  | cons a v' =>
    have hnat := WordCount.elemWordCount_cons_sum_isReduced (v' := v') (a := a)
      (_root_.FreeGroup.isReduced_toWord (x := v))
    have hcast := congrArg (Nat.cast (R := R)) hnat
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_sum] at hcast
    have hfilt : (Finset.univ.filter fun s : α × Bool ↦ (a :: v').head? ≠ some (s.1, !s.2)) =
        Finset.univ.filter fun s : α × Bool ↦ s ≠ (a.1, !a.2) := by
      ext s
      rcases a with ⟨a₁, a₂⟩
      rcases s with ⟨s₁, s₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.head?_cons,
        Option.some.injEq, ne_eq, Prod.mk.injEq, not_and]
      cases a₂ <;> cases s₂ <;> simp [ne_comm]
    have hsum :
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ (a :: v').head? ≠ some (s.1, !s.2)),
          elemCount R (_root_.FreeGroup.mk [s] * w) v =
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a.1, !a.2)),
          (WordCount.elemWordCount (s :: a :: v') v.toWord : R) := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hhead : w.toWord.head? ≠ some (s.1, !s.2) := by
        rw [hword]; rw [← hfilt, Finset.mem_filter] at hs; exact hs.2
      rw [elemCount_eq_cast, _root_.FreeGroup.toWord_mk_mul_eq,
        ite_eq_right_iff.mpr fun h ↦ (hhead h).elim, hword]
    rw [elemCount_eq_cast, hsum, hword]
    exact sub_eq_iff_eq_add.mpr hcast

/-- Reduced right-extension relation on `FreeGroup α`: for `w ≠ 1`,
`elemCount R w v - ∑ s ≠ w_fin⁻¹, elemCount R (w * mk [s]) v` is `1` if `w.toWord <:+ v.toWord`
and `0` otherwise. -/
theorem elemCount_right_ext_identity [Fintype α] [DecidableEq α] {R : Type*} [Ring R]
    {w : _root_.FreeGroup α} (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    elemCount R w v -
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
          elemCount R (w * _root_.FreeGroup.mk [s]) v =
      if w.toWord <:+ v.toWord then 1 else 0 := by
  have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw
  rcases List.eq_nil_or_concat w.toWord with hnil | ⟨v', b, hword⟩
  · exact (hne hnil).elim
  · rw [List.concat_eq_append] at hword
    have hnat := WordCount.elemWordCount_append_sum_isReduced (v' := v') (b := b)
      (_root_.FreeGroup.isReduced_toWord (x := v))
    have hcast := congrArg (Nat.cast (R := R)) hnat
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_sum] at hcast
    have hfilt : (Finset.univ.filter fun s : α × Bool ↦
          (v' ++ [b]).getLast? ≠ some (s.1, !s.2)) =
        Finset.univ.filter fun s : α × Bool ↦ s ≠ (b.1, !b.2) := by
      ext s
      rcases b with ⟨b₁, b₂⟩
      rcases s with ⟨s₁, s₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getLast?_concat,
        Option.some.injEq, ne_eq, Prod.mk.injEq, not_and]
      cases b₂ <;> cases s₂ <;> simp [ne_comm]
    have hsum : ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦
          (v' ++ [b]).getLast? ≠ some (s.1, !s.2)),
          elemCount R (w * _root_.FreeGroup.mk [s]) v =
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (b.1, !b.2)),
          (WordCount.elemWordCount (v' ++ [b] ++ [s]) v.toWord : R) := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlast : w.toWord.getLast? ≠ some (s.1, !s.2) := by
        rw [hword]; rw [← hfilt, Finset.mem_filter] at hs; exact hs.2
      rw [elemCount_eq_cast, _root_.FreeGroup.toWord_mul_mk_eq,
        ite_eq_right_iff.mpr fun h ↦ (hlast h).elim, List.concat_eq_append, hword]
    rw [elemCount_eq_cast, hword, hsum]
    exact sub_eq_iff_eq_add.mpr hcast

end ElementaryCount

end FreeGroup

end Papers.arxiv_2306_15520
