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

public import Papers.arxiv_2306_15520.CleanWords
public import Papers.arxiv_2306_15520.GroupSpaces
public import Papers.arxiv_2306_15520.MonoidLinearIndep

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Ring

/-!
# Linear Independence of the Canonical Free-Group Counting Basis

Power-evaluation, singleton-evaluation, and minimum-length evaluation helpers together with the
linear independence of the canonical basis word set `FreeGroup.basisWords` in
`FreeGroup.quotCounting` over any non-ultrametric normed field, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.sum_elemCount_sandwich_pow_eval`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_of_ne_one_of_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_of_ne_one_inv_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_self_of_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCount_inv_self_inv_pow`,
  `Papers.arxiv_2306_15520.FreeGroup.sum_elemCount_eq_self_of_min`,
  `Papers.arxiv_2306_15520.FreeGroup.sum_elemCount_len_one_of_ne`,
  `Papers.arxiv_2306_15520.FreeGroup.linearIndependent_quotElemCount_basisWords`.

## Source correspondence

- `\label{lemm:find}` (`main.tex`):
  `FreeGroup.linearIndependent_quotElemCount_basisWords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace FreeGroup

section LinearIndependence

variable {α : Type*}

/-- Power-evaluation identity for a linear combination of elementary counting functions on
`x * a₁ ^ L * y * (a₁⁻¹) ^ L`. -/
theorem sum_elemCount_sandwich_pow_eval {𝕜 : Type*} [Semiring 𝕜] [DecidableEq α]
    {a₁ : α} {s : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hs : ∀ u ∈ s, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false))
    {L : ℕ} (hL1 : 1 ≤ L) (hL : ∀ u ∈ s, u.toWord.length ≤ L)
    {x y : _root_.FreeGroup α}
    (hx : x ≠ 1 ∧ x.toWord.head? ≠ some (a₁, true) ∧ x.toWord.getLast? ≠ some (a₁, false))
    (hy : y ≠ 1 ∧ y.toWord.head? ≠ some (a₁, false) ∧ y.toWord.getLast? ≠ some (a₁, true))
    (k : ℕ) :
    (∑ u ∈ s, c u • elemCount 𝕜 u)
        ((x * _root_.FreeGroup.of a₁ ^ L * y * (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1)) =
      (∑ u ∈ s, c u • elemCount 𝕜 u) (x * _root_.FreeGroup.of a₁ ^ L) +
        (∑ u ∈ s, c u • elemCount 𝕜 u) y +
        (k : 𝕜) * ((∑ u ∈ s, c u • elemCount 𝕜 u)
            ((_root_.FreeGroup.of a₁)⁻¹ ^ L * x * _root_.FreeGroup.of a₁ ^ L) +
          (∑ u ∈ s, c u • elemCount 𝕜 u) y) := by
  have hx_ne : x.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hx.1
  have hy_ne : y.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hy.1
  have hL0 : L ≠ 0 := by omega
  have hv1 : (x * _root_.FreeGroup.of a₁ ^ L).toWord =
      x.toWord ++ List.replicate L (a₁, true) :=
    toWord_mul_of_pow hx.2.2 L
  have hv2 : (y * (_root_.FreeGroup.of a₁)⁻¹ ^ L).toWord =
      y.toWord ++ List.replicate L (a₁, false) :=
    toWord_mul_inv_of_pow hy.2.2 L
  let v : _root_.FreeGroup α :=
    x * _root_.FreeGroup.of a₁ ^ L * y * (_root_.FreeGroup.of a₁)⁻¹ ^ L
  have hv_eq : v =
      (x * _root_.FreeGroup.of a₁ ^ L) * (y * (_root_.FreeGroup.of a₁)⁻¹ ^ L) := by
    simp only [v, mul_assoc]
  have hjoin12 : ∀ a ∈ (x * _root_.FreeGroup.of a₁ ^ L).toWord.getLast?,
      ∀ b ∈ (y * (_root_.FreeGroup.of a₁)⁻¹ ^ L).toWord.head?, a.1 = b.1 → a.2 = b.2 := by
    intro a ha b hb _
    rw [hv1, Option.mem_def, List.getLast?_append_of_ne_nil _ (by simp [hL0]),
      List.getLast?_replicate] at ha
    simp only [hL0, ↓reduceIte, Option.some.injEq] at ha
    rw [hv2, Option.mem_def, List.head?_append_of_ne_nil _ hy_ne] at hb
    subst ha; by_contra hsnd; apply hy.2.1; rw [hb, Option.some.injEq]
    rcases b with ⟨b₁, b₂⟩; cases b₂ <;> simp_all
  have hv_word : v.toWord =
      x.toWord ++ List.replicate L (a₁, true) ++ (y.toWord ++ List.replicate L (a₁, false)) := by
    rw [hv_eq, toWord_mul_eq_append hjoin12, hv1, hv2]
  have hv_cyc : _root_.FreeGroup.IsCyclicallyReduced v.toWord := by
    refine ⟨_root_.FreeGroup.isReduced_toWord, fun a ha b hb _ ↦ ?_⟩
    rw [hv_word, Option.mem_def, List.getLast?_append_of_ne_nil _ (by simp [hL0]),
      List.getLast?_append_of_ne_nil _ (by simp [hL0]), List.getLast?_replicate] at ha
    simp only [hL0, ↓reduceIte, Option.some.injEq] at ha
    rw [hv_word, Option.mem_def, List.head?_append_of_ne_nil _ (by simp [hx_ne]),
      List.head?_append_of_ne_nil _ hx_ne] at hb
    subst ha; by_contra hsnd; apply hx.2.1; rw [hb, Option.some.injEq]
    rcases b with ⟨b₁, b₂⟩; cases b₂ <;> simp_all
  have hmid : ((_root_.FreeGroup.of a₁)⁻¹ ^ L * x * _root_.FreeGroup.of a₁ ^ L).toWord =
      List.replicate L (a₁, false) ++ x.toWord ++ List.replicate L (a₁, true) := by
    have h1 := toWord_inv_of_pow_mul hx.2.1 L
    have hlast : ((_root_.FreeGroup.of a₁)⁻¹ ^ L * x).toWord.getLast? ≠ some (a₁, false) := by
      rw [h1, List.getLast?_append_of_ne_nil _ hx_ne]; exact hx.2.2
    rw [toWord_mul_of_pow hlast L, h1]
  have hpow : (v ^ (k + 1)).toWord = (List.replicate (k + 1) v.toWord).flatten :=
    toWord_pow_eq_flatten hv_cyc (k + 1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs : ∀ u ∈ s,
      c u * elemCount 𝕜 u (v ^ (k + 1)) =
        c u * elemCount 𝕜 u (x * _root_.FreeGroup.of a₁ ^ L) + c u * elemCount 𝕜 u y +
          (k : 𝕜) * (c u * elemCount 𝕜 u
            ((_root_.FreeGroup.of a₁)⁻¹ ^ L * x * _root_.FreeGroup.of a₁ ^ L)) +
          (k : 𝕜) * (c u * elemCount 𝕜 u y) := fun u hu ↦ by
    rcases hs u hu with ⟨hu1, hu_ht, hu_lf⟩
    have hne : u.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hu1
    have hLu := hL u hu
    have hrep_t := WordCount.list_ne_replicate_of_head?_ne hne hu_ht
    have hrep_f := WordCount.list_ne_replicate_of_getLast?_ne hne hu_lf
    have hnat : ∀ n : ℕ,
        WordCount.elemWordCount u.toWord (List.replicate (n + 1) v.toWord).flatten =
          WordCount.elemWordCount u.toWord (x.toWord ++ List.replicate L (a₁, true)) +
            WordCount.elemWordCount u.toWord y.toWord +
            n * (WordCount.elemWordCount u.toWord
              (List.replicate L (a₁, false) ++ x.toWord ++ List.replicate L (a₁, true)) +
              WordCount.elemWordCount u.toWord y.toWord) := fun n ↦ by
      induction n with
      | zero =>
        rw [List.replicate_one, List.flatten_singleton, hv_word,
          WordCount.elemWordCount_append_replicate_append hne hLu hrep_t,
          WordCount.elemWordCount_replicate_append_of_head?_ne hne hu_ht,
          WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hu_lf]; simp
      | succ m ih =>
        have hv_split : v.toWord = (x.toWord ++ List.replicate L (a₁, true) ++ y.toWord) ++
            List.replicate L (a₁, false) := by rw [hv_word]; simp [List.append_assoc]
        obtain ⟨p, hp⟩ := WordCount.list_exists_flatten_replicate_eq_append
          (x.toWord ++ List.replicate L (a₁, true) ++ y.toWord) (List.replicate L (a₁, false)) m
        have hv_w1 : List.replicate L (a₁, false) ++ (x.toWord ++
            (List.replicate L (a₁, true) ++ (y.toWord ++ List.replicate L (a₁, false)))) =
            (List.replicate L (a₁, false) ++ x.toWord) ++ List.replicate L (a₁, true) ++
              (y.toWord ++ List.replicate L (a₁, false)) := by simp only [List.append_assoc]
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        nth_rw 1 [hv_split]; rw [hp]; nth_rw 1 [hv_word]; simp only [List.append_assoc]
        rw [← List.append_assoc p, WordCount.elemWordCount_append_replicate_append hne hLu hrep_f,
          ← hp, ← hv_split, ih, hv_w1,
          WordCount.elemWordCount_append_replicate_append hne hLu hrep_t,
          WordCount.elemWordCount_replicate_append_of_head?_ne hne hu_ht,
          WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hu_lf]
        simp only [List.append_assoc]; ring
    rw [elemCount_eq_cast, hpow, hnat k, elemCount_eq_cast, hv1, elemCount_eq_cast,
      elemCount_eq_cast, hmid]
    push_cast
    simp only [mul_add, ← mul_assoc, ← Nat.cast_comm k (c u), add_assoc]
  rw [Finset.sum_congr rfl hrhs]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_assoc]

/-- Any non-identity word `u` whose first letter is not `a₁` has `0` occurrences in
`of a₁ ^ k`. -/
theorem elemCount_of_ne_one_of_pow [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {a₁ : α} {u : _root_.FreeGroup α} (hu1 : u ≠ 1) (hu_ht : u.toWord.head? ≠ some (a₁, true))
    (k : ℕ) : elemCount 𝕜 u ((_root_.FreeGroup.of a₁) ^ k) = 0 := by
  have hne : u.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hu1
  rw [elemCount_eq_cast, _root_.FreeGroup.toWord_of_pow,
    WordCount.elemWordCount_replicate_eq_zero_of_ne hne
      (WordCount.list_ne_replicate_of_head?_ne hne hu_ht),
    Nat.cast_zero]

/-- Any non-identity word `u` whose last letter is not `a₁⁻¹` has `0` occurrences in
`(of a₁)⁻¹ ^ k`. -/
theorem elemCount_of_ne_one_inv_pow [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {a₁ : α} {u : _root_.FreeGroup α} (hu1 : u ≠ 1)
    (hu_lf : u.toWord.getLast? ≠ some (a₁, false)) (k : ℕ) :
    elemCount 𝕜 u ((_root_.FreeGroup.of a₁)⁻¹ ^ k) = 0 := by
  have hne : u.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hu1
  rw [elemCount_eq_cast, toWord_inv_of_pow,
    WordCount.elemWordCount_replicate_eq_zero_of_ne hne
      (WordCount.list_ne_replicate_of_getLast?_ne hne hu_lf),
    Nat.cast_zero]

/-- The generator `of a₁` occurs `k` times in `of a₁ ^ k`. -/
theorem elemCount_self_of_pow {𝕜 : Type*} [Semiring 𝕜] (a₁ : α) (k : ℕ) :
    elemCount 𝕜 (_root_.FreeGroup.of a₁) ((_root_.FreeGroup.of a₁) ^ k) = (k : 𝕜) := by
  classical
  rw [elemCount_eq_cast, _root_.FreeGroup.toWord_of, _root_.FreeGroup.toWord_of_pow,
    WordCount.elemWordCount_singleton, List.count_replicate]; simp

/-- The inverse generator `(of a₁)⁻¹` occurs `k` times in `(of a₁)⁻¹ ^ k`. -/
theorem elemCount_inv_self_inv_pow {𝕜 : Type*} [Semiring 𝕜] (a₁ : α) (k : ℕ) :
    elemCount 𝕜 (_root_.FreeGroup.of a₁)⁻¹ ((_root_.FreeGroup.of a₁)⁻¹ ^ k) = (k : 𝕜) := by
  classical
  rw [elemCount_eq_cast, _root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of,
    show _root_.FreeGroup.invRev [(a₁, true)] = [(a₁, false)] from rfl,
    toWord_inv_of_pow, WordCount.elemWordCount_singleton, List.count_replicate]; simp

/-- Evaluating a linear combination of elementary counting functions at a minimum-length element
`w ∈ S` (`w ≠ 1`) extracts its coefficient `c w`. -/
theorem sum_elemCount_eq_self_of_min [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {S : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜) {w : _root_.FreeGroup α}
    (hw : w ∈ S) (hmin : ∀ u ∈ S, w.toWord.length ≤ u.toWord.length) (hw1 : w ≠ 1) :
    (∑ u ∈ S, c u • elemCount 𝕜 u) w = c w := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ u ∈ S, c u * elemCount 𝕜 u w = if u = w then c u else 0 := fun u hu ↦ by
    split_ifs with huw
    · subst huw; rw [elemCount_self hw1, mul_one]
    · rw [elemCount_eq_zero_of_length_le_of_ne (hmin u hu) huw, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hw]

/-- Evaluating a linear combination of elementary counting functions whose patterns all have length
at least `1` at a length-`1` element `y ∉ S` yields `0`. -/
theorem sum_elemCount_len_one_of_ne [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {S : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hge : ∀ u ∈ S, 1 ≤ u.toWord.length) {y : _root_.FreeGroup α}
    (hy_len : y.toWord.length = 1) (hy_not : y ∉ S) :
    (∑ u ∈ S, c u • elemCount 𝕜 u) y = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [elemCount_eq_zero_of_length_le_of_ne (by rw [hy_len]; exact hge u hu)
    (fun h : u = y ↦ hy_not (h ▸ hu)), mul_zero]

private lemma basisWords_clean_vanish {𝕜 : Type*} [NormedField 𝕜] [DecidableEq α]
    (hArch : ¬ IsUltrametricDist 𝕜) {a₁ a₂ : α} (ha : a₁ ≠ a₂)
    {S : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hS_mem : ∀ u ∈ S, u ∈ basisWords a₁ a₂)
    (hS_ne1 : ∀ u ∈ S, u ≠ 1) (h1inv_not : (_root_.FreeGroup.of a₁)⁻¹ ∉ S)
    (hS_nz : ∀ u ∈ S, c u ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ v : _root_.FreeGroup α, ‖(∑ u ∈ S, c u • elemCount 𝕜 u) v‖ ≤ C) :
    (∀ w : _root_.FreeGroup α, IsCleanWord a₁ w → (∑ u ∈ S, c u • elemCount 𝕜 u) w = 0) ∧
      (∀ u ∈ S, 2 ≤ u.toWord.length) := by
  let f : _root_.FreeGroup α → 𝕜 := ∑ u ∈ S, c u • elemCount 𝕜 u
  have hS_pre : ∀ u ∈ S, u ∈ basisPreWords a₁ a₂ := fun u hu ↦ by
    rcases (mem_basisWords_iff a₁ a₂ u).mp (hS_mem u hu) with ⟨h | h, _⟩
    · exact h
    · exact (h1inv_not (h ▸ hu)).elim
  have hS_prop : ∀ u ∈ S, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false) := fun u hu ↦
    ⟨hS_ne1 u hu, ((mem_basisPreWords_iff a₁ a₂ u).mp (hS_pre u hu)).1,
      ((mem_basisPreWords_iff a₁ a₂ u).mp (hS_pre u hu)).2.2.1⟩
  let L := max 1 (S.sup fun u ↦ u.toWord.length)
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hL : ∀ u ∈ S, u.toWord.length ≤ L := fun u hu ↦
    (Finset.le_sup (f := fun u : _root_.FreeGroup α ↦ u.toWord.length) hu).trans (le_max_right 1 _)
  have hclean_r : ∀ w : _root_.FreeGroup α,
      IsCleanWord a₁ w → f (w * _root_.FreeGroup.of a₁ ^ L) = 0 := fun w hw ↦ by
    by_contra hne0
    exact not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (w * _root_.FreeGroup.of a₁ ^ L) ^ k) (y₀ := 0) hne0
      fun k ↦ by rw [zero_add]; exact cleanWord_mul_pow_eval c hS_prop hL1 hL hw k
  have hS_ge1 : ∀ u ∈ S, 1 ≤ u.toWord.length := fun u hu ↦
    List.length_pos_iff.mpr (mt _root_.FreeGroup.toWord_eq_nil_iff.mp (hS_ne1 u hu))
  have ha2_not : _root_.FreeGroup.of a₂ ∉ S := fun h ↦
    ((mem_basisWords_iff a₁ a₂ (_root_.FreeGroup.of a₂)).mp (hS_mem _ h)).2 rfl
  have hfa2_zero : f (_root_.FreeGroup.of a₂) = 0 :=
    sum_elemCount_len_one_of_ne c hS_ge1 (by simp [_root_.FreeGroup.toWord_of]) ha2_not
  have ha2_hy : _root_.FreeGroup.of a₂ ≠ 1 ∧
      (_root_.FreeGroup.of a₂).toWord.head? ≠ some (a₁, false) ∧
      (_root_.FreeGroup.of a₂).toWord.getLast? ≠ some (a₁, true) := by
    simp [_root_.FreeGroup.toWord_of, _root_.FreeGroup.of_ne_one, ha.symm]
  have hclean_mid : ∀ w : _root_.FreeGroup α, IsCleanWord a₁ w →
      f ((_root_.FreeGroup.of a₁)⁻¹ ^ L * w * _root_.FreeGroup.of a₁ ^ L) = 0 := fun w hw ↦ by
    by_contra hne0
    have hw' := (isCleanWord_iff a₁ w).mp hw
    have hwx : w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, true) ∧ w.toWord.getLast? ≠ some (a₁, false) :=
      ⟨hw'.1, hw'.2.1, hw'.2.2.2.2⟩
    refine not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (w * _root_.FreeGroup.of a₁ ^ L * _root_.FreeGroup.of a₂ *
        (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1))
      (y₀ := 0) hne0 fun k ↦ ?_
    have hpow := sum_elemCount_sandwich_pow_eval c hS_prop hL1 hL hwx ha2_hy k
    dsimp only [f] at hclean_r hfa2_zero ⊢
    rw [hpow, hclean_r w hw, hfa2_zero, zero_add, add_zero, zero_add]
  have hclean_zero : ∀ w : _root_.FreeGroup α, IsCleanWord a₁ w → f w = 0 := fun w hw ↦ by
    by_contra hne0
    have hw' := (isCleanWord_iff a₁ w).mp hw
    have hwx : w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, true) ∧ w.toWord.getLast? ≠ some (a₁, false) :=
      ⟨hw'.1, hw'.2.1, hw'.2.2.2.2⟩
    have hwy : w ≠ 1 ∧ w.toWord.head? ≠ some (a₁, false) ∧ w.toWord.getLast? ≠ some (a₁, true) :=
      ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1⟩
    refine not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (w * _root_.FreeGroup.of a₁ ^ L * w * (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1))
      (y₀ := f w) hne0 fun k ↦ ?_
    have hpow := sum_elemCount_sandwich_pow_eval c hS_prop hL1 hL hwx hwy k
    dsimp only [f] at hclean_r hclean_mid ⊢
    rw [hpow, hclean_r w hw, hclean_mid w hw, zero_add]
  refine ⟨hclean_zero, fun u hu ↦ ?_⟩
  by_contra hlt2
  have hlen1 : u.toWord.length = 1 := by have := hS_ge1 u hu; omega
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen1
  have hupre := (mem_basisPreWords_iff a₁ a₂ u).mp (hS_pre u hu)
  have hne_at : b ≠ (a₁, true) := fun h ↦ hupre.1 (by rw [hb, h, List.head?_cons])
  have hne_af : b ≠ (a₁, false) := fun h ↦ h1inv_not (by
    convert hu using 1; apply _root_.FreeGroup.toWord_injective
    rw [hb, h, _root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of]; rfl)
  have huclean : IsCleanWord a₁ u := by
    rw [isCleanWord_iff, hb]
    refine ⟨hS_ne1 u hu, ?_, ?_, ?_, ?_⟩ <;> simp [hne_at, hne_af]
  have hfu : f u = c u :=
    sum_elemCount_eq_self_of_min c hu (fun v hv ↦ by rw [hlen1]; exact hS_ge1 v hv) (hS_ne1 u hu)
  exact hS_nz u hu (hfu ▸ hclean_zero u huclean)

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

private lemma deltaHead_eq_zero_of_prefix_pair [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {a₁ a₂ : α} {S : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hS_pre : ∀ u ∈ S, u ∈ basisPreWords a₁ a₂)
    {w' : _root_.FreeGroup α} (hpre : [(a₂, true), (a₁, false)] <+: w'.toWord) :
    deltaHead 𝕜 S c w' = 0 := by
  rw [deltaHead_def]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨hvS, hv2, _⟩ := Finset.mem_filter.mp hv
  have hv2' : 2 ≤ v.toWord.length := by convert hv2
  have hnot : ¬ (v.toWord <+: w'.toWord) := by
    intro hv_pre
    apply (mem_basisPreWords_iff a₁ a₂ v).mp (hS_pre v hvS) |>.2.1
    obtain ⟨r, hr⟩ := hv_pre
    obtain ⟨t, ht⟩ := hpre
    have htake := congrArg (List.take 2) (hr.trans ht.symm)
    rw [List.take_append_of_le_length hv2', List.take_append_of_le_length (by simp)] at htake
    rw [show List.take 2 [(a₂, true), (a₁, false)] = [(a₂, true), (a₁, false)] from rfl] at htake
    exact ⟨v.toWord.drop 2, by rw [← htake, List.take_append_drop]⟩
  split_ifs with h
  · exact (hnot (by convert h)).elim
  · exact mul_zero _

private lemma deltaLast_eq_zero_of_suffix_pair [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    {a₁ a₂ : α} {S : Finset (_root_.FreeGroup α)} (c : _root_.FreeGroup α → 𝕜)
    (hS_pre : ∀ u ∈ S, u ∈ basisPreWords a₁ a₂)
    {w' : _root_.FreeGroup α} (hsuf : [(a₁, true), (a₂, false)] <:+ w'.toWord) :
    deltaLast 𝕜 S c w' = 0 := by
  rw [deltaLast_def]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨hvS, hv2, _⟩ := Finset.mem_filter.mp hv
  have hv2' : 2 ≤ v.toWord.length := by convert hv2
  have hnot : ¬ (v.toWord <:+ w'.toWord) := by
    intro hv_suf
    apply (mem_basisPreWords_iff a₁ a₂ v).mp (hS_pre v hvS) |>.2.2.2
    obtain ⟨r, hr⟩ := List.reverse_prefix.mpr hv_suf
    obtain ⟨t, ht⟩ := List.reverse_prefix.mpr hsuf
    have htake := congrArg (List.take 2) (hr.trans ht.symm)
    rw [List.take_append_of_le_length (by simpa using hv2'),
      List.take_append_of_le_length (by simp)] at htake
    rw [show List.take 2 [(a₁, true), (a₂, false)].reverse = [(a₂, false), (a₁, true)]
      from rfl] at htake
    rw [← List.reverse_prefix,
      show [(a₁, true), (a₂, false)].reverse = [(a₂, false), (a₁, true)] from rfl]
    exact ⟨v.toWord.reverse.drop 2, by rw [← htake, List.take_append_drop]⟩
  split_ifs with h
  · exact (hnot (by convert h)).elim
  · exact mul_zero _

/-- The canonical set `{quotElemCount 𝕜 α w | w ∈ basisWords a₁ a₂}` is linearly independent in
`FreeGroup.quotCounting 𝕜 α` over any non-ultrametric normed field `𝕜` whenever `a₁ ≠ a₂`. -/
theorem linearIndependent_quotElemCount_basisWords {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    LinearIndependent 𝕜 fun w : basisWords a₁ a₂ ↦ quotElemCount 𝕜 α w.1 := by
  classical
  rw [linearIndependent_iff']
  intro s x hs u₀ hu₀
  by_contra hx0
  let s' := s.filter (fun u ↦ x u ≠ 0)
  have hs'_ne : s'.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hx0⟩⟩
  have hker : ∑ u ∈ s', x u • elemCountFun 𝕜 α u.1 ∈ boundedKernel 𝕜 α := by
    rw [← Submodule.Quotient.mk_eq_zero (boundedKernel 𝕜 α), ← Submodule.mkQ_apply, map_sum]
    simp_rw [map_smul, ← quotElemCount_def]
    exact (sum_filter_ne_zero_smul s x (fun u ↦ quotElemCount 𝕜 α u.1)).trans hs
  obtain ⟨C, hC⟩ := mem_boundedKernel_iff.mp hker
  let S : Finset (_root_.FreeGroup α) := s'.image Subtype.val
  let c : _root_.FreeGroup α → 𝕜 := fun u ↦ if hu : u ∈ basisWords a₁ a₂ then x ⟨u, hu⟩ else 0
  have hS_ne : S.Nonempty := hs'_ne.image Subtype.val
  have hS_mem : ∀ u ∈ S, u ∈ basisWords a₁ a₂ := fun u hu ↦
    let ⟨v, _, hv⟩ := Finset.mem_image.mp hu; hv ▸ v.2
  have hS_nz : ∀ u ∈ S, c u ≠ 0 := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hcv : c v.1 = x v := by
      dsimp only [c]; split_ifs with h <;> [rfl; exact (h v.2).elim]
    exact hcv ▸ (Finset.mem_filter.mp hv).2
  have hsum_eq : (∑ u ∈ s', x u • elemCountFun 𝕜 α u.1 : countingSubmodule 𝕜 α).1 =
      ∑ u ∈ S, c u • elemCount 𝕜 u := by
    rw [Submodule.coe_sum, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcv : c v.1 = x v := by
      dsimp only [c]; split_ifs with h <;> [rfl; exact (h v.2).elim]
    simp only [SetLike.val_smul, coe_elemCountFun, hcv]
  let f : _root_.FreeGroup α → 𝕜 := ∑ u ∈ S, c u • elemCount 𝕜 u
  have hbdd : ∃ C : ℝ, ∀ v : _root_.FreeGroup α, ‖f v‖ ≤ C :=
    ⟨C, fun v ↦ by simpa only [f, ← hsum_eq] using hC v⟩
  have h1_not : (1 : _root_.FreeGroup α) ∉ S := fun h1 ↦ by
    refine not_bounded_of_linear_growth hArch hbdd (fun k ↦ (_root_.FreeGroup.of a₁) ^ k) (y₀ := 0)
      (hS_nz 1 h1) fun k ↦ ?_
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    have hterm : ∀ u ∈ S, c u * elemCount 𝕜 u ((_root_.FreeGroup.of a₁) ^ k) =
        if u = 1 then (k : 𝕜) * c u else 0 := fun u hu ↦ by
      split_ifs with hu1
      · subst hu1
        rw [elemCount_one_left, _root_.FreeGroup.toWord_of_pow, List.length_replicate, mul_comm]
      · have hu_ht : u.toWord.head? ≠ some (a₁, true) := by
          rcases (mem_basisWords_iff a₁ a₂ u).mp (hS_mem u hu) with ⟨hu_pre | rfl, _⟩
          · exact ((mem_basisPreWords_iff a₁ a₂ u).mp hu_pre).1
          · rw [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of]
            simp [_root_.FreeGroup.invRev]
        rw [elemCount_of_ne_one_of_pow hu1 hu_ht k, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [h1]
  have hS_ne1 : ∀ u ∈ S, u ≠ 1 := fun u hu h ↦ h1_not (h ▸ hu)
  have h1inv_not : (_root_.FreeGroup.of a₁)⁻¹ ∉ S := fun h1inv ↦ by
    refine not_bounded_of_linear_growth hArch hbdd (fun k ↦ (_root_.FreeGroup.of a₁)⁻¹ ^ k)
      (y₀ := 0) (hS_nz (_root_.FreeGroup.of a₁)⁻¹ h1inv) fun k ↦ ?_
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    have hterm : ∀ u ∈ S, c u * elemCount 𝕜 u ((_root_.FreeGroup.of a₁)⁻¹ ^ k) =
        if u = (_root_.FreeGroup.of a₁)⁻¹ then (k : 𝕜) * c u else 0 := fun u hu ↦ by
      split_ifs with hu_eq
      · subst hu_eq; rw [elemCount_inv_self_inv_pow a₁ k, mul_comm]
      · have hu_pre : u ∈ basisPreWords a₁ a₂ := by
          rcases (mem_basisWords_iff a₁ a₂ u).mp (hS_mem u hu) with ⟨h | h, _⟩
          · exact h
          · exact (hu_eq h).elim
        rw [elemCount_of_ne_one_inv_pow (hS_ne1 u hu)
          ((mem_basisPreWords_iff a₁ a₂ u).mp hu_pre).2.2.1 k, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [h1inv]
  have hS_pre : ∀ u ∈ S, u ∈ basisPreWords a₁ a₂ := fun u hu ↦ by
    rcases (mem_basisWords_iff a₁ a₂ u).mp (hS_mem u hu) with ⟨h | h, _⟩
    · exact h
    · exact (h1inv_not (h ▸ hu)).elim
  obtain ⟨hclean_zero, hS_ge2⟩ :=
    basisWords_clean_vanish hArch ha c hS_mem hS_ne1 h1inv_not hS_nz hbdd
  have hfa2_zero : f (_root_.FreeGroup.of a₂) = 0 :=
    sum_elemCount_len_one_of_ne c (fun u hu ↦ by have := hS_ge2 u hu; omega)
      (by simp [_root_.FreeGroup.toWord_of])
      (fun h ↦ ((mem_basisWords_iff a₁ a₂ (_root_.FreeGroup.of a₂)).mp (hS_mem _ h)).2 rfl)
  have hfa2inv_zero : f (_root_.FreeGroup.of a₂)⁻¹ = 0 :=
    sum_elemCount_len_one_of_ne c (fun u hu ↦ by have := hS_ge2 u hu; omega)
      (by simp [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of, _root_.FreeGroup.invRev])
      fun h ↦ by
        have := hS_ge2 _ h
        rw [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of, _root_.FreeGroup.invRev_length,
          List.length_singleton] at this
        omega
  obtain ⟨w, hw_mem, hw_min⟩ := S.exists_min_image (fun u ↦ u.toWord.length) hS_ne
  have hw1 : w ≠ 1 := hS_ne1 w hw_mem
  have hw_ne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw1
  have hw_pre := (mem_basisPreWords_iff a₁ a₂ w).mp (hS_pre w hw_mem)
  have hfw_ne : f w ≠ 0 := by
    rw [show f w = c w from sum_elemCount_eq_self_of_min c hw_mem hw_min hw1]; exact hS_nz w hw_mem
  have hw_not_clean : ¬ IsCleanWord a₁ w := fun h ↦ hfw_ne (hclean_zero w h)
  rw [isCleanWord_iff] at hw_not_clean
  have hcases : w.toWord.head? = some (a₁, false) ∨ w.toWord.getLast? = some (a₁, true) := by
    by_contra hnone; push Not at hnone
    exact hw_not_clean ⟨hw1, hw_pre.1, hnone.1, hnone.2, hw_pre.2.2.1⟩
  have hclean_contra : ∀ {w' : _root_.FreeGroup α}, IsCleanWord a₁ w' → f w' = f w → False :=
    fun hw' hfw' ↦ hfw_ne (hfw'.symm.trans (hclean_zero _ hw'))
  by_cases hhead : w.toWord.head? = some (a₁, false)
  · by_cases hlast : w.toWord.getLast? = some (a₁, true)
    · have hw_h2 : w.toWord.head? ≠ some (a₂, false) := by rw [hhead]; simp [ha]
      have hw_l2 : w.toWord.getLast? ≠ some (a₂, true) := by rw [hlast]; simp [ha]
      have hmul_last : (_root_.FreeGroup.of a₂ * w).toWord.getLast? ≠ some (a₂, true) := by
        rw [toWord_of_mul_eq_cons hw_h2, List.getLast?_cons_of_ne_nil hw_ne]; exact hw_l2
      have hw'_word : (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹).toWord =
          (a₂, true) :: (w.toWord ++ [(a₂, false)]) := by
        rw [toWord_mul_inv_of_eq_concat hmul_last, toWord_of_mul_eq_cons hw_h2, List.cons_append]
      have hw'_pre : [(a₂, true), (a₁, false)] <+:
          (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹).toWord := by
        obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hhead
        rw [hw'_word, htl]; exact ⟨tl ++ [(a₂, false)], rfl⟩
      have hw'_suf : [(a₁, true), (a₂, false)] <:+
          (_root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹).toWord := by
        obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hlast
        rw [hw'_word, hinit]; exact ⟨(a₂, true) :: init, by simp [List.append_assoc]⟩
      have hw'_not_S : _root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹ ∉ S := fun h ↦
        ((mem_basisPreWords_iff a₁ a₂ _).mp (hS_pre _ h)).2.1 hw'_pre
      refine hclean_contra (w' := _root_.FreeGroup.of a₂ * w * (_root_.FreeGroup.of a₂)⁻¹) ?_ ?_
      · rw [isCleanWord_iff, hw'_word]
        refine ⟨mt _root_.FreeGroup.toWord_eq_nil_iff.mpr (by rw [hw'_word]; simp),
          by simp [ha.symm], by simp [ha.symm], ?_, ?_⟩ <;>
          rw [List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_append_of_ne_nil _ (by simp)] <;> simp [ha.symm]
      · have heq := eval_of_mul_mul_inv_of_eq S c hw1 hw_h2 hw_l2
        dsimp only [f] at hfa2_zero hfa2inv_zero ⊢
        rw [heq, deltaHead_eq_zero_of_prefix_pair c hS_pre hw'_pre,
          deltaLast_eq_zero_of_suffix_pair c hS_pre hw'_suf,
          ite_eq_right_iff.mpr (fun h ↦ (hw'_not_S h).elim), hfa2_zero, hfa2inv_zero]; ring
    · have hw_h2 : w.toWord.head? ≠ some (a₂, false) := by rw [hhead]; simp [ha]
      have hw'_word : (_root_.FreeGroup.of a₂ * w).toWord = (a₂, true) :: w.toWord :=
        toWord_of_mul_eq_cons hw_h2
      have hw'_pre : [(a₂, true), (a₁, false)] <+: (_root_.FreeGroup.of a₂ * w).toWord := by
        obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hhead
        rw [hw'_word, htl]; exact ⟨tl, rfl⟩
      refine hclean_contra (w' := _root_.FreeGroup.of a₂ * w) ?_ ?_
      · rw [isCleanWord_iff, hw'_word]
        refine ⟨mt _root_.FreeGroup.toWord_eq_nil_iff.mpr (by rw [hw'_word]; simp),
          by simp [ha.symm], by simp [ha.symm], ?_, ?_⟩ <;>
          rw [List.getLast?_cons_of_ne_nil hw_ne]
        · exact hlast
        · exact hw_pre.2.2.1
      · have heq := eval_of_mul_eq_add_deltaHead S c hw_h2
        dsimp only [f] at hfa2_zero ⊢
        rw [heq, deltaHead_eq_zero_of_prefix_pair c hS_pre hw'_pre, hfa2_zero, add_zero, add_zero]
  · have hlast : w.toWord.getLast? = some (a₁, true) := hcases.resolve_left hhead
    have hw_l2 : w.toWord.getLast? ≠ some (a₂, true) := by rw [hlast]; simp [ha]
    have hw'_word : (w * (_root_.FreeGroup.of a₂)⁻¹).toWord = w.toWord ++ [(a₂, false)] :=
      toWord_mul_inv_of_eq_concat hw_l2
    have hw'_suf : [(a₁, true), (a₂, false)] <:+ (w * (_root_.FreeGroup.of a₂)⁻¹).toWord := by
      obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [hw'_word, hinit]; exact ⟨init, by simp [List.append_assoc]⟩
    refine hclean_contra (w' := w * (_root_.FreeGroup.of a₂)⁻¹) ?_ ?_
    · rw [isCleanWord_iff, hw'_word]
      refine ⟨mt _root_.FreeGroup.toWord_eq_nil_iff.mpr (by rw [hw'_word]; simp), ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hw_ne]; exact hw_pre.1
      · rw [List.head?_append_of_ne_nil _ hw_ne]; exact hhead
      · rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp [ha.symm]
      · rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp [ha.symm]
    · have heq := eval_mul_inv_of_eq_add_deltaLast S c hw_l2
      dsimp only [f] at hfa2inv_zero ⊢
      rw [heq, deltaLast_eq_zero_of_suffix_pair c hS_pre hw'_suf, hfa2inv_zero, add_zero, add_zero]

end LinearIndependence

end FreeGroup

end Papers.arxiv_2306_15520
