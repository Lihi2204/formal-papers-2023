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
public import Papers.arxiv_2306_15520.MonoidSpaces

import Mathlib.Tactic.Ring

/-!
# Linear Independence of the Canonical Free-Monoid Counting Basis

Shared boundedness and support-restriction helpers (`not_bounded_of_linear_growth` and
`sum_filter_ne_zero_smul`) together with the linear independence of the canonical basis word set
`FreeMonoid.basisWords` in `FreeMonoid.quotCounting` over any non-ultrametric normed field,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_15520.not_bounded_of_linear_growth`,
  `Papers.arxiv_2306_15520.sum_filter_ne_zero_smul`.
- `Papers.arxiv_2306_15520.FreeMonoid.linearIndependent_quotElemCount_basisWords`.

## Source correspondence

- `\label{lemm:mind}` (`main.tex`):
  `FreeMonoid.linearIndependent_quotElemCount_basisWords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

section Helpers

/-- A bounded function on `X` over a non-ultrametric normed field cannot grow linearly along a
sequence `g : ℕ → X` with nonzero step `x`. -/
theorem not_bounded_of_linear_growth {𝕜 X : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {f : X → 𝕜} (hbdd : ∃ C : ℝ, ∀ v : X, ‖f v‖ ≤ C)
    (g : ℕ → X) {y₀ x : 𝕜} (hx : x ≠ 0) (hval : ∀ k : ℕ, f (g k) = y₀ + (k : 𝕜) * x) :
    False := by
  obtain ⟨C, hC⟩ := hbdd
  refine NormedField.not_bddAbove_natCast_mul_of_not_isUltrametricDist hArch hx ⟨C + ‖y₀‖, ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only
  rw [show (k : 𝕜) * x = f (g k) - y₀ from by rw [hval k]; ring]
  exact (norm_sub_le _ _).trans (add_le_add (hC (g k)) le_rfl)

/-- Restricting a finite linear combination to the support of nonzero coefficients leaves the
sum unchanged. -/
theorem sum_filter_ne_zero_smul {ι M R : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (x : ι → R) (F : ι → M) [DecidablePred fun u ↦ x u ≠ 0] :
    ∑ u ∈ s.filter (fun u ↦ x u ≠ 0), x u • F u = ∑ u ∈ s, x u • F u := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hx : x u = 0 <;> simp [hx]

end Helpers

namespace FreeMonoid

section LinearIndependence

variable {α : Type*}

private lemma toList_pow (w : _root_.FreeMonoid α) (k : ℕ) :
    (w ^ k).toList = (List.replicate k w.toList).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, _root_.FreeMonoid.toList_mul, ih, List.replicate_succ', List.flatten_append,
      List.flatten_singleton]

private lemma elemCount_basisWord_of_pow_ne_one {𝕜 : Type*} [Semiring 𝕜]
    {a₁ : α} {u : _root_.FreeMonoid α} (hu : u ∈ basisWords a₁) (hu1 : u ≠ 1) (k : ℕ) :
    elemCount 𝕜 u ((_root_.FreeMonoid.of a₁) ^ k) = 0 := by
  classical
  have hne : u.toList ≠ [] := fun h ↦ hu1 (_root_.FreeMonoid.ext h)
  have hhead : u.toList.head? ≠ some a₁ := ((mem_basisWords_iff a₁ u).mp hu).1
  rw [elemCount_eq_cast, toList_pow, _root_.FreeMonoid.toList_of,
    List.flatten_replicate_singleton,
    WordCount.elemWordCount_replicate_eq_zero_of_ne hne
      (WordCount.list_ne_replicate_of_head?_ne hne hhead),
    Nat.cast_zero]

private lemma elemCount_basisWord_mul_of_pow_pow_self {𝕜 : Type*} [Semiring 𝕜]
    {a₁ : α} {w : _root_.FreeMonoid α} (hw : w ∈ basisWords a₁) (hw1 : w ≠ 1)
    {L : ℕ} (hL : w.toList.length ≤ L) (k : ℕ) :
    elemCount 𝕜 w ((w * (_root_.FreeMonoid.of a₁) ^ L) ^ k) = (k : 𝕜) := by
  classical
  have hne : w.toList ≠ [] := fun h ↦ hw1 (_root_.FreeMonoid.ext h)
  have hhead : w.toList.head? ≠ some a₁ := ((mem_basisWords_iff a₁ w).mp hw).1
  have hlast : w.toList.getLast? ≠ some a₁ := ((mem_basisWords_iff a₁ w).mp hw).2
  rw [elemCount_eq_cast, toList_pow, _root_.FreeMonoid.toList_mul, toList_pow,
    _root_.FreeMonoid.toList_of, List.flatten_replicate_singleton,
    WordCount.elemWordCount_replicate_flatten hne hL
      (WordCount.list_ne_replicate_of_head?_ne hne hhead) k,
    WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hlast,
    WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hlast,
    WordCount.elemWordCount_replicate_append_of_head?_ne hne hhead,
    WordCount.elemWordCount_eq_self hne]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, mul_one]
    rw [Nat.add_comm]

private lemma elemCount_basisWord_mul_of_pow_pow_ne {𝕜 : Type*} [Semiring 𝕜]
    {a₁ : α} {u w : _root_.FreeMonoid α} (hu : u ∈ basisWords a₁) (hu1 : u ≠ 1)
    {L : ℕ} (hL : u.toList.length ≤ L) (hmin : w.toList.length ≤ u.toList.length)
    (hne_uw : u ≠ w) (k : ℕ) :
    elemCount 𝕜 u ((w * (_root_.FreeMonoid.of a₁) ^ L) ^ k) = 0 := by
  classical
  have hne : u.toList ≠ [] := fun h ↦ hu1 (_root_.FreeMonoid.ext h)
  have hhead : u.toList.head? ≠ some a₁ := ((mem_basisWords_iff a₁ u).mp hu).1
  have hlast : u.toList.getLast? ≠ some a₁ := ((mem_basisWords_iff a₁ u).mp hu).2
  have hne_list : u.toList ≠ w.toList := fun h ↦ hne_uw (_root_.FreeMonoid.ext h)
  rw [elemCount_eq_cast, toList_pow, _root_.FreeMonoid.toList_mul, toList_pow,
    _root_.FreeMonoid.toList_of, List.flatten_replicate_singleton,
    WordCount.elemWordCount_replicate_flatten hne hL
      (WordCount.list_ne_replicate_of_head?_ne hne hhead) k,
    WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hlast,
    WordCount.elemWordCount_append_replicate_of_getLast?_ne hne hlast,
    WordCount.elemWordCount_replicate_append_of_head?_ne hne hhead,
    WordCount.elemWordCount_eq_zero_of_length_le_of_ne hmin hne_list]
  split_ifs <;> simp

/-- The canonical set `{quotElemCount 𝕜 α w | w ∈ basisWords a₁}` is linearly independent in
`FreeMonoid.quotCounting 𝕜 α` over any non-ultrametric normed field `𝕜`. -/
theorem linearIndependent_quotElemCount_basisWords {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) (a₁ : α) :
    LinearIndependent 𝕜 fun w : basisWords a₁ ↦ quotElemCount 𝕜 α w.1 := by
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
  have hbdd : ∃ C : ℝ, ∀ v : _root_.FreeMonoid α,
      ‖∑ u ∈ s', x u * elemCount 𝕜 u.1 v‖ ≤ C := ⟨C, fun v ↦ by
    simpa only [Submodule.coe_sum, SetLike.val_smul, coe_elemCountFun, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hC v⟩
  by_cases h1 : (⟨1, one_mem_basisWords a₁⟩ : basisWords a₁) ∈ s'
  · have hxe : x ⟨1, one_mem_basisWords a₁⟩ ≠ 0 := (Finset.mem_filter.mp h1).2
    refine not_bounded_of_linear_growth hArch hbdd (fun k ↦ (_root_.FreeMonoid.of a₁) ^ k)
      (y₀ := 0) hxe fun k ↦ ?_
    have hsum : ∑ u ∈ s', x u * elemCount 𝕜 u.1 ((_root_.FreeMonoid.of a₁) ^ k) =
        ∑ u ∈ s', if u = ⟨1, one_mem_basisWords a₁⟩ then (k : 𝕜) * x u else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu
      · have hu1 : u.1 = 1 := congrArg Subtype.val hu
        rw [hu1, elemCount_one_left, toList_pow, _root_.FreeMonoid.toList_of,
          List.flatten_replicate_singleton, List.length_replicate, mul_comm]
      · rw [elemCount_basisWord_of_pow_ne_one u.2 (fun h ↦ hu (Subtype.ext h)) k, mul_zero]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h h1).elim, zero_add]
  · have hne1 : ∀ u ∈ s', u.1 ≠ 1 := fun u hu h ↦
      h1 ((show u = ⟨1, one_mem_basisWords a₁⟩ from Subtype.ext h) ▸ hu)
    obtain ⟨w, hw_mem, hw_min⟩ := s'.exists_min_image (fun u ↦ u.1.toList.length) hs'_ne
    let L := s'.sup (fun u ↦ u.1.toList.length)
    have hxw : x w ≠ 0 := (Finset.mem_filter.mp hw_mem).2
    refine not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (w.1 * (_root_.FreeMonoid.of a₁) ^ L) ^ k) (y₀ := 0) hxw fun k ↦ ?_
    have hsum : ∑ u ∈ s', x u * elemCount 𝕜 u.1 ((w.1 * (_root_.FreeMonoid.of a₁) ^ L) ^ k) =
        ∑ u ∈ s', if u = w then (k : 𝕜) * x u else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hLu : u.1.toList.length ≤ L :=
        Finset.le_sup (f := fun u : basisWords a₁ ↦ u.1.toList.length) hu
      split_ifs with huw
      · subst huw
        rw [elemCount_basisWord_mul_of_pow_pow_self u.2 (hne1 u hu) hLu k, mul_comm]
      · rw [elemCount_basisWord_mul_of_pow_pow_ne u.2 (hne1 u hu) hLu (hw_min u hu)
          (fun h ↦ huw (Subtype.ext h)) k, mul_zero]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hw_mem).elim, zero_add]

end LinearIndependence

end FreeMonoid

end Papers.arxiv_2306_15520
