module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.Defs
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Finset.Card

/-!
# Contiguous $P_1$ Pure-Star Blocks and Greedy $P_3$ Prime-Star Builders

This module provides the reusable `P₁` pure-star and `P₃` greedy prime-star constructions shared
across Section 3 (Lemmas 3.1–3.6) of Lee and Keranen (`arXiv:2312.09371v1`), under standard Lean
axioms:

1. `p1PureStars`: the contiguous pure-star family `P₁` covering `[0, 6A)` with forward
   differences `{d ∈ [1, 6A] | d % 6 ≠ 0}`.
2. `greedyPrimeStars`: the greedy prime-star construction `P₃` choosing the `b`-th smallest
   available vertex as center and the `5` next largest available vertices as leaves, yielding
   strictly decreasing (hence pairwise distinct) positive forward differences.

## Main declarations

- `Papers.arxiv_2312_09371.p1PureStars`: contiguous `P₁` pure-star family on `[0, 6A)`.
- `Papers.arxiv_2312_09371.greedyPrimeStars`: greedy `P₃` prime-star family on a `6k`-element
  subset `R : Finset (Fin g)`.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 3 (lines 185–715).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

/-! ### `P₁` contiguous pure-star block on `[0, 6 * A)` -/

section P1Block

/-- The standard `P₁` family of `A` pure `5`-stars on `Fin g` (`6 * A ≤ g`): star `a : Fin A`
has center `a` and leaves `6 * A - 1 - (5 * a + k)` for `k : Fin 5` (`i = a + 1` and
`j = 6 * A + 4 - 5 * i` in `main.tex`). -/
def p1PureStars {g : ℕ} (A : ℕ) (hA : 6 * A ≤ g) (a : Fin A) : RawStar (Fin g) 5 where
  center := ⟨a.val, by omega⟩
  leaves k := ⟨6 * A - 1 - (5 * a.val + k.val), by omega⟩

@[simp]
theorem val_center_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) (a : Fin A) :
    ((p1PureStars A hA a).center).val = a.val := by
  rfl

@[simp]
theorem val_leaves_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) (a : Fin A) (k : Fin 5) :
    ((p1PureStars A hA a).leaves k).val = 6 * A - 1 - (5 * a.val + k.val) := by
  rfl

/-- Every star in `p1PureStars A hA` has `center < leaves k`. -/
theorem center_lt_leaves_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) (a : Fin A) (k : Fin 5) :
    (p1PureStars A hA a).center < (p1PureStars A hA a).leaves k := by
  change a.val < 6 * A - 1 - (5 * a.val + k.val)
  omega

/-- All vertices of `p1PureStars A hA` are strictly less than `6 * A`. -/
theorem vertex_lt_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) (a : Fin A) (x : Unit ⊕ Fin 5) :
    ((p1PureStars A hA a).vertex x).val < 6 * A := by
  cases x with
  | inl u =>
    simp only [RawStar.vertex_inl, val_center_p1PureStars]
    have := a.isLt
    omega
  | inr k =>
    simp only [RawStar.vertex_inr, val_leaves_p1PureStars]
    omega

/-- The vertex map of `p1PureStars A hA` is injective on `Fin A × (Unit ⊕ Fin 5)`. -/
theorem injective_vertex_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) :
    Function.Injective (fun p : Fin A × (Unit ⊕ Fin 5) ↦ (p1PureStars A hA p.1).vertex p.2) := by
  rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
  have hv : ((p1PureStars A hA a₁).vertex x₁).val = ((p1PureStars A hA a₂).vertex x₂).val :=
    congrArg Fin.val h
  cases x₁ with
  | inl u₁ =>
    cases u₁
    cases x₂ with
    | inl u₂ =>
      cases u₂
      simp only [RawStar.vertex_inl, val_center_p1PureStars] at hv
      exact Prod.ext (Fin.ext hv) rfl
    | inr k₂ =>
      simp only [RawStar.vertex_inl, RawStar.vertex_inr, val_center_p1PureStars,
        val_leaves_p1PureStars] at hv
      omega
  | inr k₁ =>
    cases x₂ with
    | inl u₂ =>
      cases u₂
      simp only [RawStar.vertex_inr, RawStar.vertex_inl, val_leaves_p1PureStars,
        val_center_p1PureStars] at hv
      omega
    | inr k₂ =>
      simp only [RawStar.vertex_inr, val_leaves_p1PureStars] at hv
      have ha : a₁.val = a₂.val := by omega
      have hk : k₁.val = k₂.val := by omega
      exact Prod.ext (Fin.ext ha) (congrArg Sum.inr (Fin.ext hk))

/-- Every vertex `v : Fin g` with `v.val < 6 * A` lies in `p1PureStars A hA`. -/
theorem mem_p1PureStars_of_lt {g A : ℕ} (hA : 6 * A ≤ g) {v : Fin g} (hv : v.val < 6 * A) :
    ∃ p : Fin A × (Unit ⊕ Fin 5), (p1PureStars A hA p.1).vertex p.2 = v := by
  by_cases hc : v.val < A
  · refine ⟨(⟨v.val, hc⟩, .inl ()), ?_⟩
    ext
    simp
  · let t := 6 * A - 1 - v.val
    have ht : t < 5 * A := by omega
    refine ⟨(⟨t / 5, by omega⟩, .inr ⟨t % 5, by omega⟩), ?_⟩
    ext
    simp only [RawStar.vertex_inr, val_leaves_p1PureStars]
    omega

/-- Forward differences of `p1PureStars A hA` are injective. -/
theorem injective_diff_p1PureStars {g A : ℕ} (hA : 6 * A ≤ g) :
    Function.Injective (fun p : Fin A × Fin 5 ↦
      ((p1PureStars A hA p.1).leaves p.2).val - ((p1PureStars A hA p.1).center).val) := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  simp only [val_leaves_p1PureStars, val_center_p1PureStars] at h
  have ha : a₁.val = a₂.val := by omega
  have hk : k₁.val = k₂.val := by omega
  exact Prod.ext (Fin.ext ha) (Fin.ext hk)

/-- Forward differences of `p1PureStars A hA` cover precisely `{d ∈ [1, 6 * A] | d % 6 ≠ 0}`. -/
theorem mem_diff_p1PureStars_iff {g A : ℕ} (hA : 6 * A ≤ g) (d : ℕ) :
    (∃ p : Fin A × Fin 5,
      ((p1PureStars A hA p.1).leaves p.2).val - ((p1PureStars A hA p.1).center).val = d) ↔
      (1 ≤ d ∧ d ≤ 6 * A ∧ d % 6 ≠ 0) := by
  constructor
  · rintro ⟨⟨a, k⟩, rfl⟩
    simp only [val_leaves_p1PureStars, val_center_p1PureStars]
    omega
  · rintro ⟨hd1, hd2, hmod⟩
    let a := (6 * A - d) / 6
    let k := (6 * A - 1 - 6 * a) - d
    refine ⟨(⟨a, by omega⟩, ⟨k, by omega⟩), ?_⟩
    simp only [val_leaves_p1PureStars, val_center_p1PureStars]
    omega

end P1Block

/-! ### `P₃` greedy prime-star builder on a `6 * nPrime`-element remainder `Finset (Fin g)` -/

section GreedyP3

/-- Given a subset `R : Finset (Fin g)` of cardinality `6 * nPrime`, `greedyPrimeStars` builds
`nPrime` stars by taking the `b`-th smallest element of `R` as the center and the `5` next
available largest elements of `R` as the leaves (`main.tex`, Section 3). -/
def greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g)) (hcard : R.card = 6 * nPrime)
    (b : Fin nPrime) : RawStar (Fin g) 5 where
  center := R.orderEmbOfFin hcard ⟨b.val, by omega⟩
  leaves k := R.orderEmbOfFin hcard ⟨6 * nPrime - 1 - (5 * b.val + k.val), by omega⟩

@[simp]
theorem center_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) (b : Fin nPrime) :
    (greedyPrimeStars R hcard b).center = R.orderEmbOfFin hcard ⟨b.val, by omega⟩ := by
  rfl

@[simp]
theorem leaves_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) (b : Fin nPrime) (k : Fin 5) :
    (greedyPrimeStars R hcard b).leaves k =
      R.orderEmbOfFin hcard ⟨6 * nPrime - 1 - (5 * b.val + k.val), by omega⟩ := by
  rfl

/-- Every vertex of `greedyPrimeStars R hcard` belongs to `R`. -/
theorem vertex_mem_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) (b : Fin nPrime) (x : Unit ⊕ Fin 5) :
    (greedyPrimeStars R hcard b).vertex x ∈ R := by
  cases x with
  | inl _ =>
    rw [RawStar.vertex_inl, center_greedyPrimeStars]
    exact Finset.orderEmbOfFin_mem R hcard _
  | inr _ =>
    rw [RawStar.vertex_inr, leaves_greedyPrimeStars]
    exact Finset.orderEmbOfFin_mem R hcard _

/-- Every star in `greedyPrimeStars R hcard` has `center < leaves k`. -/
theorem center_lt_leaves_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) (b : Fin nPrime) (k : Fin 5) :
    (greedyPrimeStars R hcard b).center < (greedyPrimeStars R hcard b).leaves k := by
  rw [center_greedyPrimeStars, leaves_greedyPrimeStars]
  exact (R.orderEmbOfFin hcard).strictMono (by
    change b.val < 6 * nPrime - 1 - (5 * b.val + k.val)
    omega)

/-- The vertex map of `greedyPrimeStars R hcard` is injective. -/
theorem injective_vertex_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) :
    Function.Injective
      (fun p : Fin nPrime × (Unit ⊕ Fin 5) ↦ (greedyPrimeStars R hcard p.1).vertex p.2) := by
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
  dsimp only at h
  cases x₁ with
  | inl u₁ =>
    cases u₁
    cases x₂ with
    | inl u₂ =>
      cases u₂
      rw [RawStar.vertex_inl, RawStar.vertex_inl, center_greedyPrimeStars,
        center_greedyPrimeStars] at h
      have hidx := congrArg Fin.val ((R.orderEmbOfFin hcard).injective h)
      dsimp only at hidx
      exact Prod.ext (Fin.ext hidx) rfl
    | inr k₂ =>
      rw [RawStar.vertex_inl, RawStar.vertex_inr, center_greedyPrimeStars,
        leaves_greedyPrimeStars] at h
      have hidx := congrArg Fin.val ((R.orderEmbOfFin hcard).injective h)
      dsimp only at hidx
      omega
  | inr k₁ =>
    cases x₂ with
    | inl u₂ =>
      cases u₂
      rw [RawStar.vertex_inr, RawStar.vertex_inl, leaves_greedyPrimeStars,
        center_greedyPrimeStars] at h
      have hidx := congrArg Fin.val ((R.orderEmbOfFin hcard).injective h)
      dsimp only at hidx
      omega
    | inr k₂ =>
      rw [RawStar.vertex_inr, RawStar.vertex_inr, leaves_greedyPrimeStars,
        leaves_greedyPrimeStars] at h
      have hidx := congrArg Fin.val ((R.orderEmbOfFin hcard).injective h)
      dsimp only at hidx
      have hb : b₁.val = b₂.val := by omega
      have hk : k₁.val = k₂.val := by omega
      exact Prod.ext (Fin.ext hb) (congrArg Sum.inr (Fin.ext hk))

/-- Every vertex in `R` is hit by `greedyPrimeStars R hcard`. -/
theorem mem_greedyPrimeStars_of_mem {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) {v : Fin g} (hv : v ∈ R) :
    ∃ p : Fin nPrime × (Unit ⊕ Fin 5), (greedyPrimeStars R hcard p.1).vertex p.2 = v := by
  have hrange : v ∈ Set.range (R.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]
    exact hv
  obtain ⟨idx, rfl⟩ := hrange
  by_cases hb : idx.val < nPrime
  · refine ⟨(⟨idx.val, hb⟩, .inl ()), ?_⟩
    simp
  · let t := 6 * nPrime - 1 - idx.val
    have ht : t < 5 * nPrime := by
      have := idx.isLt
      omega
    refine ⟨(⟨t / 5, by omega⟩, .inr ⟨t % 5, by omega⟩), ?_⟩
    rw [RawStar.vertex_inr, leaves_greedyPrimeStars]
    congr 1
    ext
    dsimp only
    have := idx.isLt
    omega

/-- Forward differences of `greedyPrimeStars R hcard` are strictly decreasing in `5 * b + k`,
hence pairwise distinct! -/
theorem injective_diff_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) :
    Function.Injective (fun p : Fin nPrime × Fin 5 ↦
      ((greedyPrimeStars R hcard p.1).leaves p.2).val -
        ((greedyPrimeStars R hcard p.1).center).val) := by
  have hstrict : ∀ (b₁ b₂ : Fin nPrime) (k₁ k₂ : Fin 5),
      5 * b₁.val + k₁.val < 5 * b₂.val + k₂.val →
      ((greedyPrimeStars R hcard b₂).leaves k₂).val -
          ((greedyPrimeStars R hcard b₂).center).val <
        ((greedyPrimeStars R hcard b₁).leaves k₁).val -
          ((greedyPrimeStars R hcard b₁).center).val := by
    intro b₁ b₂ k₁ k₂ hlt
    have hb₁ := b₁.isLt
    have hb₂ := b₂.isLt
    have hk₁ := k₁.isLt
    have hk₂ := k₂.isLt
    have hc_le : ((greedyPrimeStars R hcard b₁).center).val ≤
        ((greedyPrimeStars R hcard b₂).center).val := by
      rw [center_greedyPrimeStars, center_greedyPrimeStars]
      exact (R.orderEmbOfFin hcard).monotone (by
        change b₁.val ≤ b₂.val
        omega)
    have hl_lt : ((greedyPrimeStars R hcard b₂).leaves k₂).val <
        ((greedyPrimeStars R hcard b₁).leaves k₁).val := by
      rw [leaves_greedyPrimeStars, leaves_greedyPrimeStars]
      exact (R.orderEmbOfFin hcard).strictMono (by
        change 6 * nPrime - 1 - (5 * b₂.val + k₂.val) < 6 * nPrime - 1 - (5 * b₁.val + k₁.val)
        omega)
    have hcl₂ : ((greedyPrimeStars R hcard b₂).center).val <
        ((greedyPrimeStars R hcard b₂).leaves k₂).val :=
      center_lt_leaves_greedyPrimeStars R hcard b₂ k₂
    omega
  rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ heq
  dsimp only at heq
  rcases lt_trichotomy (5 * b₁.val + k₁.val) (5 * b₂.val + k₂.val) with hlt | h | hgt
  · exact absurd heq (ne_of_gt (hstrict b₁ b₂ k₁ k₂ hlt))
  · have hb : b₁.val = b₂.val := by omega
    have hk : k₁.val = k₂.val := by omega
    exact Prod.ext (Fin.ext hb) (Fin.ext hk)
  · exact absurd heq (ne_of_lt (hstrict b₂ b₁ k₂ k₁ hgt))

/-- Upper and lower bounds on forward differences of `greedyPrimeStars R hcard` from elementwise
bounds `lo ≤ x.val ≤ hi` on `R`. -/
theorem diff_bounds_greedyPrimeStars {g nPrime : ℕ} (R : Finset (Fin g))
    (hcard : R.card = 6 * nPrime) {lo hi : ℕ}
    (hbounds : ∀ x ∈ R, lo ≤ x.val ∧ x.val ≤ hi) (b : Fin nPrime) (k : Fin 5) :
    1 ≤ ((greedyPrimeStars R hcard b).leaves k).val - ((greedyPrimeStars R hcard b).center).val ∧
      ((greedyPrimeStars R hcard b).leaves k).val - ((greedyPrimeStars R hcard b).center).val ≤
        hi - lo := by
  have hlt : ((greedyPrimeStars R hcard b).center).val <
      ((greedyPrimeStars R hcard b).leaves k).val :=
    center_lt_leaves_greedyPrimeStars R hcard b k
  have hc := hbounds _ (vertex_mem_greedyPrimeStars R hcard b (.inl ()))
  have hl := hbounds _ (vertex_mem_greedyPrimeStars R hcard b (.inr k))
  simp only [RawStar.vertex_inl, RawStar.vertex_inr] at hc hl
  omega

end GreedyP3

end Papers.arxiv_2312_09371
