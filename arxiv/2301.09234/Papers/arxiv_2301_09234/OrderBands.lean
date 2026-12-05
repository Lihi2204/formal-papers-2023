module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Order-Invariant Linear Order Dichotomies and Convex Window Partitions

This module proves the finite-combinatorial order-invariance and prefix-maximum window partition
lemmas used in the proof of Theorem `thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019, `main.tex`
Section 5.1: every two-dimensional first-order interpretation is polyregular).

## Main definitions

* `Papers.arxiv_2301_09234.RectOrderInvariant`, `TriOrderInvariant`: exact order-invariance on
  rectangles `Fin r × Fin s` and triangles `{ (i, j) | i < j }`.
* `Papers.arxiv_2301_09234.Spaced2`, `Rect2SpacedInv`, `Tri2SpacedInv`: 2-spaced order-invariance.
* `Papers.arxiv_2301_09234.windowPrefix`, `windowTotal`, `windowSlice`: prefix-maximum convex
  slices of an indexed family of finite sets in a linear order.

## Main results

* `Papers.arxiv_2301_09234.rect_order_dichotomy`, `tri_order_dichotomy`: every injective
  order-invariant linear order on a rectangle (`3 ≤ r, 3 ≤ s`) or triangle (`5 ≤ r`) is strictly
  primary-coordinate ordered.
* `Papers.arxiv_2301_09234.rect_2spaced_order_dichotomy`, `tri_2spaced_order_dichotomy`:
  2-spaced order-invariant dichotomies with constant-gap primary-coordinate ordering.
* `Papers.arxiv_2301_09234.windowSlice_partition`: convex ordering and bounded-key localization
  (`t ≤ s < t + D`) for `D`-separated families.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Helper for 4-tuples -/

/-- Four-element tuple `Fin 4 → α`. -/
@[expose] def tuple4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-! ## Exact rectangle and triangle order dichotomies -/

/-- Exact order-invariance of a map `f : Fin r × Fin s → α` into a linear order. -/
def RectOrderInvariant {r s : ℕ} {α : Type*} [LinearOrder α] (f : Fin r × Fin s → α) : Prop :=
  ∀ (i₁ i₂ i₁' i₂' : Fin r) (j₁ j₂ j₁' j₂' : Fin s),
    (i₁ < i₂ ↔ i₁' < i₂') → (i₁ = i₂ ↔ i₁' = i₂') →
    (j₁ < j₂ ↔ j₁' < j₂') → (j₁ = j₂ ↔ j₁' = j₂') →
    (f (i₁, j₁) < f (i₂, j₂) ↔ f (i₁', j₁') < f (i₂', j₂'))

private theorem fin_lt_iff_of_val {n m : ℕ} {a b : Fin n} {c d : Fin m}
    (h : a.1 < b.1 ↔ c.1 < d.1) : a < b ↔ c < d :=
  h

private theorem fin_eq_iff_of_val {n m : ℕ} {a b : Fin n} {c d : Fin m}
    (h : a.1 = b.1 ↔ c.1 = d.1) : a = b ↔ c = d := by
  rw [Fin.ext_iff, Fin.ext_iff]; exact h

/-- **Rectangle Order Dichotomy**: any injective order-invariant map `Fin r × Fin s → α`
(`3 ≤ r, 3 ≤ s`) is strictly ordered by a single primary coordinate (row or column, ascending or
descending). -/
theorem rect_order_dichotomy {r s : ℕ} {α : Type*} [LinearOrder α]
    (hr : 3 ≤ r) (hs : 3 ≤ s) (f : Fin r × Fin s → α)
    (hinj : Function.Injective f) (hinv : RectOrderInvariant f) :
    (∀ i₁ i₂ j₁ j₂, i₁ < i₂ → f (i₁, j₁) < f (i₂, j₂)) ∨
    (∀ i₁ i₂ j₁ j₂, i₁ < i₂ → f (i₂, j₂) < f (i₁, j₁)) ∨
    (∀ i₁ i₂ j₁ j₂, j₁ < j₂ → f (i₁, j₁) < f (i₂, j₂)) ∨
    (∀ i₁ i₂ j₁ j₂, j₁ < j₂ → f (i₂, j₂) < f (i₁, j₁)) := by
  let r0 : Fin r := ⟨0, by omega⟩
  let r1 : Fin r := ⟨1, by omega⟩
  let r2 : Fin r := ⟨2, by omega⟩
  let s0 : Fin s := ⟨0, by omega⟩
  let s1 : Fin s := ⟨1, by omega⟩
  let s2 : Fin s := ⟨2, by omega⟩
  have hD1_ne : f (r0, s0) ≠ f (r1, s1) := fun h => by
    have := Prod.mk.inj (hinj h); exact absurd (congrArg Fin.val this.1) (by simp [r0, r1])
  have hD2_ne : f (r0, s1) ≠ f (r1, s0) := fun h => by
    have := Prod.mk.inj (hinj h); exact absurd (congrArg Fin.val this.1) (by simp [r0, r1])
  rcases lt_or_gt_of_ne hD1_ne with hD1 | hD1 <;> rcases lt_or_gt_of_ne hD2_ne with hD2 | hD2
  · left
    have hR : f (r0, s0) < f (r2, s0) :=
      lt_trans hD1 ((hinv r0 r1 r1 r2 s1 s0 s1 s0
        (fin_lt_iff_of_val (by simp [r0, r1, r2])) (fin_eq_iff_of_val (by simp [r0, r1, r2]))
        (fin_lt_iff_of_val (by simp [s0, s1])) (fin_eq_iff_of_val (by simp [s0, s1]))).1 hD2)
    intro i₁ i₂ j₁ j₂ hi
    rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact (hinv r0 r1 i₁ i₂ s0 s1 j₁ j₂
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD1
    · exact (hinv r0 r2 i₁ i₂ s0 s0 j₁ j₁
        (fin_lt_iff_of_val (by simp [r0, r2]; omega))
        (fin_eq_iff_of_val (by simp [r0, r2]; omega))
        (by simp) (by simp)).1 hR
    · exact (hinv r0 r1 i₁ i₂ s1 s0 j₁ j₂
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD2
  · right; right; left
    have hC : f (r0, s0) < f (r0, s2) :=
      lt_trans hD1 ((hinv r1 r0 r1 r0 s0 s1 s1 s2
        (fin_lt_iff_of_val (by simp [r0, r1])) (fin_eq_iff_of_val (by simp [r0, r1]))
        (fin_lt_iff_of_val (by simp [s0, s1, s2]))
        (fin_eq_iff_of_val (by simp [s0, s1, s2]))).1 hD2)
    intro i₁ i₂ j₁ j₂ hj
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact (hinv r0 r1 i₁ i₂ s0 s1 j₁ j₂
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD1
    · exact (hinv r0 r0 i₁ i₁ s0 s2 j₁ j₂
        (by simp) (by simp)
        (fin_lt_iff_of_val (by simp [s0, s2]; omega))
        (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1 hC
    · exact (hinv r1 r0 i₁ i₂ s0 s1 j₁ j₂
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD2
  · right; right; right
    have hC : f (r0, s2) < f (r0, s0) :=
      lt_trans ((hinv r0 r1 r0 r1 s1 s0 s2 s1
        (fin_lt_iff_of_val (by simp [r0, r1])) (fin_eq_iff_of_val (by simp [r0, r1]))
        (fin_lt_iff_of_val (by simp [s0, s1, s2]))
        (fin_eq_iff_of_val (by simp [s0, s1, s2]))).1 hD2) hD1
    intro i₁ i₂ j₁ j₂ hj
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact (hinv r1 r0 i₂ i₁ s1 s0 j₂ j₁
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD1
    · exact (hinv r0 r0 i₁ i₁ s2 s0 j₂ j₁
        (by simp) (by simp)
        (fin_lt_iff_of_val (by simp [s0, s2]; omega))
        (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1 hC
    · exact (hinv r0 r1 i₂ i₁ s1 s0 j₂ j₁
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD2
  · right; left
    have hR : f (r2, s0) < f (r0, s0) :=
      lt_trans ((hinv r1 r0 r2 r1 s0 s1 s0 s1
        (fin_lt_iff_of_val (by simp [r0, r1, r2])) (fin_eq_iff_of_val (by simp [r0, r1, r2]))
        (fin_lt_iff_of_val (by simp [s0, s1])) (fin_eq_iff_of_val (by simp [s0, s1]))).1 hD2) hD1
    intro i₁ i₂ j₁ j₂ hi
    rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact (hinv r1 r0 i₂ i₁ s1 s0 j₂ j₁
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD1
    · exact (hinv r2 r0 i₂ i₁ s0 s0 j₁ j₁
        (fin_lt_iff_of_val (by simp [r0, r2]; omega))
        (fin_eq_iff_of_val (by simp [r0, r2]; omega))
        (by simp) (by simp)).1 hR
    · exact (hinv r1 r0 i₂ i₁ s0 s1 j₂ j₁
        (fin_lt_iff_of_val (by simp [r0, r1]; omega))
        (fin_eq_iff_of_val (by simp [r0, r1]; omega))
        (fin_lt_iff_of_val (by simp [s0, s1]; omega))
        (fin_eq_iff_of_val (by simp [s0, s1]; omega))).1 hD2

/-- Same order type of two 4-tuples of indices in `Fin r`. -/
@[expose] def SameOrderType4 {r : ℕ} (p q p' q' : Fin r × Fin r) : Prop :=
  let a : Fin 4 → Fin r := tuple4 p.1 p.2 q.1 q.2
  let b : Fin 4 → Fin r := tuple4 p'.1 p'.2 q'.1 q'.2
  ∀ u v : Fin 4, (a u < a v ↔ b u < b v) ∧ (a u = a v ↔ b u = b v)

private theorem sameOrderType4_of_val {r : ℕ} {p q p' q' : Fin r × Fin r}
    (h : ∀ u v : Fin 4,
      ((tuple4 p.1 p.2 q.1 q.2 u).1 < (tuple4 p.1 p.2 q.1 q.2 v).1 ↔
        (tuple4 p'.1 p'.2 q'.1 q'.2 u).1 < (tuple4 p'.1 p'.2 q'.1 q'.2 v).1) ∧
      ((tuple4 p.1 p.2 q.1 q.2 u).1 = (tuple4 p.1 p.2 q.1 q.2 v).1 ↔
        (tuple4 p'.1 p'.2 q'.1 q'.2 u).1 = (tuple4 p'.1 p'.2 q'.1 q'.2 v).1)) :
    SameOrderType4 p q p' q' := fun u v =>
  ⟨(h u v).1, fin_eq_iff_of_val (h u v).2⟩

/-- Exact order-invariance on the upper triangle `{ p : Fin r × Fin r // p.1 < p.2 }`. -/
def TriOrderInvariant {r : ℕ} {α : Type*} [LinearOrder α]
    (f : { p : Fin r × Fin r // p.1 < p.2 } → α) : Prop :=
  ∀ p q p' q', SameOrderType4 p.1 q.1 p'.1 q'.1 → (f p < f q ↔ f p' < f q')

private theorem tri_order_asc_case {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 5 ≤ r) (f : { p : Fin r × Fin r // p.1 < p.2 } → α)
    (hinj : Function.Injective f) (hinv : TriOrderInvariant f)
    (hE : f ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩ <
      f ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩) :
    (∀ p q, p.1.1 < q.1.1 → f p < f q) ∨ (∀ p q, p.1.2 < q.1.2 → f p < f q) := by
  let x0 : Fin r := ⟨0, by omega⟩
  let x1 : Fin r := ⟨1, by omega⟩
  let x2 : Fin r := ⟨2, by omega⟩
  let x3 : Fin r := ⟨3, by omega⟩
  let x4 : Fin r := ⟨4, by omega⟩
  let mk : ∀ (a b : Fin r), a < b → { p : Fin r × Fin r // p.1 < p.2 } :=
    fun a b h => ⟨(a, b), h⟩
  have hE' : f (mk x0 x2 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x1 x3 (Fin.mk_lt_mk.2 (by omega))) := hE
  have hE2 : f (mk x1 x3 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x2 x4 (Fin.mk_lt_mk.2 (by omega))) :=
    (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
      fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3, x4])).1 hE'
  have hC : f (mk x0 x2 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x2 x4 (Fin.mk_lt_mk.2 (by omega))) := lt_trans hE' hE2
  have hC01 : f (mk x0 x1 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x1 x2 (Fin.mk_lt_mk.2 (by omega))) :=
    (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
      fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x4])).1 hC
  have hC12 : f (mk x1 x2 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x2 x3 (Fin.mk_lt_mk.2 (by omega))) :=
    (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
      fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3, x4])).1 hC
  have hD : f (mk x0 x1 (Fin.mk_lt_mk.2 (by omega))) <
      f (mk x2 x3 (Fin.mk_lt_mk.2 (by omega))) := lt_trans hC01 hC12
  have hF_ne : f (mk x0 x3 (Fin.mk_lt_mk.2 (by omega))) ≠
      f (mk x1 x2 (Fin.mk_lt_mk.2 (by omega))) := fun h => by
    have := congrArg (fun z => z.1.1.1) (hinj h); simp [mk, x0, x1] at this
  rcases lt_or_gt_of_ne hF_ne with hF | hF
  · left
    have hB : f (mk x0 x3 (Fin.mk_lt_mk.2 (by omega))) <
        f (mk x2 x3 (Fin.mk_lt_mk.2 (by omega))) := lt_trans hF hC12
    intro p q hpq
    rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
    dsimp only at hpq
    have h1v : i₁.1 < j₁.1 := hij₁
    have h2v : i₂.1 < j₂.1 := hij₂
    have h12 : i₁.1 < i₂.1 := hpq
    rcases lt_trichotomy j₁ i₂ with h1 | rfl | h1
    · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hD
    · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2] <;> omega)).1 hC01
    · rcases lt_trichotomy j₁ j₂ with h2 | rfl | h2
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hE'
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x2, x3] <;> omega)).1 hB
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hF
  · right
    have hA : f (mk x0 x1 (Fin.mk_lt_mk.2 (by omega))) <
        f (mk x0 x3 (Fin.mk_lt_mk.2 (by omega))) := lt_trans hC01 hF
    intro p q hpq
    rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
    dsimp only at hpq
    have h1v : i₁.1 < j₁.1 := hij₁
    have h2v : i₂.1 < j₂.1 := hij₂
    have h12 : j₁.1 < j₂.1 := hpq
    rcases lt_trichotomy i₁ i₂ with h1 | rfl | h1
    · rcases lt_trichotomy j₁ i₂ with h2 | rfl | h2
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hD
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2] <;> omega)).1 hC01
      · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hE'
    · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x3] <;> omega)).1 hA
    · exact (hinv _ _ _ _ (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, mk, x0, x1, x2, x3] <;> omega)).1 hF

/-- **Triangle Order Dichotomy**: any injective order-invariant map on `{ (i, j) | i < j }`
(`5 ≤ r`) is strictly ordered by either `i` or `j`, ascending or descending. -/
theorem tri_order_dichotomy {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 5 ≤ r) (f : { p : Fin r × Fin r // p.1 < p.2 } → α)
    (hinj : Function.Injective f) (hinv : TriOrderInvariant f) :
    (∀ p q, p.1.1 < q.1.1 → f p < f q) ∨
    (∀ p q, p.1.1 < q.1.1 → f q < f p) ∨
    (∀ p q, p.1.2 < q.1.2 → f p < f q) ∨
    (∀ p q, p.1.2 < q.1.2 → f q < f p) := by
  have hE_ne : f ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩ ≠
      f ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩ := fun h => by
    have := congrArg (fun z => z.1.1.1) (hinj h); simp at this
  rcases lt_or_gt_of_ne hE_ne with hE | hE
  · rcases tri_order_asc_case hr f hinj hinv hE with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  · let fDual : { p : Fin r × Fin r // p.1 < p.2 } → OrderDual α :=
      fun p => OrderDual.toDual (f p)
    have hinvDual : TriOrderInvariant fDual := fun p q p' q' h => by
      change f q < f p ↔ f q' < f p'
      exact hinv q p q' p' (fun u v => by
        let σ : Fin 4 → Fin 4 := fun
          | 0 => 2
          | 1 => 3
          | 2 => 0
          | 3 => 1
        have := h (σ u) (σ v)
        fin_cases u <;> fin_cases v <;> simp only [σ, tuple4] at this ⊢ <;> exact this)
    rcases tri_order_asc_case hr fDual (fun _ _ h => hinj h) hinvDual hE with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2))

/-! ## 2-spaced order-invariant dichotomies -/

/-- Two indices `a, b : ℕ` are 2-spaced if they are equal or at distance `≥ 2`. -/
@[expose] def Spaced2 (a b : ℕ) : Prop :=
  a = b ∨ a + 2 ≤ b ∨ b + 2 ≤ a

theorem spaced2_iff (a b : ℕ) : Spaced2 a b ↔ a = b ∨ a + 2 ≤ b ∨ b + 2 ≤ a := Iff.rfl

/-- 2-spaced order-invariance on a rectangle `Fin r × Fin s`. -/
@[expose] def Rect2SpacedInv {r s : ℕ} {α : Type*} [LinearOrder α] (f : Fin r × Fin s → α) : Prop :=
  ∀ (i₁ i₂ i₁' i₂' : Fin r) (j₁ j₂ j₁' j₂' : Fin s),
    Spaced2 i₁.1 i₂.1 → Spaced2 i₁'.1 i₂'.1 →
    Spaced2 j₁.1 j₂.1 → Spaced2 j₁'.1 j₂'.1 →
    (i₁ < i₂ ↔ i₁' < i₂') → (i₁ = i₂ ↔ i₁' = i₂') →
    (j₁ < j₂ ↔ j₁' < j₂') → (j₁ = j₂ ↔ j₁' = j₂') →
    (f (i₁, j₁) < f (i₂, j₂) ↔ f (i₁', j₁') < f (i₂', j₂'))

private theorem exists_spaced2_avoid2 {n : ℕ} (hn : 7 ≤ n) (a b : ℕ) :
    ∃ m : Fin n, (m.1 + 2 ≤ a ∨ a + 2 ≤ m.1) ∧ (m.1 + 2 ≤ b ∨ b + 2 ≤ m.1) := by
  by_contra h
  have hbad : ∀ m : Fin 7, ¬ ((m.1 + 2 ≤ a ∨ a + 2 ≤ m.1) ∧ (m.1 + 2 ≤ b ∨ b + 2 ≤ m.1)) :=
    fun m hm => h ⟨⟨m.1, by omega⟩, hm⟩
  have h0 := hbad 0; have h1 := hbad 1; have h2 := hbad 2; have h3 := hbad 3
  have h4 := hbad 4; have h5 := hbad 5; have h6 := hbad 6
  omega

/-- **2-Spaced Rectangle Dichotomy**: any injective 2-spaced order-invariant map on
`Fin r × Fin s` (`7 ≤ r, 7 ≤ s`) is strictly primary-coordinate ordered at gap `4` (even for
adjacent secondary coordinates). -/
theorem rect_2spaced_order_dichotomy {r s : ℕ} {α : Type*} [LinearOrder α]
    (hr : 7 ≤ r) (hs : 7 ≤ s) (f : Fin r × Fin s → α)
    (hinj : Function.Injective f) (hinv : Rect2SpacedInv f) :
    (∀ i₁ i₂ j₁ j₂, i₁.1 + 4 ≤ i₂.1 → f (i₁, j₁) < f (i₂, j₂)) ∨
    (∀ i₁ i₂ j₁ j₂, i₁.1 + 4 ≤ i₂.1 → f (i₂, j₂) < f (i₁, j₁)) ∨
    (∀ i₁ i₂ j₁ j₂, j₁.1 + 4 ≤ j₂.1 → f (i₁, j₁) < f (i₂, j₂)) ∨
    (∀ i₁ i₂ j₁ j₂, j₁.1 + 4 ≤ j₂.1 → f (i₂, j₂) < f (i₁, j₁)) := by
  let g : Fin 3 × Fin 3 → α := fun p => f (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩)
  have hginj : Function.Injective g := fun p q h => by
    have := Prod.mk.inj (hinj h)
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have h1 := congrArg Fin.val this.1; dsimp only at h1; omega
    · have h2 := congrArg Fin.val this.2; dsimp only at h2; omega
  have hginv : RectOrderInvariant g := fun i₁ i₂ i₁' i₂' j₁ j₂ j₁' j₂' hi1 hi2 hj1 hj2 => by
    have hi1v : i₁.1 < i₂.1 ↔ i₁'.1 < i₂'.1 := hi1
    have hi2v : i₁.1 = i₂.1 ↔ i₁'.1 = i₂'.1 := by rwa [Fin.ext_iff, Fin.ext_iff] at hi2
    have hj1v : j₁.1 < j₂.1 ↔ j₁'.1 < j₂'.1 := hj1
    have hj2v : j₁.1 = j₂.1 ↔ j₁'.1 = j₂'.1 := by rwa [Fin.ext_iff, Fin.ext_iff] at hj2
    exact hinv _ _ _ _ _ _ _ _
      (by unfold Spaced2; simp; omega) (by unfold Spaced2; simp; omega)
      (by unfold Spaced2; simp; omega) (by unfold Spaced2; simp; omega)
      (fin_lt_iff_of_val (by simp; omega)) (fin_eq_iff_of_val (by simp; omega))
      (fin_lt_iff_of_val (by simp; omega)) (fin_eq_iff_of_val (by simp; omega))
  let r0 : Fin r := ⟨0, by omega⟩
  let r2 : Fin r := ⟨2, by omega⟩
  let s0 : Fin s := ⟨0, by omega⟩
  let s2 : Fin s := ⟨2, by omega⟩
  rcases rect_order_dichotomy (le_refl 3) (le_refl 3) g hginj hginv with
    h1 | h2 | h3 | h4
  · left
    intro i₁ i₂ j₁ j₂ hi
    obtain ⟨jm, hjm1, hjm2⟩ := exists_spaced2_avoid2 hs j₁.1 j₂.1
    let im : Fin r := ⟨i₁.1 + 2, by omega⟩
    have step1 : f (i₁, j₁) < f (im, jm) := by
      rcases hjm1 with hlt | hgt
      · exact (hinv r0 r2 i₁ im s2 s0 j₁ jm
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl (by simp [im])))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr hlt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]))
          (fin_eq_iff_of_val (by simp [r0, r2, im]))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h1 0 1 1 0 (by decide))
      · exact (hinv r0 r2 i₁ im s0 s2 j₁ jm
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl (by simp [im])))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl hgt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]))
          (fin_eq_iff_of_val (by simp [r0, r2, im]))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h1 0 1 0 1 (by decide))
    have step2 : f (im, jm) < f (i₂, j₂) := by
      rcases hjm2 with hlt | hgt
      · exact (hinv r0 r2 im i₂ s0 s2 jm j₂
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl (by simp [im]; omega)))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl hlt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h1 0 1 0 1 (by decide))
      · exact (hinv r0 r2 im i₂ s2 s0 jm j₂
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl (by simp [im]; omega)))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr hgt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h1 0 1 1 0 (by decide))
    exact lt_trans step1 step2
  · right; left
    intro i₁ i₂ j₁ j₂ hi
    obtain ⟨jm, hjm1, hjm2⟩ := exists_spaced2_avoid2 hs j₁.1 j₂.1
    let im : Fin r := ⟨i₁.1 + 2, by omega⟩
    have step1 : f (i₂, j₂) < f (im, jm) := by
      rcases hjm2 with hlt | hgt
      · exact (hinv r2 r0 i₂ im s2 s0 j₂ jm
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr (by simp [im]; omega)))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr hlt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h2 0 1 0 1 (by decide))
      · exact (hinv r2 r0 i₂ im s0 s2 j₂ jm
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr (by simp [im]; omega)))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl hgt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2, im]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h2 0 1 1 0 (by decide))
    have step2 : f (im, jm) < f (i₁, j₁) := by
      rcases hjm1 with hlt | hgt
      · exact (hinv r2 r0 im i₁ s0 s2 jm j₁
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr (by simp [im])))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl hlt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]))
          (fin_eq_iff_of_val (by simp [r0, r2, im]))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h2 0 1 1 0 (by decide))
      · exact (hinv r2 r0 im i₁ s2 s0 jm j₁
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr (by simp [im])))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr hgt))
          (fin_lt_iff_of_val (by simp [r0, r2, im]))
          (fin_eq_iff_of_val (by simp [r0, r2, im]))
          (fin_lt_iff_of_val (by simp [s0, s2]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2]; omega))).1
          (h2 0 1 0 1 (by decide))
    exact lt_trans step1 step2
  · right; right; left
    intro i₁ i₂ j₁ j₂ hj
    obtain ⟨im, him1, him2⟩ := exists_spaced2_avoid2 hr i₁.1 i₂.1
    let jm : Fin s := ⟨j₁.1 + 2, by omega⟩
    have step1 : f (i₁, j₁) < f (im, jm) := by
      rcases him1 with hlt | hgt
      · exact (hinv r2 r0 i₁ im s0 s2 j₁ jm
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr hlt))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl (by simp [jm])))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]))).1
          (h3 1 0 0 1 (by decide))
      · exact (hinv r0 r2 i₁ im s0 s2 j₁ jm
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl hgt))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl (by simp [jm])))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]))).1
          (h3 0 1 0 1 (by decide))
    have step2 : f (im, jm) < f (i₂, j₂) := by
      rcases him2 with hlt | hgt
      · exact (hinv r0 r2 im i₂ s0 s2 jm j₂
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl hlt))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl (by simp [jm]; omega)))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]; omega))).1
          (h3 0 1 0 1 (by decide))
      · exact (hinv r2 r0 im i₂ s0 s2 jm j₂
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr hgt))
          (Or.inr (Or.inl (by simp [s0, s2]))) (Or.inr (Or.inl (by simp [jm]; omega)))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]; omega))).1
          (h3 1 0 0 1 (by decide))
    exact lt_trans step1 step2
  · right; right; right
    intro i₁ i₂ j₁ j₂ hj
    obtain ⟨im, him1, him2⟩ := exists_spaced2_avoid2 hr i₁.1 i₂.1
    let jm : Fin s := ⟨j₁.1 + 2, by omega⟩
    have step1 : f (i₂, j₂) < f (im, jm) := by
      rcases him2 with hlt | hgt
      · exact (hinv r2 r0 i₂ im s2 s0 j₂ jm
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr hlt))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr (by simp [jm]; omega)))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]; omega))).1
          (h4 0 1 0 1 (by decide))
      · exact (hinv r0 r2 i₂ im s2 s0 j₂ jm
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl hgt))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr (by simp [jm]; omega)))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]; omega))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]; omega))).1
          (h4 1 0 0 1 (by decide))
    have step2 : f (im, jm) < f (i₁, j₁) := by
      rcases him1 with hlt | hgt
      · exact (hinv r0 r2 im i₁ s2 s0 jm j₁
          (Or.inr (Or.inl (by simp [r0, r2]))) (Or.inr (Or.inl hlt))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr (by simp [jm])))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]))).1
          (h4 1 0 0 1 (by decide))
      · exact (hinv r2 r0 im i₁ s2 s0 jm j₁
          (Or.inr (Or.inr (by simp [r0, r2]))) (Or.inr (Or.inr hgt))
          (Or.inr (Or.inr (by simp [s0, s2]))) (Or.inr (Or.inr (by simp [jm])))
          (fin_lt_iff_of_val (by simp [r0, r2]; omega))
          (fin_eq_iff_of_val (by simp [r0, r2]; omega))
          (fin_lt_iff_of_val (by simp [s0, s2, jm]))
          (fin_eq_iff_of_val (by simp [s0, s2, jm]))).1
          (h4 0 1 0 1 (by decide))
    exact lt_trans step1 step2

/-- All pairs of indices among a 4-tuple are 2-spaced. -/
@[expose] def PairwiseSpaced2 {r : ℕ} (p q : Fin r × Fin r) : Prop :=
  let a : Fin 4 → Fin r := tuple4 p.1 p.2 q.1 q.2
  ∀ u v : Fin 4, Spaced2 (a u).1 (a v).1

/-- 2-spaced order-invariance on `{ p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 }`. -/
@[expose] def Tri2SpacedInv {r : ℕ} {α : Type*} [LinearOrder α]
    (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α) : Prop :=
  ∀ p q p' q', PairwiseSpaced2 p.1 q.1 → PairwiseSpaced2 p'.1 q'.1 →
    SameOrderType4 p.1 q.1 p'.1 q'.1 → (f p < f q ↔ f p' < f q')

private def tri2Emb {r : ℕ} (hr : 14 ≤ r) (x : { x : Fin 5 × Fin 5 // x.1 < x.2 }) :
    { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } :=
  ⟨(⟨2 * x.1.1.1, by omega⟩, ⟨2 * x.1.2.1, by omega⟩),
    by have : x.1.1.1 < x.1.2.1 := x.2; dsimp only; omega⟩

private theorem tri_2spaced_emb_sp {r : ℕ} (hr : 14 ≤ r)
    (p q : { x : Fin 5 × Fin 5 // x.1 < x.2 }) :
    PairwiseSpaced2 (tri2Emb hr p).1 (tri2Emb hr q).1 := by
  intro u v
  have h2 : ∀ a b : ℕ, Spaced2 (2 * a) (2 * b) := fun a b => by unfold Spaced2; omega
  fin_cases u <;> fin_cases v <;> exact h2 _ _

private theorem tri_2spaced_of_g_first {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 14 ≤ r) (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α)
    (hinv : Tri2SpacedInv f)
    (hg : ∀ p q : { x : Fin 5 × Fin 5 // x.1 < x.2 }, p.1.1 < q.1.1 →
      f (tri2Emb hr p) < f (tri2Emb hr q))
    (p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 })
    (hsp : PairwiseSpaced2 p.1 q.1) (hpq : p.1.1.1 + 2 ≤ q.1.1.1) :
    f p < f q := by
  rcases p with ⟨⟨i₁, j₁⟩, hp⟩; rcases q with ⟨⟨i₂, j₂⟩, hq⟩
  dsimp only at hsp hpq
  have hpv : i₁.1 + 2 ≤ j₁.1 := hp
  have hqv : i₂.1 + 2 ≤ j₂.1 := hq
  rcases lt_trichotomy j₁ i₂ with h1 | rfl | h1
  · have h1v : j₁.1 < i₂.1 := h1
    exact (hinv (tri2Emb hr ⟨(0, 1), by decide⟩) (tri2Emb hr ⟨(2, 3), by decide⟩) _ _
      (tri_2spaced_emb_sp hr _ _) hsp
      (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
      (hg ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩ (by decide))
  · exact (hinv (tri2Emb hr ⟨(0, 1), by decide⟩) (tri2Emb hr ⟨(1, 2), by decide⟩) _ _
      (tri_2spaced_emb_sp hr _ _) hsp
      (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
      (hg ⟨(0, 1), by decide⟩ ⟨(1, 2), by decide⟩ (by decide))
  · have h1v : i₂.1 < j₁.1 := h1
    rcases lt_trichotomy j₁ j₂ with h2 | rfl | h2
    · have h2v : j₁.1 < j₂.1 := h2
      exact (hinv (tri2Emb hr ⟨(0, 2), by decide⟩) (tri2Emb hr ⟨(1, 3), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 2), by decide⟩ ⟨(1, 3), by decide⟩ (by decide))
    · exact (hinv (tri2Emb hr ⟨(0, 2), by decide⟩) (tri2Emb hr ⟨(1, 2), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 2), by decide⟩ ⟨(1, 2), by decide⟩ (by decide))
    · have h2v : j₂.1 < j₁.1 := h2
      exact (hinv (tri2Emb hr ⟨(0, 3), by decide⟩) (tri2Emb hr ⟨(1, 2), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ (by decide))

private theorem tri_2spaced_of_g_second {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 14 ≤ r) (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α)
    (hinv : Tri2SpacedInv f)
    (hg : ∀ p q : { x : Fin 5 × Fin 5 // x.1 < x.2 }, p.1.2 < q.1.2 →
      f (tri2Emb hr p) < f (tri2Emb hr q))
    (p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 })
    (hsp : PairwiseSpaced2 p.1 q.1) (hpq : p.1.2.1 + 2 ≤ q.1.2.1) :
    f p < f q := by
  rcases p with ⟨⟨i₁, j₁⟩, hp⟩; rcases q with ⟨⟨i₂, j₂⟩, hq⟩
  dsimp only at hsp hpq
  have hpv : i₁.1 + 2 ≤ j₁.1 := hp
  have hqv : i₂.1 + 2 ≤ j₂.1 := hq
  rcases lt_trichotomy i₁ i₂ with h1 | rfl | h1
  · have h1v : i₁.1 < i₂.1 := h1
    rcases lt_trichotomy j₁ i₂ with h2 | rfl | h2
    · have h2v : j₁.1 < i₂.1 := h2
      exact (hinv (tri2Emb hr ⟨(0, 1), by decide⟩) (tri2Emb hr ⟨(2, 3), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩ (by decide))
    · exact (hinv (tri2Emb hr ⟨(0, 1), by decide⟩) (tri2Emb hr ⟨(1, 2), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 1), by decide⟩ ⟨(1, 2), by decide⟩ (by decide))
    · have h2v : i₂.1 < j₁.1 := h2
      exact (hinv (tri2Emb hr ⟨(0, 2), by decide⟩) (tri2Emb hr ⟨(1, 3), by decide⟩) _ _
        (tri_2spaced_emb_sp hr _ _) hsp
        (sameOrderType4_of_val fun u v => by
          fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
        (hg ⟨(0, 2), by decide⟩ ⟨(1, 3), by decide⟩ (by decide))
  · exact (hinv (tri2Emb hr ⟨(0, 1), by decide⟩) (tri2Emb hr ⟨(0, 2), by decide⟩) _ _
      (tri_2spaced_emb_sp hr _ _) hsp
      (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
      (hg ⟨(0, 1), by decide⟩ ⟨(0, 2), by decide⟩ (by decide))
  · have h1v : i₂.1 < i₁.1 := h1
    exact (hinv (tri2Emb hr ⟨(1, 2), by decide⟩) (tri2Emb hr ⟨(0, 3), by decide⟩) _ _
      (tri_2spaced_emb_sp hr _ _) hsp
      (sameOrderType4_of_val fun u v => by
        fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] <;> omega)).1
      (hg ⟨(1, 2), by decide⟩ ⟨(0, 3), by decide⟩ (by decide))

private theorem tri_2spaced_lift_first {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 14 ≤ r) (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α)
    (hstep : ∀ p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 },
      PairwiseSpaced2 p.1 q.1 → p.1.1.1 + 2 ≤ q.1.1.1 → f p < f q)
    (p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 })
    (hp2 : p.1.2.1 + 4 ≤ r) (hq2 : q.1.2.1 + 4 ≤ r) (hpq : p.1.1.1 + 8 ≤ q.1.1.1) :
    f p < f q := by
  have hmid : ∃ im : ℕ, p.1.1.1 + 2 ≤ im ∧ im + 2 ≤ q.1.1.1 ∧
      (im + 2 ≤ p.1.2.1 ∨ p.1.2.1 + 2 ≤ im) := by
    by_cases h1 : p.1.1.1 + 4 ≤ p.1.2.1 ∨ p.1.2.1 + 2 ≤ p.1.1.1 + 2
    · exact ⟨p.1.1.1 + 2, le_refl _, by omega, h1⟩
    · exact ⟨p.1.1.1 + 5, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨im, him1, him2, him_j1⟩ := hmid
  have hpv : p.1.1.1 + 2 ≤ p.1.2.1 := p.2
  have hqv : q.1.1.1 + 2 ≤ q.1.2.1 := q.2
  let pm : { x : Fin r × Fin r // x.1.1 + 2 ≤ x.2.1 } :=
    ⟨(⟨im, by omega⟩, ⟨r - 2, by omega⟩), by dsimp only; omega⟩
  have hsp1 : PairwiseSpaced2 p.1 pm.1 := fun u v => by
    fin_cases u <;> fin_cases v <;> unfold Spaced2 <;> simp [tuple4, pm] <;> omega
  have hsp2 : PairwiseSpaced2 pm.1 q.1 := fun u v => by
    fin_cases u <;> fin_cases v <;> unfold Spaced2 <;> simp [tuple4, pm] <;> omega
  exact lt_trans (hstep p pm hsp1 him1) (hstep pm q hsp2 him2)

private theorem tri_2spaced_lift_second {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 14 ≤ r) (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α)
    (hstep : ∀ p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 },
      PairwiseSpaced2 p.1 q.1 → p.1.2.1 + 2 ≤ q.1.2.1 → f p < f q)
    (p q : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 })
    (hp1 : 4 ≤ p.1.1.1) (hq1 : 4 ≤ q.1.1.1) (hpq : p.1.2.1 + 8 ≤ q.1.2.1) :
    f p < f q := by
  have hmid : ∃ jm : ℕ, p.1.2.1 + 2 ≤ jm ∧ jm + 2 ≤ q.1.2.1 ∧
      (jm + 2 ≤ q.1.1.1 ∨ q.1.1.1 + 2 ≤ jm) := by
    by_cases h1 : p.1.2.1 + 4 ≤ q.1.1.1 ∨ q.1.1.1 + 2 ≤ p.1.2.1 + 2
    · exact ⟨p.1.2.1 + 2, le_refl _, by omega, h1⟩
    · exact ⟨p.1.2.1 + 5, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨jm, hjm1, hjm2, hjm_i2⟩ := hmid
  have hpv : p.1.1.1 + 2 ≤ p.1.2.1 := p.2
  have hqv : q.1.1.1 + 2 ≤ q.1.2.1 := q.2
  have hq2lt : q.1.2.1 < r := q.1.2.2
  let pm : { x : Fin r × Fin r // x.1.1 + 2 ≤ x.2.1 } :=
    ⟨(⟨1, by omega⟩, ⟨jm, by omega⟩), by dsimp only; omega⟩
  have hsp1 : PairwiseSpaced2 p.1 pm.1 := fun u v => by
    fin_cases u <;> fin_cases v <;> unfold Spaced2 <;> simp [tuple4, pm] <;> omega
  have hsp2 : PairwiseSpaced2 pm.1 q.1 := fun u v => by
    fin_cases u <;> fin_cases v <;> unfold Spaced2 <;> simp [tuple4, pm] <;> omega
  exact lt_trans (hstep p pm hsp1 hjm1) (hstep pm q hsp2 hjm2)

private theorem tri2SpacedInv_dual {r : ℕ} {α : Type*} [LinearOrder α]
    {f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α} (hinv : Tri2SpacedInv f) :
    Tri2SpacedInv (fun p => OrderDual.toDual (f p)) := by
  intro p q p' q' hsp hsp' hord
  change f q < f p ↔ f q' < f p'
  let σ : Fin 4 → Fin 4 := fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  refine hinv q p q' p' ?_ ?_ ?_
  · intro u v
    have := hsp (σ u) (σ v)
    fin_cases u <;> fin_cases v <;> simp only [σ, tuple4] at this ⊢ <;> exact this
  · intro u v
    have := hsp' (σ u) (σ v)
    fin_cases u <;> fin_cases v <;> simp only [σ, tuple4] at this ⊢ <;> exact this
  · intro u v
    have := hord (σ u) (σ v)
    fin_cases u <;> fin_cases v <;> simp only [σ, tuple4] at this ⊢ <;> exact this

/-- **2-Spaced Triangle Dichotomy**: on `{ (i, j) | i + 2 ≤ j }` with `14 ≤ r`, restricting to
the buffered interior `4 ≤ i ∧ j + 4 ≤ r` gives primary-coordinate ordering at gap `8`. -/
theorem tri_2spaced_order_dichotomy {r : ℕ} {α : Type*} [LinearOrder α]
    (hr : 14 ≤ r) (f : { p : Fin r × Fin r // p.1.1 + 2 ≤ p.2.1 } → α)
    (hinj : Function.Injective f) (hinv : Tri2SpacedInv f) :
    (∀ p q, 4 ≤ p.1.1.1 → p.1.2.1 + 4 ≤ r → 4 ≤ q.1.1.1 → q.1.2.1 + 4 ≤ r →
      p.1.1.1 + 8 ≤ q.1.1.1 → f p < f q) ∨
    (∀ p q, 4 ≤ p.1.1.1 → p.1.2.1 + 4 ≤ r → 4 ≤ q.1.1.1 → q.1.2.1 + 4 ≤ r →
      p.1.1.1 + 8 ≤ q.1.1.1 → f q < f p) ∨
    (∀ p q, 4 ≤ p.1.1.1 → p.1.2.1 + 4 ≤ r → 4 ≤ q.1.1.1 → q.1.2.1 + 4 ≤ r →
      p.1.2.1 + 8 ≤ q.1.2.1 → f p < f q) ∨
    (∀ p q, 4 ≤ p.1.1.1 → p.1.2.1 + 4 ≤ r → 4 ≤ q.1.1.1 → q.1.2.1 + 4 ≤ r →
      p.1.2.1 + 8 ≤ q.1.2.1 → f q < f p) := by
  let g := f ∘ tri2Emb hr
  have hginj : Function.Injective g := fun p q h => by
    have := hinj h
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · have := congrArg (fun z => z.1.1.1) this; simp [tri2Emb] at this; omega
    · have := congrArg (fun z => z.1.2.1) this; simp [tri2Emb] at this; omega
  have hginv : TriOrderInvariant g := fun p q p' q' h => by
    refine hinv (tri2Emb hr p) (tri2Emb hr q) (tri2Emb hr p') (tri2Emb hr q')
      (tri_2spaced_emb_sp hr p q) (tri_2spaced_emb_sp hr p' q') ?_
    refine sameOrderType4_of_val fun u v => ?_
    have huv := h u v
    have h1 : (tuple4 p.1.1 p.1.2 q.1.1 q.1.2 u).1 < (tuple4 p.1.1 p.1.2 q.1.1 q.1.2 v).1 ↔
        (tuple4 p'.1.1 p'.1.2 q'.1.1 q'.1.2 u).1 < (tuple4 p'.1.1 p'.1.2 q'.1.1 q'.1.2 v).1 :=
      huv.1
    have h2 : (tuple4 p.1.1 p.1.2 q.1.1 q.1.2 u).1 = (tuple4 p.1.1 p.1.2 q.1.1 q.1.2 v).1 ↔
        (tuple4 p'.1.1 p'.1.2 q'.1.1 q'.1.2 u).1 = (tuple4 p'.1.1 p'.1.2 q'.1.1 q'.1.2 v).1 := by
      have := huv.2; rwa [Fin.ext_iff, Fin.ext_iff] at this
    fin_cases u <;> fin_cases v <;> simp [tuple4, tri2Emb] at h1 h2 ⊢ <;> omega
  rcases tri_order_dichotomy (le_refl 5) g hginj hginv with h1 | h2 | h3 | h4
  · left
    intro p q _ hp2 _ hq2 hpq
    exact tri_2spaced_lift_first hr f (tri_2spaced_of_g_first hr f hinv h1) p q hp2 hq2 hpq
  · right; left
    intro p q _ hp2 _ hq2 hpq
    exact tri_2spaced_lift_first hr (fun x => OrderDual.toDual (f x))
      (tri_2spaced_of_g_first hr (fun x => OrderDual.toDual (f x)) (tri2SpacedInv_dual hinv) h2)
      p q hp2 hq2 hpq
  · right; right; left
    intro p q hp1 _ hq1 _ hpq
    exact tri_2spaced_lift_second hr f (tri_2spaced_of_g_second hr f hinv h3) p q hp1 hq1 hpq
  · right; right; right
    intro p q hp1 _ hq1 _ hpq
    exact tri_2spaced_lift_second hr (fun x => OrderDual.toDual (f x))
      (tri_2spaced_of_g_second hr (fun x => OrderDual.toDual (f x)) (tri2SpacedInv_dual hinv) h4)
      p q hp1 hq1 hpq

/-! ## Prefix-maximum convex window partition -/

/-- Prefix union `⋃_{s ≤ t} W(s)` for an indexed family of finite sets in a linear order. -/
@[expose] def windowPrefix {m : ℕ} {α : Type*} [DecidableEq α] (W : Fin m → Finset α) (t : Fin m) :
    Finset α :=
  (Finset.univ.filter (· ≤ t)).biUnion W

theorem windowPrefix_eq {m : ℕ} {α : Type*} [DecidableEq α] (W : Fin m → Finset α) (t : Fin m) :
    windowPrefix W t = (Finset.univ.filter (· ≤ t)).biUnion W := rfl

/-- Total union `⋃_s W(s)`. -/
@[expose] def windowTotal {m : ℕ} {α : Type*} [DecidableEq α] (W : Fin m → Finset α) : Finset α :=
  Finset.univ.biUnion W

theorem windowTotal_eq {m : ℕ} {α : Type*} [DecidableEq α] (W : Fin m → Finset α) :
    windowTotal W = Finset.univ.biUnion W := rfl

/-- Convex slice `I(t)` between the prefix maximum up to `t - 1` (strict) and the prefix maximum
up to `t` (non-strict). -/
@[expose] noncomputable def windowSlice {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) (t : Fin m) : Finset α := by
  classical
  exact (windowTotal W).filter fun x =>
    (∀ y ∈ (Finset.univ.filter (· < t)).biUnion W, y < x) ∧
    (∃ y ∈ windowPrefix W t, x ≤ y)

theorem mem_windowSlice {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) (t : Fin m) (x : α) :
    x ∈ windowSlice W t ↔
      x ∈ windowTotal W ∧
      (∀ y ∈ (Finset.univ.filter (· < t)).biUnion W, y < x) ∧
      (∃ y ∈ windowPrefix W t, x ≤ y) := by
  classical
  simp [windowSlice]

/-- **Window Partition Lemma**: if `W : Fin m → Finset α` satisfies `s + D ≤ s' → W s < W s'`,
then the slices `windowSlice W t` partition `windowTotal W` in exact `<`-order, and every element
`x ∈ windowSlice W t` belongs only to `W s` with `t ≤ s < t + D`. -/
theorem windowSlice_partition {m D : ℕ} {α : Type*} [LinearOrder α] (W : Fin m → Finset α)
    (hsep : ∀ s s' : Fin m, s.1 + D ≤ s'.1 → ∀ x ∈ W s, ∀ y ∈ W s', x < y) :
    (∀ x ∈ windowTotal W, ∃! t : Fin m, x ∈ windowSlice W t) ∧
    (∀ t₁ t₂ : Fin m, t₁ < t₂ → ∀ x ∈ windowSlice W t₁, ∀ y ∈ windowSlice W t₂, x < y) ∧
    (∀ t s : Fin m, ∀ x ∈ windowSlice W t, x ∈ W s → t.1 ≤ s.1 ∧ s.1 < t.1 + D) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hex : ∃ t : Fin m, ∃ y ∈ windowPrefix W t, x ≤ y := by
      rcases Finset.mem_biUnion.1 hx with ⟨s, _, hxs⟩
      exact ⟨s, x,
        Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩, hxs⟩,
        le_refl _⟩
    let S : Finset (Fin m) := Finset.univ.filter fun t => ∃ y ∈ windowPrefix W t, x ≤ y
    have hS : S.Nonempty := by
      rcases hex with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
    let t₀ := S.min' hS
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hS
    have ht₀_ex : ∃ y ∈ windowPrefix W t₀, x ≤ y := (Finset.mem_filter.1 ht₀_mem).2
    have ht₀_gt : ∀ y ∈ (Finset.univ.filter (· < t₀)).biUnion W, y < x := by
      intro y hy
      rcases Finset.mem_biUnion.1 hy with ⟨s, hs, hys⟩
      have hst : s < t₀ := (Finset.mem_filter.1 hs).2
      by_contra hnot
      have hle : x ≤ y := not_lt.1 hnot
      have hs_in : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨y, Finset.mem_biUnion.2
          ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩, hys⟩, hle⟩⟩
      exact absurd (Finset.min'_le S s hs_in) (not_le.2 hst)
    refine ⟨t₀, (mem_windowSlice W t₀ x).2 ⟨hx, ht₀_gt, ht₀_ex⟩, fun t ht => ?_⟩
    rcases ((mem_windowSlice W t x).1 ht).2 with ⟨hgt_t, hex_t⟩
    have ht_in : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hex_t⟩
    have hle : t₀ ≤ t := Finset.min'_le S t ht_in
    refine le_antisymm ?_ hle
    by_contra hnot
    have hlt : t₀ < t := lt_of_not_ge hnot
    rcases ht₀_ex with ⟨y, hy, hxy⟩
    rcases Finset.mem_biUnion.1 hy with ⟨s, hs, hys⟩
    have hst₀ : s ≤ t₀ := (Finset.mem_filter.1 hs).2
    have hlt_y : y < x := hgt_t y (Finset.mem_biUnion.2
      ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt hst₀ hlt⟩, hys⟩)
    exact absurd (lt_of_le_of_lt hxy hlt_y) (lt_irrefl x)
  · intro t₁ t₂ hlt x hx y hy
    rcases ((mem_windowSlice W t₁ x).1 hx).2 with ⟨_, z, hz, hxz⟩
    rcases ((mem_windowSlice W t₂ y).1 hy).2 with ⟨hgt_y, _⟩
    rcases Finset.mem_biUnion.1 hz with ⟨s, hs, hzs⟩
    have hst : s < t₂ := lt_of_le_of_lt (Finset.mem_filter.1 hs).2 hlt
    have hzy : z < y := hgt_y z (Finset.mem_biUnion.2
      ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩, hzs⟩)
    exact lt_of_le_of_lt hxz hzy
  · intro t s x hxt hxs
    rcases ((mem_windowSlice W t x).1 hxt).2 with ⟨hgt, y, hy, hxy⟩
    constructor
    · by_contra hnot
      have hst : s < t := Fin.mk_lt_mk.2 (by omega)
      have hxx : x < x := hgt x (Finset.mem_biUnion.2
        ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩, hxs⟩)
      exact lt_irrefl x hxx
    · by_contra hnot
      rcases Finset.mem_biUnion.1 hy with ⟨s', hs', hys'⟩
      have hs't : s'.1 ≤ t.1 := (Finset.mem_filter.1 hs').2
      have hyx : y < x := hsep s' s (by omega) y hys' x hxs
      exact absurd (lt_of_le_of_lt hxy hyx) (lt_irrefl x)

end Papers.arxiv_2301_09234
