module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2302_03515.CompositionExpansion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact-Derivative Representation of Odd WKB Terms

This module formalizes Section 2 (lines 89--128) of C. V. Sukumar, *Comment on WKB series of all
orders*, proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
every sequence `F` satisfying the scaled odd WKB recurrence
`F n x = G' n x + ∑ m ∈ Finset.Icc 1 (n - 1), G m x * F (n - m) x` (`1 ≤ n`) is an exact
derivative `F n x = deriv (wkbOddPotential G n) x`, where `wkbOddPotential G n` is the explicit
polynomial in `G 1, ..., G n` weighted by `1 / r` over `Composition n` of length `r`.

## Main declarations

- `wkbF_one_eq`, `hasDerivAt_wkbF_one`, `wkbF_two_eq`, `hasDerivAt_wkbF_two`,
  `wkbF_three_eq`, `hasDerivAt_wkbF_three`, `wkbF_four_eq`, `hasDerivAt_wkbF_four`: explicit
  formulas and exact antiderivatives for orders `1` through `4` (L95--101).
- `wkbF_iter_one`, `wkbF_iter_two`, `wkbF_iter_three`: three-step partial recurrence expansions
  (L105--108).
- `sum_Icc_deriv_mul_eq_mul_deriv`, `hasDerivAt_half_sum_Icc_mul`,
  `hasDerivAt_third_sum_Icc_mul`: explicit `r = 2, 3` index-symmetry derivative lemmas (L119--120).
- `wkbOddPotential`, `wkbOddPotential_def`, `wkbOddPotential_apply`, `wkbOddPotential_zero`,
  `hasDerivAt_wkbOddPotential`, `deriv_wkbOddPotential`, `wkbOddPotential_one_eq`,
  `wkbOddPotential_two_eq`, `wkbOddPotential_three_eq`, `wkbOddPotential_four_eq`: the main
  exact-differential theorem for all `1 ≤ n` and small-order explicit formulas (L124--127).

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 2, `(eq:A1)` and lines 89--128.
Formalization notes: `1 ≤ n` is stated explicitly as the tacit domain bound of the recurrence in
lines 89--91, since `n = 0` would violate `F_0 = 2 T_1 = -Q'/(2 Q) ≠ G_0' = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

section SmallOrder

/-- Explicit order-`1` WKB recurrence value `F 1 x = G' 1 x`. -/
theorem wkbF_one_eq {R : Type*} [CommSemiring R] (F G G' : ℕ → R → R) {n : ℕ} (hn : 1 ≤ n)
    (x : R)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x) :
    F 1 x = G' 1 x := by
  simpa using hrec 1 le_rfl hn

/-- Explicit order-`1` exact derivative `HasDerivAt (fun y ↦ G 1 y) (F 1 x) x`. -/
theorem hasDerivAt_wkbF_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 1 ≤ n) (x : 𝕜)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k, 1 ≤ k → k ≤ n → HasDerivAt (G k) (G' k x) x) :
    HasDerivAt (fun y ↦ G 1 y) (F 1 x) x := by
  rw [wkbF_one_eq F G G' hn x hrec]
  exact hderiv 1 le_rfl hn

/-- Explicit order-`2` WKB recurrence expansion `F 2 x = G' 2 x + G 1 x * G' 1 x`. -/
theorem wkbF_two_eq {R : Type*} [CommSemiring R] (F G G' : ℕ → R → R) {n : ℕ} (hn : 2 ≤ n)
    (x : R)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x) :
    F 2 x = G' 2 x + G 1 x * G' 1 x := by
  have h1 := wkbF_one_eq F G G' (by omega) x hrec
  simpa [h1] using hrec 2 (by omega) hn

/-- Explicit order-`2` exact derivative. -/
theorem hasDerivAt_wkbF_two {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 2 ≤ n) (x : 𝕜)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k, 1 ≤ k → k ≤ n → HasDerivAt (G k) (G' k x) x) :
    HasDerivAt (fun y ↦ G 2 y + (1 / 2 : 𝕜) * (G 1 y) ^ 2) (F 2 x) x := by
  rw [wkbF_two_eq F G G' hn x hrec]
  have d1 := hderiv 1 (by omega) (by omega)
  have d2 := hderiv 2 (by omega) hn
  convert d2.add ((d1.pow 2).const_mul (1 / 2 : 𝕜)) using 1
  ring

/-- Explicit order-`3` WKB recurrence expansion. -/
theorem wkbF_three_eq {R : Type*} [CommSemiring R] (F G G' : ℕ → R → R) {n : ℕ} (hn : 3 ≤ n)
    (x : R)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x) :
    F 3 x = G' 3 x + G 1 x * G' 2 x + G 2 x * G' 1 x + (G 1 x) ^ 2 * G' 1 x := by
  have h1 := wkbF_one_eq F G G' (by omega) x hrec
  have h2 := wkbF_two_eq F G G' (by omega) x hrec
  have h3 := hrec 3 (by omega) hn
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at h3
  simp only [Nat.reduceSub, h1, h2] at h3
  rw [h3]; ring

/-- Explicit order-`3` exact derivative. -/
theorem hasDerivAt_wkbF_three {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 3 ≤ n) (x : 𝕜)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k, 1 ≤ k → k ≤ n → HasDerivAt (G k) (G' k x) x) :
    HasDerivAt (fun y ↦ G 3 y + G 1 y * G 2 y + (1 / 3 : 𝕜) * (G 1 y) ^ 3) (F 3 x) x := by
  rw [wkbF_three_eq F G G' hn x hrec]
  have d1 := hderiv 1 (by omega) (by omega)
  have d2 := hderiv 2 (by omega) (by omega)
  have d3 := hderiv 3 (by omega) hn
  convert (d3.add (d1.mul d2)).add ((d1.pow 3).const_mul (1 / 3 : 𝕜)) using 1
  ring

/-- Explicit order-`4` WKB recurrence expansion. -/
theorem wkbF_four_eq {R : Type*} [CommSemiring R] (F G G' : ℕ → R → R) {n : ℕ} (hn : 4 ≤ n)
    (x : R)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x) :
    F 4 x =
      G' 4 x + G 1 x * G' 3 x + G 2 x * G' 2 x + G 3 x * G' 1 x + (G 1 x) ^ 2 * G' 2 x +
        G 1 x * G 2 x * G' 1 x + G 2 x * G 1 x * G' 1 x + (G 1 x) ^ 3 * G' 1 x := by
  have h1 := wkbF_one_eq F G G' (by omega) x hrec
  have h2 := wkbF_two_eq F G G' (by omega) x hrec
  have h3 := wkbF_three_eq F G G' (by omega) x hrec
  have h4 := hrec 4 (by omega) hn
  rw [show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h4
  simp only [Nat.reduceSub, h1, h2, h3] at h4
  rw [h4]; ring

/-- Explicit order-`4` exact derivative. -/
theorem hasDerivAt_wkbF_four {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 4 ≤ n) (x : 𝕜)
    (hrec : ∀ k, 1 ≤ k → k ≤ n →
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k, 1 ≤ k → k ≤ n → HasDerivAt (G k) (G' k x) x) :
    HasDerivAt
      (fun y ↦ G 4 y + G 1 y * G 3 y + (1 / 2 : 𝕜) * (G 2 y) ^ 2 +
        (G 1 y) ^ 2 * G 2 y + (1 / 4 : 𝕜) * (G 1 y) ^ 4)
      (F 4 x) x := by
  rw [wkbF_four_eq F G G' hn x hrec]
  have d1 := hderiv 1 (by omega) (by omega)
  have d2 := hderiv 2 (by omega) (by omega)
  have d3 := hderiv 3 (by omega) (by omega)
  have d4 := hderiv 4 (by omega) hn
  convert (((d4.add (d1.mul d3)).add ((d2.pow 2).const_mul (1 / 2 : 𝕜))).add
    ((d1.pow 2).mul d2)).add ((d1.pow 4).const_mul (1 / 4 : 𝕜)) using 1
  simp only [Pi.pow_apply]
  ring

end SmallOrder

section PartialIterations

private theorem sum_Icc_shrink_local {R : Type*} [AddCommMonoid R] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → R) (hz : ∀ m ∈ Finset.Icc 1 b, a < m → f m = 0) :
    ∑ m ∈ Finset.Icc 1 b, f m = ∑ m ∈ Finset.Icc 1 a, f m := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun m hm hna ↦ hz m hm ?_
  simp only [Finset.mem_Icc] at hm hna
  omega

/-- First partial iteration of the WKB recurrence. -/
theorem wkbF_iter_one {R : Type*} [CommSemiring R] (f g g' : ℕ → R) {n : ℕ} (hn : 1 ≤ n)
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      f k = g' k + ∑ m ∈ Finset.Icc 1 (k - 1), g m * f (k - m)) :
    f n = g' n + ∑ m ∈ Finset.Icc 1 (n - 1),
      g m * (g' (n - m) + ∑ j ∈ Finset.Icc 1 (n - m - 1), g j * f (n - m - j)) := by
  rw [hrec n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [hrec (n - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- Second partial iteration of the WKB recurrence. -/
theorem wkbF_iter_two {R : Type*} [CommSemiring R] (f g g' : ℕ → R) {n : ℕ} (hn : 1 ≤ n)
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      f k = g' k + ∑ m ∈ Finset.Icc 1 (k - 1), g m * f (k - m)) :
    f n = g' n + ∑ m ∈ Finset.Icc 1 (n - 1), g m * g' (n - m) +
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        g m * g j *
          (g' (n - m - j) + ∑ k ∈ Finset.Icc 1 (n - m - j - 1), g k * f (n - m - j - k)) := by
  rw [wkbF_iter_one f g g' hn hrec]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  rw [sum_Icc_shrink_local (R := R) (by omega : n - 2 ≤ n - 1) _ fun m hm hgt ↦ ?_]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hm hj
    rw [hrec (n - m - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp_rw [mul_add, Finset.mul_sum, mul_assoc]
  · rw [Finset.mem_Icc] at hm
    have h0 : Finset.Icc 1 (n - m - 1) = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [h0]

/-- Third partial iteration of the WKB recurrence. -/
theorem wkbF_iter_three {R : Type*} [CommSemiring R] (f g g' : ℕ → R) {n : ℕ} (hn : 1 ≤ n)
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      f k = g' k + ∑ m ∈ Finset.Icc 1 (k - 1), g m * f (k - m)) :
    f n = g' n + ∑ m ∈ Finset.Icc 1 (n - 1), g m * g' (n - m) +
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        g m * g j * g' (n - m - j) +
      ∑ m ∈ Finset.Icc 1 (n - 3), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        ∑ k ∈ Finset.Icc 1 (n - m - j - 1), g m * g j * g k * f (n - m - j - k) := by
  rw [wkbF_iter_two f g g' hn hrec]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [← add_assoc]
  congr 1
  refine sum_Icc_shrink_local (by omega : n - 3 ≤ n - 2) _ fun m hm hgt ↦ ?_
  rw [Finset.mem_Icc] at hm
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h0 : Finset.Icc 1 (n - m - j - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [h0]

end PartialIterations

section SmallOrderSymmetry

/-- Explicit length-`2` index-symmetry algebraic identity. -/
theorem sum_Icc_deriv_mul_eq_mul_deriv {R : Type*} [CommSemiring R]
    (G G' : ℕ → R → R) (n : ℕ) (x : R) :
    ∑ m ∈ Finset.Icc 1 (n - 1), G' m x * G (n - m) x =
      ∑ m ∈ Finset.Icc 1 (n - 1), G m x * G' (n - m) x := by
  refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨n - m, by simp; omega, by omega⟩
  · intro m hm; simp only [Finset.mem_Icc] at hm; rw [show n - (n - m) = m by omega, mul_comm]

/-- Explicit length-`2` derivative identity. -/
theorem hasDerivAt_half_sum_Icc_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (G G' : ℕ → 𝕜 → 𝕜) (n : ℕ) (x : 𝕜)
    (hderiv : ∀ k ∈ Finset.Icc 1 (n - 1), HasDerivAt (G k) (G' k x) x) :
    HasDerivAt
      (fun y ↦ (1 / 2 : 𝕜) * ∑ m ∈ Finset.Icc 1 (n - 1), G m y * G (n - m) y)
      (∑ m ∈ Finset.Icc 1 (n - 1), G m x * G' (n - m) x) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ m ∈ Finset.Icc 1 (n - 1), G m y * G (n - m) y)
      (∑ m ∈ Finset.Icc 1 (n - 1), (G' m x * G (n - m) x + G m x * G' (n - m) x)) x := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact (hderiv m (Finset.mem_Icc.mpr hm)).mul
      (hderiv (n - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  convert hsum.const_mul (1 / 2 : 𝕜) using 1
  rw [Finset.sum_add_distrib, sum_Icc_deriv_mul_eq_mul_deriv]
  ring

/-- Explicit length-`3` derivative identity. -/
theorem hasDerivAt_third_sum_Icc_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (G G' : ℕ → 𝕜 → 𝕜) (n : ℕ) (x : 𝕜)
    (hderiv : ∀ k ∈ Finset.Icc 1 (n - 2), HasDerivAt (G k) (G' k x) x) :
    HasDerivAt
      (fun y ↦ (1 / 3 : 𝕜) * ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m y * G j y * G (n - j - m) y)
      (∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m x * G j x * G' (n - m - j) x) x := by
  have hsymm2 :
      (∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m x * G' j x * G (n - m - j) x) =
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m x * G j x * G' (n - m - j) x := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_bij (fun j _ ↦ n - m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hm hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hm hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hm hj
      exact ⟨n - m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hm hj
      rw [show n - m - (n - m - j) = j by omega]; ring
  have hsymm1 :
      (∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G' m x * G j x * G (n - m - j) x) =
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m x * G j x * G' (n - m - j) x := by
    have hswap1 :
        (∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
          G' m x * G j x * G (n - m - j) x) =
        ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
          G' m x * G (n - m - j) x * G j x := by
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_bij (fun j _ ↦ n - m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hm hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hm hj₁ hj₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hm hj
        exact ⟨n - m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hm hj
        rw [show n - m - (n - m - j) = j by omega]
    rw [hswap1, ← Finset.sum_sigma (Finset.Icc 1 (n - 2)) (fun m ↦ Finset.Icc 1 (n - m - 1))
      (fun p ↦ G' p.1 x * G (n - p.1 - p.2) x * G p.2 x),
      ← Finset.sum_sigma (Finset.Icc 1 (n - 2)) (fun m ↦ Finset.Icc 1 (n - m - 1))
      (fun p ↦ G p.1 x * G p.2 x * G' (n - p.1 - p.2) x)]
    refine Finset.sum_bij (fun p _ ↦ ⟨n - p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
    · intro ⟨m₁, j₁⟩ hp₁ ⟨m₂, j₂⟩ hp₂ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨hm, hj⟩
      have heq1 : m₁ = m₂ := by omega
      subst heq1; subst hj; rfl
    · intro ⟨m, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      have h1 : 1 ≤ n - m - j := by omega
      have h2 : n - m - j ≤ n - 2 := by omega
      have h3 : 1 ≤ j := by omega
      have h4 : j ≤ n - (n - m - j) - 1 := by omega
      refine ⟨⟨n - m - j, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
        Finset.mem_Icc.mpr ⟨h3, h4⟩⟩, ?_⟩
      simp only [Sigma.mk.injEq, heq_eq_eq]
      exact ⟨by omega, trivial⟩
    · intro ⟨m, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rw [show n - (n - m - j) - j = m by omega]; ring
  have hsum : HasDerivAt
      (fun y ↦ ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        G m y * G j y * G (n - j - m) y)
      (∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        (G' m x * G j x * G (n - m - j) x + G m x * G' j x * G (n - m - j) x +
          G m x * G j x * G' (n - m - j) x)) x := by
    refine HasDerivAt.fun_sum fun m hm ↦ HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hm hj
    have dm := hderiv m (Finset.mem_Icc.mpr hm)
    have dj := hderiv j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have dk := hderiv (n - j - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    convert (dm.mul dj).mul dk using 1
    simp only [Pi.mul_apply, Nat.sub_right_comm]
    ring
  convert hsum.const_mul (1 / 3 : 𝕜) using 1
  simp_rw [Finset.sum_add_distrib]
  rw [hsymm1, hsymm2]
  ring

end SmallOrderSymmetry

section MainTheorem

/-- The antiderivative potential whose derivative is `F n` when `1 ≤ n`. -/
def wkbOddPotential {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (n : ℕ) (x : 𝕜) : 𝕜 :=
  ∑ r ∈ Finset.Icc 1 n, (r : 𝕜)⁻¹ *
    ∑ c : Composition n with c.length = r, compBlockProd (fun k ↦ G k x) c

/-- Function-level unfolding of `wkbOddPotential`. -/
theorem wkbOddPotential_def {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (n : ℕ) :
    wkbOddPotential G n = fun x ↦
      ∑ r ∈ Finset.Icc 1 n, (r : 𝕜)⁻¹ *
        ∑ c : Composition n with c.length = r, compBlockProd (fun k ↦ G k x) c := (rfl)

/-- Pointwise unfolding of `wkbOddPotential`. -/
theorem wkbOddPotential_apply {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (n : ℕ) (x : 𝕜) :
    wkbOddPotential G n x =
      ∑ r ∈ Finset.Icc 1 n, (r : 𝕜)⁻¹ *
        ∑ c : Composition n with c.length = r, compBlockProd (fun k ↦ G k x) c := (rfl)

@[simp]
theorem wkbOddPotential_zero {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (x : 𝕜) :
    wkbOddPotential G 0 x = 0 := by
  simp [wkbOddPotential_apply]

/-- Main exact-differential theorem: `F n x` is the derivative of `wkbOddPotential G n` at `x`. -/
theorem hasDerivAt_wkbOddPotential {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 1 ≤ n) {x : 𝕜}
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k ∈ Finset.Icc 1 n, HasDerivAt (G k) (G' k x) x) :
    HasDerivAt (wkbOddPotential G n) (F n x) x := by
  rw [wkbOddPotential_def,
    wkbF_eq_sum_composition (fun k ↦ F k x) (fun k ↦ G k x) (fun k ↦ G' k x) hn hrec]
  refine HasDerivAt.fun_sum fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hd := (hasDerivAt_sum_compBlockProd G G' hr1 hderiv).const_mul (r : 𝕜)⁻¹
  have hne : (r : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [inv_mul_cancel_left₀ hne] at hd

/-- Derivative form of `hasDerivAt_wkbOddPotential`. -/
theorem deriv_wkbOddPotential {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (F G G' : ℕ → 𝕜 → 𝕜) {n : ℕ} (hn : 1 ≤ n) {x : 𝕜}
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      F k x = G' k x + ∑ m ∈ Finset.Icc 1 (k - 1), G m x * F (k - m) x)
    (hderiv : ∀ k ∈ Finset.Icc 1 n, HasDerivAt (G k) (G' k x) x) :
    deriv (wkbOddPotential G n) x = F n x :=
  (hasDerivAt_wkbOddPotential F G G' hn hrec hderiv).deriv

/-- Explicit order-`1` value of `wkbOddPotential`. -/
theorem wkbOddPotential_one_eq {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (x : 𝕜) :
    wkbOddPotential G 1 x = G 1 x := by
  rw [wkbOddPotential_apply, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    sum_compBlockProd_length_one _ le_rfl]
  simp

/-- Explicit order-`2` value of `wkbOddPotential`. -/
theorem wkbOddPotential_two_eq {𝕜 : Type*} [Field 𝕜] (G : ℕ → 𝕜 → 𝕜) (x : 𝕜) :
    wkbOddPotential G 2 x = G 2 x + (1 / 2 : 𝕜) * (G 1 x) ^ 2 := by
  rw [wkbOddPotential_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    sum_compBlockProd_length_one _ (by decide), sum_compBlockProd_length_self _ 2]
  simp [one_div]

/-- Explicit order-`3` value of `wkbOddPotential`. -/
theorem wkbOddPotential_three_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (G : ℕ → 𝕜 → 𝕜) (x : 𝕜) :
    wkbOddPotential G 3 x = G 3 x + G 1 x * G 2 x + (1 / 3 : 𝕜) * (G 1 x) ^ 3 := by
  rw [wkbOddPotential_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    sum_compBlockProd_length_one _ (by decide), sum_compBlockProd_length_two _ 3,
    sum_compBlockProd_length_self _ 3, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, ← one_div]
  have h2 : (1 / 2 : 𝕜) * 2 = 1 := one_div_mul_cancel (by norm_num)
  linear_combination (G 1 x * G 2 x) * h2

/-- Explicit order-`4` value of `wkbOddPotential`. -/
theorem wkbOddPotential_four_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (G : ℕ → 𝕜 → 𝕜) (x : 𝕜) :
    wkbOddPotential G 4 x =
      G 4 x + G 1 x * G 3 x + (1 / 2 : 𝕜) * (G 2 x) ^ 2 +
        (G 1 x) ^ 2 * G 2 x + (1 / 4 : 𝕜) * (G 1 x) ^ 4 := by
  rw [wkbOddPotential_apply, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    sum_compBlockProd_length_one _ (by decide), sum_compBlockProd_length_two _ 4,
    sum_compBlockProd_length_three _ 4, sum_compBlockProd_length_self _ 4,
    show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), show Finset.Icc 1 (4 - 1 - 1) = {1, 2} by decide,
    show Finset.Icc 1 (4 - 2 - 1) = {1} by decide, Finset.sum_pair (by decide),
    Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, ← one_div]
  have h2 : (1 / 2 : 𝕜) * 2 = 1 := one_div_mul_cancel (by norm_num)
  have h3 : (1 / 3 : 𝕜) * 3 = 1 := one_div_mul_cancel (by norm_num)
  linear_combination (G 1 x * G 3 x) * h2 + ((G 1 x) ^ 2 * G 2 x) * h3

end MainTheorem

end Papers.arxiv_2302_03515

end
end
