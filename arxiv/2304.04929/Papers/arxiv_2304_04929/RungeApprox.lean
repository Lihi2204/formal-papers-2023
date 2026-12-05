module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan
   Xie, "Universal Entire Curves in Projective Spaces with Slow Growth", arXiv:2304.04929,
   https://arxiv.org/abs/2304.04929, DOI: https://doi.org/10.1007/s12220-023-01368-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Runge-Type Approximation and Multi-Disc Filled Hulls

This module formalizes the Gaussian-rational polynomial curves $\mathscr{R}$, polynomial
rational decay estimates, Runge-type approximation for projective entire curves (Lemma 2.1),
and multi-disc filled-hull and simultaneous approximation tools from Sections 2.2 and 3.1 of
Chen–Huynh–Xie (`arXiv:2304.04929`).

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), we establish:
- density of the Gaussian rationals $\mathbb{Q}_c$ in $\mathbb{C}$ (`isGaussianRat_dense`),
  uniform polynomial approximation by Gaussian-rational polynomials
  (`exists_gaussianRat_polynomial_norm_sub_lt`), and countability of $\mathscr{R}$
  (`countable_isRationalCurveTuple`),
- $O(1/|z|)$ exterior decay and analyticity for dominant-degree polynomial tuples
  (`exists_decay_bound_of_isDominantDegreeTuple`),
- Lemma 2.1: global coprime dominant-degree polynomial approximation
  (`runge_approx`) and its Gaussian-rational refinement in $\mathscr{R}$
  (`runge_gaussianRat_approx`),
- path-connectedness of the complement of finitely many pairwise disjoint closed discs in
  $\mathbb{C}$ (`isPathConnected_compl_biUnion_closedBall`), equality with `TauCeti.filledHull`
  (`filledHull_biUnion_closedBall_eq_self`), and simultaneous multi-disc approximation by a
  single curve in $\mathscr{R}$ (`multiDisc_runge_gaussianRat_approx`).

## Main declarations

* `Papers.arxiv_2304_04929.isGaussianRat`: membership in $\mathbb{Q} + \mathbb{Q} i$.
* `Papers.arxiv_2304_04929.IsGaussianRatPoly`: polynomials in $\mathbb{Q}_c[z]$.
* `Papers.arxiv_2304_04929.IsDominantDegreeTuple`: dominant leading coordinate degree
  condition `p 0 ≠ 0` and `(p j.succ).degree < (p 0).degree`.
* `Papers.arxiv_2304_04929.IsRationalCurveTuple`: the countable family `\mathscr{R}` of
  \eqref{R}.
* `Papers.arxiv_2304_04929.isCoprimePolynomialTuple`: global nonvanishing of homogeneous
  polynomial coordinates in $\mathbb{C}$.
* `Papers.arxiv_2304_04929.ofHomogeneousPolyTuple`: entire projective curve associated to a
  coprime polynomial tuple.
* `Papers.arxiv_2304_04929.runge_approx`, `Papers.arxiv_2304_04929.runge_gaussianRat_approx`:
  Lemma 2.1 and its `\mathscr{R}`-valued strengthening.
* `Papers.arxiv_2304_04929.filledHull_biUnion_closedBall_eq_self`,
  `Papers.arxiv_2304_04929.multiDisc_runge_gaussianRat_approx`: multi-disc filled hull and
  simultaneous Runge approximation over finitely many pairwise disjoint closed discs.

## Source correspondence

* `\label{thm-runge}` (`universal-mero.tex`, Lemma 2.1, lines 150–175):
  `runge_approx`, `runge_gaussianRat_approx`, `exists_decay_bound_of_isDominantDegreeTuple`.
* `\eqref{R}` and countability (`universal-mero.tex`, lines 183–195):
  `isGaussianRat`, `IsGaussianRatPoly`, `isGaussianRat_dense`,
  `IsRationalCurveTuple`, `countable_isRationalCurveTuple`.
* Multi-disc Runge preparation (`universal-mero.tex`, Section 3.2):
  `isPathConnected_compl_biUnion_closedBall`, `filledHull_biUnion_closedBall_eq_self`,
  `multiDisc_runge_gaussianRat_approx`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04929

open Metric Set Topology

/-! ### Gaussian Rationals and Gaussian-Rational Polynomials -/

/-- A complex number belongs to the Gaussian rationals $\mathbb{Q}_c = \mathbb{Q} + i\mathbb{Q}$.
-/
def isGaussianRat (z : ℂ) : Prop :=
  ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * Complex.I

/-- Unfolding lemma for `isGaussianRat`. -/
theorem isGaussianRat_def (z : ℂ) :
    isGaussianRat z ↔ ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * Complex.I :=
  Iff.rfl

/-- Zero is a Gaussian rational. -/
@[simp] theorem isGaussianRat_zero : isGaussianRat 0 := ⟨0, 0, by simp⟩

/-- One is a Gaussian rational. -/
@[simp] theorem isGaussianRat_one : isGaussianRat 1 := ⟨1, 0, by simp⟩

/-- The imaginary unit `Complex.I` is a Gaussian rational. -/
@[simp] theorem isGaussianRat_I : isGaussianRat Complex.I := ⟨0, 1, by simp⟩

/-- Every rational number cast to `ℂ` is a Gaussian rational. -/
@[simp] theorem isGaussianRat_ratCast (q : ℚ) : isGaussianRat (q : ℂ) := ⟨q, 0, by simp⟩

/-- Every natural number cast to `ℂ` is a Gaussian rational. -/
@[simp] theorem isGaussianRat_natCast (n : ℕ) : isGaussianRat (n : ℂ) := ⟨n, 0, by simp⟩

/-- Every integer cast to `ℂ` is a Gaussian rational. -/
@[simp] theorem isGaussianRat_intCast (m : ℤ) : isGaussianRat (m : ℂ) := ⟨m, 0, by simp⟩

/-- Gaussian rationals are closed under addition. -/
theorem isGaussianRat.add {z w : ℂ} (hz : isGaussianRat z) (hw : isGaussianRat w) :
    isGaussianRat (z + w) := by
  rcases hz with ⟨x₁, y₁, rfl⟩; rcases hw with ⟨x₂, y₂, rfl⟩
  refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩; push_cast; ring

/-- Gaussian rationals are closed under negation. -/
theorem isGaussianRat.neg {z : ℂ} (hz : isGaussianRat z) : isGaussianRat (-z) := by
  rcases hz with ⟨x, y, rfl⟩; refine ⟨-x, -y, ?_⟩; push_cast; ring

/-- Gaussian rationals are closed under subtraction. -/
theorem isGaussianRat.sub {z w : ℂ} (hz : isGaussianRat z) (hw : isGaussianRat w) :
    isGaussianRat (z - w) := by
  simpa [sub_eq_add_neg] using hz.add hw.neg

/-- Gaussian rationals are closed under multiplication. -/
theorem isGaussianRat.mul {z w : ℂ} (hz : isGaussianRat z) (hw : isGaussianRat w) :
    isGaussianRat (z * w) := by
  rcases hz with ⟨x₁, y₁, rfl⟩; rcases hw with ⟨x₂, y₂, rfl⟩
  refine ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, ?_⟩
  push_cast
  calc ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) * ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)
      = (x₁ : ℂ) * (x₂ : ℂ) + (y₁ : ℂ) * (y₂ : ℂ) * Complex.I ^ 2 +
          ((x₁ : ℂ) * (y₂ : ℂ) + (y₁ : ℂ) * (x₂ : ℂ)) * Complex.I := by ring
    _ = ((x₁ : ℂ) * (x₂ : ℂ) - (y₁ : ℂ) * (y₂ : ℂ)) +
          ((x₁ : ℂ) * (y₂ : ℂ) + (y₁ : ℂ) * (x₂ : ℂ)) * Complex.I := by
          rw [Complex.I_sq]; ring

/-- Gaussian rationals are closed under natural-number powers. -/
theorem isGaussianRat.pow {z : ℂ} (hz : isGaussianRat z) (k : ℕ) : isGaussianRat (z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ] using ih.mul hz

/-- Gaussian rationals are closed under multiplicative inversion. -/
theorem isGaussianRat.inv {z : ℂ} (hz : isGaussianRat z) : isGaussianRat z⁻¹ := by
  rcases hz with ⟨x, y, rfl⟩
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx0, hy0]
  · refine ⟨x / (x ^ 2 + y ^ 2), -(y / (x ^ 2 + y ^ 2)), ?_⟩
    have hden : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hxy
    push_cast
    apply inv_eq_of_mul_eq_one_right
    calc ((x : ℂ) + (y : ℂ) * Complex.I) *
          ((x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) +
            -((y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * Complex.I)
        = (((x : ℂ) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) := by
          ring
      _ = ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
          rw [Complex.I_sq]; ring_nf
      _ = 1 := div_self hden

/-- Gaussian rationals are closed under division. -/
theorem isGaussianRat.div {z w : ℂ} (hz : isGaussianRat z) (hw : isGaussianRat w) :
    isGaussianRat (z / w) := by
  simpa [div_eq_mul_inv] using hz.mul hw.inv

/-- Density of the Gaussian rationals $\mathbb{Q}_c$ in $\mathbb{C}$. -/
theorem isGaussianRat_dense (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℂ, isGaussianRat q ∧ ‖z - q‖ < δ := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_rat_btwn (show z.re - δ / 2 < z.re + δ / 2 by linarith)
  obtain ⟨y, hy₁, hy₂⟩ := exists_rat_btwn (show z.im - δ / 2 < z.im + δ / 2 by linarith)
  refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ⟨x, y, rfl⟩, ?_⟩
  have hdecomp :
      z - ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((z.re - (x : ℝ) : ℝ) : ℂ) + ((z.im - (y : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hre : ‖((z.re - (x : ℝ) : ℝ) : ℂ)‖ < δ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have him : ‖((z.im - (y : ℝ) : ℝ) : ℂ) * Complex.I‖ < δ / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  calc ‖z - ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ‖((z.re - (x : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (y : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hre him
    _ = δ := by ring

/-- Given any finite set `S : Finset ℂ` and `δ > 0`, there exists a Gaussian rational `c` with
`‖c‖ < δ` avoiding `S`. -/
theorem exists_isGaussianRat_norm_lt_notMem_finset (S : Finset ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℂ, isGaussianRat c ∧ ‖c‖ < δ ∧ c ∉ S := by
  obtain ⟨r, hr₀, hrδ⟩ := exists_rat_btwn hδ
  let f : Fin (S.card + 1) → ℂ := fun k ↦ ((r / ((k : ℕ) + 1 : ℚ) : ℚ) : ℂ)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hij_rat : (r / ((i : ℕ) + 1 : ℚ) : ℚ) = r / ((j : ℕ) + 1 : ℚ) :=
      Rat.cast_injective (α := ℂ) hij
    have hr_ne : r ≠ 0 := Rat.cast_ne_zero.mp (hr₀.ne' : ((r : ℝ) ≠ 0))
    have hcast : ((i : ℕ) + 1 : ℚ) = ((j : ℕ) + 1 : ℚ) := by
      have hi_ne : ((i : ℕ) + 1 : ℚ) ≠ 0 := by positivity
      have hj_ne : ((j : ℕ) + 1 : ℚ) ≠ 0 := by positivity
      field_simp [hr_ne, hi_ne, hj_ne] at hij_rat
      exact hij_rat.symm
    have hnat : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast hcast
    exact Fin.ext (by omega)
  have hcard : S.card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]; omega
  have hnot_sub : ¬ Finset.univ.image f ⊆ S := fun hsub ↦ by
    have := Finset.card_le_card hsub; omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨c, hc_img, hcS⟩ := hnot_sub
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc_img
  refine ⟨f k, isGaussianRat_ratCast _, ?_, hcS⟩
  have hcast : (((r / ((k : ℕ) + 1 : ℚ) : ℚ) : ℂ)) =
      (((r : ℝ) / ((k : ℕ) + 1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hnonneg : (0 : ℝ) ≤ (r : ℝ) / ((k : ℕ) + 1 : ℝ) := by positivity
  have hle : (r : ℝ) / ((k : ℕ) + 1 : ℝ) ≤ (r : ℝ) :=
    div_le_self hr₀.le (by exact_mod_cast Nat.succ_pos (k : ℕ))
  calc ‖f k‖ = (r : ℝ) / ((k : ℕ) + 1 : ℝ) := by
        rw [show f k = (((r : ℝ) / ((k : ℕ) + 1 : ℝ) : ℝ) : ℂ) from hcast,
          Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ ≤ (r : ℝ) := hle
    _ < δ := hrδ

/-- Predicate asserting that every coefficient of a complex polynomial lies in $\mathbb{Q}_c$. -/
def IsGaussianRatPoly (p : Polynomial ℂ) : Prop :=
  ∀ k : ℕ, isGaussianRat (p.coeff k)

/-- Unfolding lemma for `IsGaussianRatPoly`. -/
theorem isGaussianRatPoly_def (p : Polynomial ℂ) :
    IsGaussianRatPoly p ↔ ∀ k : ℕ, isGaussianRat (p.coeff k) :=
  Iff.rfl

/-- The zero polynomial has Gaussian-rational coefficients. -/
@[simp] theorem isGaussianRatPoly_zero : IsGaussianRatPoly 0 := fun _ ↦ by simp

/-- The constant polynomial `1` has Gaussian-rational coefficients. -/
@[simp] theorem isGaussianRatPoly_one : IsGaussianRatPoly 1 := fun k ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> simp

/-- The indeterminate `Polynomial.X` has Gaussian-rational coefficients. -/
@[simp] theorem isGaussianRatPoly_X : IsGaussianRatPoly Polynomial.X := fun k ↦ by
  rw [Polynomial.coeff_X]; split_ifs <;> simp

/-- A constant polynomial `Polynomial.C a` is Gaussian-rational iff `isGaussianRat a`. -/
@[simp] theorem isGaussianRatPoly_C_iff {a : ℂ} :
    IsGaussianRatPoly (Polynomial.C a) ↔ isGaussianRat a :=
  ⟨fun h ↦ by simpa using h 0,
    fun ha k ↦ by rw [Polynomial.coeff_C]; split_ifs; exacts [ha, isGaussianRat_zero]⟩

/-- Gaussian-rational polynomials are closed under addition. -/
theorem IsGaussianRatPoly.add {p q : Polynomial ℂ} (hp : IsGaussianRatPoly p)
    (hq : IsGaussianRatPoly q) : IsGaussianRatPoly (p + q) := fun k ↦ by
  rw [Polynomial.coeff_add]; exact (hp k).add (hq k)

/-- Gaussian-rational polynomials are closed under negation. -/
theorem IsGaussianRatPoly.neg {p : Polynomial ℂ} (hp : IsGaussianRatPoly p) :
    IsGaussianRatPoly (-p) := fun k ↦ by
  rw [Polynomial.coeff_neg]; exact (hp k).neg

/-- Gaussian-rational polynomials are closed under subtraction. -/
theorem IsGaussianRatPoly.sub {p q : Polynomial ℂ} (hp : IsGaussianRatPoly p)
    (hq : IsGaussianRatPoly q) : IsGaussianRatPoly (p - q) := fun k ↦ by
  rw [Polynomial.coeff_sub]; exact (hp k).sub (hq k)

/-- Gaussian-rational polynomials are closed under multiplication. -/
theorem IsGaussianRatPoly.mul {p q : Polynomial ℂ} (hp : IsGaussianRatPoly p)
    (hq : IsGaussianRatPoly q) : IsGaussianRatPoly (p * q) := fun k ↦ by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_induction (fun x : ℕ × ℕ ↦ p.coeff x.1 * q.coeff x.2)
    (fun z ↦ isGaussianRat z) (fun _ _ ha hb ↦ ha.add hb) isGaussianRat_zero
    (fun x _ ↦ (hp x.1).mul (hq x.2))

/-- Gaussian-rational polynomials are closed under natural-number powers. -/
theorem IsGaussianRatPoly.pow {p : Polynomial ℂ} (hp : IsGaussianRatPoly p) (m : ℕ) :
    IsGaussianRatPoly (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => simpa [pow_succ] using IsGaussianRatPoly.mul ih hp

/-- Scaling a Gaussian-rational polynomial by a Gaussian rational preserves `IsGaussianRatPoly`.
-/
theorem IsGaussianRatPoly.C_mul {c : ℂ} (hc : isGaussianRat c) {p : Polynomial ℂ}
    (hp : IsGaussianRatPoly p) : IsGaussianRatPoly (Polynomial.C c * p) :=
  IsGaussianRatPoly.mul (isGaussianRatPoly_C_iff.mpr hc) hp

/-- Uniform polynomial approximation of any complex polynomial on a compact set `K ⊆ ℂ` by a
Gaussian-rational polynomial of no larger degree (and nonzero whenever `P ≠ 0`). -/
theorem exists_gaussianRat_polynomial_norm_sub_lt (P : Polynomial ℂ) {K : Set ℂ}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Polynomial ℂ, IsGaussianRatPoly Q ∧ Q.degree ≤ P.degree ∧
      Q.natDegree ≤ P.natDegree ∧ (P ≠ 0 → Q ≠ 0) ∧
      ∀ z ∈ K, ‖Q.eval z - P.eval z‖ < ε := by
  by_cases hP : P = 0
  · subst hP
    exact ⟨0, isGaussianRatPoly_zero, le_rfl, le_rfl, fun h ↦ absurd rfl h,
      fun z _ ↦ by simpa using hε⟩
  · obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max 1 R₀
    have hR1 : 1 ≤ R := le_max_left 1 R₀
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hK_R : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
      (by simpa [mem_closedBall, dist_eq_norm] using hKR₀ hz : ‖z‖ ≤ R₀).trans (le_max_right 1 R₀)
    let d : ℕ := P.natDegree
    let δ : ℝ := ε / ((d + 1 : ℝ) * R ^ d)
    have hδ_pos : 0 < δ := by positivity
    have hcoeff_approx : ∀ k : ℕ, ∃ q : ℂ, isGaussianRat q ∧
        ‖P.coeff k - q‖ < if k = d then min δ ‖P.coeff d‖ else δ := fun k ↦ by
      split_ifs with hkd
      · exact isGaussianRat_dense (P.coeff k)
          (lt_min hδ_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)))
      · exact isGaussianRat_dense (P.coeff k) hδ_pos
    choose q hq_rat hq_norm using hcoeff_approx
    let Q : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (q k) * Polynomial.X ^ k
    have hQ_coeff : ∀ m : ℕ, Q.coeff m = if m < d + 1 then q m else 0 := fun m ↦ by
      change Polynomial.lcoeff ℂ m
        (∑ k ∈ Finset.range (d + 1), Polynomial.C (q k) * Polynomial.X ^ k) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm : m < d + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [Ne.symm hbm]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbm : m ≠ b := fun h ↦ hm (h ▸ Finset.mem_range.mp hb)
        simp [hbm]
    have hQ_rat : IsGaussianRatPoly Q := fun m ↦ by
      rw [hQ_coeff m]; split_ifs; exacts [hq_rat m, isGaussianRat_zero]
    have hQ_natDeg : Q.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [hQ_coeff m, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hQ_deg : Q.degree ≤ P.degree :=
      (Polynomial.degree_le_natDegree).trans
        (by rw [Polynomial.degree_eq_natDegree hP]; exact WithBot.coe_le_coe.mpr hQ_natDeg)
    have hqd_ne : q d ≠ 0 := by
      have hd_lt := hq_norm d
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hd_lt
      intro hq0
      have := lt_of_lt_of_le hd_lt (min_le_right _ _)
      rw [hq0, sub_zero] at this
      exact lt_irrefl _ this
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
      have hc : Q.coeff d = 0 := by rw [hQ0]; simp
      rw [hQ_coeff d, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self d) h)] at hc
      exact hqd_ne hc
    have happrox : ∀ z ∈ K, ‖Q.eval z - P.eval z‖ < ε := fun z hz ↦ by
      have hzR : ‖z‖ ≤ R := hK_R z hz
      have hP_eval : P.eval z = ∑ k ∈ Finset.range (d + 1), P.coeff k * z ^ k := by
        rw [Polynomial.eval_eq_sum_range]
      have hQ_eval : Q.eval z = ∑ k ∈ Finset.range (d + 1), q k * z ^ k := by
        change (Polynomial.evalRingHom z)
          (∑ k ∈ Finset.range (d + 1), Polynomial.C (q k) * Polynomial.X ^ k) = _
        rw [map_sum]
        simp
      rw [hQ_eval, hP_eval, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          ‖q k * z ^ k - P.coeff k * z ^ k‖ < ε / (d + 1 : ℝ) := fun k hk ↦ by
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hzk : ‖z ^ k‖ ≤ R ^ d := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg z) hzR k).trans (pow_le_pow_right₀ hR1 hk_le)
        have hdiff_lt : ‖q k - P.coeff k‖ < δ := by
          rw [norm_sub_rev]
          have h := hq_norm k
          split_ifs at h
          · exact lt_of_lt_of_le h (min_le_left _ _)
          · exact h
        calc ‖q k * z ^ k - P.coeff k * z ^ k‖
            = ‖q k - P.coeff k‖ * ‖z ^ k‖ := by rw [← sub_mul, norm_mul]
          _ ≤ ‖q k - P.coeff k‖ * R ^ d := mul_le_mul_of_nonneg_left hzk (norm_nonneg _)
          _ < δ * R ^ d := mul_lt_mul_of_pos_right hdiff_lt (pow_pos hR_pos d)
          _ = ε / (d + 1 : ℝ) := by
              dsimp [δ]
              have hRd_ne : R ^ d ≠ 0 := (pow_pos hR_pos d).ne'
              have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hRd_ne, hd1_ne]
      calc ‖∑ k ∈ Finset.range (d + 1), (q k * z ^ k - P.coeff k * z ^ k)‖
          ≤ ∑ k ∈ Finset.range (d + 1), ‖q k * z ^ k - P.coeff k * z ^ k‖ := norm_sum_le _ _
        _ < ∑ _k ∈ Finset.range (d + 1), (ε / (d + 1 : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩ hterm
        _ = ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [hd1_ne]
    exact ⟨Q, hQ_rat, hQ_deg, hQ_natDeg, fun _ ↦ hQ_ne, happrox⟩

private noncomputable def gaussianRatPair {z : ℂ} (hz : isGaussianRat z) : ℚ × ℚ :=
  let h : ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * Complex.I := (isGaussianRat_def z).mp hz
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma gaussianRatPair_spec {z : ℂ} (hz : isGaussianRat z) :
    ((gaussianRatPair hz).1 : ℂ) + ((gaussianRatPair hz).2 : ℂ) * Complex.I = z := by
  let h : ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * Complex.I := (isGaussianRat_def z).mp hz
  exact (Classical.choose_spec (Classical.choose_spec h)).symm

/-- The set of Gaussian-rational complex polynomials $\mathbb{Q}_c[z]$ is countable. -/
theorem countable_isGaussianRatPoly :
    Countable { p : Polynomial ℂ // IsGaussianRatPoly p } := by
  let enc : { p : Polynomial ℂ // IsGaussianRatPoly p } → List (ℚ × ℚ) := fun p ↦
    List.ofFn fun i : Fin (p.1.natDegree + 1) ↦ gaussianRatPair (p.2 i)
  refine Function.Injective.countable (f := enc) fun p₁ p₂ h ↦ ?_
  have hlen : p₁.1.natDegree + 1 = p₂.1.natDegree + 1 := by
    have := congrArg List.length h
    simpa [enc] using this
  have hdeg : p₁.1.natDegree = p₂.1.natDegree := by omega
  apply Subtype.ext
  ext k
  by_cases hk : k ≤ p₁.1.natDegree
  · have hget := congrArg (fun l ↦ l[k]?) h
    have hk₁ : k < p₁.1.natDegree + 1 := Nat.lt_succ_of_le hk
    have hk₂ : k < p₂.1.natDegree + 1 := Nat.lt_succ_of_le (hdeg ▸ hk)
    simp only [enc, List.getElem?_ofFn, hk₁, hk₂, ↓reduceDIte] at hget
    have hpair : gaussianRatPair (p₁.2 k) = gaussianRatPair (p₂.2 k) := Option.some.inj hget
    rw [← gaussianRatPair_spec (p₁.2 k), ← gaussianRatPair_spec (p₂.2 k), hpair]
  · have hk₁ : p₁.1.natDegree < k := lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk₁,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk₁)]

/-! ### Polynomial Rational Curves, Coprimality, and Exterior Decay -/

/-- Dominant leading-coordinate degree condition for an `(n + 1)`-tuple of complex polynomials:
`p 0 ≠ 0` and `(p j.succ).degree < (p 0).degree` for every `j : Fin n`. -/
def IsDominantDegreeTuple {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : Prop :=
  p 0 ≠ 0 ∧ ∀ j : Fin n, (p j.succ).degree < (p 0).degree

/-- Unfolding lemma for `IsDominantDegreeTuple`. -/
theorem isDominantDegreeTuple_def {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    IsDominantDegreeTuple p ↔ p 0 ≠ 0 ∧ ∀ j : Fin n, (p j.succ).degree < (p 0).degree :=
  Iff.rfl

/-- The countable family $\mathscr{R}$ of `\eqref{R}`: polynomial tuples in $\mathbb{Q}_c[z]$
satisfying `IsDominantDegreeTuple`. -/
def IsRationalCurveTuple {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : Prop :=
  (∀ i, IsGaussianRatPoly (p i)) ∧ IsDominantDegreeTuple p

/-- Unfolding lemma for `IsRationalCurveTuple`. -/
theorem isRationalCurveTuple_def {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    IsRationalCurveTuple p ↔ (∀ i, IsGaussianRatPoly (p i)) ∧ IsDominantDegreeTuple p :=
  Iff.rfl

/-- The family $\mathscr{R}$ of Gaussian-rational polynomial curve tuples is countable for every
`n : ℕ`. -/
theorem countable_isRationalCurveTuple (n : ℕ) :
    Countable { p : Fin (n + 1) → Polynomial ℂ // IsRationalCurveTuple p } := by
  have : Countable { p : Polynomial ℂ // IsGaussianRatPoly p } := countable_isGaussianRatPoly
  let toTuple :
      { p : Fin (n + 1) → Polynomial ℂ // IsRationalCurveTuple p } →
        (Fin (n + 1) → { q : Polynomial ℂ // IsGaussianRatPoly q }) :=
    fun p i ↦ ⟨p.1 i, p.2.1 i⟩
  refine Function.Injective.countable (f := toTuple) fun p₁ p₂ h ↦ ?_
  apply Subtype.ext
  funext i
  exact congrArg (fun f ↦ (f i).1) h

/-- Global coprimality (no common zeros in $\mathbb{C}$) for a tuple of complex polynomials. -/
def isCoprimePolynomialTuple {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : Prop :=
  ∀ z : ℂ, ∃ j, (p j).eval z ≠ 0

/-- Unfolding lemma for `isCoprimePolynomialTuple`. -/
theorem isCoprimePolynomialTuple_def {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    isCoprimePolynomialTuple p ↔ ∀ z : ℂ, ∃ j, (p j).eval z ≠ 0 :=
  Iff.rfl

/-- Entire projective curve $z \mapsto [p_0(z) : \dots : p_n(z)] \in \mathbb{CP}^n$ associated to
a globally coprime polynomial tuple. -/
@[expose] noncomputable def ofHomogeneousPolyTuple {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ)
    (hp : isCoprimePolynomialTuple p) : ValueDistribution.EntireCurve n :=
  ValueDistribution.EntireCurve.ofHomogeneous (fun j z ↦ (p j).eval z)
    (fun j ↦ (p j).differentiable) ((isCoprimePolynomialTuple_def p).mp hp)

/-- Unfolding lemma for `ofHomogeneousPolyTuple`. -/
theorem ofHomogeneousPolyTuple_def {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ)
    (hp : isCoprimePolynomialTuple p) :
    ofHomogeneousPolyTuple p hp =
      ValueDistribution.EntireCurve.ofHomogeneous (fun j z ↦ (p j).eval z)
        (fun j ↦ (p j).differentiable) ((isCoprimePolynomialTuple_def p).mp hp) :=
  rfl

/-- Pointwise evaluation of `ofHomogeneousPolyTuple`. -/
@[simp]
theorem ofHomogeneousPolyTuple_apply {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ)
    (hp : isCoprimePolynomialTuple p) (z : ℂ) :
    ofHomogeneousPolyTuple p hp z =
      ValueDistribution.ofHomogeneous (fun j ↦ (p j).eval z)
        ((isCoprimePolynomialTuple_def p).mp hp z) :=
  rfl

/-- Reduced representation of `ofHomogeneousPolyTuple p hp` by the polynomial coordinate functions
themselves. -/
@[expose] noncomputable def reducedRepresentation_ofHomogeneousPolyTuple {n : ℕ}
    (p : Fin (n + 1) → Polynomial ℂ) (hp : isCoprimePolynomialTuple p) :
    ValueDistribution.ReducedRepresentation (ofHomogeneousPolyTuple p hp) where
  coords j z := (p j).eval z
  differentiable j := (p j).differentiable
  coprime := (isCoprimePolynomialTuple_def p).mp hp
  eq_ofHomogeneous _ := rfl

/-- Evaluation of the coordinate functions of `reducedRepresentation_ofHomogeneousPolyTuple`. -/
@[simp]
theorem reducedRepresentation_ofHomogeneousPolyTuple_coords {n : ℕ}
    (p : Fin (n + 1) → Polynomial ℂ) (hp : isCoprimePolynomialTuple p)
    (j : Fin (n + 1)) (z : ℂ) :
    (reducedRepresentation_ofHomogeneousPolyTuple p hp).coords j z = (p j).eval z :=
  rfl

/-- Away from zeros of `p 0`, `ofHomogeneousPolyTuple p hp z` equals the affine parametrization
`[1 : p₁(z)/p₀(z) : ... : pₙ(z)/p₀(z)]`. -/
theorem ofHomogeneousPolyTuple_eq_affineParam {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ)
    (hp : isCoprimePolynomialTuple p) {z : ℂ} (hz : (p 0).eval z ≠ 0) :
    ofHomogeneousPolyTuple p hp z =
      TauCeti.ComplexProjectiveSpace.affineParam 0
        (fun j ↦ (p j.succ).eval z / (p 0).eval z) := by
  have hvec :
      (fun i : Fin (n + 1) ↦ (p i).eval z) =
        (p 0).eval z •
          Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ (p j.succ).eval z / (p 0).eval z) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      exact (mul_div_cancel₀ _ hz).symm
  have hcop_smul :
      ∃ i, ((p 0).eval z •
        Fin.insertNth (α := fun _ ↦ ℂ) 0 1
          (fun j ↦ (p j.succ).eval z / (p 0).eval z)) i ≠ 0 := by
    simpa only [← hvec] using ((isCoprimePolynomialTuple_def p).mp hp z)
  rw [ofHomogeneousPolyTuple_apply,
    ← ValueDistribution.ofHomogeneous_insertNth_one 0
      (fun j ↦ (p j.succ).eval z / (p 0).eval z)]
  have hsmul :=
    ValueDistribution.ofHomogeneous_smul hz
      (v := Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun j ↦ (p j.succ).eval z / (p 0).eval z))
      ⟨0, by simp⟩ hcop_smul
  simpa only [← hvec] using hsmul

/-- Every quotient `q.eval z / p.eval z` of complex polynomials is meromorphic on `ℂ`. -/
theorem meromorphic_eval_div_eval (p q : Polynomial ℂ) :
    Meromorphic (fun z ↦ q.eval z / p.eval z) := fun z ↦
  (q.differentiable.analyticAt z).meromorphicAt.div
    (p.differentiable.analyticAt z).meromorphicAt

/-- Exterior lower bound `‖p.leadingCoeff‖ / 2 * ‖z‖ ^ p.natDegree ≤ ‖p.eval z‖` for large
`‖z‖` whenever `p ≠ 0`. -/
theorem exists_lower_bound_eval_of_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
  let d : ℕ := p.natDegree
  let S : ℝ := ∑ k ∈ Finset.range d, ‖p.coeff k‖
  let R : ℝ := max 1 (2 * S / ‖p.leadingCoeff‖)
  have ha_pos : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  refine ⟨R, le_max_left 1 _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz
  have hzS : 2 * S / ‖p.leadingCoeff‖ ≤ ‖z‖ := (le_max_right 1 _).trans hz
  have hsplit : p.eval z = p.leadingCoeff * z ^ d + ∑ k ∈ Finset.range d, p.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    dsimp [d]
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hnat0 : p.natDegree = 0 := hd0
    rw [hsplit, hnat0, hd0]
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
    linarith
  · have htail : ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (d - 1) := by
      calc ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range d, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ (d - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [norm_mul, norm_pow]
              have hk_lt : k < d := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (norm_nonneg _)
        _ = S * ‖z‖ ^ (d - 1) := by rw [← Finset.sum_mul]
    have hS_bound : S * ‖z‖ ^ (d - 1) ≤ (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ d := by
      have hS_le : S ≤ (‖p.leadingCoeff‖ / 2) * ‖z‖ := by
        rw [div_le_iff₀ ha_pos] at hzS; linarith
      have hpow : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      calc S * ‖z‖ ^ (d - 1)
          ≤ ((‖p.leadingCoeff‖ / 2) * ‖z‖) * ‖z‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hS_le (pow_nonneg (norm_nonneg z) (d - 1))
        _ = (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ d := by rw [hpow]; ring
    have hrev : ‖p.leadingCoeff * z ^ d‖ - ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖ ≤
        ‖p.eval z‖ := by
      rw [hsplit]
      simpa [sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le (p.leadingCoeff * z ^ d) (-(∑ k ∈ Finset.range d, p.coeff k * z ^ k))
    rw [norm_mul, norm_pow] at hrev
    linarith

/-- Polynomial upper bound `‖q.eval z‖ ≤ M * ‖z‖ ^ d` for `1 ≤ ‖z‖` whenever `q.natDegree ≤ d`.
-/
theorem exists_upper_bound_eval_of_natDegree_le (q : Polynomial ℂ) {d : ℕ}
    (hd : q.natDegree ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖q.eval z‖ ≤ M * ‖z‖ ^ d := by
  let M : ℝ := (∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖) + 1
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M, by linarith, fun z hz ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ * ‖z‖ ^ d := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, norm_pow]
          have hkd : k ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hd
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hkd) (norm_nonneg _)
    _ = (∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖) * ‖z‖ ^ d := by rw [← Finset.sum_mul]
    _ ≤ M * ‖z‖ ^ d :=
          mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (pow_nonneg (norm_nonneg z) d)

/-- Exterior meromorphicity, analyticity, nonvanishing of `p 0`, and `O(1 / ‖z‖)` decay for any
dominant-degree polynomial tuple `p`. -/
theorem exists_decay_bound_of_isDominantDegreeTuple {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℂ} (hp : IsDominantDegreeTuple p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ z : ℂ, δ < ‖z‖ → (p 0).eval z ≠ 0) ∧
      (∀ j : Fin n, Meromorphic (fun z ↦ (p j.succ).eval z / (p 0).eval z)) ∧
      (∀ j : Fin n, ∀ z : ℂ, δ < ‖z‖ →
        AnalyticAt ℂ (fun w ↦ (p j.succ).eval w / (p 0).eval w) z ∧
        ‖(p j.succ).eval z / (p 0).eval z‖ < C / ‖z‖) := by
  obtain ⟨hp0_ne, hdeg⟩ := hp
  obtain ⟨δ, hδ_ge, hlow⟩ := exists_lower_bound_eval_of_ne_zero hp0_ne
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one hδ_ge
  have ha_pos : 0 < ‖(p 0).leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0_ne)
  have hp0_nz : ∀ z : ℂ, δ < ‖z‖ → (p 0).eval z ≠ 0 := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := hδ_pos.trans hz
    have hlb : 0 < (‖(p 0).leadingCoeff‖ / 2) * ‖z‖ ^ (p 0).natDegree := by positivity
    exact norm_pos_iff.mp (lt_of_lt_of_le hlb (hlow z hz.le))
  have hex_upper : ∀ j : Fin n, ∃ M : ℝ, 0 < M ∧
      ∀ z : ℂ, δ < ‖z‖ → ‖(p j.succ).eval z / (p 0).eval z‖ ≤ M / ‖z‖ := fun j ↦ by
    rcases eq_or_ne (p j.succ) 0 with hj0 | hj_ne
    · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      have hz_pos : 0 < ‖z‖ := hδ_pos.trans hz
      simp only [hj0, Polynomial.eval_zero, zero_div, norm_zero]
      positivity
    · have hnat_lt : (p j.succ).natDegree < (p 0).natDegree := by
        have hlt := hdeg j
        rw [Polynomial.degree_eq_natDegree hj_ne, Polynomial.degree_eq_natDegree hp0_ne] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      obtain ⟨M₀, hM₀_pos, hup⟩ :=
        exists_upper_bound_eval_of_natDegree_le (p j.succ) (d := (p 0).natDegree - 1) (by omega)
      refine ⟨2 * M₀ / ‖(p 0).leadingCoeff‖, by positivity, fun z hz ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := hδ_ge.trans hz.le
      have hz_pos : 0 < ‖z‖ := hδ_pos.trans hz
      have hnum := hup z hz1
      have hden := hlow z hz.le
      have hden_pos : 0 < (‖(p 0).leadingCoeff‖ / 2) * ‖z‖ ^ (p 0).natDegree := by positivity
      have hpow : ‖z‖ ^ (p 0).natDegree = ‖z‖ ^ ((p 0).natDegree - 1) * ‖z‖ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [norm_div]
      calc ‖(p j.succ).eval z‖ / ‖(p 0).eval z‖
          ≤ (M₀ * ‖z‖ ^ ((p 0).natDegree - 1)) /
              ((‖(p 0).leadingCoeff‖ / 2) * ‖z‖ ^ (p 0).natDegree) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (2 * M₀ / ‖(p 0).leadingCoeff‖) / ‖z‖ := by
            rw [hpow]
            have hpow_ne : ‖z‖ ^ ((p 0).natDegree - 1) ≠ 0 := (pow_pos hz_pos _).ne'
            have ha_ne : ‖(p 0).leadingCoeff‖ ≠ 0 := ha_pos.ne'
            have hz_ne : ‖z‖ ≠ 0 := hz_pos.ne'
            field_simp [hpow_ne, ha_ne, hz_ne]
  choose M hM_pos hM_bound using hex_upper
  let fC : Option (Fin n) → ℝ := fun j ↦ match j with | none => 1 | some i => M i
  let C : ℝ := Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ fC + 1
  have hC_ge_one : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ fC :=
      Finset.le_sup' fC (Finset.mem_univ (none : Option (Fin n)))
    dsimp [C]; linarith
  refine ⟨δ, C, hδ_pos, lt_of_lt_of_le zero_lt_one hC_ge_one, hp0_nz,
    fun j ↦ meromorphic_eval_div_eval (p 0) (p j.succ), fun j z hz ↦ ⟨?_, ?_⟩⟩
  · exact ((p j.succ).differentiable.analyticAt z).div
      ((p 0).differentiable.analyticAt z) (hp0_nz z hz)
  · have hM_lt : M j < C := by
      have hle := Finset.le_sup' fC (Finset.mem_univ (some j))
      dsimp [C, fC] at hle ⊢; linarith
    exact lt_of_le_of_lt (hM_bound j z hz) (div_lt_div_of_pos_right hM_lt (hδ_pos.trans hz))

/-! ### Multi-Disc Filled Hull -/

private lemma dist_gt_add_of_disjoint_closedBall {x y : ℂ} {rx ry : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hdisj : Disjoint (closedBall x rx) (closedBall y ry)) :
    rx + ry < dist x y := by
  by_contra hle
  push Not at hle
  by_cases hxy : dist x y = 0
  · have hxeq : x = y := dist_eq_zero.mp hxy
    exact Set.disjoint_left.mp hdisj (mem_closedBall_self hrx)
      (by simpa [hxeq] using mem_closedBall_self (x := y) hry)
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    let t : ℝ := min 1 (rx / dist x y)
    have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hrx hd_pos.le)
    have ht1 : t ≤ 1 := min_le_left 1 _
    let z : ℂ := x + (t : ℂ) * (y - x)
    have hzx : dist z x ≤ rx := by
      rw [dist_eq_norm, show z - x = (t : ℂ) * (y - x) by simp [z], norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht0, norm_sub_rev, ← dist_eq_norm]
      calc t * dist x y ≤ (rx / dist x y) * dist x y :=
            mul_le_mul_of_nonneg_right (min_le_right 1 _) hd_pos.le
        _ = rx := div_mul_cancel₀ rx hd_pos.ne'
    have hzy : dist z y ≤ ry := by
      rw [dist_eq_norm, show z - y = ((t - 1 : ℝ) : ℂ) * (y - x) by
        simp only [z, Complex.ofReal_sub, Complex.ofReal_one]; ring]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht1),
        neg_sub, norm_sub_rev, ← dist_eq_norm]
      have hmin : min (dist x y) rx = t * dist x y := by
        dsimp [t]; rw [min_mul_of_nonneg _ _ hd_pos.le, one_mul, div_mul_cancel₀ rx hd_pos.ne']
      rw [sub_mul, one_mul, ← hmin]
      rcases le_or_gt (dist x y) rx with h | h
      · rw [min_eq_left h, sub_self]; exact hry
      · rw [min_eq_right h.le]; linarith
    exact Set.disjoint_left.mp hdisj (mem_closedBall.mpr hzx) (mem_closedBall.mpr hzy)

private lemma isPathConnected_compl_insert_closedBall {K : Set ℂ} (hK_conn : IsPathConnected Kᶜ)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hdisj : ∃ δ > 0, Disjoint (closedBall c₀ (r₀ + δ)) K) :
    IsPathConnected (closedBall c₀ r₀ ∪ K)ᶜ := by
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := hdisj
  let D : Set ℂ := closedBall c₀ r₀
  let S : Set ℂ := sphere c₀ (r₀ + δ / 2)
  have hS_sub : S ⊆ (D ∪ K)ᶜ := fun z hz hmem ↦ by
    rw [mem_sphere, dist_eq_norm] at hz
    rcases hmem with hzD | hzK
    · rw [mem_closedBall, dist_eq_norm] at hzD; linarith
    · exact Set.disjoint_left.mp hδ_disj (by rw [mem_closedBall, dist_eq_norm]; linarith) hzK
  let p₀ : ℂ := c₀ + ((r₀ + δ / 2 : ℝ) : ℂ)
  have hp₀_S : p₀ ∈ S := by
    rw [mem_sphere, dist_eq_norm, show p₀ - c₀ = ((r₀ + δ / 2 : ℝ) : ℂ) by simp [p₀],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hp₀_compl : p₀ ∈ (D ∪ K)ᶜ := hS_sub hp₀_S
  have hS_conn : IsPathConnected S := by
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    exact isPathConnected_sphere hrank c₀ (by linarith)
  have hjoin : ∀ x ∈ (D ∪ K)ᶜ, JoinedIn (D ∪ K)ᶜ x p₀ := fun x hx ↦ by
    have hxD : x ∉ D := fun h ↦ hx (Or.inl h)
    have hxK : x ∉ K := fun h ↦ hx (Or.inr h)
    have hx_gt : r₀ < dist x c₀ := by rw [mem_closedBall, not_le] at hxD; exact hxD
    by_cases hx_near : dist x c₀ < r₀ + δ / 2
    · have hnorm_pos : 0 < ‖x - c₀‖ := by rw [← dist_eq_norm]; linarith
      let u : ℂ := (‖x - c₀‖⁻¹ : ℝ) • (x - c₀)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      let p₁ : ℂ := c₀ + (r₀ + δ / 2) • u
      have hp₁_S : p₁ ∈ S := by
        rw [mem_sphere, dist_eq_norm, show p₁ - c₀ = (r₀ + δ / 2) • u by simp [p₁],
          norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
      let γfun : unitInterval → ℂ := fun t ↦
        c₀ + ((1 - (t : ℝ)) * ‖x - c₀‖ + (t : ℝ) * (r₀ + δ / 2)) • u
      have hγ₀ : γfun 0 = x := by
        change c₀ + ((1 - (0 : ℝ)) * ‖x - c₀‖ + (0 : ℝ) * (r₀ + δ / 2)) • u = x
        have hne : (‖x - c₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        dsimp [u]
        push_cast
        field_simp [hne]
        ring
      let γ : Path x p₁ := ⟨⟨γfun, by fun_prop⟩, hγ₀, by simp [γfun, p₁]⟩
      have hγ_mem : ∀ t : unitInterval, γ t ∈ (D ∪ K)ᶜ := fun t hmem ↦ by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        let rad : ℝ := (1 - (t : ℝ)) * ‖x - c₀‖ + (t : ℝ) * (r₀ + δ / 2)
        have h1 : r₀ < ‖x - c₀‖ := by simpa [dist_eq_norm] using hx_gt
        have h2 : ‖x - c₀‖ < r₀ + δ / 2 := by simpa [dist_eq_norm] using hx_near
        have hrad_gt : r₀ < rad := by dsimp [rad]; nlinarith
        have hrad_le : rad ≤ r₀ + δ / 2 := by dsimp [rad]; nlinarith
        have hdist : dist (γ t) c₀ = rad := by
          rw [dist_eq_norm, show γ t - c₀ = rad • u by simp [γ, γfun, rad],
            norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
        rcases hmem with hD | hK
        · rw [mem_closedBall] at hD; linarith
        · exact Set.disjoint_left.mp hδ_disj (by rw [mem_closedBall]; linarith) hK
      exact JoinedIn.trans ⟨γ, hγ_mem⟩
        ((hS_conn.joinedIn p₁ hp₁_S p₀ hp₀_S).mono hS_sub)
    · push Not at hx_near
      have hxp₀_K : JoinedIn Kᶜ x p₀ := hK_conn.joinedIn x hxK p₀ (fun h ↦ hp₀_compl (Or.inr h))
      let γ : Path x p₀ := hxp₀_K.somePath
      have hγ_K : ∀ t : unitInterval, γ t ∉ K := hxp₀_K.somePath_mem
      by_cases hhit : ∃ t : unitInterval, γ t ∈ D
      · let Tset : Set unitInterval := {t : unitInterval | γ t ∈ D}
        have hT_compact : IsCompact (Subtype.val '' Tset) :=
          (isClosed_closedBall.preimage γ.continuous).isCompact.image continuous_subtype_val
        have hT_ne : (Subtype.val '' Tset).Nonempty := by
          obtain ⟨t, ht⟩ := hhit; exact ⟨(t : ℝ), ⟨t, ht, rfl⟩⟩
        obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hT_compact.exists_isMinOn hT_ne continuousOn_id
        obtain ⟨u₀, hu₀D, rfl⟩ := ht₀_mem
        change γ u₀ ∈ D at hu₀D
        have hu₀_pos : 0 < (u₀ : ℝ) := by
          refine lt_of_le_of_ne u₀.2.1 (Ne.symm fun h0 ↦ ?_)
          have hu0_eq : u₀ = 0 := Subtype.ext h0
          rw [hu0_eq, γ.source] at hu₀D
          exact hxD hu₀D
        let φ : ℝ → ℝ := fun t ↦ dist (γ.extend t) c₀
        have hφ0 : r₀ + δ / 2 ≤ φ 0 := by simpa [φ, γ.extend_zero] using hx_near
        have hφt₀ : φ (u₀ : ℝ) ≤ r₀ := by
          simpa [φ, Path.extend_extends' γ u₀] using mem_closedBall.mp hu₀D
        obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' hu₀_pos.le
          ((γ.continuous_extend).dist continuous_const).continuousOn ⟨by linarith, hφ0⟩
        have hs₀_lt : s₀ < (u₀ : ℝ) :=
          lt_of_le_of_ne hs₀_mem.2 fun hEq ↦ by rw [hEq] at hs₀_eq; linarith
        let p₁ : ℂ := γ.extend s₀
        have hp₁_S : p₁ ∈ S := mem_sphere.mpr hs₀_eq
        let σfun : unitInterval → ℂ := fun t ↦ γ.extend ((t : ℝ) * s₀)
        let σ : Path x p₁ := ⟨⟨σfun,
          γ.continuous_extend.comp (continuous_subtype_val.mul continuous_const)⟩,
          by simp [σfun], by simp [σfun, p₁]⟩
        have hσ_mem : ∀ t : unitInterval, σ t ∈ (D ∪ K)ᶜ := fun t hmem ↦ by
          have ht_lt : (t : ℝ) * s₀ < (u₀ : ℝ) :=
            lt_of_le_of_lt (mul_le_of_le_one_left hs₀_mem.1 t.2.2) hs₀_lt
          have ht_unit : (t : ℝ) * s₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg t.2.1 hs₀_mem.1, ht_lt.le.trans u₀.2.2⟩
          let u : unitInterval := ⟨(t : ℝ) * s₀, ht_unit⟩
          change γ.extend ((t : ℝ) * s₀) ∈ D ∪ K at hmem
          rw [Path.extend_apply γ ht_unit] at hmem
          rcases hmem with hD | hK
          · have hu_min : (u₀ : ℝ) ≤ (u : ℝ) := ht₀_min ⟨u, hD, rfl⟩
            change (u₀ : ℝ) ≤ (t : ℝ) * s₀ at hu_min
            linarith
          · exact hγ_K u hK
        exact JoinedIn.trans ⟨σ, hσ_mem⟩
          ((hS_conn.joinedIn p₁ hp₁_S p₀ hp₀_S).mono hS_sub)
      · push Not at hhit
        exact ⟨γ, fun t hmem ↦ hmem.elim (hhit t) (hγ_K t)⟩
  exact ⟨p₀, hp₀_compl, fun y hy ↦ (hjoin y hy).symm⟩

/-- The complement in `ℂ` of a finite union of pairwise disjoint closed balls is path-connected.
-/
theorem isPathConnected_compl_biUnion_closedBall {ι : Type*}
    (I : Finset ι) (c : ι → ℂ) (r : ι → ℝ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    IsPathConnected (⋃ i ∈ I, closedBall (c i) (r i))ᶜ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (isPathConnected_univ (X := ℂ))
  | @insert i₀ s hi₀ ih =>
    have ih_conn := ih fun i hi j hj hij ↦
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hset : (⋃ i ∈ insert i₀ s, closedBall (c i) (r i)) =
        closedBall (c i₀) (r i₀) ∪ ⋃ i ∈ s, closedBall (c i) (r i) := by
      ext z; simp [Finset.mem_insert]
    rw [hset]
    by_cases hr₀ : r i₀ < 0
    · simpa [closedBall_eq_empty.mpr hr₀] using ih_conn
    · push Not at hr₀
      have hδ_disj : ∃ δ > 0,
          Disjoint (closedBall (c i₀) (r i₀ + δ)) (⋃ i ∈ s, closedBall (c i) (r i)) := by
        have h_each : ∀ i ∈ s, ∃ δ > 0,
            Disjoint (closedBall (c i₀) (r i₀ + δ)) (closedBall (c i) (r i)) := fun i hi ↦ by
          by_cases hri : r i < 0
          · exact ⟨1, zero_lt_one, by rw [closedBall_eq_empty.mpr hri]; exact disjoint_empty _⟩
          · push Not at hri
            have hdist := dist_gt_add_of_disjoint_closedBall hr₀ hri
              (hdisj i₀ (Finset.mem_insert_self i₀ s) i (Finset.mem_insert_of_mem hi)
                fun h ↦ hi₀ (h ▸ hi))
            let δi : ℝ := (dist (c i₀) (c i) - r i₀ - r i) / 2
            refine ⟨δi, by dsimp [δi]; linarith, Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
            rw [mem_closedBall] at hz₁ hz₂
            have htri := dist_triangle (c i₀) z (c i)
            rw [dist_comm (c i₀) z] at htri
            dsimp [δi] at hz₁; linarith
        by_cases hs_empty : s = ∅
        · subst hs_empty; exact ⟨1, zero_lt_one, by simp⟩
        · choose δfun hδ_pos hδ_disj using fun i (hi : i ∈ s) ↦ h_each i hi
          let imgs : Finset ℝ := s.attach.image (fun x ↦ δfun x.1 x.2)
          have himgs_ne : imgs.Nonempty := by
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs_empty
            exact ⟨δfun x hx, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
          let δ : ℝ := imgs.min' himgs_ne
          have hδ_pos' : 0 < δ := by
            rw [Finset.lt_min'_iff]
            intro y hy
            obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp hy
            exact hδ_pos x hx
          refine ⟨δ, hδ_pos', Set.disjoint_iUnion₂_right.mpr fun i hi ↦ ?_⟩
          have hδ_le :=
            Finset.min'_le imgs _ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
          exact (hδ_disj i hi).mono_left (closedBall_subset_closedBall (by linarith))
      exact isPathConnected_compl_insert_closedBall ih_conn hr₀ hδ_disj

/-- Filling holes in a finite union of pairwise disjoint closed balls in `ℂ` leaves the union
unchanged:
`TauCeti.filledHull (⋃ i ∈ I, closedBall (c i) (r i)) = ⋃ i ∈ I, closedBall (c i) (r i)`. -/
theorem filledHull_biUnion_closedBall_eq_self {ι : Type*}
    (I : Finset ι) (c : ι → ℂ) (r : ι → ℝ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    TauCeti.filledHull (⋃ i ∈ I, closedBall (c i) (r i)) =
      ⋃ i ∈ I, closedBall (c i) (r i) := by
  let K : Set ℂ := ⋃ i ∈ I, closedBall (c i) (r i)
  have hK_conn : IsPreconnected Kᶜ :=
    (isPathConnected_compl_biUnion_closedBall I c r hdisj).isConnected.isPreconnected
  have hK_bdd : Bornology.IsBounded K :=
    (I.isCompact_biUnion fun i _ ↦ isCompact_closedBall (c i) (r i)).isBounded
  have hK_unbdd : ¬ Bornology.IsBounded Kᶜ := fun hb ↦ by
    obtain ⟨R₁, hR₁⟩ := hK_bdd.subset_closedBall (0 : ℂ)
    obtain ⟨R₂, hR₂⟩ := hb.subset_closedBall (0 : ℂ)
    let R : ℝ := max 0 (max R₁ R₂) + 1
    let z : ℂ := (R : ℂ)
    have hz_norm : ‖z‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hzK : z ∈ K
    · have hmem := hR₁ hzK
      rw [mem_closedBall, dist_zero_right, hz_norm] at hmem
      dsimp [R] at hmem
      linarith [le_max_left R₁ R₂, le_max_right (0 : ℝ) (max R₁ R₂)]
    · have hmem := hR₂ hzK
      rw [mem_closedBall, dist_zero_right, hz_norm] at hmem
      dsimp [R] at hmem
      linarith [le_max_right R₁ R₂, le_max_right (0 : ℝ) (max R₁ R₂)]
  exact TauCeti.filledHull_eq_self hK_conn hK_unbdd

/-! ### Lemma 2.1 and Multi-Disc Runge Approximation -/

private theorem exists_rationalCurveTuple_approx_on_filledHull {n : ℕ}
    {K U : Set ℂ} (hK : IsCompact K) (hK_fill : TauCeti.filledHull K = K)
    (hU : IsOpen U) (hKU : K ⊆ U) {g : Fin (n + 1) → ℂ → ℂ}
    (hg_diff : ∀ j, DifferentiableOn ℂ (g j) U)
    (hg_norm : ∀ z ∈ K, 1 ≤ ∑ j, ‖g j z‖ ^ 2)
    (hg0 : ∀ z ∈ K, ∃ j, g j z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin (n + 1) → Polynomial ℂ,
      IsRationalCurveTuple p ∧ (1 ≤ n → 1 ≤ (p 0).natDegree) ∧
      ∃ hp : isCoprimePolynomialTuple p,
        ∀ z (hz : z ∈ K),
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (ofHomogeneousPolyTuple p hp z)
            (ValueDistribution.ofHomogeneous (fun j ↦ g j z) (hg0 z hz)) < ε := by
  cases n with
  | zero =>
    let p : Fin 1 → Polynomial ℂ := fun _ ↦ 1
    have hp_rat : IsRationalCurveTuple p :=
      ⟨fun _ ↦ isGaussianRatPoly_one, one_ne_zero, fun j ↦ j.elim0⟩
    have hp_cop : isCoprimePolynomialTuple p := fun _ ↦ ⟨0, by simp [p]⟩
    refine ⟨p, hp_rat, fun h ↦ absurd h (by norm_num), hp_cop, fun z hz ↦ ?_⟩
    rw [Subsingleton.elim (ofHomogeneousPolyTuple p hp_cop z)
      (ValueDistribution.ofHomogeneous (fun j ↦ g j z) (hg0 z hz)),
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self]
    exact hε
  | succ m =>
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · let p : Fin (m + 2) → Polynomial ℂ := Fin.cases Polynomial.X (fun _ ↦ 1)
      have hp_rat : IsRationalCurveTuple p :=
        ⟨Fin.cases isGaussianRatPoly_X (fun _ ↦ isGaussianRatPoly_one), by simp [p], fun j ↦ by
          simp [p]⟩
      have hp_cop : isCoprimePolynomialTuple p := fun _ ↦
        ⟨1, by dsimp [p]; rw [← Fin.succ_zero_eq_one, Fin.cases_succ]; simp⟩
      exact ⟨p, hp_rat, fun _ ↦ by simp [p], hp_cop, fun _ hz ↦ False.elim hz⟩
    · let μ : ℝ := min (1 / 2) (ε / (Real.pi + 1)) / Real.sqrt ((m + 1 : ℕ) + 1)
      have hμ_pos : 0 < μ := div_pos
        (lt_min (by norm_num) (div_pos hε (by linarith [Real.pi_pos])))
        (Real.sqrt_pos.mpr (by positivity))
      have hrunge : ∀ j : Fin (m + 2), ∃ q : Polynomial ℂ,
          ∀ z ∈ K, ‖g j z - q.eval z‖ < μ / 6 := fun j ↦
        Complex.runge_polynomial_approx hK hK_fill hU hKU (hg_diff j) (by positivity)
      choose q hq_approx using hrunge
      have hrat : ∀ j : Fin (m + 2), ∃ r : Polynomial ℂ, IsGaussianRatPoly r ∧
          ∀ z ∈ K, ‖r.eval z - (q j).eval z‖ < μ / 6 := fun j ↦ by
        obtain ⟨r, hr_rat, -, -, -, hr_approx⟩ :=
          exists_gaussianRat_polynomial_norm_sub_lt (q j) hK (show 0 < μ / 6 by positivity)
        exact ⟨r, hr_rat, hr_approx⟩
      choose r hr_rat hr_approx using hrat
      obtain ⟨c₀, hc₀_rat, hc₀_norm, hc₀_nmem⟩ :=
        exists_isGaussianRat_norm_lt_notMem_finset ({0} : Finset ℂ) (show 0 < μ / 6 by positivity)
      have hc₀_ne : c₀ ≠ 0 := by simpa using hc₀_nmem
      let p₀₁ : Polynomial ℂ := if r 0 = 0 then Polynomial.C c₀ else r 0
      have hp₀₁_ne : p₀₁ ≠ 0 := by
        dsimp [p₀₁]; split_ifs with h0; exacts [Polynomial.C_ne_zero.mpr hc₀_ne, h0]
      have hp₀₁_rat : IsGaussianRatPoly p₀₁ := by
        dsimp [p₀₁]; split_ifs; exacts [isGaussianRatPoly_C_iff.mpr hc₀_rat, hr_rat 0]
      have hp₀₁_approx : ∀ z ∈ K, ‖p₀₁.eval z - g 0 z‖ < μ / 2 := fun z hz ↦ by
        dsimp [p₀₁]
        split_ifs with h0
        · have h1 := hr_approx 0 z hz
          have h2 := hq_approx 0 z hz
          rw [h0, Polynomial.eval_zero, zero_sub, norm_neg] at h1
          rw [Polynomial.eval_C]
          have heq : c₀ - g 0 z = -((g 0 z - (q 0).eval z) + (q 0).eval z) + c₀ := by ring
          calc ‖c₀ - g 0 z‖
              ≤ ‖-((g 0 z - (q 0).eval z) + (q 0).eval z)‖ + ‖c₀‖ := by
                rw [heq]; exact norm_add_le _ _
            _ = ‖(g 0 z - (q 0).eval z) + (q 0).eval z‖ + ‖c₀‖ := by rw [norm_neg]
            _ ≤ ‖g 0 z - (q 0).eval z‖ + ‖(q 0).eval z‖ + ‖c₀‖ := by
                have htri := norm_add_le (g 0 z - (q 0).eval z) ((q 0).eval z)
                linarith
            _ < μ / 6 + μ / 6 + μ / 6 := add_lt_add (add_lt_add h2 h1) hc₀_norm
            _ = μ / 2 := by ring
        · have h1 := hr_approx 0 z hz
          have h2 : ‖(q 0).eval z - g 0 z‖ < μ / 6 := by rw [norm_sub_rev]; exact hq_approx 0 z hz
          calc ‖(r 0).eval z - g 0 z‖
              ≤ ‖(r 0).eval z - (q 0).eval z‖ + ‖(q 0).eval z - g 0 z‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < μ / 6 + μ / 6 := add_lt_add h1 h2
            _ < μ / 2 := by linarith
      let D : ℕ := Finset.univ.sup (fun j : Fin (m + 1) ↦ (r j.succ).natDegree)
      let Q : ℕ := D + 1
      obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let R : ℝ := max 1 R₀
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
      have hK_R : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
        (by simpa [mem_closedBall, dist_eq_norm] using hKR₀ hz : ‖z‖ ≤ R₀).trans
          (le_max_right 1 R₀)
      obtain ⟨z_max, -, hz_max⟩ := hK.exists_isMaxOn hK_ne p₀₁.continuous.norm.continuousOn
      let B : ℝ := ‖p₀₁.eval z_max‖ + 1
      have hB_pos : 0 < B := by linarith [norm_nonneg (p₀₁.eval z_max)]
      have hp₀₁_bound : ∀ z ∈ K, ‖p₀₁.eval z‖ ≤ B := fun z hz ↦ by
        have hle : ‖p₀₁.eval z‖ ≤ ‖p₀₁.eval z_max‖ := hz_max hz
        dsimp [B]; linarith
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (max R (2 * B * R * Q * (2 : ℝ) ^ Q / μ))
      have hR_lt_M : R < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
      have hM_pos : (0 : ℝ) < M := hR_pos.trans hR_lt_M
      have hM_ge1 : 1 ≤ M := by
        have : (1 : ℝ) < M := lt_of_le_of_lt (le_max_left 1 R₀) hR_lt_M
        exact_mod_cast this.le
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let boost : Polynomial ℂ :=
        Polynomial.C ((M : ℂ) ^ Q)⁻¹ * (Polynomial.X + Polynomial.C (M : ℂ)) ^ Q
      let p₀ : Polynomial ℂ := p₀₁ * boost
      have hboost_ne : boost ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (pow_ne_zero Q hM_ne)))
          ((Polynomial.monic_X_add_C (M : ℂ)).pow Q).ne_zero
      have hp₀_ne : p₀ ≠ 0 := mul_ne_zero hp₀₁_ne hboost_ne
      have hp₀_natDeg : p₀.natDegree = p₀₁.natDegree + Q := by
        have hlc := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀₁_ne)
          (Polynomial.leadingCoeff_ne_zero.mpr hboost_ne)
        rw [Polynomial.natDegree_mul' hlc]
        dsimp [boost]
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero Q hM_ne)),
          Polynomial.natDegree_pow_X_add_C]
      have hp₀_rat : IsGaussianRatPoly p₀ :=
        IsGaussianRatPoly.mul hp₀₁_rat
          (IsGaussianRatPoly.C_mul ((isGaussianRat_natCast M).pow Q).inv
            (IsGaussianRatPoly.pow
              (IsGaussianRatPoly.add isGaussianRatPoly_X
                (isGaussianRatPoly_C_iff.mpr (isGaussianRat_natCast M))) Q))
      have hp₀_boost_eval : ∀ z : ℂ, p₀.eval z = p₀₁.eval z * (1 + z / (M : ℂ)) ^ Q :=
        fun z ↦ by
          simp only [p₀, boost, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X]
          have hpow_div : ((M : ℂ) ^ Q)⁻¹ * (z + (M : ℂ)) ^ Q = (1 + z / (M : ℂ)) ^ Q := by
            rw [inv_mul_eq_div, ← div_pow]
            congr 1; field_simp [hM_ne]; ring
          rw [hpow_div]
      have hp₀_approx : ∀ z ∈ K, ‖p₀.eval z - g 0 z‖ < μ := fun z hz ↦ by
        let w : ℂ := z / (M : ℂ)
        have hzR := hK_R z hz
        have hw_le1 : ‖w‖ ≤ 1 := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_one_of_le₀ (hzR.trans hR_lt_M.le) hM_pos.le
        have hw_le_R : ‖w‖ ≤ R / (M : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hzR hM_pos.le
        have h1w_le2 : ‖1 + w‖ ≤ 2 :=
          (norm_add_le 1 w).trans (by simp only [norm_one]; linarith)
        have hgeom : (1 + w) ^ Q - 1 = (∑ i ∈ Finset.range Q, (1 + w) ^ i) * w := by
          have h := geom_sum_mul_add w Q; rw [add_comm w 1] at h; linear_combination -h
        have hsum_le : ‖∑ i ∈ Finset.range Q, (1 + w) ^ i‖ ≤ (Q : ℝ) * (2 : ℝ) ^ Q := by
          calc ‖∑ i ∈ Finset.range Q, (1 + w) ^ i‖
              ≤ ∑ i ∈ Finset.range Q, ‖(1 + w) ^ i‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ Finset.range Q, (2 : ℝ) ^ Q := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [norm_pow]
                exact (pow_le_pow_left₀ (norm_nonneg _) h1w_le2 i).trans
                  (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
            _ = (Q : ℝ) * (2 : ℝ) ^ Q := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hboost_err : ‖(1 + w) ^ Q - 1‖ ≤ (R / (M : ℝ)) * ((Q : ℝ) * (2 : ℝ) ^ Q) := by
          rw [hgeom, norm_mul, mul_comm]
          exact mul_le_mul hw_le_R hsum_le (norm_nonneg _) (by positivity)
        have hdiff_M : (2 * B * R * Q * (2 : ℝ) ^ Q / μ) < (M : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hM_gt
        have hp₀_diff : ‖p₀.eval z - p₀₁.eval z‖ < μ / 2 := calc
          ‖p₀.eval z - p₀₁.eval z‖ = ‖p₀₁.eval z‖ * ‖(1 + w) ^ Q - 1‖ := by
            rw [hp₀_boost_eval z, ← norm_mul]; congr 1; ring
          _ ≤ B * ((R / (M : ℝ)) * ((Q : ℝ) * (2 : ℝ) ^ Q)) :=
            mul_le_mul (hp₀₁_bound z hz) hboost_err (norm_nonneg _) hB_pos.le
          _ = (B * R * Q * (2 : ℝ) ^ Q) / (M : ℝ) := by ring
          _ < μ / 2 := by
            rw [div_lt_iff₀ hM_pos]
            rw [div_lt_iff₀ hμ_pos] at hdiff_M
            linarith
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
          (by linarith [hp₀₁_approx z hz])
      let S : Finset ℂ := p₀.roots.toFinset.image (fun z ↦ -((r (0 : Fin (m + 1)).succ).eval z))
      obtain ⟨c, hc_rat, hc_norm, hc_nmem⟩ :=
        exists_isGaussianRat_norm_lt_notMem_finset S (show 0 < μ / 3 by positivity)
      let p : Fin (m + 2) → Polynomial ℂ :=
        Fin.cases p₀ (fun j ↦ if j = 0 then r j.succ + Polynomial.C c else r j.succ)
      have hp_gauss : ∀ i : Fin (m + 2), IsGaussianRatPoly (p i) :=
        Fin.cases hp₀_rat fun j ↦ by
          dsimp [p]; split_ifs
          · exact IsGaussianRatPoly.add (hr_rat j.succ) (isGaussianRatPoly_C_iff.mpr hc_rat)
          · exact hr_rat j.succ
      have hp_dom : IsDominantDegreeTuple p := by
        refine ⟨hp₀_ne, fun j ↦ ?_⟩
        have hnat_lt : (p j.succ).natDegree < p₀.natDegree := by
          have hle_D : (r j.succ).natDegree ≤ D :=
            Finset.le_sup (f := fun i : Fin (m + 1) ↦ (r i.succ).natDegree)
              (Finset.mem_univ j)
          dsimp [p]; split_ifs
          · rw [Polynomial.natDegree_add_C]; omega
          · omega
        refine (Polynomial.degree_le_natDegree).trans_lt ?_
        have hp0_eq : p 0 = p₀ := rfl
        rw [hp0_eq, Polynomial.degree_eq_natDegree hp₀_ne]
        exact WithBot.coe_lt_coe.mpr hnat_lt
      have hp_rat : IsRationalCurveTuple p := ⟨hp_gauss, hp_dom⟩
      have hp_deg : 1 ≤ (p 0).natDegree := by change 1 ≤ p₀.natDegree; omega
      have hp_cop : isCoprimePolynomialTuple p := fun z ↦ by
        by_cases hz0 : p₀.eval z = 0
        · refine ⟨(0 : Fin (m + 1)).succ, ?_⟩
          have hz_roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hz0)
          have hmemS : -((r (0 : Fin (m + 1)).succ).eval z) ∈ S :=
            Finset.mem_image.mpr ⟨z, hz_roots, rfl⟩
          have hne_neg : c ≠ -((r (0 : Fin (m + 1)).succ).eval z) := fun h ↦ hc_nmem (h ▸ hmemS)
          change (r (0 : Fin (m + 1)).succ + Polynomial.C c).eval z ≠ 0
          rw [Polynomial.eval_add, Polynomial.eval_C]
          exact fun hzero ↦ hne_neg (eq_neg_of_add_eq_zero_right hzero)
        · exact ⟨0, hz0⟩
      refine ⟨p, hp_rat, fun _ ↦ hp_deg, hp_cop, fun z hz ↦ ?_⟩
      have hcoord_lt : ∀ i : Fin (m + 2), ‖(p i).eval z - g i z‖ < μ :=
        Fin.cases (hp₀_approx z hz) fun j ↦ by
          have h1 := hr_approx j.succ z hz
          have h2 : ‖(q j.succ).eval z - g j.succ z‖ < μ / 6 := by
            rw [norm_sub_rev]; exact hq_approx j.succ z hz
          dsimp [p]; split_ifs
          · calc ‖(r j.succ + Polynomial.C c).eval z - g j.succ z‖
                = ‖((r j.succ).eval z - (q j.succ).eval z) +
                    ((q j.succ).eval z - g j.succ z) + c‖ := by
                  simp only [Polynomial.eval_add, Polynomial.eval_C]; ring_nf
              _ ≤ ‖(r j.succ).eval z - (q j.succ).eval z‖ +
                    ‖(q j.succ).eval z - g j.succ z‖ + ‖c‖ := by
                  have htri₁ := norm_add_le
                    (((r j.succ).eval z - (q j.succ).eval z) +
                      ((q j.succ).eval z - g j.succ z)) c
                  have htri₂ := norm_add_le
                    ((r j.succ).eval z - (q j.succ).eval z) ((q j.succ).eval z - g j.succ z)
                  linarith
              _ < μ / 6 + μ / 6 + μ / 3 := add_lt_add (add_lt_add h1 h2) hc_norm
              _ < μ := by linarith
          · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)
      rw [ofHomogeneousPolyTuple_apply, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
      exact ValueDistribution.fubiniStudyDist_ofHomogeneous_lt (hg_norm z hz) hε hcoord_lt
        (hg0 z hz) ((isCoprimePolynomialTuple_def p).mp hp_cop z)

private lemma filledHull_closedBall_eq_self (c : ℂ) (r : ℝ) :
    TauCeti.filledHull (closedBall c r) = closedBall c r := by
  have h := filledHull_biUnion_closedBall_eq_self ({()} : Finset Unit) (fun _ ↦ c) (fun _ ↦ r)
    (fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij)
  have huniv : (⋃ _i ∈ ({()} : Finset Unit), closedBall c r) = closedBall c r := by
    ext z; simp
  rwa [huniv] at h

/-- Lemma 2.1 in $\mathscr{R}$: any entire curve $f : \mathbb{C} \to
\mathbb{CP}^n$ can be uniformly approximated on any closed disc $\overline{\mathbb{D}_N}$ by
a globally coprime rational curve in $\mathscr{R}$ (with $\deg p_0 \ge 1$ when $1 \le n$). -/
theorem runge_gaussianRat_approx {n : ℕ} (f : ValueDistribution.EntireCurve n)
    {ε : ℝ} (hε : 0 < ε) (N : ℝ) :
    ∃ p : Fin (n + 1) → Polynomial ℂ,
      IsRationalCurveTuple p ∧ (1 ≤ n → 1 ≤ (p 0).natDegree) ∧
      ∃ hp : isCoprimePolynomialTuple p,
        ∀ z ∈ closedBall (0 : ℂ) N,
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (ofHomogeneousPolyTuple p hp z) (f z) < ε := by
  obtain ⟨rep⟩ := ValueDistribution.exists_reducedRepresentation f
  obtain ⟨rep', hrep'_norm⟩ := rep.exists_rescaledOnClosedBall N
  obtain ⟨p, hp_rat, hp_deg, hp_cop, happrox⟩ :=
    exists_rationalCurveTuple_approx_on_filledHull (isCompact_closedBall (0 : ℂ) N)
      (filledHull_closedBall_eq_self (0 : ℂ) N) isOpen_univ (subset_univ _)
      (fun j ↦ (rep'.differentiable j).differentiableOn) hrep'_norm (fun z _ ↦ rep'.coprime z) hε
  refine ⟨p, hp_rat, hp_deg, hp_cop, fun z hz ↦ ?_⟩
  have hdist := happrox z hz
  rwa [← rep'.eq_ofHomogeneous z] at hdist

/-- Lemma 2.1: any entire curve $f : \mathbb{C} \to \mathbb{CP}^n$ can
be uniformly approximated on any closed disc $\overline{\mathbb{D}_N}$ by a globally coprime
dominant-degree polynomial curve $[p_0 : \dots : p_n]$. -/
theorem runge_approx {n : ℕ} (f : ValueDistribution.EntireCurve n)
    {ε : ℝ} (hε : 0 < ε) (N : ℝ) :
    ∃ p : Fin (n + 1) → Polynomial ℂ,
      IsDominantDegreeTuple p ∧ (1 ≤ n → 1 ≤ (p 0).natDegree) ∧
      ∃ hp : isCoprimePolynomialTuple p,
        ∀ z ∈ closedBall (0 : ℂ) N,
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (ofHomogeneousPolyTuple p hp z) (f z) < ε := by
  obtain ⟨p, hp_rat, hp_deg, hp_cop, happrox⟩ := runge_gaussianRat_approx f hε N
  exact ⟨p, hp_rat.2, hp_deg, hp_cop, happrox⟩

/-- Simultaneous multi-disc Runge approximation in $\mathscr{R}$: given finitely many pairwise
disjoint closed discs $\overline{\mathbb{D}(c_i, r_i)}$ (`i ∈ I`) and target entire curves
`f i`, there exists a single globally coprime curve in $\mathscr{R}$ approximating each `f i`
within `ε` on $\overline{\mathbb{D}(c_i, r_i)}$. -/
theorem multiDisc_runge_gaussianRat_approx {n : ℕ} {ι : Type*}
    (I : Finset ι) (c : ι → ℂ) (r : ι → ℝ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (f : ι → ValueDistribution.EntireCurve n) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin (n + 1) → Polynomial ℂ,
      IsRationalCurveTuple p ∧ (1 ≤ n → 1 ≤ (p 0).natDegree) ∧
      ∃ hp : isCoprimePolynomialTuple p,
        ∀ i ∈ I, ∀ z ∈ closedBall (c i) (r i),
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (ofHomogeneousPolyTuple p hp z) (f i z) < ε := by
  classical
  let I' : Finset ι := I.filter (fun i ↦ 0 ≤ r i)
  let K : Set ℂ := ⋃ i ∈ I', closedBall (c i) (r i)
  have hdisj' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j →
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := fun i hi j hj hij ↦
    hdisj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  have hK_fill : TauCeti.filledHull K = K :=
    filledHull_biUnion_closedBall_eq_self I' c r hdisj'
  have hK_cpt : IsCompact K := I'.isCompact_biUnion fun i _ ↦ isCompact_closedBall (c i) (r i)
  have hδ_exists : ∃ δ > 0, ∀ i ∈ I', ∀ j ∈ I', i ≠ j →
      Disjoint (ball (c i) (r i + δ)) (ball (c j) (r j + δ)) := by
    let pairs : Finset (ι × ι) := (I'.product I').filter (fun p ↦ p.1 ≠ p.2)
    by_cases hpairs : pairs.Nonempty
    · let gap : ι × ι → ℝ := fun pq ↦ (dist (c pq.1) (c pq.2) - r pq.1 - r pq.2) / 3
      have hgap_pos : ∀ pq ∈ pairs, 0 < gap pq := fun pq hpq ↦ by
        obtain ⟨hpq_prod, hpq_ne⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpq_prod
        have hdist := dist_gt_add_of_disjoint_closedBall (Finset.mem_filter.mp hp1).2
          (Finset.mem_filter.mp hp2).2 (hdisj' pq.1 hp1 pq.2 hp2 hpq_ne)
        dsimp [gap]; linarith
      let gaps : Finset ℝ := pairs.image gap
      let δ : ℝ := gaps.min' (hpairs.image gap)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hy; exact hgap_pos pq hpq
      refine ⟨δ, hδ_pos, fun i hi j hj hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
      have hmem : (i, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
      have hδ_le := Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩)
      rw [mem_ball] at hzi hzj
      have htri := dist_triangle (c i) z (c j)
      rw [dist_comm (c i) z] at htri
      dsimp [gap] at hδ_le; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hpairs
      refine ⟨1, zero_lt_one, fun i hi j hj hij ↦ False.elim ?_⟩
      have hmem : (i, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
      rw [hpairs] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨δ, hδ_pos, hball_disj⟩ := hδ_exists
  have hrep_exists : ∀ i : ι, ∃ rep : ValueDistribution.ReducedRepresentation (f i),
      ∀ z ∈ closedBall (c i) (r i), 1 ≤ ∑ j, ‖rep.coords j z‖ ^ 2 := fun i ↦ by
    obtain ⟨rep⟩ := ValueDistribution.exists_reducedRepresentation (f i)
    obtain ⟨rep', hrep'⟩ := rep.exists_rescaledOnClosedBall (‖c i‖ + r i)
    refine ⟨rep', fun z hz ↦ hrep' z ?_⟩
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - c i) + c i‖ := by ring_nf
      _ ≤ ‖z - c i‖ + ‖c i‖ := norm_add_le _ _
      _ ≤ ‖c i‖ + r i := by linarith
  choose reps hreps using hrep_exists
  let U : Set ℂ := ⋃ i ∈ I', ball (c i) (r i + δ)
  have hKU : K ⊆ U := fun z hz ↦ by
    simp only [K, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨i, hi, by rw [mem_ball]; rw [mem_closedBall] at hzi; linarith⟩
  let g : Fin (n + 1) → ℂ → ℂ := fun j z ↦
    if h : ∃ i ∈ I', z ∈ ball (c i) (r i + δ) then (reps h.choose).coords j z else 0
  have hg_eq_on : ∀ i ∈ I', ∀ j : Fin (n + 1), ∀ z ∈ ball (c i) (r i + δ),
      g j z = (reps i).coords j z := fun i hi j z hz ↦ by
    dsimp [g]
    split_ifs with hex
    · have huniq : hex.choose = i := by
        by_contra hne
        have hk_mem := hex.choose_spec
        exact Set.disjoint_left.mp (hball_disj hex.choose hk_mem.1 i hi hne) hk_mem.2 hz
      rw [huniq]
    · exact absurd ⟨i, hi, hz⟩ hex
  have hg_diff : ∀ j : Fin (n + 1), DifferentiableOn ℂ (g j) U := fun j z hz ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    have hloc := (reps i).differentiable j z
    have hcongr : g j =ᶠ[𝓝 z] (reps i).coords j := by
      filter_upwards [isOpen_ball.mem_nhds hzi] with w hw
      exact hg_eq_on i hi j w hw
    exact (hloc.congr_of_eventuallyEq hcongr).differentiableWithinAt
  have hg_norm : ∀ z ∈ K, 1 ≤ ∑ j, ‖g j z‖ ^ 2 := fun z hz ↦ by
    simp only [K, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    have hzb : z ∈ ball (c i) (r i + δ) := by
      rw [mem_ball]; rw [mem_closedBall] at hzi; linarith
    have hsum : ∑ j, ‖g j z‖ ^ 2 = ∑ j, ‖(reps i).coords j z‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hg_eq_on i hi j z hzb]
    rw [hsum]
    exact hreps i z hzi
  have hg0 : ∀ z ∈ K, ∃ j, g j z ≠ 0 := fun z hz ↦ by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ j : Fin (n + 1), ‖g j z‖ ^ 2 = 0 := by simp [h0]
    linarith [hg_norm z hz]
  obtain ⟨p, hp_rat, hp_deg, hp_cop, happrox⟩ :=
    exists_rationalCurveTuple_approx_on_filledHull hK_cpt hK_fill
      (isOpen_biUnion fun i _ ↦ isOpen_ball) hKU hg_diff hg_norm hg0 hε
  refine ⟨p, hp_rat, hp_deg, hp_cop, fun i hi z hz ↦ ?_⟩
  have hri : 0 ≤ r i := by
    by_contra! hlt
    rw [closedBall_eq_empty.mpr hlt] at hz
    exact hz
  have hi' : i ∈ I' := Finset.mem_filter.mpr ⟨hi, hri⟩
  have hzK : z ∈ K := Set.mem_iUnion₂.mpr ⟨i, hi', hz⟩
  have hzb : z ∈ ball (c i) (r i + δ) := by
    rw [mem_ball]; rw [mem_closedBall] at hz; linarith
  have hdist := happrox z hzK
  have hcurve_eq :
      ValueDistribution.ofHomogeneous (fun j ↦ g j z) (hg0 z hzK) = f i z := by
    rw [(reps i).eq_ofHomogeneous z]
    congr 1; ext j; exact hg_eq_on i hi' j z hzb
  rwa [hcurve_eq] at hdist

end Papers.arxiv_2304_04929
