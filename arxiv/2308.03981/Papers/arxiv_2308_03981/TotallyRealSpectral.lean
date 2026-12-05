/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2308_03981.MatrixHeight

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Schinzel's Lower Bound and Proposition 1.8 for `arxiv-2308.03981`

This module proves Schinzel's sharp lower bound on the absolute logarithmic Weil height of
totally real algebraic numbers (`ℚ^tr`) and deduces Okazaki's separation theorem between the
Northcott number of `(ℚ^tr, h)` and the spectral-height Northcott number of
`(Conj(M_n(ℚ^tr)), h_s)` for every `n ≥ 2`. All results are proved under standard Lean axioms.

## Main declarations

* `totallyRealField_inter_rootsOfUnityZeroSet`: `ℚ^tr ∩ μ₀ = {0, 1, -1}`.
* `schinzel_lower_bound`, `schinzel_lower_bound_of_not_mem_rootsOfUnityZeroSet`: Schinzel's
  inequality `(1 / 2) * log ((1 + √5) / 2) ≤ h(a)` for every `a ∈ ℚ^tr \ {0, 1, -1}`.
* `hasBogomolovSetProperty_totallyRealField`: `ℚ^tr` satisfies the Bogomolov property `h`-(B)
  (Remark 1.9).
* `half_log_goldenRatio_le_northcottNumber_totallyRealField`,
  `northcottNumber_totallyRealField_pos`: explicit lower bound and positivity of `Nor(ℚ^tr, h)`.
* `okazakiMatrix`, `okazakiMatrix_mem_totallyRealField`, `okazakiMatrix_det`,
  `okazakiMatrix_charpoly`, `spectralHeight_okazakiMatrix`, `mkConj_okazakiMatrix_ne`:
  Okazaki's family of invertible matrices over `ℚ^tr` with spectral height `0` representing
  infinitely many distinct classes in `Conj(GL_n(ℚ^tr))`.
* `northcottNumber_conjGLSet_totallyRealField`, `northcottNumber_conjMatSet_totallyRealField`,
  `northcottNumber_totallyReal_gt_spectral`: Proposition 1.8 (`\label{Master Okazar}`),
  `Nor(ℚ^tr, h) > Nor(Conj(M_n(ℚ^tr)), h_s) = 0` for `n ≥ 2`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`, Section 1):
  * Proposition 1.8 (`\label{Master Okazar}`): `northcottNumber_totallyReal_gt_spectral`,
    `northcottNumber_conjMatSet_totallyRealField`, `northcottNumber_conjGLSet_totallyRealField`.
  * Remark 1.9: `hasBogomolovSetProperty_totallyRealField`, `schinzel_lower_bound`.
-/

public section

namespace Papers.arxiv_2308_03981

open Filter Height IntermediateField Matrix NumberField Polynomial
open scoped Topology

/-! ### Part 1: Schinzel's theorem on `totallyRealField` (`ℚ^tr`) -/

private theorem complex_eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simpa using hz)

/-- The only elements of `ℚ^tr` with vanishing Weil height are `0`, `1`, and `-1`. -/
theorem totallyRealField_inter_rootsOfUnityZeroSet :
    (totallyRealField : Set (AlgebraicClosure ℚ)) ∩ rootsOfUnityZeroSet = {0, 1, -1} := by
  ext a
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_rootsOfUnityZeroSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, rfl | hfin⟩
    · exact Or.inl rfl
    · obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      let σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
      have hσ_pow : (σ a) ^ k = 1 := by rw [← map_pow, hpow, map_one]
      have hnorm : ‖σ a‖ = 1 := by
        have h1 : ‖σ a‖ ^ k = 1 := by rw [← norm_pow, hσ_pow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp h1
      have him : (σ a).im = 0 := (mem_totallyRealField.mp ha) σ
      have habs : |(σ a).re| = 1 := by
        have hre : ‖σ a‖ = |(σ a).re| := by
          rw [complex_eq_ofReal_re him]
          simp
        exact hre.symm.trans hnorm
      rcases abs_eq zero_le_one |>.mp habs with hre1 | hren1
      · refine Or.inr (Or.inl (σ.injective ?_))
        apply Complex.ext
        · simpa using hre1
        · simpa using him
      · refine Or.inr (Or.inr (σ.injective ?_))
        apply Complex.ext
        · simpa using hren1
        · simpa using him
  · rintro (rfl | rfl | rfl)
    · exact ⟨zero_mem _, Or.inl rfl⟩
    · exact ⟨one_mem _, Or.inr IsOfFinOrder.one⟩
    · refine ⟨neg_mem (one_mem _), Or.inr ?_⟩
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by norm_num⟩

private theorem multiset_prod_rpow {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (r : ℝ) :
    s.prod ^ r = (s.map fun x ↦ x ^ r).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Real.mul_rpow ha (Multiset.prod_nonneg ht), ih ht]

private theorem multiset_norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z ↦ ‖z‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private theorem multiset_prod_map_mul {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    (s.map fun x ↦ f x * g x).prod = (s.map f).prod * (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, Multiset.prod_cons, ih]
    ring

private theorem primitiveMinpoly_eval_ne_zero {a : AlgebraicClosure ℚ} {r : ℤ}
    (ha : a ≠ (r : AlgebraicClosure ℚ)) :
    (TauCeti.primitiveMinpoly a).eval r ≠ 0 := by
  intro hev
  have haev : Polynomial.aeval (r : ℚ) (TauCeti.primitiveMinpoly a) = 0 := by
    change Polynomial.eval₂ (algebraMap ℤ ℚ) (algebraMap ℤ ℚ r) (TauCeti.primitiveMinpoly a) = 0
    rw [Polynomial.eval₂_hom, hev, map_zero]
  have hmin := TauCeti.minpoly_eq_of_aeval_primitiveMinpoly_eq_zero haev
  have hrat : minpoly ℚ (r : ℚ) = X - C (r : ℚ) := minpoly.eq_X_sub_C' (r : ℚ)
  have hroot : Polynomial.aeval a (X - C (r : ℚ)) = 0 := by
    rw [← hrat, ← hmin]
    exact minpoly.aeval ℚ a
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_intCast,
    sub_eq_zero] at hroot
  exact ha hroot

private theorem abs_eval_primitiveMinpoly_eq {a : AlgebraicClosure ℚ} (r : ℤ) :
    |(((TauCeti.primitiveMinpoly a).eval r : ℤ) : ℝ)| =
      ((TauCeti.primitiveMinpoly a).leadingCoeff : ℝ) *
        (((minpoly ℚ a).aroots ℂ).map fun z ↦ ‖(r : ℂ) - z‖).prod := by
  set P := TauCeti.primitiveMinpoly a
  set a₀ := P.leadingCoeff
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) :=
    Int.cast_pos.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos a)
  have hmapQ : P.map (Int.castRingHom ℚ) = C (a₀ : ℚ) * minpoly ℚ a :=
    TauCeti.map_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic a)
  have hmapC : P.map (Int.castRingHom ℂ) =
      C (a₀ : ℂ) * (minpoly ℚ a).map (algebraMap ℚ ℂ) := by
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := by
      ext; simp
    rw [hcomp, ← Polynomial.map_map, hmapQ, Polynomial.map_mul, Polynomial.map_C]
    simp
  have hsplit : (minpoly ℚ a).map (algebraMap ℚ ℂ) =
      (((minpoly ℚ a).aroots ℂ).map fun z ↦ X - C z).prod := by
    have hmonic : ((minpoly ℚ a).map (algebraMap ℚ ℂ)).Monic :=
      (minpoly.monic (isIntegral_qbar a)).map _
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic hmonic
  have hevalC : ((P.eval r : ℤ) : ℂ) =
      (a₀ : ℂ) * (((minpoly ℚ a).aroots ℂ).map fun z ↦ (r : ℂ) - z).prod := by
    have h1 : ((P.eval r : ℤ) : ℂ) = (P.map (Int.castRingHom ℂ)).eval (r : ℂ) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_hom (Int.castRingHom ℂ) r).symm
    rw [h1, hmapC, hsplit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 2
    ext z
    simp
  have hnorm := congrArg norm hevalC
  rw [Complex.norm_intCast, norm_mul, Complex.norm_intCast, abs_of_pos ha₀_pos,
    multiset_norm_prod, Multiset.map_map] at hnorm
  simpa [Function.comp_def] using hnorm

private theorem schinzel_pointwise {t : ℝ} (ht : 0 < t) :
    Real.goldenRatio ^ (2 * Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹) *
        (t ^ (2 * Real.goldenRatio⁻¹ ^ 2) * |t ^ 2 - 1| ^ Real.goldenRatio⁻¹) ≤
      (max 1 t) ^ (2 * (2 * Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹)) := by
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  set w₁ : ℝ := φ⁻¹ ^ 2
  set w₂ : ℝ := φ⁻¹
  have hw₁_pos : 0 < w₁ := pow_pos (inv_pos.mpr hφ_pos) 2
  have hw₂_pos : 0 < w₂ := inv_pos.mpr hφ_pos
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hφ_pos.ne']
    linarith [hφ_sq]
  set u : ℝ := min t t⁻¹
  have hu_pos : 0 < u := lt_min ht (inv_pos.mpr ht)
  have hu_le : u ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left t t⁻¹).trans h
    · exact (min_le_right t t⁻¹).trans (inv_le_one_of_one_le₀ h)
  have hu_eq : t / (max 1 t) ^ 2 = u := by
    dsimp only [u]
    rcases le_total t 1 with h | h
    · have hinv : t ≤ t⁻¹ := h.trans ((one_le_inv₀ ht).mpr h)
      rw [max_eq_left h, one_pow, div_one, min_eq_left hinv]
    · have hinv : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ h).trans h
      rw [max_eq_right h, min_eq_right hinv, sq, div_mul_eq_div_div, div_self ht.ne', one_div]
  have hdiff_eq : |t ^ 2 - 1| / (max 1 t) ^ 2 = 1 - u ^ 2 := by
    dsimp only [u]
    rcases le_total t 1 with h | h
    · have hinv : t ≤ t⁻¹ := h.trans ((one_le_inv₀ ht).mpr h)
      have hsq : t ^ 2 ≤ 1 := by nlinarith
      rw [max_eq_left h, one_pow, div_one, min_eq_left hinv, abs_of_nonpos (by linarith)]
      ring
    · have hinv : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ h).trans h
      have hsq : 1 ≤ t ^ 2 := by nlinarith
      rw [max_eq_right h, min_eq_right hinv, abs_of_nonneg (by linarith), sub_div,
        div_self (pow_ne_zero 2 ht.ne'), one_div, inv_pow]
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
    (show 0 ≤ φ ^ 2 * u ^ 2 by positivity) (show 0 ≤ φ * (1 - u ^ 2) by positivity) hw_sum
  have hrhs : w₁ * (φ ^ 2 * u ^ 2) + w₂ * (φ * (1 - u ^ 2)) = 1 := by
    dsimp [w₁, w₂]
    field_simp [hφ_pos.ne']
    ring
  rw [hrhs] at ham
  have hlhs : (φ ^ 2 * u ^ 2) ^ w₁ * (φ * (1 - u ^ 2)) ^ w₂ =
      φ ^ (2 * w₁ + w₂) * (u ^ (2 * w₁) * (1 - u ^ 2) ^ w₂) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hφ_pos.le h1u,
      ← Real.rpow_natCast φ 2, ← Real.rpow_mul hφ_pos.le,
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le,
      Real.rpow_add hφ_pos]
    simp only [Nat.cast_ofNat]
    ring
  rw [hlhs, ← hdiff_eq, ← hu_eq] at ham
  have hm_pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hdiv1 : (t / (max 1 t) ^ 2) ^ (2 * w₁) =
      t ^ (2 * w₁) / (max 1 t) ^ (2 * (2 * w₁)) := by
    rw [Real.div_rpow ht.le (by positivity), ← Real.rpow_natCast (max 1 t) 2,
      ← Real.rpow_mul hm_pos.le]
    simp only [Nat.cast_ofNat]
  have hdiv2 : (|t ^ 2 - 1| / (max 1 t) ^ 2) ^ w₂ =
      |t ^ 2 - 1| ^ w₂ / (max 1 t) ^ (2 * w₂) := by
    rw [Real.div_rpow (abs_nonneg _) (by positivity), ← Real.rpow_natCast (max 1 t) 2,
      ← Real.rpow_mul hm_pos.le]
    simp only [Nat.cast_ofNat]
  rw [hdiv1, hdiv2, div_mul_div_comm, ← Real.rpow_add hm_pos,
    show 2 * (2 * w₁) + 2 * w₂ = 2 * (2 * w₁ + w₂) by ring, mul_div_assoc'] at ham
  exact (div_le_one (Real.rpow_pos_of_pos hm_pos _)).mp ham

/-- Schinzel's theorem: every totally real algebraic number outside `{0, 1, -1}` satisfies
`h(a) ≥ (1 / 2) * log ((1 + √5) / 2)`. -/
theorem schinzel_lower_bound {a : AlgebraicClosure ℚ} (ha : a ∈ totallyRealField)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (han1 : a ≠ -1) :
    (1 / 2 : ℝ) * Real.log Real.goldenRatio ≤ NumberField.absLogHeight₁ a := by
  set P := TauCeti.primitiveMinpoly a
  set a₀ := P.leadingCoeff
  set roots := (minpoly ℚ a).aroots ℂ
  set d := (minpoly ℚ a).natDegree
  set φ := Real.goldenRatio
  set w₁ : ℝ := φ⁻¹ ^ 2
  set w₂ : ℝ := φ⁻¹
  set c : ℝ := 2 * w₁ + w₂
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hw₁_pos : 0 < w₁ := pow_pos (inv_pos.mpr hφ_pos) 2
  have hw₂_pos : 0 < w₂ := inv_pos.mpr hφ_pos
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < d := minpoly.natDegree_pos (isIntegral_qbar a)
  have hcard : roots.card = d := by
    dsimp [roots, d]
    rw [IsAlgClosed.card_roots_eq_natDegree, (minpoly.monic (isIntegral_qbar a)).natDegree_map]
  have ha₀_one : (1 : ℝ) ≤ (a₀ : ℝ) := by
    have : (1 : ℤ) ≤ a₀ := TauCeti.leadingCoeff_primitiveMinpoly_pos a
    exact_mod_cast this
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := lt_of_lt_of_le zero_lt_one ha₀_one
  have hev0_ge : (1 : ℝ) ≤ |((P.eval 0 : ℤ) : ℝ)| := by
    have hne : P.eval 0 ≠ 0 := primitiveMinpoly_eval_ne_zero (by simpa using ha0)
    have h1 : (1 : ℤ) ≤ |P.eval 0| := Int.one_le_abs hne
    exact_mod_cast h1
  have hev1_ge : (1 : ℝ) ≤ |((P.eval 1 : ℤ) : ℝ)| := by
    have hne : P.eval 1 ≠ 0 := primitiveMinpoly_eval_ne_zero (by simpa using ha1)
    have h1 : (1 : ℤ) ≤ |P.eval 1| := Int.one_le_abs hne
    exact_mod_cast h1
  have hevn1_ge : (1 : ℝ) ≤ |((P.eval (-1) : ℤ) : ℝ)| := by
    have hne : P.eval (-1) ≠ 0 := primitiveMinpoly_eval_ne_zero (by simpa using han1)
    have h1 : (1 : ℤ) ≤ |P.eval (-1)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hprod0 : (1 : ℝ) ≤ (a₀ : ℝ) * (roots.map fun z ↦ ‖z‖).prod := by
    have h0 := abs_eval_primitiveMinpoly_eq (a := a) 0
    have hmap : (roots.map fun z ↦ ‖((0 : ℤ) : ℂ) - z‖) = roots.map fun z ↦ ‖z‖ := by
      congr 1; ext z; simp
    rw [hmap] at h0
    linarith
  have hprod1 : (1 : ℝ) ≤ (a₀ : ℝ) ^ 2 * (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod := by
    have h1 := abs_eval_primitiveMinpoly_eq (a := a) 1
    have hn1 := abs_eval_primitiveMinpoly_eq (a := a) (-1)
    have hmul : |((P.eval 1 : ℤ) : ℝ)| * |((P.eval (-1) : ℤ) : ℝ)| =
        (a₀ : ℝ) ^ 2 * (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod := by
      rw [h1, hn1]
      have hpm : (roots.map fun z ↦ ‖((1 : ℤ) : ℂ) - z‖).prod *
            (roots.map fun z ↦ ‖((-1 : ℤ) : ℂ) - z‖).prod =
          (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod := by
        rw [← multiset_prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        have him : z.im = 0 := mem_totallyRealField_iff_aroots_im_eq_zero.mp ha z hz
        rw [← norm_mul]
        have hcalc : (((1 : ℤ) : ℂ) - z) * (((-1 : ℤ) : ℂ) - z) = z ^ 2 - 1 := by
          push_cast; ring
        rw [hcalc]
        have hz_eq : z = (z.re : ℂ) := complex_eq_ofReal_re him
        have hnorm_z : ‖z‖ = |z.re| := by rw [hz_eq]; simp
        have hz2 : z ^ 2 - 1 = ((z.re ^ 2 - 1 : ℝ) : ℂ) := by
          calc z ^ 2 - 1 = ((z.re : ℂ)) ^ 2 - 1 := by rw [← hz_eq]
            _ = ((z.re ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hz2, Complex.norm_real, Real.norm_eq_abs, hnorm_z, sq_abs]
      calc ((a₀ : ℝ) * (roots.map fun z ↦ ‖((1 : ℤ) : ℂ) - z‖).prod) *
            ((a₀ : ℝ) * (roots.map fun z ↦ ‖((-1 : ℤ) : ℂ) - z‖).prod)
          = (a₀ : ℝ) ^ 2 * ((roots.map fun z ↦ ‖((1 : ℤ) : ℂ) - z‖).prod *
              (roots.map fun z ↦ ‖((-1 : ℤ) : ℂ) - z‖).prod) := by ring
        _ = (a₀ : ℝ) ^ 2 * (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod := by rw [hpm]
    rw [← hmul]
    exact one_le_mul_of_one_le_of_one_le hev1_ge hevn1_ge
  have hroot_ne0 : ∀ z ∈ roots, 0 < ‖z‖ := by
    intro z hz
    rw [norm_pos_iff]
    intro hz0
    subst hz0
    have h0 : (a₀ : ℝ) * (roots.map fun z ↦ ‖z‖).prod = 0 := by
      have hmem : (0 : ℝ) ∈ roots.map fun z ↦ ‖z‖ :=
        Multiset.mem_map.mpr ⟨0, hz, norm_zero⟩
      rw [Multiset.prod_eq_zero hmem, mul_zero]
    linarith
  have hprod_le :
      (roots.map fun z ↦
        φ ^ c * (‖z‖ ^ (2 * w₁) * |‖z‖ ^ 2 - 1| ^ w₂)).prod ≤
      (roots.map fun z ↦ (max 1 ‖z‖) ^ (2 * c)).prod := by
    refine Multiset.prod_map_le_prod_map₀
      (fun z ↦ φ ^ c * (‖z‖ ^ (2 * w₁) * |‖z‖ ^ 2 - 1| ^ w₂))
      (fun z ↦ (max 1 ‖z‖) ^ (2 * c))
      (fun z _ ↦ ?_) (fun z hz ↦ ?_)
    · exact mul_nonneg (Real.rpow_nonneg hφ_pos.le _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    · exact schinzel_pointwise (hroot_ne0 z hz)
  have hlhs_prod :
      (roots.map fun z ↦ φ ^ c * (‖z‖ ^ (2 * w₁) * |‖z‖ ^ 2 - 1| ^ w₂)).prod =
        φ ^ ((d : ℝ) * c) * (roots.map fun z ↦ ‖z‖).prod ^ (2 * w₁) *
          (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod ^ w₂ := by
    rw [multiset_prod_map_mul, multiset_prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hcard, ← Real.rpow_natCast (φ ^ c) d, ← Real.rpow_mul hφ_pos.le,
      mul_comm c (d : ℝ)]
    rw [multiset_prod_rpow (fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg z), Multiset.map_map]
    rw [multiset_prod_rpow (fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _), Multiset.map_map]
    simp only [Function.comp_def]
    ring
  have hrhs_prod :
      (roots.map fun z ↦ (max 1 ‖z‖) ^ (2 * c)).prod =
        (roots.map fun z ↦ max 1 ‖z‖).prod ^ (2 * c) := by
    rw [multiset_prod_rpow (fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact le_trans zero_le_one (le_max_left 1 ‖z‖)), Multiset.map_map]
    rfl
  rw [hlhs_prod, hrhs_prod] at hprod_le
  set M := TauCeti.mahlerMeasure a
  have hM_eq : M = (a₀ : ℝ) * (roots.map fun z ↦ max 1 ‖z‖).prod :=
    TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod a
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure a)
  have h1_le_a0 : 1 ≤ (a₀ : ℝ) ^ (2 * w₁) := Real.one_le_rpow ha₀_one (by positivity)
  have h1_le_p0 : 1 ≤ ((a₀ : ℝ) * (roots.map fun z ↦ ‖z‖).prod) ^ (2 * w₁) :=
    Real.one_le_rpow hprod0 (by positivity)
  have h1_le_p1 : 1 ≤ ((a₀ : ℝ) ^ 2 * (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod) ^ w₂ :=
    Real.one_le_rpow hprod1 hw₂_pos.le
  have hpow_le : φ ^ ((d : ℝ) * c) ≤ M ^ (2 * c) := by
    have ha0_split : (a₀ : ℝ) ^ (2 * c) =
        (a₀ : ℝ) ^ (2 * w₁) * (a₀ : ℝ) ^ (2 * w₁) * ((a₀ : ℝ) ^ 2) ^ w₂ := by
      rw [← Real.rpow_natCast (a₀ : ℝ) 2, ← Real.rpow_mul ha₀_pos.le,
        ← Real.rpow_add ha₀_pos, ← Real.rpow_add ha₀_pos]
      congr 1
      dsimp [c]
      ring
    have hprod0_nn : 0 ≤ (roots.map fun z ↦ ‖z‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg z
    have hprod1_nn : 0 ≤ (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _
    have hmax_nn : 0 ≤ (roots.map fun z ↦ max 1 ‖z‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
        exact le_trans zero_le_one (le_max_left 1 ‖z‖)
    calc φ ^ ((d : ℝ) * c)
        = φ ^ ((d : ℝ) * c) * (1 * 1 * 1) := by ring
      _ ≤ φ ^ ((d : ℝ) * c) *
            ((a₀ : ℝ) ^ (2 * w₁) * ((a₀ : ℝ) * (roots.map fun z ↦ ‖z‖).prod) ^ (2 * w₁) *
              ((a₀ : ℝ) ^ 2 * (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod) ^ w₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hφ_pos.le _)
          exact mul_le_mul (mul_le_mul h1_le_a0 h1_le_p0 zero_le_one (by positivity))
            h1_le_p1 zero_le_one (by positivity)
      _ = (a₀ : ℝ) ^ (2 * c) *
            (φ ^ ((d : ℝ) * c) * (roots.map fun z ↦ ‖z‖).prod ^ (2 * w₁) *
              (roots.map fun z ↦ |‖z‖ ^ 2 - 1|).prod ^ w₂) := by
          rw [ha0_split, Real.mul_rpow ha₀_pos.le hprod0_nn,
            Real.mul_rpow (sq_nonneg _) hprod1_nn]
          ring
      _ ≤ (a₀ : ℝ) ^ (2 * c) * (roots.map fun z ↦ max 1 ‖z‖).prod ^ (2 * c) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg ha₀_pos.le _)
      _ = M ^ (2 * c) := by
          rw [hM_eq, Real.mul_rpow ha₀_pos.le hmax_nn]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hφ_pos _) hpow_le
  rw [Real.log_rpow hφ_pos, Real.log_rpow hM_pos, TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁]
    at hlog
  have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdc_pos : (0 : ℝ) < 2 * (d : ℝ) * c := by positivity
  have hmul_le : (2 * (d : ℝ) * c) * ((1 / 2 : ℝ) * Real.log φ) ≤
      (2 * (d : ℝ) * c) * NumberField.absLogHeight₁ a := by
    have h1 : (2 * (d : ℝ) * c) * ((1 / 2 : ℝ) * Real.log φ) = ((d : ℝ) * c) * Real.log φ := by
      ring
    have h2 : (2 * (d : ℝ) * c) * NumberField.absLogHeight₁ a =
        (2 * c) * ((d : ℝ) * NumberField.absLogHeight₁ a) := by
      ring
    rw [h1, h2]
    exact hlog
  exact le_of_mul_le_mul_left hmul_le hdc_pos

/-- Schinzel's lower bound phrased in terms of `rootsOfUnityZeroSet`. -/
theorem schinzel_lower_bound_of_not_mem_rootsOfUnityZeroSet {a : AlgebraicClosure ℚ}
    (ha : a ∈ totallyRealField) (ha_not : a ∉ rootsOfUnityZeroSet) :
    (1 / 2 : ℝ) * Real.log Real.goldenRatio ≤ NumberField.absLogHeight₁ a := by
  have ha0 : a ≠ 0 := fun h ↦ ha_not (h ▸ mem_rootsOfUnityZeroSet.mpr (Or.inl rfl))
  have ha1 : a ≠ 1 := fun h ↦ ha_not (h ▸ mem_rootsOfUnityZeroSet.mpr (Or.inr IsOfFinOrder.one))
  have han1 : a ≠ -1 := fun h ↦ ha_not (h ▸ mem_rootsOfUnityZeroSet.mpr (Or.inr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by norm_num⟩)))
  exact schinzel_lower_bound ha ha0 ha1 han1

private theorem half_log_goldenRatio_pos : 0 < (1 / 2 : ℝ) * Real.log Real.goldenRatio := by
  have hgt : (1 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have h5 : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  exact mul_pos (by norm_num) (Real.log_pos hgt)

/-- The totally real algebraic numbers `ℚ^tr` satisfy the Bogomolov property `h`-(B). -/
theorem hasBogomolovSetProperty_totallyRealField :
    Height.HasBogomolovSetProperty (totallyRealField : Set (AlgebraicClosure ℚ))
      NumberField.absLogHeight₁ := by
  rw [Height.hasBogomolovSetProperty_iff_exists_pos_le
    (fun s _ ↦ NumberField.zero_le_absLogHeight₁ s)]
  refine ⟨(1 / 2 : ℝ) * Real.log Real.goldenRatio, half_log_goldenRatio_pos, fun s hs hne ↦ ?_⟩
  have hnot : s ∉ rootsOfUnityZeroSet := by
    rwa [← absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet]
  exact schinzel_lower_bound_of_not_mem_rootsOfUnityZeroSet hs hnot

/-- Explicit Schinzel lower bound on the Northcott number of `(ℚ^tr, h)`. -/
theorem half_log_goldenRatio_le_northcottNumber_totallyRealField :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log Real.goldenRatio) ≤
      Height.northcottNumber (totallyRealField : Set (AlgebraicClosure ℚ))
        NumberField.absLogHeight₁ := by
  rw [Height.ofReal_le_northcottNumber_iff_of_nonneg
    (fun s _ ↦ NumberField.zero_le_absLogHeight₁ s)]
  intro C hC
  have hsub : Height.heightBall (totallyRealField : Set (AlgebraicClosure ℚ))
      NumberField.absLogHeight₁ C ⊆ ({0, 1, -1} : Set (AlgebraicClosure ℚ)) := by
    intro a ha
    rw [Height.mem_heightBall] at ha
    rw [← totallyRealField_inter_rootsOfUnityZeroSet]
    refine ⟨ha.1, ?_⟩
    by_contra hnot
    linarith [schinzel_lower_bound_of_not_mem_rootsOfUnityZeroSet ha.1 hnot]
  exact ((Set.finite_singleton (-1)).insert 1 |>.insert 0).subset hsub

/-- The Northcott number of `(ℚ^tr, h)` is strictly positive. -/
theorem northcottNumber_totallyRealField_pos :
    0 < Height.northcottNumber (totallyRealField : Set (AlgebraicClosure ℚ))
      NumberField.absLogHeight₁ :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr half_log_goldenRatio_pos)
    half_log_goldenRatio_le_northcottNumber_totallyRealField

/-! ### Part 2: Okazaki's family and Proposition 1.8 (`\label{Master Okazar}`) -/

private theorem exists_isPrimitiveRoot_qbar {n : ℕ} (hn : n ≠ 0) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n _),
      Polynomial.natDegree_cyclotomic]
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n (AlgebraicClosure ℚ)) hdeg
  have : NeZero (n : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hn⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := n)).mp hζ⟩

private theorem add_inv_mem_totallyRealField_of_pow_eq_one {ζ : AlgebraicClosure ℚ} {m : ℕ}
    (hm : 0 < m) (hpow : ζ ^ m = 1) :
    ζ + ζ⁻¹ ∈ totallyRealField := by
  rw [mem_totallyRealField]
  intro σ
  have hσ_pow : (σ ζ) ^ m = 1 := by rw [← map_pow, hpow, map_one]
  have hnorm : ‖σ ζ‖ = 1 := by
    have h1 : ‖σ ζ‖ ^ m = 1 := by rw [← norm_pow, hσ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1
  have hinv : (σ ζ)⁻¹ = starRingEnd ℂ (σ ζ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  rw [map_add, map_inv₀, hinv, Complex.add_im, Complex.conj_im, add_neg_cancel]

/-- Okazaki's `n × n` block-diagonal matrix over `ℚ^tr` (for `2 ≤ n`), with upper-left `2 × 2`
companion block `[[0, -1], [1, ζ + ζ⁻¹]]` and `(n - 2) × (n - 2)` identity block. -/
noncomputable def okazakiMatrix (n : ℕ) (_hn : 2 ≤ n) (ζ : AlgebraicClosure ℚ) :
    Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ) :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -1
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then ζ + ζ⁻¹
    else if 2 ≤ i.1 ∧ i = j then 1
    else 0

theorem okazakiMatrix_def (n : ℕ) (hn : 2 ≤ n) (ζ : AlgebraicClosure ℚ) :
    okazakiMatrix n hn ζ =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 1 then -1
        else if i.1 = 1 ∧ j.1 = 0 then 1
        else if i.1 = 1 ∧ j.1 = 1 then ζ + ζ⁻¹
        else if 2 ≤ i.1 ∧ i = j then 1
        else 0 := by
  rfl

private noncomputable def okazakiBlock (ζ : AlgebraicClosure ℚ) :
    Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ) :=
  !![0, -1; 1, ζ + ζ⁻¹]

private def okazakiEquiv (n : ℕ) (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem okazakiMatrix_submatrix_equiv (n : ℕ) (hn : 2 ≤ n) (ζ : AlgebraicClosure ℚ) :
    (okazakiMatrix n hn ζ).submatrix (okazakiEquiv n hn) (okazakiEquiv n hn) =
      Matrix.fromBlocks (okazakiBlock ζ) 0 0 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [okazakiMatrix, okazakiBlock, okazakiEquiv, Matrix.fromBlocks]
  · fin_cases i <;>
      simp [okazakiMatrix, okazakiEquiv, Matrix.fromBlocks, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.ext_iff] <;> omega
  · fin_cases j <;>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, okazakiMatrix,
        Matrix.of_apply, okazakiEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
        Matrix.zero_apply, Fin.ext_iff] <;>
      · split_ifs
        all_goals first | rfl | omega
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, okazakiMatrix, Matrix.of_apply,
      okazakiEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, Matrix.one_apply, Fin.ext_iff]
    have hi : 2 ≤ 2 + i.1 := by omega
    have hi1 : ¬(2 + i.1 = 1) := by omega
    simp [hi, hi1]

/-- Every entry of `okazakiMatrix n hn ζ` lies in `ℚ^tr` whenever `ζ + ζ⁻¹ ∈ ℚ^tr`. -/
theorem okazakiMatrix_mem_totallyRealField {n : ℕ} (hn : 2 ≤ n) {ζ : AlgebraicClosure ℚ}
    (hζ : ζ + ζ⁻¹ ∈ totallyRealField) (i j : Fin n) :
    okazakiMatrix n hn ζ i j ∈ totallyRealField := by
  simp only [okazakiMatrix, Matrix.of_apply]
  split_ifs
  · exact neg_mem (one_mem _)
  · exact one_mem _
  · exact hζ
  · exact one_mem _
  · exact zero_mem _

/-- Every Okazaki matrix has determinant `1`, hence belongs to `GL_n`. -/
@[simp]
theorem okazakiMatrix_det {n : ℕ} (hn : 2 ≤ n) (ζ : AlgebraicClosure ℚ) :
    (okazakiMatrix n hn ζ).det = 1 := by
  rw [← Matrix.det_reindex_self (okazakiEquiv n hn).symm (okazakiMatrix n hn ζ)]
  change ((okazakiMatrix n hn ζ).submatrix (okazakiEquiv n hn) (okazakiEquiv n hn)).det = 1
  rw [okazakiMatrix_submatrix_equiv, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    okazakiBlock, Matrix.det_fin_two]
  simp

/-- The characteristic polynomial of `okazakiMatrix n hn ζ` (for `ζ ≠ 0`) is
`(X - C ζ) * (X - C ζ⁻¹) * (X - 1) ^ (n - 2)`. -/
theorem okazakiMatrix_charpoly {n : ℕ} (hn : 2 ≤ n) {ζ : AlgebraicClosure ℚ} (hζ : ζ ≠ 0) :
    (okazakiMatrix n hn ζ).charpoly = (X - C ζ) * (X - C ζ⁻¹) * (X - 1) ^ (n - 2) := by
  have hre : (okazakiMatrix n hn ζ).charpoly =
      (Matrix.fromBlocks (okazakiBlock ζ) 0 0
        (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) _)).charpoly := by
    rw [← okazakiMatrix_submatrix_equiv n hn ζ]
    exact (Matrix.charpoly_reindex (okazakiEquiv n hn).symm (okazakiMatrix n hn ζ)).symm
  rw [hre, Matrix.charpoly_fromBlocks_zero₁₂]
  have hB : (okazakiBlock ζ).charpoly = (X - C ζ) * (X - C ζ⁻¹) := by
    rw [Matrix.charpoly, Matrix.det_fin_two,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne (okazakiBlock ζ) (0 : Fin 2) (1 : Fin 2) (by decide),
      Matrix.charmatrix_apply_ne (okazakiBlock ζ) (1 : Fin 2) (0 : Fin 2) (by decide)]
    have h00 : okazakiBlock ζ 0 0 = 0 := rfl
    have h01 : okazakiBlock ζ 0 1 = -1 := rfl
    have h10 : okazakiBlock ζ 1 0 = 1 := rfl
    have h11 : okazakiBlock ζ 1 1 = ζ + ζ⁻¹ := rfl
    rw [h00, h01, h10, h11, map_zero, map_neg, map_one, map_add]
    have hmul : C ζ * C ζ⁻¹ = (1 : (AlgebraicClosure ℚ)[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hζ, map_one]
    linear_combination -hmul
  have hI : (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) (AlgebraicClosure ℚ)).charpoly =
      (X - 1) ^ (n - 2) := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal]
    simp
  rw [hB, hI]

/-- When `ζ` is a root of unity, `okazakiMatrix n hn ζ` has spectral height `0`. -/
theorem spectralHeight_okazakiMatrix {n : ℕ} (hn : 2 ≤ n) {ζ : AlgebraicClosure ℚ} {m : ℕ}
    (hm : 0 < m) (hpow : ζ ^ m = 1) :
    spectralHeight (okazakiMatrix n hn ζ) = 0 := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  rw [spectralHeight_eq_projLogHeight_eigenvalues]
  have heig_pow : (eigenvalues (okazakiMatrix n hn ζ)) ^ m = 1 := by
    funext i
    simp only [Pi.pow_apply, Pi.one_apply]
    have hmem := eigenvalues_mem_roots (okazakiMatrix n hn ζ) i
    rw [okazakiMatrix_charpoly hn hζ0] at hmem
    have hroot : Polynomial.IsRoot ((X - C ζ) * (X - C ζ⁻¹) * (X - 1) ^ (n - 2))
        (eigenvalues (okazakiMatrix n hn ζ) i) :=
      Polynomial.isRoot_of_mem_roots hmem
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at hroot
    rcases hroot with (h | h) | ⟨h, _⟩
    · rw [h, hpow]
    · rw [h, inv_pow, hpow, inv_one]
    · rw [h, one_pow]
  have hH_pow : TauCeti.absoluteProjectiveTupleHeight (eigenvalues (okazakiMatrix n hn ζ)) ^ m =
      1 := by
    rw [← TauCeti.absoluteProjectiveTupleHeight_pow, heig_pow,
      TauCeti.absoluteProjectiveTupleHeight_one]
  have hH_eq : TauCeti.absoluteProjectiveTupleHeight (eigenvalues (okazakiMatrix n hn ζ)) = 1 :=
    (pow_eq_one_iff_of_nonneg (TauCeti.absoluteProjectiveTupleHeight_pos _).le hm.ne').mp hH_pow
  rw [projLogHeight_def, hH_eq, Real.log_one]

/-- Distinct odd primes produce distinct projective conjugacy classes of Okazaki matrices. -/
theorem mkConj_okazakiMatrix_ne {n : ℕ} (hn : 2 ≤ n) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≠ q)
    {ζp ζq : AlgebraicClosure ℚ} (hζp : IsPrimitiveRoot ζp p) (hζq : IsPrimitiveRoot ζq q) :
    mkConj (okazakiMatrix n hn ζp) ≠ mkConj (okazakiMatrix n hn ζq) := by
  intro heq
  rw [mkConj_eq, conjRel_def] at heq
  obtain ⟨P, c, hB⟩ := heq
  have hroots := charpoly_roots_of_conjRel P c hB
  have hζp0 : ζp ≠ 0 := hζp.ne_zero hp.ne_zero
  have hζq0 : ζq ≠ 0 := hζq.ne_zero hq.ne_zero
  have hcp_q_ne : (okazakiMatrix n hn ζq).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hmem_ζq : ζq ∈ (okazakiMatrix n hn ζq).charpoly.roots := by
    rw [Polynomial.mem_roots hcp_q_ne, okazakiMatrix_charpoly hn hζq0]
    simp [Polynomial.IsRoot.def]
  have hmem_ζq_inv : ζq⁻¹ ∈ (okazakiMatrix n hn ζq).charpoly.roots := by
    rw [Polynomial.mem_roots hcp_q_ne, okazakiMatrix_charpoly hn hζq0]
    simp [Polynomial.IsRoot.def]
  rw [hroots] at hmem_ζq hmem_ζq_inv
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := Multiset.mem_map.mp hmem_ζq
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := Multiset.mem_map.mp hmem_ζq_inv
  have hpow_p : ∀ r ∈ (okazakiMatrix n hn ζp).charpoly.roots, r ^ p = 1 := by
    intro r hr
    rw [okazakiMatrix_charpoly hn hζp0] at hr
    have hroot := Polynomial.isRoot_of_mem_roots hr
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at hroot
    rcases hroot with (rfl | rfl) | ⟨rfl, _⟩
    · exact hζp.pow_eq_one
    · rw [inv_pow, hζp.pow_eq_one, inv_one]
    · exact one_pow p
  have hr₁_pow : r₁ ^ p = 1 := hpow_p r₁ hr₁_mem
  have hr₂_pow : r₂ ^ p = 1 := hpow_p r₂ hr₂_mem
  have hratio : ζq ^ 2 = r₁ / r₂ := by
    have h1 : ζq / ζq⁻¹ =
        ((c : AlgebraicClosure ℚ) * r₁) / ((c : AlgebraicClosure ℚ) * r₂) := by
      rw [hr₁_eq, hr₂_eq]
    rw [div_inv_eq_mul, ← sq, mul_div_mul_left _ _ c.ne_zero] at h1
    exact h1
  have hζq_pow : ζq ^ (2 * p) = 1 := by
    rw [pow_mul, hratio, div_pow, hr₁_pow, hr₂_pow, div_one]
  have hdvd : q ∣ 2 * p := hζq.dvd_of_pow_eq_one (2 * p) hζq_pow
  rcases hq.dvd_mul.mp hdvd with hq_dvd_2 | hq_dvd_p
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2)
  · exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p)

private noncomputable def oddPrimeSeq : ℕ → ℕ
  | 0 => 3
  | k + 1 => (Nat.exists_infinite_primes (oddPrimeSeq k + 1)).choose

private theorem oddPrimeSeq_prime (k : ℕ) : (oddPrimeSeq k).Prime := by
  cases k with
  | zero => exact Nat.prime_three
  | succ k => exact (Nat.exists_infinite_primes (oddPrimeSeq k + 1)).choose_spec.2

private theorem oddPrimeSeq_strictMono : StrictMono oddPrimeSeq :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Nat.exists_infinite_primes (oddPrimeSeq k + 1)).choose_spec.1

private theorem oddPrimeSeq_ne_two (k : ℕ) : oddPrimeSeq k ≠ 2 := by
  have hge : 3 ≤ oddPrimeSeq k := by
    have := oddPrimeSeq_strictMono.monotone (Nat.zero_le k)
    simpa [oddPrimeSeq] using this
  omega

/-- For `2 ≤ n`, the spectral-height Northcott number of `Conj(GL_n(ℚ^tr))` is `0`. -/
theorem northcottNumber_conjGLSet_totallyRealField {n : ℕ} (hn : 2 ≤ n) :
    Height.northcottNumber (conjGLSet totallyRealField n) conjSpectralHeight = 0 := by
  let ζ : ℕ → AlgebraicClosure ℚ := fun k ↦
    (exists_isPrimitiveRoot_qbar (oddPrimeSeq_prime k).ne_zero).choose
  have hζ : ∀ k, IsPrimitiveRoot (ζ k) (oddPrimeSeq k) := fun k ↦
    (exists_isPrimitiveRoot_qbar (oddPrimeSeq_prime k).ne_zero).choose_spec
  let x : ℕ → ConjMat n := fun k ↦ mkConj (okazakiMatrix n hn (ζ k))
  have hx_inj : Function.Injective x := by
    intro k₁ k₂ hEq
    by_contra hne
    exact mkConj_okazakiMatrix_ne hn (oddPrimeSeq_prime k₁) (oddPrimeSeq_prime k₂)
      (oddPrimeSeq_ne_two k₂) (oddPrimeSeq_strictMono.injective.ne hne) (hζ k₁) (hζ k₂) hEq
  have hx_mem : ∀ k, x k ∈ conjGLSet totallyRealField n := fun k ↦ by
    rw [conjGLSet_def]
    refine ⟨okazakiMatrix n hn (ζ k), fun i j ↦ ?_, ?_, rfl⟩
    · exact okazakiMatrix_mem_totallyRealField hn
        (add_inv_mem_totallyRealField_of_pow_eq_one (oddPrimeSeq_prime k).pos (hζ k).pow_eq_one)
        i j
    · rw [okazakiMatrix_det]
      exact isUnit_one
  have hx_height : ∀ k, conjSpectralHeight (x k) = 0 := fun k ↦ by
    rw [conjSpectralHeight_mkConj]
    exact spectralHeight_okazakiMatrix hn (oddPrimeSeq_prime k).pos (hζ k).pow_eq_one
  have htend : Filter.Tendsto (conjSpectralHeight ∘ x) Filter.atTop (nhds 0) := by
    have hconst : conjSpectralHeight ∘ x = fun _ ↦ (0 : ℝ) := funext hx_height
    rw [hconst]
    exact tendsto_const_nhds
  have hle := Height.northcottNumber_le_ofReal_of_tendsto_of_injective le_rfl hx_inj hx_mem htend
  simpa using hle

/-- For `2 ≤ n`, the spectral-height Northcott number of `Conj(M_n(ℚ^tr))` is `0`. -/
theorem northcottNumber_conjMatSet_totallyRealField {n : ℕ} (hn : 2 ≤ n) :
    Height.northcottNumber (conjMatSet totallyRealField n) conjSpectralHeight = 0 := by
  have hle : Height.northcottNumber (conjMatSet totallyRealField n) conjSpectralHeight ≤
      Height.northcottNumber (conjGLSet totallyRealField n) conjSpectralHeight :=
    Height.northcottNumber_anti (conjGLSet_subset_conjMatSet totallyRealField n) _
  rw [northcottNumber_conjGLSet_totallyRealField hn] at hle
  exact le_antisymm hle zero_le

/-- For every `n ≥ 2`, the Northcott number of `(ℚ^tr, h)` strictly exceeds the spectral-height
Northcott number of `(Conj(M_n(ℚ^tr)), h_s)`, which vanishes. -/
theorem northcottNumber_totallyReal_gt_spectral {n : ℕ} (hn : 2 ≤ n) :
    Height.northcottNumber (conjMatSet totallyRealField n) conjSpectralHeight <
        Height.northcottNumber (totallyRealField : Set (AlgebraicClosure ℚ))
          NumberField.absLogHeight₁ ∧
      Height.northcottNumber (conjMatSet totallyRealField n) conjSpectralHeight = 0 := by
  have hzero := northcottNumber_conjMatSet_totallyRealField hn
  exact ⟨hzero.symm ▸ northcottNumber_totallyRealField_pos, hzero⟩

end Papers.arxiv_2308_03981
