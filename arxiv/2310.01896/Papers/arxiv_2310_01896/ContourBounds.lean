module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import «Papers».arxiv_2310_01896.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Contour Selection and Resolvent Bounds for Matrix Mittag-Leffler Functions

Formalizes Section 4 (`\label{contour}`) of João R. Cardoso, *Computing the Mittag-Leffler Function
of a Matrix Argument*, `arXiv:2310.01896`:

- Contour center $z_0 = \mathrm{tr}(T)/n$ (`\label{z0}`, eq. `(4.3)`), spectral spread
  $d = \max_{\lambda \in \sigma(T)} |\lambda - z_0|$ (`\label{d}`, eq. `(4.4)`), strictly upper
  triangular part $N$, and entrywise modulus $|N|$.
- Cauchy circle integral representation of $E_{\alpha,\beta}(T)$ for upper-triangular $T$
  (`\label{cauchy}`, `\label{cauchy-2}`, eqs. `(1.2)`, `(4.1)`, `(4.2)`).
- Parameterized integrand factorization $g(t) = g_1(t) g_2(t) g_3(t)$ (`\label{g1}`–`\label{g3}`,
  eqs. `(4.6)`–`(4.8)`) and first/second derivatives (`\label{der-g-2}`, eq. `(4.9)`).

## Main declarations

- `Papers.«arxiv-2310.01896».contourCenter`, `Papers.«arxiv-2310.01896».spectralSpread`:
  contour circle center $z_0$ and spectral spread $d$.
- `Papers.«arxiv-2310.01896».strictlyUpperPart`, `Papers.«arxiv-2310.01896».entrywiseModulus`:
  strictly upper triangular part $N$ and entrywise modulus $|N|$.
- `Papers.«arxiv-2310.01896».cauchyIntegrand`,
  `Papers.«arxiv-2310.01896».matrixMittagLeffler_eq_circleIntegral`,
  `Papers.«arxiv-2310.01896».matrixMittagLeffler_eq_intervalIntegral_cauchy`:
  Cauchy contour representation of $E_{\alpha,\beta}(T)$.
- `Papers.«arxiv-2310.01896».hasDerivAt_cauchyIntegrand`,
  `Papers.«arxiv-2310.01896».hasDerivAt_cauchyIntegrandDeriv`:
  first and second derivatives of $g(t)$.

## Source correspondence

- `Cardoso_ML_function.tex` (`arXiv:2310.01896`, Section 4):
  - Equations `(4.1)`–`(4.4)`: `contourCenter`, `spectralSpread`, `cauchyIntegrand`,
    `matrixMittagLeffler_eq_circleIntegral`, `matrixMittagLeffler_eq_intervalIntegral_cauchy`.
  - Equations `(4.6)`–`(4.9)`: `cauchyFactor1`–`cauchyFactor3`, `hasDerivAt_cauchyIntegrand`,
    `hasDerivAt_cauchyIntegrandDeriv`.

## Formalization notes

In equation `(4.9)` of `arXiv:2310.01896`, the first bracketed factor of $g''(t)$ prints
$g_1(t) g''_2(t) + 2 g'_1(t) g'_2(t) + g_1(t) g''_2(t)$ with $g_1(t) g''_2(t)$ repeated instead of
$g''_1(t) g_2(t) + 2 g'_1(t) g'_2(t) + g_1(t) g''_2(t)$. `hasDerivAt_cauchyIntegrandDeriv` uses the
true Leibniz term $g''_1(t) g_2(t)$; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal Real Matrix.Norms.Elementwise

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace Papers.arxiv_2310_01896

section ContourGeometry

/-- Center $z_0 = \mathrm{tr}(T) / n$ of the Cauchy contour circle (eq. `(4.3)`). -/
@[expose] def contourCenter {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  T.trace / (n : ℂ)

/-- Definitional unfolding of `contourCenter`. -/
lemma contourCenter_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    contourCenter T = T.trace / (n : ℂ) := rfl

/-- Spectral spread $d = \max_{\lambda \in \sigma(T)} |\lambda - z_0|$ around `contourCenter T`
for an upper-triangular complex matrix (eq. `(4.4)`). -/
@[expose] def spectralSpread {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ ‖T i i - contourCenter T‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `spectralSpread`. -/
lemma spectralSpread_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    spectralSpread T =
      ((Finset.univ.sup fun i : Fin n ↦ ‖T i i - contourCenter T‖₊ : ℝ≥0) : ℝ) := rfl

/-- `spectralSpread T` is always nonnegative. -/
theorem spectralSpread_nonneg {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ spectralSpread T := NNReal.coe_nonneg _

/-- Every diagonal entry $T_{ii}$ lies within `spectralSpread T` of `contourCenter T`. -/
theorem norm_diag_sub_contourCenter_le_spectralSpread {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ‖T i i - contourCenter T‖ ≤ spectralSpread T := by
  have hle : ‖T i i - contourCenter T‖₊ ≤
      Finset.univ.sup fun j : Fin n ↦ ‖T j j - contourCenter T‖₊ :=
    Finset.le_sup (f := fun j : Fin n ↦ ‖T j j - contourCenter T‖₊) (Finset.mem_univ i)
  exact hle

/-- Strictly upper triangular part $N$ of a matrix $T$ (`N i j = T i j` if `i < j`, else `0`). -/
@[expose] def strictlyUpperPart {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i < j then T i j else 0

/-- Definitional unfolding of `strictlyUpperPart`. -/
lemma strictlyUpperPart_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    strictlyUpperPart T = Matrix.of fun i j ↦ if i < j then T i j else 0 := rfl

@[simp]
theorem strictlyUpperPart_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    strictlyUpperPart T i j = if i < j then T i j else 0 := rfl

/-- Entrywise modulus $|M|$ of a complex matrix (`(|M|) i j = ‖M i j‖`). -/
@[expose] def entrywiseModulus {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ‖M i j‖

/-- Definitional unfolding of `entrywiseModulus`. -/
lemma entrywiseModulus_def {m n : Type*} (M : Matrix m n ℂ) :
    entrywiseModulus M = Matrix.of fun i j ↦ ‖M i j‖ := rfl

@[simp]
theorem entrywiseModulus_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    entrywiseModulus M i j = ‖M i j‖ := rfl

end ContourGeometry

section CauchyRepresentation

/-- Parameterized Cauchy circle integrand
$g(t) = r e^{i t} E_{\alpha,\beta}(z_0 + r e^{i t}) ((z_0 + r e^{i t}) I - T)^{-1}$
(eqs. `(4.2)` and `(4.5)`). -/
@[expose] def cauchyIntegrand {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
      Complex.mittagLeffler (α : ℂ) (β : ℂ)
        (z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) •
    ((z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
      (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹

/-- Definitional unfolding of `cauchyIntegrand`. -/
lemma cauchyIntegrand_def {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyIntegrand α β z₀ r T t =
      ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
          Complex.mittagLeffler (α : ℂ) (β : ℂ)
            (z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) •
        ((z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
          (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ := rfl

private def IsStrictlyUpper {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → M i j = 0

private lemma isStrictlyUpper_strictlyUpperPart {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    IsStrictlyUpper (strictlyUpperPart T) := fun _ _ hij ↦ by simp [not_lt.mpr hij]

private lemma isStrictlyUpper_entrywiseModulus {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsStrictlyUpper M) : IsStrictlyUpper (entrywiseModulus M) := fun i j hij ↦ by
  simp [hM i j hij]

private lemma isStrictlyUpper_diagonal_mul {n : ℕ} {R : Type*} [Semiring R]
    (d : Fin n → R) {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    IsStrictlyUpper (Matrix.diagonal d * M) := fun i j hij ↦ by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, hM i j hij]

private lemma isStrictlyUpper_pow_apply_eq_zero {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : j ≤ l
    · rw [hM l j hlj, mul_zero]
    · rw [ih i l (by omega), zero_mul]

private lemma isStrictlyUpper_pow_eq_zero {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) : M ^ n = 0 := by
  ext i j; exact isStrictlyUpper_pow_apply_eq_zero hM n i j (by omega)

private lemma one_sub_mul_sum_range_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    (1 - M) * ∑ k ∈ Finset.range n, M ^ k = 1 := by
  calc (1 - M) * ∑ k ∈ Finset.range n, M ^ k
      = (∑ k ∈ Finset.range n, M ^ k) - M * ∑ k ∈ Finset.range n, M ^ k := by rw [sub_mul, one_mul]
    _ = 1 - M ^ n := by
        rw [Finset.mul_sum]; simp_rw [← pow_succ']
        have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (M ^ k - M ^ (k + 1)) = 1 - M ^ N := by
          intro N; induction N with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ']; abel
        rw [← Finset.sum_sub_distrib, htele n]
    _ = 1 := by rw [isStrictlyUpper_pow_eq_zero hM, sub_zero]

private lemma one_sub_inv_eq_sum_of_isStrictlyUpper {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    (1 - M)⁻¹ = ∑ k ∈ Finset.range n, M ^ k := by
  have hmul := one_sub_mul_sum_range_eq_one hM
  have hdet_mul : (1 - M).det * (∑ k ∈ Finset.range n, M ^ k).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hu : IsUnit (1 - M) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (IsUnit.of_mul_eq_one (∑ k ∈ Finset.range n, M ^ k).det hdet_mul)
  calc (1 - M)⁻¹ = (1 - M)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (1 - M)⁻¹ * ((1 - M) * ∑ k ∈ Finset.range n, M ^ k) := by rw [hmul]
    _ = ((1 - M)⁻¹ * (1 - M)) * ∑ k ∈ Finset.range n, M ^ k := (Matrix.mul_assoc _ _ _).symm
    _ = ∑ k ∈ Finset.range n, M ^ k := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]

private lemma isUnit_z_smul_one_sub {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {z : ℂ} (hz : ∀ i : Fin n, T i i ≠ z) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have htri : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.sub_apply, Matrix.smul_apply, hne, hT hij]
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ by simp [sub_ne_zero, (hz i).symm]

private lemma resolvent_eq_sum_diagonal_strictlyUpper {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) {z : ℂ}
    (hz : ∀ i : Fin n, T i i ≠ z) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ =
      (∑ k ∈ Finset.range n,
        (Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * strictlyUpperPart T) ^ k) *
      Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) := by
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ (z - T i i)⁻¹
  let Δ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ z - T i i
  let M : Matrix (Fin n) (Fin n) ℂ := Dinv * strictlyUpperPart T
  have hΔ_mul : Δ * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Δ, Dinv, mul_inv_cancel₀ (sub_ne_zero.mpr (hz i).symm)]
    · simp [Δ, Dinv, hij]
  have hdecomp : z • (1 : Matrix (Fin n) (Fin n) ℂ) - T = Δ * (1 - M) := by
    calc z • (1 : Matrix (Fin n) (Fin n) ℂ) - T
        = Δ - strictlyUpperPart T := by
          ext i j; rcases lt_trichotomy i j with hij | rfl | hij
          · simp [Δ, hij.ne, hij]
          · simp [Δ]
          · simp [Δ, hij.ne', not_lt.mpr hij.le, hT hij]
      _ = Δ * (1 - M) := by rw [mul_sub, mul_one, ← Matrix.mul_assoc, hΔ_mul, one_mul]
  have hM : IsStrictlyUpper M :=
    isStrictlyUpper_diagonal_mul _ (isStrictlyUpper_strictlyUpperPart T)
  have hΔ : IsUnit Δ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (Ne.isUnit (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hΔ_mul, Matrix.det_one])))
  rw [hdecomp, Matrix.mul_inv_rev, one_sub_inv_eq_sum_of_isStrictlyUpper hM]
  have hΔinv : Δ⁻¹ = Dinv := by
    rw [← mul_one Δ⁻¹, ← hΔ_mul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΔ), one_mul]
  rw [hΔinv]

private lemma continuousOn_list_sub_inv_prod {z₀ : ℂ} {r : ℝ} :
    ∀ L : List ℂ, (∀ w ∈ L, w ∈ Metric.ball z₀ r) →
      ContinuousOn (fun z ↦ (L.map fun w ↦ (z - w)⁻¹).prod) (Metric.sphere z₀ r) := by
  intro L hL
  induction L with
  | nil => simpa using continuousOn_const
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ContinuousOn.mul ?_ (ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw))
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr ?_
    intro h
    apply (Metric.mem_sphere.mp hz).not_lt
    dsimp only [id, Function.const_apply] at h
    rw [h]
    exact Metric.mem_ball.mp (hL u (List.mem_cons_self ..))

private lemma circleIntegral_list_sub_inv_prod_eq_zero {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) (L : List ℂ), L.length = m → 2 ≤ m → (∀ w ∈ L, w ∈ Metric.ball z₀ r) →
      (∮ z in C(z₀, r), (L.map fun w ↦ (z - w)⁻¹).prod) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L hlen hm hball
    by_cases hall : ∃ w : ℂ, ∀ u ∈ L, u = w
    · obtain ⟨w, hw⟩ := hall
      have hw_ball : w ∈ Metric.ball z₀ r := by
        cases L with
        | nil => simp at hlen; omega
        | cons u us => rw [← hw u (List.mem_cons_self ..)]; exact hball u (List.mem_cons_self ..)
      have hcongr : Set.EqOn (fun z ↦ (L.map fun u ↦ (z - u)⁻¹).prod)
          (fun z ↦ (z - w) ^ (-(m : ℤ))) (Metric.sphere z₀ r) := by
        intro z _
        dsimp only
        have hmap : L.map (fun u ↦ (z - u)⁻¹) = List.replicate L.length (z - w)⁻¹ :=
          List.ext_getElem (by simp) fun i hi _ ↦ by
            have hi' : i < L.length := by simpa using hi
            simp only [List.getElem_map, List.getElem_replicate]
            rw [hw L[i] (List.getElem_mem hi')]
        rw [hmap, List.prod_replicate, hlen, zpow_neg, zpow_natCast, inv_pow]
      have hne1 : -(m : ℤ) ≠ -1 := by
        intro h
        have hm1 : (m : ℤ) = 1 := neg_inj.mp h
        omega
      rw [circleIntegral.integral_congr hr.le hcongr,
        circleIntegral.integral_sub_zpow_of_ne hne1 z₀ w r]
    · push Not at hall
      cases L with
      | nil => simp at hlen; omega
      | cons w₁ L₁ =>
        obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := hall w₁
        have hw₂_mem₁ : w₂ ∈ L₁ := (List.mem_cons.mp hw₂_mem).resolve_left hw₂_ne
        let L' := L₁.erase w₂
        have hperm : (w₂ :: L').Perm L₁ := (List.perm_cons_erase hw₂_mem₁).symm
        have hperm_full : (w₁ :: L₁).Perm (w₁ :: w₂ :: L') := hperm.symm.cons w₁
        have hw₁_ball : w₁ ∈ Metric.ball z₀ r := hball w₁ (List.mem_cons_self ..)
        have hw₂_ball : w₂ ∈ Metric.ball z₀ r := hball w₂ hw₂_mem
        have hdiff : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw₂_ne.symm
        have hcongr : Set.EqOn (fun z ↦ ((w₁ :: L₁).map fun u ↦ (z - u)⁻¹).prod)
            (fun z ↦ (w₁ - w₂)⁻¹ * (((w₁ :: L').map fun u ↦ (z - u)⁻¹).prod -
              ((w₂ :: L').map fun u ↦ (z - u)⁻¹).prod)) (Metric.sphere z₀ r) := by
          intro z hz
          dsimp only
          have hz_ne1 : z - w₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
            (Metric.mem_sphere.mp hz).not_lt (h ▸ Metric.mem_ball.mp hw₁_ball)
          have hz_ne2 : z - w₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
            (Metric.mem_sphere.mp hz).not_lt (h ▸ Metric.mem_ball.mp hw₂_ball)
          rw [(hperm_full.map _).prod_eq]; simp only [List.map_cons, List.prod_cons]
          have hpf : (z - w₁)⁻¹ * (z - w₂)⁻¹ = (w₁ - w₂)⁻¹ * ((z - w₁)⁻¹ - (z - w₂)⁻¹) := by
            field_simp [hz_ne1, hz_ne2, hdiff]; ring
          calc (z - w₁)⁻¹ * ((z - w₂)⁻¹ * (L'.map fun u ↦ (z - u)⁻¹).prod)
              = ((z - w₁)⁻¹ * (z - w₂)⁻¹) * (L'.map fun u ↦ (z - u)⁻¹).prod := by ring
            _ = (w₁ - w₂)⁻¹ * ((z - w₁)⁻¹ * (L'.map fun u ↦ (z - u)⁻¹).prod -
                (z - w₂)⁻¹ * (L'.map fun u ↦ (z - u)⁻¹).prod) := by rw [hpf]; ring
        have hball' : ∀ u ∈ L', u ∈ Metric.ball z₀ r := fun u hu ↦
          hball u (hperm_full.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
        have hb1 : ∀ u ∈ w₁ :: L', u ∈ Metric.ball z₀ r := fun u hu ↦
          (List.mem_cons.mp hu).elim (· ▸ hw₁_ball) (hball' u)
        have hb2 : ∀ u ∈ w₂ :: L', u ∈ Metric.ball z₀ r := fun u hu ↦
          (List.mem_cons.mp hu).elim (· ▸ hw₂_ball) (hball' u)
        rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_const_mul,
          circleIntegral.integral_sub
            ((continuousOn_list_sub_inv_prod _ hb1).circleIntegrable hr.le)
            ((continuousOn_list_sub_inv_prod _ hb2).circleIntegrable hr.le)]
        have hlen_eq : m = L'.length + 2 := by
          have := hperm_full.length_eq
          simp only [List.length_cons] at this hlen
          omega
        rcases L' with _ | ⟨w₃, L''⟩
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [circleIntegral.integral_sub_inv_of_mem_ball hw₁_ball,
            circleIntegral.integral_sub_inv_of_mem_ball hw₂_ball, sub_self, mul_zero]
        · rw [ih (w₁ :: w₃ :: L'').length (by simp [hlen_eq]) (w₁ :: w₃ :: L'') rfl (by simp) hb1,
            ih (w₂ :: w₃ :: L'').length (by simp [hlen_eq]) (w₂ :: w₃ :: L'') rfl (by simp) hb2,
            sub_self, mul_zero]

private lemma circleIntegral_matrix_apply {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (f : ℂ → Matrix m₁ m₂ ℂ) (c : ℂ) (R : ℝ) (hf : CircleIntegrable f c R) (i : m₁) (j : m₂) :
    (∮ z in C(c, R), f z) i j = ∮ z in C(c, R), f z i j := by
  let L : Matrix m₁ m₂ ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  have h1 : L (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv (circleMap c R) θ) • f (circleMap c R θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        L ((deriv (circleMap c R) θ) • f (circleMap c R θ)) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm L hf.out).symm
  have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      L ((deriv (circleMap c R) θ) • f (circleMap c R θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (circleMap c R) θ) • L (f (circleMap c R θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ L.map_smul _ _
  exact h1.trans h2

private lemma const_mul_list_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map fun x ↦ c * x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [mul_add, ih]

private lemma circleIntegrable_zero {E : Type*} [NormedAddCommGroup E]
    (c : ℂ) (r : ℝ) : CircleIntegrable (fun _ : ℂ ↦ (0 : E)) c r := by
  unfold CircleIntegrable
  simp [intervalIntegrable_const]

private lemma circleIntegrable_add {E : Type*} [NormedAddCommGroup E]
    {f g : ℂ → E} {c : ℂ} {r : ℝ}
    (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r) :
    CircleIntegrable (fun z ↦ f z + g z) c r := by
  unfold CircleIntegrable at hf hg ⊢
  simpa [smul_add] using hf.add hg

private lemma circleIntegrable_finset_sum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) {f : ι → ℂ → E} {c : ℂ} {r : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c r := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t ha iht =>
    intro hf
    have hfun : (fun z ↦ ∑ j ∈ insert a t, f j z) = fun z ↦ f a z + ∑ j ∈ t, f j z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfun]
    exact circleIntegrable_add (hf a (Finset.mem_insert_self a t))
      (iht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma circleIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c, r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, r), f i z := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp [circleIntegral]
  | @insert i s hi ih =>
    intro hf
    have hfun : (fun z ↦ ∑ j ∈ insert i s, f j z) = fun z ↦ f i z + ∑ j ∈ s, f j z :=
      funext fun z ↦ Finset.sum_insert hi
    rw [hfun, circleIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (circleIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma circleIntegral_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → Matrix (Fin n) (Fin n) ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c, r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, r), f i z := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp [circleIntegral]
  | @insert i s hi ih =>
    intro hf
    have hfun : (fun z ↦ ∑ j ∈ insert i s, f j z) = fun z ↦ f i z + ∑ j ∈ s, f j z :=
      funext fun z ↦ Finset.sum_insert hi
    rw [hfun, circleIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (circleIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_finset_sum_fun {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simpa using continuousOn_const
  | @insert i s hi ih =>
    intro hf
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma circleIntegral_nilpotent_term_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    {r : ℝ} (hr : spectralSpread T < r) {k : ℕ} (hk : 1 ≤ k) :
    (∮ z in C(contourCenter T, r),
      ((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * strictlyUpperPart T) ^ k) *
        Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) = 0 := by
  let z₀ := contourCenter T
  let N := strictlyUpperPart T
  have hr_pos : 0 < r := (spectralSpread_nonneg T).trans_lt hr
  have hdiag_ball : ∀ i : Fin n, T i i ∈ Metric.ball z₀ r := fun i ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_diag_sub_contourCenter_le_spectralSpread T i).trans_lt hr
  have hterm_entry : ∀ (k : ℕ) (a b : Fin n),
      ∃ terms : List (ℂ × List (Fin n)),
        (∀ p ∈ terms, p.2.length = k + 1) ∧
        ∀ z : ℂ, (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
          Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) a b =
          (terms.map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum := by
    intro k
    induction k with
    | zero =>
      intro a b; by_cases hab : a = b
      · subst hab; exact ⟨[(1, [a])], by simp, fun _ ↦ by simp⟩
      · exact ⟨[], by simp, fun _ ↦ by simp [hab]⟩
    | succ k ih =>
      intro a b
      have hsub : ∀ l : Fin n, ∃ terms_l : List (ℂ × List (Fin n)),
          (∀ p ∈ terms_l, p.2.length = k + 2) ∧
          ∀ z : ℂ, (z - T a a)⁻¹ *
            (N a l * (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
              Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) l b) =
            (terms_l.map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum := by
        intro l; obtain ⟨ts, hts_len, hts_eq⟩ := ih l b
        refine ⟨ts.map fun p ↦ (N a l * p.1, a :: p.2), ?_, ?_⟩
        · intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; simp [hts_len p hp]
        · intro z
          rw [← mul_assoc, hts_eq z, const_mul_list_sum, List.map_map]
          congr 1
          clear hts_len hts_eq
          induction ts with
          | nil => rfl
          | cons p ps ihps =>
            simp only [List.map_cons, List.prod_cons, Function.comp_def]
            exact congrArg₂ (· :: ·) (by ring) ihps
      choose ts hts_len hts_eq using hsub
      refine ⟨(Finset.univ.toList).flatMap ts, ?_, ?_⟩
      · intro p hp; rcases List.mem_flatMap.mp hp with ⟨l, _, hpl⟩; exact hts_len l p hpl
      · intro z
        have hpow : ((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ (k + 1)) *
            Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) =
            (Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) *
              (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
                Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) := by
          rw [pow_succ', Matrix.mul_assoc]
        rw [hpow, Matrix.mul_apply]
        have hrow : ∀ l : Fin n,
            (Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) a l *
              (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
                Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) l b =
            (z - T a a)⁻¹ * (N a l *
              (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
                Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) l b) := fun l ↦ by
          rw [Matrix.mul_apply]; simp [Matrix.diagonal_apply, mul_assoc]
        simp_rw [hrow]
        have hsum_univ : (∑ i : Fin n, (z - T a a)⁻¹ * (N a i *
          (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
            Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) i b)) =
          ((Finset.univ : Finset (Fin n)).toList.map fun i ↦ (z - T a a)⁻¹ * (N a i *
            (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
              Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) i b)).sum := by
          rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
          congr 1; ext x; simp
        have hflat : ∀ L : List (Fin n),
            ((L.flatMap ts).map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum =
            (L.map fun l ↦
              ((ts l).map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum).sum := by
          intro L; induction L with
          | nil => simp
          | cons l ls ihL => simp [List.flatMap_cons, List.map_append, List.sum_append, ihL]
        rw [hsum_univ, hflat]
        congr 2; ext l; exact hts_eq l z
  have hcont_terms : ∀ ts : List (ℂ × List (Fin n)),
      ContinuousOn (fun z ↦ (ts.map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum)
        (Metric.sphere z₀ r) := by
    intro ts; induction ts with
    | nil => simpa using continuousOn_const
    | cons p ps ihps =>
      simp only [List.map_cons, List.sum_cons]
      have hmap : (fun z ↦ (p.2.map fun i ↦ (z - T i i)⁻¹).prod) =
          (fun z ↦ ((p.2.map fun i ↦ T i i).map fun w ↦ (z - w)⁻¹).prod) := by
        ext z; simp [List.map_map, Function.comp_def]
      refine (continuousOn_const.mul ?_).add ihps
      rw [hmap]
      exact continuousOn_list_sub_inv_prod _ fun w hw ↦ by
        rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hdiag_ball i
  have hterms_zero : ∀ ts : List (ℂ × List (Fin n)),
      (∀ p ∈ ts, p.2.length = k + 1) →
      (∮ z in C(z₀, r),
        (ts.map fun p ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod).sum) = 0 := by
    intro ts
    induction ts with
    | nil => intro _; simp [circleIntegral]
    | cons p ps ihps =>
      intro hlen
      simp only [List.map_cons, List.sum_cons]
      have hp_cont : ContinuousOn
          (fun z ↦ p.1 * (p.2.map fun i ↦ (z - T i i)⁻¹).prod) (Metric.sphere z₀ r) := by
        simpa using hcont_terms [p]
      have hmap_eq : (fun z : ℂ ↦ (p.2.map fun i ↦ (z - T i i)⁻¹).prod) =
          (fun z : ℂ ↦ ((p.2.map fun i ↦ T i i).map fun w ↦ (z - w)⁻¹).prod) := by
        ext z; simp [List.map_map, Function.comp_def]
      rw [circleIntegral.integral_add (hp_cont.circleIntegrable hr_pos.le)
          ((hcont_terms ps).circleIntegrable hr_pos.le),
        ihps fun q hq ↦ hlen q (List.mem_cons_of_mem _ hq), add_zero,
        circleIntegral.integral_const_mul, hmap_eq,
        circleIntegral_list_sub_inv_prod_eq_zero hr_pos (k + 1) (p.2.map fun i ↦ T i i)
          (by simp [hlen p (List.mem_cons_self ..)]) (by omega)
          (fun w hw ↦ by rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hdiag_ball i),
        mul_zero]
  have hci_mat : CircleIntegrable (fun z ↦
      ((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
        Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) z₀ r := by
    refine ContinuousOn.circleIntegrable hr_pos.le ?_
    change ContinuousOn (fun z (a b : Fin n) ↦
      (((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
        Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) a b) (Metric.sphere z₀ r)
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
    obtain ⟨ts, _, hts_eq⟩ := hterm_entry k a b; simp_rw [hts_eq]; exact hcont_terms ts
  ext a b
  rw [circleIntegral_matrix_apply _ z₀ r hci_mat a b]
  obtain ⟨ts, hts_len, hts_eq⟩ := hterm_entry k a b; simp_rw [hts_eq]
  exact hterms_zero ts hts_len

private lemma continuousOn_resolvent_sphere {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {r : ℝ} (hr : spectralSpread T < r) :
    ContinuousOn (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)
      (Metric.sphere (contourCenter T) r) := by
  let z₀ := contourCenter T
  have hne_sphere : ∀ z ∈ Metric.sphere z₀ r, ∀ i : Fin n, T i i ≠ z := by
    intro z hz i h; subst h
    have hball : T i i ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_diag_sub_contourCenter_le_spectralSpread T i).trans_lt hr
    exact (Metric.mem_sphere.mp hz).not_lt (Metric.mem_ball.mp hball)
  have hcongr : Set.EqOn (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)
      (fun z ↦ (∑ k ∈ Finset.range n,
        (Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * strictlyUpperPart T) ^ k) *
        Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)) (Metric.sphere z₀ r) := fun z hz ↦ by
    dsimp only
    rw [resolvent_eq_sum_diagonal_strictlyUpper hT (hne_sphere z hz), Finset.sum_mul]
  refine ContinuousOn.congr ?_ hcongr
  have hdiag_cont : ContinuousOn (fun z ↦ Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹))
      (Metric.sphere z₀ r) := by
    change ContinuousOn (fun z (i j : Fin n) ↦
      Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) i j) (Metric.sphere z₀ r)
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
        sub_ne_zero.mpr (hne_sphere z hz i).symm
    · simp [hij, continuousOn_const]
  exact (continuousOn_finset_sum_fun (Finset.range n) fun k _ ↦
    (hdiag_cont.mul continuousOn_const).pow k).mul hdiag_cont

/-- Cauchy circle integral of the resolvent around `contourCenter T` of radius `r > d` equals
$(2\pi i) I$ for upper-triangular $T$. -/
theorem circleIntegral_resolvent_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {r : ℝ} (hr : spectralSpread T < r) :
    (∮ z in C(contourCenter T, r),
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) =
      (2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let z₀ := contourCenter T
  let N := strictlyUpperPart T
  have hr_pos : 0 < r := (spectralSpread_nonneg T).trans_lt hr
  have hdiag_ball : ∀ i : Fin n, T i i ∈ Metric.ball z₀ r := fun i ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_diag_sub_contourCenter_le_spectralSpread T i).trans_lt hr
  have hne_sphere : ∀ z ∈ Metric.sphere z₀ r, ∀ i : Fin n, T i i ≠ z := by
    intro z hz i h; subst h
    exact (Metric.mem_sphere.mp hz).not_lt (Metric.mem_ball.mp (hdiag_ball i))
  let F : ℕ → ℂ → Matrix (Fin n) (Fin n) ℂ := fun k z ↦
    ((Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * N) ^ k) *
      Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹)
  have hcongr : Set.EqOn (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)
      (fun z ↦ ∑ k ∈ Finset.range n, F k z) (Metric.sphere z₀ r) := fun z hz ↦ by
    dsimp only [F]
    rw [resolvent_eq_sum_diagonal_strictlyUpper hT (hne_sphere z hz), Finset.sum_mul]
  have hF_ci : ∀ k : ℕ, CircleIntegrable (F k) z₀ r := by
    intro k
    have hdiag_cont : ContinuousOn (fun z ↦ Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹))
        (Metric.sphere z₀ r) := by
      change ContinuousOn (fun z (i j : Fin n) ↦
        Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) i j) (Metric.sphere z₀ r)
      rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
          sub_ne_zero.mpr (hne_sphere z hz i).symm
      · simp [hij, continuousOn_const]
    exact (((hdiag_cont.mul continuousOn_const).pow k).mul hdiag_cont).circleIntegrable hr_pos.le
  rw [circleIntegral.integral_congr hr_pos.le hcongr,
    circleIntegral_finset_sum (Finset.range n) fun k _ ↦ hF_ci k]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [Finset.sum_eq_single 0]
    · ext a b
      rw [circleIntegral_matrix_apply _ z₀ r (hF_ci 0) a b]
      by_cases hab : a = b
      · subst hab
        have h0 : ∀ z : ℂ, F 0 z a a = (z - T a a)⁻¹ := fun z ↦ by simp [F]
        simp_rw [h0]
        rw [circleIntegral.integral_sub_inv_of_mem_ball (hdiag_ball a)]
        simp [smul_eq_mul]
      · have h0 : ∀ z : ℂ, F 0 z a b = 0 := fun z ↦ by simp [F, hab]
        simp_rw [h0]
        simp [circleIntegral, hab]
    · intro k _ hk; exact circleIntegral_nilpotent_term_eq_zero hr (Nat.pos_of_ne_zero hk)
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hn))

/-- Cauchy circle integral of $z^p (z I - T)^{-1}$ around `contourCenter T` of radius `r > d`
equals $(2\pi i) T^p$ for upper-triangular $T$ and every $p \in \mathbb{N}$. -/
theorem circleIntegral_pow_smul_resolvent_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {r : ℝ} (hr : spectralSpread T < r) (p : ℕ) :
    (∮ z in C(contourCenter T, r),
        z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) =
      (2 * Real.pi * Complex.I : ℂ) • T ^ p := by
  let z₀ := contourCenter T
  have hr_pos : 0 < r := (spectralSpread_nonneg T).trans_lt hr
  have hne_sphere : ∀ z ∈ Metric.sphere z₀ r, ∀ i : Fin n, T i i ≠ z := by
    intro z hz i h; subst h
    have hball : T i i ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_diag_sub_contourCenter_le_spectralSpread T i).trans_lt hr
    exact (Metric.mem_sphere.mp hz).not_lt (Metric.mem_ball.mp hball)
  have hres_cont := continuousOn_resolvent_sphere hT hr
  have hres_ci : CircleIntegrable (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) z₀ r :=
    hres_cont.circleIntegrable hr_pos.le
  have hsplit : Set.EqOn (fun z ↦ z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)
      (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p +
        ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k) (Metric.sphere z₀ r) := by
    intro z hz
    have hu : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T) :=
      isUnit_z_smul_one_sub hT (hne_sphere z hz)
    have htele : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T) *
        ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k =
        z ^ p • (1 : Matrix (Fin n) (Fin n) ℂ) - T ^ p := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∀ k ∈ Finset.range p,
          (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * (z ^ (p - 1 - k) • T ^ k) =
            z ^ (p - k) • T ^ k := fun k hk ↦ by
        have hkp : k < p := Finset.mem_range.mp hk
        rw [Matrix.smul_mul, one_mul, smul_smul, ← pow_succ',
          show p - 1 - k + 1 = p - k by omega]
      have h2 : ∀ k ∈ Finset.range p,
          T * (z ^ (p - 1 - k) • T ^ k) = z ^ (p - 1 - k) • T ^ (k + 1) := fun k _ ↦ by
        rw [Matrix.mul_smul, ← pow_succ']
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_sub_distrib]
      have hshift : ∀ k ∈ Finset.range p,
          z ^ (p - k) • T ^ k - z ^ (p - 1 - k) • T ^ (k + 1) =
            z ^ (p - k) • T ^ k - z ^ (p - (k + 1)) • T ^ (k + 1) := fun k _ ↦ by
        rw [show p - 1 - k = p - (k + 1) by omega]
      rw [Finset.sum_congr rfl hshift, Finset.sum_range_sub' (fun k ↦ z ^ (p - k) • T ^ k) p]
      simp
    calc z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹
        = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ *
            (z ^ p • (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ *
            (T ^ p + (z ^ p • (1 : Matrix (Fin n) (Fin n) ℂ) - T ^ p)) := by rw [add_sub_cancel]
      _ = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p +
            ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ *
              (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)) *
              ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k := by
          rw [mul_add, ← htele, Matrix.mul_assoc]
      _ = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p +
            ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), one_mul]
  have hres_mul_cont :
      ContinuousOn (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p)
        (Metric.sphere z₀ r) := by
    change ContinuousOn (fun z (a b : Fin n) ↦
      ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p) a b) (Metric.sphere z₀ r)
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
    simp_rw [Matrix.mul_apply]
    refine continuousOn_finset_sum_fun Finset.univ fun l _ ↦ ?_
    exact ((continuous_apply l).comp_continuousOn
      ((continuous_apply a).comp_continuousOn hres_cont)).mul continuousOn_const
  have hres_mul_ci :
      CircleIntegrable (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p) z₀ r :=
    hres_mul_cont.circleIntegrable hr_pos.le
  have hpoly_cont : ContinuousOn (fun z ↦ ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k)
      (Metric.sphere z₀ r) := by
    change ContinuousOn (fun z (a b : Fin n) ↦
      (∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k) a b) (Metric.sphere z₀ r)
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuousOn_finset_sum_fun (Finset.range p) fun k _ ↦
      (continuousOn_id.pow (p - 1 - k)).mul continuousOn_const
  have hpoly_ci : CircleIntegrable (fun z ↦ ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k) z₀ r :=
    hpoly_cont.circleIntegrable hr_pos.le
  have hpoly_zero : (∮ z in C(z₀, r), ∑ k ∈ Finset.range p, z ^ (p - 1 - k) • T ^ k) = 0 := by
    ext a b
    rw [circleIntegral_matrix_apply _ z₀ r hpoly_ci a b, Matrix.zero_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hci_k : ∀ k ∈ Finset.range p,
        CircleIntegrable (fun z : ℂ ↦ z ^ (p - 1 - k) * (T ^ k) a b) z₀ r := fun k _ ↦
      ((continuousOn_id.pow (p - 1 - k)).mul continuousOn_const).circleIntegrable hr_pos.le
    rw [circleIntegral_finset_sum_complex (Finset.range p) hci_k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine DiffContOnCl.circleIntegral_eq_zero hr_pos.le (Differentiable.diffContOnCl ?_)
    fun_prop
  have hmul_comm : (∮ z in C(z₀, r), (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ * T ^ p) =
      (∮ z in C(z₀, r), (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) * T ^ p := by
    ext a b
    rw [circleIntegral_matrix_apply _ z₀ r hres_mul_ci a b, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have hci_entry : ∀ l : Fin n,
        CircleIntegrable (fun z ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ a l * (T ^ p) l b)
          z₀ r := fun l ↦
      (((continuous_apply l).comp_continuousOn
        ((continuous_apply a).comp_continuousOn hres_cont)).mul
        continuousOn_const).circleIntegrable hr_pos.le
    rw [circleIntegral_finset_sum_complex (Finset.univ : Finset (Fin n)) fun l _ ↦ hci_entry l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomm : (fun z : ℂ ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ a l * (T ^ p) l b) =
        fun z : ℂ ↦ (T ^ p) l b * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ a l :=
      funext fun z ↦ mul_comm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ a l) ((T ^ p) l b)
    rw [hcomm, circleIntegral.integral_const_mul,
      circleIntegral_matrix_apply _ z₀ r hres_ci a l, mul_comm]
  rw [circleIntegral.integral_congr hr_pos.le hsplit,
    circleIntegral.integral_add hres_mul_ci hpoly_ci,
    hpoly_zero, add_zero, hmul_comm, circleIntegral_resolvent_eq hT hr, smul_mul_assoc,
    Matrix.one_mul]

/-- Cauchy circle integral formula for the matrix Mittag-Leffler function (`\label{cauchy}`,
eqs. `(1.2)` and `(4.1)`):
$$E_{\alpha,\beta}(T) = \frac{1}{2\pi i} \oint_{|z - z_0| = r}
E_{\alpha,\beta}(z) (z I - T)^{-1}\,dz.$$ -/
theorem matrixMittagLeffler_eq_circleIntegral {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {α : ℝ} (hα : 0 < α) (β : ℝ) {r : ℝ}
    (hr : spectralSpread T < r) :
    matrixMittagLeffler α β T =
      ((2 * Real.pi * Complex.I : ℂ))⁻¹ •
        ∮ z in C(contourCenter T, r),
          Complex.mittagLeffler (α : ℂ) (β : ℂ) z •
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ := by
  let z₀ := contourCenter T
  have hr_pos : 0 < r := (spectralSpread_nonneg T).trans_lt hr
  have hres_cont := continuousOn_resolvent_sphere hT hr
  obtain ⟨B, hB⟩ := (isCompact_sphere z₀ r).exists_bound_of_continuousOn hres_cont
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right _ _
  have hres_bound : ∀ z ∈ Metric.sphere z₀ r,
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹‖ ≤ B₀ := fun z hz ↦
    (hB z hz).trans (le_max_left _ _)
  let R₀ : ℝ := ‖z₀‖ + r
  have hR₀_nonneg : 0 ≤ R₀ := by positivity
  have hdom_sum : Summable fun p : ℕ ↦
      R₀ ^ p / ‖Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ))‖ :=
    Complex.summable_pow_div_norm_Gamma (by rw [Complex.ofReal_re]; exact hα) (β : ℂ) hR₀_nonneg
  let S : ℕ → Matrix (Fin n) (Fin n) ℂ := fun N ↦
    ∑ p ∈ Finset.range N,
      (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ •
        ∮ z in C(z₀, r), z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹
  have hS_eq : ∀ N : ℕ, S N = (2 * Real.pi * Complex.I : ℂ) •
      ∑ p ∈ Finset.range N,
        (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ • T ^ p := fun N ↦ by
    simp only [S, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [circleIntegral_pow_smul_resolvent_eq hT hr p, smul_comm]
  have hlim1 : Filter.Tendsto S Filter.atTop
      (nhds ((2 * Real.pi * Complex.I : ℂ) • matrixMittagLeffler α β T)) := by
    have hS_fun : S = fun N ↦ (2 * Real.pi * Complex.I : ℂ) • ∑ p ∈ Finset.range N,
        (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ • T ^ p := funext hS_eq
    rw [hS_fun, matrixMittagLeffler_def]
    exact ((hasSum_matrixMittagLeffler hα β T).tendsto_sum_nat).const_smul _
  let I_full : Matrix (Fin n) (Fin n) ℂ :=
    ∮ z in C(z₀, r), Complex.mittagLeffler (α : ℂ) (β : ℂ) z •
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹
  have hlim2 : Filter.Tendsto S Filter.atTop (nhds I_full) := by
    change Filter.Tendsto (fun N (i j : Fin n) ↦ S N i j) Filter.atTop
      (nhds fun i j ↦ I_full i j)
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C₀ : ℝ := 2 * Real.pi * r * B₀ + 1
    have hC₀ : 0 < C₀ := by positivity
    let a_dom : ℕ → ℝ := fun p ↦ R₀ ^ p / ‖Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ))‖
    have htail_lim : Filter.Tendsto (fun N ↦ ∑' p : ℕ, a_dom (p + N)) Filter.atTop (nhds 0) := by
      have hsub : (fun N ↦ ∑' p : ℕ, a_dom (p + N)) =
          fun N ↦ (∑' p : ℕ, a_dom p) - ∑ p ∈ Finset.range N, a_dom p := by
        ext N; exact eq_sub_of_add_eq' (hdom_sum.sum_add_tsum_nat_add N)
      rw [hsub, ← sub_self (∑' p : ℕ, a_dom p)]
      exact tendsto_const_nhds.sub hdom_sum.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / C₀) (div_pos hε hC₀)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    refine ((norm_le_pi_norm (S N i - I_full i) j).trans
      (norm_le_pi_norm (S N - I_full) i)).trans_lt ?_
    have hpow_ci : ∀ p : ℕ, CircleIntegrable
        (fun z ↦ (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ •
          (z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)) z₀ r := fun p ↦
      ((continuousOn_const (c := (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹)).smul
        ((continuousOn_id.pow p).smul hres_cont)).circleIntegrable hr_pos.le
    have hml_cont : ContinuousOn (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (Metric.sphere z₀ r) :=
      (Complex.differentiable_mittagLeffler
        (by rw [Complex.ofReal_re]; exact hα) (β : ℂ)).continuous.continuousOn
    have hfull_ci : CircleIntegrable
        (fun z ↦ Complex.mittagLeffler (α : ℂ) (β : ℂ) z •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) z₀ r :=
      (hml_cont.smul hres_cont).circleIntegrable hr_pos.le
    have hsmul_int : ∀ p : ℕ,
        (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ •
          ∮ z in C(z₀, r), z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ =
        ∮ z in C(z₀, r), (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ •
          (z ^ p • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) := by
      intro p
      let c : ℂ := (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹
      let Sc : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
        c • ContinuousLinearMap.id ℂ (Matrix (Fin n) (Fin n) ℂ)
      have h1 : Sc (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (circleMap z₀ r) θ) •
            (circleMap z₀ r θ ^ p • (circleMap z₀ r θ • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Sc ((deriv (circleMap z₀ r) θ) •
              (circleMap z₀ r θ ^ p • (circleMap z₀ r θ • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)) :=
        (ContinuousLinearMap.intervalIntegral_comp_comm Sc
          (((continuousOn_id.pow p).smul hres_cont).circleIntegrable hr_pos.le).out).symm
      have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Sc ((deriv (circleMap z₀ r) θ) •
            (circleMap z₀ r θ ^ p • (circleMap z₀ r θ • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (deriv (circleMap z₀ r) θ) •
              Sc (circleMap z₀ r θ ^ p •
                (circleMap z₀ r θ • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) :=
        intervalIntegral.integral_congr fun θ _ ↦ Sc.map_smul _ _
      exact h1.trans h2
    have hS_int : S N = ∮ z in C(z₀, r),
        (∑ p ∈ Finset.range N,
          (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ * z ^ p) •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ := by
      simp only [S, hsmul_int]
      rw [← circleIntegral_finset_sum (Finset.range N) fun p _ ↦ hpow_ci p]
      refine circleIntegral.integral_congr hr_pos.le fun z _ ↦ ?_
      simp [Finset.sum_smul, smul_smul]
    have hsum_ci : CircleIntegrable (fun z ↦
        (∑ p ∈ Finset.range N,
          (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ * z ^ p) •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) z₀ r :=
      ((continuousOn_finset_sum_fun (Finset.range N) fun p _ ↦
        continuousOn_const.mul (continuousOn_id.pow p)).smul hres_cont).circleIntegrable hr_pos.le
    rw [hS_int, ← circleIntegral.integral_sub hsum_ci hfull_ci]
    have htail_nonneg : 0 ≤ ∑' p : ℕ, R₀ ^ (p + N) /
        ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ := tsum_nonneg fun _ ↦ by positivity
    have htail_bound : ∑' p : ℕ, R₀ ^ (p + N) /
        ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ < ε / C₀ := by
      have h := hN₀ N hN
      rwa [dist_zero_right, Real.norm_of_nonneg htail_nonneg] at h
    have hnorm_le : ‖∮ z in C(z₀, r),
        ((∑ p ∈ Finset.range N,
          (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ * z ^ p) •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ -
        Complex.mittagLeffler (α : ℂ) (β : ℂ) z •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹)‖ ≤
        2 * Real.pi * r * ((∑' p : ℕ, R₀ ^ (p + N) /
          ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖) * B₀) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le fun z hz ↦ ?_
      rw [← sub_smul, norm_smul]
      have hz_norm : ‖z‖ ≤ R₀ := by
        have hzs : dist z z₀ = r := Metric.mem_sphere.mp hz
        rw [dist_eq_norm] at hzs
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ = R₀ := by rw [hzs]
      have hml_split :=
        ((Complex.hasSum_mittagLeffler
          (by rw [Complex.ofReal_re]; exact hα) (β : ℂ) z).summable).sum_add_tsum_nat_add N
      rw [Complex.mittagLeffler_def, ← hml_split]
      have hdiff_eq : (∑ p ∈ Finset.range N,
            (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ * z ^ p) -
          ((∑ p ∈ Finset.range N,
            z ^ p / Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ))) +
            ∑' p : ℕ, z ^ (p + N) /
              Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))) =
          -(∑' p : ℕ, z ^ (p + N) /
              Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))) := by
        have h1 : (∑ p ∈ Finset.range N,
            (Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)))⁻¹ * z ^ p) =
            ∑ p ∈ Finset.range N, z ^ p / Complex.Gamma ((α : ℂ) * (p : ℂ) + (β : ℂ)) :=
          Finset.sum_congr rfl fun _ _ ↦ (div_eq_inv_mul _ _).symm
        rw [h1]; ring
      rw [hdiff_eq, norm_neg]
      have hsumm_shift : Summable fun p : ℕ ↦
          R₀ ^ (p + N) / ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ :=
        (summable_nat_add_iff N).mpr hdom_sum
      have hterm_le : ∀ p : ℕ, ‖z ^ (p + N) /
          Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ ≤
          R₀ ^ (p + N) / ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ := fun p ↦ by
        rw [norm_div, norm_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hz_norm _) (norm_nonneg _)
      have hsumm_norm : Summable fun p : ℕ ↦
          ‖z ^ (p + N) / Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ :=
        hsumm_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      have htsum_norm : ‖∑' p : ℕ, z ^ (p + N) /
          Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ ≤
          ∑' p : ℕ, R₀ ^ (p + N) /
            ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖ :=
        (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_le_tsum hterm_le hsumm_shift)
      exact mul_le_mul htsum_norm (hres_bound z hz) (norm_nonneg _) htail_nonneg
    calc ‖∮ z in C(z₀, r), _‖
        ≤ 2 * Real.pi * r * ((∑' p : ℕ, R₀ ^ (p + N) /
            ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖) * B₀) := hnorm_le
      _ = (2 * Real.pi * r * B₀) * (∑' p : ℕ, R₀ ^ (p + N) /
            ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖) := by ring
      _ ≤ C₀ * (∑' p : ℕ, R₀ ^ (p + N) /
            ‖Complex.Gamma ((α : ℂ) * ((p + N : ℕ) : ℂ) + (β : ℂ))‖) :=
          mul_le_mul_of_nonneg_right (by simp [C₀]) htail_nonneg
      _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left htail_bound hC₀
      _ = ε := mul_div_cancel₀ ε hC₀.ne'
  have hlim1' : @Filter.Tendsto ℕ (Matrix (Fin n) (Fin n) ℂ) S Filter.atTop
      (@nhds (Matrix (Fin n) (Fin n) ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        ((2 * Real.pi * Complex.I : ℂ) • matrixMittagLeffler α β T)) := hlim1
  have hI_eq : (2 * Real.pi * Complex.I : ℂ) • matrixMittagLeffler α β T =
      ∮ z in C(contourCenter T, r),
        Complex.mittagLeffler (α : ℂ) (β : ℂ) z •
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ :=
    tendsto_nhds_unique hlim1' hlim2
  rw [← hI_eq, inv_smul_smul₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]

/-- Parameterized Cauchy integral representation (`\label{cauchy-2}`, eq. `(4.2)`):
$$E_{\alpha,\beta}(T) = \frac{1}{2\pi} \int_0^{2\pi}
r e^{it} E_{\alpha,\beta}(z_0 + r e^{it}) ((z_0 + r e^{it}) I - T)^{-1}\,dt.$$ -/
theorem matrixMittagLeffler_eq_intervalIntegral_cauchy {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {r : ℝ} (hr : spectralSpread T < r) :
    matrixMittagLeffler α β T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
        ∫ t in (0 : ℝ)..(2 * Real.pi), cauchyIntegrand α β (contourCenter T) r T t := by
  rw [matrixMittagLeffler_eq_circleIntegral hT hα β hr, circleIntegral]
  have hcongr : ∀ t : ℝ, (deriv (circleMap (contourCenter T) r) t) •
      (Complex.mittagLeffler (α : ℂ) (β : ℂ) (circleMap (contourCenter T) r t) •
        (circleMap (contourCenter T) r t • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹) =
      Complex.I • cauchyIntegrand α β (contourCenter T) r T t := fun t ↦ by
    rw [deriv_circleMap, cauchyIntegrand_def]; simp only [circleMap, zero_add, smul_smul]; ring_nf
  simp_rw [hcongr, intervalIntegral.integral_smul, smul_smul]
  congr 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp [hI]

end CauchyRepresentation

section IntegrandDerivatives

/-- First scalar factor $g_1(t) = r e^{it}$ (`\label{g1}`, eq. `(4.6)`). -/
@[expose] def cauchyFactor1 (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

/-- Definitional unfolding of `cauchyFactor1`. -/
lemma cauchyFactor1_def (r t : ℝ) :
    cauchyFactor1 r t = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := rfl

/-- Second scalar factor $g_2(t) = E_{\alpha,\beta}(z_0 + r e^{it})$ (`\label{g2}`, eq. `(4.7)`). -/
@[expose] def cauchyFactor2 (α β : ℝ) (z₀ : ℂ) (r t : ℝ) : ℂ :=
  Complex.mittagLeffler (α : ℂ) (β : ℂ) (z₀ + cauchyFactor1 r t)

/-- Definitional unfolding of `cauchyFactor2`. -/
lemma cauchyFactor2_def (α β : ℝ) (z₀ : ℂ) (r t : ℝ) :
    cauchyFactor2 α β z₀ r t =
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (z₀ + cauchyFactor1 r t) := rfl

/-- Matrix resolvent factor $g_3(t) = ((z_0 + r e^{it}) I - T)^{-1}$
(`\label{g3}`, eq. `(4.8)`). -/
@[expose] def cauchyFactor3 {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((z₀ + cauchyFactor1 r t) • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹

/-- Definitional unfolding of `cauchyFactor3`. -/
lemma cauchyFactor3_def {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyFactor3 z₀ r T t =
      ((z₀ + cauchyFactor1 r t) • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ := rfl

/-- Factorization $g(t) = (g_1(t) g_2(t)) \cdot g_3(t)$. -/
theorem cauchyIntegrand_eq_factors {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyIntegrand α β z₀ r T t =
      (cauchyFactor1 r t * cauchyFactor2 α β z₀ r t) • cauchyFactor3 z₀ r T t := rfl

/-- First derivative $g'_1(t) = r i e^{it}$. -/
@[expose] def cauchyFactor1Deriv (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I)

/-- Definitional unfolding of `cauchyFactor1Deriv`. -/
lemma cauchyFactor1Deriv_def (r t : ℝ) :
    cauchyFactor1Deriv r t = (r : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I) := rfl

/-- Second derivative $g''_1(t) = r i^2 e^{it}$. -/
@[expose] def cauchyFactor1Deriv2 (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.I ^ 2 * Complex.exp ((t : ℂ) * Complex.I)

/-- Definitional unfolding of `cauchyFactor1Deriv2`. -/
lemma cauchyFactor1Deriv2_def (r t : ℝ) :
    cauchyFactor1Deriv2 r t = (r : ℂ) * Complex.I ^ 2 * Complex.exp ((t : ℂ) * Complex.I) := rfl

/-- First derivative $g'_2(t) = E'_{\alpha,\beta}(z_0 + r e^{it}) (r i e^{it})$. -/
@[expose] def cauchyFactor2Deriv (α β : ℝ) (z₀ : ℂ) (r t : ℝ) : ℂ :=
  deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (z₀ + cauchyFactor1 r t) *
    cauchyFactor1Deriv r t

/-- Definitional unfolding of `cauchyFactor2Deriv`. -/
lemma cauchyFactor2Deriv_def (α β : ℝ) (z₀ : ℂ) (r t : ℝ) :
    cauchyFactor2Deriv α β z₀ r t =
      deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (z₀ + cauchyFactor1 r t) *
        cauchyFactor1Deriv r t := rfl

/-- Second derivative
$g''_2(t) = E''_{\alpha,\beta}(z_0 + r e^{it}) (r i e^{it})^2 +
E'_{\alpha,\beta}(z_0 + r e^{it}) (r i^2 e^{it})$. -/
@[expose] def cauchyFactor2Deriv2 (α β : ℝ) (z₀ : ℂ) (r t : ℝ) : ℂ :=
  deriv (deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ))) (z₀ + cauchyFactor1 r t) *
      cauchyFactor1Deriv r t ^ 2 +
    deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (z₀ + cauchyFactor1 r t) *
      cauchyFactor1Deriv2 r t

/-- Definitional unfolding of `cauchyFactor2Deriv2`. -/
lemma cauchyFactor2Deriv2_def (α β : ℝ) (z₀ : ℂ) (r t : ℝ) :
    cauchyFactor2Deriv2 α β z₀ r t =
      deriv (deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ))) (z₀ + cauchyFactor1 r t) *
          cauchyFactor1Deriv r t ^ 2 +
        deriv (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (z₀ + cauchyFactor1 r t) *
          cauchyFactor1Deriv2 r t := rfl

/-- First derivative $g'_3(t) = -r i e^{it} ((z_0 + r e^{it}) I - T)^{-2}$. -/
@[expose] def cauchyFactor3Deriv {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-cauchyFactor1Deriv r t) • cauchyFactor3 z₀ r T t ^ 2

/-- Definitional unfolding of `cauchyFactor3Deriv`. -/
lemma cauchyFactor3Deriv_def {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyFactor3Deriv z₀ r T t = (-cauchyFactor1Deriv r t) • cauchyFactor3 z₀ r T t ^ 2 := rfl

/-- Second derivative
$g''_3(t) = r e^{it} ((z_0 + r e^{it}) I - T)^{-2} +
2 (r i e^{it})^2 ((z_0 + r e^{it}) I - T)^{-3}$. -/
@[expose] def cauchyFactor3Deriv2 {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  cauchyFactor1 r t • cauchyFactor3 z₀ r T t ^ 2 +
    (2 * cauchyFactor1Deriv r t ^ 2) • cauchyFactor3 z₀ r T t ^ 3

/-- Definitional unfolding of `cauchyFactor3Deriv2`. -/
lemma cauchyFactor3Deriv2_def {n : ℕ} (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyFactor3Deriv2 z₀ r T t =
      cauchyFactor1 r t • cauchyFactor3 z₀ r T t ^ 2 +
        (2 * cauchyFactor1Deriv r t ^ 2) • cauchyFactor3 z₀ r T t ^ 3 := rfl

/-- First derivative $g'(t) = (g'_1 g_2 + g_1 g'_2) \cdot g_3 + (g_1 g_2) \cdot g'_3$. -/
@[expose] def cauchyIntegrandDeriv {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (cauchyFactor1Deriv r t * cauchyFactor2 α β z₀ r t +
      cauchyFactor1 r t * cauchyFactor2Deriv α β z₀ r t) •
    cauchyFactor3 z₀ r T t +
  (cauchyFactor1 r t * cauchyFactor2 α β z₀ r t) •
    cauchyFactor3Deriv z₀ r T t

/-- Definitional unfolding of `cauchyIntegrandDeriv`. -/
lemma cauchyIntegrandDeriv_def {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyIntegrandDeriv α β z₀ r T t =
      (cauchyFactor1Deriv r t * cauchyFactor2 α β z₀ r t +
          cauchyFactor1 r t * cauchyFactor2Deriv α β z₀ r t) •
        cauchyFactor3 z₀ r T t +
      (cauchyFactor1 r t * cauchyFactor2 α β z₀ r t) •
        cauchyFactor3Deriv z₀ r T t := rfl

/-- Second derivative $g''(t)$ (repaired eq. `(4.9)`):
$$g''(t) = (g''_1 g_2 + 2 g'_1 g'_2 + g_1 g''_2) g_3 +
2 (g'_1 g_2 + g_1 g'_2) g'_3 + (g_1 g_2) g''_3.$$ -/
@[expose] def cauchyIntegrandDeriv2 {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (cauchyFactor1Deriv2 r t * cauchyFactor2 α β z₀ r t +
      2 * cauchyFactor1Deriv r t * cauchyFactor2Deriv α β z₀ r t +
      cauchyFactor1 r t * cauchyFactor2Deriv2 α β z₀ r t) •
    cauchyFactor3 z₀ r T t +
  (2 * (cauchyFactor1Deriv r t * cauchyFactor2 α β z₀ r t +
      cauchyFactor1 r t * cauchyFactor2Deriv α β z₀ r t)) •
    cauchyFactor3Deriv z₀ r T t +
  (cauchyFactor1 r t * cauchyFactor2 α β z₀ r t) •
    cauchyFactor3Deriv2 z₀ r T t

/-- Definitional unfolding of `cauchyIntegrandDeriv2`. -/
lemma cauchyIntegrandDeriv2_def {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyIntegrandDeriv2 α β z₀ r T t =
      (cauchyFactor1Deriv2 r t * cauchyFactor2 α β z₀ r t +
          2 * cauchyFactor1Deriv r t * cauchyFactor2Deriv α β z₀ r t +
          cauchyFactor1 r t * cauchyFactor2Deriv2 α β z₀ r t) •
        cauchyFactor3 z₀ r T t +
      (2 * (cauchyFactor1Deriv r t * cauchyFactor2 α β z₀ r t +
          cauchyFactor1 r t * cauchyFactor2Deriv α β z₀ r t)) •
        cauchyFactor3Deriv z₀ r T t +
      (cauchyFactor1 r t * cauchyFactor2 α β z₀ r t) •
        cauchyFactor3Deriv2 z₀ r T t := rfl

/-- Derivative of `cauchyFactor1 r` at `t`. -/
theorem hasDerivAt_cauchyFactor1 (r t : ℝ) :
    HasDerivAt (cauchyFactor1 r) (cauchyFactor1Deriv r t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
    Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  refine ((h1.cexp).const_mul (r : ℂ)).congr_deriv ?_
  simp only [cauchyFactor1Deriv_def]; ring

/-- Derivative of `cauchyFactor1Deriv r` at `t`. -/
theorem hasDerivAt_cauchyFactor1Deriv (r t : ℝ) :
    HasDerivAt (cauchyFactor1Deriv r) (cauchyFactor1Deriv2 r t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
    Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  refine ((h1.cexp).const_mul ((r : ℂ) * Complex.I)).congr_deriv ?_
  simp only [cauchyFactor1Deriv2_def]; ring

/-- Derivative of `cauchyFactor2 α β z₀ r` at `t` when $\alpha > 0$. -/
theorem hasDerivAt_cauchyFactor2 {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ) (r t : ℝ) :
    HasDerivAt (cauchyFactor2 α β z₀ r) (cauchyFactor2Deriv α β z₀ r t) t := by
  have hαc : 0 < (α : ℂ).re := by rw [Complex.ofReal_re]; exact hα
  have hml := Complex.differentiable_mittagLeffler hαc (β : ℂ)
  exact (hml.differentiableAt.hasDerivAt).comp t ((hasDerivAt_cauchyFactor1 r t).const_add z₀)

/-- Derivative of `cauchyFactor2Deriv α β z₀ r` at `t` when $\alpha > 0$. -/
theorem hasDerivAt_cauchyFactor2Deriv {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ) (r t : ℝ) :
    HasDerivAt (cauchyFactor2Deriv α β z₀ r) (cauchyFactor2Deriv2 α β z₀ r t) t := by
  have hαc : 0 < (α : ℂ).re := by rw [Complex.ofReal_re]; exact hα
  have hdml := (Complex.differentiable_mittagLeffler hαc (β : ℂ)).deriv
  have hz := (hasDerivAt_cauchyFactor1 r t).const_add z₀
  refine (((hdml.differentiableAt.hasDerivAt).comp t hz).mul
    (hasDerivAt_cauchyFactor1Deriv r t)).congr_deriv ?_
  simp only [cauchyFactor2Deriv2_def, Function.comp_def]; ring

private lemma norm_matrix_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖A * B‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖ := by
  change ‖(fun i j ↦ (A * B) i j)‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Matrix.mul_apply]
  calc ‖∑ l : Fin n, A i l * B l j‖
      ≤ ∑ l : Fin n, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun l _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) l).trans (norm_le_pi_norm A i))
          ((norm_le_pi_norm (B l) j).trans (norm_le_pi_norm B l)) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]

private lemma isBigO_matrix_mul_isLittleO {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {g : ℝ → ℝ} (hA : A =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ))) (hB : B =o[nhds 0] g) :
    (fun h ↦ A h * B h) =o[nhds 0] g := by
  rw [Asymptotics.isLittleO_iff] at hB ⊢
  obtain ⟨C, hC⟩ := hA.bound
  let C' : ℝ := max C 0
  have hC'_pos : 0 < (n : ℝ) * C' + 1 := by positivity
  intro ε hε
  filter_upwards [hC, hB (div_pos hε hC'_pos)] with h hAh hBh
  calc ‖A h * B h‖ ≤ (n : ℝ) * ‖A h‖ * ‖B h‖ := norm_matrix_mul_le _ _
    _ ≤ (n : ℝ) * (C' * ‖(1 : ℝ)‖) * (ε / ((n : ℝ) * C' + 1) * ‖g h‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hAh.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (norm_nonneg _))) (Nat.cast_nonneg _))
          hBh (norm_nonneg _) (by positivity)
    _ ≤ ε * ‖g h‖ := by
        simp only [norm_one, mul_one]
        have hle : (n : ℝ) * C' * (ε / ((n : ℝ) * C' + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hC'_pos]
          nlinarith [le_max_right C 0]
        calc (n : ℝ) * C' * (ε / ((n : ℝ) * C' + 1) * ‖g h‖)
            = ((n : ℝ) * C' * (ε / ((n : ℝ) * C' + 1))) * ‖g h‖ := by ring
          _ ≤ ε * ‖g h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma isLittleO_matrix_mul_const {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (B : Matrix (Fin n) (Fin n) ℂ) {g : ℝ → ℝ} (hA : A =o[nhds 0] g) :
    (fun h ↦ A h * B) =o[nhds 0] g := by
  rw [Asymptotics.isLittleO_iff] at hA ⊢
  let C' : ℝ := (n : ℝ) * ‖B‖ + 1
  have hC'_pos : 0 < C' := by positivity
  intro ε hε
  filter_upwards [hA (div_pos hε hC'_pos)] with h hAh
  calc ‖A h * B‖ ≤ (n : ℝ) * ‖A h‖ * ‖B‖ := norm_matrix_mul_le _ _
    _ ≤ (n : ℝ) * (ε / C' * ‖g h‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAh (Nat.cast_nonneg _)) (norm_nonneg _)
    _ ≤ ε * ‖g h‖ := by
        have hle : (n : ℝ) * ‖B‖ * (ε / C') ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hC'_pos]
          nlinarith [norm_nonneg B]
        calc (n : ℝ) * (ε / C' * ‖g h‖) * ‖B‖
            = ((n : ℝ) * ‖B‖ * (ε / C')) * ‖g h‖ := by ring
          _ ≤ ε * ‖g h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma hasDerivAt_matrix_of_entries {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (h : ∀ i j : Fin n, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    HasDerivAt f f' t := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hentry : ∀ p : Fin n × Fin n,
      ∀ᶠ h : ℝ in nhds 0, ‖f (t + h) p.1 p.2 - f t p.1 p.2 - h • f' p.1 p.2‖ ≤ ε * ‖id h‖ :=
    fun p ↦ (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (h p.1 p.2))) hε
  have hall : ∀ᶠ h : ℝ in nhds 0, ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ‖f (t + h) p.1 p.2 - f t p.1 p.2 - h • f' p.1 p.2‖ ≤ ε * ‖(id : ℝ → ℝ) h‖ :=
    (Filter.eventually_all_finset (Finset.univ : Finset (Fin n × Fin n))).mpr fun p _ ↦ hentry p
  filter_upwards [hall] with h hh
  change ‖(fun i j ↦ (f (t + h) - f t - h • f') i j)‖ ≤ ε * ‖(id : ℝ → ℝ) h‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  exact hh (i, j) (Finset.mem_univ _)

private lemma hasDerivAt_entry_of_matrix {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i j : Fin n) :
    HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hfo := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hf)) hε
  filter_upwards [hfo] with h hh
  exact ((norm_le_pi_norm (f (t + h) i - f t i - h • f' i) j).trans
    (norm_le_pi_norm (f (t + h) - f t - h • f') i)).trans hh

private lemma hasDerivAt_matrix_mul {n : ℕ} {f g : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' g' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f t * g' + f' * g t) t := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s ↦ f s i l * g s l j) (f t i l * g' l j + f' i l * g t l j) t := fun l _ ↦
    ((hasDerivAt_entry_of_matrix hf i l).mul (hasDerivAt_entry_of_matrix hg l j)).congr_deriv
      (by ring)
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ l, fun s : ℝ ↦ f s i l * g s l j) = fun s : ℝ ↦ ∑ l, f s i l * g s l j :=
    funext fun s ↦ Finset.sum_apply s _ _
  rw [hfun, Finset.sum_add_distrib] at hsum
  simpa only [Matrix.mul_apply, Matrix.add_apply] using hsum

private lemma hasDerivAt_matrix_inv {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hu : IsUnit (f t)) :
    HasDerivAt (fun s ↦ (f s)⁻¹) (-(f t)⁻¹ * f' * (f t)⁻¹) t := by
  have hdet_ne : (f t).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hdet_cont : ContinuousAt (fun s ↦ (f s).det) t :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hf.continuousAt
  have hunit_near : ∀ᶠ s in nhds t, IsUnit (f s) := by
    filter_upwards [hdet_cont.eventually_ne hdet_ne] with s hs
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  have hcont_inv : ContinuousAt (fun s ↦ (f s)⁻¹) t := by
    have heq : (fun s ↦ (f s)⁻¹) = (fun s ↦ (f s).det⁻¹ • (f s).adjugate) := by
      ext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hadj_cont : Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℂ →
        Matrix (Fin n) (Fin n) ℂ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.adjugate_apply]
      refine (Continuous.matrix_det continuous_id).comp ?_
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      by_cases ha : a = j
      · subst ha
        exact (continuous_const (y := (Pi.single i (1 : ℂ) : Fin n → ℂ) b)).congr fun M ↦
          (congrFun (Function.update_self a (Pi.single i (1 : ℂ)) M) b).symm
      · exact ((continuous_apply b).comp
          (continuous_apply a : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a)).congr
          fun M ↦ by
            simp [ha]
    exact (hdet_cont.inv₀ hdet_ne).smul (hadj_cont.continuousAt.comp hf.continuousAt)
  have hf_o : (fun h : ℝ ↦ f (t + h) - f t - h • f') =o[nhds 0] id :=
    hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  have hshift_t : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhds 0) (nhds t) := by
    simpa using (continuous_id.const_add t).tendsto 0
  have hdiff_id : ∀ᶠ h : ℝ in nhds 0,
      (f (t + h))⁻¹ - (f t)⁻¹ - h • (-(f t)⁻¹ * f' * (f t)⁻¹) =
        -((f (t + h))⁻¹ * (f (t + h) - f t - h • f') * (f t)⁻¹) -
          h • (((f (t + h))⁻¹ - (f t)⁻¹) * (f' * (f t)⁻¹)) := by
    filter_upwards [hshift_t hunit_near] with h hh
    have hmul1 : (f (t + h))⁻¹ * (f (t + h) - f t) * (f t)⁻¹ = (f t)⁻¹ - (f (t + h))⁻¹ := by
      calc (f (t + h))⁻¹ * (f (t + h) - f t) * (f t)⁻¹
          = ((f (t + h))⁻¹ * f (t + h) - (f (t + h))⁻¹ * f t) * (f t)⁻¹ := by rw [mul_sub]
        _ = (1 - (f (t + h))⁻¹ * f t) * (f t)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hh)]
        _ = (f t)⁻¹ - (f (t + h))⁻¹ * (f t * (f t)⁻¹) := by
            rw [sub_mul, one_mul, Matrix.mul_assoc]
        _ = (f t)⁻¹ - (f (t + h))⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), mul_one]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    calc (f (t + h))⁻¹ - (f t)⁻¹ - h • (-(f t)⁻¹ * (f' * (f t)⁻¹))
        = -((f t)⁻¹ - (f (t + h))⁻¹) + h • ((f t)⁻¹ * (f' * (f t)⁻¹)) := by
          simp [smul_neg]
      _ = -((f (t + h))⁻¹ * (f (t + h) * (f t)⁻¹) - (f (t + h))⁻¹ * (f t * (f t)⁻¹)) +
            h • ((f t)⁻¹ * (f' * (f t)⁻¹)) := by
          rw [← hmul1, mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = -((f (t + h))⁻¹ * (f (t + h) * (f t)⁻¹) - (f (t + h))⁻¹ * (f t * (f t)⁻¹) -
            h • ((f (t + h))⁻¹ * (f' * (f t)⁻¹))) -
          (h • ((f (t + h))⁻¹ * (f' * (f t)⁻¹)) - h • ((f t)⁻¹ * (f' * (f t)⁻¹))) := by
          abel
      _ = -((f (t + h))⁻¹ * (f (t + h) * (f t)⁻¹) - (f (t + h))⁻¹ * (f t * (f t)⁻¹) -
            h • ((f (t + h))⁻¹ * (f' * (f t)⁻¹))) -
          h • ((f (t + h))⁻¹ * (f' * (f t)⁻¹) - (f t)⁻¹ * (f' * (f t)⁻¹)) := by
          rw [← smul_sub]
  have h1 : (fun h : ℝ ↦ (f (t + h))⁻¹ * (f (t + h) - f t - h • f') * (f t)⁻¹) =o[nhds 0] id := by
    have hO : (fun h : ℝ ↦ (f (t + h))⁻¹) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (hcont_inv.tendsto.comp hshift_t).isBigO_one ℝ
    exact isLittleO_matrix_mul_const _ (isBigO_matrix_mul_isLittleO hO hf_o)
  have h2 : (fun h : ℝ ↦ h • (((f (t + h))⁻¹ - (f t)⁻¹) * (f' * (f t)⁻¹))) =o[nhds 0] id := by
    have hcont0 : Filter.Tendsto (fun h : ℝ ↦ (f (t + h))⁻¹ - (f t)⁻¹) (nhds 0) (nhds 0) := by
      rw [← sub_self (f t)⁻¹]
      exact (hcont_inv.tendsto.comp hshift_t).sub tendsto_const_nhds
    rw [Asymptotics.isLittleO_iff]
    let B : Matrix (Fin n) (Fin n) ℂ := f' * (f t)⁻¹
    let C' : ℝ := (n : ℝ) * ‖B‖ + 1
    have hC'_pos : 0 < C' := by positivity
    intro ε hε
    have hev : ∀ᶠ h : ℝ in nhds 0, ‖(f (t + h))⁻¹ - (f t)⁻¹‖ < ε / C' := by
      have hball := Metric.tendsto_nhds.mp hcont0 (ε / C') (div_pos hε hC'_pos)
      filter_upwards [hball] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hev] with h hh
    calc ‖h • (((f (t + h))⁻¹ - (f t)⁻¹) * B)‖
        = ‖h‖ * ‖((f (t + h))⁻¹ - (f t)⁻¹) * B‖ := norm_smul _ _
      _ ≤ ‖h‖ * ((n : ℝ) * ‖(f (t + h))⁻¹ - (f t)⁻¹‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_left (norm_matrix_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖h‖ * ((n : ℝ) * (ε / C') * ‖B‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg _)) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ε * ‖id h‖ := by
          have hle : (n : ℝ) * (ε / C') * ‖B‖ ≤ ε := by
            have h1' : (n : ℝ) * ‖B‖ * (ε / C') ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ hC'_pos]
              nlinarith [norm_nonneg B]
            linarith [show (n : ℝ) * (ε / C') * ‖B‖ = (n : ℝ) * ‖B‖ * (ε / C') by ring]
          calc ‖h‖ * ((n : ℝ) * (ε / C') * ‖B‖)
              = ((n : ℝ) * (ε / C') * ‖B‖) * ‖h‖ := by ring
            _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hR_o := h1.neg_left.sub h2
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hdiff_ij : ∀ᶠ h : ℝ in nhds 0,
      (f (t + h))⁻¹ i j - (f t)⁻¹ i j - h • ((-(f t)⁻¹ * f' * (f t)⁻¹) i j) =
        (-((f (t + h))⁻¹ * (f (t + h) - f t - h • f') * (f t)⁻¹) -
          h • (((f (t + h))⁻¹ - (f t)⁻¹) * (f' * (f t)⁻¹))) i j := by
    filter_upwards [hdiff_id] with h hh
    exact congrFun (congrFun hh i) j
  have hR_ij : (fun h : ℝ ↦
      (-((f (t + h))⁻¹ * (f (t + h) - f t - h • f') * (f t)⁻¹) -
        h • (((f (t + h))⁻¹ - (f t)⁻¹) * (f' * (f t)⁻¹))) i j) =o[nhds 0] id := by
    rw [Asymptotics.isLittleO_iff] at hR_o ⊢
    intro ε hε
    filter_upwards [hR_o hε] with h hh
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans hh
  exact hR_ij.congr' (Filter.EventuallyEq.symm hdiff_ij) (Filter.EventuallyEq.refl _ _)

/-- Derivative of `cauchyFactor3 z₀ r T` at `t` for upper-triangular `T` with
$T_{ii} \ne z_0 + r e^{it}$. -/
theorem hasDerivAt_cauchyFactor3 {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (z₀ : ℂ) (r t : ℝ)
    (hz : ∀ i : Fin n, T i i ≠ z₀ + cauchyFactor1 r t) :
    HasDerivAt (cauchyFactor3 z₀ r T) (cauchyFactor3Deriv z₀ r T t) t := by
  have hA : HasDerivAt
      (fun s : ℝ ↦ (z₀ + cauchyFactor1 r s) • (1 : Matrix (Fin n) (Fin n) ℂ) - T)
      (cauchyFactor1Deriv r t • (1 : Matrix (Fin n) (Fin n) ℂ)) t :=
    (((hasDerivAt_cauchyFactor1 r t).const_add z₀).smul_const _).sub_const T
  have hu : IsUnit ((z₀ + cauchyFactor1 r t) • (1 : Matrix (Fin n) (Fin n) ℂ) - T) :=
    isUnit_z_smul_one_sub hT hz
  refine (hasDerivAt_matrix_inv hA hu).congr_deriv ?_
  simp only [cauchyFactor3Deriv_def, cauchyFactor3_def, sq, neg_smul, mul_smul_comm, mul_one,
    smul_neg, neg_mul, smul_mul_assoc]

/-- Derivative of `cauchyFactor3Deriv z₀ r T` at `t` for upper-triangular `T` with
$T_{ii} \ne z_0 + r e^{it}$. -/
theorem hasDerivAt_cauchyFactor3Deriv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (z₀ : ℂ) (r t : ℝ)
    (hz : ∀ i : Fin n, T i i ≠ z₀ + cauchyFactor1 r t) :
    HasDerivAt (cauchyFactor3Deriv z₀ r T) (cauchyFactor3Deriv2 z₀ r T t) t := by
  have hg3 := hasDerivAt_cauchyFactor3 hT z₀ r t hz
  have hg3_sq : HasDerivAt (fun s ↦ cauchyFactor3 z₀ r T s ^ 2)
      (cauchyFactor3 z₀ r T t * cauchyFactor3Deriv z₀ r T t +
        cauchyFactor3Deriv z₀ r T t * cauchyFactor3 z₀ r T t) t := by
    simpa only [sq] using hasDerivAt_matrix_mul hg3 hg3
  refine ((hasDerivAt_cauchyFactor1Deriv r t).neg.smul hg3_sq).congr_deriv ?_
  have h12 : -cauchyFactor1Deriv2 r t = cauchyFactor1 r t := by
    simp only [cauchyFactor1Deriv2_def, cauchyFactor1_def, Complex.I_sq]; ring
  simp only [cauchyFactor3Deriv2_def, cauchyFactor3Deriv_def, h12, pow_succ, pow_zero,
    one_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [add_comm]; congr 1
  rw [Matrix.mul_assoc, ← add_smul, ← two_mul]
  congr 1
  dsimp only [Pi.neg_apply]
  ring

/-- First derivative of `cauchyIntegrand α β z₀ r T` at `t`. -/
theorem hasDerivAt_cauchyIntegrand {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ) (r t : ℝ)
    (hz : ∀ i : Fin n, T i i ≠ z₀ + cauchyFactor1 r t) :
    HasDerivAt (cauchyIntegrand α β z₀ r T) (cauchyIntegrandDeriv α β z₀ r T t) t := by
  have hg12 := (hasDerivAt_cauchyFactor1 r t).mul (hasDerivAt_cauchyFactor2 hα β z₀ r t)
  refine (hg12.smul (hasDerivAt_cauchyFactor3 hT z₀ r t hz)).congr_deriv ?_
  simp only [cauchyIntegrandDeriv_def, Pi.mul_apply]; rw [add_comm]

/-- Second derivative of `cauchyIntegrand α β z₀ r T` at `t` (`\label{der-g-2}`, eq. `(4.9)`). -/
theorem hasDerivAt_cauchyIntegrandDeriv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ) (r t : ℝ)
    (hz : ∀ i : Fin n, T i i ≠ z₀ + cauchyFactor1 r t) :
    HasDerivAt (cauchyIntegrandDeriv α β z₀ r T) (cauchyIntegrandDeriv2 α β z₀ r T t) t := by
  have hg1 := hasDerivAt_cauchyFactor1 r t
  have hg1' := hasDerivAt_cauchyFactor1Deriv r t
  have hg2 := hasDerivAt_cauchyFactor2 hα β z₀ r t
  have hg2' := hasDerivAt_cauchyFactor2Deriv hα β z₀ r t
  have hg3 := hasDerivAt_cauchyFactor3 hT z₀ r t hz
  have hg3' := hasDerivAt_cauchyFactor3Deriv hT z₀ r t hz
  have h12' : HasDerivAt
      (fun s ↦ cauchyFactor1Deriv r s * cauchyFactor2 α β z₀ r s +
        cauchyFactor1 r s * cauchyFactor2Deriv α β z₀ r s)
      (cauchyFactor1Deriv2 r t * cauchyFactor2 α β z₀ r t +
        2 * cauchyFactor1Deriv r t * cauchyFactor2Deriv α β z₀ r t +
        cauchyFactor1 r t * cauchyFactor2Deriv2 α β z₀ r t) t :=
    ((hg1'.mul hg2).add (hg1.mul hg2')).congr_deriv (by ring)
  refine ((h12'.smul hg3).add ((hg1.mul hg2).smul hg3')).congr_deriv ?_
  simp only [cauchyIntegrandDeriv2_def, two_mul, add_smul]; abel

end IntegrandDerivatives

end Papers.arxiv_2310_01896
