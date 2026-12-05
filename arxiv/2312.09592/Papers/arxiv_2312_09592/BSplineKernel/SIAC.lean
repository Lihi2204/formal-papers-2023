module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_09592.BSplineKernel.CentralBSpline

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SIAC Kernel, Moment-Shift Matrix Invertibility, and Polynomial Reproduction

This module formalizes under standard Lean axioms the SIAC convolution kernel $K^{(r,\ell)}$
and its moment-shift system from Section 3 of Xiaozhou Li, *Efficient Time Discretization for
Exploring Spatial Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).

## Main declarations

- `siacShift`, `siacShift_apply`, `injective_siacShift`, `siacShift_rev`.
- `siacMomentMatrix`, `isUnit_siacMomentMatrix`, `det_siacMomentMatrix_ne_zero`,
  `siacCoeff`, `siacMomentMatrix_mulVec_siacCoeff`, `sum_siacCoeff_mul_moment`,
  `siacCoeff_unique`.
- `siacKernelFrom`, `siacKernel`, `scaledSIACKernel`, `postProcess`,
  `siacKernel_eq_zero_of_abs_gt`, `scaledSIACKernel_eq_zero_of_abs_gt`,
  `siacCoeff_rev`, `siacKernel_neg`, `scaledSIACKernel_neg`.
- `existsUnique_siacKernelFrom_reproduces_monomials`, `integral_siacKernel_mul_sub_pow`,
  `integral_siacKernel_mul_pow`, `postProcess_poly_eq`, `siacCoeff_zero`, `siacCoeff_two_two`.

## Source correspondence

`TimeDG_PP2023.tex` (Section 3, Eq. (3.1)–(3.3)).
-/

@[expose] public section

namespace Papers.arxiv_2312_09592

open MeasureTheory Set Filter
open scoped Interval Topology

/-- The `r + 1` symmetric kernel shift positions $\gamma_\gamma = -\frac{r}{2} + \gamma$ for
$\gamma \in \mathrm{Fin}(r + 1)$ (`r = 2p` in standard SIAC post-processing). -/
noncomputable def siacShift (r : ℕ) (γ : Fin (r + 1)) : ℝ :=
  -(r : ℝ) / 2 + (γ : ℝ)

/-- Definitional formula for `siacShift`. -/
@[simp, grind =]
theorem siacShift_apply (r : ℕ) (γ : Fin (r + 1)) :
    siacShift r γ = -(r : ℝ) / 2 + (γ : ℝ) := rfl

/-- Injectivity of `siacShift r`. -/
theorem injective_siacShift (r : ℕ) : Function.Injective (siacShift r) := by
  intro i j hij
  simp only [siacShift_apply] at hij
  have hij' : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hij')

/-- Reflection identity for `siacShift r`: $\gamma_{r - \gamma} = -\gamma_\gamma$. -/
theorem siacShift_rev (r : ℕ) (γ : Fin (r + 1)) :
    siacShift r γ.rev = -siacShift r γ := by
  simp only [siacShift_apply, Fin.val_rev]
  have hle : (γ : ℕ) ≤ r := Nat.le_of_lt_succ γ.isLt
  have hcast : ((r - (γ : ℕ) : ℕ) : ℝ) = (r : ℝ) - (γ : ℝ) := Nat.cast_sub hle
  rw [show r + 1 - ((γ : ℕ) + 1) = r - (γ : ℕ) by omega, hcast]
  ring

/-- Polynomial-reproduction moment matrix $M^{(r,\ell)}_{m,\gamma}
= \int_{\mathbb{R}} \psi^{(\ell)}(y) (y + \gamma_\gamma)^m\,dy$ for
$m, \gamma \in \mathrm{Fin}(r+1)$. -/
noncomputable def siacMomentMatrix (r ℓ : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun m γ ↦
    ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r γ) ^ (m : ℕ)

/-- Definitional entry of `siacMomentMatrix`. -/
@[simp, grind =]
theorem siacMomentMatrix_apply (r ℓ : ℕ) (m γ : Fin (r + 1)) :
    siacMomentMatrix r ℓ m γ = ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r γ) ^ (m : ℕ) := rfl

/-- Integrability of `centralBSpline (m + 1) y * y ^ n` on `ℝ` for every `n : ℕ`. -/
theorem integrable_centralBSpline_mul_pow (m n : ℕ) :
    Integrable (fun y : ℝ ↦ centralBSpline (m + 1) y * y ^ n) := by
  let R : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  have hsupp : ∀ y ∉ Set.Icc (-R) R, centralBSpline (m + 1) y * y ^ n = 0 := by
    intro y hy
    have hgt : R < |y| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
    rw [centralBSpline_eq_zero_of_abs_gt m hgt, zero_mul]
  have h_on : IntegrableOn (fun y : ℝ ↦ centralBSpline (m + 1) y * y ^ n) (Set.Icc (-R) R) := by
    have h_ae :
        (fun y : ℝ ↦ centralBSpline (m + 1) y * y ^ n) =ᵐ[volume.restrict (Set.Icc (-R) R)]
        fun y ↦ iterConvBSpline (m + 1) y * y ^ n :=
      ae_restrict_of_ae ((centralBSpline_ae_eq_iterConvBSpline m).mono fun y hy ↦ by
        dsimp only; rw [hy])
    refine IntegrableOn.congr_fun_ae ?_ h_ae.symm
    refine (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ ↦ R ^ n) (Set.Icc (-R) R) volume).mono' ?_ ?_
    · exact ((measurable_iterConvBSpline (m + 1)).mul
        (measurable_id.pow_const n)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (iterConvBSpline_nonneg m y), abs_pow]
      have hyabs : |y| ≤ R := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc iterConvBSpline (m + 1) y * |y| ^ n ≤ 1 * R ^ n := by
            gcongr
            · exact iterConvBSpline_le_one m y
        _ = R ^ n := one_mul _
  exact h_on.integrable_of_forall_notMem_eq_zero hsupp

/-- Integrability of `centralBSpline (m + 1) y * (y + s) ^ n` on `ℝ`. -/
theorem integrable_centralBSpline_mul_add_pow (m n : ℕ) (s : ℝ) :
    Integrable (fun y : ℝ ↦ centralBSpline (m + 1) y * (y + s) ^ n) := by
  have hexp : (fun y : ℝ ↦ centralBSpline (m + 1) y * (y + s) ^ n) =
      fun y ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * s ^ (n - j)) * (centralBSpline (m + 1) y * y ^ j) := by
    ext y
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_centralBSpline_mul_pow m j).const_mul _

/-- Factorization of `siacMomentMatrix r ℓ` (`ℓ ≥ 1`) as
`L * (Matrix.vandermonde (siacShift r)).transpose`,
where `L` is lower triangular with diagonal entries equal to `1`. -/
private lemma siacMomentMatrix_eq_lowerTri_mul_vandermonde (r ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (∀ i j : Fin (r + 1), i < j → L i j = 0) ∧
      (∀ i : Fin (r + 1), L i i = 1) ∧
      siacMomentMatrix r ℓ = L * (Matrix.vandermonde (siacShift r)).transpose := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  let μ : ℕ → ℝ := fun k ↦ ∫ y : ℝ, centralBSpline (m + 1) y * y ^ k
  let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose (j : ℕ) : ℝ) * μ ((i : ℕ) - (j : ℕ)) else 0
  refine ⟨L, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hnot : ¬ ((j : ℕ) ≤ (i : ℕ)) := not_le.mpr hij
    simp only [L, Matrix.of_apply, hnot, ↓reduceIte]
  · simp [L, μ, integral_centralBSpline]
  · ext i γ
    rw [siacMomentMatrix_apply, Matrix.mul_apply]
    have h_exp : (fun y : ℝ ↦ centralBSpline (m + 1) y * (y + siacShift r γ) ^ (i : ℕ)) =
        fun y ↦ ∑ j ∈ Finset.range ((i : ℕ) + 1),
          (((i : ℕ).choose j : ℝ) * (centralBSpline (m + 1) y * y ^ ((i : ℕ) - j)) *
            (siacShift r γ) ^ j) := by
      ext y
      rw [add_comm y (siacShift r γ), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_exp, integral_finsetSum _ fun j _ ↦
      ((integrable_centralBSpline_mul_pow m ((i : ℕ) - j)).const_mul _).mul_const _]
    have h_term : ∀ j : Fin (r + 1),
        L i j * (Matrix.vandermonde (siacShift r)).transpose j γ =
          if (j : ℕ) ≤ (i : ℕ) then
            ∫ y : ℝ, ((i : ℕ).choose (j : ℕ) : ℝ) *
              (centralBSpline (m + 1) y * y ^ ((i : ℕ) - (j : ℕ))) * (siacShift r γ) ^ (j : ℕ)
          else 0 := by
      intro j
      simp only [L, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      split_ifs with hij
      · rw [integral_mul_const, integral_const_mul]
      · ring
    simp_rw [h_term, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      have hk' : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨k, Nat.lt_of_le_of_lt hk' i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    · intro j _; rfl

/-- Determinant of a lower-triangular matrix equals the product of its diagonal entries. -/
private lemma det_lowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    L.det = ∏ i : Fin n, L i i := by
  have hUT : L.transpose.BlockTriangular id := by
    intro i j hij
    rw [Matrix.transpose_apply]
    exact hL j i hij
  rw [← Matrix.det_transpose L, Matrix.det_of_isUpperTriangular hUT]
  simp only [Matrix.transpose_apply]

/-- Unconditional invertibility of `siacMomentMatrix r ℓ` for all `r : ℕ` and `ℓ ≥ 1`. -/
theorem isUnit_siacMomentMatrix (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsUnit (siacMomentMatrix r ℓ) := by
  obtain ⟨L, hL_lt, hL_diag, hfac⟩ := siacMomentMatrix_eq_lowerTri_mul_vandermonde r ℓ hℓ
  rw [Matrix.isUnit_iff_isUnit_det, hfac, Matrix.det_mul, Matrix.det_transpose]
  have hL_det : L.det = 1 := by
    rw [det_lowerTriangular L hL_lt]
    exact Finset.prod_eq_one fun i _ ↦ hL_diag i
  rw [hL_det, one_mul, isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (injective_siacShift r)

/-- Determinant of `siacMomentMatrix r ℓ` is nonzero for all `r : ℕ` and `ℓ ≥ 1`. -/
theorem det_siacMomentMatrix_ne_zero (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (siacMomentMatrix r ℓ).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_siacMomentMatrix r hℓ

/-- Canonical SIAC kernel coefficients $c_\gamma^{(r, \ell)}$ solving
$M^{(r,\ell)} c = e_0 = (1, 0, \dots, 0)^T$. -/
noncomputable def siacCoeff (r ℓ : ℕ) (γ : Fin (r + 1)) : ℝ :=
  ((siacMomentMatrix r ℓ)⁻¹.mulVec (fun m : Fin (r + 1) ↦ if m.1 = 0 then 1 else 0)) γ

/-- Linear system satisfied by `siacCoeff r ℓ` for `ℓ ≥ 1`. -/
theorem siacMomentMatrix_mulVec_siacCoeff (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (siacMomentMatrix r ℓ).mulVec (siacCoeff r ℓ) =
      fun m : Fin (r + 1) ↦ if m.1 = 0 then 1 else 0 := by
  have hunit := isUnit_siacMomentMatrix r hℓ
  have hdet : IsUnit (siacMomentMatrix r ℓ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  change (siacMomentMatrix r ℓ).mulVec ((siacMomentMatrix r ℓ)⁻¹.mulVec _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Explicit moment identity for `siacCoeff r ℓ`: for every $m \in \{0, \dots, r\}$,
$\sum_{\gamma=0}^r c_\gamma^{(r,\ell)} \int_{\mathbb{R}} \psi^{(\ell)}(y)(y + \gamma_\gamma)^m\,dy
 = \delta_{m,0}$. -/
theorem sum_siacCoeff_mul_moment (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : Fin (r + 1)) :
    ∑ γ : Fin (r + 1), siacCoeff r ℓ γ *
        ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r γ) ^ (m : ℕ) =
      if m.1 = 0 then 1 else 0 := by
  have h := congr_fun (siacMomentMatrix_mulVec_siacCoeff r hℓ) m
  simpa [Matrix.mulVec, dotProduct, mul_comm] using h

/-- Uniqueness of the SIAC coefficient vector solving the moment system. -/
theorem siacCoeff_unique (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : Fin (r + 1) → ℝ}
    (hc : ∀ m : Fin (r + 1),
      ∑ γ : Fin (r + 1), c γ *
        ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r γ) ^ (m : ℕ) =
        if m.1 = 0 then 1 else 0) :
    c = siacCoeff r ℓ := by
  have hdet : IsUnit (siacMomentMatrix r ℓ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_siacMomentMatrix r hℓ)
  have hmul : (siacMomentMatrix r ℓ).mulVec c =
      fun m : Fin (r + 1) ↦ if m.1 = 0 then 1 else 0 := by
    ext m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc m
  calc c = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).mulVec c := (Matrix.one_mulVec c).symm
    _ = ((siacMomentMatrix r ℓ)⁻¹ * siacMomentMatrix r ℓ).mulVec c := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (siacMomentMatrix r ℓ)⁻¹.mulVec ((siacMomentMatrix r ℓ).mulVec c) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = siacCoeff r ℓ := by rw [hmul]; rfl

/-- Generic SIAC linear-combination kernel built from arbitrary coefficients `c : Fin (r + 1) → ℝ`:
$K_c^{(r,\ell)}(x) = \sum_{\gamma=0}^r c_\gamma \psi^{(\ell)}(x - \gamma_\gamma)$. -/
noncomputable def siacKernelFrom (r ℓ : ℕ) (c : Fin (r + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ γ : Fin (r + 1), c γ * centralBSpline ℓ (x - siacShift r γ)

/-- Canonical SIAC kernel $K^{(r,\ell)}(x) = \sum_{\gamma=0}^r c_\gamma^{(r,\ell)}
\psi^{(\ell)}(x - \gamma_\gamma)$. -/
noncomputable def siacKernel (r ℓ : ℕ) (x : ℝ) : ℝ :=
  siacKernelFrom r ℓ (siacCoeff r ℓ) x

/-- Uniformly `h`-scaled SIAC kernel $K_h^{(r,\ell)}(x) = \frac{1}{|h|} K^{(r,\ell)}(x / h)$
(equal to $\frac{1}{h} K^{(r,\ell)}(x / h)$ for $h > 0$). -/
noncomputable def scaledSIACKernel (r ℓ : ℕ) (h x : ℝ) : ℝ :=
  (1 / |h|) * siacKernel r ℓ (x / h)

/-- SIAC post-processing convolution operator:
$u^\star(x) = (K_h^{(r,\ell)} * u)(x) = \int_{\mathbb{R}} \frac{1}{|h|}
K^{(r,\ell)}\!\left(\frac{x - y}{h}\right) u(y)\,dy$. -/
noncomputable def postProcess (r ℓ : ℕ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, scaledSIACKernel r ℓ h (x - y) * u y

/-- Definitional unfolding of `siacKernelFrom`. -/
@[simp, grind =]
theorem siacKernelFrom_apply (r ℓ : ℕ) (c : Fin (r + 1) → ℝ) (x : ℝ) :
    siacKernelFrom r ℓ c x = ∑ γ : Fin (r + 1), c γ * centralBSpline ℓ (x - siacShift r γ) := rfl

/-- Definitional unfolding of `siacKernel`. -/
@[simp, grind =]
theorem siacKernel_apply (r ℓ : ℕ) (x : ℝ) :
    siacKernel r ℓ x = ∑ γ : Fin (r + 1), siacCoeff r ℓ γ * centralBSpline ℓ (x - siacShift r γ) :=
  rfl

/-- Definitional unfolding of `scaledSIACKernel`. -/
@[simp, grind =]
theorem scaledSIACKernel_apply (r ℓ : ℕ) (h x : ℝ) :
    scaledSIACKernel r ℓ h x = (1 / |h|) * siacKernel r ℓ (x / h) := rfl

/-- Formula for `scaledSIACKernel` when `0 < h`: $\frac{1}{h} K^{(r,\ell)}(x / h)$. -/
theorem scaledSIACKernel_eq_of_pos (r ℓ : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    scaledSIACKernel r ℓ h x = (1 / h) * siacKernel r ℓ (x / h) := by
  rw [scaledSIACKernel_apply, abs_of_pos hh]

/-- Definitional unfolding of `postProcess`. -/
@[simp, grind =]
theorem postProcess_apply (r ℓ : ℕ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    postProcess r ℓ h u x = ∫ y : ℝ, scaledSIACKernel r ℓ h (x - y) * u y := rfl

/-- Compact support of `siacKernel r (m + 1)`: vanishes whenever $|x| > \frac{r + m + 1}{2}$. -/
theorem siacKernel_eq_zero_of_abs_gt (r m : ℕ) {x : ℝ}
    (hx : ((r + m + 1 : ℕ) : ℝ) / 2 < |x|) :
    siacKernel r (m + 1) x = 0 := by
  rw [siacKernel_apply]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  have hgt : ((m + 1 : ℕ) : ℝ) / 2 < |x - siacShift r γ| := by
    have htri := abs_sub_abs_le_abs_sub x (siacShift r γ)
    have hγ_abs : |siacShift r γ| ≤ (r : ℝ) / 2 := by
      simp only [siacShift_apply]
      rw [abs_le]
      have hle : (γ : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_lt_succ γ.isLt
      constructor <;> linarith [show (0 : ℝ) ≤ (γ : ℝ) from Nat.cast_nonneg _]
    push_cast at hx ⊢
    linarith
  rw [centralBSpline_eq_zero_of_abs_gt m hgt, mul_zero]

/-- Compact support of `scaledSIACKernel r (m + 1) h` for $h \neq 0$:
vanishes whenever $|x| > |h| \cdot \frac{r + m + 1}{2}$. -/
theorem scaledSIACKernel_eq_zero_of_abs_gt (r m : ℕ) {h : ℝ} (hh : h ≠ 0) {x : ℝ}
    (hx : |h| * (((r + m + 1 : ℕ) : ℝ) / 2) < |x|) :
    scaledSIACKernel r (m + 1) h x = 0 := by
  rw [scaledSIACKernel_apply]
  have hx' : ((r + m + 1 : ℕ) : ℝ) / 2 < |x / h| := by
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hh)]
    linarith
  rw [siacKernel_eq_zero_of_abs_gt r m hx', mul_zero]

/-- Measurability of `siacKernel r ℓ`. -/
theorem measurable_siacKernel (r ℓ : ℕ) : Measurable (siacKernel r ℓ) := by
  change Measurable fun x ↦
    ∑ γ : Fin (r + 1), siacCoeff r ℓ γ * centralBSpline ℓ (x - siacShift r γ)
  refine Finset.measurable_sum _ fun γ _ ↦ ?_
  exact measurable_const.mul ((measurable_centralBSpline ℓ).comp (measurable_id.sub_const _))

/-- Global Lebesgue integrability of `siacKernel r (m + 1)`. -/
theorem integrable_siacKernel (r m : ℕ) : Integrable (siacKernel r (m + 1)) := by
  rw [show siacKernel r (m + 1) = fun x ↦
      ∑ γ : Fin (r + 1),
        siacCoeff r (m + 1) γ * centralBSpline (m + 1) (x - siacShift r γ) from rfl]
  exact integrable_finsetSum _ fun γ _ ↦
    ((integrable_centralBSpline m).comp_sub_right (siacShift r γ)).const_mul _

/-- Global Lebesgue integrability of `scaledSIACKernel r (m + 1) h` for $h \neq 0$. -/
theorem integrable_scaledSIACKernel (r m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    Integrable (scaledSIACKernel r (m + 1) h) := by
  rw [show scaledSIACKernel r (m + 1) h =
      fun x ↦ (1 / |h|) * siacKernel r (m + 1) (x / h) from rfl]
  exact ((integrable_siacKernel r m).comp_div hh).const_mul _

/-- Even symmetry of the SIAC coefficient vector: `siacCoeff r ℓ γ.rev = siacCoeff r ℓ γ`
when `ℓ ≥ 1`. -/
theorem siacCoeff_rev (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (γ : Fin (r + 1)) :
    siacCoeff r ℓ γ.rev = siacCoeff r ℓ γ := by
  let c_rev : Fin (r + 1) → ℝ := fun i ↦ siacCoeff r ℓ i.rev
  have hc : c_rev = siacCoeff r ℓ := by
    refine siacCoeff_unique r hℓ fun m ↦ ?_
    have h_bij :
        (∑ i : Fin (r + 1), c_rev i *
            ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r i) ^ (m : ℕ)) =
        ∑ i : Fin (r + 1), siacCoeff r ℓ i *
            ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r i.rev) ^ (m : ℕ) :=
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun i ↦ by
        simp [c_rev, Fin.rev_rev]
    rw [h_bij]
    have h_int_rev : ∀ i : Fin (r + 1),
        (∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r i.rev) ^ (m : ℕ)) =
        (-1 : ℝ) ^ (m : ℕ) * ∫ y : ℝ, centralBSpline ℓ y * (y + siacShift r i) ^ (m : ℕ) := by
      intro i
      rw [siacShift_rev]
      have hcomp :
          (∫ y : ℝ, centralBSpline ℓ (-y) * (-y - siacShift r i) ^ (m : ℕ)) =
          ∫ y : ℝ, centralBSpline ℓ y * (y - siacShift r i) ^ (m : ℕ) := by
        have h1 := Measure.integral_comp_mul_left
          (fun y : ℝ ↦ centralBSpline ℓ y * (y - siacShift r i) ^ (m : ℕ)) (-1)
        simpa using h1
      have hneg :
          (fun y : ℝ ↦ centralBSpline ℓ (-y) * (-y - siacShift r i) ^ (m : ℕ)) =
          fun y ↦ (-1 : ℝ) ^ (m : ℕ) * (centralBSpline ℓ y * (y + siacShift r i) ^ (m : ℕ)) := by
        ext y
        rw [centralBSpline_neg]
        have h1 : -y - siacShift r i = (-1 : ℝ) * (y + siacShift r i) := by ring
        rw [h1, mul_pow]
        ring
      have h_eq : (∫ y : ℝ, centralBSpline ℓ y * (y + -siacShift r i) ^ (m : ℕ)) =
          ∫ y : ℝ, (-1 : ℝ) ^ (m : ℕ) *
            (centralBSpline ℓ y * (y + siacShift r i) ^ (m : ℕ)) := by
        calc ∫ y : ℝ, centralBSpline ℓ y * (y + -siacShift r i) ^ (m : ℕ)
            = ∫ y : ℝ, centralBSpline ℓ y * (y - siacShift r i) ^ (m : ℕ) := by
              simp_rw [← sub_eq_add_neg]
          _ = ∫ y : ℝ, centralBSpline ℓ (-y) * (-y - siacShift r i) ^ (m : ℕ) := hcomp.symm
          _ = ∫ y : ℝ, (-1 : ℝ) ^ (m : ℕ) *
                (centralBSpline ℓ y * (y + siacShift r i) ^ (m : ℕ)) := by
              rw [hneg]
      rw [h_eq, integral_const_mul]
    simp_rw [h_int_rev, ← mul_assoc, mul_comm (siacCoeff r ℓ _) ((-1 : ℝ) ^ (m : ℕ)), mul_assoc,
      ← Finset.mul_sum, sum_siacCoeff_mul_moment r hℓ m]
    split_ifs with hm
    · simp [hm]
    · simp
  exact congr_fun hc γ

/-- Even symmetry of the SIAC kernel: $K^{(r,\ell)}(-x) = K^{(r,\ell)}(x)$ for $\ell \ge 1$. -/
theorem siacKernel_neg (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    siacKernel r ℓ (-x) = siacKernel r ℓ x := by
  rw [siacKernel_apply, siacKernel_apply]
  refine Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun γ ↦ ?_
  rw [siacCoeff_rev r hℓ γ]
  congr 1
  rw [siacShift_rev, sub_neg_eq_add, ← centralBSpline_neg]
  congr 1
  ring

/-- Even symmetry of the scaled SIAC kernel:
$K_h^{(r,\ell)}(-x) = K_h^{(r,\ell)}(x)$ for $\ell \ge 1$. -/
theorem scaledSIACKernel_neg (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h x : ℝ) :
    scaledSIACKernel r ℓ h (-x) = scaledSIACKernel r ℓ h x := by
  simp only [scaledSIACKernel_apply, neg_div, siacKernel_neg r hℓ]

/-- Exact monomial convolution formula for `siacKernelFrom r (m + 1) c`. -/
theorem integral_siacKernelFrom_mul_sub_pow (r m n : ℕ) (c : Fin (r + 1) → ℝ) (x : ℝ) :
    ∫ y : ℝ, siacKernelFrom r (m + 1) c (x - y) * y ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ (n - k) * (-1 : ℝ) ^ k *
          ∑ γ : Fin (r + 1), c γ *
            ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ k := by
  have h_sum_y : (fun y : ℝ ↦ siacKernelFrom r (m + 1) c (x - y) * y ^ n) =
      fun y ↦ ∑ γ : Fin (r + 1),
        c γ * (centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n) := by
    ext y
    rw [siacKernelFrom_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ by ring
  have hint_γ : ∀ γ : Fin (r + 1),
      Integrable (fun y : ℝ ↦ c γ * (centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n)) := by
    intro γ
    have hshift :
        (fun y : ℝ ↦ c γ * (centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n)) =
        fun y ↦ c γ * (centralBSpline (m + 1) (-(y - (x - siacShift r γ))) * y ^ n) := by
      ext y; ring_nf
    rw [hshift]
    have hev : (fun y : ℝ ↦ c γ * (centralBSpline (m + 1) (-(y - (x - siacShift r γ))) * y ^ n)) =
        fun y ↦ c γ * (centralBSpline (m + 1) (y - (x - siacShift r γ)) * y ^ n) := by
      ext y; rw [centralBSpline_neg]
    rw [hev]
    let d := x - siacShift r γ
    have hexp : (fun y : ℝ ↦ centralBSpline (m + 1) (y - d) * y ^ n) =
        fun y ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * d ^ (n - k)) * (centralBSpline (m + 1) (y - d) * (y - d) ^ k) := by
      ext y
      have hy : y ^ n = ((y - d) + d) ^ n := by ring
      rw [hy, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    change Integrable (fun y : ℝ ↦ c γ * (centralBSpline (m + 1) (y - d) * y ^ n))
    have heq_c : (fun y : ℝ ↦ c γ * (centralBSpline (m + 1) (y - d) * y ^ n)) =
        fun y ↦ c γ * ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * d ^ (n - k)) * (centralBSpline (m + 1) (y - d) * (y - d) ^ k) := by
      ext y; rw [congrFun hexp y]
    rw [heq_c]
    refine (integrable_finsetSum _ fun k _ ↦
      ((integrable_centralBSpline_mul_pow m k).comp_sub_right d).const_mul _).const_mul _
  rw [h_sum_y, integral_finsetSum _ fun γ _ ↦ hint_γ γ]
  have h_each : ∀ γ : Fin (r + 1),
      (∫ y : ℝ, c γ * (centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n)) =
      c γ * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ (n - k) * (-1 : ℝ) ^ k *
          ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ k := by
    intro γ
    rw [integral_const_mul]
    congr 1
    have h_neg :
        (∫ y : ℝ, centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n) =
        ∫ y : ℝ, centralBSpline (m + 1) (x + y - siacShift r γ) * (-y) ^ n := by
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ centralBSpline (m + 1) (x + t - siacShift r γ) * (-t) ^ n) (-1)
      simpa [sub_eq_add_neg] using h1
    have hcv :
        (∫ y : ℝ, centralBSpline (m + 1) (x - y - siacShift r γ) * y ^ n) =
        ∫ z : ℝ, centralBSpline (m + 1) (z - siacShift r γ) * (x - z) ^ n := by
      rw [h_neg]
      have h1 := integral_add_left_eq_self (μ := volume)
        (fun z : ℝ ↦ centralBSpline (m + 1) (z - siacShift r γ) * (x - z) ^ n) x
      have heq :
          (fun y : ℝ ↦ centralBSpline (m + 1) (x + y - siacShift r γ) * (-y) ^ n) =
          fun y ↦ centralBSpline (m + 1) ((x + y) - siacShift r γ) * (x - (x + y)) ^ n := by
        ext y; ring_nf
      rw [heq]
      simpa [add_comm x] using h1
    rw [hcv]
    have hcv2 := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ centralBSpline (m + 1) u * (x - (u + siacShift r γ)) ^ n)
      (siacShift r γ)
    have h_eq2 : (fun z : ℝ ↦ centralBSpline (m + 1) (z - siacShift r γ) * (x - z) ^ n) =
        fun z ↦ centralBSpline (m + 1) (z - siacShift r γ) *
          (x - ((z - siacShift r γ) + siacShift r γ)) ^ n := by
      ext z; ring_nf
    rw [h_eq2, hcv2]
    have hexp : (fun u : ℝ ↦ centralBSpline (m + 1) u * (x - (u + siacShift r γ)) ^ n) =
        fun u ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * x ^ (n - k) * (-1 : ℝ) ^ k) *
            (centralBSpline (m + 1) u * (u + siacShift r γ) ^ k) := by
      ext u
      rw [sub_eq_add_neg, add_comm x (-(u + siacShift r γ)), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hexp, integral_finsetSum _ fun k _ ↦
      (integrable_centralBSpline_mul_add_pow m k _).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]
  simp_rw [h_each, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Exact uniqueness and existence of polynomial reproduction up to degree `r`:
for `h = 1`, `K_c^{(r, m+1)} * (· ^ n) = (· ^ n)` for all `0 ≤ n ≤ r` iff
`c = siacCoeff r (m + 1)`. -/
theorem existsUnique_siacKernelFrom_reproduces_monomials (r m : ℕ) :
    ∃! c : Fin (r + 1) → ℝ, ∀ n : ℕ, n ≤ r → ∀ x : ℝ,
      ∫ y : ℝ, siacKernelFrom r (m + 1) c (x - y) * y ^ n = x ^ n := by
  refine ⟨siacCoeff r (m + 1), ?_, ?_⟩
  · intro n hn x
    rw [integral_siacKernelFrom_mul_sub_pow]
    have h_zero_up : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ (n - k) * (-1 : ℝ) ^ k *
          ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
            ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ k =
        if k = 0 then x ^ n else 0 := by
      intro k hk
      have hk_le : k ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
      let kFin : Fin (r + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
      have hm := sum_siacCoeff_mul_moment r (Nat.succ_pos m) kFin
      change ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
          ∫ y : ℝ, centralBSpline (m + 1) y * (y + siacShift r γ) ^ k =
        if k = 0 then 1 else 0 at hm
      rw [hm]
      split_ifs with h0
      · subst h0; simp
      · ring
    rw [Finset.sum_congr rfl h_zero_up, Finset.sum_ite_eq']
    simp
  · intro c hc
    refine siacCoeff_unique r (Nat.succ_pos m) fun mFin ↦ ?_
    have h_mom : ∀ k : ℕ, k ≤ r →
        ∑ γ : Fin (r + 1), c γ *
          ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ k =
        if k = 0 then 1 else 0 := by
      intro k hk
      have h0 := hc k hk 0
      rw [integral_siacKernelFrom_mul_sub_pow] at h0
      rcases k with _ | k
      · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
          Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, ↓reduceIte] at h0 ⊢
        exact h0
      · rw [Finset.sum_range_succ] at h0
        have h_prev : ∑ j ∈ Finset.range (k + 1),
            ((k + 1).choose j : ℝ) * (0 : ℝ) ^ (k + 1 - j) * (-1 : ℝ) ^ j *
              ∑ γ : Fin (r + 1), c γ *
                ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          rw [zero_pow (by omega)]
          ring
        rw [h_prev, zero_add] at h0
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
          zero_pow (Nat.succ_ne_zero k), mul_eq_zero] at h0
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hpow_ne : ((-1 : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact h0.resolve_left hpow_ne
    exact h_mom mFin.1 (Nat.le_of_lt_succ mFin.isLt)

/-- Monomial reproduction by the canonical SIAC kernel `siacKernel r (m + 1)`. -/
theorem integral_siacKernel_mul_sub_pow (r m : ℕ) {n : ℕ} (hn : n ≤ r) (x : ℝ) :
    ∫ y : ℝ, siacKernel r (m + 1) (x - y) * y ^ n = x ^ n := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_siacKernelFrom_reproduces_monomials r m
  have hc_eq : siacCoeff r (m + 1) = c := by
    refine huniq (siacCoeff r (m + 1)) ?_
    intro k hk u
    rw [integral_siacKernelFrom_mul_sub_pow]
    have h_zero_up : ∀ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * u ^ (k - j) * (-1 : ℝ) ^ j *
          ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
            ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ j =
        if j = 0 then u ^ k else 0 := by
      intro j hj
      have hj_le : j ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
      let jFin : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj_le⟩
      have hm := sum_siacCoeff_mul_moment r (Nat.succ_pos m) jFin
      change ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
          ∫ z : ℝ, centralBSpline (m + 1) z * (z + siacShift r γ) ^ j =
        if j = 0 then 1 else 0 at hm
      rw [hm]
      split_ifs with h0
      · subst h0; simp
      · ring
    rw [Finset.sum_congr rfl h_zero_up, Finset.sum_ite_eq']
    simp
  change ∫ y : ℝ, siacKernelFrom r (m + 1) (siacCoeff r (m + 1)) (x - y) * y ^ n = x ^ n
  rw [hc_eq]
  exact hc n hn x

/-- Integral moments of the SIAC kernel `siacKernel r (m + 1)`:
$\int_{\mathbb{R}} K^{(r,m+1)}(y) y^k\,dy = \delta_{k,0}$ for all $0 \le k \le r$. -/
theorem integral_siacKernel_mul_pow (r m : ℕ) {k : ℕ} (hk : k ≤ r) :
    ∫ y : ℝ, siacKernel r (m + 1) y * y ^ k = if k = 0 then 1 else 0 := by
  have h0 := integral_siacKernel_mul_sub_pow r m hk 0
  simp only [zero_sub] at h0
  have hrew : (fun y : ℝ ↦ siacKernel r (m + 1) (-y) * y ^ k) =
      fun y ↦ siacKernel r (m + 1) y * y ^ k := by
    ext y; rw [siacKernel_neg r (Nat.succ_pos m)]
  rw [hrew] at h0
  rcases k with _ | k
  · simpa using h0
  · simpa [zero_pow (Nat.succ_ne_zero k)] using h0

/-- Integrability of `siacKernel r (m + 1) y * y ^ k`. -/
theorem integrable_siacKernel_mul_pow (r m k : ℕ) :
    Integrable (fun y : ℝ ↦ siacKernel r (m + 1) y * y ^ k) := by
  let R : ℝ := ((r + m + 1 : ℕ) : ℝ) / 2
  have hsupp : ∀ y ∉ Set.Icc (-R) R, siacKernel r (m + 1) y * y ^ k = 0 := by
    intro y hy
    have hgt : R < |y| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
    rw [siacKernel_eq_zero_of_abs_gt r m hgt, zero_mul]
  have h_on : IntegrableOn (fun y : ℝ ↦ siacKernel r (m + 1) y * y ^ k) (Set.Icc (-R) R) := by
    refine ((integrable_siacKernel r m).abs.const_mul (R ^ k)).integrableOn.mono' ?_ ?_
    · exact ((measurable_siacKernel r (m + 1)).mul
        (measurable_id.pow_const k)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hyabs : |y| ≤ R := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc |siacKernel r (m + 1) y| * |y| ^ k
          ≤ |siacKernel r (m + 1) y| * R ^ k := by gcongr
        _ = R ^ k * |siacKernel r (m + 1) y| := mul_comm _ _
  exact h_on.integrable_of_forall_notMem_eq_zero hsupp

/-- Integrability of `|siacKernel r (m + 1) y| * |y| ^ k`. -/
theorem integrable_abs_siacKernel_mul_abs_pow (r m k : ℕ) :
    Integrable (fun y : ℝ ↦ |siacKernel r (m + 1) y| * |y| ^ k) := by
  have heq : (fun y : ℝ ↦ |siacKernel r (m + 1) y| * |y| ^ k) =
      fun y ↦ |siacKernel r (m + 1) y * y ^ k| := by
    ext y; rw [abs_mul, abs_pow]
  rw [heq]
  exact (integrable_siacKernel_mul_pow r m k).abs

/-- Scaled SIAC post-processing reproduces every polynomial `P : Polynomial ℝ` of degree `≤ r`,
for any nonzero step size `h ≠ 0` and any spline order `ℓ = m + 1 ≥ 1`:
`postProcess r (m + 1) h (fun y ↦ P.eval y) x = P.eval x`. -/
theorem postProcess_poly_eq (r m : ℕ) {h : ℝ} (hh : h ≠ 0) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ r) (x : ℝ) :
    postProcess r (m + 1) h (fun y ↦ P.eval y) x = P.eval x := by
  rw [postProcess_apply]
  have h_sc : ∀ k : ℕ, k ≤ r → ∀ u : ℝ,
      ∫ y : ℝ, scaledSIACKernel r (m + 1) h (u - y) * y ^ k = u ^ k := by
    intro k hk u
    have h_neg :
        (∫ y : ℝ, scaledSIACKernel r (m + 1) h (u - y) * y ^ k) =
        ∫ y : ℝ, (1 / |h|) * siacKernel r (m + 1) ((u + y) / h) * (-y) ^ k := by
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ (1 / |h|) * siacKernel r (m + 1) ((u + t) / h) * (-t) ^ k) (-1)
      simpa [scaledSIACKernel_apply, sub_eq_add_neg] using h1
    have hsub :
        (∫ y : ℝ, scaledSIACKernel r (m + 1) h (u - y) * y ^ k) =
        ∫ z : ℝ, (1 / |h|) * siacKernel r (m + 1) (z / h) * (u - z) ^ k := by
      rw [h_neg]
      have h1 := integral_add_left_eq_self (μ := volume)
        (fun z : ℝ ↦ (1 / |h|) * siacKernel r (m + 1) (z / h) * (u - z) ^ k) u
      have heq : (fun y : ℝ ↦ (1 / |h|) * siacKernel r (m + 1) ((u + y) / h) * (-y) ^ k) =
          fun y ↦ (1 / |h|) * siacKernel r (m + 1) ((u + y) / h) * (u - (u + y)) ^ k := by
        ext y; ring_nf
      rw [heq]
      simpa [add_comm u] using h1
    rw [hsub]
    have hcv := Measure.integral_comp_div
      (fun w : ℝ ↦ siacKernel r (m + 1) w * (u - h * w) ^ k) h
    have heq2 : (fun z : ℝ ↦ siacKernel r (m + 1) (z / h) * (u - h * (z / h)) ^ k) =
        fun z ↦ siacKernel r (m + 1) (z / h) * (u - z) ^ k := by
      ext z; rw [mul_div_cancel₀ _ hh]
    rw [heq2, smul_eq_mul] at hcv
    have h_factor :
        (∫ z : ℝ, (1 / |h|) * siacKernel r (m + 1) (z / h) * (u - z) ^ k) =
        (1 / |h|) * ∫ z : ℝ, siacKernel r (m + 1) (z / h) * (u - z) ^ k := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [h_factor, hcv, ← mul_assoc, one_div_mul_cancel (abs_ne_zero.mpr hh), one_mul]
    have hexp : (fun w : ℝ ↦ siacKernel r (m + 1) w * (u - h * w) ^ k) =
        fun w ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * u ^ (k - j) * (-h) ^ j) *
            (siacKernel r (m + 1) w * w ^ j) := by
      ext w
      rw [sub_eq_add_neg, add_comm u (-(h * w)), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [show -(h * w) = (-h) * w by ring, mul_pow]
        ring
    rw [hexp, integral_finsetSum _ fun j _ ↦
      (integrable_siacKernel_mul_pow r m j).const_mul _]
    have h_zero : ∀ j ∈ Finset.range (k + 1),
        ∫ w : ℝ, ((k.choose j : ℝ) * u ^ (k - j) * (-h) ^ j) *
            (siacKernel r (m + 1) w * w ^ j) =
        if j = 0 then u ^ k else 0 := by
      intro j hj
      rw [integral_const_mul, integral_siacKernel_mul_pow r m
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)]
      split_ifs with hj0
      · subst hj0; simp
      · ring
    rw [Finset.sum_congr rfl h_zero, Finset.sum_ite_eq']
    simp
  have h_poly : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * P.eval y) =
      fun y ↦ ∑ k ∈ Finset.range (r + 1),
        P.coeff k * (scaledSIACKernel r (m + 1) h (x - y) * y ^ k) := by
    ext y
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k : ℕ,
      Integrable (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * y ^ k) := by
    intro k
    let R : ℝ := |x| + |h| * (((r + m + 1 : ℕ) : ℝ) / 2) + 1
    have hsupp : ∀ y ∉ Set.Icc (-R) R,
        scaledSIACKernel r (m + 1) h (x - y) * y ^ k = 0 := by
      intro y hy
      have hy_gt : R < |y| := by by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
      have hgt : |h| * (((r + m + 1 : ℕ) : ℝ) / 2) < |x - y| := by
        have htri := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x] at htri
        dsimp [R] at hy_gt
        linarith
      rw [scaledSIACKernel_eq_zero_of_abs_gt r m hh hgt, zero_mul]
    have h_on : IntegrableOn (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * y ^ k)
        (Set.Icc (-R) R) := by
      have h_kern_int : Integrable (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y)) := by
        have := (integrable_scaledSIACKernel r m hh).comp_sub_right x
        have hneg : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (x - y) := by
          ext y; ring_nf
        have hev : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (y - x) := by
          ext y; rw [scaledSIACKernel_neg r (Nat.succ_pos m)]
        rwa [← hneg, hev]
      refine (h_kern_int.abs.const_mul (R ^ k)).integrableOn.mono' ?_ ?_
      · exact ((((measurable_siacKernel r (m + 1)).comp
          ((measurable_const.sub measurable_id).div_const h)).const_mul (1 / |h|)).mul
            (measurable_id.pow_const k)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        calc |scaledSIACKernel r (m + 1) h (x - y)| * |y| ^ k
            ≤ |scaledSIACKernel r (m + 1) h (x - y)| * R ^ k := by gcongr
          _ = R ^ k * |scaledSIACKernel r (m + 1) h (x - y)| := mul_comm _ _
    exact h_on.integrable_of_forall_notMem_eq_zero hsupp
  rw [h_poly, integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
  simp_rw [integral_const_mul]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h_sc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x]

/-- Exact benchmark computation: for `r = 0`, `m : ℕ`, `siacCoeff 0 (m + 1) 0 = 1`. -/
theorem siacCoeff_zero (m : ℕ) : siacCoeff 0 (m + 1) 0 = 1 := by
  have h := siacCoeff_unique 0 (Nat.succ_pos m) (c := fun _ ↦ 1) (fun j ↦ by
    fin_cases j
    simp [integral_centralBSpline])
  exact congr_fun h.symm 0

/-- Exact benchmark computation for `r = 2, ℓ = 2` (linear DG, quadratic B-spline kernel):
the three symmetric coefficients are `(-1/12, 7/6, -1/12)`. -/
theorem siacCoeff_two_two :
    siacCoeff 2 2 = ![(-1 / 12 : ℝ), 7 / 6, -1 / 12] := by
  refine (siacCoeff_unique 2 (by norm_num) ?_).symm
  intro m
  have h_even_2 : centralBSpline 2 =ᵐ[volume] iterConvBSpline 2 :=
    centralBSpline_ae_eq_iterConvBSpline 1
  have h_int_y0 : ∫ y : ℝ, centralBSpline 2 y = 1 := integral_centralBSpline 1
  have h_int_y1 : ∫ y : ℝ, centralBSpline 2 y * y = 0 := by
    have h_odd : (∫ y : ℝ, centralBSpline 2 (-y) * (-y)) = ∫ y : ℝ, centralBSpline 2 y * y := by
      have h1 := Measure.integral_comp_mul_left (fun y : ℝ ↦ centralBSpline 2 y * y) (-1)
      simpa using h1
    have heq : (fun y : ℝ ↦ centralBSpline 2 (-y) * (-y)) =
        fun y ↦ -(centralBSpline 2 y * y) := by
      ext y; rw [centralBSpline_neg]; ring
    rw [heq, integral_neg] at h_odd
    linarith
  have h_int_y2 : ∫ y : ℝ, centralBSpline 2 y * y ^ 2 = 1 / 6 := by
    have hae : (fun y : ℝ ↦ centralBSpline 2 y * y ^ 2) =ᵐ[volume]
        fun y ↦ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun y ↦ (1 - |y|) * y ^ 2) y := by
      filter_upwards [h_even_2] with y hy
      rw [hy, iterConvBSpline_two_apply]
      by_cases hy_mem : y ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hy_mem, max_eq_right]
        have : |y| ≤ 1 := abs_le.mpr hy_mem
        linarith
      · rw [Set.indicator_of_notMem hy_mem, max_eq_left, zero_mul]
        have : 1 < |y| := by by_contra hle; rw [not_lt, abs_le] at hle; exact hy_mem hle
        linarith
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hc_int : Continuous fun y : ℝ ↦ (1 - |y|) * y ^ 2 := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hc_int.intervalIntegrable _ _) (hc_int.intervalIntegrable _ _)
    rw [← hsplit]
    have h_left : ∫ y in (-1 : ℝ)..0, (1 - |y|) * y ^ 2 = ∫ y in (-1 : ℝ)..0, (y ^ 2 + y ^ 3) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      rw [abs_of_nonpos hy.2]
      ring
    have h_right : ∫ y in (0 : ℝ)..1, (1 - |y|) * y ^ 2 = ∫ y in (0 : ℝ)..1, (y ^ 2 - y ^ 3) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      rw [abs_of_nonneg hy.1]
      ring
    rw [h_left, h_right]
    have hd1 : ∀ y ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 + t ^ 4 / 4) (y ^ 2 + y ^ 3) y := by
      intro y _
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (y ^ 2) y := by
        convert ((hasDerivAt_pow 3 y).div_const 3) using 1
        simp
      have hb : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (y ^ 3) y := by
        convert ((hasDerivAt_pow 4 y).div_const 4) using 1
        simp
      exact ha.fun_add hb
    have hd2 : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - t ^ 4 / 4) (y ^ 2 - y ^ 3) y := by
      intro y _
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (y ^ 2) y := by
        convert ((hasDerivAt_pow 3 y).div_const 3) using 1
        simp
      have hb : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (y ^ 3) y := by
        convert ((hasDerivAt_pow 4 y).div_const 4) using 1
        simp
      exact ha.fun_sub hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 + y ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 - y ^ 3).intervalIntegrable _ _)]
    norm_num
  have hs0 : siacShift 2 0 = -1 := by norm_num [siacShift]
  have hs1 : siacShift 2 1 = 0 := by norm_num [siacShift]
  have hs2 : siacShift 2 2 = 1 := by norm_num [siacShift]
  have hi0 : Integrable (fun y : ℝ ↦ centralBSpline 2 y) := integrable_centralBSpline 1
  have hi1 : Integrable (fun y : ℝ ↦ centralBSpline 2 y * y) := by
    simpa using integrable_centralBSpline_mul_pow 1 1
  have hi2 : Integrable (fun y : ℝ ↦ centralBSpline 2 y * y ^ 2) :=
    integrable_centralBSpline_mul_pow 1 2
  have hint_sub : ∫ y : ℝ, centralBSpline 2 y * (y - 1) = -1 := by
    have heq : (fun y : ℝ ↦ centralBSpline 2 y * (y - 1)) =
        fun y ↦ centralBSpline 2 y * y - centralBSpline 2 y := by ext y; ring
    rw [heq, integral_sub hi1 hi0, h_int_y1, h_int_y0]
    ring
  have hint_add : ∫ y : ℝ, centralBSpline 2 y * (y + 1) = 1 := by
    have heq : (fun y : ℝ ↦ centralBSpline 2 y * (y + 1)) =
        fun y ↦ centralBSpline 2 y * y + centralBSpline 2 y := by ext y; ring
    rw [heq, integral_add hi1 hi0, h_int_y1, h_int_y0]
    ring
  have hint_sub_sq : ∫ y : ℝ, centralBSpline 2 y * (y - 1) ^ 2 = 7 / 6 := by
    have hsub_int : Integrable (fun y : ℝ ↦
        centralBSpline 2 y * y ^ 2 - 2 * (centralBSpline 2 y * y)) :=
      hi2.sub (hi1.const_mul 2)
    have h1 := integral_add hsub_int hi0
    have h2 := integral_sub hi2 (hi1.const_mul 2)
    have heq : (fun y : ℝ ↦ centralBSpline 2 y * (y - 1) ^ 2) =
        fun y ↦ (centralBSpline 2 y * y ^ 2 - 2 * (centralBSpline 2 y * y)) +
          centralBSpline 2 y := by ext y; ring
    rw [heq, h1, h2, integral_const_mul, h_int_y2, h_int_y1, h_int_y0]
    norm_num
  have hint_add_sq : ∫ y : ℝ, centralBSpline 2 y * (y + 1) ^ 2 = 7 / 6 := by
    have hadd_int : Integrable (fun y : ℝ ↦
        centralBSpline 2 y * y ^ 2 + 2 * (centralBSpline 2 y * y)) :=
      hi2.add (hi1.const_mul 2)
    have h1 := integral_add hadd_int hi0
    have h2 := integral_add hi2 (hi1.const_mul 2)
    have heq : (fun y : ℝ ↦ centralBSpline 2 y * (y + 1) ^ 2) =
        fun y ↦ (centralBSpline 2 y * y ^ 2 + 2 * (centralBSpline 2 y * y)) +
          centralBSpline 2 y := by ext y; ring
    rw [heq, h1, h2, integral_const_mul, h_int_y2, h_int_y1, h_int_y0]
    norm_num
  fin_cases m
  · simp [Fin.sum_univ_three, h_int_y0]; norm_num
  · rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      hs0, hs1, hs2, pow_one, add_zero]
    rw [show (fun y : ℝ ↦ centralBSpline 2 y * (y + (-1 : ℝ))) =
        fun y ↦ centralBSpline 2 y * (y - 1) by ext y; ring,
      hint_sub, h_int_y1, hint_add]
    norm_num
  · rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      hs0, hs1, hs2, add_zero]
    rw [show (fun y : ℝ ↦ centralBSpline 2 y * (y + (-1 : ℝ)) ^ 2) =
        fun y ↦ centralBSpline 2 y * (y - 1) ^ 2 by ext y; ring,
      hint_sub_sq, h_int_y2, hint_add_sq]
    norm_num

end Papers.arxiv_2312_09592
