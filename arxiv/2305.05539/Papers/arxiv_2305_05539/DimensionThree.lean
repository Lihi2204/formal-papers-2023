module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "Rellich Inequality via Radial
   Dissipativity", arXiv:2305.05539 (v1), https://arxiv.org/abs/2305.05539. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05539.HalfLineDissipativity
public import Papers.arxiv_2305_05539.RadialSpherical

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Bochner Inequality, Three-Dimensional Bounds, and Dimensional Sharpness

This module formalizes under standard Lean axioms the angular commutator $[L_j, L_k]$ of the
spherical derivatives on $\mathbb{R}^n \setminus \{0\}$, the pointwise trace-free spherical Hessian
estimate and integrated spherical Bochner spectral-gap inequality in dimensions $n \ge 3$, the
Bez--Machihara--Ozawa three-dimensional norm inequalities for the radial and spherical parts of the
Euclidean Laplacian, and the three-dimensional counterexamples demonstrating the sharpness of the
assumption $n \ge 4$ for radial-spherical angle positivity.

## Main declarations

- `Papers.arxiv_2305_05539.sphericalDeriv_comm_of_ne_zero`,
  `Papers.arxiv_2305_05539.sphericalDeriv_comm`:
  angular commutator $[L_j, L_k] u = \|x\|^{-2} (x_j L_k u - x_k L_j u)$.
- `Papers.arxiv_2305_05539.integral_norm_sphericalLaplacian_sq_bochner`,
  `Papers.arxiv_2305_05539.spherical_bochner_spectral_gap`,
  `Papers.arxiv_2305_05539.spherical_bochner_spectral_gap_testFunction`:
  integrated spherical Bochner identity and first-eigenvalue spectral-gap bound
  $(n - 1) \sum_{j=1}^n \|\|x\|^{-1} L_j f\|_{L^2}^2 \le \|\Delta_s f\|_{L^2}^2$ for $n \ge 3$.
- `Papers.arxiv_2305_05539.norm_radialLaplacian_sq_le_laplacian_sq_fin_three`,
  `five_eighths_sq_mul_norm_sphericalLaplacian_sq_le_laplacian_sq_fin_three`,
  `Papers.arxiv_2305_05539.bezMachiharaOzawa_fin_three_testFunction`,
  `Papers.arxiv_2305_05539.bezMachiharaOzawa_fin_three_eLpNorm`,
  `Papers.arxiv_2305_05539.rellich_inequality_fin_three_testFunction`:
  three-dimensional Bez--Machihara--Ozawa inequalities $\|\Delta_r f\|_2^2 \le \|\Delta f\|_2^2$,
  $(5/8)^2 \|\Delta_s f\|_2^2 \le \|\Delta f\|_2^2$, and the $n = 3$ Rellich inequality.
- `Papers.arxiv_2305_05539.exists_testFunction_fin_three_re_inner_lt_zero`,
  `Papers.arxiv_2305_05539.exists_testFunction_fin_three_complex_re_inner_lt_zero`:
  smooth compactly supported test functions on $\mathbb{R}^3 \setminus \{0\}$ with
  $\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle < 0$ and
  $\|\Delta f\|_2^2 < \|\Delta_r f\|_2^2 + \|\Delta_s f\|_2^2$.

## Source correspondence

- `Hua-RellichRadialDissipa.ltx` (`arXiv:2305.05539v1`), Section 1:
  - Lines 374--383: sharpness of the dimension threshold $n \ge 4$ for radial-spherical angle
    positivity $\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle \ge 0$ and
    $\|\Delta f\|_2^2 \ge \|\Delta_r f\|_2^2 + \|\Delta_s f\|_2^2$.
  - Lines 385--389: three-dimensional inequalities $\|\Delta f\|_2^2 \ge \|\Delta_r f\|_2^2$ and
    $\|\Delta f\|_2^2 \ge (5/8)^2 \|\Delta_s f\|_2^2$ on $\mathbb{R}^3 \setminus \{0\}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05539

open Set Filter Topology MeasureTheory InnerProductSpace PaperLib PaperLib.InnerProductSpace
open scoped ContDiff ComplexConjugate InnerProductSpace Laplacian ENNReal Distributions

/-! ### Angular commutator and pointwise trace-free spherical Hessian bound -/

section CommutatorAndHessian

private noncomputable def angularTangentialVec {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j 1 - (x j / ‖x‖ ^ 2) • x

private lemma sphericalDeriv_eq_fderiv_angular {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin n) (u : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalDeriv j u x = fderiv ℝ u x (angularTangentialVec j x) := by
  rw [sphericalDeriv_apply, radialDeriv_apply, angularTangentialVec, map_sub, map_smul, smul_smul]
  congr 2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring

private lemma inner_single_one_coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by simp [PiLp.inner_apply]

private lemma sum_sq_coord_eq_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

private lemma inner_angularTangentialVec_self {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪x, angularTangentialVec j x⟫_ℝ = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [angularTangentialVec]
  · rw [angularTangentialVec, inner_sub_right, inner_smul_right, inner_single_one_coord,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
      sub_self]

private lemma angularTangentialVec_coord {n : ℕ} (j k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    angularTangentialVec j x k = (if k = j then (1 : ℝ) else 0) - x j * x k / ‖x‖ ^ 2 := by
  simp only [angularTangentialVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div]
  congr 1; simp [eq_comm]

private lemma angularTangentialVec_coord_symm {n : ℕ} (j k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    angularTangentialVec j x k = angularTangentialVec k x j := by
  rw [angularTangentialVec_coord, angularTangentialVec_coord]
  by_cases hjk : k = j
  · subst hjk; ring
  · simp [hjk, Ne.symm hjk, mul_comm]

private lemma hasFDerivAt_coord_eval {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k)
      (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) =
      ⇑(innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) by
    ext y; simp [real_inner_comm, inner_single_one_coord]]
  exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt

private lemma hasFDerivAt_inv_norm_sq_at {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2)⁻¹)
      ((-(2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2)⁻¹) = fun y ↦ ‖y‖ ^ (-2 : ℝ) by
    ext y; rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two]]
  simpa only [show (-2 : ℝ) - 2 = -4 by norm_num] using
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx

private lemma differentiableAt_coord_div_norm_sq {n : ℕ} (k : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y k / ‖y‖ ^ 2) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y k / ‖y‖ ^ 2) =
      fun y ↦ y k * (‖y‖ ^ 2)⁻¹ by ext y; rw [div_eq_mul_inv]]
  exact (hasFDerivAt_coord_eval k x).differentiableAt.fun_mul
    (hasFDerivAt_inv_norm_sq_at hx).differentiableAt

private lemma fderiv_coord_div_norm_sq_of_inner_eq_zero {n : ℕ} (k : Fin n)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y k / ‖y‖ ^ 2) x v = v k / ‖x‖ ^ 2 := by
  have hprod := (hasFDerivAt_coord_eval k x).fun_mul (hasFDerivAt_inv_norm_sq_at hx)
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y k / ‖y‖ ^ 2) =
      fun y ↦ y k * (‖y‖ ^ 2)⁻¹ by ext y; rw [div_eq_mul_inv], hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, coe_innerSL_apply, smul_eq_mul, hxv,
    mul_zero, zero_add]
  rw [real_inner_comm, inner_single_one_coord, div_eq_mul_inv, mul_comm]

private lemma differentiableAt_angularTangentialVec {n : ℕ} (k : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (angularTangentialVec k) x :=
  (differentiableAt_const _).fun_sub
    ((differentiableAt_coord_div_norm_sq k hx).fun_smul differentiableAt_id)

private lemma fderiv_angularTangentialVec_angular {n : ℕ} (j k : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fderiv ℝ (angularTangentialVec k) x (angularTangentialVec j x) =
      -((angularTangentialVec j x k / ‖x‖ ^ 2) • x) -
        (x k / ‖x‖ ^ 2) • angularTangentialVec j x := by
  have hcoef := (hasFDerivAt_coord_eval k x).fun_mul (hasFDerivAt_inv_norm_sq_at hx)
  have hsub := (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ)) x).fun_sub
    (hcoef.fun_smul (hasFDerivAt_id x))
  rw [show angularTangentialVec k = fun y : EuclideanSpace ℝ (Fin n) ↦
      EuclideanSpace.single k 1 - (y k * (‖y‖ ^ 2)⁻¹) • id y by
    ext y i; simp [angularTangentialVec, div_eq_mul_inv], hsub.fderiv]
  simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, coe_innerSL_apply, id_eq,
    smul_eq_mul, zero_sub, inner_angularTangentialVec_self, mul_zero, zero_add]
  rw [real_inner_comm, inner_single_one_coord]
  ext i; simp [div_eq_mul_inv]; ring

private lemma sphericalDeriv_sphericalDeriv_of_ne_zero {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j k : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hx : x ≠ 0) :
    sphericalDeriv j (sphericalDeriv k u) x =
      fderiv ℝ (fderiv ℝ u) x (angularTangentialVec j x) (angularTangentialVec k x) -
        (angularTangentialVec j x k / ‖x‖ ^ 2) • fderiv ℝ u x x -
        (x k / ‖x‖ ^ 2) • sphericalDeriv j u x := by
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [sphericalDeriv_eq_fderiv_angular, funext (sphericalDeriv_eq_fderiv_angular k u),
    fderiv_clm_apply hu2 (differentiableAt_angularTangentialVec k hx)]
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  rw [fderiv_angularTangentialVec_angular j k hx, map_sub, map_neg, map_smul, map_smul,
    ← sphericalDeriv_eq_fderiv_angular j u x]
  abel_nf

/-- Pointwise angular commutator identity away from the origin: for any $C^2$ map $u$ at
$x \ne 0$, $(L_j L_k u)(x) - (L_k L_j u)(x) =
\frac{x_j}{\|x\|^2} (L_k u)(x) - \frac{x_k}{\|x\|^2} (L_j u)(x)$. -/
theorem sphericalDeriv_comm_of_ne_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j k : Fin n) {u : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hx : x ≠ 0) :
    sphericalDeriv j (sphericalDeriv k u) x - sphericalDeriv k (sphericalDeriv j u) x =
      (x j / ‖x‖ ^ 2) • sphericalDeriv k u x - (x k / ‖x‖ ^ 2) • sphericalDeriv j u x := by
  rw [sphericalDeriv_sphericalDeriv_of_ne_zero j k hu hx,
    sphericalDeriv_sphericalDeriv_of_ne_zero k j hu hx,
    (hu.isSymmSndFDerivAt (by simp)).eq (angularTangentialVec j x) (angularTangentialVec k x),
    angularTangentialVec_coord_symm j k x]
  abel_nf

/-- Global angular commutator identity on $\mathbb{R}^n$ for $C^2$ maps supported away from the
origin: $(L_j L_k u)(x) - (L_k L_j u)(x) =
\frac{x_j}{\|x\|^2} (L_k u)(x) - \frac{x_k}{\|x\|^2} (L_j u)(x)$. -/
theorem sphericalDeriv_comm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j k : Fin n) {u : EuclideanSpace ℝ (Fin n) → F} (hu : ContDiff ℝ 2 u)
    (ht : tsupport u ⊆ {0}ᶜ) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalDeriv j (sphericalDeriv k u) x - sphericalDeriv k (sphericalDeriv j u) x =
      (x j / ‖x‖ ^ 2) • sphericalDeriv k u x - (x k / ‖x‖ ^ 2) • sphericalDeriv j u x := by
  rcases ne_or_eq x 0 with hx | rfl
  · exact sphericalDeriv_comm_of_ne_zero j k hu.contDiffAt hx
  · have h0 : ∀ a b : Fin n, sphericalDeriv a (sphericalDeriv b u) 0 = 0 := fun a b ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦
        ht ((tsupport_sphericalDeriv_subset a _).trans (tsupport_sphericalDeriv_subset b u) hm) rfl
    rw [h0 j k, h0 k j]; simp

private lemma inner_real_smul_comm {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (u v : 𝕜) :
    ⟪u, c • v⟫_𝕜 = ⟪c • u, v⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.inner_apply,
    RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  ring

private lemma re_inner_real_smul_left {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (u v : 𝕜) :
    RCLike.re ⟪c • u, v⟫_𝕜 = c * RCLike.re ⟪u, v⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_mul, RCLike.inner_apply, RCLike.inner_apply,
    map_mul (starRingEnd 𝕜), RCLike.conj_ofReal,
    show v * ((c : 𝕜) * starRingEnd 𝕜 u) = (c : 𝕜) * (v * starRingEnd 𝕜 u) by ring,
    RCLike.re_ofReal_mul]

private lemma re_sum_finset {𝕜 ι : Type*} [RCLike 𝕜] (s : Finset ι) (g : ι → 𝕜) :
    RCLike.re (∑ i ∈ s, g i) = ∑ i ∈ s, RCLike.re (g i) :=
  map_sum RCLike.reCLM.toLinearMap g s

private noncomputable def sphericalHessian {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  sphericalDeriv k (sphericalDeriv j f) x + (x j / ‖x‖ ^ 2) • sphericalDeriv k f x

private lemma sum_diag_sphericalHessian {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, sphericalHessian j j f x = sphericalLaplacian f x := by
  dsimp only [sphericalHessian]
  rw [Finset.sum_add_distrib, ← sphericalLaplacian_apply]
  have hzero : ∑ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalDeriv j f x = 0 := by
    simp_rw [show ∀ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalDeriv j f x =
        ‖x‖⁻¹ • ((x j / ‖x‖) • sphericalDeriv j f x) from fun _ ↦ by
      rw [smul_smul, sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring_nf,
      ← Finset.smul_sum, sum_div_norm_smul_sphericalDeriv_eq_zero, smul_zero]
  rw [hzero, add_zero]

private lemma sum_coord_div_norm_sq_sphericalDeriv_two_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : Fin n) {f : EuclideanSpace ℝ (Fin n) → 𝕜} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ∑ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalDeriv k (sphericalDeriv j f) x =
      -((‖x‖ ^ 2)⁻¹ • sphericalDeriv k f x) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let g : Fin n → EuclideanSpace ℝ (Fin n) → 𝕜 :=
    fun j y ↦ (y j / ‖y‖ ^ 2) • sphericalDeriv j f y
  have hg_diff : ∀ j : Fin n, DifferentiableAt ℝ (g j) x := fun j ↦ by
    refine (differentiableAt_coord_div_norm_sq j hx).fun_smul ?_
    rw [funext (sphericalDeriv_eq_fderiv_angular j f)]
    exact hf2.clm_apply (differentiableAt_angularTangentialVec j hx)
  have hsum_zero : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, g j y) = 0 := by
    ext y; simp only [g, Pi.zero_apply]
    simp_rw [show ∀ j : Fin n, (y j / ‖y‖ ^ 2) • sphericalDeriv j f y =
        ‖y‖⁻¹ • ((y j / ‖y‖) • sphericalDeriv j f y) from fun _ ↦ by
      rw [smul_smul, sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring_nf,
      ← Finset.smul_sum, sum_div_norm_smul_sphericalDeriv_eq_zero, smul_zero]
  have hfderiv_sum : ∑ j : Fin n, fderiv ℝ (g j) x (angularTangentialVec k x) = 0 := by
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hg_diff j).hasFDerivAt
    have h0 : fderiv ℝ (fun y ↦ ∑ j : Fin n, g j y) x (angularTangentialVec k x) = 0 := by
      rw [hsum_zero]; simp
    rwa [hd.fderiv, FunLike.coe_sum, Finset.sum_apply] at h0
  have hterm : ∀ j : Fin n, fderiv ℝ (g j) x (angularTangentialVec k x) =
      (angularTangentialVec k x j / ‖x‖ ^ 2) • sphericalDeriv j f x +
        (x j / ‖x‖ ^ 2) • sphericalDeriv k (sphericalDeriv j f) x := fun j ↦ by
    have hlj_diff : DifferentiableAt ℝ (sphericalDeriv j f) x := by
      rw [funext (sphericalDeriv_eq_fderiv_angular j f)]
      exact hf2.clm_apply (differentiableAt_angularTangentialVec j hx)
    change fderiv ℝ (fun y ↦ (y j / ‖y‖ ^ 2) • sphericalDeriv j f y) x
      (angularTangentialVec k x) = _
    rw [((differentiableAt_coord_div_norm_sq j hx).hasFDerivAt.fun_smul
      hlj_diff.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [fderiv_coord_div_norm_sq_of_inner_eq_zero j hx (inner_angularTangentialVec_self k x),
      ← sphericalDeriv_eq_fderiv_angular k (sphericalDeriv j f) x, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib] at hfderiv_sum
  have hfirst : ∑ j : Fin n, (angularTangentialVec k x j / ‖x‖ ^ 2) • sphericalDeriv j f x =
      (‖x‖ ^ 2)⁻¹ • sphericalDeriv k f x := by
    have hexp : ∀ j : Fin n, (angularTangentialVec k x j / ‖x‖ ^ 2) • sphericalDeriv j f x =
        (if j = k then (‖x‖ ^ 2)⁻¹ • sphericalDeriv j f x else 0) -
          (x k / ‖x‖ ^ 3) • ((x j / ‖x‖) • sphericalDeriv j f x) := fun j ↦ by
      rw [angularTangentialVec_coord]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, sub_div, one_div, sub_smul, smul_smul]
        congr 2; field_simp [hnx]
      · simp only [hjk, ↓reduceIte, zero_sub, neg_div, neg_smul, smul_smul]
        congr 2; field_simp [hnx]
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_div_norm_smul_sphericalDeriv_eq_zero, smul_zero, sub_zero]
    simp
  rw [hfirst] at hfderiv_sum
  exact eq_neg_of_add_eq_zero_right hfderiv_sum

private lemma sum_right_sphericalHessian_eq_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ∑ j : Fin n, (x j / ‖x‖) • sphericalHessian k j f x = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  have hdiv2 : ∑ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalHessian k j f x = 0 := by
    dsimp only [sphericalHessian]
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    have hsq_sum : ∑ j : Fin n, (x j / ‖x‖ ^ 2) * (x j / ‖x‖ ^ 2) = (‖x‖ ^ 2)⁻¹ := by
      calc ∑ j : Fin n, (x j / ‖x‖ ^ 2) * (x j / ‖x‖ ^ 2)
        _ = (∑ j : Fin n, (x j) ^ 2) / ‖x‖ ^ 4 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (‖x‖ ^ 2)⁻¹ := by rw [sum_sq_coord_eq_norm_sq]; field_simp [hnx2]
    rw [sum_coord_div_norm_sq_sphericalDeriv_two_eq k hf hx, hsq_sum, neg_add_cancel]
  calc ∑ j : Fin n, (x j / ‖x‖) • sphericalHessian k j f x
    _ = ‖x‖ • ∑ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalHessian k j f x := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [smul_smul]; congr 1; field_simp [hnx]
    _ = 0 := by rw [hdiv2, smul_zero]

private lemma sum_norm_sphericalHessian_sq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ∑ k : Fin n, ∑ j : Fin n, ‖sphericalHessian k j f x‖ ^ 2 =
      (∑ k : Fin n, ∑ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) -
        ∑ k : Fin n, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  have hrow : ∀ k : Fin n, ∑ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2 =
      (∑ j : Fin n, ‖sphericalHessian k j f x‖ ^ 2) +
        ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2 := fun k ↦ by
    have hsub : ∀ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2 =
        ‖sphericalHessian k j f x‖ ^ 2 -
          2 * RCLike.re ⟪(x j / ‖x‖ ^ 2) • sphericalHessian k j f x, sphericalDeriv k f x⟫_𝕜 +
          ((x j) ^ 2 / ‖x‖ ^ 4) * ‖sphericalDeriv k f x‖ ^ 2 := fun j ↦ by
      rw [show sphericalDeriv k (sphericalDeriv j f) x =
          sphericalHessian k j f x - (x j / ‖x‖ ^ 2) • sphericalDeriv k f x by
        dsimp [sphericalHessian]; abel,
        (norm_sub_sq_eq_re_inner (𝕜 := 𝕜) _ _).1, inner_real_smul_comm (x j / ‖x‖ ^ 2),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← re_sum_finset, ← sum_inner]
    have horth : ∑ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalHessian k j f x = 0 := by
      simp_rw [show ∀ j : Fin n, (x j / ‖x‖ ^ 2) • sphericalHessian k j f x =
          ‖x‖⁻¹ • ((x j / ‖x‖) • sphericalHessian k j f x) from fun _ ↦ by
        rw [smul_smul]; congr 1; field_simp [hnx],
        ← Finset.smul_sum, sum_right_sphericalHessian_eq_zero k hf hx, smul_zero]
    have hsq : ∑ j : Fin n, (x j) ^ 2 / ‖x‖ ^ 4 = ‖x‖⁻¹ ^ 2 := by
      rw [← Finset.sum_div, sum_sq_coord_eq_norm_sq]; field_simp [hnx, hnx2]
    rw [horth, inner_zero_left, map_zero, mul_zero, sub_zero, ← Finset.sum_mul, hsq,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow]
  simp_rw [hrow, Finset.sum_add_distrib]; ring

private lemma norm_sphericalLaplacian_sq_le_mul_sum_sphericalHessian {n : ℕ} (hn : 2 ≤ n)
    {𝕜 : Type*} [RCLike 𝕜] {f : EuclideanSpace ℝ (Fin n) → 𝕜} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ‖sphericalLaplacian f x‖ ^ 2 ≤
      ((n : ℝ) - 1) * ∑ k : Fin n, ∑ j : Fin n, ‖sphericalHessian k j f x‖ ^ 2 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  let P : Fin n → Fin n → ℝ := fun k j ↦ (if k = j then (1 : ℝ) else 0) - x k * x j / ‖x‖ ^ 2
  have hP_trace : ∑ k : Fin n, ∑ j : Fin n, P k j • sphericalHessian k j f x =
      sphericalLaplacian f x := by
    have hinner : ∀ k : Fin n, ∑ j : Fin n, P k j • sphericalHessian k j f x =
        sphericalHessian k k f x -
          (x k / ‖x‖) • ∑ j : Fin n, (x j / ‖x‖) • sphericalHessian k j f x := fun k ↦ by
      simp_rw [P, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul,
        show ∀ j : Fin n, (x k / ‖x‖) * (x j / ‖x‖) = x k * x j / ‖x‖ ^ 2 from fun _ ↦ by
          rw [sq, div_mul_div_comm]]
    simp_rw [hinner, sum_right_sphericalHessian_eq_zero _ hf hx, smul_zero, sub_zero]
    exact sum_diag_sphericalHessian f x
  have hP_sq : ∑ k : Fin n, ∑ j : Fin n, (P k j) ^ 2 = (n : ℝ) - 1 := by
    have hrow : ∀ k : Fin n, ∑ j : Fin n, (P k j) ^ 2 = 1 - (x k) ^ 2 / ‖x‖ ^ 2 := fun k ↦ by
      have hterm : ∀ j : Fin n, (P k j) ^ 2 = (if j = k then (1 : ℝ) else 0) -
          (if j = k then 2 * (x k) ^ 2 / ‖x‖ ^ 2 else 0) +
          (x k) ^ 2 * (x j) ^ 2 / ‖x‖ ^ 4 := fun j ↦ by
        dsimp only [P]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]; ring
        · simp only [hjk, Ne.symm hjk, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true,
        show ∀ j : Fin n, (x k) ^ 2 * (x j) ^ 2 / ‖x‖ ^ 4 =
          ((x k) ^ 2 / ‖x‖ ^ 4) * (x j) ^ 2 from fun _ ↦ by ring,
        ← Finset.mul_sum, sum_sq_coord_eq_norm_sq]
      field_simp [hnx2]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.sum_div, sum_sq_coord_eq_norm_sq, div_self hnx2]
  have hnonneg : 0 ≤ ∑ k : Fin n, ∑ j : Fin n,
      ‖sphericalHessian k j f x - (P k j / ((n : ℝ) - 1)) • sphericalLaplacian f x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpt : ∀ k j : Fin n,
      ‖sphericalHessian k j f x - (P k j / ((n : ℝ) - 1)) • sphericalLaplacian f x‖ ^ 2 =
        ‖sphericalHessian k j f x‖ ^ 2 -
          (2 / ((n : ℝ) - 1)) *
            RCLike.re ⟪P k j • sphericalHessian k j f x, sphericalLaplacian f x⟫_𝕜 +
          ((P k j) ^ 2 / ((n : ℝ) - 1) ^ 2) * ‖sphericalLaplacian f x‖ ^ 2 := fun k j ↦ by
    rw [(norm_sub_sq_eq_re_inner (𝕜 := 𝕜) _ _).1, inner_real_smul_comm (P k j / ((n : ℝ) - 1)),
      show (P k j / ((n : ℝ) - 1)) • sphericalHessian k j f x =
        (1 / ((n : ℝ) - 1)) • (P k j • sphericalHessian k j f x) by rw [smul_smul]; congr 1; ring,
      re_inner_real_smul_left (1 / ((n : ℝ) - 1)), norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, div_pow]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← re_sum_finset, ← sum_inner] at hnonneg
  simp_rw [← Finset.sum_mul, ← Finset.sum_div] at hnonneg
  rw [hP_trace, hP_sq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hnonneg
  have hmul := mul_nonneg hn1_pos.le hnonneg
  field_simp [hn1_ne] at hmul; linarith

end CommutatorAndHessian

/-! ### Integrated spherical Bochner identity and spectral-gap inequality ($n \ge 3$) -/

section SphericalBochner

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma contDiff_coord_div_norm_sq_smul {n : ℕ} (j : Fin n) (c : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → 𝕜} (hw : ContDiff ℝ 0 w) (htw : tsupport w ⊆ {0}ᶜ) :
    ContDiff ℝ 0 (fun x : EuclideanSpace ℝ (Fin n) ↦ (c * x j / ‖x‖ ^ 2) • w x) := by
  have hcoord : ContDiff ℝ 0 (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) =
        ⇑(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) by
      ext y; simp [real_inner_comm, inner_single_one_coord]]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
  have hcoef : ContDiffOn ℝ 0
      (fun x : EuclideanSpace ℝ (Fin n) ↦ c * x j / ‖x‖ ^ 2) {0}ᶜ := by
    refine ((contDiff_const.mul hcoord).contDiffOn.mul ?_).congr
      fun _ _ ↦ (div_eq_mul_inv _ _).symm
    intro x hx
    exact (((contDiffAt_norm ℝ hx).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx)).contDiffWithinAt).congr
      (fun y _ ↦ by rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two])
      (by rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two])
  exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝕜 →L[ℝ] 𝕜).contDiff_of_tsupport_subset_right
    hcoef hw.contDiffOn isOpen_compl_singleton htw

private lemma integrable_inner_compact_left {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hu : Continuous u) (hv : Continuous v) (hsupp : HasCompactSupport u) :
    Integrable (fun x ↦ ⟪u x, v x⟫_𝕜) :=
  (hu.inner hv).integrable_of_hasCompactSupport
    (hsupp.mono fun _ hx h0 ↦ hx (by dsimp only; rw [h0, inner_zero_left]))

private lemma integrable_inner_compact_right {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hu : Continuous u) (hv : Continuous v) (hsupp : HasCompactSupport v) :
    Integrable (fun x ↦ ⟪u x, v x⟫_𝕜) :=
  (hu.inner hv).integrable_of_hasCompactSupport
    (hsupp.mono fun _ hx h0 ↦ hx (by dsimp only; rw [h0, inner_zero_right]))

private lemma integrable_norm_sq_of_compact {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hG : Continuous G) (hsupp : HasCompactSupport G) :
    Integrable (fun x ↦ ‖G x‖ ^ 2) :=
  (hG.norm.pow 2).integrable_of_hasCompactSupport
    (hsupp.mono fun _ hx h0 ↦ hx (by dsimp only [Pi.pow_apply]; rw [h0, norm_zero,
      zero_pow two_ne_zero]))

private lemma integrable_add_fn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u v : α → E} (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x ↦ u x + v x) μ := hu.add hv

private lemma integrable_sub_fn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u v : α → E} (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x ↦ u x - v x) μ := hu.sub hv

private lemma integrable_neg_fn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u : α → E} (hu : Integrable u μ) :
    Integrable (fun x ↦ -u x) μ := hu.neg

private lemma integrable_sum_fn {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {F : ι → α → E}
    (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact integrable_add_fn (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma integral_add_fn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ x, (u x + v x) ∂μ) = (∫ x, u x ∂μ) + ∫ x, v x ∂μ := integral_add hu hv

private lemma integral_sub_fn {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ x, (u x - v x) ∂μ) = (∫ x, u x ∂μ) - ∫ x, v x ∂μ := integral_sub hu hv

/-- Integrated spherical Bochner identity on $\mathbb{R}^n \setminus \{0\}$: for every $C^3$
compactly supported map $f : \mathbb{R}^n \to \mathbb{K}$ with closed support in
$\mathbb{R}^n \setminus \{0\}$,
$\int_{\mathbb{R}^n} \|\Delta_s f(x)\|^2\,\mathrm{d}x =
\sum_{k=1}^n \sum_{j=1}^n \int_{\mathbb{R}^n} \|(L_k L_j f)(x)\|^2\,\mathrm{d}x +
(n - 3) \sum_{k=1}^n \int_{\mathbb{R}^n} \|\|x\|^{-1} (L_k f)(x)\|^2\,\mathrm{d}x$. -/
theorem integral_norm_sphericalLaplacian_sq_bochner {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖sphericalLaplacian f x‖ ^ 2 =
      (∑ k : Fin n, ∑ j : Fin n, ∫ x, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) +
        ((n : ℝ) - 3) * ∑ k : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hf12 : ContDiff ℝ (1 + 2) f := by convert hf using 1; norm_num
  have hds_c1 : ContDiff ℝ 1 (sphericalLaplacian f) := contDiff_sphericalLaplacian hf12 ht
  have hds_ts : tsupport (sphericalLaplacian f) ⊆ {0}ᶜ :=
    (tsupport_sphericalLaplacian_subset f).trans ht
  have hlj_c2 : ∀ j : Fin n, ContDiff ℝ 2 (sphericalDeriv j f) := fun j ↦
    contDiff_sphericalDeriv j hf21 ht
  have hlj_supp : ∀ j : Fin n, HasCompactSupport (sphericalDeriv j f) := fun j ↦
    hasCompactSupport_sphericalDeriv j hsupp
  have hlj_ts : ∀ j : Fin n, tsupport (sphericalDeriv j f) ⊆ {0}ᶜ := fun j ↦
    (tsupport_sphericalDeriv_subset j f).trans ht
  have hlkj_c1 : ∀ k j : Fin n, ContDiff ℝ 1 (sphericalDeriv k (sphericalDeriv j f)) := fun k j ↦
    contDiff_sphericalDeriv k (by convert hlj_c2 j using 1; norm_num) (hlj_ts j)
  have hlkj_supp : ∀ k j : Fin n, HasCompactSupport (sphericalDeriv k (sphericalDeriv j f)) :=
    fun k j ↦ hasCompactSupport_sphericalDeriv k (hlj_supp j)
  have hlkj_ts : ∀ k j : Fin n, tsupport (sphericalDeriv k (sphericalDeriv j f)) ⊆ {0}ᶜ :=
    fun k j ↦ (tsupport_sphericalDeriv_subset k _).trans (hlj_ts j)
  have hstep1 : ∫ x, ‖sphericalLaplacian f x‖ ^ 2 =
      RCLike.re (∑ k : Fin n, ∫ x, ⟪sphericalDeriv k f x,
        sphericalDeriv k (-sphericalLaplacian f) x⟫_𝕜) := by
    rw [← integral_inner_neg_sphericalLaplacian_left (v := -sphericalLaplacian f)
      hf2 hds_c1.neg hsupp ht ((tsupport_neg (sphericalLaplacian f)).subset.trans hds_ts)]
    have hint := integrable_inner_compact_left (u := fun x ↦ -sphericalLaplacian f x)
      (v := -sphericalLaplacian f) hds_c1.continuous.neg hds_c1.continuous.neg
      (hasCompactSupport_sphericalLaplacian hsupp).neg
    have hre := RCLike.reCLM.integral_comp_comm hint
    dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [inner_neg_left, inner_neg_right, neg_neg, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hneg_ds : ∀ k : Fin n, sphericalDeriv k (-sphericalLaplacian f) =
      fun x ↦ -∑ j : Fin n, sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x := by
    intro k; ext x; rw [sphericalDeriv_eq_fderiv_angular]
    have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hlkj_c1 j j).differentiable one_ne_zero x).hasFDerivAt).fun_neg
    rw [show -sphericalLaplacian f =
        fun y ↦ -∑ j : Fin n, sphericalDeriv j (sphericalDeriv j f) y by
      ext y; simp [sphericalLaplacian_apply],
      hd.fderiv, _root_.neg_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [← sphericalDeriv_eq_fderiv_angular]
  have hcomm_step : ∀ k : Fin n,
      (∫ x, ⟪sphericalDeriv k f x, sphericalDeriv k (-sphericalLaplacian f) x⟫_𝕜) =
        (∑ j : Fin n, ∫ x,
          ⟪sphericalDeriv k (sphericalDeriv j f) x -
              (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
              (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
            sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) -
          ∫ x, ⟪sphericalDeriv k f x, (x k / ‖x‖ ^ 2) • sphericalLaplacian f x⟫_𝕜 := by
    intro k; rw [hneg_ds k]
    have hi_kjj : ∀ j : Fin n, Integrable (fun x ↦
        ⟪sphericalDeriv k f x, -sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x⟫_𝕜) :=
      fun j ↦ integrable_inner_compact_left (hlj_c2 k).continuous
        (contDiff_sphericalDeriv k (m := 0) (by simpa using hlkj_c1 j j)
          (hlkj_ts j j)).continuous.neg (hlj_supp k)
    rw [show (∫ x, ⟪sphericalDeriv k f x,
          -∑ j : Fin n, sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x⟫_𝕜) =
        ∑ j : Fin n, ∫ x, ⟪sphericalDeriv k f x,
          -sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x⟫_𝕜 by
      simp_rw [← Finset.sum_neg_distrib, inner_sum]
      exact integral_finsetSum _ fun j _ ↦ hi_kjj j]
    have hiC_all : ∀ j : Fin n, Integrable (fun x ↦
        ⟪sphericalDeriv k f x,
          (x k / ‖x‖ ^ 2) • sphericalDeriv j (sphericalDeriv j f) x⟫_𝕜) := fun j ↦ by
      have hcC := contDiff_coord_div_norm_sq_smul k 1
        ((hlkj_c1 j j).of_le (by simp)) (hlkj_ts j j)
      simp only [one_mul] at hcC
      exact integrable_inner_compact_left (hlj_c2 k).continuous hcC.continuous (hlj_supp k)
    have hterm : ∀ j : Fin n,
        (∫ x, ⟪sphericalDeriv k f x,
          -sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x⟫_𝕜) =
          (∫ x, ⟪sphericalDeriv k (sphericalDeriv j f) x -
              (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
              (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
            sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) -
            ∫ x, ⟪sphericalDeriv k f x,
              (x k / ‖x‖ ^ 2) • sphericalDeriv j (sphericalDeriv j f) x⟫_𝕜 := by
      intro j
      have hcomm1 : ∀ x, -sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x =
          -sphericalDeriv j (sphericalDeriv k (sphericalDeriv j f)) x +
            (x j / ‖x‖ ^ 2) • sphericalDeriv k (sphericalDeriv j f) x -
            (x k / ‖x‖ ^ 2) • sphericalDeriv j (sphericalDeriv j f) x := fun x ↦ by
        have hc := sphericalDeriv_comm k j (hlj_c2 j) (hlj_ts j) x
        calc -sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x
          _ = -(sphericalDeriv k (sphericalDeriv j (sphericalDeriv j f)) x -
                sphericalDeriv j (sphericalDeriv k (sphericalDeriv j f)) x) -
                sphericalDeriv j (sphericalDeriv k (sphericalDeriv j f)) x := by abel
          _ = _ := by rw [hc]; abel
      simp_rw [hcomm1, inner_sub_right, inner_add_right, inner_neg_right]
      have hiA := integrable_neg_fn (integrable_inner_compact_left (hlj_c2 k).continuous
        (contDiff_sphericalDeriv j (m := 0) (by simpa using hlkj_c1 k j)
          (hlkj_ts k j)).continuous (hlj_supp k))
      have hiB : Integrable (fun x ↦
          ⟪sphericalDeriv k f x,
            (x j / ‖x‖ ^ 2) • sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) := by
        have hcB := contDiff_coord_div_norm_sq_smul j 1
          ((hlkj_c1 k j).of_le (by simp)) (hlkj_ts k j)
        simp only [one_mul] at hcB
        exact integrable_inner_compact_left (hlj_c2 k).continuous hcB.continuous (hlj_supp k)
      rw [integral_sub_fn (integrable_add_fn hiA hiB) (hiC_all j), integral_add_fn hiA hiB,
        integral_neg, integral_inner_sphericalDeriv_right j ((hlj_c2 k).of_le one_le_two)
          (hlkj_c1 k j) (Or.inl (hlj_supp k)) (hlj_ts k) (hlkj_ts k j)]
      have hiA' := integrable_neg_fn (integrable_inner_compact_right
        (u := fun x ↦ -sphericalDeriv j (sphericalDeriv k f) x +
          (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x)
        (((hlkj_c1 j k).continuous.neg).add
          (contDiff_coord_div_norm_sq_smul j ((n : ℝ) - 1)
            ((hlj_c2 k).of_le (by simp)) (hlj_ts k)).continuous)
        (hlkj_c1 k j).continuous (hlkj_supp k j))
      congr 1
      rw [← integral_neg, ← integral_add_fn hiA' hiB]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [inner_real_smul_comm (x j / ‖x‖ ^ 2), ← inner_neg_left, ← inner_add_left]
      congr 1
      have hc2 := sphericalDeriv_comm j k hf2 ht x
      have h3 : (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x =
          (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x +
            (x j / ‖x‖ ^ 2) • sphericalDeriv k f x +
            (x j / ‖x‖ ^ 2) • sphericalDeriv k f x := by
        rw [← add_smul, ← add_smul]; congr 1; ring
      rw [h3]
      linear_combination (norm := abel) hc2
    simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
    rw [← integral_finsetSum _ fun j _ ↦ hiC_all j]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← inner_sum, ← Finset.smul_sum, ← sphericalLaplacian_apply]
  simp_rw [hcomm_step] at hstep1; rw [Finset.sum_sub_distrib] at hstep1
  have hvanish_ds : ∑ k : Fin n,
      ∫ x, ⟪sphericalDeriv k f x, (x k / ‖x‖ ^ 2) • sphericalLaplacian f x⟫_𝕜 = 0 := by
    have hi_ds : ∀ k : Fin n, Integrable (fun x ↦
        ⟪sphericalDeriv k f x, (x k / ‖x‖ ^ 2) • sphericalLaplacian f x⟫_𝕜) := fun k ↦ by
      have hc := contDiff_coord_div_norm_sq_smul k 1 (hds_c1.of_le (by simp)) hds_ts
      simp only [one_mul] at hc
      exact integrable_inner_compact_left (hlj_c2 k).continuous hc.continuous (hlj_supp k)
    rw [← integral_finsetSum _ fun k _ ↦ hi_ds k]
    have hpt0 : ∀ x, ∑ k : Fin n,
        ⟪sphericalDeriv k f x, (x k / ‖x‖ ^ 2) • sphericalLaplacian f x⟫_𝕜 = 0 := fun x ↦ by
      simp_rw [show ∀ k : Fin n, (x k / ‖x‖ ^ 2) • sphericalLaplacian f x =
          (x k / ‖x‖) • (‖x‖⁻¹ • sphericalLaplacian f x) from fun _ ↦ by
        rw [smul_smul]; congr 1; rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
        inner_real_smul_comm]
      rw [← sum_inner, ← Finset.smul_sum, sum_div_norm_smul_sphericalDeriv_eq_zero,
        smul_zero, inner_zero_left]
    simp_rw [hpt0]; exact integral_zero _ _
  rw [hvanish_ds, sub_zero] at hstep1
  have hi_main : ∀ k j : Fin n, Integrable (fun x ↦
      ⟪sphericalDeriv k (sphericalDeriv j f) x -
          (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
          (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
        sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) := fun k j ↦ by
    have hc1 := contDiff_coord_div_norm_sq_smul j ((n : ℝ) - 3)
      ((hlj_c2 k).of_le (by simp)) (hlj_ts k)
    have hc2 := contDiff_coord_div_norm_sq_smul k 1
      ((hlj_c2 j).of_le (by simp)) (hlj_ts j)
    simp only [one_mul] at hc2
    exact integrable_inner_compact_right
      ((hlkj_c1 k j).continuous.sub hc1.continuous |>.sub hc2.continuous)
      (hlkj_c1 k j).continuous (hlkj_supp k j)
  have hsum_int : ∑ k : Fin n, ∑ j : Fin n, ∫ x,
      ⟪sphericalDeriv k (sphericalDeriv j f) x -
          (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
          (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
        sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜 =
      ∫ x, ∑ k : Fin n, ∑ j : Fin n,
        ⟪sphericalDeriv k (sphericalDeriv j f) x -
            (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
            (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
          sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜 := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_sum_fn _ fun j _ ↦ hi_main k j]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_finsetSum _ fun j _ ↦ hi_main k j).symm
  rw [hsum_int] at hstep1
  have hre_comm := RCLike.reCLM.integral_comp_comm
    (integrable_sum_fn Finset.univ fun k _ ↦ integrable_sum_fn Finset.univ fun j _ ↦ hi_main k j)
  dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre_comm
  rw [← hre_comm] at hstep1
  have hpt_bochner : ∀ x : EuclideanSpace ℝ (Fin n),
      RCLike.re (∑ k : Fin n, ∑ j : Fin n,
        ⟪sphericalDeriv k (sphericalDeriv j f) x -
            (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x -
            (x k / ‖x‖ ^ 2) • sphericalDeriv j f x,
          sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) =
        (∑ k : Fin n, ∑ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) +
          ((n : ℝ) - 3) * ∑ k : Fin n, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2 := by
    intro x
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, map_sub]
    have hA : RCLike.re (∑ k : Fin n, ∑ j : Fin n,
        ⟪sphericalDeriv k (sphericalDeriv j f) x, sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) =
        ∑ k : Fin n, ∑ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2 := by
      simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum,
        RCLike.ofReal_re]
    have hC : ∑ k : Fin n, ∑ j : Fin n,
        ⟪(x k / ‖x‖ ^ 2) • sphericalDeriv j f x, sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜 =
        0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [show ∀ k : Fin n, (x k / ‖x‖ ^ 2) • sphericalDeriv j f x =
          (x k / ‖x‖) • (‖x‖⁻¹ • sphericalDeriv j f x) from fun _ ↦ by
        rw [smul_smul]; congr 1; rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
        ← inner_real_smul_comm]
      rw [← inner_sum, ← Finset.smul_sum, sum_div_norm_smul_sphericalDeriv_eq_zero,
        smul_zero, inner_zero_right]
    have hB : RCLike.re (∑ k : Fin n, ∑ j : Fin n,
        ⟪(((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x,
          sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) =
        -(((n : ℝ) - 3) * ∑ k : Fin n, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2) := by
      rcases eq_or_ne x 0 with rfl | hx
      · have hlk0 : ∀ k : Fin n, sphericalDeriv k f 0 = 0 := fun k ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hlj_ts k hm rfl
        simp_rw [hlk0, smul_zero, inner_zero_left, norm_zero, zero_pow two_ne_zero,
          Finset.sum_const_zero, map_zero, mul_zero, neg_zero]
      · rw [re_sum_finset]
        have hrow : ∀ k : Fin n, RCLike.re (∑ j : Fin n,
            ⟪(((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x,
              sphericalDeriv k (sphericalDeriv j f) x⟫_𝕜) =
            -((n : ℝ) - 3) * ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2 := fun k ↦ by
          have hsmul : ∀ j : Fin n, (((n : ℝ) - 3) * x j / ‖x‖ ^ 2) • sphericalDeriv k f x =
              (x j / ‖x‖ ^ 2) • (((n : ℝ) - 3) • sphericalDeriv k f x) := fun _ ↦ by
            rw [smul_smul]; congr 1; ring
          simp_rw [hsmul, ← inner_real_smul_comm]
          rw [← inner_sum, ← Finset.smul_sum,
            sum_coord_div_norm_sq_sphericalDeriv_two_eq k hf2.contDiffAt hx, smul_neg,
            inner_neg_right, map_neg, inner_real_smul_comm, re_inner_real_smul_left,
            inner_real_smul_comm, re_inner_real_smul_left, inner_self_eq_norm_sq_to_K,
            ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow, inv_pow]
          ring
        simp_rw [hrow, ← Finset.mul_sum]; ring
    rw [hC, map_zero, sub_zero, hA, hB, sub_neg_eq_add]
  simp_rw [hpt_bochner] at hstep1
  have hi_sq2 : ∀ k j : Fin n,
      Integrable (fun x ↦ ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) := fun k j ↦
    integrable_norm_sq_of_compact (hlkj_c1 k j).continuous (hlkj_supp k j)
  have hi_sq1 : ∀ k : Fin n,
      Integrable (fun x ↦ ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2) := fun k ↦ by
    simpa only [pow_one] using integrable_norm_sq_of_compact
      (contDiff_inv_norm_pow_smul 1 (hlj_c2 k) (hlj_ts k)).continuous
      (hasCompactSupport_inv_norm_pow_smul 1 (hlj_supp k))
  rw [hstep1, integral_add_fn
    (integrable_sum_fn _ fun k _ ↦ integrable_sum_fn _ fun j _ ↦ hi_sq2 k j)
    ((integrable_sum_fn _ fun k _ ↦ hi_sq1 k).const_mul ((n : ℝ) - 3)),
    integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_sum_fn _ fun j _ ↦ hi_sq2 k j,
    integral_finsetSum _ fun k _ ↦ hi_sq1 k]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ hi_sq2 k j

/-- Spherical Bochner spectral-gap inequality on $\mathbb{R}^n \setminus \{0\}$ ($n \ge 3$): for
every $C^3$ compactly supported map $f : \mathbb{R}^n \to \mathbb{K}$ with closed support in
$\mathbb{R}^n \setminus \{0\}$,
$(n - 1) \sum_{j=1}^n \int_{\mathbb{R}^n} \|\|x\|^{-1} (L_j f)(x)\|^2\,\mathrm{d}x \le
\int_{\mathbb{R}^n} \|\Delta_s f(x)\|^2\,\mathrm{d}x$. -/
theorem spherical_bochner_spectral_gap {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    ((n : ℝ) - 1) * (∑ j : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2) ≤
      ∫ x, ‖sphericalLaplacian f x‖ ^ 2 := by
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hlj_c2 : ∀ j : Fin n, ContDiff ℝ 2 (sphericalDeriv j f) := fun j ↦
    contDiff_sphericalDeriv j hf21 ht
  have hlj_ts : ∀ j : Fin n, tsupport (sphericalDeriv j f) ⊆ {0}ᶜ := fun j ↦
    (tsupport_sphericalDeriv_subset j f).trans ht
  have hi_ds := integrable_norm_sq_of_compact
    (contDiff_sphericalLaplacian (m := 0) (by simpa using hf2) ht).continuous
    (hasCompactSupport_sphericalLaplacian hsupp)
  have hi_sq2 : ∀ k j : Fin n,
      Integrable (fun x ↦ ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) := fun k j ↦
    integrable_norm_sq_of_compact
      (contDiff_sphericalDeriv k (m := 1) (by convert hlj_c2 j using 1; norm_num)
        (hlj_ts j)).continuous
      (hasCompactSupport_sphericalDeriv k (hasCompactSupport_sphericalDeriv j hsupp))
  have hi_sq1 : ∀ k : Fin n,
      Integrable (fun x ↦ ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2) := fun k ↦ by
    simpa only [pow_one] using integrable_norm_sq_of_compact
      (contDiff_inv_norm_pow_smul 1 (hlj_c2 k) (hlj_ts k)).continuous
      (hasCompactSupport_inv_norm_pow_smul 1 (hasCompactSupport_sphericalDeriv k hsupp))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ‖sphericalLaplacian f x‖ ^ 2 ≤ ((n : ℝ) - 1) *
      ((∑ k : Fin n, ∑ j : Fin n, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2) -
        ∑ k : Fin n, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2) := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · have hds0 : sphericalLaplacian f 0 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ ht (tsupport_sphericalLaplacian_subset f hm) rfl
      have hlkj0 : ∀ k j : Fin n, sphericalDeriv k (sphericalDeriv j f) 0 = 0 := fun k j ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          ht ((tsupport_sphericalDeriv_subset k _).trans
            (tsupport_sphericalDeriv_subset j f) hm) rfl
      rw [hds0]; simp_rw [hlkj0]; simp
    · rw [← sum_norm_sphericalHessian_sq hf2.contDiffAt hx]
      exact norm_sphericalLaplacian_sq_le_mul_sum_sphericalHessian (by omega) hf2.contDiffAt hx
  have hi_s2 := integrable_sum_fn Finset.univ fun k _ ↦
    integrable_sum_fn Finset.univ fun j _ ↦ hi_sq2 k j
  have hi_s1 := integrable_sum_fn Finset.univ fun k _ ↦ hi_sq1 k
  have hint_le := integral_mono hi_ds ((integrable_sub_fn hi_s2 hi_s1).const_mul ((n : ℝ) - 1)) hpt
  rw [integral_const_mul, integral_sub_fn hi_s2 hi_s1,
    integral_finsetSum _ fun k _ ↦ integrable_sum_fn _ fun j _ ↦ hi_sq2 k j,
    integral_finsetSum _ fun k _ ↦ hi_sq1 k,
    Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ hi_sq2 k j] at hint_le
  have hboch := integral_norm_sphericalLaplacian_sq_bochner hf hsupp ht
  set S₂ := ∑ k : Fin n, ∑ j : Fin n, ∫ x, ‖sphericalDeriv k (sphericalDeriv j f) x‖ ^ 2
  set S₁ := ∑ k : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv k f x‖ ^ 2
  set D := ∫ x, ‖sphericalLaplacian f x‖ ^ 2
  have hcomb : ((n : ℝ) - 2) * (((n : ℝ) - 1) * S₁) ≤ ((n : ℝ) - 2) * D := by
    have hS₂ : S₂ = D - ((n : ℝ) - 3) * S₁ := by linarith [hboch]
    rw [hS₂] at hint_le; nlinarith
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- Test-function specialization of `spherical_bochner_spectral_gap` on
`𝓓(puncturedSpace n, 𝕜)` for $n \ge 3$. -/
theorem spherical_bochner_spectral_gap_testFunction {n : ℕ} (hn : 3 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ((n : ℝ) - 1) *
        (∑ j : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) ≤
      ∫ x, ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  spherical_bochner_spectral_gap hn (f.contDiff.of_le (by simp)) f.hasCompactSupport
    (by simpa only [coe_puncturedSpace] using f.tsupport_subset)

end SphericalBochner

/-! ### Three-dimensional Bez--Machihara--Ozawa bounds and Rellich inequality -/

section DimensionThreeInequalities

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma integral_norm_laplacian_sq_decomp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖Δ f x‖ ^ 2 =
      (∫ x, ‖radialLaplacian f x‖ ^ 2) + (∫ x, ‖sphericalLaplacian f x‖ ^ 2) +
        2 * RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) := by
  have hdr_c0 := (contDiff_radialLaplacian (m := 0) (by simpa using hf) ht).continuous
  have hds_c0 := (contDiff_sphericalLaplacian (m := 0) (by simpa using hf) ht).continuous
  have hdr_supp := hasCompactSupport_radialLaplacian hsupp
  have hi_dr := integrable_norm_sq_of_compact hdr_c0 hdr_supp
  have hi_ds := integrable_norm_sq_of_compact hds_c0 (hasCompactSupport_sphericalLaplacian hsupp)
  have hi_in := integrable_inner_compact_left hdr_c0 hds_c0 hdr_supp
  have hi_re : Integrable (fun x ↦ RCLike.re ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) :=
    RCLike.reCLM.integrable_comp hi_in
  have hre := RCLike.reCLM.integral_comp_comm hi_in
  dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre
  have hpt : ∀ x, ‖Δ f x‖ ^ 2 =
      ‖radialLaplacian f x‖ ^ 2 + ‖sphericalLaplacian f x‖ ^ 2 +
        2 * RCLike.re ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜 := fun x ↦ by
    rw [congrFun (laplacian_eq_radialLaplacian_add_sphericalLaplacian hf ht) x, Pi.add_apply,
      norm_add_sq (𝕜 := 𝕜)]; ring
  simp_rw [hpt]
  rw [integral_add_fn (integrable_add_fn hi_dr hi_ds) (hi_re.const_mul 2),
    integral_add_fn hi_dr hi_ds, integral_const_mul, hre]

private lemma integrable_toSphere_weightedHalfLineNorm_sq {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin n) → 𝕜} (hG : Continuous G) (hsupp : HasCompactSupport G) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h⟩⟩
  obtain ⟨hprod_int, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun x ↦ ‖G x‖ ^ 2) (integrable_norm_sq_of_compact hG hsupp)
  refine hprod_int.integral_prod_left.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ ‖G (r • (u : EuclideanSpace ℝ (Fin n)))‖ ^ 2),
    MeasureTheory.weightedHalfLineNorm_sq]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [rayProfile_of_pos G _ hr, finrank_euclideanSpace_fin, ← Real.rpow_natCast,
    Nat.cast_sub hn, Nat.cast_one, smul_eq_mul, mul_comm]

private lemma re_cross_pairing_ge_neg_three_fourths_fin_three
    {f : EuclideanSpace ℝ (Fin 3) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    -(3 / 4 : ℝ) * (∑ j : Fin 3, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2) ≤
      RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) := by
  have hn1 : 1 ≤ 3 := by decide
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h⟩⟩
  rw [re_integral_inner_radialLaplacian_sphericalLaplacian_eq hn1 hf hsupp ht]
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hterm : ∀ j : Fin 3,
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        RCLike.re (MeasureTheory.weightedHalfLineInner (((3 : ℕ) : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian (((3 : ℕ) : ℝ) - 1)
            (rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x) (u : EuclideanSpace ℝ (Fin 3))))
          (fun r ↦ (r ^ 2)⁻¹ •
            rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x) (u : EuclideanSpace ℝ (Fin 3)) r))
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤
      (3 / 4 : ℝ) * ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2 := fun j ↦ by
    set G : EuclideanSpace ℝ (Fin 3) → 𝕜 := fun x ↦ ‖x‖ • sphericalDeriv j f x
    set H : EuclideanSpace ℝ (Fin 3) → 𝕜 := fun x ↦ ‖x‖⁻¹ • sphericalDeriv j f x
    have hlj_c2 := contDiff_sphericalDeriv j hf21 ht
    have hlj_supp := hasCompactSupport_sphericalDeriv j hsupp
    have hlj_ts : tsupport (sphericalDeriv j f) ⊆ {0}ᶜ :=
      (tsupport_sphericalDeriv_subset j f).trans ht
    have hG_eq : G = fun x ↦ (‖x‖ ^ (1 : ℝ)) • sphericalDeriv j f x := by ext x; simp [G]
    have hG_c2 : ContDiff ℝ 2 G := hG_eq ▸ contDiff_norm_rpow_smul 1 hlj_c2 hlj_ts
    have hG_supp : HasCompactSupport G := hG_eq ▸ hasCompactSupport_norm_rpow_smul 1 hlj_supp
    have hG_ts : tsupport G ⊆ {0}ᶜ :=
      hG_eq ▸ (tsupport_norm_rpow_smul_subset 1 _).trans hlj_ts
    have hH_c0 : Continuous H := by
      simpa only [H, pow_one] using (contDiff_inv_norm_pow_smul 1 hlj_c2 hlj_ts).continuous
    have hH_supp : HasCompactSupport H := by
      simpa only [H, pow_one] using hasCompactSupport_inv_norm_pow_smul 1 hlj_supp
    let K : EuclideanSpace ℝ (Fin 3) → 𝕜 := fun x ↦ ⟪radialLaplacian G x, (‖x‖ ^ 2)⁻¹ • G x⟫_𝕜
    have hK_int : Integrable K :=
      integrable_inner_compact_left
        (contDiff_radialLaplacian (m := 0) (by simpa using hG_c2) hG_ts).continuous
        (contDiff_inv_norm_pow_smul 2 hG_c2 hG_ts).continuous
        (hasCompactSupport_radialLaplacian hG_supp)
    obtain ⟨hprod_int, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere K hK_int
    have hS_int : Integrable
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          RCLike.re (MeasureTheory.weightedHalfLineInner (((3 : ℕ) : ℝ) - 1)
            (MeasureTheory.weightedRadialLaplacian (((3 : ℕ) : ℝ) - 1)
              (rayProfile G (u : EuclideanSpace ℝ (Fin 3))))
            (fun r ↦ (r ^ 2)⁻¹ • rayProfile G (u : EuclideanSpace ℝ (Fin 3)) r)))
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
      refine RCLike.reCLM.integrable_comp (hprod_int.integral_prod_left.congr <| ae_of_all _
        fun u ↦ ?_)
      dsimp only
      rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ K (r • (u : EuclideanSpace ℝ (Fin 3)))),
        MeasureTheory.weightedHalfLineInner_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      rw [finrank_euclideanSpace_fin]
      dsimp only [K]
      rw [radialLaplacian_smul_sphere hG_c2 u hr0, rayProfile_of_pos G _ hr0,
        norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le,
        RCLike.inner_apply, mul_comm, show (3 - 1 : ℕ) = 2 by rfl,
        show (((3 : ℕ) : ℝ) - 1) = (2 : ℝ) by norm_num, Real.rpow_two]
    have hW_int := (integrable_toSphere_weightedHalfLineNorm_sq hn1 hH_c0 hH_supp).const_mul
      (3 / 4 : ℝ)
    have hpt_u : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        RCLike.re (MeasureTheory.weightedHalfLineInner (((3 : ℕ) : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian (((3 : ℕ) : ℝ) - 1)
            (rayProfile G (u : EuclideanSpace ℝ (Fin 3))))
          (fun r ↦ (r ^ 2)⁻¹ • rayProfile G (u : EuclideanSpace ℝ (Fin 3)) r)) ≤
        (3 / 4 : ℝ) * MeasureTheory.weightedHalfLineNorm (((3 : ℕ) : ℝ) - 1)
          (rayProfile H (u : EuclideanSpace ℝ (Fin 3))) ^ 2 := fun u ↦ by
      rw [re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst 3
        (contDiff_rayProfile hG_c2 hG_ts u) (hasCompactSupport_rayProfile hG_supp u)
        (tsupport_rayProfile_subset_Ioi hG_ts u)]
      have hrc : MeasureTheory.rellichConst (3 : ℕ) = -3 / 4 := by
        rw [MeasureTheory.rellichConst_def]; norm_num
      have hnorm_eq : MeasureTheory.weightedHalfLineNorm (((3 : ℕ) : ℝ) - 5)
          (rayProfile G (u : EuclideanSpace ℝ (Fin 3))) ^ 2 =
          MeasureTheory.weightedHalfLineNorm (((3 : ℕ) : ℝ) - 1)
            (rayProfile H (u : EuclideanSpace ℝ (Fin 3))) ^ 2 := by
        rw [MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hr
        rw [rayProfile_of_pos G _ hr0, rayProfile_of_pos H _ hr0]
        dsimp only [G, H]
        rw [norm_smul, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
          Real.norm_of_nonneg hr0.le, mul_pow, mul_pow, inv_pow,
          show (((3 : ℕ) : ℝ) - 5) = -2 by norm_num,
          show (((3 : ℕ) : ℝ) - 1) = 2 by norm_num, Real.rpow_neg hr0.le, Real.rpow_two]
        field_simp [hr0.ne']
      rw [hrc, hnorm_eq]
      linarith [sq_nonneg (MeasureTheory.weightedHalfLineNorm (((3 : ℕ) : ℝ) - 3)
        (fun r ↦ deriv (rayProfile G (u : EuclideanSpace ℝ (Fin 3))) r +
          ((((3 : ℕ) : ℝ) - 4) / (2 * r)) • rayProfile G (u : EuclideanSpace ℝ (Fin 3)) r))]
    have hle := integral_mono hS_int hW_int hpt_u
    rwa [integral_const_mul,
      ← integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm hn1 hH_c0 hH_supp] at hle
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [← Finset.mul_sum] at hsum; linarith

private lemma norm_radialLaplacian_sq_ge_nine_sixteenths_fin_three
    {f : EuclideanSpace ℝ (Fin 3) → 𝕜} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    (9 / 16 : ℝ) * (∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2) ≤ ∫ x, ‖radialLaplacian f x‖ ^ 2 := by
  have hn1 : 1 ≤ 3 := by decide
  rw [integral_norm_inv_norm_sq_smul_sq_eq hn1 (hf.of_le (by simp)) hsupp ht,
    integral_norm_radialLaplacian_sq_eq hn1 hf hsupp ht, ← integral_const_mul]
  refine integral_mono
    ((integrable_toSphere_weightedHalfLineNorm_sq hn1
      (contDiff_inv_norm_pow_smul 2 hf ht).continuous
      (hasCompactSupport_inv_norm_pow_smul 2 hsupp) |>.const_mul (9 / 16 : ℝ)).congr
      (ae_of_all _ fun u ↦ by
        dsimp only; congr 2
        exact MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ by
          have hr0 : 0 < r := hr
          rw [rayProfile_of_pos _ _ hr0, rayProfile_of_pos f _ hr0, norm_smul,
            norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]))
    ((integrable_toSphere_weightedHalfLineNorm_sq hn1
      (contDiff_radialLaplacian (m := 0) (by simpa using hf) ht).continuous
      (hasCompactSupport_radialLaplacian hsupp)).congr (ae_of_all _ fun u ↦ by
        dsimp only; congr 1
        exact MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ by
          rw [rayProfile_of_pos _ _ hr, radialLaplacian_smul_sphere hf u hr]))
    fun u ↦ ?_
  dsimp only
  have hrel := MeasureTheory.weighted_rellich_inequality_halfLine (((3 : ℕ) : ℝ) - 1)
    (((3 : ℕ) : ℝ) - 1) (contDiff_rayProfile hf ht u) (hasCompactSupport_rayProfile hsupp u)
    (tsupport_rayProfile_subset_Ioi ht u)
  rwa [show MeasureTheory.weightedRellichConst (((3 : ℕ) : ℝ) - 1) (((3 : ℕ) : ℝ) - 1) ^ 2 =
    9 / 16 by rw [MeasureTheory.weightedRellichConst_def]; norm_num] at hrel

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := by
  set U := √(∫ x, u x ^ 2 ∂μ)
  set V := √(∫ x, v x ^ 2 ∂μ)
  have hU_nonneg : 0 ≤ U := Real.sqrt_nonneg _
  have hV_nonneg : 0 ≤ V := Real.sqrt_nonneg _
  have hU_sq : U ^ 2 = ∫ x, u x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hV_sq : V ^ 2 = ∫ x, v x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have heps : ∀ ε : ℝ, 0 < ε → ∫ x, u x * v x ∂μ ≤ (U + ε) * (V + ε) := fun ε hε ↦ by
    set a := U + ε; set b := V + ε
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have hab : 0 < 2 * a * b := by positivity
    have hle := integral_mono (huv.const_mul (2 * a * b))
      (integrable_add_fn (hu2.const_mul (b ^ 2)) (hv2.const_mul (a ^ 2)))
      fun x ↦ by nlinarith [sq_nonneg (b * u x - a * v x)]
    rw [integral_const_mul, integral_add_fn (hu2.const_mul (b ^ 2)) (hv2.const_mul (a ^ 2)),
      integral_const_mul, integral_const_mul, ← hU_sq, ← hV_sq] at hle
    have h1 : b ^ 2 * U ^ 2 ≤ b ^ 2 * a ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg b)
    have h2 : a ^ 2 * V ^ 2 ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    exact le_of_mul_le_mul_left
      (by linarith [show b ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 = 2 * a * b * (a * b) by ring]) hab
  by_contra hlt; push Not at hlt
  set δ := (∫ x, u x * v x ∂μ) - U * V
  have hδ : 0 < δ := sub_pos.mpr hlt
  let ε := min 1 (δ / (2 * (U + V + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (2 * (U + V + 1))))
    (by positivity : (0 : ℝ) ≤ 2 * (U + V + 1))
  rw [div_mul_cancel₀ _ (by positivity)] at hmul
  have hbd := heps ε hε_pos
  nlinarith

/-- First three-dimensional Bez--Machihara--Ozawa inequality on $\mathbb{R}^3 \setminus \{0\}$:
for every $C^3$ compactly supported map $f : \mathbb{R}^3 \to \mathbb{K}$ with closed support in
$\mathbb{R}^3 \setminus \{0\}$,
$\int_{\mathbb{R}^3} \|\Delta_r f(x)\|^2\,\mathrm{d}x \le
\int_{\mathbb{R}^3} \|\Delta f(x)\|^2\,\mathrm{d}x$. -/
theorem norm_radialLaplacian_sq_le_laplacian_sq_fin_three
    {f : EuclideanSpace ℝ (Fin 3) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖radialLaplacian f x‖ ^ 2 ≤ ∫ x, ‖Δ f x‖ ^ 2 := by
  have hdecomp := integral_norm_laplacian_sq_decomp (hf.of_le (by norm_num)) hsupp ht
  have hcross := re_cross_pairing_ge_neg_three_fourths_fin_three hf hsupp ht
  have hgap := spherical_bochner_spectral_gap (by decide : 3 ≤ 3) hf hsupp ht
  have hds_nonneg : 0 ≤ ∫ x, ‖sphericalLaplacian f x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at hgap
  linarith

/-- Second three-dimensional Bez--Machihara--Ozawa inequality on $\mathbb{R}^3 \setminus \{0\}$:
for every $C^3$ compactly supported map $f : \mathbb{R}^3 \to \mathbb{K}$ with closed support in
$\mathbb{R}^3 \setminus \{0\}$,
$\left(\frac{5}{8}\right)^2 \int_{\mathbb{R}^3} \|\Delta_s f(x)\|^2\,\mathrm{d}x \le
\int_{\mathbb{R}^3} \|\Delta f(x)\|^2\,\mathrm{d}x$. -/
theorem five_eighths_sq_mul_norm_sphericalLaplacian_sq_le_laplacian_sq_fin_three
    {f : EuclideanSpace ℝ (Fin 3) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    (5 / 8 : ℝ) ^ 2 * (∫ x, ‖sphericalLaplacian f x‖ ^ 2) ≤ ∫ x, ‖Δ f x‖ ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdecomp := integral_norm_laplacian_sq_decomp hf2 hsupp ht
  have hcross := re_cross_pairing_ge_neg_three_fourths_fin_three hf hsupp ht
  have hrad := norm_radialLaplacian_sq_ge_nine_sixteenths_fin_three hf2 hsupp ht
  have hgap := spherical_bochner_spectral_gap (by decide : 3 ≤ 3) hf hsupp ht
  rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at hgap
  set A := √(∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2)
  set B := √(∫ x, ‖sphericalLaplacian f x‖ ^ 2)
  set G_sq := ∑ j : Fin 3, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2
  have hA_sq : A ^ 2 = ∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ x, ‖sphericalLaplacian f x‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hG_le_AB : G_sq ≤ A * B := by
    let v : EuclideanSpace ℝ (Fin 3) → 𝕜 := fun x ↦ (‖x‖ ^ 2)⁻¹ • f x
    have hv_c1 : ContDiff ℝ 1 v := contDiff_inv_norm_pow_smul 2 hf1 ht
    have hv_supp : HasCompactSupport v := hasCompactSupport_inv_norm_pow_smul 2 hsupp
    have hv_ts : tsupport v ⊆ {0}ᶜ := (tsupport_inv_norm_pow_smul_subset 2 f).trans ht
    have hds_c0 := (contDiff_sphericalLaplacian (m := 0) (by simpa using hf2) ht).continuous
    have hds_supp := hasCompactSupport_sphericalLaplacian hsupp
    have hibp := integral_inner_neg_sphericalLaplacian_left hf2 hv_c1 hsupp ht hv_ts
    have hG_eq : G_sq = RCLike.re (∫ x, ⟪-sphericalLaplacian f x, v x⟫_𝕜) := by
      rw [hibp, re_sum_finset]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlj_c1 : ContDiff ℝ 1 (sphericalDeriv j f) :=
        contDiff_sphericalDeriv j (by convert hf2 using 1; norm_num) ht
      have hint_j := integrable_inner_compact_left hlj_c1.continuous
        (contDiff_sphericalDeriv j (m := 0) (by simpa using hv_c1) hv_ts).continuous
        (hasCompactSupport_sphericalDeriv j hsupp)
      have hre_j := RCLike.reCLM.integral_comp_comm hint_j
      dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre_j
      rw [← hre_j]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rcases eq_or_ne x 0 with rfl | hx
      · have h0 : sphericalDeriv j f 0 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            ht (tsupport_sphericalDeriv_subset j f hm) rfl
        rw [h0]; simp
      · dsimp only [v]
        rw [sphericalDeriv_inv_norm_pow_smul j 2 hx (hf1.differentiable one_ne_zero x),
          inner_real_smul_comm, re_inner_real_smul_left, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow, inv_pow]
    have hint_in := integrable_inner_compact_left (u := fun x ↦ -sphericalLaplacian f x)
      hds_c0.neg hv_c1.continuous hds_supp.neg
    have hre_in := RCLike.reCLM.integral_comp_comm hint_in
    dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre_in
    have hi_prod : Integrable (fun x ↦ ‖v x‖ * ‖sphericalLaplacian f x‖) :=
      (hv_c1.continuous.norm.mul hds_c0.norm).integrable_of_hasCompactSupport
        (hv_supp.mono fun _ hx h0 ↦ hx (by dsimp only [Pi.mul_apply]; rw [h0, norm_zero, zero_mul]))
    have hle1 : RCLike.re (∫ x, ⟪-sphericalLaplacian f x, v x⟫_𝕜) ≤
        ∫ x, ‖v x‖ * ‖sphericalLaplacian f x‖ := by
      rw [← hre_in]
      refine integral_mono (RCLike.reCLM.integrable_comp hint_in) hi_prod fun x ↦ ?_
      dsimp only [Function.comp_def, RCLike.reCLM_apply]
      exact (RCLike.re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans_eq (by rw [norm_neg, mul_comm]))
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (integrable_norm_sq_of_compact hv_c1.continuous hv_supp)
      (integrable_norm_sq_of_compact hds_c0 hds_supp) hi_prod
    linarith
  rw [← hA_sq] at hrad
  rw [← hB_sq] at hdecomp hgap ⊢
  nlinarith [sq_nonneg ((3 / 4 : ℝ) * A - (3 / 8 : ℝ) * B)]

/-- Bundled test-function specialization of both three-dimensional Bez--Machihara--Ozawa
inequalities on `𝓓(puncturedSpace 3, 𝕜)`. -/
theorem bezMachiharaOzawa_fin_three_testFunction (f : 𝓓(puncturedSpace 3, 𝕜)) :
    (∫ x, ‖radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2 ≤
      ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2) ∧
    ((5 / 8 : ℝ) ^ 2 * (∫ x, ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2) ≤
      ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2) :=
  ⟨norm_radialLaplacian_sq_le_laplacian_sq_fin_three (f.contDiff.of_le (by simp))
      f.hasCompactSupport (by simpa only [coe_puncturedSpace] using f.tsupport_subset),
   five_eighths_sq_mul_norm_sphericalLaplacian_sq_le_laplacian_sq_fin_three
      (f.contDiff.of_le (by simp)) f.hasCompactSupport
      (by simpa only [coe_puncturedSpace] using f.tsupport_subset)⟩

private lemma ofReal_integral_norm_sq_eq_eLpNorm_sq {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → 𝕜} (hG : Continuous G) (hsupp : HasCompactSupport G) :
    ENNReal.ofReal (∫ x, ‖G x‖ ^ 2) =
      eLpNorm G 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have hint := integrable_norm_sq_of_compact hG hsupp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hG.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, sq, sq, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- `eLpNorm` formulation of the three-dimensional Bez--Machihara--Ozawa inequalities on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem bezMachiharaOzawa_fin_three_eLpNorm
    {f : EuclideanSpace ℝ (Fin 3) → 𝕜} (hf : ContDiff ℝ 3 f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ {0}ᶜ) :
    eLpNorm (radialLaplacian f) 2
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))) ^ 2 ≤
      eLpNorm (Δ f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))) ^ 2 ∧
    ENNReal.ofReal ((5 / 8 : ℝ) ^ 2) *
        eLpNorm (sphericalLaplacian f) 2
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))) ^ 2 ≤
      eLpNorm (Δ f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))) ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdr := ofReal_integral_norm_sq_eq_eLpNorm_sq
    (contDiff_radialLaplacian (m := 0) (by simpa using hf2) ht).continuous
    (hasCompactSupport_radialLaplacian hsupp)
  have hds := ofReal_integral_norm_sq_eq_eLpNorm_sq
    (contDiff_sphericalLaplacian (m := 0) (by simpa using hf2) ht).continuous
    (hasCompactSupport_sphericalLaplacian hsupp)
  have hlap := ofReal_integral_norm_sq_eq_eLpNorm_sq hf2.continuous_laplacian hsupp.laplacian
  refine ⟨?_, ?_⟩
  · rw [← hdr, ← hlap]
    exact ENNReal.ofReal_le_ofReal
      (norm_radialLaplacian_sq_le_laplacian_sq_fin_three hf hsupp ht)
  · rw [← hds, ← hlap, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (five_eighths_sq_mul_norm_sphericalLaplacian_sq_le_laplacian_sq_fin_three hf hsupp ht)

/-- Three-dimensional Rellich inequality on bundled smooth compactly supported test functions in
$\mathbb{R}^3 \setminus \{0\}$ with sharp constant $\mathbf{R}_3^2 = \frac{9}{16}$. -/
theorem rellich_inequality_fin_three_testFunction (f : 𝓓(puncturedSpace 3, 𝕜)) :
    (9 / 16 : ℝ) * (∫ x, ‖(‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2) ≤
      ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin 3) → 𝕜) x‖ ^ 2 := by
  have ht : tsupport (f : EuclideanSpace ℝ (Fin 3) → 𝕜) ⊆ {0}ᶜ := by
    simpa only [coe_puncturedSpace] using f.tsupport_subset
  exact (norm_radialLaplacian_sq_ge_nine_sixteenths_fin_three
    (f.contDiff.of_le (by simp)) f.hasCompactSupport ht).trans
    (bezMachiharaOzawa_fin_three_testFunction f).1

end DimensionThreeInequalities

/-! ### Dimensional sharpness of $n \ge 4$: three-dimensional counterexamples -/

section DimensionThreeSharpness

private lemma weightedRadialLaplacian_const_mul (β a : ℝ) (h : ℝ → ℝ) (r : ℝ) :
    MeasureTheory.weightedRadialLaplacian β (fun s ↦ a * h s) r =
      a * MeasureTheory.weightedRadialLaplacian β h r := by
  have hd2 : iteratedDeriv 2 (fun s ↦ a * h s) r = a * iteratedDeriv 2 h r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ a * h s) = fun s ↦ a * deriv h s from
        funext fun _ ↦ deriv_const_mul_field a,
      deriv_const_mul_field a]
  rw [MeasureTheory.weightedRadialLaplacian_apply, MeasureTheory.weightedRadialLaplacian_apply,
    hd2, deriv_const_mul_field a, smul_eq_mul, smul_eq_mul]
  ring

private lemma re_weightedHalfLineInner_const_mul (β a : ℝ) (u₁ u₂ : ℝ → ℝ) :
    RCLike.re (MeasureTheory.weightedHalfLineInner β (fun r ↦ a * u₁ r) (fun r ↦ a * u₂ r)) =
      a ^ 2 * RCLike.re (MeasureTheory.weightedHalfLineInner β u₁ u₂) := by
  simp only [RCLike.re_to_real, MeasureTheory.weightedHalfLineInner_def, conj_trivial]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Sharpness of the dimension threshold $n \ge 4$ for radial-spherical angle positivity: on
$\mathbb{R}^3 \setminus \{0\}$, there exists a smooth compactly supported real test function $f$
for which $\langle \Delta_r f, \Delta_s f\rangle_{L^2(\mathbb{R}^3)} < 0$ and consequently
$\|\Delta f\|_{L^2(\mathbb{R}^3)}^2 <
\|\Delta_r f\|_{L^2(\mathbb{R}^3)}^2 + \|\Delta_s f\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem exists_testFunction_fin_three_re_inner_lt_zero :
    ∃ f : 𝓓(puncturedSpace 3, ℝ),
      (∫ x : EuclideanSpace ℝ (Fin 3),
        ⟪radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) < 0 ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), ‖Δ (f : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) <
        (∫ x : EuclideanSpace ℝ (Fin 3),
            ‖radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) +
          ∫ x : EuclideanSpace ℝ (Fin 3),
            ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 := by
  obtain ⟨g, hg_pos⟩ := exists_testFunction_fin_three_halfLine_pairing_pos
  obtain ⟨a, _, ha_pos, _, hg_out⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi
      g.hasCompactSupport g.tsupport_subset
  let ψ : ℝ → ℝ := fun r ↦ if 0 < r then (g : ℝ → ℝ) r / r else 0
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.mpr fun r ↦ ?_
    rcases lt_or_ge r a with hlt | hge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      dsimp only [ψ]; split_ifs with hs0
      · have hgs : (g : ℝ → ℝ) s = 0 := (hg_out s fun hm ↦ not_lt.mpr hm.1.le hs).eq_of_nhds
        rw [hgs, zero_div]
      · rfl
    · have hr0 : 0 < r := lt_of_lt_of_le ha_pos hge
      refine (g.contDiff.contDiffAt.div contDiffAt_id hr0.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      have hs0 : 0 < s := hs; dsimp only [ψ]; split_ifs; rfl
  have hψ_supp_sub : Function.support ψ ⊆ Function.support (g : ℝ → ℝ) := fun r hr ↦ by
    rw [Function.mem_support] at hr ⊢
    intro hg0; apply hr; dsimp only [ψ]; split_ifs <;> simp [hg0]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact g.hasCompactSupport
      (hψ_supp_sub.trans (subset_tsupport _))
  have hψ_ts : tsupport ψ ⊆ Set.Ioi (0 : ℝ) :=
    (closure_minimal (hψ_supp_sub.trans (subset_tsupport _)) (isClosed_tsupport _)).trans
      g.tsupport_subset
  let f₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ψ ‖x‖ * x 0
  have hcoord0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) =
        ⇑(innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) by
      ext y; simp [real_inner_comm, inner_single_one_coord]]
    exact (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))).contDiff
  have hf₀_smooth : ContDiff ℝ ∞ f₀ :=
    (contDiff_comp_norm_of_tsupport_subset_Ioi hψ_smooth hψ_ts).mul hcoord0
  have hsupp_f₀_sub : Function.support f₀ ⊆ Function.support (fun y ↦ ψ ‖y‖) := fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢
    intro h0; exact hx (by dsimp only [f₀]; rw [h0, zero_mul])
  have hf₀_supp : HasCompactSupport f₀ :=
    HasCompactSupport.of_support_subset_isCompact
      (hasCompactSupport_comp_norm_of_tsupport_subset_Ioi hψ_supp hψ_ts)
      (hsupp_f₀_sub.trans (subset_tsupport _))
  have hf₀_ts : tsupport f₀ ⊆ {0}ᶜ :=
    (closure_minimal (hsupp_f₀_sub.trans (subset_tsupport _)) (isClosed_tsupport _)).trans
      (tsupport_comp_norm_subset_compl_zero hψ_ts)
  let f : 𝓓(puncturedSpace 3, ℝ) :=
    ⟨f₀, hf₀_smooth, hf₀_supp, by simpa only [coe_puncturedSpace] using hf₀_ts⟩
  refine ⟨f, ?_⟩
  let c : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun j u ↦ (if j = 0 then (1 : ℝ) else 0) -
      (u : EuclideanSpace ℝ (Fin 3)) j * (u : EuclideanSpace ℝ (Fin 3)) 0
  have hsph_pt : ∀ (j : Fin 3) {x : EuclideanSpace ℝ (Fin 3)}, x ≠ 0 →
      ‖x‖ • sphericalDeriv j f₀ x =
        ((if j = 0 then (1 : ℝ) else 0) - x j * x 0 / ‖x‖ ^ 2) * (g : ℝ → ℝ) ‖x‖ := by
    intro j x hx
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hrad_hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ψ ‖y‖)
        ((deriv ψ ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have hdψ := ((hψ_smooth.of_le (by simp)).differentiable one_ne_zero ‖x‖).hasDerivAt
      exact (smul_smul (deriv ψ ‖x‖) ‖x‖⁻¹ (innerSL ℝ x)) ▸
        (hdψ.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx))
    rw [sphericalDeriv_eq_fderiv_angular]
    change ‖x‖ • fderiv ℝ (fun y ↦ ψ ‖y‖ * y 0) x (angularTangentialVec j x) = _
    rw [(hrad_hd.fun_mul (hasFDerivAt_coord_eval 0 x)).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, coe_innerSL_apply,
      inner_angularTangentialVec_self, smul_eq_mul, mul_zero, add_zero]
    rw [real_inner_comm, inner_single_one_coord, angularTangentialVec_coord]
    have hψ_val : ‖x‖ * ψ ‖x‖ = (g : ℝ → ℝ) ‖x‖ := by
      dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hnx_pos).elim]
      exact mul_div_cancel₀ _ hnx_pos.ne'
    have hite : (if (0 : Fin 3) = j then (1 : ℝ) else 0) = if j = 0 then 1 else 0 := by
      by_cases hj : j = 0 <;> simp [hj, eq_comm]
    rw [hite]
    calc
      ‖x‖ * (ψ ‖x‖ * ((if j = 0 then 1 else 0) - x j * x 0 / ‖x‖ ^ 2))
        = ((if j = 0 then 1 else 0) - x j * x 0 / ‖x‖ ^ 2) * (‖x‖ * ψ ‖x‖) := by ring
      _ = ((if j = 0 then 1 else 0) - x j * x 0 / ‖x‖ ^ 2) * (g : ℝ → ℝ) ‖x‖ := by rw [hψ_val]
  have hray : ∀ (j : Fin 3) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f₀ x) (u : EuclideanSpace ℝ (Fin 3)) =
        fun r ↦ c j u * (g : ℝ → ℝ) r := by
    intro j u; ext r
    rcases lt_or_ge 0 r with hr | hr
    · have hru_norm : ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hru_ne : r • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hru_norm]; exact hr.ne')
      rw [rayProfile_of_pos _ _ hr, hsph_pt j hru_ne, hru_norm]
      simp only [c, PiLp.smul_apply, smul_eq_mul]
      congr 1; field_simp [hr.ne']
    · rw [rayProfile_of_nonpos _ _ hr,
        image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt.mpr hr (g.tsupport_subset hm), mul_zero]
  have hcross_eq : (∫ x : EuclideanSpace ℝ (Fin 3),
      ⟪radialLaplacian f₀ x, sphericalLaplacian f₀ x⟫_ℝ) =
      -(∑ j : Fin 3, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (c j u) ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
        RCLike.re (MeasureTheory.weightedHalfLineInner ((3 : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((3 : ℝ) - 1) (g : ℝ → ℝ))
          (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) := by
    have hre := re_integral_inner_radialLaplacian_sphericalLaplacian_eq (𝕜 := ℝ)
      (by decide : 1 ≤ 3) (hf₀_smooth.of_le (by simp)) hf₀_supp hf₀_ts
    simp only [RCLike.re_to_real] at hre
    rw [hre, show ((3 : ℝ) - 1) = (((3 : ℕ) : ℝ) - 1) by norm_num]
    simp only [RCLike.re_to_real, neg_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [hray j u, show (fun r ↦ (r ^ 2)⁻¹ • (c j u * (g : ℝ → ℝ) r)) =
        fun r ↦ c j u * ((r ^ 2)⁻¹ • (g : ℝ → ℝ) r) by ext r; simp [smul_eq_mul]; ring,
      funext (weightedRadialLaplacian_const_mul _ (c j u) (g : ℝ → ℝ))]
    simpa only [RCLike.re_to_real] using
      re_weightedHalfLineInner_const_mul (((3 : ℕ) : ℝ) - 1) (c j u)
        (MeasureTheory.weightedRadialLaplacian (((3 : ℕ) : ℝ) - 1) (g : ℝ → ℝ))
        (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h⟩⟩
  have hc_cont : ∀ j : Fin 3, Continuous (fun u ↦ (c j u) ^ 2) := fun j ↦
    (continuous_const.sub
      (((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).mul
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))).pow 2
  have hc0_pos : 0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (c 0 u) ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    have hu₀ : c 0 u₀ ≠ 0 := by simp [c, u₀]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hc_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact (hc_cont 0).isOpen_support.measure_pos _
      ⟨u₀, Function.mem_support.mpr (pow_ne_zero 2 hu₀)⟩
  have hsum_c_pos : 0 < ∑ j : Fin 3, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (c j u) ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    have hnn : ∀ j : Fin 3, 0 ≤ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (c j u) ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [Fin.sum_univ_three]; linarith [hnn 1, hnn 2]
  have hcross_lt : (∫ x : EuclideanSpace ℝ (Fin 3),
      ⟪radialLaplacian f₀ x, sphericalLaplacian f₀ x⟫_ℝ) < 0 := by
    rw [hcross_eq]; linarith [mul_pos hsum_c_pos hg_pos]
  have hdecomp := integral_norm_laplacian_sq_decomp (𝕜 := ℝ)
    (hf₀_smooth.of_le (by simp)) hf₀_supp hf₀_ts
  simp only [RCLike.re_to_real] at hdecomp
  refine ⟨hcross_lt, ?_⟩
  change (∫ x, ‖Δ f₀ x‖ ^ 2) <
    (∫ x, ‖radialLaplacian f₀ x‖ ^ 2) + ∫ x, ‖sphericalLaplacian f₀ x‖ ^ 2
  linarith

/-- Complex-valued counterpart of `exists_testFunction_fin_three_re_inner_lt_zero`: on
`𝓓(puncturedSpace 3, ℂ)`, there exists a smooth compactly supported complex test function $f$
satisfying $\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle_{L^2(\mathbb{R}^3)} < 0$ and
$\|\Delta f\|_{L^2(\mathbb{R}^3)}^2 <
\|\Delta_r f\|_{L^2(\mathbb{R}^3)}^2 + \|\Delta_s f\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem exists_testFunction_fin_three_complex_re_inner_lt_zero :
    ∃ f : 𝓓(puncturedSpace 3, ℂ),
      RCLike.re (∫ x : EuclideanSpace ℝ (Fin 3),
        ⟪radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℂ) x,
          sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℂ) x⟫_ℂ) < 0 ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), ‖Δ (f : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2) <
        (∫ x : EuclideanSpace ℝ (Fin 3),
            ‖radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2) +
          ∫ x : EuclideanSpace ℝ (Fin 3),
            ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 := by
  obtain ⟨f, hcross, _⟩ := exists_testFunction_fin_three_re_inner_lt_zero
  let fc₀ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ((f : EuclideanSpace ℝ (Fin 3) → ℝ) x : ℂ)
  have hfc₀_smooth : ContDiff ℝ ∞ fc₀ := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hfc₀_supp : HasCompactSupport fc₀ := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfc₀_ts : tsupport fc₀ ⊆ puncturedSpace 3 :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans f.tsupport_subset
  let fc : 𝓓(puncturedSpace 3, ℂ) := ⟨fc₀, hfc₀_smooth, hfc₀_supp, hfc₀_ts⟩
  have hf_diff : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 1 g →
      ∀ x, fderiv ℝ (fun y ↦ (g y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ g x) :=
    fun hg x ↦ (Complex.ofRealCLM.hasFDerivAt.comp x (hg.differentiable one_ne_zero x).hasFDerivAt)
      |>.fderiv
  have hrd_eq : ∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 1 g →
      radialDeriv (fun y ↦ (g y : ℂ)) = fun x ↦ Complex.ofReal (radialDeriv g x) := fun hg ↦ by
    ext x
    rw [radialDeriv_apply, radialDeriv_apply, hf_diff hg x]
    simp [Complex.real_smul]
  have hsd_eq : ∀ (j : Fin 3) {g : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 1 g →
      sphericalDeriv j (fun y ↦ (g y : ℂ)) =
        fun x ↦ Complex.ofReal (sphericalDeriv j g x) := by
    intro j g hg; ext x; rw [sphericalDeriv_apply, sphericalDeriv_apply, hf_diff hg x, hrd_eq hg]
    simp [Complex.real_smul]
  have hf_ts0 : tsupport (f : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ {0}ᶜ := by
    simpa only [coe_puncturedSpace] using f.tsupport_subset
  have hrl_eq : radialLaplacian fc₀ =
      fun x ↦ Complex.ofReal (radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    have hdr1 := contDiff_radialDeriv (m := 1) (f.contDiff.of_le (by simp)) hf_ts0
    ext x
    rw [radialLaplacian_apply, radialLaplacian_apply,
      show radialDeriv fc₀ =
        fun y ↦ Complex.ofReal (radialDeriv (f : EuclideanSpace ℝ (Fin 3) → ℝ) y) from
        hrd_eq (f.contDiff.of_le (by simp)), hrd_eq hdr1]
    simp [Complex.real_smul]
  have hsl_eq : sphericalLaplacian fc₀ =
      fun x ↦ Complex.ofReal (sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    ext x; rw [sphericalLaplacian_apply, sphericalLaplacian_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show sphericalDeriv j fc₀ =
        fun y ↦ Complex.ofReal (sphericalDeriv j (f : EuclideanSpace ℝ (Fin 3) → ℝ) y) from
      hsd_eq j (f.contDiff.of_le (by simp)),
      hsd_eq j (contDiff_sphericalDeriv j (m := 1) (f.contDiff.of_le (by simp)) hf_ts0)]
  have hfc_ts0 : tsupport fc₀ ⊆ {0}ᶜ := by simpa only [coe_puncturedSpace] using hfc₀_ts
  have hre_cross_eq : RCLike.re (∫ x, ⟪radialLaplacian fc₀ x, sphericalLaplacian fc₀ x⟫_ℂ) =
      ∫ x, ⟪radialLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        sphericalLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
    have hint := integrable_inner_compact_left
      (contDiff_radialLaplacian (m := 0) (hfc₀_smooth.of_le (by simp)) hfc_ts0).continuous
      (contDiff_sphericalLaplacian (m := 0) (hfc₀_smooth.of_le (by simp)) hfc_ts0).continuous
      (hasCompactSupport_radialLaplacian hfc₀_supp)
    have hre := RCLike.reCLM.integral_comp_comm hint
    dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [hrl_eq, hsl_eq]; simp [mul_comm]
  refine ⟨fc, ?_, ?_⟩
  · change RCLike.re (∫ x, ⟪radialLaplacian fc₀ x, sphericalLaplacian fc₀ x⟫_ℂ) < 0
    rwa [hre_cross_eq]
  · have hdecomp_c := integral_norm_laplacian_sq_decomp (𝕜 := ℂ)
      (hfc₀_smooth.of_le (by simp)) hfc₀_supp hfc_ts0
    change (∫ x, ‖Δ fc₀ x‖ ^ 2) <
      (∫ x, ‖radialLaplacian fc₀ x‖ ^ 2) + ∫ x, ‖sphericalLaplacian fc₀ x‖ ^ 2
    linarith [hdecomp_c, hre_cross_eq, hcross]

end DimensionThreeSharpness

end Papers.arxiv_2305_05539
