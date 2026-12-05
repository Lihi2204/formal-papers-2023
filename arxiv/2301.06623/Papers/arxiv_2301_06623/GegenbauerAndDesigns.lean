module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.Defs

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Gegenbauer Polynomials, Spherical Designs, and Stiff Configurations

Formalizes the sphere–Gegenbauer integral and quadrature bridge, the equivalence criteria for
spherical $n$-designs (`Theorem \ref{cd}`), and the classification of dot products and
multiplicity weights for $m$-stiff configurations (`Proposition \ref{mtight}` and `Remark`) from
§2 of Sergiy Borodachov's paper *"Universal minima of potentials of certain spherical designs
contained in the fewest parallel hyperplanes"* (`arXiv:2301.06623`).

## Main declarations

* `Papers.«arxiv-2301.06623».integral_sphere_inner_eq_integral_gegenbauerWeight`,
  `Papers.«arxiv-2301.06623».integral_sphere_inner_eq_gegenbauerZeroCoeff`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_eq_integral_sphere`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_one`: zonal sphere integral bridge and mass
  normalization.
* `Papers.«arxiv-2301.06623».sphericalGegenbauerPoly_eq_C_mul_jacobiPoly`,
  `Papers.«arxiv-2301.06623».sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly`,
  `Papers.«arxiv-2301.06623».eval_sphericalGegenbauerZero`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_sphericalGegenbauerPoly_mul_eq_zero`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_sphericalGegenbauerPoly_eq_zero`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_eq_sum_sphereGaussWeight`,
  `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff_lagrangeGegenbauer_eq_sphereGaussWeight`:
  Gegenbauer–Jacobi/ultraspherical bridges, orthogonality, and Gauss–Gegenbauer quadrature.
* `Papers.«arxiv-2301.06623».theorem_cd_i_iff_ii`,
  `Papers.«arxiv-2301.06623».theorem_cd_i_iff_iv`,
  `Papers.«arxiv-2301.06623».theorem_cd_const_eq`: `Theorem \ref{cd}` and `C = a_0(q) N`.
* `Papers.«arxiv-2301.06623».proposition_mtight`,
  `Papers.«arxiv-2301.06623».proposition_mtight_two`,
  `Papers.«arxiv-2301.06623».remark_stiff_rational_weights`: `Proposition \ref{mtight}`
  (including `m = 2`) and the `Remark` on positive rational Gauss–Gegenbauer weights.

## Source correspondence

* `main.tex` lines 154–220 (`Theorem \ref{cd}`, `\eqref{a0}`,
  `Proposition \ref{mtight}`, and `Remark`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Filter MeasureTheory Metric Polynomial Quadrature Set
open InnerProductSpace (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly)
open MvPolynomial (harmonicSubmodule mem_harmonicSubmodule_iff
  mem_sphericalHarmonicSubmodule_iff sphereEval sphereEval_apply
  sphereEval_mem_biSup_sphericalHarmonicSubmodule
  sphereEval_one_mem_sphericalHarmonicSubmodule_zero sphericalHarmonicEquivLp
  sphericalHarmonicLpSubmodule sphericalHarmonicSubmodule
  integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
  integral_zonalHarmonic_mul zonalHarmonic_apply_eq_sum_orthonormalBasis
  zonalHarmonic_zero)
open TauCeti.Probability (uniformSphereMeasure)
open scoped RealInnerProductSpace Topology

/-! ### 1. Sphere–Gegenbauer Integral Bridge and Gauss–Gegenbauer Quadrature -/

private theorem neg_half_lt_lam {d : ℕ} (hd : 1 ≤ d) :
    (-1 / 2 : ℝ) < ((d : ℝ) - 1) / 2 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private theorem neg_one_lt_jacobiParam {d : ℕ} (hd : 1 ≤ d) :
    (-1 : ℝ) < (d : ℝ) / 2 - 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Zonal sphere integral bridge: for `1 ≤ d`, `ξ : UnitSphere d`, and continuous `f : ℝ → ℝ`,
integrating `f ⟪ξ, η⟫` over `sphereProbMeasure d` equals integrating `f t` against
`gegenbauerWeight d t` on `[-1, 1]`. -/
theorem integral_sphere_inner_eq_integral_gegenbauerWeight {d : ℕ} (hd : 1 ≤ d)
    (ξ : UnitSphere d) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ η : UnitSphere d,
        f ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
      ∂(sphereProbMeasure d) =
      ∫ t in (-1 : ℝ)..1, gegenbauerWeight d t * f t := by
  rw [sphereProbMeasure_def]
  rw [integral_zonal_uniformSphereMeasure (d := d + 1) (by omega) ξ hf.aestronglyMeasurable]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) t * f t)
    Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg :
      ∫ θ in (0 : ℝ)..Real.pi,
          (jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) (Real.cos θ) * f (Real.cos θ)) *
            (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi,
          jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) (Real.cos θ) * Real.sin θ *
            f (Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg] at hsub
  have hsin_eq :
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ (d + 1 - 2) =
        ∫ t in (-1 : ℝ)..1, jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) t * f t := by
    rw [← neg_inj.mp hsub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne Real.pi] with θ hθpi hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
    have hcos_le : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hcos_ge : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    have hjw :
        jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) (Real.cos θ) * Real.sin θ =
          Real.sin θ ^ (d + 1 - 2) := by
      rw [jacobiWeight_def, ← Real.mul_rpow hcos_le hcos_ge,
        show (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 by
          nlinarith [Real.sin_sq_add_cos_sq θ],
        ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le,
        show (2 : ℕ) * ((d : ℝ) / 2 - 1) = (d : ℝ) - 2 by push_cast; ring]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hsin,
        show (d : ℝ) - 2 + 1 = ((d + 1 - 2 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring,
        Real.rpow_natCast]
    rw [← hjw]; ring
  rw [hsin_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [gegenbauerWeight_def]; ring

/-- For `1 ≤ d`, `ξ : UnitSphere d`, and a univariate polynomial `q`, integrating
`q.eval ⟪ξ, η⟫` over `sphereProbMeasure d` yields `gegenbauerZeroCoeff d q`. -/
theorem integral_sphere_inner_eq_gegenbauerZeroCoeff {d : ℕ} (hd : 1 ≤ d)
    (ξ : UnitSphere d) (q : ℝ[X]) :
    ∫ η : UnitSphere d,
        q.eval ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
      ∂(sphereProbMeasure d) = gegenbauerZeroCoeff d q := by
  rw [gegenbauerZeroCoeff_def]
  exact integral_sphere_inner_eq_integral_gegenbauerWeight hd ξ q.continuous

/-- Equivalent orientation of `integral_sphere_inner_eq_gegenbauerZeroCoeff`. -/
theorem gegenbauerZeroCoeff_eq_integral_sphere {d : ℕ} (hd : 1 ≤ d)
    (ξ : UnitSphere d) (q : ℝ[X]) :
    gegenbauerZeroCoeff d q =
      ∫ η : UnitSphere d,
        q.eval ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
      ∂(sphereProbMeasure d) :=
  (integral_sphere_inner_eq_gegenbauerZeroCoeff hd ξ q).symm

/-- Probability mass normalization: `a_0(1) = 1` for `1 ≤ d`. -/
@[simp]
theorem gegenbauerZeroCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    gegenbauerZeroCoeff d (1 : ℝ[X]) = 1 := by
  let ξ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [gegenbauerZeroCoeff_eq_integral_sphere hd ξ (1 : ℝ[X])]; simp

/-- Bridge between normalized spherical Gegenbauer polynomials `P_l^{(d)}` and symmetric Jacobi
polynomials `P_l^{(d/2 - 1, d/2 - 1)}` for `1 ≤ d`. -/
theorem sphericalGegenbauerPoly_eq_C_mul_jacobiPoly {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    sphericalGegenbauerPoly ℝ (d + 1) l =
      C (((jacobiPoly ℝ ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l).eval 1)⁻¹) *
        jacobiPoly ℝ ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l := by
  set α : ℝ := (d : ℝ) / 2 - 1
  have hreg : ∀ k < l, (k : ℝ) + l + α + α + 1 ≠ 0 := by
    intro k hk
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    dsimp only [α]; linarith
  have hode := sphericalGegenbauerPoly_ode ℝ (D := d + 1) (by omega : 2 ≤ d + 1) l
  have hode_j :
      (1 - X ^ 2) * (sphericalGegenbauerPoly ℝ (d + 1) l).derivative.derivative +
        (C (α - α) - C (α + α + 2) * X) * (sphericalGegenbauerPoly ℝ (d + 1) l).derivative +
        C ((l : ℝ) * ((l : ℝ) + α + α + 1)) * sphericalGegenbauerPoly ℝ (d + 1) l = 0 := by
    have hc1 : C (α - α) = 0 := by rw [sub_self, map_zero]
    have hc2 : C (α + α + 2) = C (((d + 1 : ℕ) : ℝ) - 1) := by
      congr 1; dsimp only [α]; push_cast; ring
    have hc3 : C ((l : ℝ) * ((l : ℝ) + α + α + 1)) =
        C ((l : ℝ) * ((l : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) := by
      congr 1; dsimp only [α]; push_cast; ring
    rw [hc1, hc2, hc3, zero_sub]; linear_combination hode
  have hc_eq := Polynomial.eq_C_mul_jacobiPoly_of_ode α α l hreg
    (natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) l) hode_j
  have hev1 := congrArg (fun p : ℝ[X] ↦ p.eval 1) hc_eq
  rw [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) l, eval_mul, eval_C] at hev1
  rw [hc_eq, eq_inv_of_mul_eq_one_left hev1.symm]

/-- Bridge between normalized spherical Gegenbauer polynomials `P_l^{(d)}` and
`ultrasphericalPoly ℝ ((d - 1) / 2) l` for `1 ≤ d`. -/
theorem sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    sphericalGegenbauerPoly ℝ (d + 1) l =
      C (((ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) l).eval 1)⁻¹) *
        ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) l := by
  have heq : ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) l =
      jacobiPoly ℝ ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) l := by
    rw [ultrasphericalPoly_def]; congr 1 <;> norm_num <;> ring
  rw [heq]; exact sphericalGegenbauerPoly_eq_C_mul_jacobiPoly hd l

/-- Every `sphereGegenbauerZero d m j` is a root of `sphericalGegenbauerPoly ℝ (d + 1) m`
for `1 ≤ d`. -/
@[simp]
theorem eval_sphericalGegenbauerZero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    (sphericalGegenbauerPoly ℝ (d + 1) m).eval (sphereGegenbauerZero d m j) = 0 := by
  rw [sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly hd m, eval_mul,
    sphereGegenbauerZero_def, eval_gegenbauerZero (neg_half_lt_lam hd) m j, mul_zero]

private theorem eval_sphericalGegenbauerPoly_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (t : ℝ) :
    (sphericalGegenbauerPoly ℝ (d + 1) m).eval t = 0 ↔
      ∃ j : Fin m, sphereGegenbauerZero d m j = t := by
  have hPm : (sphericalGegenbauerPoly ℝ (d + 1) m).eval t = 0 ↔
      (ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) m).eval t = 0 := by
    rw [sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly hd m, eval_mul, eval_C, mul_eq_zero]
    have hpos := eval_one_ultrasphericalPoly_pos (neg_half_lt_lam hd) m
    exact or_iff_right (inv_ne_zero hpos.ne')
  have hne0 := ultrasphericalPoly_ne_zero (neg_half_lt_lam hd) m
  rw [hPm, ← IsRoot.def, ← mem_roots hne0,
    mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero (neg_half_lt_lam hd)]
  simp only [sphereGegenbauerZero_def]

/-- Orthogonality of normalized spherical Gegenbauer polynomials under `gegenbauerZeroCoeff d`
for `1 ≤ d` and `k ≠ l`. -/
theorem gegenbauerZeroCoeff_sphericalGegenbauerPoly_mul_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {k l : ℕ} (hkl : k ≠ l) :
    gegenbauerZeroCoeff d
      (sphericalGegenbauerPoly ℝ (d + 1) k * sphericalGegenbauerPoly ℝ (d + 1) l) = 0 := by
  set α : ℝ := (d : ℝ) / 2 - 1
  have hα : -1 < α := neg_one_lt_jacobiParam hd
  set ck : ℝ := ((jacobiPoly ℝ α α k).eval 1)⁻¹
  set cl : ℝ := ((jacobiPoly ℝ α α l).eval 1)⁻¹
  rw [gegenbauerZeroCoeff_def, sphericalGegenbauerPoly_eq_C_mul_jacobiPoly hd k,
    sphericalGegenbauerPoly_eq_C_mul_jacobiPoly hd l]
  have hcongr :
      (fun t ↦ gegenbauerWeight d t *
        ((C ck * jacobiPoly ℝ α α k) * (C cl * jacobiPoly ℝ α α l)).eval t) =
        fun t ↦ (sphereZonalNormConst (d + 1) * (ck * cl)) *
          ((1 - t) ^ α * (1 + t) ^ α *
            (jacobiPoly ℝ α α k).eval t * (jacobiPoly ℝ α α l).eval t) := by
    ext t; rw [gegenbauerWeight_def, jacobiWeight_def]; simp only [eval_mul, eval_C]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_jacobiPoly_mul_eq_zero hα hα hkl, mul_zero]

/-- For `1 ≤ d` and `1 ≤ k`, `a_0(P_k^{(d)}) = 0`. -/
theorem gegenbauerZeroCoeff_sphericalGegenbauerPoly_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) :
    gegenbauerZeroCoeff d (sphericalGegenbauerPoly ℝ (d + 1) k) = 0 := by
  rw [show sphericalGegenbauerPoly ℝ (d + 1) k =
      sphericalGegenbauerPoly ℝ (d + 1) k * sphericalGegenbauerPoly ℝ (d + 1) 0 by
    rw [sphericalGegenbauerPoly_zero, mul_one]]
  exact gegenbauerZeroCoeff_sphericalGegenbauerPoly_mul_eq_zero hd (by omega : k ≠ 0)

/-- **Gauss–Gegenbauer quadrature exactness**: for `1 ≤ d` and any polynomial `q` of degree
`< 2 * m`, `a_0(q)` equals the `m`-point Gauss–Gegenbauer quadrature sum. -/
theorem gegenbauerZeroCoeff_eq_sum_sphereGaussWeight {d : ℕ} (hd : 1 ≤ d) {m : ℕ}
    {q : ℝ[X]} (hq : q.natDegree < 2 * m) :
    gegenbauerZeroCoeff d q =
      ∑ j : Fin m, sphereGaussWeight d m j * q.eval (sphereGegenbauerZero d m j) := by
  set α : ℝ := (d : ℝ) / 2 - 1
  have hα : -1 < α := neg_one_lt_jacobiParam hd
  rw [gegenbauerZeroCoeff_def]
  have hcongr : (fun t ↦ gegenbauerWeight d t * q.eval t) =
      fun t ↦ sphereZonalNormConst (d + 1) * (jacobiWeight α α t * q.eval t) := by
    ext t; rw [gegenbauerWeight_def]; dsimp only [α]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt hα hα hq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero : sphereGegenbauerZero d m j = jacobiZero α α m j := by
    rw [sphereGegenbauerZero_def, gegenbauerZero_def]; congr 1 <;> dsimp only [α] <;> ring
  rw [sphereGaussWeight_def, hzero]; dsimp only [α]; ring

/-- The `0`-th Gegenbauer coefficient of `lagrangeGegenbauer d m j` equals the `j`-th
Gauss–Gegenbauer quadrature weight `sphereGaussWeight d m j`. -/
theorem gegenbauerZeroCoeff_lagrangeGegenbauer_eq_sphereGaussWeight {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) (j : Fin m) :
    gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) = sphereGaussWeight d m j := by
  have hm : 0 < m := Fin.pos j
  have hdeg : (lagrangeGegenbauer d m j).natDegree < 2 * m :=
    lt_of_le_of_lt (natDegree_lagrangeGegenbauer_le hd m j) (by omega)
  rw [gegenbauerZeroCoeff_eq_sum_sphereGaussWeight hd hdeg, Finset.sum_eq_single j]
  · rw [eval_lagrangeGegenbauer_self hd m j, mul_one]
  · intro i _ hij; rw [eval_lagrangeGegenbauer_of_ne d m hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Strict positivity of `a_0(φ_j)` for `1 ≤ d` and `j : Fin m`. -/
theorem gegenbauerZeroCoeff_lagrangeGegenbauer_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    0 < gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) := by
  rw [gegenbauerZeroCoeff_lagrangeGegenbauer_eq_sphereGaussWeight hd m j]
  exact sphereGaussWeight_pos hd m j

/-! ### 2. Equivalent Characterizations of Spherical Designs (`Theorem \ref{cd}`) -/

private theorem multichoose_pos_of_pos {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ a.multichoose k := by
  rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)

private theorem finrank_harmonicSubmodule_pos {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin D) ℝ k) := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega : k ≤ 1), Fintype.card_fin]
    exact multichoose_pos_of_pos (by omega) k
  · obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
      Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : D + (e + 2) - 1 = (D + e) + 1 := by omega
    have h2 : D + e - 1 + 1 = D + e := by omega
    have hstep1 : (D + e - 1).choose e ≤ (D + e).choose (e + 1) := by
      rw [← h2, Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    have hstep2 : (D + e).choose (e + 1) < (D + e + 1).choose (e + 2) := by
      rw [Nat.choose_succ_succ (D + e) (e + 1)]
      exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
    rw [h1]; exact Nat.sub_pos_of_lt (lt_of_le_of_lt hstep1 hstep2)

private theorem integral_sphericalHarmonic_eq_zero {d k : ℕ} (hk : 1 ≤ k)
    {Y : C(UnitSphere d, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin (d + 1)) k) :
    ∫ u : UnitSphere d, Y u ∂(sphereProbMeasure d) = 0 := by
  rw [sphereProbMeasure_def]
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := mem_sphericalHarmonicSubmodule_iff.mp
    (sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin (d + 1)))
  obtain ⟨Q, hQ, hQ_eq⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have hcongr : (fun u : UnitSphere d ↦ Y u) =
      fun u : UnitSphere d ↦ sphereEval q₀ u * sphereEval Q u := by
    ext u
    have h1 : sphereEval q₀ u = 1 := by
      simpa [sphereEval_apply] using congrArg (fun f : C(UnitSphere d, ℝ) ↦ f u) hq₀_eq
    have h2 : sphereEval Q u = Y u := congrArg (fun f : C(UnitSphere d, ℝ) ↦ f u) hQ_eq
    rw [h1, one_mul, h2]
  rw [hcongr]
  exact integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hq₀ hQ (by omega : 0 ≠ k)

private theorem zonal_sum_identity {d N : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (ω : Fin N → UnitSphere d) :
    (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N,
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ∑ m : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)),
        (∑ i : Fin N,
          ((sphericalHarmonicEquivLp k).symm
            (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k) m) :
            C(UnitSphere d, ℝ)) (ω i)) ^ 2 := by
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  let Y := fun m ↦ ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ))
  have hpt : ∀ i j : Fin N,
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ m, Y m (ω i) * Y m (ω j) := fun i j ↦
    (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      (D := d + 1) (by omega) k (ω j) (ω i)).symm.trans
      (zonalHarmonic_apply_eq_sum_orthonormalBasis k b (ω j) (ω i))
  calc
    (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N,
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫
      = ∑ i : Fin N, ∑ j : Fin N,
          (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
            (sphericalGegenbauerPoly ℝ (d + 1) k).eval
              ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
                (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ m, Y m (ω i) * Y m (ω j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    _ = ∑ i : Fin N, ∑ m, ∑ j : Fin N, Y m (ω i) * Y m (ω j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ i : Fin N, ∑ j : Fin N, Y m (ω i) * Y m (ω j) := Finset.sum_comm
    _ = ∑ m, (∑ i : Fin N, Y m (ω i)) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

private theorem theorem_cd_i_to_ii {d n N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {ω : Fin N → UnitSphere d} (hdes : IsSphericalDesign d n ω) :
    ∀ k ∈ Set.Icc 1 n, k ∈ indexSet ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro k hk
  rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
  refine ⟨hk.1, ?_⟩
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  have hY0 : ∀ m,
      ∑ i : Fin N,
        ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ)) (ω i) = 0 := by
    intro m
    let Y := (sphericalHarmonicEquivLp k).symm (b m)
    obtain ⟨P, hP, hPY⟩ := mem_sphericalHarmonicSubmodule_iff.mp Y.2
    have hq := ((isSphericalDesign_iff d n ω).mp hdes).2 P
      ((mem_harmonicSubmodule_iff.mp hP).1.totalDegree_le.trans hk.2)
    have hint : ∫ y : UnitSphere d, sphereEval P y ∂(sphereProbMeasure d) = 0 := by
      rw [hPY]; exact integral_sphericalHarmonic_eq_zero hk.1 Y.2
    rw [hint] at hq
    have hsum : ∑ i : Fin N, sphereEval P (ω i) = 0 := by
      by_contra hne
      exact (mul_ne_zero (inv_ne_zero hN0) hne) hq.symm
    simpa [Y, hPY] using hsum
  have hsq :
      ∑ m, (∑ i : Fin N,
        ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ)) (ω i)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hY0 m, zero_pow two_ne_zero]
  have hid := zonal_sum_identity hd k ω
  rw [hsq] at hid
  have hfin : (0 : ℝ) < Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) :=
    Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos (by omega : 2 ≤ d + 1) k)
  exact (mul_eq_zero.mp hid).resolve_left hfin.ne'

private theorem sum_harmonic_eq_zero_of_mem_indexSet {d N : ℕ} (hd : 1 ≤ d) {k : ℕ}
    {ω : Fin N → UnitSphere d} (hk_idx : k ∈ indexSet ω)
    {f : C(UnitSphere d, ℝ)} (hf : f ∈ sphericalHarmonicSubmodule (Fin (d + 1)) k) :
    ∑ i : Fin N, f (ω i) = 0 := by
  rw [mem_indexSet_iff] at hk_idx
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  have hzero_lhs :
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N,
          (sphericalGegenbauerPoly ℝ (d + 1) k).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
    rw [hk_idx.2, mul_zero]
  have hsum_sq :
      ∑ m : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin (d + 1)) k)),
        (∑ i : Fin N,
          ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ)) (ω i)) ^ 2 = 0 :=
    (zonal_sum_identity hd k ω).symm.trans hzero_lhs
  have hY0 : ∀ m,
      ∑ i : Fin N,
        ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ)) (ω i) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq
    intro m; exact sq_eq_zero_iff.mp (hall m (Finset.mem_univ m))
  let f_lp := sphericalHarmonicEquivLp k ⟨f, hf⟩
  have hrep : (⟨f, hf⟩ : sphericalHarmonicSubmodule (Fin (d + 1)) k) =
      ∑ m, ⟪b m, f_lp⟫ • (sphericalHarmonicEquivLp k).symm (b m) := by
    have h1 := congrArg (sphericalHarmonicEquivLp k).symm (b.sum_repr' f_lp)
    simpa [f_lp, map_sum, map_smul] using h1.symm
  have hfeq : f =
      ∑ m, ⟪b m, f_lp⟫ • ((sphericalHarmonicEquivLp k).symm (b m) : C(UnitSphere d, ℝ)) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
      ContinuousMap.coe_sum, ContinuousMap.coe_smul] using congrArg Subtype.val hrep
  rw [hfeq]
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [← Finset.mul_sum, hY0 m, mul_zero]

private theorem theorem_cd_ii_to_i {d n N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {ω : Fin N → UnitSphere d} (hidx : ∀ k ∈ Set.Icc 1 n, k ∈ indexSet ω) :
    IsSphericalDesign d n ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isSphericalDesign_iff]
  refine ⟨hN, fun P hP ↦ ?_⟩
  have : Nonempty (Fin (d + 1)) := ⟨0⟩
  let L : C(UnitSphere d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦
        ∫ y : UnitSphere d, f y ∂(sphereProbMeasure d) - (N : ℝ)⁻¹ * ∑ i : Fin N, f (ω i)
      map_add' := fun f g ↦ by
        have hf : Integrable f (sphereProbMeasure d) :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
        have hg : Integrable g (sphereProbMeasure d) :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
        simp only [ContinuousMap.add_apply, integral_add hf hg, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
          ← Finset.mul_sum, RingHom.id_apply]
        ring }
  have hker :
      ⨆ (k : ℕ) (_ : k ≤ n), sphericalHarmonicSubmodule (Fin (d + 1)) k ≤ LinearMap.ker L := by
    refine iSup_le fun k ↦ iSup_le fun hkn f hf ↦ ?_
    rw [LinearMap.mem_ker]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hconst : ∀ ξ : UnitSphere d,
          f ξ = ∫ u : UnitSphere d, f u ∂(sphereProbMeasure d) := fun ξ ↦ by
        have hz := integral_zonalHarmonic_mul (σ := Fin (d + 1)) 0 ξ ⟨f, hf⟩
        rw [zonalHarmonic_zero] at hz
        simpa [sphereProbMeasure_def] using hz.symm
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∑ i : Fin N, f (ω i) =
          (N : ℝ) * ∫ u : UnitSphere d, f u ∂(sphereProbMeasure d) := by
        rw [Finset.sum_congr rfl fun i _ ↦ hconst (ω i),
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, sub_self]
    · have hsum0 := sum_harmonic_eq_zero_of_mem_indexSet hd (hidx k ⟨hkpos, hkn⟩) hf
      have hint0 := integral_sphericalHarmonic_eq_zero hkpos hf
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hint0, hsum0, mul_zero, sub_zero]
  have hmem : sphereEval P ∈ LinearMap.ker L :=
    hker (sphereEval_mem_biSup_sphericalHarmonicSubmodule hP)
  rw [LinearMap.mem_ker] at hmem
  exact sub_eq_zero.mp hmem

/-- **Theorem (`cd`), `(i) ↔ (ii)`**: for `1 ≤ d` and `1 ≤ N`, `ω` is a spherical `n`-design iff
`{1, ..., n} ⊆ I(ω)`. -/
theorem theorem_cd_i_iff_ii {d n N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    IsSphericalDesign d n ω ↔ ∀ k ∈ Set.Icc 1 n, k ∈ indexSet ω :=
  ⟨theorem_cd_i_to_ii hd hN, theorem_cd_ii_to_i hd hN⟩

private noncomputable def innerMvPoly {d : ℕ} (y : UnitSphere d) (q : ℝ[X]) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  q.eval₂ MvPolynomial.C
    (∑ j : Fin (d + 1),
      MvPolynomial.C ((y : EuclideanSpace ℝ (Fin (d + 1))) j) * MvPolynomial.X j)

private theorem eval_innerMvPoly {d : ℕ} (y x : UnitSphere d) (q : ℝ[X]) :
    sphereEval (innerMvPoly y q) x =
      q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rw [sphereEval_apply]; dsimp only [innerMvPoly]
  rw [Polynomial.eval₂_eq_sum_range, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, map_sum, MvPolynomial.eval_X]
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem totalDegree_innerMvPoly_le {d : ℕ} (y : UnitSphere d) (q : ℝ[X]) :
    (innerMvPoly y q).totalDegree ≤ q.natDegree := by
  dsimp only [innerMvPoly]
  let L : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ j : Fin (d + 1),
      MvPolynomial.C ((y : EuclideanSpace ℝ (Fin (d + 1))) j) * MvPolynomial.X j
  have hL : L.totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le)
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow L k).trans (by nlinarith)

/-- If `ω` is a spherical `n`-design (`1 ≤ d`), then for every `q : ℝ[X]` with `q.natDegree ≤ n`
and `y : UnitSphere d`, `∑ i, q(⟪y, ω i⟫) = a_0(q) * N`. -/
theorem isSphericalDesign_sum_eval_inner_eq {d n N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d n ω)
    {q : ℝ[X]} (hq : q.natDegree ≤ n) (y : UnitSphere d) :
    ∑ i : Fin N,
      q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      gegenbauerZeroCoeff d q * (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hω.one_le_card; omega)
  have hdes := ((isSphericalDesign_iff d n ω).mp hω).2 (innerMvPoly y q)
    ((totalDegree_innerMvPoly_le y q).trans hq)
  have hcongr : (fun x : UnitSphere d ↦ sphereEval (innerMvPoly y q) x) =
      fun x : UnitSphere d ↦
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    ext x; exact eval_innerMvPoly y x q
  simp_rw [hcongr] at hdes
  rw [integral_sphere_inner_eq_gegenbauerZeroCoeff hd y q] at hdes
  calc
    ∑ i : Fin N,
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫
      = ((N : ℝ)⁻¹ * ∑ i : Fin N,
          q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) * (N : ℝ) := by
          rw [mul_assoc, mul_comm _ (N : ℝ), ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    _ = gegenbauerZeroCoeff d q * (N : ℝ) := by rw [← hdes]

/-- **Constant formula (`main.tex` line 190)**: if `∑ i, q(⟪y, ω i⟫) = C` for all
`y : UnitSphere d`, then `C = a_0(q) * N`. -/
theorem theorem_cd_const_eq {d N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} {q : ℝ[X]} {C : ℝ}
    (hC : ∀ y : UnitSphere d,
      ∑ i : Fin N,
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        C) :
    C = gegenbauerZeroCoeff d q * (N : ℝ) := by
  have hint_lhs :
      ∫ y : UnitSphere d,
          (∑ i : Fin N,
            q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂(sphereProbMeasure d) = C := by
    rw [show (fun y : UnitSphere d ↦ ∑ i : Fin N,
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) = fun _ ↦ C from funext hC]
    simp
  have hint_swap :
      ∫ y : UnitSphere d,
          (∑ i : Fin N,
            q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂(sphereProbMeasure d) =
        ∑ i : Fin N,
          ∫ y : UnitSphere d,
            q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
    refine integral_finsetSum Finset.univ fun i _ ↦ ?_
    have hcont : Continuous (fun y : UnitSphere d ↦
        q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
      q.continuous.comp (continuous_subtype_val.inner continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ i : Fin N,
      ∫ y : UnitSphere d,
          q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(sphereProbMeasure d) = gegenbauerZeroCoeff d q := by
    intro i
    rw [show (fun y : UnitSphere d ↦ q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) = fun y : UnitSphere d ↦
        q.eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ from funext fun y ↦ by rw [real_inner_comm]]
    exact integral_sphere_inner_eq_gegenbauerZeroCoeff hd (ω i) q
  rw [← hint_lhs, hint_swap, Finset.sum_congr rfl fun i _ ↦ hint_term i,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

/-- **Theorem (`cd`), `(i) ↔ (iv)`**: for `1 ≤ d` and `1 ≤ N`, `ω` is a spherical `n`-design iff
for every `q : ℝ[X]` of degree `≤ n`, `∑ i, q(⟪y, ω i⟫)` is constant on `S^d`. -/
theorem theorem_cd_i_iff_iv {d n N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    IsSphericalDesign d n ω ↔
      ∀ q : ℝ[X], q.natDegree ≤ n →
        ∃ C : ℝ, ∀ y : UnitSphere d,
          ∑ i : Fin N,
            q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = C := by
  constructor
  · exact fun hω q hq ↦ ⟨gegenbauerZeroCoeff d q * (N : ℝ),
      fun y ↦ isSphericalDesign_sum_eval_inner_eq hd hω hq y⟩
  · intro hiv
    rw [theorem_cd_i_iff_ii hd hN ω]
    intro k hk
    rw [Set.mem_Icc] at hk; rw [mem_indexSet_iff]
    refine ⟨hk.1, ?_⟩
    let q := sphericalGegenbauerPoly ℝ (d + 1) k
    have hqdeg : q.natDegree ≤ n := (natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k).trans hk.2
    obtain ⟨C, hC⟩ := hiv q hqdeg
    have hC_eq : C = 0 := by
      rw [theorem_cd_const_eq hd hC,
        gegenbauerZeroCoeff_sphericalGegenbauerPoly_eq_zero hd hk.1, zero_mul]
    subst hC_eq
    have hsum_j : ∀ j : Fin N,
        ∑ i : Fin N,
          q.eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
            (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := fun j ↦ by
      rw [show (fun i : Fin N ↦ q.eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
          (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫) = fun i : Fin N ↦
          q.eval ⟪(ω j : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ from funext fun i ↦ by rw [real_inner_comm]]
      exact hC (ω j)
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ hsum_j j

/-! ### 3. Stiff Configurations (`Proposition \ref{mtight}` and `Remark`) -/

private theorem eq_zero_of_gegenbauerZeroCoeff_mul_self_eq_zero {d m : ℕ} (hd : 1 ≤ d)
    {p : ℝ[X]} (hpdeg : p.natDegree < m) (hp0 : gegenbauerZeroCoeff d (p * p) = 0) :
    p = 0 := by
  have hsum := gegenbauerZeroCoeff_eq_sum_sphereGaussWeight hd
    (lt_of_le_of_lt natDegree_mul_le (by omega) : (p * p).natDegree < 2 * m)
  rw [hp0] at hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    rw [eval_mul, ← sq]; exact mul_nonneg (sphereGaussWeight_pos hd m j).le (sq_nonneg _)).mp
    hsum.symm
  have hroots : ∀ j : Fin m, p.eval (sphereGegenbauerZero d m j) = 0 := fun j ↦ by
    have hj := hall j (Finset.mem_univ j)
    rw [eval_mul, ← sq] at hj
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (sphereGaussWeight_pos hd m j).ne')
  by_contra hne
  let s : Finset ℝ := Finset.univ.image (sphereGegenbauerZero d m)
  have hsub : s ⊆ p.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne]; exact hroots j
  have hle : m ≤ p.natDegree := by
    calc m = s.card := by
          rw [Finset.card_image_of_injective _ (injective_sphereGegenbauerZero hd m),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

private theorem gegenbauerZeroCoeff_sphericalGegenbauerPoly_mul_poly_eq_zero {d m : ℕ}
    (hd : 1 ≤ d) {r : ℝ[X]} (hr : r.natDegree < m) :
    gegenbauerZeroCoeff d (sphericalGegenbauerPoly ℝ (d + 1) m * r) = 0 := by
  set α : ℝ := (d : ℝ) / 2 - 1
  have hα : -1 < α := neg_one_lt_jacobiParam hd
  have hr_deg : r.degree < (m : ℕ) := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hr)
  rw [gegenbauerZeroCoeff_def, sphericalGegenbauerPoly_eq_C_mul_jacobiPoly hd m]
  set cm : ℝ := ((jacobiPoly ℝ α α m).eval 1)⁻¹
  have hcongr :
      (fun t ↦ gegenbauerWeight d t * ((C cm * jacobiPoly ℝ α α m) * r).eval t) =
        fun t ↦ (sphereZonalNormConst (d + 1) * cm) *
          ((1 - t) ^ α * (1 + t) ^ α * r.eval t * (jacobiPoly ℝ α α m).eval t) := by
    ext t; rw [gegenbauerWeight_def, jacobiWeight_def]; simp only [eval_mul, eval_C]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_jacobiWeight_mul_poly_eq_zero hα hα m hr_deg, mul_zero]

/-- **`Proposition \ref{mtight}` (`main.tex` lines 209–214)**: for an `m`-stiff configuration
`ω` on `S^d` and `z ∈ D_m(ω)`, the dot products `D(z, ω)` are precisely the `m` roots
`κ_1^m, ..., κ_m^m ∈ (-1, 1)` of `P_m^{(d)}`, and the multiplicity of `κ_j^m` equals
`a_0(φ_j) * N`. -/
theorem proposition_mtight {m d N : ℕ} {ω : Fin N → UnitSphere d} (hω : IsMStiff m ω)
    {z : UnitSphere d} (hz : z ∈ dualConfig m ω) :
    dotSet ω z = Set.range (sphereGegenbauerZero d m) ∧
      (dotSet ω z).encard = m ∧
      dotSet ω z ⊆ Set.Ioo (-1 : ℝ) 1 ∧
      ∀ j : Fin m,
        ((Finset.univ.filter (fun i : Fin N ↦
          ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
            sphereGegenbauerZero d m j)).card : ℝ) =
          gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) * (N : ℝ) := by
  have hd : 1 ≤ d := hω.one_le_dim
  have hm : 1 ≤ m := hω.one_le_order
  have hdes : IsSphericalDesign d (2 * m - 1) ω := hω.isSphericalDesign
  have hN : 1 ≤ N := hω.one_le_card
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset ℝ := (finite_dotSet ω z).toFinset
  have hS_set : (S : Set ℝ) = dotSet ω z := (finite_dotSet ω z).coe_toFinset
  have hS_le : S.card ≤ m := by
    have hmem := (mem_dualConfig_iff m ω z).mp hz
    rw [← hS_set, Set.encard_coe_eq_coe_finsetCard] at hmem
    exact_mod_cast hmem
  let q : ℝ[X] := ∏ t ∈ S, (X - C t)
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic S _ fun t _ ↦ monic_X_sub_C t
  have hq_deg : q.natDegree = S.card := by simp [q]
  have hq_eval : ∀ i : Fin N,
      q.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := fun i ↦ by
    have hiS : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈ S := by
      rw [← Finset.mem_coe, hS_set, mem_dotSet_iff]; exact ⟨i, rfl⟩
    rw [eval_prod, Finset.prod_eq_zero_iff]; exact ⟨_, hiS, by simp⟩
  have hS_eq : S.card = m := by
    by_contra hne
    have hlt : S.card < m := lt_of_le_of_ne hS_le hne
    have hsum := isSphericalDesign_sum_eval_inner_eq hd hdes
      (natDegree_mul_le.trans (by omega) : (q * q).natDegree ≤ 2 * m - 1) z
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [eval_mul, hq_eval i, mul_zero]] at hsum
    have ha0 := (mul_eq_zero.mp hsum.symm).resolve_right hN0
    exact hq_monic.ne_zero
      (eq_zero_of_gegenbauerZeroCoeff_mul_self_eq_zero hd (hq_deg.trans_lt hlt) ha0)
  have hq_natDeg : q.natDegree = m := hq_deg.trans hS_eq
  have hq_orth : ∀ u : ℝ[X], u.natDegree ≤ m - 1 → gegenbauerZeroCoeff d (q * u) = 0 := by
    intro u hu
    have hsum := isSphericalDesign_sum_eval_inner_eq hd hdes
      (natDegree_mul_le.trans (by omega) : (q * u).natDegree ≤ 2 * m - 1) z
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [eval_mul, hq_eval i, zero_mul]] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_right hN0
  let Pm : ℝ[X] := sphericalGegenbauerPoly ℝ (d + 1) m
  have hPm_deg : Pm.natDegree = m :=
    natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) m
  have hPm_lc : Pm.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun hzP ↦ by rw [hzP, natDegree_zero] at hPm_deg; omega
  let c : ℝ := Pm.leadingCoeff
  let r : ℝ[X] := q - C c⁻¹ * Pm
  have hr_deg : r.natDegree < m := by
    have hr_le : r.natDegree ≤ m := natDegree_sub_le_iff_left
      ((natDegree_C_mul_le _ _).trans hPm_deg.le) |>.mpr hq_natDeg.le
    have hr_coeff : r.coeff m = 0 := by
      dsimp only [r]
      rw [coeff_sub, coeff_C_mul, show q.coeff m = 1 by
          rw [← hq_natDeg]; exact hq_monic.leadingCoeff,
        show Pm.coeff m = c by dsimp only [c]; rw [leadingCoeff, hPm_deg],
        inv_mul_cancel₀ hPm_lc, sub_self]
    refine lt_of_le_of_ne hr_le fun heq ↦ ?_
    have hr_ne : r ≠ 0 := fun hrz ↦ by rw [hrz, natDegree_zero] at heq; omega
    have hrc := leadingCoeff_ne_zero.mpr hr_ne
    rw [leadingCoeff, heq] at hrc; exact hrc hr_coeff
  have hrr0 : gegenbauerZeroCoeff d (r * r) = 0 := by
    rw [show r * r = q * r + C (-c⁻¹) * (Pm * r) by dsimp only [r]; rw [map_neg]; ring,
      gegenbauerZeroCoeff_add hd, gegenbauerZeroCoeff_C_mul, hq_orth r (by omega),
      gegenbauerZeroCoeff_sphericalGegenbauerPoly_mul_poly_eq_zero hd hr_deg, mul_zero, add_zero]
  have hq_eq_Pm : q = C c⁻¹ * Pm :=
    sub_eq_zero.mp (eq_zero_of_gegenbauerZeroCoeff_mul_self_eq_zero hd hr_deg hrr0)
  have hdot_eq : dotSet ω z = Set.range (sphereGegenbauerZero d m) := by
    rw [← hS_set]; ext t; rw [Finset.mem_coe, Set.mem_range]
    have hmemS : t ∈ S ↔ q.eval t = 0 := by
      dsimp only [q]; rw [eval_prod, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]
    have hq_iff : q.eval t = 0 ↔ Pm.eval t = 0 := by
      rw [hq_eq_Pm, eval_mul, eval_C, mul_eq_zero, inv_eq_zero]; exact or_iff_right hPm_lc
    exact hmemS.trans (hq_iff.trans (eval_sphericalGegenbauerPoly_eq_zero_iff hd m t))
  refine ⟨hdot_eq, ?_, ?_, ?_⟩
  · rw [← hS_set, Set.encard_coe_eq_coe_finsetCard, hS_eq]
  · rw [hdot_eq]; rintro t ⟨j, rfl⟩; exact sphereGegenbauerZero_mem_Ioo hd m j
  · intro j
    let φ := lagrangeGegenbauer d m j
    have hφ_deg : φ.natDegree ≤ 2 * m - 1 :=
      (natDegree_lagrangeGegenbauer_le hd m j).trans (by omega)
    have hsum := isSphericalDesign_sum_eval_inner_eq hd hdes hφ_deg z
    have hterm : ∀ i : Fin N,
        φ.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          if ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
              (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = sphereGegenbauerZero d m j
            then 1 else 0 := fun i ↦ by
      have hi : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈ Set.range (sphereGegenbauerZero d m) := by
        rw [← hdot_eq, mem_dotSet_iff]; exact ⟨i, rfl⟩
      rcases hi with ⟨k, hk⟩
      rw [← hk]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact eval_lagrangeGegenbauer_self hd m k
      · have hne : sphereGegenbauerZero d m k ≠ sphereGegenbauerZero d m j :=
          fun h ↦ hkj (injective_sphereGegenbauerZero hd m h)
        simp only [hne, ↓reduceIte]; exact eval_lagrangeGegenbauer_of_ne d m hkj
    simp_rw [hterm, Finset.sum_boole] at hsum; exact hsum

/-- **`Proposition \ref{mtight}` (`m = 2`)**: for a `2`-stiff configuration on `S^d` and
`z ∈ D_2(ω)`, `D(z, ω) = {-1 / √(d + 1), 1 / √(d + 1)}`. -/
theorem proposition_mtight_two {d N : ℕ} {ω : Fin N → UnitSphere d} (hω : IsMStiff 2 ω)
    {z : UnitSphere d} (hz : z ∈ dualConfig 2 ω) :
    dotSet ω z = {-(1 / Real.sqrt ((d : ℝ) + 1)), 1 / Real.sqrt ((d : ℝ) + 1)} := by
  have hd : 1 ≤ d := hω.one_le_dim
  rw [(proposition_mtight hω hz).1]
  ext t
  rw [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← eval_sphericalGegenbauerPoly_eq_zero_iff hd 2 t, sphericalGegenbauerPoly_two,
    eval_mul, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_C, mul_eq_zero]
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hinv_ne : ((((d + 1 : ℕ) : ℝ) - 1)⁻¹) ≠ 0 := by
    refine inv_ne_zero ?_
    rw [show ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [or_iff_left hinv_ne, sub_eq_zero]
  have hsq : (1 / Real.sqrt ((d : ℝ) + 1)) ^ 2 = ((d : ℝ) + 1)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le, one_div]
  have heq : ((d + 1 : ℕ) : ℝ) * t ^ 2 = 1 ↔ t ^ 2 = (1 / Real.sqrt ((d : ℝ) + 1)) ^ 2 := by
    rw [hsq]; push_cast
    exact ⟨fun h ↦ by field_simp [hd_pos.ne']; linarith,
      fun h ↦ by have h1 : t ^ 2 * ((d : ℝ) + 1) = 1 := by rw [h, inv_mul_cancel₀ hd_pos.ne'];
                 linarith⟩
  rw [heq, sq_eq_sq_iff_eq_or_eq_neg, or_comm]

/-- **`Remark` (`main.tex` lines 216–220)**: if an `m`-stiff configuration exists on `S^d`,
then every Gauss–Gegenbauer quadrature weight `a_0(φ_j) = sphereGaussWeight d m j` is a
positive rational number. -/
theorem remark_stiff_rational_weights {m d N : ℕ} {ω : Fin N → UnitSphere d}
    (hω : IsMStiff m ω) (j : Fin m) :
    0 < gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) ∧
      (∃ q : ℚ, 0 < q ∧ gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) = (q : ℝ)) ∧
      gegenbauerZeroCoeff d (lagrangeGegenbauer d m j) = sphereGaussWeight d m j := by
  have hd : 1 ≤ d := hω.one_le_dim
  have hN : 1 ≤ N := hω.one_le_card
  have hpos := gegenbauerZeroCoeff_lagrangeGegenbauer_pos hd m j
  have hwt := gegenbauerZeroCoeff_lagrangeGegenbauer_eq_sphereGaussWeight hd m j
  obtain ⟨z, hz⟩ := hω.dualConfig_nonempty
  have hcard := (proposition_mtight hω hz).2.2.2 j
  set k : ℕ := (Finset.univ.filter (fun i : Fin N ↦
    ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      sphereGegenbauerZero d m j)).card
  have hk_pos : 0 < k := Nat.cast_pos.mp (by rw [hcard]; exact mul_pos hpos (by positivity))
  refine ⟨hpos, ⟨(k : ℚ) / (N : ℚ), div_pos (Nat.cast_pos.mpr hk_pos)
    (Nat.cast_pos.mpr (by omega)), ?_⟩, hwt⟩
  push_cast
  rw [hcard, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]

end Papers.arxiv_2301_06623

end
