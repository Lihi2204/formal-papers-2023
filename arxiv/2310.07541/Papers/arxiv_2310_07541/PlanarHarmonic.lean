/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis P. A. Papadopoulos, Timon S.
   Gutleb, Richard M. Slevinsky, Sheehan Olver, "Building Hierarchies of Semiclassical Jacobi
   Polynomials for Spectral Methods in Annuli", arXiv:2310.07541v2,
   https://arxiv.org/abs/2310.07541v2, DOI: https://doi.org/10.1137/23m160846x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import TauCeti.Analysis.Complex.Wirtinger.Radial
public import TauCeti.Analysis.MvPolynomial.Laplacian

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Harmonic Polynomials, Wirtinger Operators, and Annular Laplacian Calculus

Formalization of the planar harmonic polynomials $Y_{m,j}$, Wirtinger differential operators
$\partial$ and $\bar\partial$, polar Wirtinger representations, annular radial-monomial Wirtinger
identities (with counterexamples and repairs for two source misprints), the master radial-harmonic
planar Laplacian identity, and the generalised Zernike annular synthesis grid from
`annulus-ops.tex` (Section 4), proved under standard Lean axioms.

## Main declarations

* Coordinate bridges: `euclidToComplex`, `complexToEuclid`, `complexToEuclidLIE`.
* Planar harmonic polynomials (`eq:m2n`, `prop:jacobi-matrix-x-y`): `planarHarmonicY`,
  `planarHarmonicMvPoly`, `planarHarmonicY_zero_polar`, `planarHarmonicY_one_polar`,
  `isHomogeneous_planarHarmonicMvPoly`, `planarHarmonicMvPoly_mem_harmonicSubmodule`,
  `laplacian_planarHarmonicY`, `planarHarmonicMvPoly_two_one_mem_and_ne_zero`,
  `normSq_notMem_harmonicSubmodule_two`, `two_mul_coord_zero_mul_planarHarmonicY_succ`,
  `two_mul_coord_one_mul_planarHarmonicY_succ_one`,
  `two_mul_coord_one_mul_planarHarmonicY_succ_zero`,
  `coord_zero_mul_planarHarmonicY_zero_one`, `coord_one_mul_planarHarmonicY_zero_one`.
* Wirtinger Laplacian, polar Wirtinger formulas, and `lem:partial`:
  `four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian`,
  `four_mul_conjWirtingerDeriv_wirtingerDeriv_eq_laplacian`,
  `four_mul_re_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian`,
  `four_mul_re_conjWirtingerDeriv_wirtingerDeriv_eq_laplacian`,
  `two_mul_wirtingerDeriv_polar`, `two_mul_conjWirtingerDeriv_polar`,
  `two_mul_conjWirtingerDeriv_ne_printed_polar`, `annularTau`, `annularTauEuclid`,
  `wirtingerDeriv_annularTau`, `wirtingerDeriv_pow_succ_mul_annularTau`,
  `wirtingerDeriv_pow_mul_annularTau`,
  `wirtingerDeriv_pow_succ_mul_annularTau_eq_zpow_deriv`,
  `wirtingerDeriv_pow_mul_annularTau_eq_zpow_deriv`,
  `wirtingerDeriv_conj_pow_mul_annularTau`,
  `conjWirtingerDeriv_pow_mul_annularTau`, `conjWirtingerDeriv_conj_pow_succ_mul_annularTau`,
  `conjWirtingerDeriv_conj_pow_mul_annularTau`,
  `conjWirtingerDeriv_conj_pow_succ_mul_annularTau_eq_zpow_deriv`,
  `conjWirtingerDeriv_conj_pow_mul_annularTau_eq_zpow_deriv`,
  `conjWirtingerDeriv_conj_mul_annularTau_ne_printed_middle`.
* Radial-harmonic Laplacian (`prop:2d-lap`, `prop:2d-Lap`) and grid (`eq:zernike-grid`):
  `laplacian_planarHarmonicY_mul_eval_annularTauEuclid`, `zernikeGridRadius`, `zernikeGridAngle`,
  `zernikeGridRadius_gt_and_lt`, `zernikeGridPoint_mem_openAnnulus`,
  `zernikeGridPoint_mem_interior_openAnnulus`, `zernikeGridPoint_mem_interior_annulus`,
  `one_sub_two_mul_annularTauEuclid_zernikeGridRadius`,
  `two_mul_annularTauEuclid_zernikeGridRadius_sub_one`,
  `one_sub_two_mul_annularTauEuclid_zernikeGridRadius_rev`, `zernikeGridPoint_annulus_witness`.

## Source correspondence

`annulus-ops.tex` (`arXiv:2310.07541v2`): $Y_{m,j}$ (lines 876–885)
and coordinate recurrences (Proposition 4.8, lines 1162–1173); $\Delta = 4\partial
\bar\partial = 4\bar\partial\partial$ and polar Wirtinger formulas (lines 980–992); Lemma 4.4
(lines 993–1002); radial-harmonic Laplacian powering (Propositions 4.5 and 4.6, lines
1004–1060); Zernike synthesis grid (eqs. (4.17)–(4.18), lines 1068–1073).

## Formalization notes

* Polar $\bar\partial$ phase sign (`annulus-ops.tex`, Section 4, line 991): prints
  $\mathrm{e}^{-\mathrm{i}\theta}$ instead of $\mathrm{e}^{+\mathrm{i}\theta}$ in $2\bar\partial$;
  refuted at $g(z) = \bar z, r = 1, \theta = \pi/2$ ($2 \neq -2$) and repaired in
  `two_mul_conjWirtingerDeriv_polar`.
* Argument typo in fourth identity of Lemma 4.4 (`annulus-ops.tex`, line 1000): prints
  $\bar z^{m-1}(m f(r^2) - t r^2 f'(r^2))$ instead of $\bar z^{m-1}(m f(\tau) - t r^2 f'(\tau))$;
  refuted at $m = 1, f = \mathrm{id}, \rho = 1/2, z = 1$ ($-4/3 \neq -1/3$) and repaired in
  `conjWirtingerDeriv_conj_pow_succ_mul_annularTau` and
  `conjWirtingerDeriv_conj_pow_mul_annularTau`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Complex InnerProductSpace Laplacian
open scoped ComplexConjugate Polynomial Topology

/-! ### Coordinate bridges between `EuclideanSpace ℝ (Fin 2)` and `ℂ` -/

private lemma norm_sq_euclideanSpace_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Identifies `p = (p 0, p 1)` in `EuclideanSpace ℝ (Fin 2)` with `p 0 + p 1 * I : ℂ`. -/
def euclidToComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩
theorem euclidToComplex_def : euclidToComplex = fun p ↦ ⟨p 0, p 1⟩ := by rfl
@[grind =] theorem euclidToComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex p = ⟨p 0, p 1⟩ := by rfl
@[simp, grind =] theorem euclidToComplex_re (p : EuclideanSpace ℝ (Fin 2)) :
    (euclidToComplex p).re = p 0 := by rfl
@[simp, grind =] theorem euclidToComplex_im (p : EuclideanSpace ℝ (Fin 2)) :
    (euclidToComplex p).im = p 1 := by rfl
@[simp] theorem euclidToComplex_zero : euclidToComplex 0 = 0 := by apply Complex.ext <;> simp
@[simp] theorem euclidToComplex_vec2_zero (r : ℝ) : euclidToComplex !₂[r, 0] = (r : ℂ) := by
  apply Complex.ext <;> simp
/-- Decomposition of `euclidToComplex p` as `(p 0 : ℂ) + (p 1 : ℂ) * I`. -/
theorem euclidToComplex_eq_add_mul_I (p : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by apply Complex.ext <;> simp
/-- `euclidToComplex` preserves the Euclidean norm. -/
@[simp] theorem norm_euclidToComplex (p : EuclideanSpace ℝ (Fin 2)) :
    ‖euclidToComplex p‖ = ‖p‖ := by
  have hsq : ‖euclidToComplex p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_euclideanSpace_fin_two]; simp [sq]
  nlinarith [norm_nonneg (euclidToComplex p), norm_nonneg p]
/-- Polar-coordinate form of `euclidToComplex`: `(r cos θ, r sin θ)` maps to `r exp(θ I)`. -/
@[simp] theorem euclidToComplex_polar (r θ : ℝ) :
    euclidToComplex !₂[r * Real.cos θ, r * Real.sin θ] = r * Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;> simp

/-- Identifies `z : ℂ` with `!₂[z.re, z.im]` in `EuclideanSpace ℝ (Fin 2)`. -/
def complexToEuclid (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]
theorem complexToEuclid_def : complexToEuclid = fun z ↦ !₂[z.re, z.im] := by rfl
@[grind =] theorem complexToEuclid_apply (z : ℂ) : complexToEuclid z = !₂[z.re, z.im] := by rfl
@[simp, grind =] theorem complexToEuclid_apply_zero (z : ℂ) : complexToEuclid z 0 = z.re := by rfl
@[simp, grind =] theorem complexToEuclid_apply_one (z : ℂ) : complexToEuclid z 1 = z.im := by rfl
@[simp] theorem complexToEuclid_zero : complexToEuclid 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem complexToEuclid_ofReal (r : ℝ) : complexToEuclid (r : ℂ) = !₂[r, 0] := by
  ext i; fin_cases i <;> simp
@[simp] theorem euclidToComplex_complexToEuclid (z : ℂ) :
    euclidToComplex (complexToEuclid z) = z := by apply Complex.ext <;> simp
@[simp] theorem complexToEuclid_euclidToComplex (p : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclid (euclidToComplex p) = p := by ext i; fin_cases i <;> simp
/-- `complexToEuclid` preserves the Euclidean norm. -/
@[simp] theorem norm_complexToEuclid (z : ℂ) : ‖complexToEuclid z‖ = ‖z‖ := by
  rw [← norm_euclidToComplex, euclidToComplex_complexToEuclid]

/-- Bundled `ℝ`-linear isometry equivalence between `ℂ` and `EuclideanSpace ℝ (Fin 2)`. -/
def complexToEuclidLIE : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := complexToEuclid, invFun := euclidToComplex,
    left_inv := euclidToComplex_complexToEuclid, right_inv := complexToEuclid_euclidToComplex,
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    norm_map' := norm_complexToEuclid }
@[simp] theorem coe_complexToEuclidLIE : ⇑complexToEuclidLIE = complexToEuclid := by rfl
@[simp] theorem coe_complexToEuclidLIE_symm : ⇑complexToEuclidLIE.symm = euclidToComplex := by rfl

/-! ### Planar harmonic polynomials `Y_{m,j}` and coordinate recurrences -/

/-- The real planar harmonic polynomial `Y_{m,j}(x, y)`, equal to `Im((x + I y)^m)` for `j = 0`
and `Re((x + I y)^m)` for `j = 1`. -/
def planarHarmonicY (m : ℕ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if j = 0 then ((euclidToComplex p) ^ m).im else ((euclidToComplex p) ^ m).re
theorem planarHarmonicY_def (m : ℕ) (j : Fin 2) : planarHarmonicY m j =
    fun p ↦ if j = 0 then ((euclidToComplex p) ^ m).im else ((euclidToComplex p) ^ m).re := by rfl
@[grind =] theorem planarHarmonicY_apply (m : ℕ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY m j p =
      if j = 0 then ((euclidToComplex p) ^ m).im else ((euclidToComplex p) ^ m).re := by rfl
theorem planarHarmonicY_apply_zero (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY m 0 p = ((euclidToComplex p) ^ m).im := by rfl
theorem planarHarmonicY_apply_one (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY m 1 p = ((euclidToComplex p) ^ m).re := by rfl
@[simp, grind =] theorem planarHarmonicY_zero_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY 0 0 p = 0 := by simp [planarHarmonicY_apply]
@[simp, grind =] theorem planarHarmonicY_zero_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY 0 1 p = 1 := by simp [planarHarmonicY_apply]
@[simp, grind =] theorem planarHarmonicY_one_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY 1 0 p = p 1 := by simp [planarHarmonicY_apply]
@[simp, grind =] theorem planarHarmonicY_one_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicY 1 1 p = p 0 := by simp [planarHarmonicY_apply]
@[simp, grind =] theorem planarHarmonicY_zero_vec2_zero (m : ℕ) (r : ℝ) :
    planarHarmonicY m 0 !₂[r, 0] = 0 := by
  rw [planarHarmonicY_apply_zero, euclidToComplex_vec2_zero, ← Complex.ofReal_pow,
    Complex.ofReal_im]
@[simp, grind =] theorem planarHarmonicY_one_vec2_zero (m : ℕ) (r : ℝ) :
    planarHarmonicY m 1 !₂[r, 0] = r ^ m := by
  rw [planarHarmonicY_apply_one, euclidToComplex_vec2_zero, ← Complex.ofReal_pow,
    Complex.ofReal_re]

private lemma euclidToComplex_polar_pow (m : ℕ) (r θ : ℝ) :
    (euclidToComplex !₂[r * Real.cos θ, r * Real.sin θ]) ^ m =
      (r ^ m) • Complex.exp (Complex.ofReal (m * θ) * Complex.I) := by
  rw [euclidToComplex_polar, mul_pow, ← Complex.ofReal_pow, Complex.real_smul,
    ← Complex.exp_nat_mul]; congr 2; push_cast; ring
/-- Polar representation on the sine branch: `Y_{m,0}(r cos θ, r sin θ) = r^m sin(m θ)`. -/
theorem planarHarmonicY_zero_polar (m : ℕ) (r θ : ℝ) :
    planarHarmonicY m 0 !₂[r * Real.cos θ, r * Real.sin θ] = r ^ m * Real.sin (m * θ) := by
  rw [planarHarmonicY_apply_zero, euclidToComplex_polar_pow, Complex.smul_im,
    Complex.exp_ofReal_mul_I_im, smul_eq_mul]
/-- Polar representation on the cosine branch: `Y_{m,1}(r cos θ, r sin θ) = r^m cos(m θ)`. -/
theorem planarHarmonicY_one_polar (m : ℕ) (r θ : ℝ) :
    planarHarmonicY m 1 !₂[r * Real.cos θ, r * Real.sin θ] = r ^ m * Real.cos (m * θ) := by
  rw [planarHarmonicY_apply_one, euclidToComplex_polar_pow, Complex.smul_re,
    Complex.exp_ofReal_mul_I_re, smul_eq_mul]

/-- Formal `MvPolynomial (Fin 2) ℝ` representation of the planar harmonic polynomial `Y_{m,j}`. -/
def planarHarmonicMvPoly : ℕ → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0, j => if j = 0 then 0 else 1
  | m + 1, j => if j = 0 then
      MvPolynomial.X 0 * planarHarmonicMvPoly m 0 + MvPolynomial.X 1 * planarHarmonicMvPoly m 1
    else
      MvPolynomial.X 0 * planarHarmonicMvPoly m 1 - MvPolynomial.X 1 * planarHarmonicMvPoly m 0
theorem planarHarmonicMvPoly_def (m : ℕ) (j : Fin 2) :
    planarHarmonicMvPoly m j = match m with
      | 0 => if j = 0 then 0 else 1
      | m + 1 => if j = 0 then
          MvPolynomial.X 0 * planarHarmonicMvPoly m 0 + MvPolynomial.X 1 * planarHarmonicMvPoly m 1
        else MvPolynomial.X 0 * planarHarmonicMvPoly m 1 -
          MvPolynomial.X 1 * planarHarmonicMvPoly m 0 := by cases m <;> rfl
@[simp, grind =] theorem planarHarmonicMvPoly_zero_zero : planarHarmonicMvPoly 0 0 = 0 := by rfl
@[simp, grind =] theorem planarHarmonicMvPoly_zero_one : planarHarmonicMvPoly 0 1 = 1 := by rfl
theorem planarHarmonicMvPoly_succ_zero (m : ℕ) : planarHarmonicMvPoly (m + 1) 0 =
    MvPolynomial.X 0 * planarHarmonicMvPoly m 0 +
      MvPolynomial.X 1 * planarHarmonicMvPoly m 1 := by rfl
theorem planarHarmonicMvPoly_succ_one (m : ℕ) : planarHarmonicMvPoly (m + 1) 1 =
    MvPolynomial.X 0 * planarHarmonicMvPoly m 1 -
      MvPolynomial.X 1 * planarHarmonicMvPoly m 0 := by rfl

/-- Evaluating `planarHarmonicMvPoly m j` at `p` yields `planarHarmonicY m j p`. -/
@[simp, grind =] theorem eval_planarHarmonicMvPoly (m : ℕ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval p (planarHarmonicMvPoly m j) = planarHarmonicY m j p := by
  induction m generalizing j with
  | zero => fin_cases j <;> simp
  | succ m ih =>
    fin_cases j <;> simp [planarHarmonicMvPoly_succ_zero, planarHarmonicMvPoly_succ_one, ih 0, ih 1,
      planarHarmonicY_apply_zero, planarHarmonicY_apply_one, pow_succ']
/-- `planarHarmonicMvPoly m j` is homogeneous of degree `m`. -/
theorem isHomogeneous_planarHarmonicMvPoly (m : ℕ) (j : Fin 2) :
    (planarHarmonicMvPoly m j).IsHomogeneous m := by
  induction m generalizing j with
  | zero =>
    fin_cases j
    · exact MvPolynomial.isHomogeneous_zero (Fin 2) ℝ 0
    · exact MvPolynomial.isHomogeneous_one (Fin 2) ℝ
  | succ m ih =>
    have h0 := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)
    have h1 := MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)
    fin_cases j
    · rw [Fin.zero_eta, planarHarmonicMvPoly_succ_zero, Nat.add_comm m 1]
      exact (h0.mul (ih 0)).add (h1.mul (ih 1))
    · rw [Fin.mk_one, planarHarmonicMvPoly_succ_one, Nat.add_comm m 1, sub_eq_add_neg]
      exact (h0.mul (ih 1)).add (h1.mul (ih 0)).neg
/-- Every planar harmonic polynomial `planarHarmonicY m j` is smooth of arbitrary order `n`. -/
theorem contDiff_planarHarmonicY (m : ℕ) (j : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planarHarmonicY m j) := by
  rw [show planarHarmonicY m j =
      fun p : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval p (planarHarmonicMvPoly m j) from
    funext fun p ↦ (eval_planarHarmonicMvPoly m j p).symm]
  exact (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap (planarHarmonicMvPoly m j)).contDiff

private lemma ofReal_norm_sq_eq_mul_conj (p : EuclideanSpace ℝ (Fin 2)) :
    ((‖p‖ ^ 2 : ℝ) : ℂ) = euclidToComplex p * conj (euclidToComplex p) := by
  rw [← norm_euclidToComplex, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
private lemma two_mul_coord_zero_smul_pow_succ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (2 * p 0) • (euclidToComplex p) ^ (k + 1) =
      (euclidToComplex p) ^ (k + 2) + (‖p‖ ^ 2) • (euclidToComplex p) ^ k := by
  have hre : ((2 * p 0 : ℝ) : ℂ) = euclidToComplex p + conj (euclidToComplex p) := by
    apply Complex.ext <;> simp; ring
  rw [Complex.real_smul, Complex.real_smul, ofReal_norm_sq_eq_mul_conj, hre]; ring
private lemma two_mul_coord_one_smul_I_mul_pow_succ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (2 * p 1) • (Complex.I * (euclidToComplex p) ^ (k + 1)) =
      (euclidToComplex p) ^ (k + 2) - (‖p‖ ^ 2) • (euclidToComplex p) ^ k := by
  have him : ((2 * p 1 : ℝ) : ℂ) * Complex.I = euclidToComplex p - conj (euclidToComplex p) := by
    apply Complex.ext <;> simp; ring
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ofReal_norm_sq_eq_mul_conj, him]; ring

/-- First-coordinate recurrence: `2 x Y_{k+1,j}(x, y) = Y_{k+2,j}(x, y) + ‖p‖² Y_{k,j}(x, y)`. -/
theorem two_mul_coord_zero_mul_planarHarmonicY_succ (k : ℕ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    2 * p 0 * planarHarmonicY (k + 1) j p =
      planarHarmonicY (k + 2) j p + ‖p‖ ^ 2 * planarHarmonicY k j p := by
  have h := two_mul_coord_zero_smul_pow_succ k p
  fin_cases j
  · have him := congrArg Complex.im h
    simp only [Complex.smul_im, Complex.add_im, smul_eq_mul] at him
    simpa only [Fin.zero_eta, planarHarmonicY_apply_zero] using him
  · have hre := congrArg Complex.re h
    simp only [Complex.smul_re, Complex.add_re, smul_eq_mul] at hre
    simpa only [Fin.mk_one, planarHarmonicY_apply_one] using hre
/-- Second-coordinate recurrence (`j = 1`): `2 y Y_{k+1,1} = Y_{k+2,0} - ‖p‖² Y_{k,0}`. -/
theorem two_mul_coord_one_mul_planarHarmonicY_succ_one (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    2 * p 1 * planarHarmonicY (k + 1) 1 p =
      planarHarmonicY (k + 2) 0 p - ‖p‖ ^ 2 * planarHarmonicY k 0 p := by
  have him := congrArg Complex.im (two_mul_coord_one_smul_I_mul_pow_succ k p)
  simp only [Complex.smul_im, Complex.I_mul_im, Complex.sub_im, smul_eq_mul] at him
  simpa only [planarHarmonicY_apply_zero, planarHarmonicY_apply_one] using him
/-- Second-coordinate recurrence (`j = 0`): `2 y Y_{k+1,0} = ‖p‖² Y_{k,1} - Y_{k+2,1}`. -/
theorem two_mul_coord_one_mul_planarHarmonicY_succ_zero (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    2 * p 1 * planarHarmonicY (k + 1) 0 p =
      ‖p‖ ^ 2 * planarHarmonicY k 1 p - planarHarmonicY (k + 2) 1 p := by
  have hre := congrArg Complex.re (two_mul_coord_one_smul_I_mul_pow_succ k p)
  simp only [Complex.smul_re, Complex.I_mul_re, Complex.sub_re, smul_eq_mul] at hre
  rw [planarHarmonicY_apply_zero, planarHarmonicY_apply_one, planarHarmonicY_apply_one]; linarith
/-- Degree-zero first-coordinate multiplication identity: `x Y_{0,1}(x, y) = Y_{1,1}(x, y)`. -/
theorem coord_zero_mul_planarHarmonicY_zero_one (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 * planarHarmonicY 0 1 p = planarHarmonicY 1 1 p := by simp
/-- Degree-zero second-coordinate multiplication identity: `y Y_{0,1}(x, y) = Y_{1,0}(x, y)`. -/
theorem coord_one_mul_planarHarmonicY_zero_one (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 * planarHarmonicY 0 1 p = planarHarmonicY 1 0 p := by simp

/-! ### Wirtinger operators and the planar Laplacian -/

private lemma hasFDerivAt_wirtingerDeriv_apply {g : ℂ → ℂ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g z) (u : ℂ) :
    HasFDerivAt (fun y ↦ TauCeti.wirtingerDeriv g y u)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) z).flip u -
        Complex.I • (fderiv ℝ (fderiv ℝ g) z).flip (Complex.I • u))) z := by
  have hD := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u) z)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply _ y u) |>.congr_fderiv (by ext; simp)
private lemma wirtingerDeriv_const_smul {g : ℂ → ℂ} {z : ℂ} (c : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ c * g w) z 1 = c * TauCeti.wirtingerDeriv g z 1 := by
  rw [show (fun w ↦ c * g w) = c • g from rfl, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, fderiv_const_smul_field c]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]; ring
/-- On `ℂ`, `4 ∂ \bar∂ g = Δ g` for any `C²` complex-valued function `g` at `z`. -/
theorem four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian {g : ℂ → ℂ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g z) :
    4 * TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv g w 1) z 1 = Δ g z := by
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  rw [TauCeti.wirtingerDeriv_apply, (hg.hasFDerivAt_conjWirtingerDeriv_apply 1).fderiv,
    congrFun (laplacian_eq_iteratedFDeriv_complexPlane g) z, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsymm Complex.I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I)) * Complex.I_sq
/-- On `ℂ`, `4 \bar∂ ∂ g = Δ g` for any `C²` complex-valued function `g` at `z`. -/
theorem four_mul_conjWirtingerDeriv_wirtingerDeriv_eq_laplacian {g : ℂ → ℂ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g z) :
    4 * TauCeti.conjWirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv g w 1) z 1 = Δ g z := by
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  rw [TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_wirtingerDeriv_apply hg 1).fderiv,
    congrFun (laplacian_eq_iteratedFDeriv_complexPlane g) z, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsymm Complex.I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I)) * Complex.I_sq

private lemma contDiffAt_and_laplacian_ofReal_comp_complexToEuclid
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u (complexToEuclid z)) :
    ContDiffAt ℝ 2 (fun w ↦ (u (complexToEuclid w) : ℂ)) z ∧
      Δ (fun w ↦ (u (complexToEuclid w) : ℂ)) z = ((Δ u (complexToEuclid z) : ℝ) : ℂ) := by
  let uC : ℂ → ℝ := u ∘ complexToEuclidLIE
  have huC : ContDiffAt ℝ 2 uC z :=
    hu.comp z complexToEuclidLIE.toContinuousLinearEquiv.contDiff.contDiffAt
  have hfn : (fun w ↦ (u (complexToEuclid w) : ℂ)) = Complex.ofRealCLM ∘ uC := rfl
  refine ⟨hfn ▸ Complex.ofRealCLM.contDiff.contDiffAt.comp z huC, ?_⟩
  rw [hfn, huC.laplacian_CLM_comp_left, Function.comp_apply,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right complexToEuclidLIE u) z]; rfl
/-- Planar Laplacian factorization `Δ u = 4 Re(∂ \bar∂ u)` for `C²` `u` at `complexToEuclid z`. -/
theorem four_mul_re_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u (complexToEuclid z)) :
    4 * (TauCeti.wirtingerDeriv
      (fun ζ ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (u (complexToEuclid w) : ℂ)) ζ 1) z 1).re =
      Δ u (complexToEuclid z) := by
  rcases contDiffAt_and_laplacian_ofReal_comp_complexToEuclid hu with ⟨hg, hΔ⟩
  have hre := congrArg Complex.re
    ((four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hg).trans hΔ)
  rw [Complex.mul_re, Complex.ofReal_re] at hre; simpa using hre
/-- Planar Laplacian factorization `Δ u = 4 Re(\bar∂ ∂ u)` for `C²` `u` at `complexToEuclid z`. -/
theorem four_mul_re_conjWirtingerDeriv_wirtingerDeriv_eq_laplacian
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u (complexToEuclid z)) :
    4 * (TauCeti.conjWirtingerDeriv
      (fun ζ ↦ TauCeti.wirtingerDeriv (fun w ↦ (u (complexToEuclid w) : ℂ)) ζ 1) z 1).re =
      Δ u (complexToEuclid z) := by
  rcases contDiffAt_and_laplacian_ofReal_comp_complexToEuclid hu with ⟨hg, hΔ⟩
  have hre := congrArg Complex.re
    ((four_mul_conjWirtingerDeriv_wirtingerDeriv_eq_laplacian hg).trans hΔ)
  rw [Complex.mul_re, Complex.ofReal_re] at hre; simpa using hre

/-! ### Polar Wirtinger formulas and phase-sign discrepancy counterexample -/

private lemma polar_deriv_relations {g : ℂ → ℂ} {r θ : ℝ} (hr : r ≠ 0)
    (hg : DifferentiableAt ℝ g (r * Complex.exp (θ * Complex.I))) :
    let e := Complex.exp (θ * Complex.I); let e' := Complex.exp (-(θ * Complex.I))
    let z := (r : ℂ) * e
    deriv (fun s : ℝ ↦ g (s * e)) r =
        e * TauCeti.wirtingerDeriv g z 1 + e' * TauCeti.conjWirtingerDeriv g z 1 ∧
      (Complex.I / r) * deriv (fun φ : ℝ ↦ g (r * Complex.exp (φ * Complex.I))) θ =
        Complex.I * (Complex.I * e * TauCeti.wirtingerDeriv g z 1 -
          Complex.I * e' * TauCeti.conjWirtingerDeriv g z 1) := by
  dsimp only; set e := Complex.exp (θ * Complex.I)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hconj : conj e = Complex.exp (-(θ * Complex.I)) := by rw [← Complex.exp_conj]; simp
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * e) e r := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt.mul_const e
  have hφ0 : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt.mul_const Complex.I
  have hDr : deriv (fun s : ℝ ↦ g (s * e)) r = fderiv ℝ g (r * e) e :=
    (hg.hasFDerivAt.comp_hasDerivAt r hs).deriv
  have hDθ : deriv (fun φ : ℝ ↦ g (r * Complex.exp (φ * Complex.I))) θ =
      fderiv ℝ g (r * e) ((r : ℂ) * (e * Complex.I)) :=
    (hg.hasFDerivAt.comp_hasDerivAt θ ((hφ0.cexp).const_mul (r : ℂ))).deriv
  refine ⟨?_, ?_⟩
  · rw [hDr, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv, hconj]
    simp [smul_eq_mul]
  · have hDθ' : deriv (fun φ : ℝ ↦ g (r * Complex.exp (φ * Complex.I))) θ =
        (r : ℂ) * (Complex.I * e * TauCeti.wirtingerDeriv g (r * e) 1 -
          Complex.I * Complex.exp (-(θ * Complex.I)) * TauCeti.conjWirtingerDeriv g (r * e) 1) := by
      rw [hDθ, show (r : ℂ) * (e * Complex.I) = r • (Complex.I * e) by rw [Complex.real_smul]; ring,
        map_smul, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
        Complex.real_smul, map_mul, Complex.conj_I, hconj]; simp only [smul_eq_mul]; ring
    rw [hDθ']; field_simp [hrC]
/-- Polar representation: `2 ∂g(r exp(θ I)) = exp(-θ I) (∂_r g - (I / r) ∂_θ g)` (`r ≠ 0`). -/
theorem two_mul_wirtingerDeriv_polar {g : ℂ → ℂ} {r θ : ℝ} (hr : r ≠ 0)
    (hg : DifferentiableAt ℝ g (r * Complex.exp (θ * Complex.I))) :
    2 * TauCeti.wirtingerDeriv g (r * Complex.exp (θ * Complex.I)) 1 =
      Complex.exp (-(θ * Complex.I)) * (deriv (fun s : ℝ ↦ g (s * Complex.exp (θ * Complex.I))) r -
        (Complex.I / r) * deriv (fun φ : ℝ ↦ g (r * Complex.exp (φ * Complex.I))) θ) := by
  rcases polar_deriv_relations hr hg with ⟨hDr, hDθ⟩
  set e := Complex.exp (θ * I); set e' := Complex.exp (-(θ * I)); set z := (r : ℂ) * e
  have hexp : e' * e = 1 := by dsimp [e, e']; rw [← Complex.exp_add]; simp
  rw [hDr, hDθ]; linear_combination (-2 * TauCeti.wirtingerDeriv g z 1) * hexp +
    (e' * TauCeti.wirtingerDeriv g z 1 * e - e' * e' * TauCeti.conjWirtingerDeriv g z 1) *
      Complex.I_sq
/-- Repaired polar `2 \bar∂g(r exp(θ I)) = exp(θ I) (∂_r g + (I / r) ∂_θ g)` (`r ≠ 0`). -/
theorem two_mul_conjWirtingerDeriv_polar {g : ℂ → ℂ} {r θ : ℝ} (hr : r ≠ 0)
    (hg : DifferentiableAt ℝ g (r * Complex.exp (θ * Complex.I))) :
    2 * TauCeti.conjWirtingerDeriv g (r * Complex.exp (θ * Complex.I)) 1 =
      Complex.exp (θ * Complex.I) * (deriv (fun s : ℝ ↦ g (s * Complex.exp (θ * Complex.I))) r +
        (Complex.I / r) * deriv (fun φ : ℝ ↦ g (r * Complex.exp (φ * Complex.I))) θ) := by
  rcases polar_deriv_relations hr hg with ⟨hDr, hDθ⟩
  set e := Complex.exp (θ * I); set e' := Complex.exp (-(θ * I)); set z := (r : ℂ) * e
  have hexp : e * e' = 1 := by dsimp [e, e']; rw [← Complex.exp_add]; simp
  rw [hDr, hDθ]; linear_combination (-2 * TauCeti.conjWirtingerDeriv g z 1) * hexp +
    (-e * e * TauCeti.wirtingerDeriv g z 1 + e * e' * TauCeti.conjWirtingerDeriv g z 1) *
      Complex.I_sq
/-- At `z = I`, twice the conjugate Wirtinger derivative of `z ↦ conj z` equals `2`. -/
theorem two_mul_conjWirtingerDeriv_conj_I :
    2 * TauCeti.conjWirtingerDeriv (starRingEnd ℂ) Complex.I 1 = 2 := by
  have hf : fderiv ℝ (starRingEnd ℂ) Complex.I =
      (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, hf]; apply Complex.ext <;> simp; norm_num
/-- Counterexample refuting the printed `exp(-I θ)` phase factor in the polar `2 \bar∂` formula:
at `g = starRingEnd ℂ, r = 1, θ = π / 2` (`z = I`), `2 \bar∂g(I) = 2` vs printed `-2`. -/
theorem two_mul_conjWirtingerDeriv_ne_printed_polar :
    let r : ℝ := 1; let θ : ℝ := Real.pi / 2; let z : ℂ := r * Complex.exp (θ * Complex.I)
    let printed : ℂ := Complex.exp (-(θ * Complex.I)) *
      (deriv (fun s : ℝ ↦ starRingEnd ℂ (s * Complex.exp (θ * Complex.I))) r +
        (Complex.I / r) * deriv (fun φ : ℝ ↦ starRingEnd ℂ (r * Complex.exp (φ * Complex.I))) θ)
    r ≠ 0 ∧ DifferentiableAt ℝ (starRingEnd ℂ) z ∧
      2 * TauCeti.conjWirtingerDeriv (starRingEnd ℂ) z 1 = 2 ∧ printed = -2 ∧
      2 * TauCeti.conjWirtingerDeriv (starRingEnd ℂ) z 1 ≠ printed := by
  dsimp only
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    apply Complex.ext <;> simp
  have hz : (1 : ℝ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [hexp, Complex.ofReal_one, one_mul]
  have hdiff : DifferentiableAt ℝ (starRingEnd ℂ)
      ((1 : ℝ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiableAt
  have hrep := two_mul_conjWirtingerDeriv_polar one_ne_zero hdiff
  rw [hz, two_mul_conjWirtingerDeriv_conj_I] at hrep
  have hneg : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
      -Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by rw [Complex.exp_neg, hexp, inv_I]
  have hprinted : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
      (deriv (fun s : ℝ ↦ starRingEnd ℂ (s * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I))) 1 +
        (Complex.I / (1 : ℝ)) * deriv (fun φ : ℝ ↦
          starRingEnd ℂ ((1 : ℝ) * Complex.exp (φ * Complex.I))) (Real.pi / 2)) = -2 := by
    rw [hneg, neg_mul, ← hrep]
  refine ⟨one_ne_zero, hdiff, by rw [hz, two_mul_conjWirtingerDeriv_conj_I], hprinted, ?_⟩
  rw [hz, two_mul_conjWirtingerDeriv_conj_I, hprinted]; norm_num

/-! ### Annular radial coordinate and radial-monomial Wirtinger calculus -/

/-- The annular radial coordinate `τ(z) = (1 - ‖z‖²) / (1 - ρ²)` on `ℂ`. -/
def annularTau (ρ : ℝ) (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / (1 - ρ ^ 2)
theorem annularTau_def (ρ : ℝ) : annularTau ρ = fun z ↦ (1 - ‖z‖ ^ 2) / (1 - ρ ^ 2) := by rfl
@[simp, grind =] theorem annularTau_apply (ρ : ℝ) (z : ℂ) :
    annularTau ρ z = (1 - ‖z‖ ^ 2) / (1 - ρ ^ 2) := by rfl
/-- The annular radial coordinate `τ(p) = (1 - ‖p‖²) / (1 - ρ²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def annularTauEuclid (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 - ‖p‖ ^ 2) / (1 - ρ ^ 2)
theorem annularTauEuclid_def (ρ : ℝ) :
    annularTauEuclid ρ = fun p ↦ (1 - ‖p‖ ^ 2) / (1 - ρ ^ 2) := by rfl
@[simp, grind =] theorem annularTauEuclid_apply (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    annularTauEuclid ρ p = (1 - ‖p‖ ^ 2) / (1 - ρ ^ 2) := by rfl
theorem annularTau_euclidToComplex (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    annularTau ρ (euclidToComplex p) = annularTauEuclid ρ p := by simp
theorem annularTauEuclid_complexToEuclid (ρ : ℝ) (z : ℂ) :
    annularTauEuclid ρ (complexToEuclid z) = annularTau ρ z := by simp
private lemma fderiv_conj_comp (G : ℂ → ℂ) (z : ℂ) : fderiv ℝ (fun w ↦ conj (G w)) z =
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ G z) :=
  (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).comp_fderiv
private lemma wirtingerDeriv_conj_comp_apply_one (G : ℂ → ℂ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (G w)) z 1 = conj (TauCeti.conjWirtingerDeriv G z 1) := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_conj_comp]
  apply Complex.ext <;> simp [sub_eq_add_neg]
private lemma conjWirtingerDeriv_conj_comp_apply_one (G : ℂ → ℂ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ conj (G w)) z 1 = conj (TauCeti.wirtingerDeriv G z 1) := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, fderiv_conj_comp]
  apply Complex.ext <;> simp [sub_eq_add_neg]
private lemma hasDerivAt_annularProfile {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    HasDerivAt (fun s : ℝ ↦ f ((1 - s) / (1 - ρ ^ 2))) (-(1 - ρ ^ 2)⁻¹ * f') (‖z‖ ^ 2) := by
  have haff : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 - ρ ^ 2)) (-(1 - ρ ^ 2)⁻¹) (‖z‖ ^ 2) :=
    ((((hasDerivAt_id (‖z‖ ^ 2)).const_sub 1).mul_const (1 - ρ ^ 2)⁻¹).congr_of_eventuallyEq
      (.of_forall fun s ↦ (div_eq_mul_inv (1 - s) (1 - ρ ^ 2)).symm)).congr_deriv (by ring)
  exact (hf.comp (‖z‖ ^ 2) haff).congr_deriv (by ring)
/-- Radial Wirtinger derivative (`m = 0`): `∂(f(τ(w)))(z) = -(1 - ρ²)⁻¹ conj(z) f'(τ(z))`. -/
theorem wirtingerDeriv_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ}
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ (f (annularTau ρ w) : ℂ)) z 1 =
      -(((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * conj z * (f' : ℂ) := by
  have hconj := TauCeti.conjWirtingerDeriv_ofReal_comp_norm_sq_apply_one
    (hasDerivAt_annularProfile hf)
  rw [show TauCeti.wirtingerDeriv (fun w ↦ (f (annularTau ρ w) : ℂ)) z 1 =
      conj (TauCeti.conjWirtingerDeriv (fun w ↦ (f (annularTau ρ w) : ℂ)) z 1) by
    rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, conj_conj]]
  simpa [annularTau_apply, mul_assoc, mul_comm, mul_left_comm] using congrArg conj hconj
/-- Conjugate Wirtinger derivative: `\bar∂(w^m f(τ(w)))(z) = -(1 - ρ²)⁻¹ z^(m+1) f'(τ(z))`. -/
theorem conjWirtingerDeriv_pow_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (m : ℕ)
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ w ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      -(((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * z ^ (m + 1) * (f' : ℂ) := by
  have h := TauCeti.conjWirtingerDeriv_pow_mul_ofReal_comp_norm_sq_apply_one m
    (hasDerivAt_annularProfile hf)
  simpa only [annularTau_apply, Complex.ofReal_mul, Complex.ofReal_neg, pow_succ] using
    h.trans (by push_cast; ring)
/-- Wirtinger derivative: `∂((conj w)^m f(τ(w)))(z) = -(1 - ρ²)⁻¹ (conj z)^(m+1) f'(τ(z))`. -/
theorem wirtingerDeriv_conj_pow_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (m : ℕ)
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      -(((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * (conj z) ^ (m + 1) * (f' : ℂ) := by
  rw [show (fun w : ℂ ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) =
      fun w ↦ conj (w ^ m * (f (annularTau ρ w) : ℂ)) by ext w; simp,
    wirtingerDeriv_conj_comp_apply_one, conjWirtingerDeriv_pow_mul_annularTau m hf]; simp
/-- `∂(w^(k+1) f(τ(w)))(z) = z^k ((k + 1) f(τ(z)) - (1 - ρ²)⁻¹ ‖z‖² f'(τ(z)))`. -/
theorem wirtingerDeriv_pow_succ_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (k : ℕ)
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ w ^ (k + 1) * (f (annularTau ρ w) : ℂ)) z 1 =
      z ^ k * ((((k : ℝ) + 1) * f (annularTau ρ z) - (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 * f' : ℝ) : ℂ) := by
  have hpC : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (k + 1)) z := differentiableAt_id.pow (k + 1)
  have hgR : DifferentiableAt ℝ (fun w : ℂ ↦ (f (annularTau ρ w) : ℂ)) z :=
    (TauCeti.hasFDerivAt_ofReal_comp_norm_sq (hasDerivAt_annularProfile hf)).differentiableAt
  have hp_wirt : TauCeti.wirtingerDeriv (fun w : ℂ ↦ w ^ (k + 1)) z 1 = ((k : ℂ) + 1) * z ^ k := by
    rw [hpC.wirtingerDeriv_eq_fderiv, (hasStrictFDerivAt_pow (x := z) (k + 1)).hasFDerivAt.fderiv]
    simp
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (fun w : ℂ ↦ w ^ (k + 1) * (f (annularTau ρ w) : ℂ)) =
        fun w ↦ w ^ (k + 1) • (f (annularTau ρ w) : ℂ) from rfl,
    TauCeti.wirtingerDeriv_smul_apply (hpC.restrictScalars ℝ) hgR 1,
    wirtingerDeriv_annularTau hf, hp_wirt]
  simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]; rw [pow_succ, ← hzz]; ring
/-- Repaired `\bar∂((conj w)^(k+1) f(τ)) = (conj z)^k ((k + 1) f(τ) - (1 - ρ²)⁻¹ ‖z‖² f'(τ))`. -/
theorem conjWirtingerDeriv_conj_pow_succ_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (k : ℕ)
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ (k + 1) * (f (annularTau ρ w) : ℂ)) z 1 =
      (conj z) ^ k * ((((k : ℝ) + 1) * f (annularTau ρ z) -
        (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 * f' : ℝ) : ℂ) := by
  rw [show (fun w : ℂ ↦ (conj w) ^ (k + 1) * (f (annularTau ρ w) : ℂ)) =
      fun w ↦ conj (w ^ (k + 1) * (f (annularTau ρ w) : ℂ)) by ext w; simp,
    conjWirtingerDeriv_conj_comp_apply_one, wirtingerDeriv_pow_succ_mul_annularTau k hf]; simp
private lemma zpow_deriv_annularTau_factor {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (k : ℕ)
    (hρ : ρ ^ 2 ≠ 1) (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    ((((k : ℝ) + 1) * f (annularTau ρ z) - (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 * f' : ℝ) : ℂ) =
      ((annularTau ρ z - (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) ^ (-(k : ℤ)) *
        ((deriv (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ (k + 1) * f τ) (annularTau ρ z) : ℝ) : ℂ) := by
  set t : ℝ := (1 - ρ ^ 2)⁻¹; set τ₀ : ℝ := annularTau ρ z
  have hτ_sub : τ₀ - t = -t * ‖z‖ ^ 2 := by dsimp [τ₀, t, annularTau]; rw [div_eq_mul_inv]; ring
  have hτ_ne : τ₀ - t ≠ 0 := by
    rw [hτ_sub]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ.symm)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hpow_deriv : HasDerivAt (fun τ : ℝ ↦ (τ - t) ^ (k + 1)) (((k : ℝ) + 1) * (τ₀ - t) ^ k) τ₀ :=
    (((hasDerivAt_id τ₀).sub_const t).fun_pow (k + 1)).congr_deriv
      (by dsimp only [id_eq]; push_cast; ring)
  have hprod : deriv (fun τ : ℝ ↦ (τ - t) ^ (k + 1) * f τ) τ₀ =
      (τ₀ - t) ^ k * (((k : ℝ) + 1) * f τ₀ - t * ‖z‖ ^ 2 * f') := by
    rw [(hpow_deriv.fun_mul hf).deriv, pow_succ, hτ_sub]; ring
  have hzpow : ((τ₀ - t : ℝ) : ℂ) ^ (-(k : ℤ)) * ((τ₀ - t : ℝ) : ℂ) ^ k = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hτ_ne), neg_add_cancel, zpow_zero]
  rw [hprod, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, hzpow, one_mul]
/-- Factored `(τ - t)` derivative form of `∂(w^(k+1) f(τ(w)))(z)` (`ρ² ≠ 1`, `z ≠ 0`). -/
theorem wirtingerDeriv_pow_succ_mul_annularTau_eq_zpow_deriv {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ}
    (k : ℕ) (hρ : ρ ^ 2 ≠ 1) (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ w ^ (k + 1) * (f (annularTau ρ w) : ℂ)) z 1 =
      z ^ k * ((annularTau ρ z - (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) ^ (-(k : ℤ)) *
        ((deriv (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ (k + 1) * f τ) (annularTau ρ z) : ℝ) : ℂ) := by
  rw [wirtingerDeriv_pow_succ_mul_annularTau k hf, zpow_deriv_annularTau_factor k hρ hz hf,
    mul_assoc]
/-- Factored `(τ - t)` derivative form of `\bar∂((conj w)^(k+1) f(τ(w)))(z)` (`ρ² ≠ 1`, `z ≠ 0`). -/
theorem conjWirtingerDeriv_conj_pow_succ_mul_annularTau_eq_zpow_deriv {f : ℝ → ℝ} {f' ρ : ℝ}
    {z : ℂ} (k : ℕ) (hρ : ρ ^ 2 ≠ 1) (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ (k + 1) * (f (annularTau ρ w) : ℂ)) z 1 =
      (conj z) ^ k * ((annularTau ρ z - (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) ^ (-(k : ℤ)) *
        ((deriv (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ (k + 1) * f τ) (annularTau ρ z) : ℝ) : ℂ) := by
  rw [conjWirtingerDeriv_conj_pow_succ_mul_annularTau k hf,
    zpow_deriv_annularTau_factor k hρ hz hf, mul_assoc]
/-- Unified `∂(w^m f(τ(w)))(z) = z^(m-1) (m f(τ(z)) - (1 - ρ²)⁻¹ ‖z‖² f'(τ(z)))` (`z ≠ 0`). -/
theorem wirtingerDeriv_pow_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (m : ℕ) (hz : z ≠ 0)
    (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ w ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      z ^ ((m : ℤ) - 1) *
        (((m : ℝ) * f (annularTau ρ z) - (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 * f' : ℝ) : ℂ) := by
  cases m with
  | zero =>
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinv : z⁻¹ * ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z := by
      rw [← hzz, inv_mul_cancel_left₀ hz]
    have h1 : (fun w ↦ w ^ 0 * (f (annularTau ρ w) : ℂ)) = fun w ↦ (f (annularTau ρ w) : ℂ) := by
      ext w; simp
    rw [h1, wirtingerDeriv_annularTau hf, ← hinv]
    simp only [Nat.cast_zero, zero_sub, zpow_neg_one, zero_mul,
      Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  | succ k =>
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      wirtingerDeriv_pow_succ_mul_annularTau k hf
/-- Unified repaired `\bar∂((conj w)^m f(τ)) = (conj z)^(m-1) (m f(τ) - (1 - ρ²)⁻¹ ‖z‖² f')`. -/
theorem conjWirtingerDeriv_conj_pow_mul_annularTau {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (m : ℕ)
    (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      (conj z) ^ ((m : ℤ) - 1) *
        (((m : ℝ) * f (annularTau ρ z) - (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 * f' : ℝ) : ℂ) := by
  rw [show (fun w : ℂ ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) =
      fun w ↦ conj (w ^ m * (f (annularTau ρ w) : ℂ)) by ext w; simp,
    conjWirtingerDeriv_conj_comp_apply_one, wirtingerDeriv_pow_mul_annularTau m hz hf]; simp
/-- Unified factored `(τ - t)` derivative form of `∂(w^m f(τ(w)))(z)` (`ρ² ≠ 1`, `z ≠ 0`). -/
theorem wirtingerDeriv_pow_mul_annularTau_eq_zpow_deriv {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ} (m : ℕ)
    (hρ : ρ ^ 2 ≠ 1) (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.wirtingerDeriv (fun w ↦ w ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      z ^ ((m : ℤ) - 1) * ((annularTau ρ z - (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 - (m : ℤ)) *
        ((deriv (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ m * f τ) (annularTau ρ z) : ℝ) : ℂ) := by
  cases m with
  | zero =>
    have hτ_sub : annularTau ρ z - (1 - ρ ^ 2)⁻¹ = -(1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
      simp only [annularTau_apply, div_eq_mul_inv]; ring
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinv : z⁻¹ * ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z := by
      rw [← hzz, inv_mul_cancel_left₀ hz]
    have h1 : (fun w ↦ w ^ 0 * (f (annularTau ρ w) : ℂ)) = fun w ↦ (f (annularTau ρ w) : ℂ) := by
      ext w; simp
    have h2 : (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ 0 * f τ) = f := by ext τ; simp
    rw [h1, wirtingerDeriv_annularTau hf, h2, hf.deriv, hτ_sub, ← hinv]
    simp only [Nat.cast_zero, zero_sub, sub_zero, zpow_neg_one, zpow_one,
      Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  | succ k =>
    have hexp : (1 : ℤ) - ↑(k + 1) = -(k : ℤ) := by omega
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hexp] using
      wirtingerDeriv_pow_succ_mul_annularTau_eq_zpow_deriv k hρ hz hf
/-- Unified factored `(τ - t)` derivative form of `\bar∂((conj w)^m f(τ(w)))(z)` (`z ≠ 0`). -/
theorem conjWirtingerDeriv_conj_pow_mul_annularTau_eq_zpow_deriv {f : ℝ → ℝ} {f' ρ : ℝ} {z : ℂ}
    (m : ℕ) (hρ : ρ ^ 2 ≠ 1) (hz : z ≠ 0) (hf : HasDerivAt f f' (annularTau ρ z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) z 1 =
      (conj z) ^ ((m : ℤ) - 1) * ((annularTau ρ z - (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) ^ (1 - (m : ℤ)) *
        ((deriv (fun τ : ℝ ↦ (τ - (1 - ρ ^ 2)⁻¹) ^ m * f τ) (annularTau ρ z) : ℝ) : ℂ) := by
  rw [show (fun w : ℂ ↦ (conj w) ^ m * (f (annularTau ρ w) : ℂ)) =
      fun w ↦ conj (w ^ m * (f (annularTau ρ w) : ℂ)) by ext w; simp,
    conjWirtingerDeriv_conj_comp_apply_one,
    wirtingerDeriv_pow_mul_annularTau_eq_zpow_deriv m hρ hz hf]; simp
/-- Counterexample refuting the printed `(conj z)^(m-1) (m f(r²) - t r² f'(r²))` middle expression
at `m = 1, f = id, ρ = 1 / 2, z = 1`: actual `-4 / 3 ≠ -1 / 3`. -/
theorem conjWirtingerDeriv_conj_mul_annularTau_ne_printed_middle :
    let ρ : ℝ := 1 / 2; let t : ℝ := (1 - ρ ^ 2)⁻¹; let f : ℝ → ℝ := id; let z : ℂ := 1
    let printed : ℂ :=
      (conj z) ^ 0 * (((1 : ℝ) * f (‖z‖ ^ 2) - t * ‖z‖ ^ 2 * deriv f (‖z‖ ^ 2) : ℝ) : ℂ)
    ρ ^ 2 ≠ 1 ∧ z ≠ 0 ∧ HasDerivAt f 1 (annularTau ρ z) ∧
      TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ 1 * (f (annularTau ρ w) : ℂ)) z 1 =
        -(4 / 3 : ℂ) ∧ printed = -(1 / 3 : ℂ) ∧
      TauCeti.conjWirtingerDeriv (fun w ↦ (conj w) ^ 1 * (f (annularTau ρ w) : ℂ)) z 1 ≠
        printed := by
  dsimp only
  have hderiv : HasDerivAt (id : ℝ → ℝ) 1 (annularTau (1 / 2) 1) := hasDerivAt_id _
  have hactual : TauCeti.conjWirtingerDeriv
      (fun w ↦ (conj w) ^ 1 * ((id : ℝ → ℝ) (annularTau (1 / 2) w) : ℂ)) 1 1 = -(4 / 3 : ℂ) := by
    rw [conjWirtingerDeriv_conj_pow_succ_mul_annularTau 0 hderiv]; norm_num [annularTau_apply]
  have hprinted : (conj (1 : ℂ)) ^ 0 * (((1 : ℝ) * (id : ℝ → ℝ) (‖(1 : ℂ)‖ ^ 2) -
      (1 - (1 / 2 : ℝ) ^ 2)⁻¹ * ‖(1 : ℂ)‖ ^ 2 * deriv (id : ℝ → ℝ) (‖(1 : ℂ)‖ ^ 2) : ℝ) : ℂ) =
      -(1 / 3 : ℂ) := by rw [deriv_id]; norm_num
  refine ⟨by norm_num, one_ne_zero, hderiv, hactual, hprinted, ?_⟩
  rw [hactual, hprinted]; norm_num

/-! ### Master radial-harmonic planar Laplacian identity and harmonicity corollaries -/

private lemma clm_planarHarmonicY_mul_ofReal (m : ℕ) (j : Fin 2)
    (q : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (if j = 0 then Complex.imCLM else Complex.reCLM) ((euclidToComplex q) ^ m * (c : ℂ)) =
      planarHarmonicY m j q * c := by
  fin_cases j <;> simp [planarHarmonicY_apply_zero, planarHarmonicY_apply_one]
/-- Master radial-harmonic planar Laplacian identity on `ℝ²`: for every polynomial `P : ℝ[X]`,
parameter `ρ : ℝ` with `t = (1 - ρ²)⁻¹`, angular degree `m : ℕ`, branch `j : Fin 2`, and point
`p : EuclideanSpace ℝ (Fin 2)`,
`Δ(q ↦ Y_{m,j}(q) P(τ(q)))(p) = 4 t Y_{m,j}(p) (-(m + 1) P' + (t - X) P'')(τ(p))`. -/
theorem laplacian_planarHarmonicY_mul_eval_annularTauEuclid (P : ℝ[X]) (ρ : ℝ) (m : ℕ)
    (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ planarHarmonicY m j q * P.eval (annularTauEuclid ρ q))
        p =
      4 * (1 - ρ ^ 2)⁻¹ * planarHarmonicY m j p *
        (-(Polynomial.C ((m : ℝ) + 1)) * P.derivative +
          (Polynomial.C (1 - ρ ^ 2)⁻¹ - Polynomial.X) * P.derivative.derivative).eval
            (annularTauEuclid ρ p) := by
  set t : ℝ := (1 - ρ ^ 2)⁻¹
  let G : ℂ → ℂ := fun w ↦ w ^ m * ((P.eval (annularTau ρ w) : ℝ) : ℂ)
  have hP_smooth : ContDiff ℝ 2 (fun τ : ℝ ↦ P.eval τ) := by simpa using P.contDiff_aeval (𝕜 := ℝ) 2
  have hC_smooth : ContDiff ℝ 2 (fun s : ℝ ↦ P.eval ((1 - s) / (1 - ρ ^ 2))) :=
    hP_smooth.comp ((contDiff_const.sub contDiff_id).div_const (1 - ρ ^ 2))
  have hG_smooth : ∀ z : ℂ, ContDiffAt ℝ 2 G z := fun z ↦
    TauCeti.contDiffAt_pow_mul_ofReal_comp_norm_sq m hC_smooth.contDiffAt
  have hdbar : (fun w ↦ TauCeti.conjWirtingerDeriv G w 1) =
      fun w ↦ (-(t : ℂ)) * (w ^ (m + 1) * ((P.derivative.eval (annularTau ρ w) : ℝ) : ℂ)) := by
    ext w
    have h := conjWirtingerDeriv_pow_mul_annularTau m (P.hasDerivAt (annularTau ρ w))
    simpa only [G, t] using h.trans (by ring)
  set z : ℂ := euclidToComplex p
  have hlapG : Δ G z = z ^ m *
      ((4 * t * (-(Polynomial.C ((m : ℝ) + 1)) * P.derivative +
        (Polynomial.C t - Polynomial.X) * P.derivative.derivative).eval
          (annularTau ρ z) : ℝ) : ℂ) := by
    rw [← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian (hG_smooth z), hdbar,
      wirtingerDeriv_const_smul,
      wirtingerDeriv_pow_succ_mul_annularTau m (P.derivative.hasDerivAt (annularTau ρ z))]
    have hτ : (1 - ρ ^ 2)⁻¹ * ‖z‖ ^ 2 = t - annularTau ρ z := by
      simp only [t, annularTau_apply, div_eq_mul_inv]; ring
    rw [hτ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]; push_cast; ring
  let L : ℂ →L[ℝ] ℝ := if j = 0 then Complex.imCLM else Complex.reCLM
  have hfn : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        planarHarmonicY m j q * P.eval (annularTauEuclid ρ q)) =
      (L ∘ G) ∘ complexToEuclidLIE.symm := by
    ext q
    simpa only [Function.comp_apply, coe_complexToEuclidLIE_symm, L, G,
      annularTau_euclidToComplex] using
      (clm_planarHarmonicY_mul_ofReal m j q (P.eval (annularTauEuclid ρ q))).symm
  rw [hfn,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right complexToEuclidLIE.symm (L ∘ G)) p,
    Function.comp_apply, coe_complexToEuclidLIE_symm, (hG_smooth z).laplacian_CLM_comp_left,
    Function.comp_apply, hlapG]
  dsimp only [L, z]; rw [annularTau_euclidToComplex, clm_planarHarmonicY_mul_ofReal]; ring

/-- The Euclidean differential Laplacian of `planarHarmonicY m j` vanishes identically on `ℝ²`. -/
@[simp] theorem laplacian_planarHarmonicY (m : ℕ) (j : Fin 2) : Δ (planarHarmonicY m j) = 0 := by
  ext p; simpa using laplacian_planarHarmonicY_mul_eval_annularTauEuclid 1 0 m j p
theorem laplacian_planarHarmonicY_apply (m : ℕ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (planarHarmonicY m j) p = 0 := by simp
/-- The formal polynomial Laplacian of `planarHarmonicMvPoly m j` vanishes identically. -/
@[simp] theorem laplacian_planarHarmonicMvPoly (m : ℕ) (j : Fin 2) :
    MvPolynomial.laplacian (planarHarmonicMvPoly m j) = 0 := by
  rw [← MvPolynomial.harmonicOnNhd_eval_euclidean_iff]; intro p _
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x (planarHarmonicMvPoly m j)) =
      planarHarmonicY m j from funext (eval_planarHarmonicMvPoly m j)]
  exact ⟨(contDiff_planarHarmonicY m j).contDiffAt, .of_forall fun _ ↦ by simp⟩
/-- `planarHarmonicMvPoly m j` belongs to `MvPolynomial.harmonicSubmodule (Fin 2) ℝ m`. -/
theorem planarHarmonicMvPoly_mem_harmonicSubmodule (m : ℕ) (j : Fin 2) :
    planarHarmonicMvPoly m j ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ m :=
  MvPolynomial.mem_harmonicSubmodule_iff.mpr
    ⟨isHomogeneous_planarHarmonicMvPoly m j, laplacian_planarHarmonicMvPoly m j⟩
/-- Positive harmonic witness: `planarHarmonicMvPoly 2 1` is nonzero in the harmonic submodule. -/
theorem planarHarmonicMvPoly_two_one_mem_and_ne_zero :
    planarHarmonicMvPoly 2 1 ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ 2 ∧
      planarHarmonicMvPoly 2 1 ≠ 0 := by
  refine ⟨planarHarmonicMvPoly_mem_harmonicSubmodule 2 1, fun h ↦ ?_⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hev := congrArg (MvPolynomial.eval p₀) h
  rw [eval_planarHarmonicMvPoly, map_zero] at hev; simp [p₀] at hev
/-- Negative harmonic witness: `MvPolynomial.normSq (Fin 2) ℝ` is degree-`2` homogeneous yet not in
`MvPolynomial.harmonicSubmodule (Fin 2) ℝ 2`. -/
theorem normSq_notMem_harmonicSubmodule_two :
    MvPolynomial.normSq (Fin 2) ℝ ∉ MvPolynomial.harmonicSubmodule (Fin 2) ℝ 2 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]; rintro ⟨-, hlap⟩
  rw [MvPolynomial.laplacian_normSq, Fintype.card_fin] at hlap
  have hev := congrArg MvPolynomial.constantCoeff hlap
  simp only [map_mul, map_ofNat, map_natCast, map_zero] at hev; norm_num at hev

/-! ### Zernike annular synthesis grid (`eq:zernike-grid`) -/

/-- Radial synthesis grid node
`r_k = sqrt(cos²((2k + 1) π / (4K)) + ρ² sin²((2k + 1) π / (4K)))` on `ρ ≤ r ≤ 1`. -/
def zernikeGridRadius (ρ : ℝ) (K k : ℕ) : ℝ :=
  Real.sqrt (Real.cos ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2 +
    ρ ^ 2 * Real.sin ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2)
theorem zernikeGridRadius_def (ρ : ℝ) (K k : ℕ) : zernikeGridRadius ρ K k =
    Real.sqrt (Real.cos ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2 +
      ρ ^ 2 * Real.sin ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2) := by rfl
@[simp, grind =] theorem zernikeGridRadius_apply (ρ : ℝ) (K k : ℕ) : zernikeGridRadius ρ K k =
    Real.sqrt (Real.cos ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2 +
      ρ ^ 2 * Real.sin ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2) := by rfl

/-- Angular synthesis grid node `θ_l = (2 l / L) π`. -/
def zernikeGridAngle (L l : ℕ) : ℝ := 2 * (l : ℝ) / (L : ℝ) * Real.pi
theorem zernikeGridAngle_def (L l : ℕ) :
    zernikeGridAngle L l = 2 * (l : ℝ) / (L : ℝ) * Real.pi := by rfl
@[simp, grind =] theorem zernikeGridAngle_apply (L l : ℕ) :
    zernikeGridAngle L l = 2 * (l : ℝ) / (L : ℝ) * Real.pi := by rfl

private lemma sq_zernikeGridRadius (ρ : ℝ) (K k : ℕ) : zernikeGridRadius ρ K k ^ 2 =
    Real.cos ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2 +
      ρ ^ 2 * Real.sin ((2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi) ^ 2 :=
  Real.sq_sqrt (by positivity)
private lemma norm_zernikeGridPoint (ρ : ℝ) (K k : ℕ) (θ : ℝ) :
    ‖(!₂[zernikeGridRadius ρ K k * Real.cos θ,
        zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ =
      zernikeGridRadius ρ K k := by
  have hsq : ‖(!₂[zernikeGridRadius ρ K k * Real.cos θ,
      zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      zernikeGridRadius ρ K k ^ 2 := by
    rw [norm_sq_euclideanSpace_fin_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination zernikeGridRadius ρ K k ^ 2 * Real.cos_sq_add_sin_sq θ
  have hr_nonneg : 0 ≤ zernikeGridRadius ρ K k := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (!₂[zernikeGridRadius ρ K k * Real.cos θ,
    zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2))]

/-- For `0 ≤ ρ < 1` and `k < K`, `ρ < zernikeGridRadius ρ K k < 1`. -/
theorem zernikeGridRadius_gt_and_lt {ρ : ℝ} {K k : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hk : k < K) :
    ρ < zernikeGridRadius ρ K k ∧ zernikeGridRadius ρ K k < 1 := by
  set α : ℝ := (2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hk_lt : 2 * (k : ℝ) + 1 < 2 * (K : ℝ) := by
    have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos α ^ 2 := sq_pos_of_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩)
  have hsin : 0 < Real.sin α ^ 2 := sq_pos_of_pos
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos]))
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  set S : ℝ := Real.cos α ^ 2 + ρ ^ 2 * Real.sin α ^ 2
  have hS_gt : ρ ^ 2 < S := by
    have : S - ρ ^ 2 = (1 - ρ ^ 2) * Real.cos α ^ 2 := by dsimp [S]; linear_combination ρ ^ 2 * hcs
    linarith [mul_pos h1ρ hcos]
  have hS_lt : S < 1 := by
    have : 1 - S = (1 - ρ ^ 2) * Real.sin α ^ 2 := by dsimp [S]; linear_combination -hcs
    linarith [mul_pos h1ρ hsin]
  exact ⟨(Real.sqrt_sq hρ₀).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg ρ) hS_gt),
    (Real.sqrt_lt_sqrt (by positivity) hS_lt).trans_eq Real.sqrt_one⟩
/-- For `0 ≤ ρ < 1` and `k < K`, every Zernike grid point lies in `{p | ρ < ‖p‖ ∧ ‖p‖ < 1}`. -/
theorem zernikeGridPoint_mem_openAnnulus {ρ : ℝ} {K k : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hk : k < K) (θ : ℝ) :
    (!₂[zernikeGridRadius ρ K k * Real.cos θ,
        zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | ρ < ‖p‖ ∧ ‖p‖ < 1} := by
  simp only [Set.mem_ofPred_eq, norm_zernikeGridPoint]; exact zernikeGridRadius_gt_and_lt hρ₀ hρ₁ hk
/-- For `0 ≤ ρ < 1` and `k < K`, every Zernike grid point lies in
`interior {p | ρ < ‖p‖ ∧ ‖p‖ < 1}`. -/
theorem zernikeGridPoint_mem_interior_openAnnulus {ρ : ℝ} {K k : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hk : k < K) (θ : ℝ) :
    (!₂[zernikeGridRadius ρ K k * Real.cos θ,
        zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) ∈
      interior {p : EuclideanSpace ℝ (Fin 2) | ρ < ‖p‖ ∧ ‖p‖ < 1} := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ρ < ‖p‖ ∧ ‖p‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [hopen.interior_eq]; exact zernikeGridPoint_mem_openAnnulus hρ₀ hρ₁ hk θ
/-- For `0 ≤ ρ < 1` and `k < K`, every Zernike grid point lies in
`interior {p | ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1}`. -/
theorem zernikeGridPoint_mem_interior_annulus {ρ : ℝ} {K k : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hk : k < K) (θ : ℝ) :
    (!₂[zernikeGridRadius ρ K k * Real.cos θ,
        zernikeGridRadius ρ K k * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) ∈
      interior {p : EuclideanSpace ℝ (Fin 2) | ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1} := by
  refine interior_mono ?_ (zernikeGridPoint_mem_interior_openAnnulus hρ₀ hρ₁ hk θ)
  exact fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩

/-- Chebyshev DCT-II node identity (`ρ² ≠ 1`):
`1 - 2 τ(r_k cos θ, r_k sin θ) = cos((2k + 1) π / (2K))`. -/
theorem one_sub_two_mul_annularTauEuclid_zernikeGridRadius {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1)
    (K k : ℕ) (θ : ℝ) :
    1 - 2 * annularTauEuclid ρ
        !₂[zernikeGridRadius ρ K k * Real.cos θ, zernikeGridRadius ρ K k * Real.sin θ] =
      Real.cos ((2 * (k : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi) := by
  set α : ℝ := (2 * (k : ℝ) + 1) / (4 * (K : ℝ)) * Real.pi
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hτ : annularTauEuclid ρ
      !₂[zernikeGridRadius ρ K k * Real.cos θ, zernikeGridRadius ρ K k * Real.sin θ] =
      Real.sin α ^ 2 := by
    rw [annularTauEuclid_apply, norm_zernikeGridPoint, sq_zernikeGridRadius]
    rw [show 1 - (Real.cos α ^ 2 + ρ ^ 2 * Real.sin α ^ 2) = (1 - ρ ^ 2) * Real.sin α ^ 2 by
      linear_combination -hcs, mul_div_cancel_left₀ _ h1ρ]
  have h2α : (2 * (k : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi = 2 * α := by
    dsimp only [α]; by_cases hK : K = 0
    · subst hK; simp
    · have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK; field_simp [hKR]; ring
  rw [hτ, h2α, Real.cos_two_mul]; linear_combination -2 * hcs
/-- Negated Chebyshev node identity (`ρ² ≠ 1`):
`2 τ(r_k cos θ, r_k sin θ) - 1 = -cos((2k + 1) π / (2K))`. -/
theorem two_mul_annularTauEuclid_zernikeGridRadius_sub_one {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1)
    (K k : ℕ) (θ : ℝ) :
    2 * annularTauEuclid ρ
        !₂[zernikeGridRadius ρ K k * Real.cos θ, zernikeGridRadius ρ K k * Real.sin θ] - 1 =
      -Real.cos ((2 * (k : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi) := by
  linarith [one_sub_two_mul_annularTauEuclid_zernikeGridRadius hρ K k θ]
/-- Reversed-index Chebyshev node identity (`ρ² ≠ 1`, `k < K`):
`1 - 2 τ(r_{K-1-k} cos θ, r_{K-1-k} sin θ) = -cos((2k + 1) π / (2K))`. -/
theorem one_sub_two_mul_annularTauEuclid_zernikeGridRadius_rev {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1)
    {K k : ℕ} (hk : k < K) (θ : ℝ) :
    1 - 2 * annularTauEuclid ρ
        !₂[zernikeGridRadius ρ K (K - 1 - k) * Real.cos θ,
          zernikeGridRadius ρ K (K - 1 - k) * Real.sin θ] =
      -Real.cos ((2 * (k : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi) := by
  rw [one_sub_two_mul_annularTauEuclid_zernikeGridRadius hρ]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hcast : ((K - 1 - k : ℕ) : ℝ) = (K : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt hk), Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one]
  rw [show (2 * ((K - 1 - k : ℕ) : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi =
      Real.pi - (2 * (k : ℝ) + 1) / (2 * (K : ℝ)) * Real.pi by rw [hcast]; field_simp [hKR]; ring,
    Real.cos_pi_sub]
/-- Non-vacuity positive and negative annulus grid witnesses (`ρ = 1 / 2`, `K = 2`, `k = 0`). -/
theorem zernikeGridPoint_annulus_witness :
    (!₂[zernikeGridRadius (1 / 2) 2 0 * Real.cos (zernikeGridAngle 5 1),
        zernikeGridRadius (1 / 2) 2 0 * Real.sin (zernikeGridAngle 5 1)] :
        EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖p‖ ∧ ‖p‖ < 1} ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ {p : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖p‖ ∧ ‖p‖ < 1} :=
  ⟨zernikeGridPoint_mem_openAnnulus (by norm_num) (by norm_num) (by omega) _, by simp⟩

end Papers.arxiv_2310_07541
