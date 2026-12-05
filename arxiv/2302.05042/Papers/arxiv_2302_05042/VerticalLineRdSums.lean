module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeThetaMinimal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vertical-Line Lattice Sums, Differential Identities, and Tail Bounds for Region $\mathcal{R}_d$

This module formalizes the auxiliary lattice sums, vertical-line second-order differential
identities, main-term lower bounds, and reusable exponential/Gaussian tail estimates for
$\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ in region $\mathcal{R}_d$ under standard
Lean axioms:

1. The quadratic form `rdQ`, anisotropy factor `rdA`, and auxiliary lattice sums `S_d1`--`S_d4`
   along $\mathrm{Re}\, z = \frac{1}{2}$, together with their summability lemmas.
2. Termwise differentiation of $\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ up to second
   order (`hasDerivAt_W_half_im`, `deriv_W_half_im_eq`, `hasDerivAt_deriv_W_half_im`), the theta
   identity `lemma419`, and the exact differential identity `lemma420`.
3. Main-term lower bounds `lemma423` and `lemma424` for `S_d1` and `S_d2`, symmetric
   $\mathbb{Z}^2$-series splitting `tsum_prod_symm_split`, and tail bounds for $\mathcal{R}_d$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Auxiliary Lattice Sums along $\mathrm{Re}\, z = \frac{1}{2}$ -/

/-- Quadratic form $Q_d(n, m; y) = y n^2 + (m + n/2)^2 / y$ along
$\mathrm{Re}\, z = \frac{1}{2}$. -/
def rdQ (n m : ℤ) (y : ℝ) : ℝ :=
  y * (n : ℝ) ^ 2 + ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y

/-- Unapplied definitional unfolding of `rdQ`. -/
lemma rdQ_def :
    rdQ = fun (n m : ℤ) (y : ℝ) ↦ y * (n : ℝ) ^ 2 + ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y := by rfl

/-- Applied definitional unfolding of `rdQ`. -/
@[simp] theorem rdQ_apply (n m : ℤ) (y : ℝ) :
    rdQ n m y = y * (n : ℝ) ^ 2 + ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y := by rfl

/-- Nonnegativity of `rdQ n m y` for $y > 0$. -/
theorem rdQ_nonneg (n m : ℤ) {y : ℝ} (hy : 0 < y) : 0 ≤ rdQ n m y := by
  rw [rdQ_apply]; positivity

/-- Anisotropy factor $A_d(n, m; y) = (n^2 - (m + n/2)^2 / y^2)^2$ along
$\mathrm{Re}\, z = \frac{1}{2}$. -/
def rdA (n m : ℤ) (y : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 - ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y ^ 2) ^ 2

/-- Unapplied definitional unfolding of `rdA`. -/
lemma rdA_def :
    rdA = fun (n m : ℤ) (y : ℝ) ↦
      ((n : ℝ) ^ 2 - ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 := by rfl

/-- Applied definitional unfolding of `rdA`. -/
@[simp] theorem rdA_apply (n m : ℤ) (y : ℝ) :
    rdA n m y = ((n : ℝ) ^ 2 - ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 := by rfl

/-- Nonnegativity of `rdA n m y`. -/
theorem rdA_nonneg (n m : ℤ) (y : ℝ) : 0 ≤ rdA n m y := by
  rw [rdA_apply]; exact sq_nonneg _

private lemma norm_sq_div_im_half_eq (p : ℤ × ℤ) {y : ℝ} (hy : y ≠ 0) :
    ‖(p.1 : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y = rdQ p.1 p.2 y := by
  have hnorm : ‖(p.1 : ℂ) * (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 =
      ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 + ((p.1 : ℝ) * y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, mul_re, intCast_re, ofReal_re, I_re, mul_zero, intCast_im, ofReal_im,
      I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    ring
  rw [hnorm, rdQ_apply]; field_simp [hy]; ring

/-- First auxiliary lattice sum $S_{d,1}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d1 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ,
    ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
      (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
      Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d1`. -/
lemma S_d1_def :
    S_d1 = fun α y ↦ ∑' p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
        (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Applied definitional unfolding of `S_d1`. -/
@[simp] theorem S_d1_apply (α y : ℝ) :
    S_d1 α y = ∑' p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
        (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Second auxiliary lattice sum $S_{d,2}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d2 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d2`. -/
lemma S_d2_def :
    S_d2 = fun α y ↦ ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
      Real.exp (-Real.pi * α *
        (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Applied definitional unfolding of `S_d2`. -/
@[simp] theorem S_d2_apply (α y : ℝ) :
    S_d2 α y = ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 *
      Real.exp (-Real.pi * α *
        (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Third auxiliary lattice sum $S_{d,3}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d3 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d3`. -/
lemma S_d3_def :
    S_d3 = fun α y ↦ ∑' p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Applied definitional unfolding of `S_d3`. -/
@[simp] theorem S_d3_apply (α y : ℝ) :
    S_d3 α y = ∑' p : ℤ × ℤ,
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) ^ 2 *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Fourth auxiliary lattice sum $S_{d,4}(\alpha, y)$ along $\mathrm{Re}\, z = \frac{1}{2}$. -/
def S_d4 (α y : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (p.1 : ℝ) ^ 2 * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
    Real.exp (-Real.pi * α * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y))

/-- Unapplied definitional unfolding of `S_d4`. -/
lemma S_d4_def :
    S_d4 = fun α y ↦ ∑' p : ℤ × ℤ,
      (p.1 : ℝ) ^ 2 * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Applied definitional unfolding of `S_d4`. -/
@[simp] theorem S_d4_apply (α y : ℝ) :
    S_d4 α y = ∑' p : ℤ × ℤ,
      (p.1 : ℝ) ^ 2 * (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y) *
        Real.exp (-Real.pi * α *
          (y * (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y)) := by rfl

/-- Summability of $Q_d(n, m; y)^k e^{-\pi r Q_d(n, m; y)}$ for $r > 0$, $y > 0$. -/
theorem summable_rdQ_pow_mul_exp (k : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦ rdQ p.1 p.2 y ^ k * Real.exp (-Real.pi * r * rdQ p.1 p.2 y) := by
  let zy : ℍ := ⟨(1 / 2 : ℝ) + (y : ℂ) * Complex.I, by simpa using hy⟩
  refine (Real.summable_latticeTheta_norm_sq_div_im_pow_mul_exp k hr zy).congr fun p ↦ ?_
  rw [show zy.im = y by simp [zy], show (zy : ℂ) = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    from rfl, norm_sq_div_im_half_eq p hy.ne']

private lemma sq_le_rdQ_div (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) :
    (p.1 : ℝ) ^ 2 ≤ rdQ p.1 p.2 y / y := by
  rw [le_div_iff₀ hy, rdQ_apply, mul_comm y _]
  linarith [div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) hy.le]

private lemma half_add_sq_div_sq_le_rdQ_div (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) :
    ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2 ≤ rdQ p.1 p.2 y / y := by
  rw [le_div_iff₀ hy, rdQ_apply, div_mul_eq_mul_div, show ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 * y /
    y ^ 2 = ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y by field_simp [hy.ne']]
  linarith [mul_nonneg hy.le (sq_nonneg (p.1 : ℝ))]

private lemma rdA_le_rdQ_sq_div (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) :
    rdA p.1 p.2 y ≤ rdQ p.1 p.2 y ^ 2 / y ^ 2 := by
  have h1 := sq_le_rdQ_div p hy; have h2 := half_add_sq_div_sq_le_rdQ_div p hy
  have habs : |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2| ≤ rdQ p.1 p.2 y / y :=
    abs_le.mpr ⟨by linarith [sq_nonneg (p.1 : ℝ)],
      by linarith [div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) (sq_nonneg y)]⟩
  rw [rdA_apply, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (div_pow _ _ 2)

/-- Summability of the defining series of `S_d1` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d1_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦
      rdA p.1 p.2 y * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 3 hα hy).mul_left (1 / y ^ 2)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (rdQ_nonneg _ _ hy)) (Real.exp_pos _).le)
    fun p ↦ by
      have := rdQ_nonneg p.1 p.2 hy; have := rdA_le_rdQ_sq_div p hy
      exact (by gcongr : rdA p.1 p.2 y * rdQ p.1 p.2 y * _ ≤
        (rdQ p.1 p.2 y ^ 2 / y ^ 2) * rdQ p.1 p.2 y * _).trans_eq (by ring)

/-- Summability of the defining series of `S_d2` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d2_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦ (p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 1 hα hy).mul_left (1 / y)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun p ↦ by have := sq_le_rdQ_div p hy
               exact (by gcongr : (p.1 : ℝ) ^ 2 * _ ≤ (rdQ p.1 p.2 y / y) * _).trans_eq (by ring)

/-- Summability of the defining series of `S_d3` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d3_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦ rdA p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 2 hα hy).mul_left (1 / y ^ 2)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le)
    fun p ↦ by
      have := rdA_le_rdQ_sq_div p hy
      exact (by gcongr : rdA p.1 p.2 y * _ ≤ (rdQ p.1 p.2 y ^ 2 / y ^ 2) * _).trans_eq (by ring)

/-- Summability of the defining series of `S_d4` for $\alpha > 0$, $y > 0$. -/
theorem summable_S_d4_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦
      (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  ((summable_rdQ_pow_mul_exp 2 hα hy).mul_left (1 / y)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy)) (Real.exp_pos _).le)
    fun p ↦ by
      have := rdQ_nonneg p.1 p.2 hy; have := sq_le_rdQ_div p hy
      exact (by gcongr : (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y * _ ≤
        (rdQ p.1 p.2 y / y) * rdQ p.1 p.2 y * _).trans_eq (by ring)

/-! ### 2. Vertical Derivatives and Differential Identities -/

/-- Second-order vertical differential identity for `Real.latticeTheta`. -/
theorem lemma419 {α : ℝ} (hα : 0 < α) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦
        deriv (fun u : ℝ ↦
          Real.latticeTheta α (UpperHalfPlane.ofComplex ((x : ℂ) + (u : ℂ) * Complex.I))) t) y +
      (2 / y) * deriv
        (fun u : ℝ ↦
          Real.latticeTheta α (UpperHalfPlane.ofComplex ((x : ℂ) + (u : ℂ) * Complex.I))) y =
      (Real.pi * α) ^ 2 * ∑' p : ℤ × ℤ,
        ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) * x + p.2) ^ 2 / y ^ 2) ^ 2 *
          Real.exp (-Real.pi * α *
            (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) -
      (2 * Real.pi * α / y) * ∑' p : ℤ × ℤ,
        (p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * α *
          (‖(p.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + p.2‖ ^ 2 / y)) :=
  Real.deriv_deriv_latticeTheta_im_add_two_div_im hα x hy

private lemma W_half_eq_tsum {α : ℝ} (b : ℝ) {u : ℝ} (hu : 0 < u) :
    W b α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I)) =
      ∑' p : ℤ × ℤ, (rdQ p.1 p.2 u - b / α) * Real.exp (-Real.pi * α * rdQ p.1 p.2 u) := by
  have him : 0 < (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I).im := by simpa using hu
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, W_def]
  refine tsum_congr fun p ↦ ?_
  rw [show (⟨((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I, him⟩ : ℍ).im = u by simp,
    show ((⟨((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I, him⟩ : ℍ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I from rfl, norm_sq_div_im_half_eq p hu.ne']

private lemma rdQ_bounds_Ioo {y t : ℝ} (hy : 0 < y) (ht : t ∈ Ioo (y / 2) (2 * y)) (p : ℤ × ℤ) :
    rdQ p.1 p.2 (2 * y) / 4 ≤ rdQ p.1 p.2 t ∧ rdQ p.1 p.2 t ≤ 4 * rdQ p.1 p.2 (2 * y) ∧
      |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2| ≤
        (17 / (2 * y)) * rdQ p.1 p.2 (2 * y) ∧
      2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3 ≤ (32 / y ^ 2) * rdQ p.1 p.2 (2 * y) := by
  have ht_pos : 0 < t := lt_trans (half_pos hy) ht.1
  have hc : 0 ≤ ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 := sq_nonneg _
  have hm_q : ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / (2 * y) ≤ rdQ p.1 p.2 (2 * y) := by
    rw [rdQ_apply]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * y) (sq_nonneg (p.1 : ℝ))]
  have hQ_lo : rdQ p.1 p.2 (2 * y) / 4 ≤ rdQ p.1 p.2 t := by
    rw [rdQ_apply, rdQ_apply]
    have hdiv := (div_le_self (div_nonneg hc (by positivity)) (by norm_num : (1 : ℝ) ≤ 4)).trans
      (div_le_div_of_nonneg_left hc ht_pos ht.2.le)
    nlinarith [ht.1.le, sq_nonneg (p.1 : ℝ)]
  have hQ_hi : rdQ p.1 p.2 t ≤ 4 * rdQ p.1 p.2 (2 * y) := by
    rw [rdQ_apply, rdQ_apply]
    have hdiv := (div_le_div_of_nonneg_left hc (half_pos hy) ht.1.le).trans_eq
      (show ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / (y / 2) =
        4 * (((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / (2 * y)) by field_simp; ring)
    nlinarith [ht.2.le, sq_nonneg (p.1 : ℝ)]
  have hm_t2 : ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2 ≤ (8 / y) * rdQ p.1 p.2 (2 * y) :=
    (div_le_div_of_nonneg_left hc (by positivity) (sq_le_sq' (by linarith) ht.1.le)).trans <|
      (le_of_eq (by field_simp; ring)).trans (mul_le_mul_of_nonneg_left hm_q (by positivity))
  have habs : |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2| ≤
      (17 / (2 * y)) * rdQ p.1 p.2 (2 * y) :=
    calc |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2|
      _ ≤ (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ rdQ p.1 p.2 (2 * y) / (2 * y) + (8 / y) * rdQ p.1 p.2 (2 * y) :=
          add_le_add (sq_le_rdQ_div p (by positivity : 0 < 2 * y)) hm_t2
      _ = (17 / (2 * y)) * rdQ p.1 p.2 (2 * y) := by ring
  have ht3 : 2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3 ≤
      (32 / y ^ 2) * rdQ p.1 p.2 (2 * y) :=
    calc 2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3
      _ ≤ 2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / (y / 2) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) ht.1.le 3)
      _ = (32 / y ^ 2) * (((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / (2 * y)) := by
          field_simp [hy.ne']; ring
      _ ≤ (32 / y ^ 2) * rdQ p.1 p.2 (2 * y) := mul_le_mul_of_nonneg_left hm_q (by positivity)
  exact ⟨hQ_lo, hQ_hi, habs, ht3⟩

private lemma rdQ_Ioo_aux_bounds {α y t : ℝ} (hα : 0 < α) (hy : 0 < y)
    (ht : t ∈ Ioo (y / 2) (2 * y)) (p : ℤ × ℤ) :
    |3 / 2 - Real.pi * α * rdQ p.1 p.2 t| ≤ 3 / 2 + 4 * Real.pi * α * rdQ p.1 p.2 (2 * y) ∧
      Real.exp (-Real.pi * α * rdQ p.1 p.2 t) ≤
        Real.exp (-Real.pi * (α / 4) * rdQ p.1 p.2 (2 * y)) := by
  obtain ⟨hQ_lo, hQ_hi, _, _⟩ := rdQ_bounds_Ioo hy ht p
  have ht_pos : 0 < t := lt_trans (half_pos hy) ht.1
  have hpiα : 0 ≤ Real.pi * α := by positivity
  refine ⟨(abs_sub _ _).trans ?_, Real.exp_le_exp.mpr ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hpiα (rdQ_nonneg _ _ ht_pos))]
    linarith [mul_le_mul_of_nonneg_left hQ_hi hpiα]
  · linarith [mul_le_mul_of_nonneg_left hQ_lo hpiα]

private lemma hasDerivAt_rdQ (p : ℤ × ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ rdQ p.1 p.2 s)
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (p.1 : ℝ) ^ 2) ((p.1 : ℝ) ^ 2) t := by
    simpa using (hasDerivAt_id t).mul_const ((p.1 : ℝ) ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / s)
      (-((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2) t :=
    ((hasDerivAt_const t (((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2)).fun_div
      (hasDerivAt_id t) ht).congr_deriv (by simp only [id_eq]; ring)
  simp only [rdQ_def]; exact (h1.fun_add h2).congr_deriv (by ring)

private lemma hasDerivAt_exp_rdQ (α : ℝ) (p : ℤ × ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * α * rdQ p.1 p.2 s))
      ((-Real.pi * α * ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2)) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 t)) t := by
  simpa [mul_comm] using ((hasDerivAt_rdQ p ht).const_mul (-Real.pi * α)).exp

private lemma hasDerivAt_W_half_term {α : ℝ} (hα : 0 < α) (p : ℤ × ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ (rdQ p.1 p.2 s - 1 / (2 * Real.pi * α)) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 s))
      ((3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 t)) t := by
  refine (((hasDerivAt_rdQ p ht).sub_const (1 / (2 * Real.pi * α))).fun_mul
    (hasDerivAt_exp_rdQ α p ht)).congr_deriv ?_
  field_simp [Real.pi_ne_zero, hα.ne']; ring

private lemma hasDerivAt_deriv_W_half_term (α : ℝ) (p : ℤ × ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ (3 / 2 - Real.pi * α * rdQ p.1 p.2 s) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / s ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 s))
      (((Real.pi * α) ^ 2 * rdA p.1 p.2 t * rdQ p.1 p.2 t - 5 / 2 * Real.pi * α * rdA p.1 p.2 t +
          (3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
            (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3)) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 / 2 - Real.pi * α * rdQ p.1 p.2 s)
      (-Real.pi * α * ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2)) t := by
    simpa using (hasDerivAt_const t (3 / 2 : ℝ)).fun_sub
      ((hasDerivAt_rdQ p ht).const_mul (Real.pi * α))
  have h2 : HasDerivAt (fun s : ℝ ↦ (p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / s ^ 2)
      (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3) t :=
    ((hasDerivAt_const t ((p.1 : ℝ) ^ 2)).fun_sub
      ((hasDerivAt_const t (((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2)).fun_div
        ((hasDerivAt_id t).fun_pow 2) (pow_ne_zero 2 ht))).congr_deriv
      (by simp only [id_eq]; field_simp [ht]; ring)
  refine ((h1.fun_mul h2).fun_mul (hasDerivAt_exp_rdQ α p ht)).congr_deriv ?_
  rw [rdA_apply]; ring

/-- Vertical first derivative of $\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ via
termwise differentiation. -/
theorem hasDerivAt_W_half_im {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      (∑' p : ℤ × ℤ, (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 y)) y := by
  let Q2 : ℤ × ℤ → ℝ := fun p ↦ rdQ p.1 p.2 (2 * y)
  let C1 : ℝ := (3 / 2) * (17 / (2 * y)); let C2 : ℝ := 4 * Real.pi * α * (17 / (2 * y))
  let u : ℤ × ℤ → ℝ := fun p ↦ (C1 * Q2 p + C2 * Q2 p ^ 2) * Real.exp (-Real.pi * (α / 4) * Q2 p)
  have hu : Summable u :=
    (((summable_rdQ_pow_mul_exp 1 (by positivity : 0 < α / 4)
        (by positivity : 0 < 2 * y)).mul_left C1).add
      ((summable_rdQ_pow_mul_exp 2 (by positivity : 0 < α / 4)
        (by positivity : 0 < 2 * y)).mul_left C2)).congr fun p ↦ by dsimp [u, Q2]; ring
  have hg' : ∀ p t, t ∈ Ioo (y / 2) (2 * y) →
      ‖(3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 t)‖ ≤ u p := fun p t ht ↦ by
    obtain ⟨_, _, habs, _⟩ := rdQ_bounds_Ioo hy ht p
    obtain ⟨h_abs1, hexp_le⟩ := rdQ_Ioo_aux_bounds hα hy ht p
    have hQ2_nn : 0 ≤ Q2 p := rdQ_nonneg p.1 p.2 (by positivity)
    rw [Real.norm_eq_abs]; simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul h_abs1 habs (abs_nonneg _) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by simp only [u, C1, C2]; ring)
  have hsum_y : Summable fun p : ℤ × ℤ ↦
      (rdQ p.1 p.2 y - 1 / (2 * Real.pi * α)) * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) := by
    let zy : ℍ := ⟨((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
    refine (summable_W_term hα (1 / (2 * Real.pi)) zy).congr fun p ↦ ?_
    rw [show zy.im = y by simp [zy], show (zy : ℂ) = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
      from rfl, norm_sq_div_im_half_eq p hy.ne']; field_simp [Real.pi_ne_zero, hα.ne']
  have hymem : y ∈ Ioo (y / 2) (2 * y) := ⟨half_lt_self hy, by linarith⟩
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun p t ht ↦ hasDerivAt_W_half_term hα p (lt_trans (half_pos hy) ht.1).ne')
    hg' hymem hsum_y hymem).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  rw [W_half_eq_tsum (1 / (2 * Real.pi)) ht]
  exact tsum_congr fun p ↦ by field_simp [Real.pi_ne_zero, hα.ne']

/-- Exact series formula for $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$. -/
theorem deriv_W_half_im_eq {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        y =
      ∑' p : ℤ × ℤ, (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 y) :=
  (hasDerivAt_W_half_im hα hy).deriv

private lemma summable_deriv_W_half_term {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℤ × ℤ ↦
      (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
        ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 y) := by
  let u : ℤ × ℤ → ℝ := fun p ↦ (3 / y * rdQ p.1 p.2 y +
    2 * Real.pi * α / y * rdQ p.1 p.2 y ^ 2) * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have hu : Summable u := (((summable_rdQ_pow_mul_exp 1 hα hy).mul_left (3 / y)).add
    ((summable_rdQ_pow_mul_exp 2 hα hy).mul_left (2 * Real.pi * α / y))).congr
    fun p ↦ by dsimp [u]; ring
  refine hu.of_norm_bounded fun p ↦ ?_
  have hq := rdQ_nonneg p.1 p.2 hy
  have habs1 : |3 / 2 - Real.pi * α * rdQ p.1 p.2 y| ≤ 3 / 2 + Real.pi * α * rdQ p.1 p.2 y :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have habs2 : |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2| ≤
      2 / y * rdQ p.1 p.2 y :=
    calc |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2|
      _ ≤ (p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ rdQ p.1 p.2 y / y + rdQ p.1 p.2 y / y :=
          add_le_add (sq_le_rdQ_div p hy) (half_add_sq_div_sq_le_rdQ_div p hy)
      _ = 2 / y * rdQ p.1 p.2 y := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (mul_le_mul habs1 habs2 (abs_nonneg _) (by positivity))
    le_rfl (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [u]; ring)

/-- Vertical second derivative of $\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ via
termwise differentiation. -/
theorem hasDerivAt_deriv_W_half_im {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t)
      (∑' p : ℤ × ℤ,
        ((Real.pi * α) ^ 2 * rdA p.1 p.2 y * rdQ p.1 p.2 y - 5 / 2 * Real.pi * α * rdA p.1 p.2 y +
          (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
            (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 3)) *
          Real.exp (-Real.pi * α * rdQ p.1 p.2 y)) y := by
  let Q2 : ℤ × ℤ → ℝ := fun p ↦ rdQ p.1 p.2 (2 * y)
  let K : ℝ := 17 / (2 * y); let D1 : ℝ := 3 / 2 * (32 / y ^ 2)
  let D2 : ℝ := 5 / 2 * Real.pi * α * K ^ 2 + 4 * Real.pi * α * (32 / y ^ 2)
  let D3 : ℝ := 4 * (Real.pi * α) ^ 2 * K ^ 2
  let u : ℤ × ℤ → ℝ := fun p ↦
    (D1 * Q2 p + D2 * Q2 p ^ 2 + D3 * Q2 p ^ 3) * Real.exp (-Real.pi * (α / 4) * Q2 p)
  have hu : Summable u :=
    ((((summable_rdQ_pow_mul_exp 1 (by positivity : 0 < α / 4)
        (by positivity : 0 < 2 * y)).mul_left D1).add
      ((summable_rdQ_pow_mul_exp 2 (by positivity : 0 < α / 4)
        (by positivity : 0 < 2 * y)).mul_left D2)).add
      ((summable_rdQ_pow_mul_exp 3 (by positivity : 0 < α / 4)
        (by positivity : 0 < 2 * y)).mul_left D3)).congr fun p ↦ by dsimp [u, Q2]; ring
  have hg' : ∀ p t, t ∈ Ioo (y / 2) (2 * y) →
      ‖((Real.pi * α) ^ 2 * rdA p.1 p.2 t * rdQ p.1 p.2 t -
          5 / 2 * Real.pi * α * rdA p.1 p.2 t +
          (3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
            (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3)) *
        Real.exp (-Real.pi * α * rdQ p.1 p.2 t)‖ ≤ u p := fun p t ht ↦ by
    obtain ⟨_, hQ_hi, habs, hm_t3⟩ := rdQ_bounds_Ioo hy ht p
    obtain ⟨h_abs1, hexp_le⟩ := rdQ_Ioo_aux_bounds hα hy ht p
    have ht_pos : 0 < t := lt_trans (half_pos hy) ht.1
    have hA_nn := rdA_nonneg p.1 p.2 t; have hQ_nn := rdQ_nonneg p.1 p.2 ht_pos
    have hQ2_nn := rdQ_nonneg p.1 p.2 (by positivity : 0 < 2 * y)
    have hA_le : rdA p.1 p.2 t ≤ K ^ 2 * Q2 p ^ 2 := by
      rw [rdA_apply, ← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hm_nn : 0 ≤ 2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3 := by positivity
    have h2 : |(3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
        (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3)| ≤
        D1 * Q2 p + 4 * Real.pi * α * (32 / y ^ 2) * Q2 p ^ 2 := by
      rw [abs_mul, abs_of_nonneg hm_nn]
      exact (mul_le_mul h_abs1 hm_t3 hm_nn (by positivity)).trans_eq (by dsimp [D1]; ring)
    have hcoeff : |(Real.pi * α) ^ 2 * rdA p.1 p.2 t * rdQ p.1 p.2 t -
        5 / 2 * Real.pi * α * rdA p.1 p.2 t + (3 / 2 - Real.pi * α * rdQ p.1 p.2 t) *
          (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / t ^ 3)| ≤
        D1 * Q2 p + D2 * Q2 p ^ 2 + D3 * Q2 p ^ 3 := by
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) h2 |>.trans ?_)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have ht1 : (Real.pi * α) ^ 2 * rdA p.1 p.2 t * rdQ p.1 p.2 t ≤ D3 * Q2 p ^ 3 :=
        (by gcongr : _ ≤ (Real.pi * α) ^ 2 * (K ^ 2 * Q2 p ^ 2) * (4 * Q2 p)).trans_eq
          (by dsimp [D3]; ring)
      have ht2 : 5 / 2 * Real.pi * α * rdA p.1 p.2 t ≤
          5 / 2 * Real.pi * α * K ^ 2 * Q2 p ^ 2 :=
        (mul_le_mul_of_nonneg_left hA_le (by positivity)).trans_eq (by ring)
      dsimp [D2]; linarith
    rw [Real.norm_eq_abs]; simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (by positivity)
  have hymem : y ∈ Ioo (y / 2) (2 * y) := ⟨half_lt_self hy, by linarith⟩
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun p t ht ↦ hasDerivAt_deriv_W_half_term α p (lt_trans (half_pos hy) ht.1).ne')
    hg' hymem (summable_deriv_W_half_term hα hy) hymem).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  exact deriv_W_half_im_eq hα ht

/-- Exact second-order vertical differential identity for
$\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ expressed in terms of `S_d1`--`S_d4`. -/
theorem lemma420 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
      (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y =
      (Real.pi * α) ^ 2 * S_d1 α y + (3 / y) * S_d2 α y -
        (5 / 2) * Real.pi * α * S_d3 α y - (2 * Real.pi * α / y) * S_d4 α y := by
  rw [(hasDerivAt_deriv_W_half_im hα hy).deriv, deriv_W_half_im_eq hα hy]
  let A : ℤ × ℤ → ℝ := fun p ↦
    ((Real.pi * α) ^ 2 * rdA p.1 p.2 y * rdQ p.1 p.2 y - 5 / 2 * Real.pi * α * rdA p.1 p.2 y +
      (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
        (2 * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 3)) *
      Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  let B0 : ℤ × ℤ → ℝ := fun p ↦
    (3 / 2 - Real.pi * α * rdQ p.1 p.2 y) *
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / y ^ 2) *
      Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  let T1 : ℤ × ℤ → ℝ := fun p ↦
    (Real.pi * α) ^ 2 * (rdA p.1 p.2 y * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
  let T2 : ℤ × ℤ → ℝ := fun p ↦
    (3 / y) * ((p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
  let T3 : ℤ × ℤ → ℝ := fun p ↦
    (5 / 2) * Real.pi * α * (rdA p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
  let T4 : ℤ × ℤ → ℝ := fun p ↦
    (2 * Real.pi * α / y) * ((p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y *
      Real.exp (-Real.pi * α * rdQ p.1 p.2 y))
  have hs1 : Summable T1 := (summable_S_d1_term hα hy).mul_left ((Real.pi * α) ^ 2)
  have hs2 : Summable T2 := (summable_S_d2_term hα hy).mul_left (3 / y)
  have hs3 : Summable T3 := (summable_S_d3_term hα hy).mul_left ((5 / 2) * Real.pi * α)
  have hs4 : Summable T4 := (summable_S_d4_term hα hy).mul_left (2 * Real.pi * α / y)
  have hB_sum : Summable (fun p : ℤ × ℤ ↦ (2 / y) * B0 p) :=
    (summable_deriv_W_half_term hα hy).mul_left (2 / y)
  have hid : ∀ p : ℤ × ℤ, A p + (2 / y) * B0 p = (T1 p + T2 p) - (T3 p + T4 p) := fun p ↦ by
    dsimp only [A, B0, T1, T2, T3, T4]
    rw [rdA_apply, rdQ_apply]; field_simp [hy.ne']; ring
  have hA_sum : Summable A := ((hs1.add hs2).sub (hs3.add hs4) |>.sub hB_sum).congr fun p ↦ by
    linarith [hid p]
  calc (∑' p : ℤ × ℤ, A p) + (2 / y) * (∑' p : ℤ × ℤ, B0 p)
    _ = (∑' p : ℤ × ℤ, A p) + ∑' p : ℤ × ℤ, (2 / y) * B0 p := by rw [tsum_mul_left]
    _ = ∑' p : ℤ × ℤ, (A p + (2 / y) * B0 p) := (hA_sum.tsum_add hB_sum).symm
    _ = ∑' p : ℤ × ℤ, ((T1 p + T2 p) - (T3 p + T4 p)) := tsum_congr hid
    _ = (∑' p : ℤ × ℤ, T1 p + ∑' p : ℤ × ℤ, T2 p) -
          (∑' p : ℤ × ℤ, T3 p + ∑' p : ℤ × ℤ, T4 p) := by
        rw [(hs1.add hs2).tsum_sub (hs3.add hs4), hs1.tsum_add hs2, hs3.tsum_add hs4]
    _ = (Real.pi * α) ^ 2 * S_d1 α y + (3 / y) * S_d2 α y -
          (5 / 2) * Real.pi * α * S_d3 α y - (2 * Real.pi * α / y) * S_d4 α y := by
        dsimp only [T1, T2, T3, T4]
        rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
          S_d1_apply, S_d2_apply, S_d3_apply, S_d4_apply]
        simp only [rdA_apply, rdQ_apply]; ring

/-! ### 3. Lower Bounds for $S_{d,1}$ and $S_{d,2}$ -/

/-- Lower bound for `S_d1` retaining the six shortest lattice pairs. -/
theorem lemma423 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    (2 / y ^ 5) * Real.exp (-Real.pi * α / y) +
      4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) *
        Real.exp (-Real.pi * α * (y + 1 / (4 * y))) ≤ S_d1 α y := by
  let F : Finset (ℤ × ℤ) := {(0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1)}
  have hle := (summable_S_d1_term hα hy).sum_le_tsum F (fun p _ ↦
    mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (rdQ_nonneg _ _ hy)) (Real.exp_pos _).le)
  have hsum : ∑ p ∈ F, rdA p.1 p.2 y * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) =
      (2 / y ^ 5) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) *
          Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [F]; simp only [rdA_apply, rdQ_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    have hq0 (s : ℝ) (hs : s ^ 2 = 1) : y * (0 : ℝ) ^ 2 + (s + 0 / 2) ^ 2 / y = 1 / y := by
      rw [zero_pow two_ne_zero, mul_zero, zero_add, zero_div, add_zero, hs]
    have hq1 (a b : ℝ) (ha : a ^ 2 = 1) (hb : (b + a / 2) ^ 2 = 1 / 4) :
        y * a ^ 2 + (b + a / 2) ^ 2 / y = y + 1 / (4 * y) := by rw [ha, hb]; ring
    rw [hq0 1 (by norm_num), hq0 (-1) (by norm_num), hq1 1 0 (by norm_num) (by norm_num),
      hq1 (-1) 0 (by norm_num) (by norm_num), hq1 1 (-1) (by norm_num) (by norm_num),
      hq1 (-1) 1 (by norm_num) (by norm_num),
      show -Real.pi * α * (1 / y) = -Real.pi * α / y by ring]
    ring
  rw [hsum] at hle; simpa only [S_d1_apply, rdA_apply, rdQ_apply] using hle

/-- Lower bound for `S_d2` retaining the four minimal nonzero-$n$ lattice pairs. -/
theorem lemma424 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    4 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) ≤ S_d2 α y := by
  let F : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (1, -1), (-1, 1)}
  have hle := (summable_S_d2_term hα hy).sum_le_tsum F (fun _ _ ↦ by positivity)
  have hsum : ∑ p ∈ F, (p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * α * rdQ p.1 p.2 y) =
      4 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [F]; simp only [rdQ_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring_nf
  rw [hsum] at hle; simpa only [S_d2_apply, rdQ_apply] using hle

/-! ### 4. Symmetric $\mathbb{Z}^2$-Splitting and Exponential Tail Bounds -/

/-- Summability of a shifted integer sequence on $\mathbb{N}$. -/
lemma summable_int_add {g : ℤ → ℝ} (hg : Summable g) (c : ℕ) :
    Summable fun k : ℕ ↦ g ((k + c : ℕ) : ℤ) :=
  hg.comp_injective fun _ _ h ↦ by omega

private lemma summable_int_neg_add {g : ℤ → ℝ} (hg : Summable g) (c : ℕ) :
    Summable fun k : ℕ ↦ g (-((k + c : ℕ) : ℤ)) :=
  hg.comp_injective fun _ _ h ↦ by omega

private lemma tsum_int_even_split {g : ℤ → ℝ} (hg : Summable g) (heven : ∀ n : ℤ, g (-n) = g n) :
    ∑' n : ℤ, g n = g 0 + 2 * ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) := by
  have hpos := (summable_int_add hg 1).congr fun k ↦ by push_cast; rfl
  have hneg := (summable_int_neg_add hg 1).congr fun k ↦ by push_cast; rfl
  have h1 : (∑' k : ℕ, g (-((k : ℤ) + 1))) = ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) :=
    tsum_congr fun k ↦ by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, heven]
  have h2 : (∑' k : ℕ, g ((k : ℤ) + 1)) = ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) :=
    tsum_congr fun k ↦ by push_cast; rfl
  rw [tsum_of_add_one_of_neg_add_one hpos hneg, h1, h2]; ring

/-- Symmetric decomposition of a nonnegative summable $\mathbb{Z} \times \mathbb{Z}$ series
with centered-lattice symmetries along $\mathrm{Re}\, z = \frac{1}{2}$. -/
theorem tsum_prod_symm_split {f : ℤ × ℤ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hf : Summable f)
    (h_neg : ∀ n m : ℤ, f (-n, -m) = f (n, m)) (h_zero : ∀ m : ℤ, f (0, -m) = f (0, m))
    (h_one : ∀ k : ℕ, f (1, -((k + 1 : ℕ) : ℤ)) = f (1, (k : ℤ))) (hf00 : f (0, 0) = 0) :
    ∑' p : ℤ × ℤ, f p = 2 * f (0, 1) + 4 * f (1, 0) +
      2 * (∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ))) + 4 * (∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ))) +
      2 * (∑' k : ℕ, ∑' m : ℤ, f (((k + 2 : ℕ) : ℤ), m)) := by
  obtain ⟨hrow, hcol⟩ := (summable_prod_of_nonneg hf_nn).mp hf
  let G : ℤ → ℝ := fun n ↦ ∑' m : ℤ, f (n, m)
  have hG_even : ∀ n : ℤ, G (-n) = G n := fun n ↦ by
    dsimp [G]; rw [← (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ f (-n, m))]
    exact tsum_congr fun m ↦ h_neg n m
  have hsplit_G : ∑' n : ℤ, G n = G 0 + 2 * ∑' k : ℕ, G ((k + 1 : ℕ) : ℤ) :=
    tsum_int_even_split hcol hG_even
  have hpeel1 : ∑' k : ℕ, G ((k + 1 : ℕ) : ℤ) = G 1 + ∑' k : ℕ, G ((k + 2 : ℕ) : ℤ) := by
    have hs : Summable fun k : ℕ ↦ G ((k + 1 : ℕ) : ℤ) := summable_int_add hcol 1
    rw [hs.tsum_eq_zero_add]; simp only [zero_add, Nat.cast_one]
  have hG0 : G 0 = 2 * f (0, 1) + 2 * ∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ)) := by
    dsimp [G]
    have hpeel0 : ∑' k : ℕ, f (0, ((k + 1 : ℕ) : ℤ)) =
        f (0, 1) + ∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ)) := by
      rw [(summable_int_add (hrow 0) 1).tsum_eq_zero_add]; simp only [zero_add, Nat.cast_one]
    have hnorm0 : (∑' k : ℕ, f (0, ((k : ℤ) + 2))) = ∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ)) :=
      tsum_congr fun k ↦ by push_cast; rfl
    rw [tsum_int_even_split (hrow 0) h_zero, hf00, hpeel0, hnorm0]; ring
  have hG1 : G 1 = 2 * f (1, 0) + 2 * ∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ)) := by
    dsimp [G]
    have hpos : Summable fun k : ℕ ↦ f (1, (k : ℤ)) :=
      (summable_int_add (hrow 1) 0).congr fun k ↦ by simp only [add_zero]
    have hsplit1 := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ f (1, m))
      hpos ((summable_int_neg_add (hrow 1) 1).congr fun k ↦ by push_cast; rfl)
    have heq_neg : ∑' k : ℕ, f (1, -((k : ℤ) + 1)) = ∑' k : ℕ, f (1, (k : ℤ)) :=
      tsum_congr fun k ↦ by
        rw [show -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) by push_cast; ring, h_one]
    have hpeel_k : ∑' k : ℕ, f (1, (k : ℤ)) = f (1, 0) + ∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ)) := by
      rw [hpos.tsum_eq_zero_add]; simp only [Nat.cast_zero]
    have hnorm1 : (∑' k : ℕ, f (1, ((k : ℤ) + 1))) = ∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ)) :=
      tsum_congr fun k ↦ by push_cast; rfl
    rw [hsplit1, heq_neg, hpeel_k, hnorm1]; ring
  rw [hf.tsum_prod' hrow]
  change ∑' n : ℤ, G n = _
  rw [hsplit_G, hpeel1, hG0, hG1]; dsimp [G]; ring

/-- Maximum of $x^k e^{-x}$ for $x \ge 0$ and $k \ge 1$. -/
theorem pow_mul_exp_neg_le (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-x) ≤ (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow := pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (x / k - 1)] : x / k ≤ Real.exp (x / k - 1)) k
  rw [div_pow, ← Real.exp_nat_mul, show (k : ℝ) * (x / k - 1) = x + -(k : ℝ) by
    field_simp [hk0.ne']; ring, Real.exp_add, div_le_iff₀ (by positivity)] at hpow
  calc x ^ k * Real.exp (-x)
    _ ≤ ((Real.exp x * Real.exp (-(k : ℝ))) * (k : ℝ) ^ k) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) * (Real.exp x * Real.exp (-x)) := by ring
    _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Numerical upper bound on $e^{-k}$ from Taylor partial sums. -/
lemma exp_neg_nat_lt (k N : ℕ) (b : ℝ) (hb : 0 < b)
    (hsum : 1 / b < ∑ i ∈ Finset.range N, (k : ℝ) ^ i / (i.factorial : ℝ)) :
    Real.exp (-(k : ℝ)) < b := by
  rw [Real.exp_neg, ← one_div, one_div_lt (Real.exp_pos _) hb]
  exact hsum.trans_le (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) N)

/-- Explicit upper bound $e^{-4} < 1 / 54$. -/
lemma exp_neg_four_lt : Real.exp (-4) < 1 / 54 := by
  simpa using exp_neg_nat_lt 4 10 (1 / 54) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Explicit upper bound $e^{-2} < 1 / 7$. -/
lemma exp_neg_two_lt : Real.exp (-2) < 1 / 7 := by
  simpa using exp_neg_nat_lt 2 6 (1 / 7) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Explicit upper bound $e^{-1} < 2 / 5$. -/
lemma exp_neg_one_lt : Real.exp (-1) < 2 / 5 := by
  simpa using exp_neg_nat_lt 1 4 (2 / 5) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- Uniform bound $x^2 e^{-\frac{3}{5} \pi x^2} \le 0.22$ for $x \in \mathbb{R}$. -/
theorem x_sq_mul_exp_neg_three_fifths_le (x : ℝ) :
    x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ 0.22 := by
  let c : ℝ := Real.pi * (3 / 5 : ℝ)
  have hc : (3.1415 : ℝ) * (3 / 5) ≤ c := by dsimp [c]; linarith [Real.pi_gt_d4]
  have hc_pos : 0 < c := by positivity
  rw [show x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) =
    ((c * x ^ 2) ^ 1 * Real.exp (-(c * x ^ 2))) / c by dsimp [c]; rw [pow_one]; field_simp]
  have h1 : (c * x ^ 2) ^ 1 * Real.exp (-(c * x ^ 2)) ≤ 2 / 5 :=
    (pow_mul_exp_neg_le 1 le_rfl (by positivity)).trans
      (by simpa [pow_one, one_mul] using exp_neg_one_lt.le)
  exact (div_le_div_of_nonneg_right h1 hc_pos.le).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hc).trans (by norm_num))

/-- Uniform bound $x^4 e^{-\frac{3}{5} \pi x^2} \le 0.17$ for $x \in \mathbb{R}$. -/
theorem x_pow4_mul_exp_neg_three_fifths_le (x : ℝ) :
    x ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ 0.17 := by
  let c : ℝ := Real.pi * (3 / 5 : ℝ)
  have hc : (3.1415 : ℝ) * (3 / 5) ≤ c := by dsimp [c]; linarith [Real.pi_gt_d4]
  have hc_pos : 0 < c := by positivity
  rw [show x ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) =
    ((c * x ^ 2) ^ 2 * Real.exp (-(c * x ^ 2))) / c ^ 2 by dsimp [c]; rw [mul_pow]; field_simp]
  have h2 : (c * x ^ 2) ^ 2 * Real.exp (-(c * x ^ 2)) ≤ 4 / 7 :=
    (pow_mul_exp_neg_le 2 (by norm_num) (by positivity)).trans
      (by have h := exp_neg_two_lt.le; norm_num at h ⊢; linarith)
  exact (div_le_div_of_nonneg_right h2 (by positivity)).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hc 2)).trans (by norm_num))

/-- Uniform bound $y^4 e^{-\pi \alpha y} \le 0.025$ for $\alpha \ge \frac{6}{5}$ and $y \ge 0$. -/
theorem y_pow_four_mul_exp_neg_le {α y : ℝ} (hα : 6 / 5 ≤ α) (hy : 0 ≤ y) :
    y ^ 4 * Real.exp (-Real.pi * α * y) ≤ 0.025 := by
  let c : ℝ := Real.pi * α
  have hc : (3.1415 : ℝ) * (6 / 5) ≤ c := by dsimp [c]; nlinarith [Real.pi_gt_d4]
  have hc_pos : 0 < c := by positivity
  rw [show y ^ 4 * Real.exp (-Real.pi * α * y) =
    ((c * y) ^ 4 * Real.exp (-(c * y))) / c ^ 4 by dsimp [c]; rw [mul_pow]; field_simp]
  have h4 : (c * y) ^ 4 * Real.exp (-(c * y)) ≤ 256 / 54 :=
    (pow_mul_exp_neg_le 4 (by norm_num) (by positivity)).trans
      (by have h := exp_neg_four_lt.le; norm_num at h ⊢; linarith)
  exact (div_le_div_of_nonneg_right h4 (by positivity)).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hc 4)).trans (by norm_num))

/-- Uniform bound $y^4 e^{-\frac{8}{3} \pi \alpha y} \le 0.0001$ for $\alpha \ge \frac{6}{5}$ and
$y \ge \frac{\sqrt{3}}{2}$. -/
theorem y_pow_four_mul_exp_neg_eight_thirds_le {α y : ℝ}
    (hα : 6 / 5 ≤ α) (hy : Real.sqrt 3 / 2 ≤ y) :
    y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) ≤ 0.0001 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hsqrt : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let c : ℝ := (8 / 3 : ℝ) * Real.pi * α; let x : ℝ := c * y
  have hc_lo : (8 / 3 : ℝ) * 3.1415 * (6 / 5) ≤ c := by dsimp [c]; nlinarith [Real.pi_gt_d4]
  have hx_lo : (8.705 : ℝ) ≤ x := by dsimp [x]; nlinarith [show (1.732 / 2 : ℝ) ≤ y by linarith]
  have hexp8 : Real.exp (-8) ≤ (1 / 54 : ℝ) ^ 2 := by
    rw [show (-8 : ℝ) = (2 : ℕ) * (-4) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_lt.le 2
  have hx8 : x ^ 8 * Real.exp (-x) ≤ (8 : ℝ) ^ 8 * (1 / 54 : ℝ) ^ 2 :=
    (pow_mul_exp_neg_le 8 (by norm_num) (by linarith)).trans (by norm_num at hexp8 ⊢; linarith)
  have hx4_bd : x ^ 4 * Real.exp (-x) ≤ (8 : ℝ) ^ 8 * (1 / 54 : ℝ) ^ 2 / (8.705 : ℝ) ^ 4 := by
    rw [show x ^ 4 * Real.exp (-x) = (x ^ 8 * Real.exp (-x)) / x ^ 4 by
      field_simp [(by linarith : x ≠ 0)]]
    exact (div_le_div_of_nonneg_right hx8 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hx_lo 4))
  rw [show y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) = (x ^ 4 * Real.exp (-x)) / c ^ 4 by
    dsimp [x, c]; rw [mul_pow]; field_simp [Real.pi_ne_zero, (by linarith : α ≠ 0)]]
  exact (div_le_div_of_nonneg_right hx4_bd (by positivity)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hc_lo 4)).trans (by norm_num))

/-- Parameter inequalities implied by membership in `regionRd`. -/
theorem regionRd_bounds {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    6 / 5 ≤ α ∧ Real.sqrt 3 / 2 ≤ y ∧ y ≤ 5 / 6 * α ∧
      6 / 5 ≤ α / y ∧ 1.0392 ≤ α * y ∧ 3 / 4 ≤ y ^ 2 ∧ 0 < y := by
  rcases (mem_regionRd_iff (α, y)).mp hRd with ⟨hα, hy_lo, hy_hi⟩
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]; exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨hα, hy_lo, hy_hi, (le_div_iff₀ hy_pos).mpr (by linarith),
    by nlinarith, by nlinarith, hy_pos⟩

/-- Geometric bound $e^{-\pi c} \le 0.044^m$ whenever $m \le c$. -/
theorem exp_neg_pi_mul_nat_lt (m : ℕ) {c : ℝ} (hc : (m : ℝ) ≤ c) :
    Real.exp (-Real.pi * c) ≤ (0.044 : ℝ) ^ m := by
  have h1 : Real.exp (-Real.pi * c) ≤ (Real.exp (-Real.pi * (1 : ℝ))) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_neg_pi_mul_lt_of_bound 1 0.044 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).le m)

/-- Numerical bound $\nu(6/5) < 0.00025$ for `Real.jacobiThetaNu`. -/
theorem jacobiThetaNu_six_fifths_lt : Real.jacobiThetaNu (6 / 5) < 0.00025 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5))
  have hstep : ∀ n : ℕ, a (n + 1) ≤ (1 / 100 : ℝ) * a n := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hdiv : ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    have hratio : ((n + 3 : ℕ) : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 4 := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]; exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hexp_diff : Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5)) ≤
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5)) *
          Real.exp (-Real.pi * (6 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 3 : ℕ) : ℝ) ^ 2 - 1) - (((n + 2 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      nlinarith [Real.pi_pos]
    have h6 : Real.exp (-Real.pi * (6 : ℝ)) ≤ (0.044 : ℝ) ^ 6 := exp_neg_pi_mul_nat_lt 6 le_rfl
    calc a (n + 1)
      _ ≤ ((3 / 2 : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 4) *
            (Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (6 / 5)) *
              Real.exp (-Real.pi * (6 : ℝ))) :=
          mul_le_mul hratio hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((3 / 2 : ℝ) ^ 4 * Real.exp (-Real.pi * (6 : ℝ))) * a n := by simp only [a]; ring_nf
      _ ≤ ((3 / 2 : ℝ) ^ 4 * (0.044 : ℝ) ^ 6) * a n := by gcongr
      _ ≤ (1 / 100 : ℝ) * a n := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hgeom := Real.summable_and_tsum_le_geom (a := a) (fun _ ↦ by positivity)
    (by norm_num) (by norm_num : (1 / 100 : ℝ) < 1) hstep
  have ha0 : a 0 < 16 * 0.000013 := by
    have h36 := Real.exp_neg_pi_mul_lt_of_bound (18 / 5) 0.000013 10 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show a 0 = 16 * Real.exp (-Real.pi * (18 / 5 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h36 (by norm_num)
  exact hgeom.2.trans_lt ((div_lt_div_of_pos_right ha0 (by norm_num)).trans (by norm_num))

/-- Summability of the shifted Gaussian series $m \mapsto e^{-\frac{3}{5}\pi (m + a)^2}$. -/
theorem summable_shift_three_fifths_exp (a : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + a) ^ 2) :=
  (Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div 0
    (by norm_num : (0 : ℝ) < (3 / 5 : ℝ)⁻¹) (-a)).congr fun m ↦ by
    rw [pow_zero, one_mul, sub_neg_eq_add, div_inv_eq_mul]; congr 1; ring

/-- Uniform bound $\sum_{m \in \mathbb{Z}} e^{-\frac{3}{5}\pi (m + a)^2} \le 1.35$. -/
theorem tsum_shift_three_fifths_exp_le (a : ℝ) :
    (∑' m : ℤ, Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + a) ^ 2)) ≤ 1.35 := by
  refine (Real.tsum_exp_neg_pi_mul_add_sq_le_jacobiTheta₃ (by norm_num) a).trans ?_
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (by norm_num), Real.riemannPsi_def]
  let a : ℕ → ℝ := fun n ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (3 / 5 : ℝ))
  have hstep : ∀ n : ℕ, a (n + 1) ≤ (1 / 100 : ℝ) * a n := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp : a (n + 1) ≤ a n * Real.exp (-Real.pi * (9 / 5 : ℝ)) := by
      dsimp [a]; rw [← Real.exp_add, Real.exp_le_exp]; push_cast; nlinarith [Real.pi_pos]
    have h18 : Real.exp (-Real.pi * (9 / 5 : ℝ)) ≤ 1 / 100 :=
      (Real.exp_neg_pi_mul_lt_of_bound (9 / 5) 0.01 6 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])).le.trans (by norm_num)
    exact hexp.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h18 (Real.exp_pos _).le)
  have hgeom := Real.summable_and_tsum_le_geom (a := a) (fun _ ↦ (Real.exp_pos _).le)
    (by norm_num) (by norm_num : (1 / 100 : ℝ) < 1) hstep
  have ha0 : a 0 < 0.16 := by
    rw [show a 0 = Real.exp (-Real.pi * (3 / 5 : ℝ)) by dsimp [a]; norm_num]
    exact Real.exp_neg_pi_mul_lt_of_bound (3 / 5) 0.16 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hpsi : ∑' n : ℕ, a n ≤ 0.17 :=
    hgeom.2.trans ((div_le_div_of_nonneg_right ha0.le (by norm_num)).trans (by norm_num))
  linarith

/-- Exponential factorization bound for $n \ge 2$ on `regionRd`. -/
theorem rd_exp_ge_two_le {α y : ℝ} (hRd : (α, y) ∈ regionRd) (n : ℕ) (m : ℤ) :
    Real.exp (-Real.pi * α * rdQ (n : ℤ) m y) ≤
      Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
        Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
        Real.exp (-Real.pi * α * (((n : ℝ) ^ 2 - 4) * y)) *
        Real.exp (-Real.pi * (6 / 5 : ℝ) * ((m : ℝ) + (n : ℝ) / 2) ^ 2) := by
  obtain ⟨hα, _, _, hαy, _, hy2, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  have hq : (y + 1 / (4 * y)) + (8 / 3 : ℝ) * y + ((n : ℝ) ^ 2 - 4) * y +
      (6 / 5 : ℝ) / α * ((m : ℝ) + (n : ℝ) / 2) ^ 2 ≤ rdQ (n : ℤ) m y := by
    rw [rdQ_apply]; push_cast
    have h_inv : 1 / (4 * y) ≤ y / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h_m : (6 / 5 : ℝ) / α * ((m : ℝ) + (n : ℝ) / 2) ^ 2 ≤ ((m : ℝ) + (n : ℝ) / 2) ^ 2 / y := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hα_pos hy_pos]
      have hα_y : (6 / 5 : ℝ) * y ≤ α := (le_div_iff₀ hy_pos).mp hαy
      nlinarith [sq_nonneg ((m : ℝ) + (n : ℝ) / 2)]
    linarith
  have hex : Real.exp (-Real.pi * α * rdQ (n : ℤ) m y) ≤
      Real.exp (-Real.pi * α * ((y + 1 / (4 * y)) + (8 / 3 : ℝ) * y + ((n : ℝ) ^ 2 - 4) * y +
        (6 / 5 : ℝ) / α * ((m : ℝ) + (n : ℝ) / 2) ^ 2)) :=
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hq (mul_nonneg Real.pi_pos.le hα_pos.le); linarith)
  refine hex.trans_eq ?_; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; field_simp [hα_pos.ne']; ring

/-- Summability and numerical bound $\sum_{k \ge 0} (k+2)^4 0.044^{5k} \le 16.002$. -/
theorem tsum_nat_k2_pow4_exp_le :
    (Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)) ∧
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)) ≤ 16.002 := by
  let a : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)
  have hstep : ∀ k : ℕ, a (k + 1) ≤ (1 / 10000 : ℝ) * a k := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hdiv : ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    have h4 : ((k + 3 : ℕ) : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 * ((k + 2 : ℕ) : ℝ) ^ 4 := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]; exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hp : (0.044 : ℝ) ^ (5 * (k + 1)) = (0.044 : ℝ) ^ (5 * k) * (0.044 : ℝ) ^ 5 := by
      rw [← pow_add]; ring_nf
    calc a (k + 1)
      _ ≤ ((3 / 2 : ℝ) ^ 4 * ((k + 2 : ℕ) : ℝ) ^ 4) *
            ((0.044 : ℝ) ^ (5 * k) * (0.044 : ℝ) ^ 5) := by dsimp [a]; rw [hp]; gcongr
      _ = ((3 / 2 : ℝ) ^ 4 * (0.044 : ℝ) ^ 5) * a k := by dsimp [a]; ring
      _ ≤ (1 / 10000 : ℝ) * a k :=
          mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [a]; positivity)
  have hgeom := Real.summable_and_tsum_le_geom (a := a) (fun _ ↦ by dsimp [a]; positivity)
    (by norm_num) (by norm_num : (1 / 10000 : ℝ) < 1) hstep
  exact ⟨hgeom.1, hgeom.2.trans (by dsimp [a]; norm_num)⟩

/-- Uniform bound $e^{-\frac{8}{3} \pi \alpha y} \le 0.00017$ on `regionRd`. -/
theorem regionRd_exp_83_le {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) ≤ 0.00017 := by
  obtain ⟨_, _, _, _, hαy, _, _⟩ := regionRd_bounds hRd
  have h1 : Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) ≤ Real.exp (-Real.pi * (2.771 : ℝ)) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact h1.trans (Real.exp_neg_pi_mul_lt_of_bound 2.771 0.00017 10 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])).le

/-- Tail decay bound $e^{-\pi \alpha ((k + 2)^2 - 4) y} \le 0.044^{5k}$ on `regionRd`. -/
theorem regionRd_exp_k2_tail_le {α y : ℝ} (hRd : (α, y) ∈ regionRd) (k : ℕ) :
    Real.exp (-Real.pi * α * ((((k + 2 : ℕ) : ℝ) ^ 2 - 4) * y)) ≤ (0.044 : ℝ) ^ (5 * k) := by
  obtain ⟨_, _, _, _, hαy, _, _⟩ := regionRd_bounds hRd
  have hn4 : ((5 * k : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 4 := by
    cases k with
    | zero => norm_num
    | succ k => have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; nlinarith
  have hmul : ((5 * k : ℕ) : ℝ) ≤ α * ((((k + 2 : ℕ) : ℝ) ^ 2 - 4) * y) := by
    have hnn : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 4 := le_trans (by positivity) hn4
    calc ((5 * k : ℕ) : ℝ) = 1 * ((5 * k : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ (α * y) * (((k + 2 : ℕ) : ℝ) ^ 2 - 4) :=
          mul_le_mul (by linarith) hn4 (by positivity) (by positivity)
      _ = _ := by ring
  exact (exp_neg_pi_mul_nat_lt (5 * k) hmul).trans_eq' (by congr 1; ring)

end Papers.arxiv_2302_05042

end
