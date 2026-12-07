module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaïez, and Chuanju Xu,
"An efficient numerical method for the anisotropic phase field dendritic crystal growth model",
arXiv:2310.10506 (v1), https://arxiv.org/abs/2310.10506.
Original paper copyright (c) 2023 Yayu Guo, Mejdi Azaïez, and Chuanju Xu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double-Well Potential, Anisotropy Coefficients, and Surface-Energy Flux

This file formalizes the continuum nonlinearities and anisotropic surface-energy calculus from
Section 2 of Yayu Guo, Mejdi Azaïez, and Chuanju Xu, *"An efficient numerical method for the
anisotropic phase field dendritic crystal growth model"* (`arXiv:2310.10506v1`).

For a phase-field variable `φ : ℝ` with interface-width parameter `ε : ℝ` and spatial gradient
vector `g : EuclideanSpace ℝ (Fin d)`, the free energy combines the Ginzburg–Landau double-well
potential `F(φ) = (1 / (4 ε²)) (φ² - 1)²` with the anisotropic surface-energy density
`(1 / 2) ‖m(g) • g‖²`. We formalize both the two-dimensional `β`-fold trigonometric anisotropy
`m(g) = 1 + σ cos(β θ)` and the `d`-dimensional fourfold rational anisotropy
`m(g) = 1 - 3 σ + 4 σ (∑ᵢ gᵢ⁴) / ‖g‖⁴`, prove their exact equivalence for `β = 4` in two
dimensions, compute the variational gradient `H(g) = ∇ m(g)` away from the origin, establish the
everywhere Fréchet gradient of the surface-energy density (including at `g = 0`), and prove global
Lipschitz continuity of the resulting `1`-homogeneous anisotropic flux.

## Main declarations

* `Papers.arxiv_2310_10506.doubleWell`, `Papers.arxiv_2310_10506.doubleWellDeriv`: the
  double-well potential `F(φ) = (1 / (4 ε²)) (φ² - 1)²` and its derivative
  `f(φ) = (1 / ε²) φ (φ² - 1)`, together with `hasDerivAt_doubleWell` and `deriv_doubleWell`.
* `Papers.arxiv_2310_10506.polarAngle2D`, `Papers.arxiv_2310_10506.anisotropy2D`: the
  two-dimensional polar angle and `β`-fold anisotropy `1 + σ cos(β θ)`, connected to
  `Real.arctan (g 1 / g 0)` via `polarAngle2D_eq_arctan` and `anisotropy2D_eq_arctan_of_even`,
  vertical-axis evaluations `polarAngle2D_of_fst_zero_pos`, `polarAngle2D_of_fst_zero_neg`, and
  `anisotropy2D_of_fst_zero_of_even`, with sharp bounds `one_sub_le_anisotropy2D`,
  `anisotropy2D_le_one_add`, `abs_anisotropy2D_le`, `anisotropy2D_pos`, and
  `one_sub_sq_le_anisotropy2D_sq`.
* `Papers.arxiv_2310_10506.quarticSum`, `Papers.arxiv_2310_10506.anisotropyFourfold`: the
  `d`-dimensional fourfold anisotropy coefficient, its factored forms
  (`anisotropyFourfold_eq_factored`, `anisotropyFourfold_two_eq_factored`,
  `anisotropyFourfold_three_eq_factored`), two-dimensional trigonometric equivalence
  `anisotropyFourfold_two_eq_anisotropy2D`, Cauchy–Schwarz inequality
  `norm_pow_four_le_dim_mul_quarticSum`, and sharp 2D/3D lower bounds.
* `Papers.arxiv_2310_10506.diagVec3`, `Papers.arxiv_2310_10506.anisotropyFourfold_diagVec3`,
  `Papers.arxiv_2310_10506.anisotropyFourfold_diagVec3_sq_lt`,
  `Papers.arxiv_2310_10506.anisotropyFourfold_three_fifths_smul_diagVec3`,
  `Papers.arxiv_2310_10506.exists_ne_zero_anisotropyFourfold_three_eq_zero`,
  `Papers.arxiv_2310_10506.exists_ne_zero_anisotropyFourfold_three_sq_lt`: evaluation and
  vanishing of the three-dimensional fourfold coefficient along `(1, 1, 1)`, across `[3 / 5, 1)`,
  and refutation of `(1 - σ)² ≤ m(g)²` for every `0 < σ < 1`.
* `Papers.arxiv_2310_10506.anisotropyFourfoldGrad`,
  `Papers.arxiv_2310_10506.hasGradientAt_anisotropyFourfold`: the gradient `H(g) = ∇ m(g)` of
  fourfold anisotropy on `g ≠ 0` and its explicit 2D and 3D coordinate formulas.
* `Papers.arxiv_2310_10506.surfaceDensity`, `Papers.arxiv_2310_10506.anisotropicFlux`,
  `Papers.arxiv_2310_10506.hasGradientAt_surfaceDensity_fourfold`,
  `Papers.arxiv_2310_10506.anisotropicFlux_fourfold_two_of_snd_zero`,
  `Papers.arxiv_2310_10506.exists_lipschitzWith_anisotropicFlux_fourfold`: the surface-energy
  density `(1 / 2) ‖m(g) • g‖²`, its everywhere gradient `m(g)² g + ‖g‖² m(g) H(g)` across
  `g = 0`, axis-aligned specialization in 2D, and global Lipschitz continuity on
  `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

* Section 2 (`arXiv:2310.10506v1`, eq. `(2.1)`): `doubleWell`, `doubleWellDeriv`,
  `hasDerivAt_doubleWell`, `surfaceDensity`.
* Section 2 (`arXiv:2310.10506v1`, unnumbered `β`-fold formula and eqs. `(2.2)`–`(2.3)`):
  `anisotropy2D`, `anisotropy2D_eq_arctan_of_even`, `anisotropyFourfold`,
  `anisotropyFourfold_two_eq_factored`, `anisotropyFourfold_three_eq_factored`,
  `anisotropyFourfold_two_eq_anisotropy2D`.
* Section 2 (`arXiv:2310.10506v1`, eq. `(2.4a)` and unnumbered formulas for `δE / δφ` and
  `H(φ)`): `anisotropyFourfoldGrad`, `anisotropyFourfoldGrad_two_zero`,
  `anisotropyFourfoldGrad_two_one`, `anisotropyFourfoldGrad_three_zero`,
  `anisotropyFourfoldGrad_three_one`, `anisotropyFourfoldGrad_three_two`,
  `hasGradientAt_anisotropyFourfold`, `anisotropicFlux`, `hasGradientAt_surfaceDensity_fourfold`.
-/

public section

namespace Papers.arxiv_2310_10506

open scoped Gradient RealInnerProductSpace

/-! ### Double-well potential and its derivative -/

/-- The Ginzburg–Landau double-well potential `F(φ) = (1 / (4 ε²)) (φ² - 1)²`. -/
noncomputable def doubleWell (ε φ : ℝ) : ℝ :=
  1 / (4 * ε ^ 2) * (φ ^ 2 - 1) ^ 2

/-- The derivative `f(φ) = (1 / ε²) φ (φ² - 1)` of the double-well potential `doubleWell ε`. -/
noncomputable def doubleWellDeriv (ε φ : ℝ) : ℝ :=
  1 / ε ^ 2 * φ * (φ ^ 2 - 1)

theorem doubleWell_def (ε φ : ℝ) :
    doubleWell ε φ = 1 / (4 * ε ^ 2) * (φ ^ 2 - 1) ^ 2 := by rfl

theorem doubleWellDeriv_def (ε φ : ℝ) :
    doubleWellDeriv ε φ = 1 / ε ^ 2 * φ * (φ ^ 2 - 1) := by rfl

@[simp, grind =] theorem doubleWell_one (ε : ℝ) : doubleWell ε 1 = 0 := by simp [doubleWell]

@[simp, grind =] theorem doubleWell_neg_one (ε : ℝ) : doubleWell ε (-1) = 0 := by simp [doubleWell]

@[simp, grind =]
theorem doubleWellDeriv_zero (ε : ℝ) : doubleWellDeriv ε 0 = 0 := by simp [doubleWellDeriv]

@[simp, grind =]
theorem doubleWellDeriv_one (ε : ℝ) : doubleWellDeriv ε 1 = 0 := by simp [doubleWellDeriv]

@[simp, grind =]
theorem doubleWellDeriv_neg_one (ε : ℝ) : doubleWellDeriv ε (-1) = 0 := by simp [doubleWellDeriv]

/-- The double-well potential `doubleWell ε φ` is nonnegative for all `ε, φ : ℝ`. -/
theorem doubleWell_nonneg (ε φ : ℝ) : 0 ≤ doubleWell ε φ := by
  unfold doubleWell; positivity

/-- For `ε ≠ 0`, the double-well potential vanishes precisely at the pure phases `φ = ±1`. -/
theorem doubleWell_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) {φ : ℝ} :
    doubleWell ε φ = 0 ↔ φ = 1 ∨ φ = -1 := by
  have hc : 1 / (4 * ε ^ 2) ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε))
  rw [doubleWell, mul_eq_zero, or_iff_right hc, sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]

/-- The double-well potential `doubleWell ε` is an even function of `φ`. -/
theorem doubleWell_even (ε φ : ℝ) : doubleWell ε (-φ) = doubleWell ε φ := by simp [doubleWell]

/-- The double-well derivative `doubleWellDeriv ε` is an odd function of `φ`. -/
theorem doubleWellDeriv_odd (ε φ : ℝ) : doubleWellDeriv ε (-φ) = -doubleWellDeriv ε φ := by
  unfold doubleWellDeriv; ring

/-- The double-well potential `doubleWell ε` has derivative `doubleWellDeriv ε φ` at every `φ`. -/
theorem hasDerivAt_doubleWell (ε φ : ℝ) :
    HasDerivAt (doubleWell ε) (doubleWellDeriv ε φ) φ := by
  unfold doubleWell doubleWellDeriv
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * φ) φ := by
    simpa using ((hasDerivAt_id φ).pow 2).sub_const (1 : ℝ)
  refine ((h1.pow 2).const_mul (1 / (4 * ε ^ 2))).congr_deriv ?_
  rw [one_div, mul_inv]
  ring

/-- The `deriv` of `doubleWell ε` at `φ` equals `doubleWellDeriv ε φ`. -/
theorem deriv_doubleWell (ε φ : ℝ) : deriv (doubleWell ε) φ = doubleWellDeriv ε φ :=
  (hasDerivAt_doubleWell ε φ).deriv

/-! ### Two-dimensional `β`-fold anisotropy -/

/-- The polar angle `θ ∈ (-π, π]` of a vector `g ∈ ℝ²`, defined as `Complex.arg ⟨g 0, g 1⟩`. -/
noncomputable def polarAngle2D (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨g 0, g 1⟩

/-- The two-dimensional `β`-fold anisotropy coefficient `m(g) = 1 + σ cos(β θ)` for `g ≠ 0`,
extended by `1` at `g = 0`. -/
noncomputable def anisotropy2D (σ : ℝ) (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if g = 0 then 1 else 1 + σ * Real.cos ((β : ℝ) * polarAngle2D g)

theorem polarAngle2D_def (g : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2D g = Complex.arg ⟨g 0, g 1⟩ := by rfl

theorem anisotropy2D_def (σ : ℝ) (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) :
    anisotropy2D σ β g = if g = 0 then 1 else 1 + σ * Real.cos ((β : ℝ) * polarAngle2D g) := by rfl

@[simp, grind =]
theorem polarAngle2D_zero : polarAngle2D 0 = 0 := by
  have hz : (⟨(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [polarAngle2D, hz, Complex.arg_zero]

@[simp, grind =]
theorem anisotropy2D_zero_sigma (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) :
    anisotropy2D 0 β g = 1 := by simp [anisotropy2D]

@[simp, grind =]
theorem anisotropy2D_zero_vec (σ : ℝ) (β : ℕ) : anisotropy2D σ β 0 = 1 := by simp [anisotropy2D]

/-- Positive scalar multiplication leaves `polarAngle2D` invariant. -/
theorem polarAngle2D_smul_pos {c : ℝ} (hc : 0 < c) (g : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2D (c • g) = polarAngle2D g := by
  have hz : (⟨(c • g) 0, (c • g) 1⟩ : ℂ) = (c : ℂ) * ⟨g 0, g 1⟩ := by apply Complex.ext <;> simp
  rw [polarAngle2D, polarAngle2D, hz, Complex.arg_real_mul _ hc]

/-- Positive scalar multiplication leaves `anisotropy2D σ β` invariant. -/
theorem anisotropy2D_smul_pos (σ : ℝ) (β : ℕ) {c : ℝ} (hc : 0 < c)
    (g : EuclideanSpace ℝ (Fin 2)) :
    anisotropy2D σ β (c • g) = anisotropy2D σ β g := by
  by_cases hg : g = 0
  · simp [hg]
  · simp [anisotropy2D, hg, smul_ne_zero hc.ne' hg, polarAngle2D_smul_pos hc]

/-- On the open right half-plane `0 < g 0`, `polarAngle2D g` agrees with `Real.arctan (g 1 / g 0)`.
-/
theorem polarAngle2D_eq_arctan {g : EuclideanSpace ℝ (Fin 2)} (hg : 0 < g 0) :
    polarAngle2D g = Real.arctan (g 1 / g 0) :=
  (Real.arctan_eq_of_tan_eq (Complex.tan_arg ⟨g 0, g 1⟩)
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hg)))).symm

/-- For even fold number `β` (including fourfold `β = 4` and sixfold `β = 6` anisotropy) and any
`g` with `g 0 ≠ 0`, `anisotropy2D σ β g` coincides with `1 + σ cos(β arctan(g 1 / g 0))` on both
half-planes `g 0 > 0` and `g 0 < 0`. -/
theorem anisotropy2D_eq_arctan_of_even (σ : ℝ) {β : ℕ} {g : EuclideanSpace ℝ (Fin 2)}
    (hβ : Even β) (hg : g 0 ≠ 0) :
    anisotropy2D σ β g = 1 + σ * Real.cos ((β : ℝ) * Real.arctan (g 1 / g 0)) := by
  have hg0 : g ≠ 0 := fun h ↦ hg (by simp [h])
  rw [anisotropy2D, ite_eq_right hg0]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · have hpos' : 0 < (-g) 0 := by simpa using neg_pos.mpr hneg
    have harctan : polarAngle2D (-g) = Real.arctan (g 1 / g 0) := by
      simpa [neg_div_neg_eq] using polarAngle2D_eq_arctan hpos'
    let z : ℂ := ⟨g 0, g 1⟩
    have hneg_z : (⟨(-g) 0, (-g) 1⟩ : ℂ) = -z := by apply Complex.ext <;> simp [z]
    obtain ⟨k, rfl⟩ := hβ
    have hshift : polarAngle2D g = polarAngle2D (-g) + Real.pi ∨
        polarAngle2D g = polarAngle2D (-g) - Real.pi := by
      rcases lt_trichotomy (g 1) 0 with him | him | him
      · right
        have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := z) him
        rw [polarAngle2D, polarAngle2D, hneg_z]; linarith
      · left
        rw [show polarAngle2D g = Real.pi from Complex.arg_eq_pi_iff.mpr ⟨hneg, him⟩,
          harctan, him, zero_div, Real.arctan_zero, zero_add]
      · left
        have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := z) him
        rw [polarAngle2D, polarAngle2D, hneg_z]; linarith
    rcases hshift with hshift | hshift
    · have hmul : ((k + k : ℕ) : ℝ) * polarAngle2D g =
          ((k + k : ℕ) : ℝ) * polarAngle2D (-g) + (k : ℤ) * (2 * Real.pi) := by
        rw [hshift]; push_cast; ring
      rw [hmul, Real.cos_add_int_mul_two_pi, harctan]
    · have hmul : ((k + k : ℕ) : ℝ) * polarAngle2D (-g) =
          ((k + k : ℕ) : ℝ) * polarAngle2D g + (k : ℤ) * (2 * Real.pi) := by
        rw [hshift]; push_cast; ring
      have hcos : Real.cos (((k + k : ℕ) : ℝ) * polarAngle2D g) =
          Real.cos (((k + k : ℕ) : ℝ) * polarAngle2D (-g)) := by
        rw [hmul, Real.cos_add_int_mul_two_pi]
      rw [hcos, harctan]
  · rw [polarAngle2D_eq_arctan hpos]

/-- For `0 ≤ σ`, the two-dimensional `β`-fold anisotropy coefficient is bounded below by `1 - σ`. -/
theorem one_sub_le_anisotropy2D {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) :
    1 - σ ≤ anisotropy2D σ β g := by
  rw [anisotropy2D]; split_ifs
  · linarith
  · nlinarith [Real.neg_one_le_cos ((β : ℝ) * polarAngle2D g)]

/-- For `0 ≤ σ`, the two-dimensional `β`-fold anisotropy coefficient is bounded above by `1 + σ`. -/
theorem anisotropy2D_le_one_add {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) :
    anisotropy2D σ β g ≤ 1 + σ := by
  rw [anisotropy2D]; split_ifs
  · linarith
  · nlinarith [Real.cos_le_one ((β : ℝ) * polarAngle2D g)]

/-- For `0 ≤ σ < 1`, the two-dimensional `β`-fold anisotropy coefficient is strictly positive. -/
theorem anisotropy2D_pos {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (β : ℕ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    0 < anisotropy2D σ β g := by linarith [one_sub_le_anisotropy2D hσ0 β g]

/-- For `0 ≤ σ < 1`, the square of the two-dimensional `β`-fold anisotropy coefficient is bounded
below by `(1 - σ) ^ 2`. -/
theorem one_sub_sq_le_anisotropy2D_sq {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (β : ℕ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (1 - σ) ^ 2 ≤ (anisotropy2D σ β g) ^ 2 := by nlinarith [one_sub_le_anisotropy2D hσ0 β g]

/-- On the positive vertical axis `g 0 = 0`, `0 < g 1`, `polarAngle2D g` equals `π / 2`. -/
theorem polarAngle2D_of_fst_zero_pos {g : EuclideanSpace ℝ (Fin 2)} (hg0 : g 0 = 0)
    (hg1 : 0 < g 1) : polarAngle2D g = Real.pi / 2 := by
  have hz : (⟨g 0, g 1⟩ : ℂ) = (g 1 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hg0]
  rw [polarAngle2D, hz, Complex.arg_real_mul Complex.I hg1, Complex.arg_I]

/-- On the negative vertical axis `g 0 = 0`, `g 1 < 0`, `polarAngle2D g` equals `-π / 2`. -/
theorem polarAngle2D_of_fst_zero_neg {g : EuclideanSpace ℝ (Fin 2)} (hg0 : g 0 = 0)
    (hg1 : g 1 < 0) : polarAngle2D g = -(Real.pi / 2) := by
  have hz : (⟨g 0, g 1⟩ : ℂ) = ((-g 1 : ℝ) : ℂ) * (-Complex.I) := by
    apply Complex.ext <;> simp [hg0]
  have hpos : 0 < -g 1 := neg_pos.mpr hg1
  rw [polarAngle2D, hz, Complex.arg_real_mul (-Complex.I) hpos, Complex.arg_neg_I]

/-- Along the vertical axis `g 0 = 0`, `g 1 ≠ 0` with even fold number `2 * k`,
`anisotropy2D σ (2 * k) g = 1 + σ * (-1) ^ k` (giving `1 + σ` for fourfold `β = 4` and `1 - σ`
for sixfold `β = 6`, matching the true normal limit rather than `arctan(g 1 / 0) = 0`). -/
theorem anisotropy2D_of_fst_zero_of_even (σ : ℝ) (k : ℕ) {g : EuclideanSpace ℝ (Fin 2)}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) :
    anisotropy2D σ (2 * k) g = 1 + σ * (-1 : ℝ) ^ k := by
  have hg : g ≠ 0 := fun h ↦ hg1 (by simp [h])
  rw [anisotropy2D, ite_eq_right hg]
  rcases lt_or_gt_of_ne hg1 with hneg | hpos
  · rw [polarAngle2D_of_fst_zero_neg hg0 hneg]
    have hmul : ((2 * k : ℕ) : ℝ) * -(Real.pi / 2) = -((k : ℝ) * Real.pi) := by
      push_cast; ring
    rw [hmul, Real.cos_neg, Real.cos_nat_mul_pi]
  · rw [polarAngle2D_of_fst_zero_pos hg0 hpos]
    have hmul : ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by
      push_cast; ring
    rw [hmul, Real.cos_nat_mul_pi]

/-- Uniform bound `|anisotropy2D σ β g| ≤ 1 + |σ|` valid for all `σ : ℝ`, `β : ℕ`, and `g`. -/
theorem abs_anisotropy2D_le (σ : ℝ) (β : ℕ) (g : EuclideanSpace ℝ (Fin 2)) :
    |anisotropy2D σ β g| ≤ 1 + |σ| := by
  rw [anisotropy2D]
  split_ifs
  · rw [abs_one]; linarith [abs_nonneg σ]
  · calc |1 + σ * Real.cos ((β : ℝ) * polarAngle2D g)|
        ≤ |1| + |σ * Real.cos ((β : ℝ) * polarAngle2D g)| := abs_add_le _ _
      _ = 1 + |σ| * |Real.cos ((β : ℝ) * polarAngle2D g)| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |σ| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 1 + |σ| := by ring

/-! ### `d`-dimensional fourfold anisotropy -/

/-- Sum of fourth powers `∑ᵢ (g i)⁴` of the Euclidean coordinates of `g`. -/
noncomputable def quarticSum {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (g i) ^ 4

/-- The `d`-dimensional fourfold anisotropy coefficient
`m(g) = 1 - 3 σ + 4 σ (∑ᵢ gᵢ⁴) / ‖g‖⁴` for `g ≠ 0`, extended by `1` at `g = 0`. -/
noncomputable def anisotropyFourfold {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if g = 0 then 1 else 1 - 3 * σ + 4 * σ * (quarticSum g / ‖g‖ ^ 4)

theorem quarticSum_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    quarticSum g = ∑ i : Fin d, (g i) ^ 4 := by rfl

theorem anisotropyFourfold_def {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfold σ g =
      if g = 0 then 1 else 1 - 3 * σ + 4 * σ * (quarticSum g / ‖g‖ ^ 4) := by rfl

@[simp, grind =]
theorem quarticSum_zero {d : ℕ} : quarticSum (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [quarticSum]

/-- `quarticSum` is homogeneous of degree `4` under scalar multiplication. -/
theorem quarticSum_smul {d : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    quarticSum (c • g) = c ^ 4 * quarticSum g := by
  simp_rw [quarticSum, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Explicit coordinate expansion of `quarticSum` in dimension `2`. -/
theorem quarticSum_two (g : EuclideanSpace ℝ (Fin 2)) :
    quarticSum g = g 0 ^ 4 + g 1 ^ 4 := by simp [quarticSum, Fin.sum_univ_two]

/-- Explicit coordinate expansion of `quarticSum` in dimension `3`. -/
theorem quarticSum_three (g : EuclideanSpace ℝ (Fin 3)) :
    quarticSum g = g 0 ^ 4 + g 1 ^ 4 + g 2 ^ 4 := by simp [quarticSum, Fin.sum_univ_three]

@[simp, grind =]
theorem anisotropyFourfold_zero_sigma {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfold 0 g = 1 := by simp [anisotropyFourfold]

@[simp, grind =]
theorem anisotropyFourfold_zero_vec {d : ℕ} (σ : ℝ) :
    anisotropyFourfold σ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [anisotropyFourfold]

/-- The fourfold anisotropy coefficient is `0`-homogeneous under nonzero scalar multiplication. -/
theorem anisotropyFourfold_smul {d : ℕ} (σ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfold σ (c • g) = anisotropyFourfold σ g := by
  by_cases hg : g = 0
  · simp [hg]
  · have hnorm : ‖c • g‖ ^ 4 = c ^ 4 * ‖g‖ ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, Even.pow_abs (by decide)]
    simp only [anisotropyFourfold, smul_ne_zero hc hg, hg, ↓reduceIte, quarticSum_smul, hnorm,
      mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

/-- `quarticSum g` is nonnegative for every `g`. -/
theorem quarticSum_nonneg {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : 0 ≤ quarticSum g :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The sum of fourth powers of coordinates never exceeds the fourth power of the Euclidean norm. -/
theorem quarticSum_le_norm_pow_four {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    quarticSum g ≤ ‖g‖ ^ 4 := by
  have hsq : ∀ i : Fin d, (g i) ^ 2 ≤ ‖g‖ ^ 2 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)
  calc
    quarticSum g = ∑ i : Fin d, (g i) ^ 2 * (g i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin d, (g i) ^ 2 * ‖g‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg (g i))
    _ = ‖g‖ ^ 4 := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]; ring

/-- Factored form `(1 - 3 σ) (1 + (4 σ / (1 - 3 σ)) (quarticSum g / ‖g‖⁴))` of `anisotropyFourfold`
for `g ≠ 0` and `1 - 3 σ ≠ 0`. -/
theorem anisotropyFourfold_eq_factored {d : ℕ} {σ : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hg : g ≠ 0) (hσ : 1 - 3 * σ ≠ 0) :
    anisotropyFourfold σ g =
      (1 - 3 * σ) * (1 + 4 * σ / (1 - 3 * σ) * (quarticSum g / ‖g‖ ^ 4)) := by
  simp only [anisotropyFourfold, hg, ↓reduceIte]; field_simp

/-- Two-dimensional factored form `(1 - 3 σ) (1 + (4 σ / (1 - 3 σ)) ((g₀⁴ + g₁⁴) / ‖g‖⁴))` of
fourfold anisotropy for `g ≠ 0` and `1 - 3 σ ≠ 0`. -/
theorem anisotropyFourfold_two_eq_factored {σ : ℝ} {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ≠ 0) (hσ : 1 - 3 * σ ≠ 0) :
    anisotropyFourfold σ g =
      (1 - 3 * σ) * (1 + 4 * σ / (1 - 3 * σ) * ((g 0 ^ 4 + g 1 ^ 4) / ‖g‖ ^ 4)) := by
  rw [anisotropyFourfold_eq_factored hg hσ, quarticSum_two]

/-- Three-dimensional factored form
`(1 - 3 σ) (1 + (4 σ / (1 - 3 σ)) ((g₀⁴ + g₁⁴ + g₂⁴) / ‖g‖⁴))` of fourfold anisotropy for `g ≠ 0`
and `1 - 3 σ ≠ 0`. -/
theorem anisotropyFourfold_three_eq_factored {σ : ℝ} {g : EuclideanSpace ℝ (Fin 3)}
    (hg : g ≠ 0) (hσ : 1 - 3 * σ ≠ 0) :
    anisotropyFourfold σ g =
      (1 - 3 * σ) * (1 + 4 * σ / (1 - 3 * σ) * ((g 0 ^ 4 + g 1 ^ 4 + g 2 ^ 4) / ‖g‖ ^ 4)) := by
  rw [anisotropyFourfold_eq_factored hg hσ, quarticSum_three]

/-- In dimension `2`, the rational fourfold anisotropy `anisotropyFourfold σ` is identically equal
to the trigonometric fourfold anisotropy `anisotropy2D σ 4`. -/
theorem anisotropyFourfold_two_eq_anisotropy2D (σ : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    anisotropyFourfold σ g = anisotropy2D σ 4 g := by
  by_cases hg : g = 0
  · simp [hg]
  · simp only [anisotropyFourfold, anisotropy2D, hg, ↓reduceIte]
    let z : ℂ := ⟨g 0, g 1⟩
    set θ := polarAngle2D g
    have hre : ‖z‖ * Real.cos θ = g 0 := Complex.norm_mul_cos_arg z
    have him : ‖z‖ * Real.sin θ = g 1 := Complex.norm_mul_sin_arg z
    have hnorm4 : ‖z‖ ^ 4 = ‖g‖ ^ 4 := by
      have hns : ‖z‖ ^ 2 = ‖g‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        ring
      calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
        _ = ‖g‖ ^ 4 := by rw [hns]; ring
    have hdiv : quarticSum g / ‖g‖ ^ 4 = Real.cos θ ^ 4 + Real.sin θ ^ 4 := by
      have hq : quarticSum g = ‖g‖ ^ 4 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
        rw [quarticSum_two, ← hre, ← him, ← hnorm4]; ring
      rw [hq, mul_div_cancel_left₀ _ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hg))]
    have hcos4 : Real.cos ((4 : ℕ) * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
      rw [show ((4 : ℕ) : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
    have hsin4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
        _ = (1 - Real.cos θ ^ 2) ^ 2 := by rw [hsc]
    rw [hdiv, hsin4, hcos4]; ring

/-- Sharp Cauchy–Schwarz inequality between the Euclidean fourth power `‖g‖⁴` and `quarticSum g`:
`‖g‖⁴ ≤ d * ∑ᵢ gᵢ⁴`. -/
theorem norm_pow_four_le_dim_mul_quarticSum {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    ‖g‖ ^ 4 ≤ (d : ℝ) * quarticSum g := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [Subsingleton.elim g 0]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hnonneg : 0 ≤ ∑ i : Fin d, ((d : ℝ) * (g i) ^ 2 - ‖g‖ ^ 2) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin d, ((d : ℝ) * (g i) ^ 2 - ‖g‖ ^ 2) ^ 2 =
        (d : ℝ) * ((d : ℝ) * quarticSum g - ‖g‖ ^ 4) := by
      have h1 : ∀ i : Fin d, ((d : ℝ) * (g i) ^ 2 - ‖g‖ ^ 2) ^ 2 =
          (d : ℝ) ^ 2 * (g i) ^ 4 - 2 * (d : ℝ) * ‖g‖ ^ 2 * (g i) ^ 2 + ‖g‖ ^ 4 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← EuclideanSpace.real_norm_sq_eq, ← quarticSum_def]
      ring
    rw [hexp] at hnonneg
    nlinarith [mul_nonneg_iff.mp hnonneg]

/-- For `0 ≤ σ`, the `d`-dimensional fourfold anisotropy coefficient is at most `1 + σ`. -/
theorem anisotropyFourfold_le_one_add {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfold σ g ≤ 1 + σ := by
  by_cases hg : g = 0
  · simp [hg]; linarith
  · simp only [anisotropyFourfold, hg, ↓reduceIte]
    have hle : quarticSum g / ‖g‖ ^ 4 ≤ 1 :=
      (div_le_one (by positivity)).mpr (quarticSum_le_norm_pow_four g)
    nlinarith

/-- Uniform bound `|anisotropyFourfold σ g| ≤ 1 + 7 |σ|` valid for all `σ : ℝ` and all `g`. -/
theorem abs_anisotropyFourfold_le {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    |anisotropyFourfold σ g| ≤ 1 + 7 * |σ| := by
  by_cases hg : g = 0
  · simp [hg]
  · simp only [anisotropyFourfold, hg, ↓reduceIte]
    have hg4 : 0 < ‖g‖ ^ 4 := by positivity
    have hr0 : 0 ≤ quarticSum g / ‖g‖ ^ 4 := div_nonneg (quarticSum_nonneg g) hg4.le
    have hr1 : quarticSum g / ‖g‖ ^ 4 ≤ 1 :=
      (div_le_one hg4).mpr (quarticSum_le_norm_pow_four g)
    calc
      |1 - 3 * σ + 4 * σ * (quarticSum g / ‖g‖ ^ 4)|
          ≤ (|(1 : ℝ)| + |3 * σ|) + |4 * σ| * |quarticSum g / ‖g‖ ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        rw [← abs_mul]; gcongr; exact abs_sub _ _
      _ ≤ (1 + 3 * |σ|) + 4 * |σ| * 1 := by
        rw [abs_one, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr0]
        gcongr
      _ = 1 + 7 * |σ| := by ring

/-- In dimension `2`, for `0 ≤ σ`, the fourfold anisotropy coefficient is bounded below by
`1 - σ`. -/
theorem one_sub_le_anisotropyFourfold_two {σ : ℝ} (hσ : 0 ≤ σ) (g : EuclideanSpace ℝ (Fin 2)) :
    1 - σ ≤ anisotropyFourfold σ g := by
  rw [anisotropyFourfold_two_eq_anisotropy2D]; exact one_sub_le_anisotropy2D hσ 4 g

/-- In dimension `2`, for `0 ≤ σ < 1`, the fourfold anisotropy coefficient is strictly positive. -/
theorem anisotropyFourfold_two_pos {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (g : EuclideanSpace ℝ (Fin 2)) :
    0 < anisotropyFourfold σ g := by linarith [one_sub_le_anisotropyFourfold_two hσ0 g]

/-- In dimension `2`, for `0 ≤ σ < 1`, `(1 - σ)² ≤ (anisotropyFourfold σ g)²`. -/
theorem one_sub_sq_le_anisotropyFourfold_two_sq {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (1 - σ) ^ 2 ≤ (anisotropyFourfold σ g) ^ 2 := by
  nlinarith [one_sub_le_anisotropyFourfold_two hσ0 g]

/-- Sharp three-dimensional lower bound: for `0 ≤ σ`, `1 - (5 / 3) σ ≤ anisotropyFourfold σ g` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem one_sub_five_thirds_mul_le_anisotropyFourfold_three {σ : ℝ} (hσ : 0 ≤ σ)
    (g : EuclideanSpace ℝ (Fin 3)) :
    1 - 5 / 3 * σ ≤ anisotropyFourfold σ g := by
  by_cases hg : g = 0
  · simp [hg]; linarith
  · simp only [anisotropyFourfold, hg, ↓reduceIte]
    have hg4 : 0 < ‖g‖ ^ 4 := by positivity
    have hcs : 1 / 3 ≤ quarticSum g / ‖g‖ ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hg4]
      have h := norm_pow_four_le_dim_mul_quarticSum g
      norm_num at h; linarith
    nlinarith

/-- In dimension `3`, for `0 ≤ σ < 3 / 5`, the fourfold anisotropy coefficient is strictly
positive. -/
theorem anisotropyFourfold_three_pos {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 3 / 5)
    (g : EuclideanSpace ℝ (Fin 3)) :
    0 < anisotropyFourfold σ g := by
  linarith [one_sub_five_thirds_mul_le_anisotropyFourfold_three hσ0 g]

/-- Sharp three-dimensional squared lower bound: for `0 ≤ σ < 3 / 5`,
`(1 - (5 / 3) σ)² ≤ (anisotropyFourfold σ g)²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem one_sub_five_thirds_mul_sq_le_anisotropyFourfold_three_sq {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 3 / 5) (g : EuclideanSpace ℝ (Fin 3)) :
    (1 - 5 / 3 * σ) ^ 2 ≤ (anisotropyFourfold σ g) ^ 2 := by
  nlinarith [one_sub_five_thirds_mul_le_anisotropyFourfold_three hσ0 g]

/-- The body-diagonal vector `(1, 1, 1) ∈ EuclideanSpace ℝ (Fin 3)` attaining the minimum of the
three-dimensional fourfold anisotropy coefficient. -/
noncomputable def diagVec3 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1]

theorem diagVec3_def : diagVec3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1] := by rfl

@[simp, grind =] theorem diagVec3_apply (i : Fin 3) : diagVec3 i = 1 := by fin_cases i <;> rfl

/-- The body-diagonal vector `diagVec3` is nonzero. -/
theorem diagVec3_ne_zero : diagVec3 ≠ 0 := by
  intro h; have : diagVec3 0 = 0 := by simp [h]
  norm_num at this

private lemma norm_sq_diagVec3 : ‖diagVec3‖ ^ 2 = 3 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [diagVec3_apply]

private lemma quarticSum_diagVec3 : quarticSum diagVec3 = 3 := by
  rw [quarticSum_three]; norm_num [diagVec3_apply]

/-- Along `diagVec3 = (1, 1, 1)`, the three-dimensional fourfold anisotropy coefficient equals
`1 - (5 / 3) σ`, showing that `one_sub_five_thirds_mul_le_anisotropyFourfold_three` is sharp. -/
theorem anisotropyFourfold_diagVec3 (σ : ℝ) :
    anisotropyFourfold σ diagVec3 = 1 - 5 / 3 * σ := by
  have hnorm4 : ‖diagVec3‖ ^ 4 = 9 := by
    calc ‖diagVec3‖ ^ 4 = (‖diagVec3‖ ^ 2) ^ 2 := by ring
      _ = 9 := by rw [norm_sq_diagVec3]; norm_num
  rw [anisotropyFourfold, ite_eq_right diagVec3_ne_zero, quarticSum_diagVec3, hnorm4]; ring

/-- Along any nonzero scalar multiple `c • diagVec3`, the three-dimensional fourfold anisotropy
coefficient equals `1 - (5 / 3) σ`. -/
theorem anisotropyFourfold_smul_diagVec3 {c : ℝ} (hc : c ≠ 0) (σ : ℝ) :
    anisotropyFourfold σ (c • diagVec3) = 1 - 5 / 3 * σ := by
  rw [anisotropyFourfold_smul σ hc, anisotropyFourfold_diagVec3]

/-- For `0 < σ < 3 / 4`, the squared three-dimensional fourfold coefficient along `diagVec3` is
strictly smaller than the two-dimensional lower bound `(1 - σ)²`. -/
theorem anisotropyFourfold_diagVec3_sq_lt {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 3 / 4) :
    (anisotropyFourfold σ diagVec3) ^ 2 < (1 - σ) ^ 2 := by
  rw [anisotropyFourfold_diagVec3]; nlinarith

/-- At `σ = 3 / 5 ∈ [0, 1)`, the three-dimensional fourfold anisotropy coefficient vanishes along
every nonzero multiple of `diagVec3`. -/
theorem anisotropyFourfold_three_fifths_smul_diagVec3 {c : ℝ} (hc : c ≠ 0) :
    anisotropyFourfold (3 / 5) (c • diagVec3) = 0 := by
  rw [anisotropyFourfold_smul_diagVec3 hc]; norm_num

/-- For **every** `σ ∈ [3 / 5, 1)`, there exists a nonzero vector `g : EuclideanSpace ℝ (Fin 3)`
such that `anisotropyFourfold σ g = 0`, showing that no positive coercivity lower bound `cₘ > 0`
can hold anywhere on `[3 / 5, 1)` in three dimensions. -/
theorem exists_ne_zero_anisotropyFourfold_three_eq_zero {σ : ℝ} (hσ0 : 3 / 5 ≤ σ) (hσ1 : σ < 1) :
    ∃ g : EuclideanSpace ℝ (Fin 3), g ≠ 0 ∧ anisotropyFourfold σ g = 0 := by
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, t]
  have hv_ne : ∀ t : ℝ, v t ≠ 0 := by
    intro t h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
    simp [v] at h0
  have hv_eval : ∀ t : ℝ, anisotropyFourfold σ (v t) =
      1 - 3 * σ + 4 * σ * ((2 + t ^ 4) / (2 + t ^ 2) ^ 2) := by
    intro t
    have hnorm2 : ‖v t‖ ^ 2 = 2 + t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v]; ring
    have hnorm4 : ‖v t‖ ^ 4 = (2 + t ^ 2) ^ 2 := by
      calc ‖v t‖ ^ 4 = (‖v t‖ ^ 2) ^ 2 := by ring
        _ = (2 + t ^ 2) ^ 2 := by rw [hnorm2]
    have hq : quarticSum (v t) = 2 + t ^ 4 := by
      rw [quarticSum_three]
      simp [v]; ring
    rw [anisotropyFourfold, ite_eq_right (hv_ne t), hq, hnorm4]
  let f : ℝ → ℝ := fun t ↦ 1 - 3 * σ + 4 * σ * ((2 + t ^ 4) / (2 + t ^ 2) ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.add
      (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) ?_))
    intro t; positivity
  have hf0 : 0 ≤ f 0 := by
    have : f 0 = 1 - σ := by dsimp [f]; ring
    linarith
  have hf1 : f 1 ≤ 0 := by
    have : f 1 = 1 - 5 / 3 * σ := by dsimp [f]; ring
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont ⟨hf1, hf0⟩
  exact ⟨v t, hv_ne t, (hv_eval t).trans ht⟩

/-- For **every** `σ ∈ (0, 1)`, there exists a nonzero vector `g : EuclideanSpace ℝ (Fin 3)`
such that `(anisotropyFourfold σ g)² < (1 - σ)²`, refuting the dimension-independent lower bound
`m² ≥ (1 - σ)²` (`v11.tex` line 508) across the entire open interval `(0, 1)` in 3D. -/
theorem exists_ne_zero_anisotropyFourfold_three_sq_lt {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ g : EuclideanSpace ℝ (Fin 3), g ≠ 0 ∧ (anisotropyFourfold σ g) ^ 2 < (1 - σ) ^ 2 := by
  by_cases hlt : σ < 3 / 5
  · exact ⟨diagVec3, diagVec3_ne_zero,
      anisotropyFourfold_diagVec3_sq_lt hσ0 (lt_trans hlt (by norm_num))⟩
  · obtain ⟨g, hg, hzero⟩ := exists_ne_zero_anisotropyFourfold_three_eq_zero (not_lt.mp hlt) hσ1
    refine ⟨g, hg, ?_⟩
    rw [hzero, sq, zero_mul]
    exact sq_pos_of_pos (sub_pos.mpr hσ1)

/-! ### Variational derivative of fourfold anisotropy and surface-energy flux -/

/-- The gradient `H(g) = ∇ m(g)` of `anisotropyFourfold σ` away from the origin, extended by `0`
at `g = 0`. Its `i`-th Euclidean component for `g ≠ 0` is
`4 σ (4 / ‖g‖⁶) gᵢ (gᵢ² ‖g‖² - quarticSum g)`. -/
noncomputable def anisotropyFourfoldGrad {d : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    if g = 0 then 0
    else 4 * σ * (4 / ‖g‖ ^ 6) * (g i * ((g i) ^ 2 * ‖g‖ ^ 2 - quarticSum g))

theorem anisotropyFourfoldGrad_def {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfoldGrad σ g =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        if g = 0 then 0
        else 4 * σ * (4 / ‖g‖ ^ 6) * (g i * ((g i) ^ 2 * ‖g‖ ^ 2 - quarticSum g)) := by rfl

theorem anisotropyFourfoldGrad_apply {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    anisotropyFourfoldGrad σ g i =
      if g = 0 then 0
      else 4 * σ * (4 / ‖g‖ ^ 6) * (g i * ((g i) ^ 2 * ‖g‖ ^ 2 - quarticSum g)) := by rfl

@[simp, grind =]
theorem anisotropyFourfoldGrad_zero_vec {d : ℕ} (σ : ℝ) :
    anisotropyFourfoldGrad σ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp [anisotropyFourfoldGrad_apply]

@[simp, grind =]
theorem anisotropyFourfoldGrad_zero_sigma {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    anisotropyFourfoldGrad 0 g = 0 := by
  ext i; simp [anisotropyFourfoldGrad_apply]

/-- Euler orthogonality `⟪H(g), g⟫ = 0` for the gradient of the `0`-homogeneous fourfold
anisotropy coefficient. -/
theorem inner_anisotropyFourfoldGrad_self {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    ⟪anisotropyFourfoldGrad σ g, g⟫ = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [PiLp.inner_apply]
    have h1 : ∀ i : Fin d, ⟪anisotropyFourfoldGrad σ g i, g i⟫ =
        4 * σ * (4 / ‖g‖ ^ 6) * ((g i) ^ 4 * ‖g‖ ^ 2 - (g i) ^ 2 * quarticSum g) := fun i ↦ by
      rw [RCLike.inner_apply, conj_trivial, anisotropyFourfoldGrad_apply, ite_eq_right hg]; ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← quarticSum_def, ← EuclideanSpace.real_norm_sq_eq]
    ring

/-- First component of `anisotropyFourfoldGrad` in dimension `2` for `g ≠ 0`:
`4 σ (4 / ‖g‖⁶) (g₀ (g₀² g₁² - g₁⁴))`. -/
theorem anisotropyFourfoldGrad_two_zero (σ : ℝ) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) :
    anisotropyFourfoldGrad σ g 0 =
      4 * σ * (4 / ‖g‖ ^ 6) * (g 0 * (g 0 ^ 2 * g 1 ^ 2 - g 1 ^ 4)) := by
  rw [anisotropyFourfoldGrad_apply, ite_eq_right hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, quarticSum_two]; ring

/-- Second component of `anisotropyFourfoldGrad` in dimension `2` for `g ≠ 0`:
`4 σ (4 / ‖g‖⁶) (g₁ (g₀² g₁² - g₀⁴))`. -/
theorem anisotropyFourfoldGrad_two_one (σ : ℝ) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) :
    anisotropyFourfoldGrad σ g 1 =
      4 * σ * (4 / ‖g‖ ^ 6) * (g 1 * (g 0 ^ 2 * g 1 ^ 2 - g 0 ^ 4)) := by
  rw [anisotropyFourfoldGrad_apply, ite_eq_right hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, quarticSum_two]; ring

/-- First component of `anisotropyFourfoldGrad` in dimension `3` for `g ≠ 0`:
`4 σ (4 / ‖g‖⁶) (g₀ (g₀² g₁² + g₀² g₂² - g₁⁴ - g₂⁴))`. -/
theorem anisotropyFourfoldGrad_three_zero (σ : ℝ) {g : EuclideanSpace ℝ (Fin 3)} (hg : g ≠ 0) :
    anisotropyFourfoldGrad σ g 0 =
      4 * σ * (4 / ‖g‖ ^ 6) *
        (g 0 * (g 0 ^ 2 * g 1 ^ 2 + g 0 ^ 2 * g 2 ^ 2 - g 1 ^ 4 - g 2 ^ 4)) := by
  rw [anisotropyFourfoldGrad_apply, ite_eq_right hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, quarticSum_three]; ring

/-- Second component of `anisotropyFourfoldGrad` in dimension `3` for `g ≠ 0`:
`4 σ (4 / ‖g‖⁶) (g₁ (g₁² g₂² + g₀² g₁² - g₀⁴ - g₂⁴))`. -/
theorem anisotropyFourfoldGrad_three_one (σ : ℝ) {g : EuclideanSpace ℝ (Fin 3)} (hg : g ≠ 0) :
    anisotropyFourfoldGrad σ g 1 =
      4 * σ * (4 / ‖g‖ ^ 6) *
        (g 1 * (g 1 ^ 2 * g 2 ^ 2 + g 0 ^ 2 * g 1 ^ 2 - g 0 ^ 4 - g 2 ^ 4)) := by
  rw [anisotropyFourfoldGrad_apply, ite_eq_right hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, quarticSum_three]; ring

/-- Third component of `anisotropyFourfoldGrad` in dimension `3` for `g ≠ 0`:
`4 σ (4 / ‖g‖⁶) (g₂ (g₀² g₂² + g₁² g₂² - g₀⁴ - g₁⁴))`. -/
theorem anisotropyFourfoldGrad_three_two (σ : ℝ) {g : EuclideanSpace ℝ (Fin 3)} (hg : g ≠ 0) :
    anisotropyFourfoldGrad σ g 2 =
      4 * σ * (4 / ‖g‖ ^ 6) *
        (g 2 * (g 0 ^ 2 * g 2 ^ 2 + g 1 ^ 2 * g 2 ^ 2 - g 0 ^ 4 - g 1 ^ 4)) := by
  rw [anisotropyFourfoldGrad_apply, ite_eq_right hg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, quarticSum_three]; ring

/-- Along the body-diagonal line `c • diagVec3`, the gradient `anisotropyFourfoldGrad σ` vanishes
identically (confirming criticality at the minimum direction). -/
theorem anisotropyFourfoldGrad_smul_diagVec3 (σ c : ℝ) :
    anisotropyFourfoldGrad σ (c • diagVec3) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · ext i
    have hns : ‖c • diagVec3‖ ^ 2 = 3 * c ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_diagVec3]; ring
    rw [anisotropyFourfoldGrad_apply, ite_eq_right (smul_ne_zero hc diagVec3_ne_zero), hns,
      quarticSum_smul, quarticSum_diagVec3]
    simp only [PiLp.smul_apply, diagVec3_apply, smul_eq_mul, mul_one, PiLp.zero_apply]; ring

private lemma hasFDerivAt_quarticSum {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt quarticSum
      (∑ i : Fin d, (4 • (g i) ^ 3) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) g := by
  unfold quarticSum
  simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 g i).pow 4

private lemma hasFDerivAt_norm_pow_four {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4)
      ((2 • ‖g‖ ^ 2) • (2 • innerSL ℝ g)) g := by
  convert (((hasStrictFDerivAt_norm_sq g).hasFDerivAt).pow 2) using 1
  · ext x; ring
  · simp

/-- At every nonzero gradient vector `g ≠ 0`, `anisotropyFourfold σ` has Euclidean gradient
`anisotropyFourfoldGrad σ g`. -/
theorem hasGradientAt_anisotropyFourfold {d : ℕ} (σ : ℝ)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    HasGradientAt (anisotropyFourfold σ) (anisotropyFourfoldGrad σ g) g := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg_norm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hg4 : ‖g‖ ^ 4 ≠ 0 := pow_ne_zero 4 hg_norm
  have hN_inv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 4)⁻¹)
      (-((‖g‖ ^ 4) ^ 2)⁻¹ • ((2 • ‖g‖ ^ 2) • (2 • innerSL ℝ g))) g :=
    (hasDerivAt_inv hg4).comp_hasFDerivAt g (hasFDerivAt_norm_pow_four g)
  have hdiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ quarticSum x / ‖x‖ ^ 4)
      (quarticSum g • (-((‖g‖ ^ 4) ^ 2)⁻¹ • ((2 • ‖g‖ ^ 2) • (2 • innerSL ℝ g))) +
        (‖g‖ ^ 4)⁻¹ •
          ∑ i : Fin d, (4 • (g i) ^ 3) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) g := by
    simpa only [div_eq_mul_inv] using (hasFDerivAt_quarticSum g).fun_mul hN_inv
  have hraw : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - 3 * σ + 4 * σ * (quarticSum x / ‖x‖ ^ 4))
      ((4 * σ) • (quarticSum g • (-((‖g‖ ^ 4) ^ 2)⁻¹ • ((2 • ‖g‖ ^ 2) • (2 • innerSL ℝ g))) +
        (‖g‖ ^ 4)⁻¹ •
          ∑ i : Fin d, (4 • (g i) ^ 3) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)) g := by
    simpa using (hdiv.const_mul (4 * σ)).const_add (1 - 3 * σ)
  refine (hraw.congr_fderiv ?_).congr_of_eventuallyEq
    ((eventually_ne_nhds hg).mono fun x hx ↦ by simp [anisotropyFourfold, hx])
  ext v
  simp only [smul_apply, add_apply, sum_apply, PiLp.proj_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, anisotropyFourfoldGrad_apply, hg, ↓reduceIte]
  simp_rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hg_norm]; ring

/-- The anisotropic surface-energy density `(1 / 2) ‖m(g) • g‖²`. -/
noncomputable def surfaceDensity {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * ‖m g • g‖ ^ 2

/-- The anisotropic flux vector `m(g)² g + (‖g‖² m(g)) H(g)` appearing inside `-∇ · (...)` in the
variational derivative `δE / δφ`. -/
noncomputable def anisotropicFlux {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (m g) ^ 2 • g + (‖g‖ ^ 2 * m g) • H g

theorem surfaceDensity_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    surfaceDensity m g = 1 / 2 * ‖m g • g‖ ^ 2 := by rfl

theorem anisotropicFlux_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux m H g = (m g) ^ 2 • g + (‖g‖ ^ 2 * m g) • H g := by rfl

/-- Equivalent scalar-norm factorization `surfaceDensity m g = (1 / 2) m(g)² ‖g‖²`. -/
theorem surfaceDensity_eq_half_sq_mul_norm_sq {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    surfaceDensity m g = 1 / 2 * (m g) ^ 2 * ‖g‖ ^ 2 := by
  rw [surfaceDensity, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

@[simp, grind =]
theorem surfaceDensity_zero {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    surfaceDensity m 0 = 0 := by simp [surfaceDensity]

@[simp, grind =]
theorem anisotropicFlux_zero {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux m H 0 = 0 := by simp [anisotropicFlux]

/-- The surface-energy density `surfaceDensity m g` is nonnegative for all `m` and `g`. -/
theorem surfaceDensity_nonneg {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ surfaceDensity m g := by unfold surfaceDensity; positivity

/-- At any point `g` where `m` has Euclidean gradient `H g`, the surface-energy density
`surfaceDensity m` has Euclidean gradient `anisotropicFlux m H g`. -/
theorem hasGradientAt_surfaceDensity {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d)} (hm : HasGradientAt m (H g) g) :
    HasGradientAt (surfaceDensity m) (anisotropicFlux m H g) g := by
  rw [hasGradientAt_iff_hasFDerivAt] at hm ⊢
  have hu := (hm.pow 2).const_mul (1 / 2 : ℝ)
  have hv := (hasStrictFDerivAt_norm_sq g).hasFDerivAt
  refine ((hu.fun_mul hv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ surfaceDensity_eq_half_sq_mul_norm_sq m x)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    anisotropicFlux, inner_add_left, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- For every `g : EuclideanSpace ℝ (Fin d)` — including the singular origin `g = 0` — the fourfold
anisotropic surface-energy density `surfaceDensity (anisotropyFourfold σ)` is Fréchet differentiable
with Euclidean gradient `anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g`. -/
theorem hasGradientAt_surfaceDensity_fourfold {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (surfaceDensity (anisotropyFourfold σ))
      (anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g) g := by
  by_cases hg : g = 0
  · subst hg
    rw [anisotropicFlux_zero, hasGradientAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, surfaceDensity_zero, sub_zero, inner_zero_left]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hM_pos : 0 < 1 / 2 * (1 + 7 * |σ|) ^ 2 + 1 := by positivity
    let δ : ℝ := c / (1 / 2 * (1 + 7 * |σ|) ^ 2 + 1)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (div_pos hc hM_pos)] with
      h hh
    rw [mem_ball_zero_iff] at hh
    rw [surfaceDensity_eq_half_sq_mul_norm_sq, Real.norm_of_nonneg (by positivity)]
    have hm_sq : (anisotropyFourfold σ h) ^ 2 ≤ (1 + 7 * |σ|) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_pos (by positivity : (0 : ℝ) < 1 + 7 * |σ|)] using
        abs_anisotropyFourfold_le σ h)
    calc
      1 / 2 * (anisotropyFourfold σ h) ^ 2 * ‖h‖ ^ 2
          ≤ 1 / 2 * (1 + 7 * |σ|) ^ 2 * ‖h‖ ^ 2 := by gcongr
      _ ≤ (1 / 2 * (1 + 7 * |σ|) ^ 2 + 1) * ‖h‖ * ‖h‖ := by nlinarith [sq_nonneg ‖h‖]
      _ ≤ (1 / 2 * (1 + 7 * |σ|) ^ 2 + 1) * δ * ‖h‖ := by gcongr
      _ = c * ‖h‖ := by dsimp [δ]; rw [mul_div_cancel₀ _ hM_pos.ne']
  · exact hasGradientAt_surfaceDensity (hasGradientAt_anisotropyFourfold σ hg)

/-- The `gradient` of `surfaceDensity (anisotropyFourfold σ)` equals
`anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)` everywhere on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_surfaceDensity_fourfold {d : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    ∇ (surfaceDensity (anisotropyFourfold σ)) g =
      anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g :=
  (hasGradientAt_surfaceDensity_fourfold σ g).gradient

/-- In dimension `2`, along the horizontal axis `g 1 = 0`, the fourfold anisotropic flux simplifies
to `(1 + σ)² • g`. -/
theorem anisotropicFlux_fourfold_two_of_snd_zero (σ : ℝ) {g : EuclideanSpace ℝ (Fin 2)}
    (hg1 : g 1 = 0) :
    anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g = (1 + σ) ^ 2 • g := by
  by_cases hg : g = 0
  · simp [hg]
  · have hg0 : g 0 ≠ 0 := fun h0 ↦ hg (by ext i; fin_cases i <;> simp [h0, hg1])
    have hnorm4 : ‖g‖ ^ 4 = g 0 ^ 4 := by
      calc ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 := by ring
        _ = g 0 ^ 4 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg1]; ring
    have hm : anisotropyFourfold σ g = 1 + σ := by
      rw [anisotropyFourfold, ite_eq_right hg, quarticSum_two, hg1, hnorm4]
      field_simp [pow_ne_zero 4 hg0]; ring
    have hH : anisotropyFourfoldGrad σ g = 0 := by
      ext i; fin_cases i
      · simp [anisotropyFourfoldGrad_two_zero σ hg, hg1]
      · simp [anisotropyFourfoldGrad_two_one σ hg, hg1]
    simp [anisotropicFlux, hm, hH]

/-! ### Global Lipschitz continuity of the fourfold anisotropic flux -/

private noncomputable def unitFluxProfile {d : ℕ} (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - 3 * σ + 4 * σ * quarticSum u) ^ 2 • u +
    (1 - 3 * σ + 4 * σ * quarticSum u) •
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ 16 * σ * (u i * ((u i) ^ 2 - quarticSum u))

private lemma unitFluxProfile_zero {d : ℕ} (σ : ℝ) : unitFluxProfile (d := d) σ 0 = 0 := by
  ext i; simp [unitFluxProfile]

private lemma contDiff_unitFluxProfile {d : ℕ} (σ : ℝ) :
    ContDiff ℝ 1 (unitFluxProfile (d := d) σ) := by
  have hQ : ContDiff ℝ 1 (quarticSum (d := d)) := by unfold quarticSum; fun_prop
  have hm : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ 1 - 3 * σ + 4 * σ * quarticSum u) :=
    contDiff_const.add (contDiff_const.mul hQ)
  have hvec : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ 16 * σ * (u i * ((u i) ^ 2 - quarticSum u))) := by
    rw [contDiff_euclidean]; intro i
    have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff (n := 1)
    exact contDiff_const.mul (hi.mul ((hi.pow 2).sub hQ))
  exact ((hm.pow 2).smul contDiff_id).add (hm.smul hvec)

private lemma anisotropicFlux_fourfold_eq_norm_smul_unitFluxProfile {d : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g =
      ‖g‖ • unitFluxProfile σ (‖g‖⁻¹ • g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    have hqu : quarticSum (‖g‖⁻¹ • g) = quarticSum g / ‖g‖ ^ 4 := by
      rw [quarticSum_smul, inv_pow, div_eq_inv_mul]
    have hm : anisotropyFourfold σ g = 1 - 3 * σ + 4 * σ * quarticSum (‖g‖⁻¹ • g) := by
      rw [anisotropyFourfold, ite_eq_right hg, hqu]
    ext i
    simp only [anisotropicFlux, unitFluxProfile, anisotropyFourfoldGrad_apply, hg, ↓reduceIte,
      hm, hqu, PiLp.add_apply, PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul]
    field_simp [hgn]; ring

/-- The fourfold anisotropic flux is `1`-homogeneous (`J (t • g) = t • J g`) for every scalar
`t : ℝ` and vector `g : EuclideanSpace ℝ (Fin d)`. -/
theorem anisotropicFlux_fourfold_smul {d : ℕ} (σ t : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) (t • g) =
      t • anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) g := by
  by_cases ht : t = 0
  · simp [ht]
  · by_cases hg : g = 0
    · simp [hg]
    · have htg : t • g ≠ 0 := smul_ne_zero ht hg
      have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      have htn : ‖t • g‖ = |t| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
      ext i
      simp only [anisotropicFlux, anisotropyFourfold_smul σ ht g, anisotropyFourfoldGrad_apply,
        htg, hg, ↓reduceIte, quarticSum_smul, htn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show (|t| * ‖g‖) ^ 2 = t ^ 2 * ‖g‖ ^ 2 by rw [mul_pow, sq_abs],
        show (|t| * ‖g‖) ^ 6 = t ^ 6 * ‖g‖ ^ 6 by rw [mul_pow, Even.pow_abs (by decide)]]
      field_simp [ht, hgn]

private lemma norm_inv_smul_sub_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hid : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖y‖⁻¹ • (x - y) + ((‖y‖ - ‖x‖) / ‖y‖) • (‖x‖⁻¹ • x) := by
    rw [smul_sub, smul_smul, show (‖y‖ - ‖x‖) / ‖y‖ * ‖x‖⁻¹ = ‖x‖⁻¹ - ‖y‖⁻¹ by
      field_simp [hxn, hyn.ne'], sub_smul]
    abel
  have hux : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hxn]
  calc
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
        ≤ ‖‖y‖⁻¹ • (x - y)‖ + ‖((‖y‖ - ‖x‖) / ‖y‖) • (‖x‖⁻¹ • x)‖ := by
      rw [hid]; exact norm_add_le _ _
    _ = ‖x - y‖ / ‖y‖ + |‖y‖ - ‖x‖| / ‖y‖ := by
      rw [norm_smul, norm_smul, hux, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le),
        Real.norm_eq_abs, abs_div, abs_of_pos hyn, inv_mul_eq_div]
    _ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by
      gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

/-- The fourfold anisotropic flux
`anisotropicFlux (d := d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)` is globally Lipschitz
on `EuclideanSpace ℝ (Fin d)` for every dimension `d` and every anisotropy parameter `σ : ℝ`. -/
theorem exists_lipschitzWith_anisotropicFlux_fourfold (d : ℕ) (σ : ℝ) :
    ∃ K : NNReal,
      LipschitzWith K
        (anisotropicFlux (d := d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  obtain ⟨L, hL⟩ :=
    (contDiff_unitFluxProfile (d := d) σ).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  refine ⟨3 * L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, anisotropicFlux_fourfold_eq_norm_smul_unitFluxProfile,
    anisotropicFlux_fourfold_eq_norm_smul_unitFluxProfile]
  have hu_mem : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖⁻¹ • z ∈ s := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : z = 0
    · simp [hz]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hΨ_bound : ∀ z : EuclideanSpace ℝ (Fin d), ‖unitFluxProfile σ (‖z‖⁻¹ • z)‖ ≤ L := fun z ↦ by
    have hdist := hL.dist_le_mul (‖z‖⁻¹ • z) (hu_mem z) 0 (by simp)
    rw [unitFluxProfile_zero, dist_zero_right, dist_zero_right] at hdist
    exact hdist.trans (mul_le_of_le_one_right L.coe_nonneg (by simpa [s] using hu_mem z))
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, zero_smul, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (norm_nonneg y), NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith [hΨ_bound y, norm_nonneg y, L.coe_nonneg]
  · by_cases hy : y = 0
    · subst hy
      simp only [norm_zero, zero_smul, sub_zero, norm_smul,
        Real.norm_of_nonneg (norm_nonneg x), NNReal.coe_mul, NNReal.coe_ofNat]
      nlinarith [hΨ_bound x, norm_nonneg x, L.coe_nonneg]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hΨ_diff : ‖unitFluxProfile σ (‖x‖⁻¹ • x) - unitFluxProfile σ (‖y‖⁻¹ • y)‖ ≤
          L * (2 * ‖x - y‖ / ‖y‖) := by
        have h1 := hL.dist_le_mul (‖x‖⁻¹ • x) (hu_mem x) (‖y‖⁻¹ • y) (hu_mem y)
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_inv_smul_sub_le hx hy) L.coe_nonneg)
      calc
        ‖‖x‖ • unitFluxProfile σ (‖x‖⁻¹ • x) - ‖y‖ • unitFluxProfile σ (‖y‖⁻¹ • y)‖
            ≤ ‖(‖x‖ - ‖y‖) • unitFluxProfile σ (‖x‖⁻¹ • x)‖ +
              ‖‖y‖ • (unitFluxProfile σ (‖x‖⁻¹ • x) - unitFluxProfile σ (‖y‖⁻¹ • y))‖ := by
          rw [show ‖x‖ • unitFluxProfile σ (‖x‖⁻¹ • x) - ‖y‖ • unitFluxProfile σ (‖y‖⁻¹ • y) =
            (‖x‖ - ‖y‖) • unitFluxProfile σ (‖x‖⁻¹ • x) +
              ‖y‖ • (unitFluxProfile σ (‖x‖⁻¹ • x) - unitFluxProfile σ (‖y‖⁻¹ • y)) by
            rw [sub_smul, smul_sub]; abel]
          exact norm_add_le _ _
        _ = |‖x‖ - ‖y‖| * ‖unitFluxProfile σ (‖x‖⁻¹ • x)‖ +
              ‖y‖ * ‖unitFluxProfile σ (‖x‖⁻¹ • x) - unitFluxProfile σ (‖y‖⁻¹ • y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hyn.le]
        _ ≤ ‖x - y‖ * L + ‖y‖ * (L * (2 * ‖x - y‖ / ‖y‖)) := by
          gcongr
          · exact abs_norm_sub_norm_le x y
          · exact hΨ_bound x
        _ = ↑(3 * L) * ‖x - y‖ := by push_cast; field_simp [hyn.ne']; ring

end Papers.arxiv_2310_10506

end
