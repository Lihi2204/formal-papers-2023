module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang and Shuqiang Zhu,
"Perturbing Masses: A Study of Centered Co-Circular Configurations in Power-Law n-Body Problems",
arXiv:2310.20313 (v1), https://arxiv.org/abs/2310.20313.
Original paper copyright (c) 2023 Zhengyang Tang and Shuqiang Zhu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2310.20313/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Centered Co-Circular Configurations, Dihedral Symmetry, and Quadratic Forms

This module formalizes the foundational definitions, differential identities, dihedral group
actions, and inverse-distance quadratic forms from Section 2 (`\label{sec:basic}`) of Zhengyang
Tang and Shuqiang Zhu, *Perturbing Masses: A Study of Centered Co-Circular Configurations in
Power-Law n-Body Problems* (`arXiv:2310.20313v1`), under standard Lean axioms.

## Main declarations

- Unit-circle geometry and angular simplex:
  `Papers.arxiv_2310_20313.unitCirclePoint`, `Papers.arxiv_2310_20313.chordDist`,
  `Papers.arxiv_2310_20313.angularSimplex`, `Papers.arxiv_2310_20313.chordDist_eq_sqrt`,
  `Papers.arxiv_2310_20313.chordDist_eq_norm_sub`,
  `Papers.arxiv_2310_20313.chordDist_pos_of_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.injective_unitCirclePoint_comp_of_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.regularSimplexAngles`,
  `Papers.arxiv_2310_20313.regularSimplexAngles_mem_angularSimplex`.
- Power-law co-circular potential, partial derivatives, and reduced configuration set:
  `Papers.arxiv_2310_20313.coCircularPotential`,
  `Papers.arxiv_2310_20313.coCircularAngularPartial`,
  `Papers.arxiv_2310_20313.coCircularMassPartial`,
  `Papers.arxiv_2310_20313.hasDerivAt_coCircularPotential_angle`,
  `Papers.arxiv_2310_20313.hasDerivAt_coCircularPotential_mass`,
  `Papers.arxiv_2310_20313.sum_coCircularAngularPartial_eq_zero`,
  `Papers.arxiv_2310_20313.centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.coCircular_complex_eq_iff_partials`,
  `Papers.arxiv_2310_20313.regularSimplexAngles_mem_centeredCoCircularConfigSet`.
- Inverse-distance power matrix and quadratic form:
  `Papers.arxiv_2310_20313.invDistPowMatrix`, `Papers.arxiv_2310_20313.invDistPowQuadForm`,
  `Papers.arxiv_2310_20313.isSymm_invDistPowMatrix`,
  `Papers.arxiv_2310_20313.invDistPowMatrix_mulVec_apply`,
  `Papers.arxiv_2310_20313.two_mul_coCircularPotential_eq_invDistPowQuadForm`,
  `Papers.arxiv_2310_20313.coCircularPotential_eq_half_invDistPowQuadForm`,
  `Papers.arxiv_2310_20313.coCircularPotential_add_eq`,
  `Papers.arxiv_2310_20313.coCircularMassPartial_ne_unpowered_sum_fin_three`,
  `Papers.arxiv_2310_20313.coCircularPotential_ne_invDistPowQuadForm_fin_three`.
- Dihedral group matrices and actions:
  `Papers.arxiv_2310_20313.massShiftMatrix`, `Papers.arxiv_2310_20313.massReflectMatrix`,
  `Papers.arxiv_2310_20313.angleShiftMatrix`, `Papers.arxiv_2310_20313.angleReflectMatrix`,
  `Papers.arxiv_2310_20313.dihedralMassPerm`, `Papers.arxiv_2310_20313.dihedralMassAction`,
  `Papers.arxiv_2310_20313.dihedralAngleAction`,
  `Papers.arxiv_2310_20313.dihedralMassMulAction`,
  `Papers.arxiv_2310_20313.dihedralAngleMulAction`,
  `Papers.arxiv_2310_20313.dihedralMassAction_r_one`,
  `Papers.arxiv_2310_20313.dihedralMassAction_sr_zero`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_r_one`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_sr_zero`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.coCircularPotential_dihedral`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_dihedral_iff`,
  `Papers.arxiv_2310_20313.sum_dihedralMassAction_sub_eq_zero`.

## Source correspondence

Corresponds to `CC0-with_Tang-4.tex` (`arXiv:2310.20313v1`),
Section 2 (`\label{sec:basic}`, lines 145–267), together with the regular $n$-gon witness noted in
Section 1 (line 111):

- Unit-circle positions $q_j = e^{i\theta_j}$, chord lengths $r_{jk}$, and reduced angular simplex
  $\mathcal{K}_0$ (lines 150–177): `Papers.arxiv_2310_20313.unitCirclePoint`,
  `Papers.arxiv_2310_20313.chordDist`, `Papers.arxiv_2310_20313.angularSimplex`,
  `Papers.arxiv_2310_20313.regularSimplexAngles`.
- Power-law potential $U_\alpha(\mathbf{m}, \theta)$, complex central configuration equation, and
  projection equivalence `\label{eq:cce2}` defining $\mathcal{CC}_0$ (lines 156–177):
  `Papers.arxiv_2310_20313.coCircularPotential`,
  `Papers.arxiv_2310_20313.coCircularAngularPartial`,
  `Papers.arxiv_2310_20313.coCircularMassPartial`,
  `Papers.arxiv_2310_20313.centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.coCircular_complex_eq_iff_partials`,
  `Papers.arxiv_2310_20313.regularSimplexAngles_mem_centeredCoCircularConfigSet`.
- Dihedral matrices $P, S, \mathcal{P}, \mathcal{S}$ and the $D_n$-action on
  $\mathbb{R}_+^n \times \mathcal{K}_0$ (lines 187–229, and part (1) of the unlabelled symmetry
  lemma on lines 232–249): `Papers.arxiv_2310_20313.massShiftMatrix`,
  `Papers.arxiv_2310_20313.massReflectMatrix`, `Papers.arxiv_2310_20313.angleShiftMatrix`,
  `Papers.arxiv_2310_20313.angleReflectMatrix`, `Papers.arxiv_2310_20313.dihedralMassAction`,
  `Papers.arxiv_2310_20313.dihedralAngleAction`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.coCircularPotential_dihedral`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_dihedral_iff`,
  `Papers.arxiv_2310_20313.sum_dihedralMassAction_sub_eq_zero`.
- Inverse-distance power matrix $H_{\mathbf{m}}$ and quadratic expansion `\label{equ:UandHm1}`,
  `\label{equ:UandHm2}` (lines 253–267): `Papers.arxiv_2310_20313.invDistPowMatrix`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm`,
  `Papers.arxiv_2310_20313.coCircularPotential_eq_half_invDistPowQuadForm`,
  `Papers.arxiv_2310_20313.coCircularPotential_add_eq`.
-/

public section

namespace Papers.arxiv_2310_20313

open scoped Matrix

/-! ### Unit-circle points, chord distances, and the angular simplex $\mathcal{K}_0$ -/

/-- Point $e^{\theta i} = \cos \theta + i \sin \theta$ on the unit circle in $\mathbb{C}$ at polar
angle $\theta \in \mathbb{R}$. -/
noncomputable def unitCirclePoint (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

theorem unitCirclePoint_def (θ : ℝ) : unitCirclePoint θ = Complex.exp (θ * Complex.I) := by rfl

/-- Euler formula representation $\cos \theta + i \sin \theta$ of `unitCirclePoint θ`. -/
theorem unitCirclePoint_eq_cos_add_sin_mul_I (θ : ℝ) :
    unitCirclePoint θ = Real.cos θ + Real.sin θ * Complex.I := by
  rw [unitCirclePoint_def, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

@[simp, grind =]
theorem norm_unitCirclePoint (θ : ℝ) : ‖unitCirclePoint θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- Every point on the unit circle is nonzero in $\mathbb{C}$. -/
theorem unitCirclePoint_ne_zero (θ : ℝ) : unitCirclePoint θ ≠ 0 := fun h ↦
  zero_ne_one (norm_zero.symm.trans (h ▸ norm_unitCirclePoint θ))

@[simp, grind =]
theorem unitCirclePoint_re (θ : ℝ) : (unitCirclePoint θ).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

@[simp, grind =]
theorem unitCirclePoint_im (θ : ℝ) : (unitCirclePoint θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

@[simp, grind =]
theorem unitCirclePoint_zero : unitCirclePoint 0 = 1 := by simp [unitCirclePoint_def]

@[simp, grind =]
theorem unitCirclePoint_two_pi : unitCirclePoint (2 * Real.pi) = 1 := by simp [unitCirclePoint_def]

/-- Angle addition on the unit circle corresponds to complex multiplication. -/
theorem unitCirclePoint_add (θ₁ θ₂ : ℝ) :
    unitCirclePoint (θ₁ + θ₂) = unitCirclePoint θ₁ * unitCirclePoint θ₂ := by
  rw [unitCirclePoint_def, unitCirclePoint_def, unitCirclePoint_def, Complex.ofReal_add, add_mul,
    Complex.exp_add]

/-- Negating an angle conjugates the corresponding point on the unit circle. -/
theorem unitCirclePoint_neg (θ : ℝ) :
    unitCirclePoint (-θ) = starRingEnd ℂ (unitCirclePoint θ) := by
  apply Complex.ext <;> simp [Real.cos_neg, Real.sin_neg]

/-- Angle subtraction on the unit circle corresponds to multiplying by the complex conjugate. -/
theorem unitCirclePoint_sub_angle (θ₁ θ₂ : ℝ) :
    unitCirclePoint (θ₁ - θ₂) = unitCirclePoint θ₁ * starRingEnd ℂ (unitCirclePoint θ₂) := by
  rw [sub_eq_add_neg, unitCirclePoint_add, unitCirclePoint_neg]

/-- Reflecting an angle across $2\pi$ conjugates the corresponding point on the unit circle. -/
theorem unitCirclePoint_two_pi_sub (θ : ℝ) :
    unitCirclePoint (2 * Real.pi - θ) = starRingEnd ℂ (unitCirclePoint θ) := by
  rw [unitCirclePoint_sub_angle, unitCirclePoint_two_pi, one_mul]

/-- Euclidean chord distance $|2 \sin((\theta_1 - \theta_2)/2)|$ between two points on the unit
circle at angles $\theta_1, \theta_2 \in \mathbb{R}$. -/
noncomputable def chordDist (θ₁ θ₂ : ℝ) : ℝ := |2 * Real.sin ((θ₁ - θ₂) / 2)|

theorem chordDist_def (θ₁ θ₂ : ℝ) : chordDist θ₁ θ₂ = |2 * Real.sin ((θ₁ - θ₂) / 2)| := by rfl

/-- Symmetry of chord distance in its two angle arguments. -/
theorem chordDist_comm (θ₁ θ₂ : ℝ) : chordDist θ₁ θ₂ = chordDist θ₂ θ₁ := by
  rw [chordDist_def, chordDist_def, show (θ₂ - θ₁) / 2 = -((θ₁ - θ₂) / 2) by ring,
    Real.sin_neg, mul_neg, abs_neg]

@[simp, grind =]
theorem chordDist_self (θ : ℝ) : chordDist θ θ = 0 := by simp [chordDist_def]

/-- Chord distance is always nonnegative. -/
theorem chordDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ chordDist θ₁ θ₂ := abs_nonneg _

/-- Cosine-form identity $r_{12} = \sqrt{2 - 2\cos(\theta_1 - \theta_2)}$ for the chord length. -/
theorem chordDist_eq_sqrt (θ₁ θ₂ : ℝ) :
    chordDist θ₁ θ₂ = √(2 - 2 * Real.cos (θ₁ - θ₂)) := by
  rw [chordDist_def]
  have hcos : 2 - 2 * Real.cos (θ₁ - θ₂) = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    conv_lhs => rw [show θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) by ring, Real.cos_two_mul']
    linear_combination -2 * Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
  rw [hcos, Real.sqrt_sq_eq_abs]

/-- `chordDist θ₁ θ₂` equals the Euclidean distance `‖unitCirclePoint θ₁ - unitCirclePoint θ₂‖`. -/
theorem chordDist_eq_norm_sub (θ₁ θ₂ : ℝ) :
    chordDist θ₁ θ₂ = ‖unitCirclePoint θ₁ - unitCirclePoint θ₂‖ := by
  rw [chordDist_eq_sqrt, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, unitCirclePoint_re, unitCirclePoint_im]
  congr 1; rw [Real.cos_sub]
  linear_combination -(Real.sin_sq_add_cos_sq θ₁) - (Real.sin_sq_add_cos_sq θ₂)

/-- Simultaneous angle translation leaves chord distance unchanged. -/
theorem chordDist_add_right (θ₁ θ₂ φ : ℝ) : chordDist (θ₁ + φ) (θ₂ + φ) = chordDist θ₁ θ₂ := by
  simp [chordDist_def, add_sub_add_right_eq_sub]

/-- Simultaneous angle subtraction leaves chord distance unchanged. -/
theorem chordDist_sub_right (θ₁ θ₂ φ : ℝ) : chordDist (θ₁ - φ) (θ₂ - φ) = chordDist θ₁ θ₂ := by
  simp [chordDist_def, sub_sub_sub_cancel_right]

/-- Reflecting both angles across $2\pi$ preserves chord distance. -/
theorem chordDist_two_pi_sub (θ₁ θ₂ : ℝ) :
    chordDist (2 * Real.pi - θ₁) (2 * Real.pi - θ₂) = chordDist θ₁ θ₂ := by
  rw [chordDist_comm θ₁ θ₂, chordDist_def, chordDist_def]; congr 3; ring

/-- When $\theta_1 \le \theta_2$ and $\theta_2 - \theta_1 \le 2\pi$, the chord length simplifies to
$2 \sin((\theta_2 - \theta_1)/2)$ without absolute values. -/
theorem chordDist_eq_two_mul_sin_of_le {θ₁ θ₂ : ℝ} (h₁ : θ₁ ≤ θ₂) (h₂ : θ₂ - θ₁ ≤ 2 * Real.pi) :
    chordDist θ₁ θ₂ = 2 * Real.sin ((θ₂ - θ₁) / 2) := by
  rw [chordDist_comm, chordDist_def, abs_of_nonneg]
  exact mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- Two unit-circle angles whose difference has absolute value strictly between $0$ and $2\pi$ have
strictly positive chord distance. -/
theorem chordDist_pos_of_sub_mem_Ioo {θ₁ θ₂ : ℝ} (h : |θ₁ - θ₂| ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < chordDist θ₁ θ₂ := by
  rw [chordDist_def, abs_pos, mul_ne_zero_iff]
  refine ⟨two_ne_zero, ?_⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp h.1)) with hlt | hgt
  · have hneg : |θ₁ - θ₂| = -(θ₁ - θ₂) := abs_of_neg (sub_neg.mpr hlt)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := -((θ₁ - θ₂) / 2)) (by linarith)
      (by linarith [h.2])
    rw [Real.sin_neg] at hsin; linarith
  · have hpos : |θ₁ - θ₂| = θ₁ - θ₂ := abs_of_pos (sub_pos.mpr hgt)
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h.2])).ne'

/-- Rotation-reduced angular configuration simplex
$\mathcal{K}_0 = \{\theta \in \mathbb{R}^n : 0 < \theta_0 < \dots < \theta_{n-1} = 2\pi\}$. -/
def angularSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | (∀ k, 0 < θ k) ∧ StrictMono θ ∧
    ∀ h : 0 < n, θ ⟨n - 1, Nat.sub_one_lt_of_lt h⟩ = 2 * Real.pi}

theorem angularSimplex_def (n : ℕ) :
    angularSimplex n =
      {θ | (∀ k, 0 < θ k) ∧ StrictMono θ ∧
        ∀ h : 0 < n, θ ⟨n - 1, Nat.sub_one_lt_of_lt h⟩ = 2 * Real.pi} := by rfl

@[simp, grind =]
theorem mem_angularSimplex_iff {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ angularSimplex n ↔
      (∀ k, 0 < θ k) ∧ StrictMono θ ∧
        ∀ h : 0 < n, θ ⟨n - 1, Nat.sub_one_lt_of_lt h⟩ = 2 * Real.pi := by rfl

/-- Every coordinate of a configuration in `angularSimplex n` is strictly positive. -/
theorem pos_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    (k : Fin n) : 0 < θ k := by
  rw [mem_angularSimplex_iff] at hθ; exact hθ.1 k

/-- Every configuration in `angularSimplex n` is strictly increasing. -/
theorem strictMono_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) :
    StrictMono θ := by
  rw [mem_angularSimplex_iff] at hθ; exact hθ.2.1

/-- Every coordinate of a configuration in `angularSimplex n` is at most $2\pi$. -/
theorem le_two_pi_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    (k : Fin n) : θ k ≤ 2 * Real.pi := by
  rw [mem_angularSimplex_iff] at hθ
  rw [← hθ.2.2 k.pos]
  exact hθ.2.1.monotone (Fin.mk_le_mk.mpr (by omega))

/-- Every non-terminal coordinate of a configuration in `angularSimplex n` is strictly less than
$2\pi$. -/
theorem lt_two_pi_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    {k : Fin n} (hk : k.val + 1 < n) : θ k < 2 * Real.pi := by
  rw [mem_angularSimplex_iff] at hθ
  rw [← hθ.2.2 (by omega)]
  exact hθ.2.1 (Fin.mk_lt_mk.mpr (by omega))

/-- Distinct indices in `angularSimplex n` have strictly positive chord distance. -/
theorem chordDist_pos_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    {j k : Fin n} (hjk : j ≠ k) : 0 < chordDist (θ j) (θ k) := by
  refine chordDist_pos_of_sub_mem_Ioo ⟨abs_pos.mpr (sub_ne_zero.mpr
    ((strictMono_of_mem_angularSimplex hθ).injective.ne hjk)), ?_⟩
  rw [abs_lt]
  exact ⟨by linarith [pos_of_mem_angularSimplex hθ j, le_two_pi_of_mem_angularSimplex hθ k],
    by linarith [pos_of_mem_angularSimplex hθ k, le_two_pi_of_mem_angularSimplex hθ j]⟩

/-- A configuration in `angularSimplex n` embeds `Fin n` injectively into the unit circle. -/
theorem injective_unitCirclePoint_comp_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) : Function.Injective (unitCirclePoint ∘ θ) := by
  intro j k hjk
  by_contra hne
  have hpos := chordDist_pos_of_mem_angularSimplex hθ hne
  rw [Function.comp_apply, Function.comp_apply] at hjk
  rw [chordDist_eq_norm_sub, hjk, sub_self, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Equally spaced regular $n$-gon angles $\theta_k = \frac{2\pi(k+1)}{n}$ in $\mathcal{K}_0$. -/
noncomputable def regularSimplexAngles (n : ℕ) : Fin n → ℝ :=
  fun k ↦ 2 * Real.pi * ((k : ℝ) + 1) / n

theorem regularSimplexAngles_def (n : ℕ) :
    regularSimplexAngles n = fun (k : Fin n) ↦ 2 * Real.pi * ((k : ℝ) + 1) / n := by rfl

@[simp, grind =]
theorem regularSimplexAngles_apply (n : ℕ) (k : Fin n) :
    regularSimplexAngles n k = 2 * Real.pi * ((k : ℝ) + 1) / n := by rfl

/-- For $1 \le n$, the regular $n$-gon angle vector lies in `angularSimplex n`. -/
theorem regularSimplexAngles_mem_angularSimplex {n : ℕ} (hn : 1 ≤ n) :
    regularSimplexAngles n ∈ angularSimplex n := by
  rw [mem_angularSimplex_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨fun k ↦ by rw [regularSimplexAngles_apply]; positivity, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
  · rw [regularSimplexAngles_apply, regularSimplexAngles_apply]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ Real.two_pi_pos) hn_pos
    have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · rw [regularSimplexAngles_apply]
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; ring
    simp [hsub, hn_pos.ne']

/-! ### Co-circular potential $U_\alpha$, partial derivatives, and reduced set $\mathcal{CC}_0$ -/

/-- Power-law potential $U_\alpha(\mathbf{m}, \theta) = \sum_{j < k} \frac{m_j m_k}{r_{jk}^\alpha}$
for $n$ masses placed on the unit circle at angles $\theta$. -/
noncomputable def coCircularPotential {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α

theorem coCircularPotential_def {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) :
    coCircularPotential α m θ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α := by rfl

/-- Explicit formula
$\alpha m_k \sum_{j \ne k} \frac{m_j \sin(\theta_j - \theta_k)}{r_{jk}^{\alpha + 2}}$ for the
angular partial derivative $\frac{\partial U_\alpha}{\partial \theta_k}$. -/
noncomputable def coCircularAngularPartial {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) : ℝ :=
  α * m k * ∑ j ∈ Finset.univ.erase k,
    m j * Real.sin (θ j - θ k) / chordDist (θ j) (θ k) ^ (α + 2)

theorem coCircularAngularPartial_def {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) :
    coCircularAngularPartial α m θ k =
      α * m k * ∑ j ∈ Finset.univ.erase k,
        m j * Real.sin (θ j - θ k) / chordDist (θ j) (θ k) ^ (α + 2) := by rfl

/-- Explicit formula $\sum_{j \ne k} \frac{m_j}{r_{jk}^\alpha}$ for the mass partial derivative
$\frac{\partial U_\alpha}{\partial m_k}$. -/
noncomputable def coCircularMassPartial {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, m j / chordDist (θ j) (θ k) ^ α

theorem coCircularMassPartial_def {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) :
    coCircularMassPartial α m θ k =
      ∑ j ∈ Finset.univ.erase k, m j / chordDist (θ j) (θ k) ^ α := by rfl

private lemma coCircularPotential_split_at {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) :
    coCircularPotential α m θ =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
        m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α) +
      ∑ j ∈ Finset.univ.erase k, m j * m k / chordDist (θ j) (θ k) ^ α := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S₀ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k)
  let S₁ := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (p.1 = k ∨ p.2 = k))
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ ⟨_, h1, h2⟩ ⟨_, hk⟩ ↦
    hk.elim h1 h2
  have hunion : S = S₀ ∪ S₁ := by
    ext p; simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ]; tauto
  rw [coCircularPotential_def]
  change (∑ p ∈ S, m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α) = _
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ if p.1 = k then p.2 else p.1) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_erase]; dsimp only; split_ifs with h
    · subst h; exact ⟨hp.1.ne', Finset.mem_univ _⟩
    · have hb : b = k := hp.2.resolve_left h
      subst hb; exact ⟨hp.1.ne, Finset.mem_univ _⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only at heq
    rcases hp₁.2 with rfl | rfl <;> rcases hp₂.2 with rfl | rfl
    · simp only [↓reduceIte] at heq; exact Prod.ext rfl heq
    · rw [ite_eq_left rfl, ite_eq_right hp₂.1.ne] at heq; omega
    · rw [ite_eq_right hp₁.1.ne, ite_eq_left rfl] at heq; omega
    · rw [ite_eq_right hp₁.1.ne, ite_eq_right hp₂.1.ne] at heq; exact Prod.ext heq rfl
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hjk | hkj
    · exact ⟨(j, k), by simp [S₁, hjk], by simp [hjk.ne]⟩
    · exact ⟨(k, j), by simp [S₁, hkj], by simp⟩
  · rintro ⟨a, b⟩ hp
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp.2 with rfl | rfl
    · simp [mul_comm, chordDist_comm]
    · simp [hp.1.ne]

private lemma hasDerivAt_chordDist_rpow_inv (α : ℝ) {θj θk : ℝ} (hd : chordDist θj θk ≠ 0) :
    HasDerivAt (fun t ↦ (chordDist θj t ^ α)⁻¹)
      (α * Real.sin (θj - θk) / chordDist θj θk ^ (α + 2)) θk := by
  have hd_pos : 0 < chordDist θj θk := lt_of_le_of_ne (chordDist_nonneg θj θk) hd.symm
  have hg_ne : 2 - 2 * Real.cos (θj - θk) ≠ 0 := fun h0 ↦
    hd ((chordDist_eq_sqrt θj θk).trans (by rw [h0, Real.sqrt_zero]))
  have hg := ((((hasDerivAt_id' θk).const_sub θj).cos.const_mul 2).const_sub 2).sqrt hg_ne
  rw [← funext (chordDist_eq_sqrt θj), ← chordDist_eq_sqrt θj θk] at hg
  refine ((hg.rpow_const (Or.inl hd)).inv (Real.rpow_pos_of_pos hd_pos α).ne').congr_deriv ?_
  have hpow2 : (chordDist θj θk ^ α) ^ 2 = chordDist θj θk ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; ring_nf
  have htarget : α * Real.sin (θj - θk) / chordDist θj θk ^ (α + 2) =
      α * Real.sin (θj - θk) *
        (chordDist θj θk ^ (α - 1) / (chordDist θj θk ^ (2 * α) * chordDist θj θk)) := by
    have hmul : chordDist θj θk ^ (2 * α) * chordDist θj θk = chordDist θj θk ^ (2 * α + 1) := by
      simpa using (Real.rpow_add_one hd (2 * α)).symm
    rw [hmul, ← Real.rpow_sub hd_pos, show α - 1 - (2 * α + 1) = -(α + 2) by ring,
      Real.rpow_neg hd_pos.le, div_eq_mul_inv]
  rw [htarget, hpow2]; ring

/-- Differentiating `coCircularPotential` with respect to the $k$-th angle yields
`coCircularAngularPartial α m θ k` whenever no other particle shares chord distance $0$ with
$\theta_k$. -/
theorem hasDerivAt_coCircularPotential_angle {n : ℕ} (α : ℝ) (m : Fin n → ℝ)
    {θ : Fin n → ℝ} {k : Fin n} (hd : ∀ j ≠ k, chordDist (θ j) (θ k) ≠ 0) :
    HasDerivAt (fun t ↦ coCircularPotential α m (Function.update θ k t))
      (coCircularAngularPartial α m θ k) (θ k) := by
  let C := ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
    m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α
  have hfun : (fun t ↦ coCircularPotential α m (Function.update θ k t)) =
      fun t ↦ C + ∑ j ∈ Finset.univ.erase k, m j * m k * (chordDist (θ j) t ^ α)⁻¹ := by
    ext t
    rw [coCircularPotential_split_at α m (Function.update θ k t) k]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Function.update_of_ne hp.2.1, Function.update_of_ne hp.2.2]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1, div_eq_mul_inv]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t ↦ ∑ j ∈ Finset.univ.erase k, m j * m k * (chordDist (θ j) t ^ α)⁻¹)
      (∑ j ∈ Finset.univ.erase k,
        m j * m k * (α * Real.sin (θ j - θ k) / chordDist (θ j) (θ k) ^ (α + 2))) (θ k) :=
    HasDerivAt.fun_sum fun j hj ↦
      (hasDerivAt_chordDist_rpow_inv α (hd j (Finset.mem_erase.mp hj).1)).const_mul (m j * m k)
  refine (hsum.const_add C).congr_deriv ?_
  rw [coCircularAngularPartial_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Differentiating `coCircularPotential` with respect to $\theta_k$ at any
$\theta \in \mathcal{K}_0$ yields `coCircularAngularPartial α m θ k`. -/
theorem hasDerivAt_coCircularPotential_angle_of_mem_angularSimplex {n : ℕ} (α : ℝ)
    (m : Fin n → ℝ) {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) (k : Fin n) :
    HasDerivAt (fun t ↦ coCircularPotential α m (Function.update θ k t))
      (coCircularAngularPartial α m θ k) (θ k) :=
  hasDerivAt_coCircularPotential_angle α m fun _ hjk ↦
    (chordDist_pos_of_mem_angularSimplex hθ hjk).ne'

/-- Differentiating `coCircularPotential` with respect to the $k$-th mass yields
`coCircularMassPartial α m θ k`. -/
theorem hasDerivAt_coCircularPotential_mass {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t ↦ coCircularPotential α (Function.update m k t) θ)
      (coCircularMassPartial α m θ k) (m k) := by
  let C := ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
    m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α
  have hfun : (fun t ↦ coCircularPotential α (Function.update m k t) θ) =
      fun t ↦ C + t * coCircularMassPartial α m θ k := by
    ext t
    rw [coCircularPotential_split_at α (Function.update m k t) θ k]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Function.update_of_ne hp.2.1, Function.update_of_ne hp.2.2]
    · rw [coCircularMassPartial_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]; ring
  rw [hfun]
  exact (((hasDerivAt_id' (m k)).mul_const (coCircularMassPartial α m θ k)).const_add C).congr_deriv
    (one_mul _)

/-- Rotational invariance identity $\sum_k \frac{\partial U_\alpha}{\partial \theta_k} = 0$. -/
theorem sum_coCircularAngularPartial_eq_zero {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) :
    ∑ k, coCircularAngularPartial α m θ k = 0 := by
  let F : Fin n → Fin n → ℝ := fun k j ↦
    α * m k * (m j * Real.sin (θ j - θ k) / chordDist (θ j) (θ k) ^ (α + 2))
  have hskew : ∀ k j, F j k = -F k j := fun k j ↦ by
    have hsin : Real.sin (θ k - θ j) = -Real.sin (θ j - θ k) := by rw [← Real.sin_neg, neg_sub]
    dsimp only [F]
    rw [hsin, chordDist_comm (θ k) (θ j)]; ring
  have hrewrite : ∑ k, coCircularAngularPartial α m θ k = ∑ k, ∑ j, F k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coCircularAngularPartial_def, Finset.mul_sum]
    exact (Finset.sum_erase_eq_sub (Finset.mem_univ k)).trans (by simp [F])
  have hswap : (∑ k, ∑ j, F k j) = -(∑ k, ∑ j, F k j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hskew k j
  linarith

/-- Reduced centered co-circular central configuration set $\mathcal{CC}_0$ for power-law exponent
$\alpha$ and $n$ positive masses on the unit circle. -/
def centeredCoCircularConfigSet (α : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ k, 0 < p.1 k) ∧ p.2 ∈ angularSimplex n ∧
    (∀ k, coCircularAngularPartial α p.1 p.2 k = 0) ∧
    ∃ lam : ℝ, ∀ k, coCircularMassPartial α p.1 p.2 k = 2 * lam / α}

theorem centeredCoCircularConfigSet_def (α : ℝ) (n : ℕ) :
    centeredCoCircularConfigSet α n =
      {p | (∀ k, 0 < p.1 k) ∧ p.2 ∈ angularSimplex n ∧
        (∀ k, coCircularAngularPartial α p.1 p.2 k = 0) ∧
        ∃ lam : ℝ, ∀ k, coCircularMassPartial α p.1 p.2 k = 2 * lam / α} := by rfl

@[simp, grind =]
theorem mem_centeredCoCircularConfigSet_iff {α : ℝ} {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ centeredCoCircularConfigSet α n ↔
      (∀ k, 0 < p.1 k) ∧ p.2 ∈ angularSimplex n ∧
        (∀ k, coCircularAngularPartial α p.1 p.2 k = 0) ∧
        ∃ lam : ℝ, ∀ k, coCircularMassPartial α p.1 p.2 k = 2 * lam / α := by rfl

/-- Projecting the complex centered co-circular central configuration equations onto the radial and
tangent frames $(\cos \theta_k, \sin \theta_k)$ and $(-\sin \theta_k, \cos \theta_k)$ yields the
vanishing of `coCircularAngularPartial` together with the constant-value condition on
`coCircularMassPartial`. -/
theorem coCircular_complex_eq_iff_partials {n : ℕ} {α : ℝ} {m θ : Fin n → ℝ} (hα : 0 < α)
    (hm : ∀ k, 0 < m k) (hθ : θ ∈ angularSimplex n) (lam : ℝ) :
    (∀ k, (∑ j ∈ Finset.univ.erase k,
        (m j / chordDist (θ j) (θ k) ^ (α + 2)) • (unitCirclePoint (θ j) - unitCirclePoint (θ k))) +
        (lam / α) • unitCirclePoint (θ k) = 0) ↔
      (∀ k, coCircularAngularPartial α m θ k = 0) ∧
      (∀ k, coCircularMassPartial α m θ k = 2 * lam / α) := by
  rw [← forall_and]
  refine forall_congr' fun k ↦ ?_
  let Z : ℂ := (∑ j ∈ Finset.univ.erase k,
      (m j / chordDist (θ j) (θ k) ^ (α + 2)) • (unitCirclePoint (θ j) - unitCirclePoint (θ k))) +
      (lam / α) • unitCirclePoint (θ k)
  let c : ℂ := starRingEnd ℂ (unitCirclePoint (θ k))
  have hc : c ≠ 0 := by simp [c, unitCirclePoint_ne_zero]
  have hZc : Z = 0 ↔ Z * c = 0 := ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_right hc⟩
  have hqk_c : unitCirclePoint (θ k) * c = 1 := by
    have h0 := unitCirclePoint_sub_angle (θ k) (θ k)
    rwa [sub_self, unitCirclePoint_zero, eq_comm] at h0
  have hW : Z * c =
      (∑ j ∈ Finset.univ.erase k,
        (m j / chordDist (θ j) (θ k) ^ (α + 2)) • (unitCirclePoint (θ j - θ k) - 1)) +
        (lam / α : ℝ) := by
    simp only [Z, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul, mul_assoc, sub_mul, ← unitCirclePoint_sub_angle,
        hqk_c]
    · rw [Complex.real_smul, mul_assoc, hqk_c, mul_one]
  have hW_re : (Z * c).re = -(1 / 2) * coCircularMassPartial α m θ k + lam / α := by
    rw [hW, Complex.add_re, Complex.ofReal_re, Complex.re_sum, coCircularMassPartial_def,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hd_pos := chordDist_pos_of_mem_angularSimplex hθ (Finset.mem_erase.mp hj).1
    have hcos : Real.cos (θ j - θ k) - 1 = -(1 / 2) * chordDist (θ j) (θ k) ^ 2 := by
      have hsq : chordDist (θ j) (θ k) ^ 2 = 2 - 2 * Real.cos (θ j - θ k) := by
        rw [chordDist_eq_sqrt, Real.sq_sqrt (by linarith [Real.cos_le_one (θ j - θ k)])]
      linarith
    have hrpow : chordDist (θ j) (θ k) ^ (α + 2) =
        chordDist (θ j) (θ k) ^ α * chordDist (θ j) (θ k) ^ 2 := by
      rw [Real.rpow_add hd_pos, Real.rpow_two]
    simp only [Complex.smul_re, Complex.sub_re, unitCirclePoint_re, Complex.one_re, smul_eq_mul]
    rw [hcos, hrpow]
    field_simp [pow_ne_zero 2 hd_pos.ne']
  have hW_im : (Z * c).im =
      ∑ j ∈ Finset.univ.erase k, m j * Real.sin (θ j - θ k) / chordDist (θ j) (θ k) ^ (α + 2) := by
    rw [hW, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.smul_im, Complex.sub_im, unitCirclePoint_im, Complex.one_im, sub_zero,
      smul_eq_mul]; ring
  have hαmk : α * m k ≠ 0 := mul_ne_zero hα.ne' (hm k).ne'
  rw [hZc, Complex.ext_iff, Complex.zero_re, Complex.zero_im, hW_re, hW_im,
    coCircularAngularPartial_def, mul_div_assoc 2 lam α]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by rw [him, mul_zero], by linarith⟩,
    fun ⟨hang, hmass⟩ ↦ ⟨by linarith, (mul_eq_zero.mp hang).resolve_left hαmk⟩⟩

private lemma add_mod_eq_sub_of_ge {a l n : ℕ} (ha : a < n) (hl : l < n) (hge : ¬ a + l < n) :
    (a + l) % n = a + l - n := by
  conv_lhs => rw [show a + l = (a + l - n) + n by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Equal positive masses placed at the vertices of a regular $n$-gon ($n \ge 2$) form a centered
co-circular central configuration in `centeredCoCircularConfigSet α n` for every $\alpha > 0$. -/
theorem regularSimplexAngles_mem_centeredCoCircularConfigSet {n : ℕ} {α m₀ : ℝ}
    (hn : 2 ≤ n) (hα : 0 < α) (hm₀ : 0 < m₀) :
    (fun _ ↦ m₀, regularSimplexAngles n) ∈ centeredCoCircularConfigSet α n := by
  rw [mem_centeredCoCircularConfigSet_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ := regularSimplexAngles n
  have hreindex : ∀ (k j : Fin n), j ≠ k →
      let l : ℕ := if k.val < j.val then j.val - k.val else n + j.val - k.val
      Real.sin (θ j - θ k) = Real.sin (2 * Real.pi * l / n) ∧
        chordDist (θ j) (θ k) = |2 * Real.sin (Real.pi * l / n)| := by
    intro k j hjk; dsimp only; split_ifs with hkj
    · have hdiff : θ j - θ k = 2 * Real.pi * (j.val - k.val : ℕ) / n := by
        simp only [θ, regularSimplexAngles_apply]
        rw [← sub_div, ← mul_sub, add_sub_add_right_eq_sub, Nat.cast_sub hkj.le]
      exact ⟨by rw [hdiff], by rw [chordDist_def, hdiff]; congr 3; ring⟩
    · have hjk_lt : j.val < k.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hkj) (Fin.val_ne_of_ne hjk)
      have hdiff : θ j - θ k = 2 * Real.pi * (n + j.val - k.val : ℕ) / n - 2 * Real.pi := by
        simp only [θ, regularSimplexAngles_apply]
        rw [← sub_div, ← mul_sub, add_sub_add_right_eq_sub]
        have hsub : (j : ℝ) - (k : ℝ) = ((n + j.val - k.val : ℕ) : ℝ) - n := by
          rw [Nat.cast_sub (by omega : k.val ≤ n + j.val), Nat.cast_add]; ring
        rw [hsub]; field_simp [hn_pos.ne']
      refine ⟨by rw [hdiff, Real.sin_sub_two_pi], ?_⟩
      rw [chordDist_def, hdiff,
        show (2 * Real.pi * (n + j.val - k.val : ℕ) / n - 2 * Real.pi) / 2 =
          Real.pi * (n + j.val - k.val : ℕ) / n - Real.pi by ring,
        Real.sin_sub_pi, mul_neg, abs_neg]
  have hsum_eq : ∀ (k : Fin n) (g : ℝ → ℝ → ℝ),
      (∑ j ∈ Finset.univ.erase k, g (Real.sin (θ j - θ k)) (chordDist (θ j) (θ k))) =
        ∑ l ∈ Finset.Ico 1 n,
          g (Real.sin (2 * Real.pi * l / n)) |2 * Real.sin (Real.pi * l / n)| := by
    intro k g
    refine Finset.sum_bij (fun j _ ↦ if k.val < j.val then j.val - k.val else n + j.val - k.val)
      ?_ ?_ ?_ ?_
    · intro j hj
      have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
      rw [Finset.mem_Ico]; split_ifs <;> omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have hne1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj₁).1
      have hne2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj₂).1
      ext; split_ifs at heq <;> omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      refine ⟨⟨(k.val + l) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
        have hv : (k.val + l) % n = k.val := congrArg Fin.val hEq
        by_cases hlt : k.val + l < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [add_mod_eq_sub_of_ge k.isLt hl.2 hlt] at hv; omega
      · simp only
        by_cases hlt : k.val + l < n
        · rw [Nat.mod_eq_of_lt hlt, ite_eq_left (by omega : k.val < k.val + l)]; omega
        · rw [add_mod_eq_sub_of_ge k.isLt hl.2 hlt,
            ite_eq_right (by omega : ¬ k.val < k.val + l - n)]; omega
    · intro j hj
      obtain ⟨hs, hd⟩ := hreindex k j (Finset.mem_erase.mp hj).1
      rw [hs, hd]
  refine ⟨fun _ ↦ hm₀, regularSimplexAngles_mem_angularSimplex (by omega), fun k ↦ ?_, ?_⟩
  · rw [coCircularAngularPartial_def, hsum_eq k (fun s d ↦ m₀ * s / d ^ (α + 2))]
    let S := ∑ l ∈ Finset.Ico 1 n,
      m₀ * Real.sin (2 * Real.pi * l / n) / |2 * Real.sin (Real.pi * l / n)| ^ (α + 2)
    suffices hS : S = 0 by change α * m₀ * S = 0; rw [hS, mul_zero]
    have hrev : S = -S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun l _ ↦ n - l)
        (fun l hl ↦ by rw [Finset.mem_Ico] at hl ⊢; omega)
        (fun l₁ hl₁ l₂ hl₂ _ ↦ by rw [Finset.mem_Ico] at hl₁ hl₂; omega)
        (fun l hl ↦ by
          rw [Finset.mem_Ico] at hl
          exact ⟨n - l, Finset.mem_Ico.mpr (by omega), by omega⟩)
        fun l hl ↦ ?_
      rw [Finset.mem_Ico] at hl
      have hcast : ((n - l : ℕ) : ℝ) = n - l := Nat.cast_sub hl.2.le
      have ha1 : 2 * Real.pi * (n - l : ℕ) / n = 2 * Real.pi - 2 * Real.pi * l / n := by
        rw [hcast]; field_simp [hn_pos.ne']
      have ha2 : Real.pi * (n - l : ℕ) / n = Real.pi - Real.pi * l / n := by
        rw [hcast]; field_simp [hn_pos.ne']
      have hsin1 : Real.sin (2 * Real.pi - 2 * Real.pi * l / n) =
          -Real.sin (2 * Real.pi * l / n) := by
        rw [← neg_neg (Real.sin _), ← Real.sin_neg,
          show -(2 * Real.pi - 2 * Real.pi * l / n) = 2 * Real.pi * l / n - 2 * Real.pi by ring,
          Real.sin_sub_two_pi]
      rw [ha1, ha2, hsin1, Real.sin_pi_sub]; ring
    linarith
  · let C := ∑ l ∈ Finset.Ico 1 n, m₀ / |2 * Real.sin (Real.pi * l / n)| ^ α
    refine ⟨α * C / 2, fun k ↦ ?_⟩
    rw [coCircularMassPartial_def, hsum_eq k (fun _ d ↦ m₀ / d ^ α)]
    change C = 2 * (α * C / 2) / α
    field_simp [hα.ne']

/-! ### Inverse-distance power matrix $H_{\mathbf{m}}$, quadratic form, and Section 2 errata -/

/-- Symmetric hollow inverse-distance power matrix $H_{\mathbf{m}}$ with entries
$(H_{\mathbf{m}})_{ij} = 1 / r_{ij}^\alpha$ for $i \ne j$ and $0$ on the diagonal. -/
noncomputable def invDistPowMatrix {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / chordDist (θ i) (θ j) ^ α

theorem invDistPowMatrix_def {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) :
    invDistPowMatrix α θ =
      Matrix.of fun i j ↦ if i = j then 0 else 1 / chordDist (θ i) (θ j) ^ α := by rfl

@[simp, grind =]
theorem invDistPowMatrix_apply {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (i j : Fin n) :
    invDistPowMatrix α θ i j = if i = j then 0 else 1 / chordDist (θ i) (θ j) ^ α := by rfl

/-- Quadratic form $x^T H_{\mathbf{m}} x$ associated with `invDistPowMatrix α θ`. -/
noncomputable def invDistPowQuadForm {n : ℕ} (α : ℝ) (θ x : Fin n → ℝ) : ℝ :=
  dotProduct x (invDistPowMatrix α θ *ᵥ x)

theorem invDistPowQuadForm_def {n : ℕ} (α : ℝ) (θ x : Fin n → ℝ) :
    invDistPowQuadForm α θ x = dotProduct x (invDistPowMatrix α θ *ᵥ x) := by rfl

/-- The inverse-distance power matrix $H_{\mathbf{m}}$ is symmetric. -/
theorem isSymm_invDistPowMatrix {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) :
    (invDistPowMatrix α θ).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, eq_comm, chordDist_comm]

@[simp, grind =]
theorem invDistPowMatrix_mulVec_apply {n : ℕ} (α : ℝ) (θ x : Fin n → ℝ) (k : Fin n) :
    (invDistPowMatrix α θ *ᵥ x) k = coCircularMassPartial α x θ k := by
  rw [Matrix.mulVec, dotProduct, coCircularMassPartial_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [invDistPowMatrix_apply, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm, chordDist_comm (θ k) (θ j), one_div_mul_eq_div]

/-- Exact factor-of-$2$ relation $2 U_\alpha(\mathbf{m}, \theta) =
\mathbf{m}^T H_{\mathbf{m}} \mathbf{m}$ between the unordered-pair potential and the quadratic
form. -/
theorem two_mul_coCircularPotential_eq_invDistPowQuadForm {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) :
    2 * coCircularPotential α m θ = invDistPowQuadForm α θ m := by
  rw [invDistPowQuadForm_def, dotProduct]
  have hsum1 : (∑ i, m i * (invDistPowMatrix α θ *ᵥ m) i) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α := by
    calc
      (∑ i, m i * (invDistPowMatrix α θ *ᵥ m) i)
        = ∑ p : Fin n × Fin n, m p.1 * (invDistPowMatrix α θ p.1 p.2 * m p.2) := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
            m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)]
          have h0 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2),
              m p.1 * (invDistPowMatrix α θ p.1 p.2 * m p.2)) = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              simp [(Finset.mem_filter.mp hp).2 |> not_ne_iff.mp]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [invDistPowMatrix_apply, ite_eq_right (Finset.mem_filter.mp hp).2]; ring
  rw [hsum1]
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = S_lt ∪ S_gt := by
    ext p
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  rw [hunion, Finset.sum_union hdisj]
  have hswap : (∑ p ∈ S_gt, m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α) =
      ∑ p ∈ S_lt, m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [S_gt, S_lt] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [S_gt, S_lt] using hp, Prod.swap_swap p⟩)
      fun _ _ ↦ by simp [mul_comm, chordDist_comm]
  rw [hswap, ← coCircularPotential_def]; ring

/-- The co-circular potential equals one-half of the quadratic form `invDistPowQuadForm`. -/
theorem coCircularPotential_eq_half_invDistPowQuadForm {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) :
    coCircularPotential α m θ = (1 / 2) * invDistPowQuadForm α θ m := by
  linarith [two_mul_coCircularPotential_eq_invDistPowQuadForm α m θ]

/-- Exact second-order expansion of `coCircularPotential` under a mass perturbation `m + v`. -/
theorem coCircularPotential_add_eq {n : ℕ} (α : ℝ) (m v θ : Fin n → ℝ) :
    coCircularPotential α (m + v) θ =
      coCircularPotential α m θ + dotProduct v (invDistPowMatrix α θ *ᵥ m) +
        (1 / 2) * invDistPowQuadForm α θ v := by
  rw [coCircularPotential_eq_half_invDistPowQuadForm α (m + v) θ,
    coCircularPotential_eq_half_invDistPowQuadForm α m θ]
  simp only [invDistPowQuadForm_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  have hsymm : dotProduct m (invDistPowMatrix α θ *ᵥ v) =
      dotProduct v (invDistPowMatrix α θ *ᵥ m) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_invDistPowMatrix α θ).eq,
      dotProduct_comm]
  linarith

private lemma chordDist_regularSimplexAngles_three {j : Fin 3} (hj : j ∈ Finset.univ.erase 0) :
    chordDist (regularSimplexAngles 3 j) (regularSimplexAngles 3 0) = √3 := by
  fin_cases j
  · simp at hj
  · rw [chordDist_def]
    simp only [regularSimplexAngles_apply, Fin.val_zero, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat]
    rw [show (2 * Real.pi * (1 + 1) / 3 - 2 * Real.pi * (0 + 1) / 3) / 2 = Real.pi / 3 by ring,
      Real.sin_pi_div_three, show (2 : ℝ) * (√3 / 2) = √3 by ring,
      abs_of_nonneg (Real.sqrt_nonneg 3)]
  · rw [chordDist_def]
    simp only [regularSimplexAngles_apply, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
    rw [show (2 * Real.pi * (2 + 1) / 3 - 2 * Real.pi * (0 + 1) / 3) / 2 =
        Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three, show (2 : ℝ) * (√3 / 2) = √3 by ring,
      abs_of_nonneg (Real.sqrt_nonneg 3)]

/-- Counterexample on the unit-mass equilateral triangle in $\mathcal{CC}_0$ at $\alpha = 2$
showing that $\frac{\partial U_\alpha}{\partial m_k}$ is not equal to the unpowered sum
$\sum_{j \ne k} m_j / r_{jk}$. -/
theorem coCircularMassPartial_ne_unpowered_sum_fin_three :
    (fun _ : Fin 3 ↦ (1 : ℝ), regularSimplexAngles 3) ∈ centeredCoCircularConfigSet 2 3 ∧
      coCircularMassPartial 2 (fun _ : Fin 3 ↦ 1) (regularSimplexAngles 3) 0 ≠
        ∑ j ∈ Finset.univ.erase 0,
          (1 : ℝ) / chordDist (regularSimplexAngles 3 j) (regularSimplexAngles 3 0) := by
  refine ⟨regularSimplexAngles_mem_centeredCoCircularConfigSet (by decide) (by norm_num)
    (by norm_num), ?_⟩
  rw [coCircularMassPartial_def]
  have h1 : (∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (1 : ℝ) / chordDist (regularSimplexAngles 3 j) (regularSimplexAngles 3 0) ^ (2 : ℝ)) =
      2 / 3 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [chordDist_regularSimplexAngles_three hj, Real.rpow_two,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; norm_num
  have h2 : (∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (1 : ℝ) / chordDist (regularSimplexAngles 3 j) (regularSimplexAngles 3 0)) = 2 / √3 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [chordDist_regularSimplexAngles_three hj]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; ring
  rw [h1, h2]
  intro heq
  have hsq3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : √3 = 3 := by field_simp [hsq3.ne'] at heq; linarith
  have h9 : (3 : ℝ) = 9 := calc
    (3 : ℝ) = (√3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ = 3 ^ 2 := by rw [h3]
    _ = 9 := by norm_num
  norm_num at h9

/-- Counterexample on the unit-mass equilateral triangle in $\mathcal{CC}_0$ at $\alpha = 1$
showing that $U_\alpha(\mathbf{m}, \theta)$ is not equal to $\mathbf{m}^T H_{\mathbf{m}} \mathbf{m}$
without the factor $\frac{1}{2}$. -/
theorem coCircularPotential_ne_invDistPowQuadForm_fin_three :
    (fun _ : Fin 3 ↦ (1 : ℝ), regularSimplexAngles 3) ∈ centeredCoCircularConfigSet 1 3 ∧
      coCircularPotential 1 (fun _ : Fin 3 ↦ 1) (regularSimplexAngles 3) ≠
        invDistPowQuadForm 1 (regularSimplexAngles 3) (fun _ : Fin 3 ↦ 1) := by
  refine ⟨regularSimplexAngles_mem_centeredCoCircularConfigSet (by decide) (by norm_num)
    (by norm_num), ?_⟩
  let m : Fin 3 → ℝ := fun _ ↦ 1
  let θ : Fin 3 → ℝ := regularSimplexAngles 3
  have hpos : 0 < coCircularPotential 1 m θ := by
    rw [coCircularPotential_def]
    refine Finset.sum_pos' (fun p _ ↦ div_nonneg (by positivity)
      (Real.rpow_nonneg (chordDist_nonneg (θ p.1) (θ p.2)) 1))
      ⟨((0 : Fin 3), (1 : Fin 3)), by decide, ?_⟩
    have hd := chordDist_pos_of_mem_angularSimplex
      (regularSimplexAngles_mem_angularSimplex (by decide : 1 ≤ 3)) (by decide : (0 : Fin 3) ≠ 1)
    exact div_pos (by norm_num [m]) (Real.rpow_pos_of_pos hd 1)
  have h2 := two_mul_coCircularPotential_eq_invDistPowQuadForm 1 m θ
  change coCircularPotential 1 m θ ≠ invDistPowQuadForm 1 θ m
  linarith

/-! ### Dihedral matrices $P, S, \mathcal{P}, \mathcal{S}$ and `DihedralGroup n` actions -/

/-- Cyclic shift matrix $P$ on mass vectors: row $i < n - 1$ has $1$ at $i + 1$, and row $n - 1$
has $1$ at $0$. -/
def massShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0)
    else (if j.val = 0 then 1 else 0)

theorem massShiftMatrix_def (n : ℕ) : massShiftMatrix n =
    Matrix.of fun i j ↦ if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0)
      else (if j.val = 0 then 1 else 0) := by rfl

@[simp, grind =]
theorem massShiftMatrix_apply (n : ℕ) (i j : Fin n) : massShiftMatrix n i j =
    if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0)
    else (if j.val = 0 then 1 else 0) := by rfl

/-- Reflection matrix $S$ on mass vectors: row $i < n - 1$ has $1$ at $n - 2 - i$, and row $n - 1$
has $1$ at $n - 1$. -/
def massReflectMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < n then (if j.val = n - 2 - i.val then 1 else 0)
    else (if j.val = n - 1 then 1 else 0)

theorem massReflectMatrix_def (n : ℕ) : massReflectMatrix n =
    Matrix.of fun i j ↦ if i.val + 1 < n then (if j.val = n - 2 - i.val then 1 else 0)
      else (if j.val = n - 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem massReflectMatrix_apply (n : ℕ) (i j : Fin n) : massReflectMatrix n i j =
    if i.val + 1 < n then (if j.val = n - 2 - i.val then 1 else 0)
    else (if j.val = n - 1 then 1 else 0) := by rfl

/-- Cyclic shift matrix $\mathcal{P}$ on angle vectors in $\mathcal{K}_0$: row $i < n - 1$ has
$-1$ at $0$ and $+1$ at $i + 1$, and row $n - 1$ has $1$ at $n - 1$. -/
def angleShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < n then
    (if j.val = 0 then -1 else if j.val = i.val + 1 then 1 else 0)
    else (if j.val = n - 1 then 1 else 0)

theorem angleShiftMatrix_def (n : ℕ) : angleShiftMatrix n =
    Matrix.of fun i j ↦ if i.val + 1 < n then
      (if j.val = 0 then -1 else if j.val = i.val + 1 then 1 else 0)
      else (if j.val = n - 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem angleShiftMatrix_apply (n : ℕ) (i j : Fin n) : angleShiftMatrix n i j =
    if i.val + 1 < n then (if j.val = 0 then -1 else if j.val = i.val + 1 then 1 else 0)
    else (if j.val = n - 1 then 1 else 0) := by rfl

/-- Reflection matrix $\mathcal{S}$ on angle vectors in $\mathcal{K}_0$: row $i < n - 1$ has
$-1$ at $n - 2 - i$ and $+1$ at $n - 1$, and row $n - 1$ has $1$ at $n - 1$. -/
def angleReflectMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < n then
    (if j.val = n - 2 - i.val then -1 else if j.val = n - 1 then 1 else 0)
    else (if j.val = n - 1 then 1 else 0)

theorem angleReflectMatrix_def (n : ℕ) : angleReflectMatrix n =
    Matrix.of fun i j ↦ if i.val + 1 < n then
      (if j.val = n - 2 - i.val then -1 else if j.val = n - 1 then 1 else 0)
      else (if j.val = n - 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem angleReflectMatrix_apply (n : ℕ) (i j : Fin n) : angleReflectMatrix n i j =
    if i.val + 1 < n then (if j.val = n - 2 - i.val then -1 else if j.val = n - 1 then 1 else 0)
    else (if j.val = n - 1 then 1 else 0) := by rfl

private def affineZModPerm {n : ℕ} (c : ZMod n) : DihedralGroup n → Equiv.Perm (ZMod n)
  | .r a => ⟨fun x ↦ x + a, fun x ↦ x - a, fun _ ↦ by ring, fun _ ↦ by ring⟩
  | .sr a => ⟨fun x ↦ a - c - x, fun x ↦ a - c - x, fun _ ↦ by ring, fun _ ↦ by ring⟩

private lemma affineZModPerm_mul {n : ℕ} (c : ZMod n) (g₁ g₂ : DihedralGroup n) (x : ZMod n) :
    affineZModPerm c (g₁ * g₂) x = affineZModPerm c g₂ (affineZModPerm c g₁ x) := by
  rcases g₁ with a | a <;> rcases g₂ with b | b <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, affineZModPerm, Equiv.coe_fn_mk] <;> ring

private def affineDihedralPerm {n : ℕ} (c : ZMod n) (g : DihedralGroup n) : Equiv.Perm (Fin n) where
  toFun i :=
    have : NeZero n := ⟨i.pos.ne'⟩
    ⟨(affineZModPerm c g (i.val : ZMod n)).val, ZMod.val_lt _⟩
  invFun i :=
    have : NeZero n := ⟨i.pos.ne'⟩
    ⟨((affineZModPerm c g).symm (i.val : ZMod n)).val, ZMod.val_lt _⟩
  left_inv i := by
    have : NeZero n := ⟨i.pos.ne'⟩
    ext; simp [ZMod.val_natCast_of_lt i.isLt]
  right_inv i := by
    have : NeZero n := ⟨i.pos.ne'⟩
    ext; simp [ZMod.val_natCast_of_lt i.isLt]

private lemma affineDihedralPerm_one {n : ℕ} (c : ZMod n) :
    affineDihedralPerm c (1 : DihedralGroup n) = 1 := by
  ext i
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [DihedralGroup.one_def]
  simp [affineDihedralPerm, affineZModPerm, Nat.mod_eq_of_lt i.isLt]

private lemma affineDihedralPerm_mul {n : ℕ} (c : ZMod n) (g₁ g₂ : DihedralGroup n) (i : Fin n) :
    affineDihedralPerm c (g₁ * g₂) i = affineDihedralPerm c g₂ (affineDihedralPerm c g₁ i) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  ext; simp [affineDihedralPerm, affineZModPerm_mul]

private lemma affineDihedralPerm_r_natCast_val {n : ℕ} (c : ZMod n) (d : ℕ) (k : Fin n) :
    (affineDihedralPerm c (DihedralGroup.r (d : ZMod n)) k).val = (k.val + d) % n := by
  have : NeZero n := ⟨k.pos.ne'⟩
  simp only [affineDihedralPerm, affineZModPerm, Equiv.coe_fn_mk]
  rw [← Nat.cast_add, ZMod.val_natCast]

private lemma affineDihedralPerm_r_one {n : ℕ} (c : ZMod n) :
    affineDihedralPerm c (DihedralGroup.r (1 : ZMod n)) = finRotate n := by
  ext k
  have hv := affineDihedralPerm_r_natCast_val c 1 k
  rw [Nat.cast_one] at hv; rw [hv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
  rw [coe_finRotate]
  by_cases hk : k = Fin.last m
  · subst hk; simp
  · rw [ite_eq_right hk]
    have := Fin.val_lt_last hk
    exact Nat.mod_eq_of_lt (by omega)

/-- Permutation of particle indices `Fin n` induced by `g : DihedralGroup n` in the mass
representation (`r 1` shifts indices by $+1 \pmod n$ and `sr 0` reflects indices $i < n - 1$ to
$n - 2 - i$ while fixing $n - 1$). -/
def dihedralMassPerm {n : ℕ} (g : DihedralGroup n) : Equiv.Perm (Fin n) :=
  affineDihedralPerm 2 g

@[simp, grind =]
theorem dihedralMassPerm_one {n : ℕ} : dihedralMassPerm (1 : DihedralGroup n) = 1 :=
  affineDihedralPerm_one 2

/-- Contravariant composition law for `dihedralMassPerm` inducing a left action on `Fin n → ℝ`. -/
theorem dihedralMassPerm_mul {n : ℕ} (g₁ g₂ : DihedralGroup n) (i : Fin n) :
    dihedralMassPerm (g₁ * g₂) i = dihedralMassPerm g₂ (dihedralMassPerm g₁ i) :=
  affineDihedralPerm_mul 2 g₁ g₂ i

/-- Rotation `DihedralGroup.r (d : ZMod n)` shifts index `k` to `(k + d) % n`. -/
theorem dihedralMassPerm_r_natCast_val {n : ℕ} (d : ℕ) (k : Fin n) :
    (dihedralMassPerm (DihedralGroup.r (d : ZMod n)) k).val = (k.val + d) % n :=
  affineDihedralPerm_r_natCast_val 2 d k

@[simp, grind =]
theorem dihedralMassPerm_r_one {n : ℕ} :
    dihedralMassPerm (DihedralGroup.r (1 : ZMod n)) = finRotate n :=
  affineDihedralPerm_r_one 2

/-- Reflection `DihedralGroup.sr 0` sends `k < n - 1` to `n - 2 - k` and fixes `n - 1`. -/
theorem dihedralMassPerm_sr_zero_val {n : ℕ} (k : Fin n) :
    (dihedralMassPerm (DihedralGroup.sr 0) k).val =
      if k.val + 1 < n then n - 2 - k.val else n - 1 := by
  have : NeZero n := ⟨k.pos.ne'⟩
  simp only [dihedralMassPerm, affineDihedralPerm, affineZModPerm, Equiv.coe_fn_mk]
  let t : ℕ := if k.val + 1 < n then n - 2 - k.val else n - 1
  have ht_lt : t < n := by dsimp [t]; split_ifs <;> omega
  have hcast : (0 : ZMod n) - 2 - (k.val : ZMod n) = (t : ZMod n) := by
    suffices h0 : (t : ZMod n) + (2 : ℕ) + (k.val : ZMod n) = 0 by
      push_cast at h0; linear_combination -h0
    rw [← Nat.cast_add, ← Nat.cast_add]; dsimp [t]
    split_ifs with hk
    · rw [show n - 2 - k.val + 2 + k.val = n by omega, ZMod.natCast_self]
    · rw [show n - 1 + 2 + k.val = 2 * n by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [hcast, ZMod.val_natCast_of_lt ht_lt]

private def dihedralGapPerm {n : ℕ} (g : DihedralGroup n) : Equiv.Perm (Fin n) :=
  affineDihedralPerm 1 g

private lemma dihedralGapPerm_sr_zero_val {n : ℕ} (k : Fin n) :
    (dihedralGapPerm (DihedralGroup.sr 0) k).val = n - 1 - k.val := by
  have : NeZero n := ⟨k.pos.ne'⟩
  simp only [dihedralGapPerm, affineDihedralPerm, affineZModPerm, Equiv.coe_fn_mk]
  have hcast : (0 : ZMod n) - 1 - (k.val : ZMod n) = ((n - 1 - k.val : ℕ) : ZMod n) := by
    suffices h0 : ((n - 1 - k.val : ℕ) : ZMod n) + (1 : ℕ) + (k.val : ZMod n) = 0 by
      push_cast at h0; linear_combination -h0
    rw [← Nat.cast_add, ← Nat.cast_add, show n - 1 - k.val + 1 + k.val = n by omega,
      ZMod.natCast_self]
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

/-- Linear action of `DihedralGroup n` on mass vectors `Fin n → ℝ` generated by $P$ and $S$. -/
def dihedralMassAction {n : ℕ} (g : DihedralGroup n) (m : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ m (dihedralMassPerm g i)

theorem dihedralMassAction_def {n : ℕ} (g : DihedralGroup n) (m : Fin n → ℝ) :
    dihedralMassAction g m = fun i ↦ m (dihedralMassPerm g i) := by rfl

theorem dihedralMassAction_apply {n : ℕ} (g : DihedralGroup n) (m : Fin n → ℝ) (i : Fin n) :
    dihedralMassAction g m i = m (dihedralMassPerm g i) := by rfl

@[simp, grind =]
theorem dihedralMassAction_one {n : ℕ} (m : Fin n → ℝ) :
    dihedralMassAction (1 : DihedralGroup n) m = m := by ext i; simp [dihedralMassAction_apply]

@[simp, grind =]
theorem dihedralMassAction_mul {n : ℕ} (g₁ g₂ : DihedralGroup n) (m : Fin n → ℝ) :
    dihedralMassAction (g₁ * g₂) m = dihedralMassAction g₁ (dihedralMassAction g₂ m) := by
  ext i; simp [dihedralMassAction_apply, dihedralMassPerm_mul]

/-- Bundled `MulAction (DihedralGroup n) (Fin n → ℝ)` structure for the dihedral mass action. -/
@[instance_reducible]
def dihedralMassMulAction (n : ℕ) : MulAction (DihedralGroup n) (Fin n → ℝ) where
  smul := dihedralMassAction
  one_smul := dihedralMassAction_one
  mul_smul := dihedralMassAction_mul

private def toGaps {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if _ : i.val = 0 then θ i else θ i - θ ⟨i.val - 1, by omega⟩

private def ofGaps {n : ℕ} (Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), Δ j

private lemma filter_le_zero_fin {n : ℕ} (i : Fin n) (hi : i.val = 0) :
    Finset.univ.filter (fun j : Fin n ↦ j ≤ i) = {i} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hj ↦ Fin.ext (by have := Fin.le_def.mp hj; omega), fun hj ↦ hj ▸ le_rfl⟩

private lemma filter_le_pred_fin {n : ℕ} (i : Fin n) (_hi : i.val ≠ 0) :
    Finset.univ.filter (fun j : Fin n ↦ j ≤ i) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
    Fin.ext_iff]; omega

private lemma toGaps_ofGaps {n : ℕ} (Δ : Fin n → ℝ) : toGaps (ofGaps Δ) = Δ := by
  ext i; simp only [toGaps]; split_ifs with hi
  · simp [ofGaps, filter_le_zero_fin i hi]
  · simp only [ofGaps]
    rw [filter_le_pred_fin i hi, Finset.sum_insert]
    · ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

private lemma ofGaps_toGaps {n : ℕ} (θ : Fin n → ℝ) : ofGaps (toGaps θ) = θ := by
  suffices h : ∀ (k : ℕ) (hk : k < n), ofGaps (toGaps θ) ⟨k, hk⟩ = θ ⟨k, hk⟩ by
    ext ⟨k, hk⟩; exact h k hk
  intro k
  induction k with
  | zero => intro hk; simp [ofGaps, filter_le_zero_fin ⟨0, hk⟩ rfl, toGaps]
  | succ k ih =>
    intro hk
    let i : Fin n := ⟨k + 1, hk⟩
    have hi : i.val ≠ 0 := by simp [i]
    rw [ofGaps, filter_le_pred_fin i hi, Finset.sum_insert]
    · have hprev : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := rfl
      have htg : toGaps θ i = θ i - θ ⟨k, by omega⟩ := dite_eq_right hi
      rw [hprev]
      change toGaps θ i + ofGaps (toGaps θ) ⟨k, by omega⟩ = θ ⟨k + 1, hk⟩
      rw [htg, ih (by omega)]; ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i]; omega

private lemma mem_angularSimplex_iff_toGaps {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ angularSimplex n ↔
      (∀ j, 0 < toGaps θ j) ∧ ∀ _ : 0 < n, ∑ j, toGaps θ j = 2 * Real.pi := by
  have hlast : ∀ h : 0 < n, ∑ j, toGaps θ j = θ ⟨n - 1, Nat.sub_one_lt_of_lt h⟩ := fun h ↦ by
    let last : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt h⟩
    have huniv : Finset.univ.filter (fun j : Fin n ↦ j ≤ last) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, last]
      exact iff_true_intro (Nat.le_sub_one_of_lt j.isLt)
    exact (by simp [ofGaps, huniv] : ∑ j, toGaps θ j = ofGaps (toGaps θ) last).trans
      (congrFun (ofGaps_toGaps θ) last)
  rw [mem_angularSimplex_iff]
  refine ⟨fun ⟨hpos, hmono, h2pi⟩ ↦ ⟨fun j ↦ ?_, fun h ↦ (hlast h).trans (h2pi h)⟩,
    fun ⟨hgap, h2pi⟩ ↦ ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun h ↦ (hlast h).symm.trans (h2pi h)⟩⟩
  · simp only [toGaps]; split_ifs with hj
    · exact hpos j
    · exact sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
  · rw [← ofGaps_toGaps θ]
    exact Finset.sum_pos (fun j _ ↦ hgap j) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  · rw [← ofGaps_toGaps θ]; simp only [ofGaps]
    have hsub : Finset.univ.filter (fun l : Fin n ↦ l ≤ i) ⊆
        Finset.univ.filter (fun l : Fin n ↦ l ≤ j) := fun l hl ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.trans hij.le⟩
    rw [← Finset.sum_sdiff hsub]
    have hpos_sdiff : 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≤ j) \
        Finset.univ.filter (fun l : Fin n ↦ l ≤ i), toGaps θ l :=
      Finset.sum_pos (fun l _ ↦ hgap l) ⟨j, by simp [hij.not_ge]⟩
    linarith

/-- Linear action of `DihedralGroup n` on angle vectors `Fin n → ℝ` generated by $\mathcal{P}$
and $\mathcal{S}$ (conjugate via gap coordinates to the dihedral permutation of angular gaps). -/
def dihedralAngleAction {n : ℕ} (g : DihedralGroup n) (θ : Fin n → ℝ) : Fin n → ℝ :=
  ofGaps fun i ↦ toGaps θ (dihedralGapPerm g i)

@[simp, grind =]
theorem dihedralAngleAction_one {n : ℕ} (θ : Fin n → ℝ) :
    dihedralAngleAction (1 : DihedralGroup n) θ = θ := by
  rw [dihedralAngleAction, dihedralGapPerm, affineDihedralPerm_one]
  exact ofGaps_toGaps θ

@[simp, grind =]
theorem dihedralAngleAction_mul {n : ℕ} (g₁ g₂ : DihedralGroup n) (θ : Fin n → ℝ) :
    dihedralAngleAction (g₁ * g₂) θ = dihedralAngleAction g₁ (dihedralAngleAction g₂ θ) := by
  rw [dihedralAngleAction, dihedralAngleAction, dihedralAngleAction, toGaps_ofGaps]
  congr 1; ext i; congr 1; exact affineDihedralPerm_mul 1 g₁ g₂ i

/-- Bundled `MulAction (DihedralGroup n) (Fin n → ℝ)` structure for the dihedral angle action. -/
@[instance_reducible]
def dihedralAngleMulAction (n : ℕ) : MulAction (DihedralGroup n) (Fin n → ℝ) where
  smul := dihedralAngleAction
  one_smul := dihedralAngleAction_one
  mul_smul := dihedralAngleAction_mul

private lemma sum_two_fin {n : ℕ} {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) (c₀ c₁ : ℝ)
    (f : Fin n → ℝ) (A : Fin n → ℝ)
    (hA : ∀ x, A x = if x = j₀ then c₀ else if x = j₁ then c₁ else 0) :
    (∑ x : Fin n, A x * f x) = c₀ * f j₀ + c₁ * f j₁ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩)]
  have h0 : (∑ x ∈ (Finset.univ.erase j₀).erase j₁, A x * f x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [hA, ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
        ite_eq_right (Finset.mem_erase.mp hx).1, zero_mul]
  rw [h0, add_zero, hA j₀, ite_eq_left rfl, hA j₁, ite_eq_right hne.symm, ite_eq_left rfl]

private lemma sum_one_fin {n : ℕ} (j₀ : Fin n) (f A : Fin n → ℝ)
    (hA : ∀ x, A x = if x = j₀ then 1 else 0) : (∑ x : Fin n, A x * f x) = f j₀ := by
  simp_rw [hA]; simp

@[simp, grind =]
theorem massShiftMatrix_mulVec_apply {n : ℕ} (m : Fin n → ℝ) (i : Fin n) :
    (massShiftMatrix n *ᵥ m) i = m (finRotate n i) := by
  refine sum_one_fin (finRotate n i) m (massShiftMatrix n i) fun j ↦ ?_
  have hv := dihedralMassPerm_r_natCast_val 1 i
  rw [Nat.cast_one, dihedralMassPerm_r_one] at hv
  rw [massShiftMatrix_apply]
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; rw [ite_eq_left hi]
    by_cases hj : j = finRotate n i
    · subst hj; rw [ite_eq_left rfl, hv, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right (hv ▸ Fin.val_ne_of_ne hj)]
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; rw [ite_eq_right hi]
    by_cases hj : j = finRotate n i
    · subst hj; rw [ite_eq_left rfl, hv, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right (hv ▸ Fin.val_ne_of_ne hj)]

theorem massReflectMatrix_mulVec_apply {n : ℕ} (m : Fin n → ℝ) (i : Fin n) :
    (massReflectMatrix n *ᵥ m) i = m (dihedralMassPerm (DihedralGroup.sr 0) i) := by
  refine sum_one_fin (dihedralMassPerm (DihedralGroup.sr 0) i) m (massReflectMatrix n i) fun j ↦ ?_
  have hv := dihedralMassPerm_sr_zero_val i
  rw [massReflectMatrix_apply]
  by_cases hi : i.val + 1 < n
  · rw [ite_eq_left hi] at hv ⊢
    by_cases hj : j = dihedralMassPerm (DihedralGroup.sr 0) i
    · subst hj; rw [ite_eq_left rfl, hv, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right (hv ▸ Fin.val_ne_of_ne hj)]
  · rw [ite_eq_right hi] at hv ⊢
    by_cases hj : j = dihedralMassPerm (DihedralGroup.sr 0) i
    · subst hj; rw [ite_eq_left rfl, hv, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right (hv ▸ Fin.val_ne_of_ne hj)]

theorem angleShiftMatrix_mulVec_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    (angleShiftMatrix n *ᵥ θ) i =
      if h : i.val + 1 < n then θ ⟨i.val + 1, h⟩ - θ ⟨0, i.pos⟩
      else θ ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi
  · have hne : (⟨0, i.pos⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [sum_two_fin hne (-1) 1 θ (angleShiftMatrix n i) fun x ↦ by
      rw [angleShiftMatrix_apply, ite_eq_left hi]; simp [Fin.ext_iff]]; ring
  · refine sum_one_fin ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ θ (angleShiftMatrix n i) fun x ↦ ?_
    rw [angleShiftMatrix_apply, ite_eq_right hi]; simp [Fin.ext_iff]

theorem angleReflectMatrix_mulVec_apply {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    (angleReflectMatrix n *ᵥ θ) i =
      if h : i.val + 1 < n then
        θ ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ - θ ⟨n - 2 - i.val, by omega⟩
      else θ ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi
  · have hne : (⟨n - 2 - i.val, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rw [sum_two_fin hne (-1) 1 θ (angleReflectMatrix n i) fun x ↦ by
      rw [angleReflectMatrix_apply, ite_eq_left hi]; simp [Fin.ext_iff]]; ring
  · refine sum_one_fin ⟨n - 1, Nat.sub_one_lt_of_lt i.pos⟩ θ (angleReflectMatrix n i) fun x ↦ ?_
    rw [angleReflectMatrix_apply, ite_eq_right hi]; simp [Fin.ext_iff]

/-- Generator `DihedralGroup.r 1` acts on mass vectors by `massShiftMatrix n`. -/
theorem dihedralMassAction_r_one {n : ℕ} (m : Fin n → ℝ) :
    dihedralMassAction (DihedralGroup.r 1) m = massShiftMatrix n *ᵥ m := by
  ext i; simp [dihedralMassAction_apply]

/-- Generator `DihedralGroup.sr 0` acts on mass vectors by `massReflectMatrix n`. -/
theorem dihedralMassAction_sr_zero {n : ℕ} (m : Fin n → ℝ) :
    dihedralMassAction (DihedralGroup.sr 0) m = massReflectMatrix n *ᵥ m := by
  ext i; rw [dihedralMassAction_apply, massReflectMatrix_mulVec_apply]

/-- Generator `DihedralGroup.r 1` acts on angle vectors by `angleShiftMatrix n`. -/
theorem dihedralAngleAction_r_one {n : ℕ} (θ : Fin n → ℝ) :
    dihedralAngleAction (DihedralGroup.r 1) θ = angleShiftMatrix n *ᵥ θ := by
  suffices h : (fun i ↦ toGaps θ (dihedralGapPerm (DihedralGroup.r 1) i)) =
      toGaps (angleShiftMatrix n *ᵥ θ) by rw [dihedralAngleAction, h, ofGaps_toGaps]
  ext i
  have hn : 0 < n := i.pos
  have hv := affineDihedralPerm_r_natCast_val 1 1 i
  rw [Nat.cast_one] at hv
  by_cases hi_lt : i.val + 1 < n
  · have hrot : dihedralGapPerm (DihedralGroup.r 1) i = ⟨i.val + 1, hi_lt⟩ :=
      Fin.ext (by rw [dihedralGapPerm, hv, Nat.mod_eq_of_lt hi_lt])
    rw [hrot]
    have hsucc_nz : (⟨i.val + 1, hi_lt⟩ : Fin n).val ≠ 0 := by simp
    by_cases hi0 : i.val = 0
    · simp only [toGaps, dite_eq_right hsucc_nz, dite_eq_left hi0,
        angleShiftMatrix_mulVec_apply, dite_eq_left hi_lt]
      congr 2; exact Fin.ext (by simp; omega)
    · have hprev_lt : (i.val - 1) + 1 < n := by omega
      simp only [toGaps, dite_eq_right hsucc_nz, dite_eq_right hi0,
        angleShiftMatrix_mulVec_apply, dite_eq_left hi_lt, dite_eq_left hprev_lt]
      have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      have h2 : (⟨i.val - 1 + 1, hprev_lt⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [h1, h2]; ring
  · have hrot : dihedralGapPerm (DihedralGroup.r 1) i = ⟨0, hn⟩ :=
      Fin.ext (by rw [dihedralGapPerm, hv, show i.val + 1 = n by omega, Nat.mod_self])
    rw [hrot]
    by_cases hn1 : n = 1
    · subst hn1; rw [Subsingleton.elim i ⟨0, by decide⟩]
      simp [toGaps, angleShiftMatrix_mulVec_apply]
    · have hi_nz : i.val ≠ 0 := by omega
      have hprev_lt : (i.val - 1) + 1 < n := by omega
      simp only [toGaps, ↓reduceDIte, dite_eq_right hi_nz,
        angleShiftMatrix_mulVec_apply, dite_eq_right hi_lt, dite_eq_left hprev_lt]
      have hlast : (⟨i.val - 1 + 1, hprev_lt⟩ : Fin n) = ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ :=
        Fin.ext (by simp; omega)
      rw [hlast]; ring

/-- Generator `DihedralGroup.sr 0` acts on angle vectors by `angleReflectMatrix n`. -/
theorem dihedralAngleAction_sr_zero {n : ℕ} (θ : Fin n → ℝ) :
    dihedralAngleAction (DihedralGroup.sr 0) θ = angleReflectMatrix n *ᵥ θ := by
  suffices h : (fun i ↦ toGaps θ (dihedralGapPerm (DihedralGroup.sr 0) i)) =
      toGaps (angleReflectMatrix n *ᵥ θ) by rw [dihedralAngleAction, h, ofGaps_toGaps]
  ext i
  have hn : 0 < n := i.pos
  rw [show dihedralGapPerm (DihedralGroup.sr 0) i = ⟨n - 1 - i.val, by omega⟩ from
    Fin.ext (dihedralGapPerm_sr_zero_val i)]
  by_cases hi_lt : i.val + 1 < n
  · have hrev_nz : (⟨n - 1 - i.val, by omega⟩ : Fin n).val ≠ 0 := by simp; omega
    by_cases hi0 : i.val = 0
    · simp only [toGaps, dite_eq_right hrev_nz, dite_eq_left hi0,
        angleReflectMatrix_mulVec_apply, dite_eq_left hi_lt]
      congr 2 <;> exact Fin.ext (by simp; omega)
    · have hprev_lt : (i.val - 1) + 1 < n := by omega
      simp only [toGaps, dite_eq_right hrev_nz, dite_eq_right hi0,
        angleReflectMatrix_mulVec_apply, dite_eq_left hi_lt, dite_eq_left hprev_lt]
      have h1 : (⟨n - 2 - (i.val - 1), by omega⟩ : Fin n) = ⟨n - 1 - i.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h2 : (⟨n - 1 - i.val - 1, by omega⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2]; ring
  · have hrev_z : (⟨n - 1 - i.val, by omega⟩ : Fin n).val = 0 := by simp; omega
    by_cases hn1 : n = 1
    · subst hn1; rw [Subsingleton.elim i ⟨0, by decide⟩]
      simp [toGaps, angleReflectMatrix_mulVec_apply]
    · have hi_nz : i.val ≠ 0 := by omega
      have hprev_lt : (i.val - 1) + 1 < n := by omega
      simp only [toGaps, dite_eq_left hrev_z, dite_eq_right hi_nz,
        angleReflectMatrix_mulVec_apply, dite_eq_right hi_lt, dite_eq_left hprev_lt]
      have h0 : (⟨n - 2 - (i.val - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      have h0' : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      rw [h0, h0']; ring

/-- The dihedral angle action preserves `angularSimplex n`. -/
theorem dihedralAngleAction_mem_angularSimplex {n : ℕ} (g : DihedralGroup n) {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) : dihedralAngleAction g θ ∈ angularSimplex n := by
  rw [mem_angularSimplex_iff_toGaps] at hθ ⊢
  rw [dihedralAngleAction, toGaps_ofGaps]
  exact ⟨fun j ↦ hθ.1 (dihedralGapPerm g j),
    fun h ↦ (Equiv.sum_comp (dihedralGapPerm g) (toGaps θ)).trans (hθ.2 h)⟩

private lemma dihedralGroup_induction {n : ℕ} [NeZero n] {P : DihedralGroup n → Prop}
    (hone : P 1) (hmul : ∀ g₁ g₂, P g₁ → P g₂ → P (g₁ * g₂))
    (hr1 : P (DihedralGroup.r 1)) (hsr0 : P (DihedralGroup.sr 0)) :
    ∀ g, P g := by
  have hr_pow : ∀ k : ℕ, P (DihedralGroup.r (k : ZMod n)) := fun k ↦ by
    induction k with
    | zero => simpa using hone
    | succ k ih =>
      rw [← DihedralGroup.r_one_pow, pow_succ, DihedralGroup.r_one_pow]
      exact hmul _ _ ih hr1
  rintro (a | a)
  · rw [← ZMod.natCast_zmod_val a]; exact hr_pow a.val
  · rw [show DihedralGroup.sr a = DihedralGroup.sr 0 * DihedralGroup.r a by simp,
      ← ZMod.natCast_zmod_val a]
    exact hmul _ _ hsr0 (hr_pow a.val)

private lemma unitCirclePoint_angleShiftMatrix_mulVec {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) (k : Fin n) :
    unitCirclePoint ((angleShiftMatrix n *ᵥ θ) k) =
      unitCirclePoint (θ (finRotate n k)) *
        starRingEnd ℂ (unitCirclePoint (θ ⟨0, k.pos⟩)) := by
  rw [mem_angularSimplex_iff] at hθ
  have hn : 0 < n := k.pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [angleShiftMatrix_mulVec_apply]; split_ifs with hk
  · rw [show finRotate (m + 1) k = ⟨k.val + 1, hk⟩ from
      Fin.ext (coe_finRotate_of_ne_last (by intro he; simp [he] at hk)), unitCirclePoint_sub_angle]
  · rw [show k = Fin.last m from Fin.ext (by simp; omega), finRotate_last, hθ.2.2 hn,
      unitCirclePoint_two_pi]
    have h0 := unitCirclePoint_sub_angle (θ 0) (θ 0)
    rwa [sub_self, unitCirclePoint_zero] at h0

private lemma unitCirclePoint_angleReflectMatrix_mulVec {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) (k : Fin n) :
    unitCirclePoint ((angleReflectMatrix n *ᵥ θ) k) =
      starRingEnd ℂ (unitCirclePoint (θ (dihedralMassPerm (DihedralGroup.sr 0) k))) := by
  rw [mem_angularSimplex_iff] at hθ
  have hn : 0 < n := k.pos
  rw [angleReflectMatrix_mulVec_apply, hθ.2.2 hn]; split_ifs with hk
  · rw [show dihedralMassPerm (DihedralGroup.sr 0) k = ⟨n - 2 - k.val, by omega⟩ from
      Fin.ext (by rw [dihedralMassPerm_sr_zero_val, ite_eq_left hk]), unitCirclePoint_two_pi_sub]
  · rw [show dihedralMassPerm (DihedralGroup.sr 0) k = ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ from
      Fin.ext (by rw [dihedralMassPerm_sr_zero_val, ite_eq_right hk]), hθ.2.2 hn,
      unitCirclePoint_two_pi, map_one]

/-- On `angularSimplex n`, the dihedral angle action permutes pairwise chord distances via
`dihedralMassPerm g`. -/
theorem chordDist_dihedralAngleAction {n : ℕ} (g : DihedralGroup n) {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) (i j : Fin n) :
    chordDist (dihedralAngleAction g θ i) (dihedralAngleAction g θ j) =
      chordDist (θ (dihedralMassPerm g i)) (θ (dihedralMassPerm g j)) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  refine dihedralGroup_induction
    (P := fun g ↦ ∀ {θ : Fin n → ℝ}, θ ∈ angularSimplex n → ∀ i j : Fin n,
      chordDist (dihedralAngleAction g θ i) (dihedralAngleAction g θ j) =
        chordDist (θ (dihedralMassPerm g i)) (θ (dihedralMassPerm g j)))
    ?_ ?_ ?_ ?_ g hθ i j
  · intro θ _ i j; simp
  · intro g₁ g₂ ih₁ ih₂ θ hθ i j
    rw [dihedralAngleAction_mul, ih₁ (dihedralAngleAction_mem_angularSimplex g₂ hθ),
      ih₂ hθ, ← dihedralMassPerm_mul, ← dihedralMassPerm_mul]
  · intro θ hθ i j
    have h0 : (⟨0, j.pos⟩ : Fin n) = ⟨0, i.pos⟩ := rfl
    rw [dihedralAngleAction_r_one, dihedralMassPerm_r_one, chordDist_eq_norm_sub,
      chordDist_eq_norm_sub, unitCirclePoint_angleShiftMatrix_mulVec hθ i,
      unitCirclePoint_angleShiftMatrix_mulVec hθ j, h0, ← sub_mul, norm_mul, RCLike.norm_conj,
      norm_unitCirclePoint, mul_one]
  · intro θ hθ i j
    rw [dihedralAngleAction_sr_zero, chordDist_eq_norm_sub, chordDist_eq_norm_sub,
      unitCirclePoint_angleReflectMatrix_mulVec hθ i,
      unitCirclePoint_angleReflectMatrix_mulVec hθ j, ← map_sub, RCLike.norm_conj]

/-- Dihedral symmetry of the power-law potential: $U_\alpha(g \mathbf{m}, \hat{g} \theta) =
U_\alpha(\mathbf{m}, \theta)$ for every $g \in D_n$ and $\theta \in \mathcal{K}_0$. -/
theorem coCircularPotential_dihedral {n : ℕ} (α : ℝ) (g : DihedralGroup n) (m : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) :
    coCircularPotential α (dihedralMassAction g m) (dihedralAngleAction g θ) =
      coCircularPotential α m θ := by
  rw [coCircularPotential_eq_half_invDistPowQuadForm,
    coCircularPotential_eq_half_invDistPowQuadForm]
  congr 1
  simp only [invDistPowQuadForm_def, dotProduct, Matrix.mulVec]
  refine Fintype.sum_equiv (dihedralMassPerm g) _ _ fun i ↦ ?_
  rw [dihedralMassAction_apply]; congr 1
  refine Fintype.sum_equiv (dihedralMassPerm g) _ _ fun j ↦ ?_
  simp only [invDistPowMatrix_apply, dihedralMassAction_apply, Equiv.apply_eq_iff_eq]
  split_ifs with hij
  · simp
  · rw [chordDist_dihedralAngleAction g hθ i j]

private lemma mem_centeredCoCircularConfigSet_of_linear_unitCircle {n : ℕ} {α : ℝ} (hα : 0 < α)
    (g : DihedralGroup n) {m θ : Fin n → ℝ}
    (hmem : (m, θ) ∈ centeredCoCircularConfigSet α n)
    (Φ : ℂ →ₗ[ℝ] ℂ)
    (hq : ∀ k, unitCirclePoint (dihedralAngleAction g θ k) =
      Φ (unitCirclePoint (θ (dihedralMassPerm g k)))) :
    (dihedralMassAction g m, dihedralAngleAction g θ) ∈ centeredCoCircularConfigSet α n := by
  rw [mem_centeredCoCircularConfigSet_iff] at hmem ⊢
  obtain ⟨hm, hθ, hang, lam, hmass⟩ := hmem
  have hm' : ∀ k, 0 < dihedralMassAction g m k := fun k ↦ hm _
  have hθ' := dihedralAngleAction_mem_angularSimplex g hθ
  have hcomplex := (coCircular_complex_eq_iff_partials hα hm hθ lam).mpr ⟨hang, hmass⟩
  let σ := dihedralMassPerm g
  have hcomplex' : ∀ k,
      (∑ j ∈ Finset.univ.erase k,
        (dihedralMassAction g m j /
          chordDist (dihedralAngleAction g θ j) (dihedralAngleAction g θ k) ^ (α + 2)) •
          (unitCirclePoint (dihedralAngleAction g θ j) -
            unitCirclePoint (dihedralAngleAction g θ k))) +
        (lam / α) • unitCirclePoint (dihedralAngleAction g θ k) = 0 := fun k ↦ by
    have hterm := congrArg Φ (hcomplex (σ k))
    rw [map_zero] at hterm
    rw [← hterm, map_add, map_sum]
    congr 1
    · refine Finset.sum_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.mem_erase.mp hj).1,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (by simp [← h]), Finset.mem_univ _⟩,
          σ.apply_symm_apply j⟩)
        fun j _ ↦ ?_
      rw [dihedralMassAction_apply, chordDist_dihedralAngleAction g hθ j k, hq j, hq k,
        map_smul, map_sub]
    · rw [hq k, map_smul]
  obtain ⟨hang', hmass'⟩ := (coCircular_complex_eq_iff_partials hα hm' hθ' lam).mp hcomplex'
  exact ⟨hm', hθ', hang', lam, hmass'⟩

private lemma mem_centeredCoCircularConfigSet_dihedral_of_mem {n : ℕ} {α : ℝ} (hα : 0 < α)
    (g : DihedralGroup n) {m θ : Fin n → ℝ}
    (hmem : (m, θ) ∈ centeredCoCircularConfigSet α n) :
    (dihedralMassAction g m, dihedralAngleAction g θ) ∈ centeredCoCircularConfigSet α n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [mem_centeredCoCircularConfigSet_iff]
    exact ⟨fun k ↦ k.elim0, mem_angularSimplex_iff.mpr
      ⟨fun k ↦ k.elim0, fun i ↦ i.elim0, fun h ↦ absurd h (lt_irrefl 0)⟩,
      fun k ↦ k.elim0, 0, fun k ↦ k.elim0⟩
  have : NeZero n := ⟨hn0⟩
  refine dihedralGroup_induction
    (P := fun g ↦ ∀ {m θ : Fin n → ℝ}, (m, θ) ∈ centeredCoCircularConfigSet α n →
      (dihedralMassAction g m, dihedralAngleAction g θ) ∈ centeredCoCircularConfigSet α n)
    ?_ ?_ ?_ ?_ g hmem
  · intro m θ h; simpa using h
  · intro g₁ g₂ ih₁ ih₂ m θ h
    rw [dihedralMassAction_mul, dihedralAngleAction_mul]; exact ih₁ (ih₂ h)
  · intro m θ h
    have hθ := (mem_centeredCoCircularConfigSet_iff.mp h).2.1
    let c : ℂ := starRingEnd ℂ (unitCirclePoint (θ ⟨0, Nat.pos_of_ne_zero hn0⟩))
    refine mem_centeredCoCircularConfigSet_of_linear_unitCircle hα (DihedralGroup.r 1) h
      (LinearMap.mulRight ℝ c) fun k ↦ ?_
    rw [dihedralAngleAction_r_one, dihedralMassPerm_r_one,
      unitCirclePoint_angleShiftMatrix_mulVec hθ k]; rfl
  · intro m θ h
    have hθ := (mem_centeredCoCircularConfigSet_iff.mp h).2.1
    refine mem_centeredCoCircularConfigSet_of_linear_unitCircle hα (DihedralGroup.sr 0) h
      Complex.conjAe.toLinearMap fun k ↦ ?_
    rw [dihedralAngleAction_sr_zero, unitCirclePoint_angleReflectMatrix_mulVec hθ k]; rfl

/-- For $\alpha > 0$, the reduced centered co-circular configuration set $\mathcal{CC}_0$ is
invariant under the joint action of `DihedralGroup n`. -/
theorem mem_centeredCoCircularConfigSet_dihedral_iff {n : ℕ} {α : ℝ} (hα : 0 < α)
    (g : DihedralGroup n) (m θ : Fin n → ℝ) :
    (dihedralMassAction g m, dihedralAngleAction g θ) ∈ centeredCoCircularConfigSet α n ↔
      (m, θ) ∈ centeredCoCircularConfigSet α n := by
  refine ⟨fun h ↦ ?_, mem_centeredCoCircularConfigSet_dihedral_of_mem hα g⟩
  simpa [← dihedralMassAction_mul, ← dihedralAngleAction_mul] using
    mem_centeredCoCircularConfigSet_dihedral_of_mem hα g⁻¹ h

/-- Every dihedral mass permutation preserves total mass: $\sum_k ((g \mathbf{m})_k - m_k) = 0$. -/
theorem sum_dihedralMassAction_sub_eq_zero {n : ℕ} (g : DihedralGroup n) (m : Fin n → ℝ) :
    ∑ k, (dihedralMassAction g m k - m k) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (dihedralMassPerm g) m

end Papers.arxiv_2310_20313
