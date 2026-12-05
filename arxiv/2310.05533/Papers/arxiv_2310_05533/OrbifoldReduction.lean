module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_05533.LagrangeTop

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $P_V$ on an Orbifold: $S^1$-Reduction, Cubic Casimir, Conical Normal Form, and Double Cover

Formalization of Section 7 (*"$P_V$ on an orbifold"*) of Holger R. Dullin, *"The Lagrange top and
the fifth Painlevé equation"* (`arXiv:2310.05533v1`), under standard Lean axioms.

## Main declarations

- **Diagonal $S^1$-action, quadratic invariants, cubic Casimir, and realization**:
  `rotS1Complex`, `orbifoldXYComplex`, `orbifoldXYComplex_rotMatZ`, `orbifoldRho`, `orbifoldT`,
  `orbifoldU`, `orbifoldV`, `orbifoldRho_rotS1Complex`, `orbifoldT_rotS1Complex`,
  `orbifoldU_rotS1Complex`, `orbifoldV_rotS1Complex`, `orbifoldU_sq_add_orbifoldV_sq`,
  `orbifoldCasimir`, `orbifoldCasimir_invariants_eq_zero`, `orbifoldCoordMap`,
  `orbifoldCasimir_orbifoldCoordMap_eq_zero`, `exists_spherePoint_of_orbifoldCasimir_eq_zero`,
  `exists_spherePoint_iff_orbifoldCasimir_eq_zero`.
- **Cross-product Poisson structure and reduced Hamiltonian dynamics on $\mathbb{R}^3$**:
  `orbifoldHam`, `grad_orbifoldCasimir`, `isPoissonOperatorField_orbifold`,
  `crossBracket_orbifoldCasimir_left`, `isCasimirInvariant_orbifoldCasimir`,
  `crossHamiltonianVec_orbifoldHam`, `divergence_crossHamiltonianVec_orbifoldHam`,
  `hasDerivAt_orbifoldCoordMap_of_eulerPoisson`, `orbifoldHam_add_sq_eq_lagrangeTopRoundHam`,
  `IsLagrangeTopHamSolOn.hasDerivAt_orbifoldCoords`.
- **Smoothness vs. conical orbifold singularity and pole translation**:
  `not_isCompact_orbifoldReducedSurface`, `grad_orbifoldCasimir_eq_zero_iff`,
  `grad_orbifoldCasimir_ne_zero_of_ne`, `grad_orbifoldCasimir_eq_zero_unique_neg_pole`,
  `grad_orbifoldCasimir_eq_zero_unique_pos_pole`, `orbifoldCasimir_neg_pole_shift`,
  `orbifoldCasimir_pos_pole_shift`, `orbifoldCasimir_neg_pole_shift_eq_pos_pole_shift`.
- **Area-preserving affine transformation to conical normal form**:
  `orbifoldLambdaPlus`, `orbifoldLambdaMinus`, `orbifoldScaleSigma`, `orbifoldLambdaPlus_pos`,
  `orbifoldLambdaMinus_neg`, `orbifoldLambdaPlus_add_orbifoldLambdaMinus`,
  `orbifoldLambdaPlus_mul_orbifoldLambdaMinus`, `orbifoldPlaneMatrix`, `det_orbifoldPlaneMatrix`,
  `orbifoldRotMatrix`, `orbifoldScaleMatrix`, `orbifoldRotMatrix_mul_orbifoldScaleMatrix`,
  `orbifoldPlaneMap`, `det_coordJacobianMatrix_orbifoldPlaneMap`, `orbifoldConicalCasimir`,
  `orbifoldShiftedCasimir_eq_conicalCasimir`, `orbifoldCasimir_neg_pole_affine_eq_conicalCasimir`,
  `orbifoldCasimir_pos_pole_affine_eq_conicalCasimir`.
- **Conical unrolling / 2-to-1 double cover and non-degenerate witnesses**:
  `unrollCone`, `unrollCone_complex_sq`, `unrollCone_polar`, `unrollCone_fst_pos`,
  `unrollCone_cone_eq`, `unrollCone_neg`, `unrollCone_eq_iff`, `unrollCone_double_cover`,
  `exists_unrollCone_eq`, `mem_image_unrollCone_compl_zero_iff`,
  `orbifold_smooth_and_conical_witness`.

## Source correspondence & errata

Matches Section 7 (`PainleveLagrange.tex`, `arXiv:2310.05533v1`, lines 506–562). No mathematical
discrepancies occur in Section 7.
-/

public section

namespace Papers.arxiv_2310_05533

open Matrix Set
open scoped ContDiff Matrix Topology

/-! ### 1. Diagonal $S^1$-action, quadratic invariants, cubic Casimir, and realization -/

section InvariantsAndCasimir

private lemma exp_I_mul_ofReal (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Diagonal $S^1$-action $(a, l) \mapsto (e^{i\varphi} a, e^{i\varphi} l)$ on $\mathbb{C} \times
\mathbb{C}$ representing simultaneous rotation around the spatial $z$-axis. -/
noncomputable def rotS1Complex (φ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * φ) * p.1, Complex.exp (Complex.I * φ) * p.2)

/-- Unapplied definitional expansion of `rotS1Complex`. -/
theorem rotS1Complex_def (φ : ℝ) :
    rotS1Complex φ = fun p ↦
      (Complex.exp (Complex.I * φ) * p.1, Complex.exp (Complex.I * φ) * p.2) := by rfl

/-- Evaluation formula for `rotS1Complex`. -/
@[simp, grind =]
theorem rotS1Complex_apply (φ : ℝ) (p : ℂ × ℂ) :
    rotS1Complex φ p =
      (Complex.exp (Complex.I * φ) * p.1, Complex.exp (Complex.I * φ) * p.2) := by rfl

/-- Rotation by angle `0` acts trivially on `ℂ × ℂ`. -/
theorem rotS1Complex_zero (p : ℂ × ℂ) : rotS1Complex 0 p = p := by simp [rotS1Complex_apply]

/-- Group-action law for `rotS1Complex`: rotating by `φ₁ + φ₂` composes the rotations. -/
theorem rotS1Complex_add (φ₁ φ₂ : ℝ) (p : ℂ × ℂ) :
    rotS1Complex (φ₁ + φ₂) p = rotS1Complex φ₁ (rotS1Complex φ₂ p) := by
  simp only [rotS1Complex_apply, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

/-- $2\pi$-periodicity of `rotS1Complex`, confirming descent to
$S^1 = \mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem rotS1Complex_two_pi (p : ℂ × ℂ) : rotS1Complex (2 * Real.pi) p = p := by
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [exp_I_mul_ofReal, Real.cos_two_pi, Real.sin_two_pi]; simp
  rw [rotS1Complex_apply, hexp, one_mul, one_mul, Prod.mk.eta]

/-- Complex horizontal projection $w_x + i w_y$ of a spatial vector $w \in \mathbb{R}^3$. -/
def orbifoldXYComplex (w : Fin 3 → ℝ) : ℂ := ⟨w 0, w 1⟩

/-- Definitional expansion of `orbifoldXYComplex`. -/
theorem orbifoldXYComplex_def (w : Fin 3 → ℝ) : orbifoldXYComplex w = ⟨w 0, w 1⟩ := by rfl

/-- Real and imaginary parts of `orbifoldXYComplex`. -/
@[simp, grind =] theorem orbifoldXYComplex_re (w : Fin 3 → ℝ) : (orbifoldXYComplex w).re = w 0 := by
  rfl
@[simp, grind =] theorem orbifoldXYComplex_im (w : Fin 3 → ℝ) : (orbifoldXYComplex w).im = w 1 := by
  rfl

/-- Simultaneous spatial rotation by `Dynamics.rotMatZ φ` acts on horizontal complex coordinates via
`rotS1Complex φ` while preserving vertical coordinates. -/
theorem orbifoldXYComplex_rotMatZ (φ : ℝ) (a l : Fin 3 → ℝ) :
    (orbifoldXYComplex (Dynamics.rotMatZ φ *ᵥ a), orbifoldXYComplex (Dynamics.rotMatZ φ *ᵥ l)) =
        rotS1Complex φ (orbifoldXYComplex a, orbifoldXYComplex l) ∧
      (Dynamics.rotMatZ φ *ᵥ a) 2 = a 2 ∧ (Dynamics.rotMatZ φ *ᵥ l) 2 = l 2 := by
  have hxy : ∀ w : Fin 3 → ℝ, orbifoldXYComplex (Dynamics.rotMatZ φ *ᵥ w) =
      Complex.exp (Complex.I * φ) * orbifoldXYComplex w := fun w ↦ by
    rw [exp_I_mul_ofReal]
    refine Complex.ext ?_ ?_ <;>
      simp [orbifoldXYComplex_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  refine ⟨Prod.ext (hxy a) (hxy l), ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Quadratic $S^1$-invariant $\rho(a) = \mathrm{Re}(a \bar a) = a_{\mathrm{re}}^2 +
a_{\mathrm{im}}^2$. -/
def orbifoldRho (a : ℂ) : ℝ := (a * star a).re

/-- Definitional expansion and evaluation formula for `orbifoldRho`. -/
theorem orbifoldRho_def : orbifoldRho = fun a : ℂ ↦ (a * star a).re := by rfl
@[simp, grind =] theorem orbifoldRho_apply (a : ℂ) : orbifoldRho a = (a * star a).re := by rfl

/-- Sum-of-squares expansion $\rho(a) = a_{\mathrm{re}}^2 + a_{\mathrm{im}}^2$. -/
theorem orbifoldRho_eq_sq (a : ℂ) : orbifoldRho a = a.re ^ 2 + a.im ^ 2 := by
  simp [orbifoldRho_apply, sq]

/-- Non-negativity of `orbifoldRho`. -/
theorem orbifoldRho_nonneg (a : ℂ) : 0 ≤ orbifoldRho a := by rw [orbifoldRho_eq_sq]; positivity

/-- Quadratic $S^1$-invariant $T(l) = \mathrm{Re}(l \bar l) = l_{\mathrm{re}}^2 +
l_{\mathrm{im}}^2$. -/
def orbifoldT (l : ℂ) : ℝ := (l * star l).re

/-- Definitional expansion and evaluation formula for `orbifoldT`. -/
theorem orbifoldT_def : orbifoldT = fun l : ℂ ↦ (l * star l).re := by rfl
@[simp, grind =] theorem orbifoldT_apply (l : ℂ) : orbifoldT l = (l * star l).re := by rfl

/-- Sum-of-squares expansion $T(l) = l_{\mathrm{re}}^2 + l_{\mathrm{im}}^2$. -/
theorem orbifoldT_eq_sq (l : ℂ) : orbifoldT l = l.re ^ 2 + l.im ^ 2 := by
  simp [orbifoldT_apply, sq]

/-- Non-negativity of `orbifoldT`. -/
theorem orbifoldT_nonneg (l : ℂ) : 0 ≤ orbifoldT l := by rw [orbifoldT_eq_sq]; positivity

/-- Real bilinear $S^1$-invariant $u(a, l) = \mathrm{Re}(a \bar l)$. -/
def orbifoldU (a l : ℂ) : ℝ := (a * star l).re

/-- Definitional expansion and evaluation formula for `orbifoldU`. -/
theorem orbifoldU_def : orbifoldU = fun a l : ℂ ↦ (a * star l).re := by rfl
@[simp, grind =] theorem orbifoldU_apply (a l : ℂ) : orbifoldU a l = (a * star l).re := by rfl

/-- Coordinate expansion $u(a, l) = a_x l_x + a_y l_y$. -/
theorem orbifoldU_eq (a l : ℂ) : orbifoldU a l = a.re * l.re + a.im * l.im := by
  simp [orbifoldU_apply]

/-- Imaginary bilinear $S^1$-invariant $v(a, l) = \mathrm{Im}(a \bar l)$. -/
def orbifoldV (a l : ℂ) : ℝ := (a * star l).im

/-- Definitional expansion and evaluation formula for `orbifoldV`. -/
theorem orbifoldV_def : orbifoldV = fun a l : ℂ ↦ (a * star l).im := by rfl
@[simp, grind =] theorem orbifoldV_apply (a l : ℂ) : orbifoldV a l = (a * star l).im := by rfl

/-- Coordinate expansion $v(a, l) = a_y l_x - a_x l_y$. -/
theorem orbifoldV_eq (a l : ℂ) : orbifoldV a l = a.im * l.re - a.re * l.im := by
  simp [orbifoldV_apply]; ring

/-- Decomposition $a \bar l = u(a, l) + i v(a, l)$. -/
theorem orbifoldU_add_I_mul_orbifoldV (a l : ℂ) :
    (orbifoldU a l : ℂ) + Complex.I * (orbifoldV a l : ℂ) = a * star l := by
  refine Complex.ext ?_ ?_ <;> simp

/-- Hermitian product invariance $(e^{i\varphi} a)\overline{(e^{i\varphi} l)} = a \bar l$. -/
theorem rotS1Complex_mul_star (φ : ℝ) (p : ℂ × ℂ) :
    (rotS1Complex φ p).1 * star (rotS1Complex φ p).2 = p.1 * star p.2 := by
  simp only [rotS1Complex_apply, exp_I_mul_ofReal]
  refine Complex.ext ?_ ?_
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    linear_combination (p.1.re * p.2.re + p.1.im * p.2.im) * Real.cos_sq_add_sin_sq φ
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    linear_combination (p.1.im * p.2.re - p.1.re * p.2.im) * Real.cos_sq_add_sin_sq φ

/-- $S^1$-invariance of `orbifoldRho`, `orbifoldT`, `orbifoldU`, and `orbifoldV`. -/
theorem orbifoldRho_rotS1Complex (φ : ℝ) (p : ℂ × ℂ) :
    orbifoldRho (rotS1Complex φ p).1 = orbifoldRho p.1 := by
  simpa [orbifoldRho_apply] using congrArg Complex.re (rotS1Complex_mul_star φ (p.1, p.1))

theorem orbifoldT_rotS1Complex (φ : ℝ) (p : ℂ × ℂ) :
    orbifoldT (rotS1Complex φ p).2 = orbifoldT p.2 := by
  simpa [orbifoldT_apply] using congrArg Complex.re (rotS1Complex_mul_star φ (p.2, p.2))

theorem orbifoldU_rotS1Complex (φ : ℝ) (p : ℂ × ℂ) :
    orbifoldU (rotS1Complex φ p).1 (rotS1Complex φ p).2 = orbifoldU p.1 p.2 := by
  simpa [orbifoldU_apply] using congrArg Complex.re (rotS1Complex_mul_star φ p)

theorem orbifoldV_rotS1Complex (φ : ℝ) (p : ℂ × ℂ) :
    orbifoldV (rotS1Complex φ p).1 (rotS1Complex φ p).2 = orbifoldV p.1 p.2 := by
  simpa [orbifoldV_apply] using congrArg Complex.im (rotS1Complex_mul_star φ p)

/-- Fundamental quadratic syzygy $u(a, l)^2 + v(a, l)^2 = \rho(a) T(l)$. -/
theorem orbifoldU_sq_add_orbifoldV_sq (a l : ℂ) :
    orbifoldU a l ^ 2 + orbifoldV a l ^ 2 = orbifoldRho a * orbifoldT l := by
  rw [orbifoldU_eq, orbifoldV_eq, orbifoldRho_eq_sq, orbifoldT_eq_sq]; ring

/-- Cubic Casimir polynomial $C(T, z, v) = (L_3 - z l_z)^2 + v^2 - (1 - z^2) T$ on $\mathbb{R}^3$
with coordinates `x = ![T, z, v]`. -/
def orbifoldCasimir (L₃ lz : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (L₃ - x 1 * lz) ^ 2 + x 2 ^ 2 - (1 - x 1 ^ 2) * x 0

/-- Definitional expansion and evaluation formula for `orbifoldCasimir`. -/
theorem orbifoldCasimir_def (L₃ lz : ℝ) :
    orbifoldCasimir L₃ lz = fun x ↦ (L₃ - x 1 * lz) ^ 2 + x 2 ^ 2 - (1 - x 1 ^ 2) * x 0 := by rfl
@[simp, grind =] theorem orbifoldCasimir_apply (L₃ lz : ℝ) (x : Fin 3 → ℝ) :
    orbifoldCasimir L₃ lz x = (L₃ - x 1 * lz) ^ 2 + x 2 ^ 2 - (1 - x 1 ^ 2) * x 0 := by rfl

/-- Elimination of $u(a, l)$ and $\rho(a)$ via $z^2 + \rho(a) = 1$ and $z l_z + u(a, l) = L_3$
yields the cubic Casimir relation $C(T(l), z, v(a, l)) = 0$. -/
theorem orbifoldCasimir_invariants_eq_zero {a l : ℂ} {z lz L₃ : ℝ}
    (hz : z ^ 2 + orbifoldRho a = 1) (hL₃ : z * lz + orbifoldU a l = L₃) :
    orbifoldCasimir L₃ lz ![orbifoldT l, z, orbifoldV a l] = 0 := by
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hu : L₃ - z * lz = orbifoldU a l := by linarith
  have hrho : 1 - z ^ 2 = orbifoldRho a := by linarith
  rw [hu, hrho]
  linear_combination orbifoldU_sq_add_orbifoldV_sq a l

/-- Hilbert reduction map $(\mathbf{a}, \mathbf{l}) \mapsto (l_x^2 + l_y^2, a_z, a_y l_x - a_x l_y)$
from $\mathbb{R}^3 \times \mathbb{R}^3$ to reduced coordinates $(T, z, v) \in \mathbb{R}^3$. -/
def orbifoldCoordMap (a l : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![l 0 ^ 2 + l 1 ^ 2, a 2, a 1 * l 0 - a 0 * l 1]

/-- Definitional expansion and evaluation formula for `orbifoldCoordMap`. -/
theorem orbifoldCoordMap_def (a l : Fin 3 → ℝ) :
    orbifoldCoordMap a l = ![l 0 ^ 2 + l 1 ^ 2, a 2, a 1 * l 0 - a 0 * l 1] := by rfl
@[simp, grind =] theorem orbifoldCoordMap_apply (a l : Fin 3 → ℝ) :
    orbifoldCoordMap a l = ![l 0 ^ 2 + l 1 ^ 2, a 2, a 1 * l 0 - a 0 * l 1] := by rfl

private lemma fin3_vec_eq {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    (![a₀, a₁, a₂] : Fin 3 → ℝ) = ![b₀, b₁, b₂] := by
  subst h₀ h₁ h₂; rfl

/-- Expression of `orbifoldCoordMap` in terms of `orbifoldT` and `orbifoldV` on horizontal complex
projections. -/
theorem orbifoldCoordMap_eq_complexInvariants (a l : Fin 3 → ℝ) :
    orbifoldCoordMap a l =
      ![orbifoldT (orbifoldXYComplex l), a 2,
        orbifoldV (orbifoldXYComplex a) (orbifoldXYComplex l)] := by
  rw [orbifoldCoordMap_apply]
  refine fin3_vec_eq ?_ rfl ?_
  · simp [sq]
  · simp; ring

/-- Invariance of `orbifoldCoordMap` under simultaneous `Dynamics.rotMatZ φ` rotations. -/
theorem orbifoldCoordMap_rotMatZ (φ : ℝ) (a l : Fin 3 → ℝ) :
    orbifoldCoordMap (Dynamics.rotMatZ φ *ᵥ a) (Dynamics.rotMatZ φ *ᵥ l) =
      orbifoldCoordMap a l := by
  obtain ⟨hrot, ha2, _⟩ := orbifoldXYComplex_rotMatZ φ a l
  have h1 := congrArg Prod.fst hrot
  have h2 := congrArg Prod.snd hrot
  rw [orbifoldCoordMap_eq_complexInvariants, orbifoldCoordMap_eq_complexInvariants, ha2]
  dsimp only at h1 h2
  rw [h1, h2, orbifoldT_rotS1Complex φ (orbifoldXYComplex a, orbifoldXYComplex l),
    orbifoldV_rotS1Complex φ (orbifoldXYComplex a, orbifoldXYComplex l)]

/-- For any unit vector $\mathbf{a} \in S^2 \subset \mathbb{R}^3$ and momentum $\mathbf{l} \in
\mathbb{R}^3$, `orbifoldCoordMap a l` lies on the zero level of `orbifoldCasimir (a ⬝ᵥ l) (l 2)`. -/
theorem orbifoldCasimir_orbifoldCoordMap_eq_zero {a l : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    orbifoldCasimir (a ⬝ᵥ l) (l 2) (orbifoldCoordMap a l) = 0 := by
  rw [orbifoldCoordMap_eq_complexInvariants]
  refine orbifoldCasimir_invariants_eq_zero ?_ ?_
  · rw [orbifoldRho_eq_sq]
    simpa [dotProduct, Fin.sum_univ_three, sq, add_comm, add_left_comm] using ha
  · rw [orbifoldU_eq]
    simp [dotProduct, Fin.sum_univ_three]; ring

/-- Surjectivity of the Hilbert reduction onto $\{C(T, z, v) = 0\} \cap \{T \ge 0, z \in [-1, 1]\}$:
every point on the zero level with $T \ge 0$ and $z \in [-1, 1]$ is realized by some
$(\mathbf{a}, \mathbf{l}) \in \mathbb{R}^3 \times \mathbb{R}^3$ with $\mathbf{a} \cdot \mathbf{a} =
1$, $\mathbf{a} \cdot \mathbf{l} = L_3$, and $l_z = l_z$. -/
theorem exists_spherePoint_of_orbifoldCasimir_eq_zero {L₃ lz T z v : ℝ}
    (hT : 0 ≤ T) (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hC : orbifoldCasimir L₃ lz ![T, z, v] = 0) :
    ∃ a l : Fin 3 → ℝ,
      a ⬝ᵥ a = 1 ∧ a ⬝ᵥ l = L₃ ∧ l 2 = lz ∧ orbifoldCoordMap a l = ![T, z, v] := by
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hC
  rcases hz with ⟨hz_lo, hz_hi⟩
  have h1z2 : 0 ≤ 1 - z ^ 2 := by nlinarith
  by_cases hpole : 1 - z ^ 2 = 0
  · have hz2 : z ^ 2 = 1 := by linarith
    have h0T : (1 - z ^ 2) * T = 0 := by rw [hpole, zero_mul]
    have hsum0 : (L₃ - z * lz) ^ 2 + v ^ 2 = 0 := by linarith
    have hv0 : v = 0 := by nlinarith [sq_nonneg (L₃ - z * lz), sq_nonneg v]
    have hL₃ : z * lz = L₃ := by nlinarith [sq_nonneg (L₃ - z * lz), sq_nonneg v]
    refine ⟨![0, 0, z], ![Real.sqrt T, 0, lz], ?_, ?_, rfl, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; linear_combination hz2
    · simp [dotProduct, Fin.sum_univ_three, hL₃]
    · rw [orbifoldCoordMap_apply]
      refine fin3_vec_eq ?_ rfl ?_
      · simp [Real.sq_sqrt hT]
      · simp [hv0]
  · have hpos : 0 < 1 - z ^ 2 := lt_of_le_of_ne h1z2 (Ne.symm hpole)
    let r := Real.sqrt (1 - z ^ 2)
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr_sq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z2
    refine ⟨![r, 0, z], ![(L₃ - z * lz) / r, -v / r, lz], ?_, ?_, rfl, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination hr_sq
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr_ne]; ring
    · rw [orbifoldCoordMap_apply]
      refine fin3_vec_eq ?_ rfl ?_
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hr_ne]; rw [hr_sq]; linarith
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hr_ne]; ring

/-- Necessary and sufficient characterization of the image of the constrained $T^* S^2$ slice
$\{\mathbf{a} \cdot \mathbf{a} = 1, \mathbf{a} \cdot \mathbf{l} = L_3, l_2 = l_z\}$ under
`orbifoldCoordMap`. -/
theorem exists_spherePoint_iff_orbifoldCasimir_eq_zero (L₃ lz T z v : ℝ) :
    (∃ a l : Fin 3 → ℝ,
        a ⬝ᵥ a = 1 ∧ a ⬝ᵥ l = L₃ ∧ l 2 = lz ∧ orbifoldCoordMap a l = ![T, z, v]) ↔
      0 ≤ T ∧ z ∈ Set.Icc (-1 : ℝ) 1 ∧ orbifoldCasimir L₃ lz ![T, z, v] = 0 := by
  refine ⟨?_, fun ⟨hT, hz, hC⟩ ↦ exists_spherePoint_of_orbifoldCasimir_eq_zero hT hz hC⟩
  rintro ⟨a, l, ha, hL₃, hlz, hmap⟩
  have h0 := congrFun hmap 0
  have h1 := congrFun hmap 1
  simp only [orbifoldCoordMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hT : 0 ≤ T := by rw [← h0]; positivity
  have hz_sq : z ^ 2 ≤ 1 := by
    have ha' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using ha
    rw [← h1]; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  refine ⟨hT, abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hz_sq), ?_⟩
  rw [← hmap, ← hL₃, ← hlz]
  exact orbifoldCasimir_orbifoldCoordMap_eq_zero ha

end InvariantsAndCasimir

open PaperLib

/-! ### 2. Cross-product Poisson structure and reduced Hamiltonian dynamics on $\mathbb{R}^3$ -/

section PoissonAndDynamics

/-- Reduced Hamiltonian $H(T, z, v) = \frac{1}{2} T + U(z)$ on $\mathbb{R}^3$. -/
noncomputable def orbifoldHam (U : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * x 0 + U (x 1)

/-- Definitional expansion and evaluation formula for `orbifoldHam`. -/
theorem orbifoldHam_def (U : ℝ → ℝ) : orbifoldHam U = fun x ↦ (1 / 2 : ℝ) * x 0 + U (x 1) := by rfl
@[simp, grind =] theorem orbifoldHam_apply (U : ℝ → ℝ) (x : Fin 3 → ℝ) :
    orbifoldHam U x = (1 / 2 : ℝ) * x 0 + U (x 1) := by rfl

/-- Smoothness (`ContDiff ℝ n` for all `n`) of the polynomial `orbifoldCasimir L₃ lz`. -/
theorem contDiff_orbifoldCasimir (L₃ lz : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (orbifoldCasimir L₃ lz) := by
  rw [orbifoldCasimir_def]
  have hc : ∀ i : Fin 3, ContDiff ℝ n (fun x : Fin 3 → ℝ ↦ x i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
  exact (((contDiff_const.sub ((hc 1).mul contDiff_const)).pow 2).add ((hc 2).pow 2)).sub
    ((contDiff_const.sub ((hc 1).pow 2)).mul (hc 0))

/-- Explicit coordinate gradient of `orbifoldCasimir L₃ lz`:
$\nabla C(T, z, v) = (-(1 - z^2),\, 2(z T - l_z (L_3 - z l_z)),\, 2 v)$. -/
theorem grad_orbifoldCasimir (L₃ lz : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.grad (orbifoldCasimir L₃ lz) x =
      ![-(1 - x 1 ^ 2), 2 * (x 1 * x 0 - lz * (L₃ - x 1 * lz)), 2 * x 2] := by
  let hp : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
  have h1 := ((hasFDerivAt_const L₃ x).sub ((hp 1).mul_const lz)).pow 2
  have h2 := (hp 2).pow 2
  have h3 := ((hasFDerivAt_const (1 : ℝ) x).sub ((hp 1).pow 2)).mul (hp 0)
  have hf : HasFDerivAt (orbifoldCasimir L₃ lz) _ x := (h1.add h2).sub h3
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hf.fderiv]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons];
    ring

/-- Global differentiability of `Dynamics.grad (orbifoldCasimir L₃ lz)`. -/
theorem differentiable_grad_orbifoldCasimir (L₃ lz : ℝ) :
    Differentiable ℝ (Dynamics.grad (orbifoldCasimir L₃ lz)) :=
  fun x ↦ differentiableAt_pi.mpr fun i ↦
    Dynamics.differentiable_partialDeriv (contDiff_orbifoldCasimir L₃ lz (n := 2)) i x

/-- The curl of `Dynamics.grad (orbifoldCasimir L₃ lz)` vanishes identically on $\mathbb{R}^3$. -/
theorem curl3D_grad_orbifoldCasimir (L₃ lz : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.curl3D (Dynamics.grad (orbifoldCasimir L₃ lz)) x = 0 :=
  Dynamics.curl3D_grad_eq_zero ((contDiff_orbifoldCasimir L₃ lz (n := 2)).contDiffAt (x := x))

/-- `Dynamics.grad (orbifoldCasimir L₃ lz)` satisfies the Frobenius zero-helicity condition. -/
theorem satisfiesFrobeniusHelicity_grad_orbifoldCasimir (L₃ lz : ℝ) :
    Dynamics.SatisfiesFrobeniusHelicity (Dynamics.grad (orbifoldCasimir L₃ lz)) := fun x ↦ by
  rw [Dynamics.helicityDensity_apply, curl3D_grad_orbifoldCasimir, dotProduct_zero]

/-- The cross-product operator field $J_C(x) = \widehat{\nabla C(x)}$ is a genuine Poisson operator
field via `Dynamics.isPoissonOperatorField_crossProductOperatorField_iff_helicity`. -/
theorem isPoissonOperatorField_orbifold (L₃ lz : ℝ) :
    Dynamics.IsPoissonOperatorField
      (Dynamics.crossProductOperatorField (Dynamics.grad (orbifoldCasimir L₃ lz))) :=
  (Dynamics.isPoissonOperatorField_crossProductOperatorField_iff_helicity
    (differentiable_grad_orbifoldCasimir L₃ lz)).mpr
    (satisfiesFrobeniusHelicity_grad_orbifoldCasimir L₃ lz)

/-- `orbifoldCasimir L₃ lz` Poisson-commutes on the left and right with every observable. -/
@[simp] theorem crossBracket_orbifoldCasimir_left (L₃ lz : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    Dynamics.crossBracket (Dynamics.grad (orbifoldCasimir L₃ lz)) (orbifoldCasimir L₃ lz) f x =
      0 := by
  rw [Dynamics.crossBracket_apply, dot_self_cross]

@[simp] theorem crossBracket_orbifoldCasimir_right (L₃ lz : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    Dynamics.crossBracket (Dynamics.grad (orbifoldCasimir L₃ lz)) f (orbifoldCasimir L₃ lz) x =
      0 := by
  rw [Dynamics.crossBracket_swap, crossBracket_orbifoldCasimir_left, neg_zero]

/-- `orbifoldCasimir L₃ lz` is a Casimir invariant of the orbifold cross-product Poisson
operator. -/
theorem isCasimirInvariant_orbifoldCasimir (L₃ lz : ℝ) :
    Dynamics.IsCasimirInvariant
      (Dynamics.crossProductOperatorField (Dynamics.grad (orbifoldCasimir L₃ lz)))
      (orbifoldCasimir L₃ lz) :=
  (Dynamics.isSkewSymmetricOperatorField_crossProductOperatorField
    _).isCasimirInvariant_of_grad_isKernelField
    (Dynamics.isKernelField_crossProductOperatorField_self _)

/-- Coordinate gradient of the reduced Hamiltonian `orbifoldHam U`. -/
theorem grad_orbifoldHam {U : ℝ → ℝ} {x : Fin 3 → ℝ} (hU : DifferentiableAt ℝ U (x 1)) :
    Dynamics.grad (orbifoldHam U) x = ![1 / 2, deriv U (x 1), 0] := by
  have h0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
    (x := x)).const_mul (1 / 2 : ℝ)
  have h1 := hU.hasDerivAt.comp_hasFDerivAt x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := x))
  have hf : HasFDerivAt (orbifoldHam U) _ x := h0.add h1
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hf.fderiv]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- Explicit reduced Hamiltonian vector field $\nabla C(x) \times \nabla H(x)$ on $\mathbb{R}^3$:
$(T', z', v') = (-2 v U'(z),\, v,\, -(1 - z^2) U'(z) - z T + l_z (L_3 - z l_z))$. -/
theorem crossHamiltonianVec_orbifoldHam (L₃ lz : ℝ) {U : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hU : DifferentiableAt ℝ U (x 1)) :
    Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir L₃ lz)) (orbifoldHam U) x =
      ![-2 * x 2 * deriv U (x 1), x 2,
        -(1 - x 1 ^ 2) * deriv U (x 1) - x 1 * x 0 + lz * (L₃ - x 1 * lz)] := by
  rw [Dynamics.crossHamiltonianVec_apply, grad_orbifoldCasimir, grad_orbifoldHam hU]
  ext i; fin_cases i <;>
    simp [Dynamics.crossProduct_apply_zero, Dynamics.crossProduct_apply_one,
      Dynamics.crossProduct_apply_two] <;> ring

/-- Liouville volume-preservation (`divergence = 0`) of the reduced orbifold Hamiltonian vector
field wherever `U` is $C^2$. -/
theorem divergence_crossHamiltonianVec_orbifoldHam (L₃ lz : ℝ) {U : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U (x 1)) :
    Dynamics.divergence
        (Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir L₃ lz)) (orbifoldHam U)) x =
      0 := by
  have hH : ContDiffAt ℝ 2 (orbifoldHam U) x := by
    rw [orbifoldHam_def]
    exact (contDiffAt_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt)).add
      (hU.comp x (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).contDiffAt)
  exact Dynamics.divergence_crossProduct_grad_eq_zero
    ((contDiff_orbifoldCasimir L₃ lz (n := 2)).contDiffAt (x := x)) hH

/-- Along any Euler–Poisson trajectory $\mathbf{a}' = -\mathbf{a} \times \mathbf{l}$,
$\mathbf{l}' = -U'(a_z)\,(\mathbf{a} \times \mathbf{e}_z)$ on $T^* S^2$ with
$\mathbf{a} \cdot \mathbf{a} = 1$, $\mathbf{a} \cdot \mathbf{l} = L_3$, and $l_z = l_z$, the time
derivative of `orbifoldCoordMap (a τ) (l τ) = ![l_x^2 + l_y^2, a_z, a_y l_x - a_x l_y]` equals
`Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir L₃ lz)) (orbifoldHam U)`. -/
theorem hasDerivAt_orbifoldCoordMap_of_eulerPoisson {U : ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {L₃ lz τ : ℝ} (ha_norm : a τ ⬝ᵥ a τ = 1) (ha_dot : a τ ⬝ᵥ l τ = L₃) (hlz : l τ 2 = lz)
    (hU : DifferentiableAt ℝ U (a τ 2))
    (ha' : HasDerivAt a (-(a τ ⨯₃ l τ)) τ)
    (hl' : HasDerivAt l (-(deriv U (a τ 2) • (a τ ⨯₃ ![0, 0, 1]))) τ) :
    HasDerivAt (fun s ↦ orbifoldCoordMap (a s) (l s))
      (Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir L₃ lz)) (orbifoldHam U)
        (orbifoldCoordMap (a τ) (l τ))) τ := by
  have ha_i := hasDerivAt_pi.mp ha'
  have hl_i := hasDerivAt_pi.mp hl'
  have hU_at : DifferentiableAt ℝ U (orbifoldCoordMap (a τ) (l τ) 1) := by
    simpa [orbifoldCoordMap_apply] using hU
  rw [crossHamiltonianVec_orbifoldHam L₃ lz hU_at]
  have ha_sq : a τ 0 ^ 2 + a τ 1 ^ 2 + a τ 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha_norm
  have hal_dot : a τ 0 * l τ 0 + a τ 1 * l τ 1 + a τ 2 * lz = L₃ := by
    rw [← hlz]; simpa [dotProduct, Fin.sum_univ_three] using ha_dot
  have hfn : (fun s ↦ orbifoldCoordMap (a s) (l s)) =
      fun s ↦ ![l s 0 ^ 2 + l s 1 ^ 2, a s 2, a s 1 * l s 0 - a s 0 * l s 1] :=
    funext fun s ↦ orbifoldCoordMap_apply (a s) (l s)
  rw [hfn, hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, orbifoldCoordMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩
  · refine (((hl_i 0).pow 2).add ((hl_i 1).pow 2)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Dynamics.crossProduct_apply_zero,
      Dynamics.crossProduct_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · refine (ha_i 2).congr_deriv ?_
    simp only [Pi.neg_apply, Dynamics.crossProduct_apply_two]
    ring
  · refine (((ha_i 1).mul (hl_i 0)).sub ((ha_i 0).mul (hl_i 1))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Dynamics.crossProduct_apply_zero,
      Dynamics.crossProduct_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hlz]
    linear_combination -(deriv U (a τ 2)) * ha_sq + lz * hal_dot

/-- Compatibility of `orbifoldHam` with `lagrangeTopRoundHam` from Section 3 (`I₁ = 1`): on the
zero level of `orbifoldCasimir L₃ lz` with $z = \cos\theta$ and $v = -\sin\theta \cdot p_\theta$,
adding $\frac{1}{2} l_z^2$ recovers `lagrangeTopRoundHam`. -/
theorem orbifoldHam_add_sq_eq_lagrangeTopRoundHam {U : ℝ → ℝ} {L₃ lz T θ p₁ : ℝ}
    (hsin : Real.sin θ ≠ 0)
    (hC : orbifoldCasimir L₃ lz ![T, Real.cos θ, -Real.sin θ * p₁] = 0) :
    orbifoldHam U ![T, Real.cos θ, -Real.sin θ * p₁] + (1 / 2 : ℝ) * lz ^ 2 =
      lagrangeTopRoundHam 1 U θ ![lz, p₁, L₃] := by
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hC
  have hs2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hs2] at hC
  have hT_eq : T = ((L₃ - Real.cos θ * lz) ^ 2 + (-Real.sin θ * p₁) ^ 2) / Real.sin θ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hsin)]; linarith
  simp only [orbifoldHam_apply, lagrangeTopRoundHam_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hT_eq]
  field_simp [hsin]; linear_combination lz ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Every regular Euler-angle Lagrange-top trajectory `IsLagrangeTopHamSolOn` with $I_1 \equiv 1$
projects onto an integral curve of `Dynamics.crossHamiltonianVec` on the Casimir zero-level. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_orbifoldCoords {I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsLagrangeTopHamSolOn (fun _ ↦ 1) I₃ U q p s) {t : ℝ} (ht : t ∈ s) :
    let γ : ℝ → Fin 3 → ℝ := fun τ ↦
      ![p τ 1 ^ 2 + (p τ 2 - p τ 0 * Real.cos (q τ 1)) ^ 2 / Real.sin (q τ 1) ^ 2,
        Real.cos (q τ 1), -Real.sin (q τ 1) * p τ 1]
    orbifoldCasimir (p t 2) (p t 0) (γ t) = 0 ∧
      HasDerivAt γ
        (Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir (p t 2) (p t 0)))
          (orbifoldHam (U t)) (γ t)) t := by
  intro γ
  obtain ⟨_, hreg, hUd, _⟩ := isLagrangeTopHamSolOn_iff_coords.mp h
  obtain ⟨_, _, hsin⟩ := hreg t ht
  have hU_t : DifferentiableAt ℝ (U t) (Real.cos (q t 1)) := hUd t ht
  have hs2 : Real.sin (q t 1) ^ 2 = 1 - Real.cos (q t 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (q t 1)]
  have hcas : orbifoldCasimir (p t 2) (p t 0) (γ t) = 0 := by
    simp only [γ, orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← hs2]
    field_simp [hsin]; ring
  refine ⟨hcas, ?_⟩
  have hU_γ : DifferentiableAt ℝ (U t) (γ t 1) := by simpa [γ] using hU_t
  rw [crossHamiltonianVec_orbifoldHam (p t 2) (p t 0) hU_γ]
  have hθ' : HasDerivAt (fun τ ↦ q τ 1) (p t 1) t := by simpa using h.hasDerivAt_theta ht
  have hp0' := h.hasDerivAt_pPhi_zero ht
  have hp2' := h.hasDerivAt_pPsi_zero ht
  have hp1' : HasDerivAt (fun τ ↦ p τ 1)
      (-((p t 0 * p t 2 * (1 + Real.cos (q t 1) ^ 2) -
            (p t 0 ^ 2 + p t 2 ^ 2) * Real.cos (q t 1)) / (1 * Real.sin (q t 1) ^ 3) -
          deriv (U t) (Real.cos (q t 1)) * Real.sin (q t 1))) t := by
    have heff := (hasDerivAt_lagrangeTopEffPot (I₃ := I₃ t) one_ne_zero (p t 0) (p t 2) hsin
      hU_t).deriv
    simpa only [heff] using h.hasDerivAt_pTheta ht
  have hcos' := hθ'.cos
  have hsin' := hθ'.sin
  have hnum' : HasDerivAt (fun τ ↦ (p τ 2 - p τ 0 * Real.cos (q τ 1)) ^ 2) _ t :=
    (hp2'.fun_sub (hp0'.fun_mul hcos')).pow 2
  have hden' : HasDerivAt (fun τ ↦ Real.sin (q τ 1) ^ 2) _ t := hsin'.pow 2
  have hT' : HasDerivAt
      (fun τ ↦ p τ 1 ^ 2 + (p τ 2 - p τ 0 * Real.cos (q τ 1)) ^ 2 / Real.sin (q τ 1) ^ 2) _ t :=
    (hp1'.pow 2).fun_add (hnum'.div hden' (pow_ne_zero 2 hsin))
  have hv' : HasDerivAt (fun τ ↦ -Real.sin (q τ 1) * p τ 1) _ t := hsin'.fun_neg.fun_mul hp1'
  rw [hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  refine ⟨?_, ?_, ?_, fun i ↦ Fin.elim0 i⟩
  · refine hT'.congr_deriv ?_
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hsin]
    rw [show Real.sin (q t 1) ^ 4 = (Real.sin (q t 1) ^ 2) ^ 2 by ring,
      show Real.sin (q t 1) ^ 5 = Real.sin (q t 1) * (Real.sin (q t 1) ^ 2) ^ 2 by ring, hs2]; ring
  · exact hcos'.congr_deriv (by simp [γ])
  · refine hv'.congr_deriv ?_
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hsin]
    rw [show Real.sin (q t 1) ^ 4 = (Real.sin (q t 1) ^ 2) ^ 2 by ring, hs2]; ring

end PoissonAndDynamics

/-! ### 3. Smoothness vs. conical orbifold singularity and translation to the poles -/

section SingularityAndTranslation

/-- The reduced phase space $\{C(T, z, v) = 0\} \cap \{T \ge 0, z \in [-1, 1]\}$ is non-compact for
every choice of $(L_3, l_z) \in \mathbb{R}^2$. -/
theorem not_isCompact_orbifoldReducedSurface (L₃ lz : ℝ) :
    ¬ IsCompact {x : Fin 3 → ℝ |
        orbifoldCasimir L₃ lz x = 0 ∧ 0 ≤ x 0 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let v : ℝ := max R 0 + 1
  let x : Fin 3 → ℝ := ![L₃ ^ 2 + v ^ 2, 0, v]
  have hxC : orbifoldCasimir L₃ lz x = 0 := by
    rw [orbifoldCasimir_apply]
    change (L₃ - 0 * lz) ^ 2 + v ^ 2 - (1 - 0 ^ 2) * (L₃ ^ 2 + v ^ 2) = 0
    ring
  have hx0 : 0 ≤ x 0 := by
    change 0 ≤ L₃ ^ 2 + v ^ 2
    positivity
  have hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    simp only [Set.mem_Icc]
    norm_num
  have hx_mem : x ∈ {y : Fin 3 → ℝ |
      orbifoldCasimir L₃ lz y = 0 ∧ 0 ≤ y 0 ∧ y 1 ∈ Set.Icc (-1 : ℝ) 1} :=
    ⟨hxC, hx0, hx1⟩
  have hdist : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_mem
  have hv_le : |v| ≤ ‖x‖ := by simpa [x, Real.norm_eq_abs] using norm_le_pi_norm x 2
  have hv_pos : 0 < v := by positivity
  linarith [abs_of_pos hv_pos, le_max_left R 0]

/-- Singular-locus theorem on the zero level of `orbifoldCasimir L₃ lz`: $\nabla C(T, z, v) = 0$
holds iff $T = 0$, $v = 0$, and either $(z = 1 \land L_3 = l_z)$ or $(z = -1 \land L_3 = -l_z)$. -/
theorem grad_orbifoldCasimir_eq_zero_iff {L₃ lz T z v : ℝ}
    (hC : orbifoldCasimir L₃ lz ![T, z, v] = 0) :
    Dynamics.grad (orbifoldCasimir L₃ lz) ![T, z, v] = 0 ↔
      T = 0 ∧ v = 0 ∧ ((z = 1 ∧ L₃ = lz) ∨ (z = -1 ∧ L₃ = -lz)) := by
  rw [grad_orbifoldCasimir]
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hC ⊢
  constructor
  · intro hg
    have hg0 : -(1 - z ^ 2) = 0 := by simpa using congrFun hg 0
    have hg1 : 2 * (z * T - lz * (L₃ - z * lz)) = 0 := by simpa using congrFun hg 1
    have hg2 : 2 * v = 0 := by simpa using congrFun hg 2
    have hv : v = 0 := by linarith
    have hz2 : z ^ 2 = 1 := by linarith
    have h0T : (1 - z ^ 2) * T = 0 := by rw [show 1 - z ^ 2 = 0 by linarith, zero_mul]
    have hL₃z : L₃ - z * lz = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hzT : z * T = 0 := by rw [hL₃z, mul_zero, sub_zero] at hg1; linarith
    rcases sq_eq_one_iff.mp hz2 with rfl | rfl
    · exact ⟨by linarith, hv, Or.inl ⟨rfl, by linarith⟩⟩
    · exact ⟨by linarith, hv, Or.inr ⟨rfl, by linarith⟩⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext i; fin_cases i <;> simp)

/-- When $L_3 \neq \pm l_z$, the Casimir zero-level $\{C(x) = 0\}$ has no singular points. -/
theorem grad_orbifoldCasimir_ne_zero_of_ne {L₃ lz : ℝ} (hpos : L₃ ≠ lz) (hneg : L₃ ≠ -lz)
    {x : Fin 3 → ℝ} (hC : orbifoldCasimir L₃ lz x = 0) :
    Dynamics.grad (orbifoldCasimir L₃ lz) x ≠ 0 := by
  intro hg
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx] at hC hg
  rcases (grad_orbifoldCasimir_eq_zero_iff hC).mp hg with ⟨_, _, ⟨_, h1⟩ | ⟨_, h2⟩⟩
  · exact hpos h1
  · exact hneg h2

/-- When $L_3 = -l_z$ ($p_+ = 0$) and $l_z \neq 0$, $(0, -1, 0)$ is the unique singular point on
the zero level of `orbifoldCasimir (-lz) lz`. -/
theorem grad_orbifoldCasimir_eq_zero_unique_neg_pole {lz : ℝ} (hlz : lz ≠ 0) {x : Fin 3 → ℝ}
    (hC : orbifoldCasimir (-lz) lz x = 0) :
    Dynamics.grad (orbifoldCasimir (-lz) lz) x = 0 ↔ x = ![0, -1, 0] := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  rw [hx] at hC
  rw [grad_orbifoldCasimir_eq_zero_iff hC]
  refine ⟨?_, fun heq ↦ by rw [heq]; exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  rintro ⟨hx0, hx2, ⟨_, heq⟩ | ⟨hx1, _⟩⟩
  · exfalso; exact hlz (by linarith)
  · rw [hx, hx0, hx1, hx2]

/-- When $L_3 = l_z$ ($p_- = 0$) and $l_z \neq 0$, $(0, 1, 0)$ is the unique singular point on the
zero level of `orbifoldCasimir lz lz`. -/
theorem grad_orbifoldCasimir_eq_zero_unique_pos_pole {lz : ℝ} (hlz : lz ≠ 0) {x : Fin 3 → ℝ}
    (hC : orbifoldCasimir lz lz x = 0) :
    Dynamics.grad (orbifoldCasimir lz lz) x = 0 ↔ x = ![0, 1, 0] := by
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  rw [hx] at hC
  rw [grad_orbifoldCasimir_eq_zero_iff hC]
  refine ⟨?_, fun heq ↦ by rw [heq]; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨hx0, hx2, ⟨hx1, _⟩ | ⟨_, heq⟩⟩
  · rw [hx, hx0, hx1, hx2]
  · exfalso; exact hlz (by linarith)

/-- Equivalence between existence of an orbifold singular point on $\{C(x) = 0\}$ and boundedness of
`lagrangeSingTerm lz L₃` from Section 3 at $\theta = 0$ or $\theta = \pi$. -/
theorem exists_singular_orbifoldCasimir_iff_lagrangeSingTerm_bounded (L₃ lz : ℝ) :
    (∃ x : Fin 3 → ℝ, orbifoldCasimir L₃ lz x = 0 ∧
        Dynamics.grad (orbifoldCasimir L₃ lz) x = 0) ↔
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] 0) (fun θ ↦ |lagrangeSingTerm lz L₃ θ|) ∨
        Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] Real.pi) (fun θ ↦ |lagrangeSingTerm lz L₃ θ|) := by
  rw [isBoundedUnder_lagrangeSingTerm_zero_iff, isBoundedUnder_lagrangeSingTerm_pi_iff]
  constructor
  · rintro ⟨x, hC, hg⟩
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx] at hC hg
    rcases (grad_orbifoldCasimir_eq_zero_iff hC).mp hg with ⟨_, _, ⟨_, h1⟩ | ⟨_, h2⟩⟩
    · exact Or.inl h1.symm
    · exact Or.inr (by linarith)
  · rintro (rfl | hpi)
    · refine ⟨![0, 1, 0], by simp [orbifoldCasimir_apply], ?_⟩
      rw [grad_orbifoldCasimir]; ext i; fin_cases i <;> simp
    · have hL₃ : L₃ = -lz := by linarith
      subst hL₃
      refine ⟨![0, -1, 0], by simp [orbifoldCasimir_apply], ?_⟩
      rw [grad_orbifoldCasimir]; ext i; fin_cases i <;> simp

/-- Translation to the south-pole singular point $(L_3 = -l_z,\; z = -1 + \Delta z)$ transforms
`orbifoldCasimir` into $l_z^2 \Delta z^2 - 2 T \Delta z + v^2 + T \Delta z^2$. -/
theorem orbifoldCasimir_neg_pole_shift (lz T Δz v : ℝ) :
    orbifoldCasimir (-lz) lz ![T, -1 + Δz, v] =
      lz ^ 2 * Δz ^ 2 - 2 * T * Δz + v ^ 2 + T * Δz ^ 2 := by
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Translation to the north-pole singular point $(L_3 = l_z,\; z = 1 - \Delta z)$ transforms
`orbifoldCasimir` into $l_z^2 \Delta z^2 - 2 T \Delta z + v^2 + T \Delta z^2$. -/
theorem orbifoldCasimir_pos_pole_shift (lz T Δz v : ℝ) :
    orbifoldCasimir lz lz ![T, 1 - Δz, v] =
      lz ^ 2 * Δz ^ 2 - 2 * T * Δz + v ^ 2 + T * Δz ^ 2 := by
  simp only [orbifoldCasimir_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Both singular points $z = -1 + \Delta z$ ($L_3 = -l_z$) and $z = 1 - \Delta z$ ($L_3 = l_z$)
produce the identical translated Casimir polynomial. -/
theorem orbifoldCasimir_neg_pole_shift_eq_pos_pole_shift (lz T Δz v : ℝ) :
    orbifoldCasimir (-lz) lz ![T, -1 + Δz, v] = orbifoldCasimir lz lz ![T, 1 - Δz, v] := by
  rw [orbifoldCasimir_neg_pole_shift, orbifoldCasimir_pos_pole_shift]

end SingularityAndTranslation

/-! ### 4. Area-preserving affine transformation to conical normal form -/

section ConicalNormalForm

/-- Positive Hessian semi-eigenvalue $\lambda_+ = (l_z^2 + \sqrt{4 + l_z^4}) / 2$. -/
noncomputable def orbifoldLambdaPlus (lz : ℝ) : ℝ := (lz ^ 2 + Real.sqrt (4 + lz ^ 4)) / 2

/-- Definitional expansion and evaluation formula for `orbifoldLambdaPlus`. -/
theorem orbifoldLambdaPlus_def :
    orbifoldLambdaPlus = fun lz ↦ (lz ^ 2 + Real.sqrt (4 + lz ^ 4)) / 2 := by rfl
@[simp, grind =] theorem orbifoldLambdaPlus_apply (lz : ℝ) :
    orbifoldLambdaPlus lz = (lz ^ 2 + Real.sqrt (4 + lz ^ 4)) / 2 := by rfl

/-- Negative Hessian semi-eigenvalue $\lambda_- = (l_z^2 - \sqrt{4 + l_z^4}) / 2$. -/
noncomputable def orbifoldLambdaMinus (lz : ℝ) : ℝ := (lz ^ 2 - Real.sqrt (4 + lz ^ 4)) / 2

/-- Definitional expansion and evaluation formula for `orbifoldLambdaMinus`. -/
theorem orbifoldLambdaMinus_def :
    orbifoldLambdaMinus = fun lz ↦ (lz ^ 2 - Real.sqrt (4 + lz ^ 4)) / 2 := by rfl
@[simp, grind =] theorem orbifoldLambdaMinus_apply (lz : ℝ) :
    orbifoldLambdaMinus lz = (lz ^ 2 - Real.sqrt (4 + lz ^ 4)) / 2 := by rfl

/-- Normalization scale $\sigma(l_z) = (4 + l_z^4)^{1/4} > 0$. -/
noncomputable def orbifoldScaleSigma (lz : ℝ) : ℝ := (4 + lz ^ 4) ^ (1 / 4 : ℝ)

/-- Definitional expansion and evaluation formula for `orbifoldScaleSigma`. -/
theorem orbifoldScaleSigma_def :
    orbifoldScaleSigma = fun lz ↦ (4 + lz ^ 4) ^ (1 / 4 : ℝ) := by rfl
@[simp, grind =] theorem orbifoldScaleSigma_apply (lz : ℝ) :
    orbifoldScaleSigma lz = (4 + lz ^ 4) ^ (1 / 4 : ℝ) := by rfl

private lemma lt_sqrt_four_add_pow_four (lz : ℝ) : lz ^ 2 < Real.sqrt (4 + lz ^ 4) := by
  calc lz ^ 2 = Real.sqrt ((lz ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg lz)).symm
    _ < Real.sqrt (4 + lz ^ 4) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Sign, trace, spectral-gap, and determinant identities for $\lambda_\pm(l_z)$. -/
theorem orbifoldLambdaPlus_pos (lz : ℝ) : 0 < orbifoldLambdaPlus lz := by
  rw [orbifoldLambdaPlus_apply]; linarith [lt_sqrt_four_add_pow_four lz, sq_nonneg lz]

theorem orbifoldLambdaMinus_neg (lz : ℝ) : orbifoldLambdaMinus lz < 0 := by
  rw [orbifoldLambdaMinus_apply]; linarith [lt_sqrt_four_add_pow_four lz]

theorem orbifoldLambdaPlus_add_orbifoldLambdaMinus (lz : ℝ) :
    orbifoldLambdaPlus lz + orbifoldLambdaMinus lz = lz ^ 2 := by
  rw [orbifoldLambdaPlus_apply, orbifoldLambdaMinus_apply]; ring

theorem orbifoldLambdaPlus_sub_orbifoldLambdaMinus (lz : ℝ) :
    orbifoldLambdaPlus lz - orbifoldLambdaMinus lz = Real.sqrt (4 + lz ^ 4) := by
  rw [orbifoldLambdaPlus_apply, orbifoldLambdaMinus_apply]; ring

theorem orbifoldLambdaPlus_mul_orbifoldLambdaMinus (lz : ℝ) :
    orbifoldLambdaPlus lz * orbifoldLambdaMinus lz = -1 := by
  rw [orbifoldLambdaPlus_apply, orbifoldLambdaMinus_apply]
  have hsq : Real.sqrt (4 + lz ^ 4) ^ 2 = 4 + lz ^ 4 := Real.sq_sqrt (by positivity)
  linear_combination -(1 / 4 : ℝ) * hsq

/-- Positivity and fractional-power identities for `orbifoldScaleSigma`. -/
theorem orbifoldScaleSigma_pos (lz : ℝ) : 0 < orbifoldScaleSigma lz := by
  rw [orbifoldScaleSigma_apply]; exact Real.rpow_pos_of_pos (by positivity) (1 / 4 : ℝ)

theorem orbifoldScaleSigma_sq (lz : ℝ) : orbifoldScaleSigma lz ^ 2 = Real.sqrt (4 + lz ^ 4) := by
  rw [orbifoldScaleSigma_apply, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    Real.sqrt_eq_rpow]
  norm_num

theorem orbifoldScaleSigma_pow_three_inv (lz : ℝ) :
    (orbifoldScaleSigma lz ^ 3)⁻¹ = (4 + lz ^ 4) ^ (-(3 / 4 : ℝ)) := by
  rw [orbifoldScaleSigma_apply, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  norm_num

/-- $2 \times 2$ linear transformation matrix mapping $(X, Y)$ to $(T, \Delta z)$:
$T = (X \lambda_+ + Y \lambda_-) / \sigma$ and $\Delta z = (X + Y) / \sigma$. -/
noncomputable def orbifoldPlaneMatrix (lz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![orbifoldLambdaPlus lz / orbifoldScaleSigma lz,
      orbifoldLambdaMinus lz / orbifoldScaleSigma lz],
    ![1 / orbifoldScaleSigma lz, 1 / orbifoldScaleSigma lz]]

/-- Definitional expansion and entrywise evaluation of `orbifoldPlaneMatrix`. -/
theorem orbifoldPlaneMatrix_def (lz : ℝ) :
    orbifoldPlaneMatrix lz = Matrix.of
      ![![orbifoldLambdaPlus lz / orbifoldScaleSigma lz,
          orbifoldLambdaMinus lz / orbifoldScaleSigma lz],
        ![1 / orbifoldScaleSigma lz, 1 / orbifoldScaleSigma lz]] := by rfl

@[simp, grind =] theorem orbifoldPlaneMatrix_apply (lz : ℝ) (i j : Fin 2) :
    orbifoldPlaneMatrix lz i j =
      (![![orbifoldLambdaPlus lz / orbifoldScaleSigma lz,
          orbifoldLambdaMinus lz / orbifoldScaleSigma lz],
        ![1 / orbifoldScaleSigma lz, 1 / orbifoldScaleSigma lz]] :
          Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Area preservation: `orbifoldPlaneMatrix lz` has determinant `1` for every
$l_z \in \mathbb{R}$. -/
theorem det_orbifoldPlaneMatrix (lz : ℝ) : (orbifoldPlaneMatrix lz).det = 1 := by
  have hσ : orbifoldScaleSigma lz ≠ 0 := (orbifoldScaleSigma_pos lz).ne'
  rw [Matrix.det_fin_two]
  simp only [orbifoldPlaneMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hσ]
  exact (orbifoldLambdaPlus_sub_orbifoldLambdaMinus lz).trans (orbifoldScaleSigma_sq lz).symm

/-- Orthogonal rotation matrix $R(l_z) \in \mathrm{SO}(2)$ diagonalizing the $(T, \Delta z)$
Hessian at the singular point. -/
noncomputable def orbifoldRotMatrix (lz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let n := Real.sqrt (orbifoldLambdaPlus lz ^ 2 + 1)
  Matrix.of ![![orbifoldLambdaPlus lz / n, -1 / n], ![1 / n, orbifoldLambdaPlus lz / n]]

/-- Definitional expansion of `orbifoldRotMatrix`. -/
theorem orbifoldRotMatrix_def (lz : ℝ) :
    orbifoldRotMatrix lz =
      let n := Real.sqrt (orbifoldLambdaPlus lz ^ 2 + 1)
      Matrix.of ![![orbifoldLambdaPlus lz / n, -1 / n], ![1 / n, orbifoldLambdaPlus lz / n]] := by
  rfl

/-- Unimodular scaling matrix $S(l_z) = \mathrm{diag}(\sqrt{\lambda_+}, 1/\sqrt{\lambda_+})$
equalizing the magnitudes of the Hessian eigenvalues. -/
noncomputable def orbifoldScaleMatrix (lz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt (orbifoldLambdaPlus lz), 0], ![0, 1 / Real.sqrt (orbifoldLambdaPlus lz)]]

/-- Definitional expansion of `orbifoldScaleMatrix`. -/
theorem orbifoldScaleMatrix_def (lz : ℝ) :
    orbifoldScaleMatrix lz = Matrix.of
      ![![Real.sqrt (orbifoldLambdaPlus lz), 0],
        ![0, 1 / Real.sqrt (orbifoldLambdaPlus lz)]] := by
  rfl

/-- `orbifoldRotMatrix lz` is a proper rotation (`R * Rᵀ = 1` and `det R = 1`),
`orbifoldScaleMatrix` has determinant `1`, and their product equals `orbifoldPlaneMatrix lz`. -/
theorem orbifoldRotMatrix_mul_orbifoldScaleMatrix (lz : ℝ) :
    orbifoldRotMatrix lz * (orbifoldRotMatrix lz)ᵀ = 1 ∧
      (orbifoldRotMatrix lz).det = 1 ∧
      (orbifoldScaleMatrix lz).det = 1 ∧
      orbifoldRotMatrix lz * orbifoldScaleMatrix lz = orbifoldPlaneMatrix lz := by
  let lp := orbifoldLambdaPlus lz
  let lm := orbifoldLambdaMinus lz
  let σ := orbifoldScaleSigma lz
  have hlp_pos : 0 < lp := orbifoldLambdaPlus_pos lz
  have hσ_pos : 0 < σ := orbifoldScaleSigma_pos lz
  have hmul : lp * lm = -1 := orbifoldLambdaPlus_mul_orbifoldLambdaMinus lz
  have hsub : lp - lm = σ ^ 2 :=
    (orbifoldLambdaPlus_sub_orbifoldLambdaMinus lz).trans (orbifoldScaleSigma_sq lz).symm
  have hnorm_sq : lp ^ 2 + 1 = lp * σ ^ 2 := by linear_combination lp * hsub + hmul
  let n := Real.sqrt (lp ^ 2 + 1)
  have hn_ne : n ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < lp ^ 2 + 1)).ne'
  have hn_sq : n ^ 2 = lp ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hn_eq : n = Real.sqrt lp * σ := by
    change Real.sqrt (lp ^ 2 + 1) = _
    rw [hnorm_sq, Real.sqrt_mul hlp_pos.le, Real.sqrt_sq hσ_pos.le]
  have hsqrt_ne : Real.sqrt lp ≠ 0 := (Real.sqrt_pos.mpr hlp_pos).ne'
  have hsqrt_sq : Real.sqrt lp ^ 2 = lp := Real.sq_sqrt hlp_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [orbifoldRotMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.one_apply]
    · change lp / n * (lp / n) + (-1 / n) * (-1 / n) = 1
      field_simp [hn_ne]; linarith [hn_sq]
    · change lp / n * (1 / n) + (-1 / n) * (lp / n) = 0; ring
    · change 1 / n * (lp / n) + lp / n * (-1 / n) = 0; ring
    · change 1 / n * (1 / n) + lp / n * (lp / n) = 1
      field_simp [hn_ne]; linarith [hn_sq]
  · rw [orbifoldRotMatrix_def, Matrix.det_fin_two]
    change lp / n * (lp / n) - (-1 / n) * (1 / n) = 1
    field_simp [hn_ne]; linarith [hn_sq]
  · rw [orbifoldScaleMatrix_def, Matrix.det_fin_two]
    change Real.sqrt lp * (1 / Real.sqrt lp) - 0 * 0 = 1
    field_simp [hsqrt_ne]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [orbifoldRotMatrix_def, orbifoldScaleMatrix_def, orbifoldPlaneMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    · change lp / n * Real.sqrt lp + (-1 / n) * 0 = lp / σ
      rw [hn_eq]; field_simp [hsqrt_ne, hσ_pos.ne']; ring
    · change lp / n * 0 + (-1 / n) * (1 / Real.sqrt lp) = lm / σ
      rw [hn_eq]; field_simp [hsqrt_ne, hσ_pos.ne']; rw [hsqrt_sq]; linear_combination -hmul
    · change 1 / n * Real.sqrt lp + lp / n * 0 = 1 / σ
      rw [hn_eq]; field_simp [hsqrt_ne, hσ_pos.ne']; ring
    · change 1 / n * 0 + lp / n * (1 / Real.sqrt lp) = 1 / σ
      rw [hn_eq]; field_simp [hsqrt_ne, hσ_pos.ne']; rw [hsqrt_sq]; ring

/-- Coordinate map $(X, Y) \mapsto ((X \lambda_+ + Y \lambda_-) / \sigma,\, (X + Y) / \sigma)$ on
`Fin 2 → ℝ`. -/
noncomputable def orbifoldPlaneMap (lz : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(u 0 * orbifoldLambdaPlus lz + u 1 * orbifoldLambdaMinus lz) / orbifoldScaleSigma lz,
    (u 0 + u 1) / orbifoldScaleSigma lz]

/-- Definitional expansion and evaluation formula for `orbifoldPlaneMap`. -/
theorem orbifoldPlaneMap_def (lz : ℝ) (u : Fin 2 → ℝ) :
    orbifoldPlaneMap lz u =
      ![(u 0 * orbifoldLambdaPlus lz + u 1 * orbifoldLambdaMinus lz) / orbifoldScaleSigma lz,
        (u 0 + u 1) / orbifoldScaleSigma lz] := by rfl

@[simp, grind =] theorem orbifoldPlaneMap_apply (lz : ℝ) (u : Fin 2 → ℝ) :
    orbifoldPlaneMap lz u =
      ![(u 0 * orbifoldLambdaPlus lz + u 1 * orbifoldLambdaMinus lz) / orbifoldScaleSigma lz,
        (u 0 + u 1) / orbifoldScaleSigma lz] := by rfl

/-- The coordinate Jacobian matrix `Dynamics.coordJacobianMatrix (orbifoldPlaneMap lz) u` equals
`orbifoldPlaneMatrix lz` everywhere and has determinant `1`. -/
theorem det_coordJacobianMatrix_orbifoldPlaneMap (lz : ℝ) (u : Fin 2 → ℝ) :
    Dynamics.coordJacobianMatrix (orbifoldPlaneMap lz) u = orbifoldPlaneMatrix lz ∧
      (Dynamics.coordJacobianMatrix (orbifoldPlaneMap lz) u).det = 1 := by
  let hp : ∀ k : Fin 2, HasFDerivAt (fun y : Fin 2 → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) u :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt
  let f0 : (Fin 2 → ℝ) →L[ℝ] ℝ := (orbifoldScaleSigma lz)⁻¹ •
    (orbifoldLambdaPlus lz • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      orbifoldLambdaMinus lz • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hrow0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ orbifoldPlaneMap lz y 0) f0 u := by
    have hfn : (fun y : Fin 2 → ℝ ↦ orbifoldPlaneMap lz y 0) = fun y ↦
        (y 0 * orbifoldLambdaPlus lz + y 1 * orbifoldLambdaMinus lz) * (orbifoldScaleSigma lz)⁻¹ :=
      funext fun y ↦ by simp [orbifoldPlaneMap_apply, div_eq_mul_inv]
    rw [hfn]
    exact (((hp 0).mul_const (orbifoldLambdaPlus lz)).add
      ((hp 1).mul_const (orbifoldLambdaMinus lz))).mul_const (orbifoldScaleSigma lz)⁻¹
  let f1 : (Fin 2 → ℝ) →L[ℝ] ℝ := (orbifoldScaleSigma lz)⁻¹ •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hrow1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ orbifoldPlaneMap lz y 1) f1 u := by
    have hfn : (fun y : Fin 2 → ℝ ↦ orbifoldPlaneMap lz y 1) = fun y ↦
        (y 0 + y 1) * (orbifoldScaleSigma lz)⁻¹ :=
      funext fun y ↦ by simp [orbifoldPlaneMap_apply, div_eq_mul_inv]
    rw [hfn]
    exact ((hp 0).add (hp 1)).mul_const (orbifoldScaleSigma lz)⁻¹
  have hmat : Dynamics.coordJacobianMatrix (orbifoldPlaneMap lz) u = orbifoldPlaneMatrix lz := by
    ext i j; rw [Dynamics.coordJacobianMatrix_apply, Dynamics.partialDeriv_apply]
    fin_cases i
    · change fderiv ℝ (fun y ↦ orbifoldPlaneMap lz y 0) u (Pi.single j 1) = _
      rw [hrow0.fderiv]; fin_cases j <;> simp [f0, div_eq_mul_inv] <;> ring
    · change fderiv ℝ (fun y ↦ orbifoldPlaneMap lz y 1) u (Pi.single j 1) = _
      rw [hrow1.fderiv]; fin_cases j <;> simp [f1, div_eq_mul_inv]
  exact ⟨hmat, by rw [hmat, det_orbifoldPlaneMatrix]⟩

/-- Conical normal-form Casimir
$\tilde{C}(X, Y, v) = -X^2 + Y^2 + v^2 + (X + Y)^2 (X \lambda_+ + Y \lambda_-) (4 + l_z^4)^{-3/4}$
at the orbifold singular point. -/
noncomputable def orbifoldConicalCasimir (lz : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
    (x 0 + x 1) ^ 2 * (x 0 * orbifoldLambdaPlus lz + x 1 * orbifoldLambdaMinus lz) *
      (4 + lz ^ 4) ^ (-(3 / 4 : ℝ))

/-- Definitional expansion and evaluation formula for `orbifoldConicalCasimir`. -/
theorem orbifoldConicalCasimir_def (lz : ℝ) :
    orbifoldConicalCasimir lz = fun x ↦
      -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
        (x 0 + x 1) ^ 2 * (x 0 * orbifoldLambdaPlus lz + x 1 * orbifoldLambdaMinus lz) *
          (4 + lz ^ 4) ^ (-(3 / 4 : ℝ)) := by rfl

@[simp, grind =] theorem orbifoldConicalCasimir_apply (lz : ℝ) (x : Fin 3 → ℝ) :
    orbifoldConicalCasimir lz x =
      -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
        (x 0 + x 1) ^ 2 * (x 0 * orbifoldLambdaPlus lz + x 1 * orbifoldLambdaMinus lz) *
          (4 + lz ^ 4) ^ (-(3 / 4 : ℝ)) := by rfl

/-- Normal-form reduction identity: under $\sigma = (4 + l_z^4)^{1/4}$,
$T = (X \lambda_+ + Y \lambda_-) / \sigma$, and $\Delta z = (X + Y) / \sigma$, the
shifted Casimir $l_z^2 \Delta z^2 - 2 T \Delta z + v^2 + T \Delta z^2$ equals
`orbifoldConicalCasimir lz ![X, Y, v]`. -/
theorem orbifoldShiftedCasimir_eq_conicalCasimir (lz X Y v : ℝ) :
    let σ := orbifoldScaleSigma lz
    let T := (X * orbifoldLambdaPlus lz + Y * orbifoldLambdaMinus lz) / σ
    let Δz := (X + Y) / σ
    lz ^ 2 * Δz ^ 2 - 2 * T * Δz + v ^ 2 + T * Δz ^ 2 =
      -X ^ 2 + Y ^ 2 + v ^ 2 +
        (X + Y) ^ 2 * (X * orbifoldLambdaPlus lz + Y * orbifoldLambdaMinus lz) *
          (4 + lz ^ 4) ^ (-(3 / 4 : ℝ)) := by
  intro σ T Δz
  have hσ : σ ≠ 0 := (orbifoldScaleSigma_pos lz).ne'
  have hadd := orbifoldLambdaPlus_add_orbifoldLambdaMinus lz
  have hσ2 : σ ^ 2 = orbifoldLambdaPlus lz - orbifoldLambdaMinus lz :=
    (orbifoldScaleSigma_sq lz).trans (orbifoldLambdaPlus_sub_orbifoldLambdaMinus lz).symm
  have hquad : lz ^ 2 * Δz ^ 2 - 2 * T * Δz = -X ^ 2 + Y ^ 2 := by
    dsimp only [T, Δz]
    rw [← hadd]
    field_simp [hσ]
    rw [hσ2]; ring
  have hcub : T * Δz ^ 2 =
      (X + Y) ^ 2 * (X * orbifoldLambdaPlus lz + Y * orbifoldLambdaMinus lz) *
        (4 + lz ^ 4) ^ (-(3 / 4 : ℝ)) := by
    dsimp only [T, Δz]
    rw [← orbifoldScaleSigma_pow_three_inv lz]
    change _ = _ * (σ ^ 3)⁻¹
    field_simp [hσ]
  linarith

/-- Full affine normal form at the south-pole singularity ($L_3 = -l_z$,
$z = -1 + (X + Y)/\sigma$). -/
theorem orbifoldCasimir_neg_pole_affine_eq_conicalCasimir (lz X Y v : ℝ) :
    let σ := orbifoldScaleSigma lz
    orbifoldCasimir (-lz) lz
        ![(X * orbifoldLambdaPlus lz + Y * orbifoldLambdaMinus lz) / σ,
          -1 + (X + Y) / σ, v] =
      orbifoldConicalCasimir lz ![X, Y, v] := by
  intro σ
  rw [orbifoldCasimir_neg_pole_shift, orbifoldConicalCasimir_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact orbifoldShiftedCasimir_eq_conicalCasimir lz X Y v

/-- Full affine normal form at the north-pole singularity ($L_3 = l_z$,
$z = 1 - (X + Y)/\sigma$). -/
theorem orbifoldCasimir_pos_pole_affine_eq_conicalCasimir (lz X Y v : ℝ) :
    let σ := orbifoldScaleSigma lz
    orbifoldCasimir lz lz
        ![(X * orbifoldLambdaPlus lz + Y * orbifoldLambdaMinus lz) / σ,
          1 - (X + Y) / σ, v] =
      orbifoldConicalCasimir lz ![X, Y, v] := by
  intro σ
  rw [orbifoldCasimir_pos_pole_shift, orbifoldConicalCasimir_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact orbifoldShiftedCasimir_eq_conicalCasimir lz X Y v

end ConicalNormalForm

/-! ### 5. Conical unrolling / 2-to-1 double cover and non-degenerate witnesses -/

section ConicalUnrolling

/-- Conical unrolling map $(\tilde{Y}, \tilde{v}) \mapsto (X, Y, v) =
(r,\, (\tilde{Y}^2 - \tilde{v}^2)/r,\, 2 \tilde{v} \tilde{Y}/r)$ with
$r = \sqrt{\tilde{Y}^2 + \tilde{v}^2}$. -/
noncomputable def unrollCone (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  (r, (p.1 ^ 2 - p.2 ^ 2) / r, 2 * p.2 * p.1 / r)

/-- Definitional expansion and evaluation formula for `unrollCone`. -/
theorem unrollCone_def :
    unrollCone = fun p : ℝ × ℝ ↦
      let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      (r, (p.1 ^ 2 - p.2 ^ 2) / r, 2 * p.2 * p.1 / r) := by rfl

@[simp, grind =] theorem unrollCone_apply (p : ℝ × ℝ) :
    unrollCone p =
      (Real.sqrt (p.1 ^ 2 + p.2 ^ 2),
        (p.1 ^ 2 - p.2 ^ 2) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2),
        2 * p.2 * p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by rfl

/-- `unrollCone` sends the vertex `(0, 0)` to `(0, 0, 0)`. -/
theorem unrollCone_zero : unrollCone (0, 0) = (0, 0, 0) := by simp [unrollCone_apply]

/-- Complex squaring representation $Y + i v = (\tilde{Y} + i \tilde{v})^2 / r$. -/
theorem unrollCone_complex_sq (p : ℝ × ℝ) :
    let q := unrollCone p
    (q.2.1 : ℂ) + Complex.I * (q.2.2 : ℂ) =
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ^ 2 / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℂ) := by
  rcases p with ⟨p1, p2⟩
  intro q
  by_cases hr0 : Real.sqrt (p1 ^ 2 + p2 ^ 2) = 0
  · have hsum0 : p1 ^ 2 + p2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr0
    have hp1 : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
    have hp2 : p2 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
    subst hp1 hp2
    simp [q, unrollCone_apply]
  · simp only [q, unrollCone_apply, div_eq_mul_inv]
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, sq, Complex.inv_re,
        Complex.inv_im, Complex.normSq_ofReal] <;>
      (field_simp [hr0]; ring)

/-- Polar angle-doubling representation: `unrollCone` sends $(r \cos\alpha, r \sin\alpha)$ with
$r \ge 0$ to $(r, r \cos(2\alpha), r \sin(2\alpha))$. -/
theorem unrollCone_polar {r : ℝ} (hr : 0 ≤ r) (α : ℝ) :
    unrollCone (r * Real.cos α, r * Real.sin α) =
      (r, r * Real.cos (2 * α), r * Real.sin (2 * α)) := by
  have hrad : (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α
  have hsqrt : Real.sqrt ((r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2) = r := by
    rw [hrad, Real.sqrt_sq hr]
  simp only [unrollCone_apply, hsqrt]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [Real.cos_two_mul']; field_simp [hr_ne]
    · rw [Real.sin_two_mul]; field_simp [hr_ne]

private lemma sq_add_sq_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hle
  have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hp2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact hp (Prod.ext hp1 hp2)

/-- For every $(\tilde{Y}, \tilde{v}) \neq (0, 0)$, the radial coordinate $X = (\mathrm{unrollCone}\
p)_1$ is strictly positive. -/
theorem unrollCone_fst_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < (unrollCone p).1 := by
  rw [unrollCone_apply]; exact Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hp)

/-- For every $(\tilde{Y}, \tilde{v}) \neq (0, 0)$, `unrollCone p` satisfies the quadratic cone
equation $-X^2 + Y^2 + v^2 = 0$. -/
theorem unrollCone_cone_eq {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    let q := unrollCone p
    (-q.1 ^ 2) + q.2.1 ^ 2 + q.2.2 ^ 2 = 0 := by
  intro q
  have hpos := sq_add_sq_pos_of_ne_zero hp
  set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpos.le
  rw [show q = unrollCone p from rfl, unrollCone_apply]
  change -r ^ 2 + ((p.1 ^ 2 - p.2 ^ 2) / r) ^ 2 + (2 * p.2 * p.1 / r) ^ 2 = 0
  field_simp [hr_ne]
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]; ring

/-- Antipodal invariance `unrollCone (-p.1, -p.2) = unrollCone p`. -/
theorem unrollCone_neg (p : ℝ × ℝ) : unrollCone (-p.1, -p.2) = unrollCone p := by
  simp [unrollCone_apply]

/-- Exact fiber characterization of `unrollCone`: two pairs have the same image iff they are equal
or antipodal. -/
theorem unrollCone_eq_iff (p q : ℝ × ℝ) :
    unrollCone p = unrollCone q ↔ q = p ∨ q = (-p.1, -p.2) := by
  constructor
  · intro heq
    have hr_eq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      simpa only [unrollCone_apply] using congrArg Prod.fst heq
    by_cases hp : p = (0, 0)
    · subst hp
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero] at hr_eq
      have hq_sq : q.1 ^ 2 + q.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr_eq.symm
      exact Or.inl (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
        (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
    · have hp_pos := sq_add_sq_pos_of_ne_zero hp
      let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hsum : p.1 ^ 2 + p.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
        calc p.1 ^ 2 + p.2 ^ 2 = r ^ 2 := (Real.sq_sqrt hp_pos.le).symm
          _ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 := by rw [← hr_eq]
          _ = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hY : (p.1 ^ 2 - p.2 ^ 2) / r = (q.1 ^ 2 - q.2 ^ 2) / r := by
        have h := congrArg (fun x ↦ x.2.1) heq
        simpa only [unrollCone_apply, ← hr_eq] using h
      have hv : 2 * p.2 * p.1 / r = 2 * q.2 * q.1 / r := by
        have h := congrArg (fun x ↦ x.2.2) heq
        simpa only [unrollCone_apply, ← hr_eq] using h
      have hdiff : p.1 ^ 2 - p.2 ^ 2 = q.1 ^ 2 - q.2 ^ 2 := (div_left_inj₀ hr_ne).mp hY
      have hprod : p.1 * p.2 = q.1 * q.2 := by linarith [(div_left_inj₀ hr_ne).mp hv]
      have hq1_sq : q.1 ^ 2 = p.1 ^ 2 := by linarith
      have hq2_sq : q.2 ^ 2 = p.2 ^ 2 := by linarith
      by_cases hp1 : p.1 = 0
      · have hq1 : q.1 = 0 := sq_eq_zero_iff.mp (by simp [hq1_sq, hp1])
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq2_sq with hq2 | hq2
        · exact Or.inl (Prod.ext (hq1.trans hp1.symm) hq2)
        · exact Or.inr (Prod.ext (by simp [hq1, hp1]) hq2)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq1_sq with hq1 | hq1
        · rw [hq1] at hprod; exact Or.inl (Prod.ext hq1 (mul_left_cancel₀ hp1 hprod.symm))
        · rw [hq1] at hprod
          exact Or.inr (Prod.ext hq1 (mul_left_cancel₀ hp1 (by linarith)))
  · rintro (rfl | rfl)
    · rfl
    · exact (unrollCone_neg p).symm

/-- Exact 2-to-1 double cover away from the vertex: for $p \neq (0, 0)$, the fiber of `unrollCone`
over `unrollCone p` consists of the two distinct points `p` and `(-p.1, -p.2)`. -/
theorem unrollCone_double_cover {p q : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    (unrollCone p = unrollCone q ↔ q = p ∨ q = (-p.1, -p.2)) ∧ (-p.1, -p.2) ≠ p := by
  refine ⟨unrollCone_eq_iff p q, fun hneg ↦ hp ?_⟩
  have h1 : -p.1 = p.1 := congrArg Prod.fst hneg
  have h2 : -p.2 = p.2 := congrArg Prod.snd hneg
  exact Prod.ext (by linarith) (by linarith)

/-- Surjectivity onto the positive half-cone: every $(X, Y, v) \in \mathbb{R}^3$ with $X > 0$ and
$-X^2 + Y^2 + v^2 = 0$ is the image under `unrollCone` of a nonzero point $p \in \mathbb{R}^2$. -/
theorem exists_unrollCone_eq {X Y v : ℝ} (hX : 0 < X) (hcone : -X ^ 2 + Y ^ 2 + v ^ 2 = 0) :
    ∃ p : ℝ × ℝ, p ≠ (0, 0) ∧ unrollCone p = (X, Y, v) := by
  have hY_sq : Y ^ 2 ≤ X ^ 2 := by nlinarith [sq_nonneg v]
  have hY_abs : |Y| ≤ X := by have habs := sq_le_sq.mp hY_sq; rwa [abs_of_pos hX] at habs
  obtain ⟨hY_lo, hY_hi⟩ := abs_le.mp hY_abs
  have hp1_nn : 0 ≤ X * (X + Y) / 2 := by nlinarith
  have hp2_nn : 0 ≤ X * (X - Y) / 2 := by nlinarith
  let y₀ := Real.sqrt (X * (X + Y) / 2)
  let v₀ := Real.sqrt (X * (X - Y) / 2)
  have hy_sq : y₀ ^ 2 = X * (X + Y) / 2 := Real.sq_sqrt hp1_nn
  have hv_sq : v₀ ^ 2 = X * (X - Y) / 2 := Real.sq_sqrt hp2_nn
  have hsum : y₀ ^ 2 + v₀ ^ 2 = X ^ 2 := by linarith
  have hne_pos : (y₀, v₀) ≠ (0, 0) := fun h0 ↦ by
    have hy0 : y₀ = 0 := congrArg Prod.fst h0
    have hv0 : v₀ = 0 := congrArg Prod.snd h0
    nlinarith
  have hr : Real.sqrt (y₀ ^ 2 + v₀ ^ 2) = X := by rw [hsum, Real.sqrt_sq hX.le]
  have hX_ne : X ≠ 0 := hX.ne'
  have hprod_sq : (2 * v₀ * y₀) ^ 2 = (X * v) ^ 2 := by
    calc (2 * v₀ * y₀) ^ 2 = 4 * v₀ ^ 2 * y₀ ^ 2 := by ring
      _ = 4 * (X * (X - Y) / 2) * (X * (X + Y) / 2) := by rw [hv_sq, hy_sq]
      _ = (X * v) ^ 2 := by linear_combination X ^ 2 * (-hcone)
  have hlhs_nn : 0 ≤ 2 * v₀ * y₀ := by positivity
  rcases le_or_gt 0 v with hv_sign | hv_sign
  · have hrhs_nn : 0 ≤ X * v := mul_nonneg hX.le hv_sign
    have hprod : 2 * v₀ * y₀ = X * v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with h | h <;> linarith
    refine ⟨(y₀, v₀), hne_pos, ?_⟩
    rw [unrollCone_apply]; dsimp only; rw [hr]
    exact Prod.ext rfl (Prod.ext (by rw [hy_sq, hv_sq]; field_simp [hX_ne]; ring)
      (by rw [hprod]; field_simp [hX_ne]))
  · have hrhs_np : X * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX.le hv_sign.le
    have hprod : 2 * v₀ * y₀ = -(X * v) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with h | h <;> linarith
    have hne_neg : (y₀, -v₀) ≠ (0, 0) := fun h0 ↦ by
      have hy0 : y₀ = 0 := congrArg Prod.fst h0
      have hv0 : -v₀ = 0 := congrArg Prod.snd h0
      exact hne_pos (Prod.ext hy0 (by linarith))
    refine ⟨(y₀, -v₀), hne_neg, ?_⟩
    rw [unrollCone_apply]; dsimp only; simp only [even_two.neg_pow, hr]
    refine Prod.ext rfl (Prod.ext (by rw [hy_sq, hv_sq]; field_simp [hX_ne]; ring) ?_)
    have hneg_prod : 2 * -v₀ * y₀ = X * v := by linarith
    rw [hneg_prod]; field_simp [hX_ne]

/-- Exact characterization of the image of $\mathbb{R}^2 \setminus \{(0, 0)\}$ under `unrollCone`
as the open positive half-cone $\{X > 0,\; -X^2 + Y^2 + v^2 = 0\}$. -/
theorem mem_image_unrollCone_compl_zero_iff (X Y v : ℝ) :
    (∃ p : ℝ × ℝ, p ≠ (0, 0) ∧ unrollCone p = (X, Y, v)) ↔
      0 < X ∧ -X ^ 2 + Y ^ 2 + v ^ 2 = 0 := by
  refine ⟨?_, fun ⟨hX, hcone⟩ ↦ exists_unrollCone_eq hX hcone⟩
  rintro ⟨p, hp, heq⟩
  have hpos := unrollCone_fst_pos hp
  have hcone : (-((unrollCone p).1 ^ 2)) + (unrollCone p).2.1 ^ 2 + (unrollCone p).2.2 ^ 2 = 0 :=
    unrollCone_cone_eq hp
  rw [heq] at hpos hcone
  exact ⟨hpos, hcone⟩

/-- Non-degenerate intended-domain witness verifying simultaneously:
1. Smooth reduced surface when $L_3 = 2, l_z = 1$ ($L_3 \neq \pm l_z$) with potential
   `harmonicPotential 1 0` and realization on $T^* S^2$;
2. Unique conical singularity $(0, -1, 0)$ when $L_3 = -1, l_z = 1$;
3. Distinct antipodal preimages `(3, 4)` and `(-3, -4)` under `unrollCone` mapping onto the
   positive cone point `(5, -7 / 5, 24 / 5)`. -/
theorem orbifold_smooth_and_conical_witness :
    (∀ x : Fin 3 → ℝ, orbifoldCasimir 2 1 x = 0 →
        Dynamics.grad (orbifoldCasimir 2 1) x ≠ 0) ∧
      (∃ a l : Fin 3 → ℝ,
        a ⬝ᵥ a = 1 ∧ a ⬝ᵥ l = 2 ∧ l 2 = 1 ∧ orbifoldCoordMap a l = ![5, 0, 1]) ∧
      Dynamics.crossHamiltonianVec (Dynamics.grad (orbifoldCasimir 2 1))
          (orbifoldHam (harmonicPotential 1 0)) ![5, 0, 1] = ![-2, 1, 1] ∧
      (∀ x : Fin 3 → ℝ, orbifoldCasimir (-1) 1 x = 0 →
        (Dynamics.grad (orbifoldCasimir (-1) 1) x = 0 ↔ x = ![0, -1, 0])) ∧
      unrollCone (3, 4) = (5, -7 / 5, 24 / 5) ∧
      unrollCone (-3, -4) = (5, -7 / 5, 24 / 5) ∧
      ((3 : ℝ), (4 : ℝ)) ≠ (-3, -4) := by
  refine ⟨fun x hx ↦ grad_orbifoldCasimir_ne_zero_of_ne (by norm_num) (by norm_num) hx,
    exists_spherePoint_of_orbifoldCasimir_eq_zero (by norm_num) (by simp)
      (by simp [orbifoldCasimir_apply]; norm_num),
    ?_,
    fun x hx ↦ grad_orbifoldCasimir_eq_zero_unique_neg_pole one_ne_zero hx,
    ?_, ?_, by intro h; have := congrArg Prod.fst h; norm_num at this⟩
  · have hU : DifferentiableAt ℝ (harmonicPotential 1 0) 0 :=
      (hasDerivAt_harmonicPotential 1 0 0).differentiableAt
    rw [crossHamiltonianVec_orbifoldHam 2 1 (by simpa using hU)]
    have hd : deriv (harmonicPotential 1 0) 0 = 1 := by
      simpa using (hasDerivAt_harmonicPotential 1 0 0).deriv
    ext i; fin_cases i <;> simp [hd]; norm_num
  · have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
      rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [unrollCone_apply]; dsimp only; rw [hsqrt]; norm_num
  · have hsqrt : Real.sqrt ((-3 : ℝ) ^ 2 + (-4) ^ 2) = 5 := by
      rw [show (-3 : ℝ) ^ 2 + (-4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [unrollCone_apply]; dsimp only; rw [hsqrt]; norm_num

end ConicalUnrolling

end Papers.arxiv_2310_05533
