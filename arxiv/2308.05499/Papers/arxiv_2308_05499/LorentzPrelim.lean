module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lorentzian Preliminaries: $\mathbb{L}^3$ Geometry, Singular Maximal Surfaces, and Eq. (3)

Lorentz–Minkowski $3$-space $\mathbb{L}^3$ (`Fin 3 → ℝ` with signed metric
$dx^2 + dy^2 - dz^2$), causal character of vectors and subspaces, hyperbolic angle, Lorentzian
cross product $\times_L$, fundamental forms, mean curvature, and the exact auxiliary Eq. (3)
bridges from Section 2 of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), formalized under standard Lean axioms.

## Main declarations

- Lorentz–Minkowski $3$-space `𝕃³`: `lorentzSign`, `lorentzInner`, `lorentzNorm`,
  `lorentzHalfSpace`, `IsSpacelikeVec3`, `IsTimelikeVec3`, `IsLightlikeVec3`, `timelikeCone`,
  `reverseCauchySchwarz_lorentzInner`, `hyperbolicAngle`, `lorentzOrthogonal`,
  `IsSpacelikeSubspace`, `IsTimelikeSubspace`, `IsLightlikeSubspace`,
  `isSpacelikeSubspace_iff_isTimelikeSubspace_lorentzOrthogonal`,
  `isTimelikeSubspace_iff_isSpacelikeSubspace_lorentzOrthogonal`,
  `isLightlikeSubspace_iff_isLightlikeSubspace_lorentzOrthogonal`, `det3`, `lorentzCross`,
  `lorentzInner_lorentzCross_eq_det3`, `lorentzCross_lorentzCross_right`,
  `lorentzCross_lorentzCross_left`, `lorentzInner_lorentzCross_self`.
- Parametric surfaces in `𝕃³` and Eq. (3) bridges: `lorentzNormalCross`, `lorentzUnitNormal`,
  `lorentzE`, `lorentzF`, `lorentzG`, `lorentzMetricDisc`, `IsSpacelikeSurfaceAt`,
  `IsTimelikeSurfaceAt`, `firstFundForm_posDef_iff_isSpacelikeSurfaceAt`, `lorentzSecondE`,
  `lorentzSecondF`, `lorentzSecondG`, `lorentzMeanCurvature`, `lorentzMeanCurvature_eq_meanCurv`,
  `IsAlphaSingularMaximalOn`, `SatisfiesLorentzAuxEqOn`,
  `isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn`,
  `isSingularMinimalOn_iff_euclideanAuxEqOn`, `lorentzRuledSurface`,
  `coordPartial_lorentzRuledSurface`, `secondPartial_lorentzRuledSurface`,
  `IsLorentzCylindricalOn`, `IsLorentzPlanarOn`, and the hyperbolic catenary-cylinder witness
  `satisfiesLorentzAuxEqOn_lorentzCatenaryCylinder`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{smequationlorentz}`, lines 114–177): `lorentzSign`,
    `lorentzInner`, `lorentzNorm`, `lorentzHalfSpace`, `IsSpacelikeVec3`, `IsTimelikeVec3`,
    `IsLightlikeVec3`, `timelikeCone`, `hyperbolicAngle`, `lorentzOrthogonal`,
    `IsSpacelikeSubspace`, `IsTimelikeSubspace`, `IsLightlikeSubspace`, `det3`, `lorentzCross`,
    `lorentzNormalCross`, `lorentzUnitNormal`, `lorentzE`, `lorentzF`, `lorentzG`,
    `lorentzMetricDisc`, `IsSpacelikeSurfaceAt`, `IsTimelikeSurfaceAt`, `lorentzSecondE`,
    `lorentzSecondF`, `lorentzSecondG`, `lorentzMeanCurvature`, `IsAlphaSingularMaximalOn`,
    `SatisfiesLorentzAuxEqOn`, `isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn`,
    `isSingularMinimalOn_iff_euclideanAuxEqOn`, `lorentzRuledSurface`, `IsLorentzCylindricalOn`,
    `IsLorentzPlanarOn`.

## Formalization Notes

- Factor-of-2 normalization shift in Section 2 (`arXiv:2308.05499v1`, lines 118 and 170–174):
  Equation `\eqref{smequationlorentz}` (line 118) defines an $\alpha$-singular maximal surface by
  $H = \alpha \langle N, \vec{v} \rangle_L / \langle X, \vec{v} \rangle_L$, whereas substituting the
  mean curvature formula (line 170, containing the factor $-1/2$) into `\eqref{smequationlorentz}`
  yields `\eqref{sin.min.lor.}` (line 174) with no factor of $2$ on the right-hand side, which
  corresponds to $2 H = \alpha \langle N, \vec{v} \rangle_L / \langle X, \vec{v} \rangle_L$ (or
  parameter $2 \alpha$ in Eq. `\eqref{smequationlorentz}`). Both predicates are formalized
  separately (`IsAlphaSingularMaximalOn` and `SatisfiesLorentzAuxEqOn`), and the exact bridge
  `isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn` proves the factor-of-$2$ relation
  explicitly.
-/

@[expose] public section

open Function Matrix Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Lorentz–Minkowski $3$-Space $\mathbb{L}^3$: Metric, Causal Character, and Angles -/

section LorentzMinkowski3

/-- Standard Lorentz–Minkowski sign vector `![1, 1, -1]` for $dx^2 + dy^2 - dz^2$ on
$\mathbb{L}^3$. -/
def lorentzSign : Fin 3 → ℝ := ![1, 1, -1]

/-- Definitional unfolding of `lorentzSign`. -/
theorem lorentzSign_def : lorentzSign = ![1, 1, -1] := rfl

@[simp, grind =] theorem lorentzSign_zero : lorentzSign 0 = 1 := rfl
@[simp, grind =] theorem lorentzSign_one : lorentzSign 1 = 1 := rfl
@[simp, grind =] theorem lorentzSign_two : lorentzSign 2 = -1 := rfl

/-- `lorentzSign` is a causal sign vector (`(lorentzSign i) ^ 2 = 1`). -/
theorem isCausalSignVec_lorentzSign : PseudoEuclidean.IsCausalSignVec lorentzSign := fun i ↦ by
  fin_cases i <;> norm_num

/-- `lorentzSign` matches `PseudoEuclidean.pseudoEuclideanSign 3 1`. -/
theorem lorentzSign_eq_pseudoEuclideanSign :
    lorentzSign = PseudoEuclidean.pseudoEuclideanSign 3 1 := by
  ext i; fin_cases i <;> norm_num [PseudoEuclidean.pseudoEuclideanSign_apply]

/-- Lorentzian bilinear form on `Fin 3 → ℝ` with signature $(+, +, -)$. -/
def lorentzBilin : LinearMap.BilinForm ℝ 𝕃³ :=
  PseudoEuclidean.signedBilinForm lorentzSign

/-- Symmetry of `lorentzBilin`. -/
theorem isSymm_lorentzBilin : lorentzBilin.IsSymm :=
  PseudoEuclidean.isSymm_signedBilinForm lorentzSign

/-- Reflexivity of `lorentzBilin`. -/
theorem isRefl_lorentzBilin : lorentzBilin.IsRefl :=
  isSymm_lorentzBilin.isRefl

/-- Nondegeneracy of `lorentzBilin`. -/
theorem nondegenerate_lorentzBilin : lorentzBilin.Nondegenerate :=
  PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_lorentzSign

/-- Lorentzian inner product $\langle u, v \rangle_L = u_0 v_0 + u_1 v_1 - u_2 v_2$ on `𝕃³`. -/
def lorentzInner (u v : 𝕃³) : ℝ :=
  PseudoEuclidean.signedInner lorentzSign u v

/-- Definitional unfolding of `lorentzInner`. -/
theorem lorentzInner_def (u v : 𝕃³) :
    lorentzInner u v = PseudoEuclidean.signedInner lorentzSign u v := rfl

/-- Evaluation of `lorentzBilin` reduces to `lorentzInner`. -/
@[simp]
theorem lorentzBilin_apply (u v : 𝕃³) : lorentzBilin u v = lorentzInner u v := rfl

/-- Coordinate formula `u 0 * v 0 + u 1 * v 1 - u 2 * v 2` for `lorentzInner`. -/
@[simp, grind =]
theorem lorentzInner_apply (u v : 𝕃³) :
    lorentzInner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [lorentzInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [lorentzSign_zero, lorentzSign_one, lorentzSign_two]; ring

/-- Symmetry of `lorentzInner`. -/
theorem lorentzInner_comm (u v : 𝕃³) : lorentzInner u v = lorentzInner v u :=
  PseudoEuclidean.signedInner_comm lorentzSign u v

/-- Zero in the left argument of `lorentzInner`. -/
theorem lorentzInner_zero_left (v : 𝕃³) : lorentzInner 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left lorentzSign v

/-- Zero in the right argument of `lorentzInner`. -/
theorem lorentzInner_zero_right (u : 𝕃³) : lorentzInner u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right lorentzSign u

/-- Left additivity of `lorentzInner`. -/
theorem lorentzInner_add_left (u₁ u₂ v : 𝕃³) :
    lorentzInner (u₁ + u₂) v = lorentzInner u₁ v + lorentzInner u₂ v :=
  PseudoEuclidean.signedInner_add_left lorentzSign u₁ u₂ v

/-- Right additivity of `lorentzInner`. -/
theorem lorentzInner_add_right (u v₁ v₂ : 𝕃³) :
    lorentzInner u (v₁ + v₂) = lorentzInner u v₁ + lorentzInner u v₂ :=
  PseudoEuclidean.signedInner_add_right lorentzSign u v₁ v₂

/-- Left subtraction for `lorentzInner`. -/
theorem lorentzInner_sub_left (u₁ u₂ v : 𝕃³) :
    lorentzInner (u₁ - u₂) v = lorentzInner u₁ v - lorentzInner u₂ v :=
  PseudoEuclidean.signedInner_sub_left lorentzSign u₁ u₂ v

/-- Right subtraction for `lorentzInner`. -/
theorem lorentzInner_sub_right (u v₁ v₂ : 𝕃³) :
    lorentzInner u (v₁ - v₂) = lorentzInner u v₁ - lorentzInner u v₂ :=
  PseudoEuclidean.signedInner_sub_right lorentzSign u v₁ v₂

/-- Left negation for `lorentzInner`. -/
theorem lorentzInner_neg_left (u v : 𝕃³) : lorentzInner (-u) v = -lorentzInner u v :=
  PseudoEuclidean.signedInner_neg_left lorentzSign u v

/-- Right negation for `lorentzInner`. -/
theorem lorentzInner_neg_right (u v : 𝕃³) : lorentzInner u (-v) = -lorentzInner u v :=
  PseudoEuclidean.signedInner_neg_right lorentzSign u v

/-- Left scalar homogeneity of `lorentzInner`. -/
theorem lorentzInner_smul_left (c : ℝ) (u v : 𝕃³) :
    lorentzInner (c • u) v = c * lorentzInner u v :=
  PseudoEuclidean.signedInner_smul_left lorentzSign c u v

/-- Right scalar homogeneity of `lorentzInner`. -/
theorem lorentzInner_smul_right (c : ℝ) (u v : 𝕃³) :
    lorentzInner u (c • v) = c * lorentzInner u v :=
  PseudoEuclidean.signedInner_smul_right lorentzSign c u v

/-- Product rule for differentiating `lorentzInner` along curves `ℝ → 𝕃³`. -/
theorem hasDerivAt_lorentzInner {u v : ℝ → 𝕃³} {u' v' : 𝕃³} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzInner (u s) (v s))
      (lorentzInner u' (v t) + lorentzInner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner lorentzSign hu hv

/-- Lorentzian norm $\|v\|_L = \sqrt{|\langle v, v \rangle_L|}$ on $\mathbb{L}^3$. -/
def lorentzNorm (v : 𝕃³) : ℝ :=
  √(|lorentzInner v v|)

/-- Definitional unfolding of `lorentzNorm`. -/
theorem lorentzNorm_def (v : 𝕃³) : lorentzNorm v = √(|lorentzInner v v|) := rfl

/-- Nonnegativity of `lorentzNorm`. -/
theorem lorentzNorm_nonneg (v : 𝕃³) : 0 ≤ lorentzNorm v := Real.sqrt_nonneg _

/-- Squared Lorentzian norm equals `|⟨v, v⟩_L|`. -/
theorem lorentzNorm_sq (v : 𝕃³) : lorentzNorm v ^ 2 = |lorentzInner v v| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Lorentzian norm of the zero vector. -/
@[simp]
theorem lorentzNorm_zero : lorentzNorm 0 = 0 := by simp [lorentzNorm_def]

/-- Positive homogeneity of `lorentzNorm`. -/
theorem lorentzNorm_smul (c : ℝ) (v : 𝕃³) : lorentzNorm (c • v) = |c| * lorentzNorm v := by
  rw [lorentzNorm_def, lorentzNorm_def, lorentzInner_smul_left, lorentzInner_smul_right,
    ← mul_assoc, ← sq, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Positivity of `lorentzNorm v` iff `v` is non-null. -/
theorem lorentzNorm_pos_iff (v : 𝕃³) : 0 < lorentzNorm v ↔ lorentzInner v v ≠ 0 := by
  rw [lorentzNorm_def, Real.sqrt_pos, abs_pos]

/-- Open Lorentzian half-space
$\mathbb{L}^3_+(\vec{v}) = \{q \in \mathbb{L}^3 \mid \langle q, \vec{v} \rangle_L > 0\}$. -/
def lorentzHalfSpace (v : 𝕃³) : Set 𝕃³ :=
  {q : 𝕃³ | 0 < lorentzInner q v}

/-- Definitional unfolding of `lorentzHalfSpace`. -/
theorem lorentzHalfSpace_def (v : 𝕃³) :
    lorentzHalfSpace v = {q : 𝕃³ | 0 < lorentzInner q v} := rfl

@[simp, grind =]
theorem mem_lorentzHalfSpace_iff (v q : 𝕃³) :
    q ∈ lorentzHalfSpace v ↔ 0 < lorentzInner q v := Iff.rfl

/-- A vector $v \in \mathbb{L}^3$ is **spacelike** if $\langle v, v \rangle_L > 0$ or $v = 0$. -/
def IsSpacelikeVec3 (v : 𝕃³) : Prop :=
  0 < lorentzInner v v ∨ v = 0

/-- A vector $v \in \mathbb{L}^3$ is **timelike** if $\langle v, v \rangle_L < 0$. -/
def IsTimelikeVec3 (v : 𝕃³) : Prop :=
  lorentzInner v v < 0

/-- A vector $v \in \mathbb{L}^3$ is **lightlike (null)** if $\langle v, v \rangle_L = 0$ and
$v \neq 0$. -/
def IsLightlikeVec3 (v : 𝕃³) : Prop :=
  lorentzInner v v = 0 ∧ v ≠ 0

@[simp, grind =]
theorem isSpacelikeVec3_iff (v : 𝕃³) :
    IsSpacelikeVec3 v ↔ 0 < lorentzInner v v ∨ v = 0 := Iff.rfl

@[simp, grind =]
theorem isTimelikeVec3_iff (v : 𝕃³) :
    IsTimelikeVec3 v ↔ lorentzInner v v < 0 := Iff.rfl

@[simp, grind =]
theorem isLightlikeVec3_iff (v : 𝕃³) :
    IsLightlikeVec3 v ↔ lorentzInner v v = 0 ∧ v ≠ 0 := Iff.rfl

/-- Every vector in $\mathbb{L}^3$ is spacelike, timelike, or lightlike. -/
theorem isCausal_trichotomy3 (v : 𝕃³) :
    IsSpacelikeVec3 v ∨ IsTimelikeVec3 v ∨ IsLightlikeVec3 v := by
  rcases lt_trichotomy (lorentzInner v v) 0 with hlt | heq | hgt
  · right; left; exact hlt
  · by_cases hv : v = 0
    · left; right; exact hv
    · right; right; exact ⟨heq, hv⟩
  · left; left; exact hgt

/-- For a timelike vector $v$, the **timelike cone** containing $v$ is
$T(v) = \{w \in \mathbb{L}^3 \mid \langle v, w \rangle_L < 0\}$. -/
def timelikeCone (v : 𝕃³) : Set 𝕃³ :=
  {w : 𝕃³ | lorentzInner v w < 0}

@[simp, grind =]
theorem mem_timelikeCone_iff (v w : 𝕃³) :
    w ∈ timelikeCone v ↔ lorentzInner v w < 0 := Iff.rfl

/-- Reverse Cauchy–Schwarz inequality for two timelike vectors in $\mathbb{L}^3$ sharing the same
timelike cone: $-\langle v, w \rangle_L \ge \|v\|_L \|w\|_L > 0$. -/
theorem reverseCauchySchwarz_lorentzInner {v w : 𝕃³}
    (hv : IsTimelikeVec3 v) (hw : IsTimelikeVec3 w) (hwc : w ∈ timelikeCone v) :
    lorentzNorm v * lorentzNorm w ≤ -lorentzInner v w := by
  have hneg : 0 < -lorentzInner v w := neg_pos.mpr hwc
  have hv_lt : lorentzInner v v < 0 := hv
  have hw_lt : lorentzInner w w < 0 := hw
  refine (sq_le_sq₀ (mul_nonneg (lorentzNorm_nonneg v) (lorentzNorm_nonneg w)) hneg.le).mp ?_
  rw [mul_pow, lorentzNorm_sq, lorentzNorm_sq, abs_of_neg hv_lt, abs_of_neg hw_lt, neg_sq]
  have hcs : (v 0 * w 0 + v 1 * w 1) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
    nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0)]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 < v 2 ^ 2 := by
    rw [lorentzInner_apply] at hv_lt; linarith
  have hw2 : w 0 ^ 2 + w 1 ^ 2 < w 2 ^ 2 := by
    rw [lorentzInner_apply] at hw_lt; linarith
  have h_prod_pos : 0 < v 2 * w 2 := by
    by_contra hle
    push Not at hle
    have h2 : (v 0 * w 0 + v 1 * w 1) ^ 2 ≤ (-(v 2 * w 2)) ^ 2 := by
      calc (v 0 * w 0 + v 1 * w 1) ^ 2
        _ ≤ (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := hcs
        _ ≤ v 2 ^ 2 * w 2 ^ 2 := mul_le_mul hv2.le hw2.le (by positivity) (sq_nonneg _)
        _ = (-(v 2 * w 2)) ^ 2 := by ring
    have h3 : |v 0 * w 0 + v 1 * w 1| ≤ -(v 2 * w 2) :=
      (sq_le_sq.mp h2).trans_eq (abs_of_nonneg (neg_nonneg.mpr hle))
    have h4 : -(v 0 * w 0 + v 1 * w 1) ≤ -(v 2 * w 2) := (neg_le_abs _).trans h3
    have hvw : lorentzInner v w < 0 := hwc
    rw [lorentzInner_apply] at hvw
    linarith
  have h_direct :
      (-lorentzInner v v) * (-lorentzInner w w) ≤ (lorentzInner v w) ^ 2 := by
    have hv_pos : 0 < v 2 ^ 2 - (v 0 ^ 2 + v 1 ^ 2) := sub_pos.mpr hv2
    by_cases hv01 : v 0 ^ 2 + v 1 ^ 2 = 0
    · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      simp only [lorentzInner_apply, hv0, hv1]
      nlinarith [sq_nonneg (v 2 * w 0), sq_nonneg (v 2 * w 1)]
    · have hv01_pos : 0 < v 0 ^ 2 + v 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hv01)
      have hid2 :
          (v 0 ^ 2 + v 1 ^ 2) *
              ((lorentzInner v w) ^ 2 - (-lorentzInner v v) * (-lorentzInner w w)) =
            (v 2 * (v 0 * w 0 + v 1 * w 1) - w 2 * (v 0 ^ 2 + v 1 ^ 2)) ^ 2 +
              (v 2 ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) * (v 0 * w 1 - v 1 * w 0) ^ 2 := by
        simp only [lorentzInner_apply]; ring
      have h_rhs : 0 ≤ (v 2 * (v 0 * w 0 + v 1 * w 1) - w 2 * (v 0 ^ 2 + v 1 ^ 2)) ^ 2 +
          (v 2 ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) * (v 0 * w 1 - v 1 * w 0) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hv_pos.le (sq_nonneg _))
      have h_prod_nonneg :
          0 ≤ (v 0 ^ 2 + v 1 ^ 2) *
              ((lorentzInner v w) ^ 2 - (-lorentzInner v v) * (-lorentzInner w w)) :=
        hid2 ▸ h_rhs
      linarith [nonneg_of_mul_nonneg_right h_prod_nonneg hv01_pos]
  nlinarith

/-- **Hyperbolic angle** between two timelike vectors in the same timelike cone:
$\theta = \mathrm{arcosh}\!\left(\frac{-\langle v, w \rangle_L}{\|v\|_L \|w\|_L}\right)$. -/
def hyperbolicAngle (v w : 𝕃³) : ℝ :=
  Real.arcosh (-lorentzInner v w / (lorentzNorm v * lorentzNorm w))

/-- Definitional unfolding of `hyperbolicAngle`. -/
theorem hyperbolicAngle_def (v w : 𝕃³) :
    hyperbolicAngle v w = Real.arcosh (-lorentzInner v w / (lorentzNorm v * lorentzNorm w)) := rfl

/-- The hyperbolic angle between two timelike vectors in the same timelike cone is
nonnegative. -/
theorem hyperbolicAngle_nonneg {v w : 𝕃³}
    (hv : IsTimelikeVec3 v) (hw : IsTimelikeVec3 w) (hwc : w ∈ timelikeCone v) :
    0 ≤ hyperbolicAngle v w := by
  have hnv : 0 < lorentzNorm v := (lorentzNorm_pos_iff v).mpr hv.ne
  have hnw : 0 < lorentzNorm w := (lorentzNorm_pos_iff w).mpr hw.ne
  have hden : 0 < lorentzNorm v * lorentzNorm w := mul_pos hnv hnw
  have hrcs := reverseCauchySchwarz_lorentzInner hv hw hwc
  rw [hyperbolicAngle_def]
  exact Real.arcosh_nonneg ((one_le_div hden).mpr hrcs)

/-- Hyperbolic angle formula $\langle v, w \rangle_L = -\|v\|_L \|w\|_L \cosh \theta$ for
timelike vectors in the same timelike cone. -/
theorem lorentzInner_eq_neg_mul_cosh_hyperbolicAngle {v w : 𝕃³}
    (hv : IsTimelikeVec3 v) (hw : IsTimelikeVec3 w) (hwc : w ∈ timelikeCone v) :
    lorentzInner v w = -(lorentzNorm v * lorentzNorm w * Real.cosh (hyperbolicAngle v w)) := by
  have hnv : 0 < lorentzNorm v := (lorentzNorm_pos_iff v).mpr hv.ne
  have hnw : 0 < lorentzNorm w := (lorentzNorm_pos_iff w).mpr hw.ne
  have hden : 0 < lorentzNorm v * lorentzNorm w := mul_pos hnv hnw
  have hrcs := reverseCauchySchwarz_lorentzInner hv hw hwc
  have hge1 : 1 ≤ -lorentzInner v w / (lorentzNorm v * lorentzNorm w) := (one_le_div hden).mpr hrcs
  rw [hyperbolicAngle_def, Real.cosh_arcosh hge1]
  field_simp [hden.ne']

/-- A lightlike vector cannot be Lorentz-orthogonal to a timelike vector in $\mathbb{L}^3$. -/
theorem lorentzInner_ne_zero_of_isLightlike_of_isTimelike {a v : 𝕃³}
    (ha : IsLightlikeVec3 a) (hv : IsTimelikeVec3 v) : lorentzInner a v ≠ 0 := by
  intro horth
  have hlight : a 0 ^ 2 + a 1 ^ 2 = a 2 ^ 2 := by
    have := ha.1; rw [lorentzInner_apply] at this; linarith
  have ha2_ne : a 2 ≠ 0 := by
    intro h2
    have h01 : a 0 ^ 2 + a 1 ^ 2 = 0 := by rw [h2] at hlight; simpa using hlight
    have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    exact ha.2 (by ext i; fin_cases i <;> assumption)
  have hdot : a 0 * v 0 + a 1 * v 1 = a 2 * v 2 := by
    rw [lorentzInner_apply] at horth; linarith
  have hcs : (a 0 * v 0 + a 1 * v 1) ^ 2 ≤ (a 0 ^ 2 + a 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (a 0 * v 1 - a 1 * v 0)]
  rw [hdot, hlight, mul_pow] at hcs
  have hv_lt : lorentzInner v v < 0 := hv
  have hv_pos : v 0 ^ 2 + v 1 ^ 2 < v 2 ^ 2 := by
    rw [lorentzInner_apply] at hv_lt; linarith
  have hlt : a 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) < a 2 ^ 2 * v 2 ^ 2 :=
    mul_lt_mul_of_pos_left hv_pos (sq_pos_of_ne_zero ha2_ne)
  linarith

/-- Any non-spacelike vector orthogonal to a timelike vector in $\mathbb{L}^3$ must be $0$. -/
theorem eq_zero_of_isTimelike_of_lorentzInner_eq_zero_of_nonpos {a v : 𝕃³}
    (hv : IsTimelikeVec3 v) (horth : lorentzInner a v = 0) (ha : lorentzInner a a ≤ 0) :
    a = 0 := by
  rcases lt_or_eq_of_le ha with hlt | heq
  · exfalso
    have hv_lt : lorentzInner v v < 0 := hv
    have hv_pos : v 0 ^ 2 + v 1 ^ 2 < v 2 ^ 2 := by
      rw [lorentzInner_apply] at hv_lt; linarith
    have ha_pos : a 0 ^ 2 + a 1 ^ 2 < a 2 ^ 2 := by
      rw [lorentzInner_apply] at hlt; linarith
    have hdot : a 0 * v 0 + a 1 * v 1 = a 2 * v 2 := by
      rw [lorentzInner_apply] at horth; linarith
    have hcs : (a 0 * v 0 + a 1 * v 1) ^ 2 ≤ (a 0 ^ 2 + a 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (a 0 * v 1 - a 1 * v 0)]
    have hlt2 : (a 0 ^ 2 + a 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) < a 2 ^ 2 * v 2 ^ 2 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [hdot, mul_pow] at hcs
    linarith
  · by_contra ha0
    exact lorentzInner_ne_zero_of_isLightlike_of_isTimelike ⟨heq, ha0⟩ hv horth

/-- Lorentzian orthogonal complement
$U^\perp = \{w \in \mathbb{L}^3 \mid \forall u \in U, \langle u, w \rangle_L = 0\}$. -/
def lorentzOrthogonal (U : Submodule ℝ 𝕃³) : Submodule ℝ 𝕃³ :=
  lorentzBilin.orthogonal U

@[simp, grind =]
theorem mem_lorentzOrthogonal_iff (U : Submodule ℝ 𝕃³) (w : 𝕃³) :
    w ∈ lorentzOrthogonal U ↔ ∀ u ∈ U, lorentzInner u w = 0 := Iff.rfl

/-- A subspace $U \subseteq \mathbb{L}^3$ is **spacelike** if every nonzero vector in $U$ is
strictly spacelike: $\forall u \in U, u \ne 0 \to \langle u, u \rangle_L > 0$. -/
def IsSpacelikeSubspace (U : Submodule ℝ 𝕃³) : Prop :=
  ∀ u ∈ U, u ≠ 0 → 0 < lorentzInner u u

/-- A subspace $U \subseteq \mathbb{L}^3$ is **timelike** if it contains a timelike vector
($\exists u \in U, \langle u, u \rangle_L < 0$). -/
def IsTimelikeSubspace (U : Submodule ℝ 𝕃³) : Prop :=
  ∃ u ∈ U, lorentzInner u u < 0

/-- A subspace $U \subseteq \mathbb{L}^3$ is **lightlike** if the induced Lorentzian metric is
degenerate on $U$, i.e. $U \cap U^\perp \ne \{0\}$. -/
def IsLightlikeSubspace (U : Submodule ℝ 𝕃³) : Prop :=
  U ⊓ lorentzOrthogonal U ≠ ⊥

@[simp, grind =]
theorem isSpacelikeSubspace_iff (U : Submodule ℝ 𝕃³) :
    IsSpacelikeSubspace U ↔ ∀ u ∈ U, u ≠ 0 → 0 < lorentzInner u u := Iff.rfl

@[simp, grind =]
theorem isTimelikeSubspace_iff (U : Submodule ℝ 𝕃³) :
    IsTimelikeSubspace U ↔ ∃ u ∈ U, lorentzInner u u < 0 := Iff.rfl

@[simp, grind =]
theorem isLightlikeSubspace_iff (U : Submodule ℝ 𝕃³) :
    IsLightlikeSubspace U ↔ U ⊓ lorentzOrthogonal U ≠ ⊥ := Iff.rfl

/-- Every timelike subspace of $\mathbb{L}^3$ is non-degenerate (`U ⊓ lorentzOrthogonal U = ⊥`). -/
theorem inf_lorentzOrthogonal_eq_bot_of_isTimelikeSubspace {U : Submodule ℝ 𝕃³}
    (hU : IsTimelikeSubspace U) : U ⊓ lorentzOrthogonal U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxU, hxO⟩
  obtain ⟨v, hvU, hv_tl⟩ := hU
  have hvx : lorentzInner x v = 0 := by
    rw [lorentzInner_comm]; exact (mem_lorentzOrthogonal_iff U x).mp hxO v hvU
  have hxx : lorentzInner x x = 0 := (mem_lorentzOrthogonal_iff U x).mp hxO x hxU
  exact eq_zero_of_isTimelike_of_lorentzInner_eq_zero_of_nonpos hv_tl hvx hxx.le

/-- Every spacelike subspace of $\mathbb{L}^3$ is non-degenerate (`U ⊓ lorentzOrthogonal U = ⊥`). -/
theorem inf_lorentzOrthogonal_eq_bot_of_isSpacelikeSubspace {U : Submodule ℝ 𝕃³}
    (hU : IsSpacelikeSubspace U) : U ⊓ lorentzOrthogonal U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxU, hxO⟩
  by_contra hx0
  have hxx_pos := hU x hxU hx0
  have hxx_zero : lorentzInner x x = 0 := (mem_lorentzOrthogonal_iff U x).mp hxO x hxU
  linarith

/-- For any non-null vector $v \in \mathbb{L}^3$ ($\langle v, v \rangle_L \ne 0$),
$\mathbb{L}^3 = \langle v \rangle \oplus \langle v \rangle^\perp$. -/
theorem isCompl_span_lorentzOrthogonal {v : 𝕃³} (hv : lorentzInner v v ≠ 0) :
    IsCompl (Submodule.span ℝ {v}) (lorentzOrthogonal (Submodule.span ℝ {v})) :=
  LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := lorentzBilin) hv

/-- A nonzero vector $v \in \mathbb{L}^3$ is timelike iff $\langle v \rangle^\perp$ is
spacelike. -/
theorem isTimelikeVec3_iff_isSpacelikeSubspace_lorentzOrthogonal {v : 𝕃³} (hv0 : v ≠ 0) :
    IsTimelikeVec3 v ↔ IsSpacelikeSubspace (lorentzOrthogonal (Submodule.span ℝ {v})) := by
  constructor
  · intro hv u hu hu0
    have huv : lorentzInner u v = 0 := by
      rw [lorentzInner_comm]
      exact (mem_lorentzOrthogonal_iff _ u).mp hu v (Submodule.mem_span_singleton_self v)
    by_contra hle
    push Not at hle
    exact hu0 (eq_zero_of_isTimelike_of_lorentzInner_eq_zero_of_nonpos hv huv hle)
  · intro hsp
    by_contra hnot
    rw [isTimelikeVec3_iff, not_lt] at hnot
    rcases eq_or_lt_of_le hnot with h0 | hpos
    · have hv_orth : v ∈ lorentzOrthogonal (Submodule.span ℝ {v}) := by
        rw [mem_lorentzOrthogonal_iff]
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [lorentzInner_smul_left, ← h0, mul_zero]
      linarith [hsp v hv_orth hv0]
    · let u : 𝕃³ := ![-v 2 * v 0, -v 2 * v 1, -(v 0 ^ 2 + v 1 ^ 2)]
      have hv_sum : v 0 ^ 2 + v 1 ^ 2 > v 2 ^ 2 := by
        rw [lorentzInner_apply] at hpos; linarith
      have hu_orth : u ∈ lorentzOrthogonal (Submodule.span ℝ {v}) := by
        rw [mem_lorentzOrthogonal_iff]
        intro w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [lorentzInner_smul_left, lorentzInner_apply]
        dsimp [u]; ring
      have hu0 : u ≠ 0 := by
        intro hu_z
        have h2 := congr_fun hu_z 2
        simp [u] at h2
        have hv00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have hv11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        rw [hv00, hv11] at hv_sum
        nlinarith [sq_nonneg (v 2)]
      have huu_neg : lorentzInner u u < 0 := by
        have hcalc : lorentzInner u u = -(v 0 ^ 2 + v 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) := by
          rw [lorentzInner_apply]
          change (-v 2 * v 0) * (-v 2 * v 0) + (-v 2 * v 1) * (-v 2 * v 1) -
            (-(v 0 ^ 2 + v 1 ^ 2)) * (-(v 0 ^ 2 + v 1 ^ 2)) = _
          ring
        rw [hcalc]
        have h01_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 2)]
        nlinarith
      linarith [hsp u hu_orth hu0]

/-- A vector $v \in \mathbb{L}^3$ is spacelike iff $\langle v \rangle^\perp$ is timelike. -/
theorem isSpacelikeVec3_iff_isTimelikeSubspace_lorentzOrthogonal (v : 𝕃³) :
    IsSpacelikeVec3 v ↔ IsTimelikeSubspace (lorentzOrthogonal (Submodule.span ℝ {v})) := by
  constructor
  · rintro (hpos | rfl)
    · refine ⟨![-v 2 * v 0, -v 2 * v 1, -(v 0 ^ 2 + v 1 ^ 2)], ?_, ?_⟩
      · rw [mem_lorentzOrthogonal_iff]
        intro w hw
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [lorentzInner_smul_left, lorentzInner_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      · have hpos' : v 0 ^ 2 + v 1 ^ 2 > v 2 ^ 2 := by
          rw [lorentzInner_apply] at hpos; linarith
        have hcalc : lorentzInner ![-v 2 * v 0, -v 2 * v 1, -(v 0 ^ 2 + v 1 ^ 2)]
            ![-v 2 * v 0, -v 2 * v 1, -(v 0 ^ 2 + v 1 ^ 2)] =
            -(v 0 ^ 2 + v 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) := by
          rw [lorentzInner_apply]
          change (-v 2 * v 0) * (-v 2 * v 0) + (-v 2 * v 1) * (-v 2 * v 1) -
            (-(v 0 ^ 2 + v 1 ^ 2)) * (-(v 0 ^ 2 + v 1 ^ 2)) = _
          ring
        rw [hcalc]
        have h01_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 2)]
        nlinarith
    · refine ⟨![0, 0, 1], ?_, by simp⟩
      rw [mem_lorentzOrthogonal_iff]
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      simp
  · rintro ⟨u, hu, hu_tl⟩
    by_contra hnot
    rcases lt_trichotomy (lorentzInner v v) 0 with hv_tl | hv_zero | hv_pos
    · have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_tl
      have hsp := (isTimelikeVec3_iff_isSpacelikeSubspace_lorentzOrthogonal hv0).mp hv_tl
      have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_tl
      linarith [hsp u hu hu0]
    · by_cases hv0 : v = 0
      · exact hnot (Or.inr hv0)
      · have hdot : v 0 * u 0 + v 1 * u 1 = v 2 * u 2 := by
          have := (mem_lorentzOrthogonal_iff _ u).mp hu v (Submodule.mem_span_singleton_self v)
          rw [lorentzInner_apply] at this; linarith
        have hv_eq : v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 := by
          rw [lorentzInner_apply] at hv_zero; linarith
        have hu_lt : u 0 ^ 2 + u 1 ^ 2 < u 2 ^ 2 := by
          rw [lorentzInner_apply] at hu_tl; linarith
        have hcs : (v 0 * u 0 + v 1 * u 1) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
          nlinarith [sq_nonneg (v 0 * u 1 - v 1 * u 0)]
        have hv2_ne : v 2 ≠ 0 := fun h2 ↦ by
          have h01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by rw [h2] at hv_eq; simpa using hv_eq
          have hv00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
          have hv11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
          exact hv0 (by ext i; fin_cases i <;> assumption)
        have hlt2 : (v 0 ^ 2 + v 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) < v 2 ^ 2 * u 2 ^ 2 := by
          rw [hv_eq]
          exact mul_lt_mul_of_pos_left hu_lt (sq_pos_of_ne_zero hv2_ne)
        rw [hdot, mul_pow] at hcs
        linarith
    · exact hnot (Or.inl hv_pos)

/-- Characterization of spacelike subspaces by orthogonal-complement duality:
`U` is spacelike iff `U^⊥` is timelike. -/
theorem isSpacelikeSubspace_iff_isTimelikeSubspace_lorentzOrthogonal (U : Submodule ℝ 𝕃³) :
    IsSpacelikeSubspace U ↔ IsTimelikeSubspace (lorentzOrthogonal U) := by
  have hk : Module.finrank ℝ 𝕃³ = 3 := by simp
  have hfr_add : Module.finrank ℝ U + Module.finrank ℝ (lorentzOrthogonal U) = 3 := by
    have hfo := LinearMap.BilinForm.finrank_orthogonal nondegenerate_lorentzBilin U
    change Module.finrank ℝ (lorentzOrthogonal U) = Module.finrank ℝ 𝕃³ - Module.finrank ℝ U at hfo
    have hle : Module.finrank ℝ U ≤ Module.finrank ℝ 𝕃³ := Submodule.finrank_le U
    omega
  constructor
  · intro hU
    by_cases hU0 : Module.finrank ℝ U = 0
    · have hU_bot : U = ⊥ := Submodule.finrank_eq_zero.mp hU0
      rw [hU_bot]
      refine ⟨![0, 0, 1], fun u hu ↦ ?_, by simp⟩
      rw [Submodule.mem_bot] at hu
      rw [hu]; simp
    · by_cases hU1 : Module.finrank ℝ U = 1
      · obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hU1
        have hvU : (v : 𝕃³) ∈ U := v.2
        have hv0 : (v : 𝕃³) ≠ 0 := Subtype.coe_ne_coe.mpr hv.1
        have hU_span : U = Submodule.span ℝ {(v : 𝕃³)} := by
          refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
          intro x hxU
          obtain ⟨c, hc⟩ := hv.2 ⟨x, hxU⟩
          exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
        have hv_pos : 0 < lorentzInner (v : 𝕃³) (v : 𝕃³) := hU v hvU hv0
        rw [hU_span]
        exact (isSpacelikeVec3_iff_isTimelikeSubspace_lorentzOrthogonal (v : 𝕃³)).mp (Or.inl hv_pos)
      · have hle : Module.finrank ℝ U ≤ 3 := by
          have hle0 := Submodule.finrank_le U
          linarith [hk]
        have h2or3 : Module.finrank ℝ U = 2 ∨ Module.finrank ℝ U = 3 := by omega
        rcases h2or3 with hU2 | hU3
        · have hperp1 : Module.finrank ℝ (lorentzOrthogonal U) = 1 := by omega
          obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hperp1
          have hvP : (v : 𝕃³) ∈ lorentzOrthogonal U := v.2
          have hv0 : (v : 𝕃³) ≠ 0 := Subtype.coe_ne_coe.mpr hv.1
          have hP_span : lorentzOrthogonal U = Submodule.span ℝ {(v : 𝕃³)} := by
            refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP))
            intro x hxP
            obtain ⟨c, hc⟩ := hv.2 ⟨x, hxP⟩
            exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
          have hU_eq_perp : U = lorentzOrthogonal (Submodule.span ℝ {(v : 𝕃³)}) := by
            rw [← hP_span, lorentzOrthogonal, lorentzOrthogonal,
              LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_lorentzBilin
                isRefl_lorentzBilin]
          rw [hU_eq_perp] at hU
          have hv_tl : IsTimelikeVec3 (v : 𝕃³) :=
            (isTimelikeVec3_iff_isSpacelikeSubspace_lorentzOrthogonal hv0).mpr hU
          exact ⟨v, hvP, hv_tl⟩
        · exfalso
          have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
          rw [hU_top] at hU
          have hbad : 0 < lorentzInner ![0, 0, 1] ![0, 0, 1] :=
            hU ![0, 0, 1] trivial (fun h ↦ by have h2 := congr_fun h 2; norm_num at h2)
          simp at hbad
          linarith
  · intro hP
    have hU_eq : U = lorentzOrthogonal (lorentzOrthogonal U) := by
      rw [lorentzOrthogonal, lorentzOrthogonal,
        LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_lorentzBilin isRefl_lorentzBilin]
    rw [hU_eq]
    intro x hx hx0
    obtain ⟨v, hvP, hv_tl⟩ := hP
    have hxv : lorentzInner x v = 0 := by
      rw [lorentzInner_comm]; exact (mem_lorentzOrthogonal_iff _ x).mp hx v hvP
    by_contra hle
    push Not at hle
    exact hx0 (eq_zero_of_isTimelike_of_lorentzInner_eq_zero_of_nonpos hv_tl hxv hle)

/-- Characterization of timelike subspaces by orthogonal-complement duality:
`U` is timelike iff `U^⊥` is spacelike. -/
theorem isTimelikeSubspace_iff_isSpacelikeSubspace_lorentzOrthogonal (U : Submodule ℝ 𝕃³) :
    IsTimelikeSubspace U ↔ IsSpacelikeSubspace (lorentzOrthogonal U) := by
  have hinv : lorentzOrthogonal (lorentzOrthogonal U) = U := by
    rw [lorentzOrthogonal, lorentzOrthogonal,
      LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_lorentzBilin isRefl_lorentzBilin]
  simpa [hinv] using (isSpacelikeSubspace_iff_isTimelikeSubspace_lorentzOrthogonal
    (lorentzOrthogonal U)).symm

/-- Characterization of lightlike subspaces by orthogonal-complement duality:
`U` is lightlike iff `U^⊥` is lightlike. -/
theorem isLightlikeSubspace_iff_isLightlikeSubspace_lorentzOrthogonal (U : Submodule ℝ 𝕃³) :
    IsLightlikeSubspace U ↔ IsLightlikeSubspace (lorentzOrthogonal U) := by
  have hinv : lorentzOrthogonal (lorentzOrthogonal U) = U := by
    rw [lorentzOrthogonal, lorentzOrthogonal,
      LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_lorentzBilin isRefl_lorentzBilin]
  simp only [isLightlikeSubspace_iff, hinv, inf_comm]

end LorentzMinkowski3

end Papers.arxiv_2308_05499

end
