module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.VortexFilament.Defs
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ambient Geometry, Schrödinger Map, and Vortex Filament Equation

This module formalizes the Euclidean $\mathbb{R}^3$ and Minkowski $\mathbb{R}^{2,1}$ ambient
geometries, the rigid frame groups $\mathrm{SO}(3)$ and $\mathrm{SO}^+(1,2)$, the smooth
Schrödinger map equation (SME) onto $\mathbb{S}^2$ and $\mathbb{H}^2$ with target conservation
laws, the Euclidean and Minkowski vortex filament equations (VFE), bridges to canonical upstream
hyperboloid and vortex-filament carriers, and explicit smooth benchmark solutions (straight line,
circle, circular helix, and hyperbola) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.01611».euclidTripleProduct`,
  `Papers.«arxiv-2311.01611».mem_specialOrthogonalGroup_fin3_iff`,
  `Papers.«arxiv-2311.01611».mem_specialOrthogonalGroup_fin3_iff_transpose_mul`
* `Papers.«arxiv-2311.01611».toLp_mem_sphere_iff`,
  `Papers.«arxiv-2311.01611».row_zero_toLp_mem_sphere`,
  `Papers.«arxiv-2311.01611».dotProduct_vecMul_of_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2311.01611».euclidTripleProduct_vecMul_of_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2311.01611».crossProduct_vecMul_of_mem_specialOrthogonalGroup`
* `Papers.«arxiv-2311.01611».minkowskiMetric`, `Papers.«arxiv-2311.01611».minkowskiDot`,
  `Papers.«arxiv-2311.01611».minkowskiCross`, `Papers.«arxiv-2311.01611».minkowskiTripleProduct`,
  `Papers.«arxiv-2311.01611».hyperbolicSheet2`, `Papers.«arxiv-2311.01611».toMinkowskiSplit`,
  `Papers.«arxiv-2311.01611».IsSO12`
* `Papers.«arxiv-2311.01611».IsEuclideanSME`, `Papers.«arxiv-2311.01611».IsMinkowskiSME`,
  `Papers.«arxiv-2311.01611».hasDerivAt_dotProduct_fin3`,
  `Papers.«arxiv-2311.01611».hasDerivAt_minkowskiDot`,
  `Papers.«arxiv-2311.01611».IsEuclideanVFE`, `Papers.«arxiv-2311.01611».IsMinkowskiVFE`,
  `Papers.«arxiv-2311.01611».isEuclideanSME_iff_satisfiesSchrodingerMap`,
  `Papers.«arxiv-2311.01611».IsEuclideanVFE.satisfiesBinormalFlow`
* `Papers.«arxiv-2311.01611».straightLine_isEuclideanVFE`,
  `Papers.«arxiv-2311.01611».straightLine_isMinkowskiVFE`,
  `Papers.«arxiv-2311.01611».unitCircle_isEuclideanVFE`,
  `Papers.«arxiv-2311.01611».circularHelix_isEuclideanVFE`,
  `Papers.«arxiv-2311.01611».circularHelix_isArclengthParametrized`,
  `Papers.«arxiv-2311.01611».hyperbola_isMinkowskiVFE`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Section 1: Euclidean and Minkowski vortex filament
  and Schrödinger map equations, conservation of $\mathbb{S}^2$ and $\mathbb{H}^2$ targets, and
  explicit smooth solutions (straight line, circle, helix, and hyperbolic curve).
-/

public section

namespace Papers.arxiv_2311_01611

open scoped Matrix

/-! ### Euclidean 3-space geometry and `SO(3)` -/

/-- The Euclidean scalar triple product $(\mathbf{u} \times \mathbf{v}) \cdot \mathbf{w}$. -/
def euclidTripleProduct (u v w : Fin 3 → ℝ) : ℝ := (u ⨯₃ v) ⬝ᵥ w

/-- Unfolding formula for `euclidTripleProduct`. -/
theorem euclidTripleProduct_def (u v w : Fin 3 → ℝ) :
    euclidTripleProduct u v w = (u ⨯₃ v) ⬝ᵥ w := by rfl

/-- The Euclidean triple product equals $\det[\mathbf{u}, \mathbf{v}, \mathbf{w}]$. -/
theorem euclidTripleProduct_eq_det (u v w : Fin 3 → ℝ) :
    euclidTripleProduct u v w = Matrix.det (Matrix.of ![u, v, w]) := by
  rw [euclidTripleProduct_def, Matrix.vec3_dotProduct, cross_apply, Matrix.det_fin_three]
  simp; ring

/-- Characterization of $R \in \mathrm{SO}(3)$ via $R R^\top = 1$ and $\det R = 1$. -/
theorem mem_specialOrthogonalGroup_fin3_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ R * Rᵀ = 1 ∧ R.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

/-- Characterization of $R \in \mathrm{SO}(3)$ via $R^\top R = 1$ and $\det R = 1$. -/
theorem mem_specialOrthogonalGroup_fin3_iff_transpose_mul (R : Matrix (Fin 3) (Fin 3) ℝ) :
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ Rᵀ * R = 1 ∧ R.det = 1 := by
  rw [mem_specialOrthogonalGroup_fin3_iff, mul_eq_one_comm]

/-- A vector in $\mathbb{R}^3$ maps to the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ via
`WithLp.toLp 2` if and only if its Euclidean dot product with itself equals $1$. -/
theorem toLp_mem_sphere_iff {v : Fin 3 → ℝ} :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v ⬝ᵥ v = 1 := by
  rw [mem_sphere_zero_iff_norm, ← VortexFilament.norm_sq_toLp_real]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  have hnn : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
  nlinarith

/-- Row $0$ of any matrix $F \in \mathrm{SO}(3)$ lies on the canonical unit sphere
$\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem row_zero_toLp_mem_sphere {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    WithLp.toLp 2 (F 0) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [toLp_mem_sphere_iff, Matrix.vec3_dotProduct]
  have h00 := congr_fun (congr_fun (((mem_specialOrthogonalGroup_fin3_iff F).mp hF).1) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at h00
  exact h00

/-- Right multiplication of row vectors by $F \in \mathrm{SO}(3)$ preserves the Euclidean dot
product. -/
theorem dotProduct_vecMul_of_mem_specialOrthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (u ᵥ* F) ⬝ᵥ (v ᵥ* F) = u ⬝ᵥ v := by
  rw [← Matrix.mulVec_transpose F v, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ((mem_specialOrthogonalGroup_fin3_iff F).mp hF).1, Matrix.vecMul_one]

/-- Right multiplication of row vectors by $F \in \mathrm{SO}(3)$ preserves the Euclidean scalar
triple product. -/
theorem euclidTripleProduct_vecMul_of_mem_specialOrthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v w : Fin 3 → ℝ) :
    euclidTripleProduct (u ᵥ* F) (v ᵥ* F) (w ᵥ* F) = euclidTripleProduct u v w := by
  rw [euclidTripleProduct_eq_det, euclidTripleProduct_eq_det]
  have hmat : Matrix.of ![u ᵥ* F, v ᵥ* F, w ᵥ* F] = Matrix.of ![u, v, w] * F := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hmat, Matrix.det_mul, ((mem_specialOrthogonalGroup_fin3_iff F).mp hF).2, mul_one]

/-- Right multiplication of row vectors by $F \in \mathrm{SO}(3)$ is equivariant with respect to
the Euclidean cross product. -/
theorem crossProduct_vecMul_of_mem_specialOrthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (u ᵥ* F) ⨯₃ (v ᵥ* F) = (u ⨯₃ v) ᵥ* F := by
  have hdot : ∀ w : Fin 3 → ℝ,
      ((u ᵥ* F) ⨯₃ (v ᵥ* F)) ⬝ᵥ (w ᵥ* F) = ((u ⨯₃ v) ᵥ* F) ⬝ᵥ (w ᵥ* F) := fun w ↦ by
    rw [← euclidTripleProduct_def, euclidTripleProduct_vecMul_of_mem_specialOrthogonalGroup hF,
      euclidTripleProduct_def, dotProduct_vecMul_of_mem_specialOrthogonalGroup hF]
  ext j
  have hw := hdot (Pi.single j (1 : ℝ) ᵥ* Fᵀ)
  rw [Matrix.vecMul_vecMul, ((mem_specialOrthogonalGroup_fin3_iff_transpose_mul F).mp hF).1,
    Matrix.vecMul_one, dotProduct_single, dotProduct_single, mul_one, mul_one] at hw
  exact hw

/-! ### Minkowski `(2+1)`-space geometry in signature `(+1, -1, -1)`, `TauCeti` bridge, and
`SO⁺(1,2)` -/

/-- The Minkowski metric tensor $\eta = \mathrm{diag}(1, -1, -1)$ on $\mathbb{R}^{2,1}$. -/
def minkowskiMetric : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]

/-- Unfolding formula for `minkowskiMetric`. -/
theorem minkowskiMetric_def : minkowskiMetric = Matrix.diagonal ![1, -1, -1] := by rfl

@[simp, grind =] lemma minkowskiMetric_apply_zero : minkowskiMetric 0 0 = 1 := by rfl
@[simp, grind =] lemma minkowskiMetric_apply_one : minkowskiMetric 1 1 = -1 := by rfl
@[simp, grind =] lemma minkowskiMetric_apply_two : minkowskiMetric 2 2 = -1 := by rfl

@[simp, grind =] lemma minkowskiMetric_mul_self : minkowskiMetric * minkowskiMetric = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric_def]

@[simp, grind =] lemma minkowskiMetric_transpose : minkowskiMetricᵀ = minkowskiMetric := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric_def]

@[simp, grind =] lemma minkowskiMetric_det : minkowskiMetric.det = 1 := by
  rw [minkowskiMetric_def, Matrix.det_diagonal]; simp [Fin.prod_univ_three]

/-- The Minkowski bilinear form $\mathbf{u} \circ_- \mathbf{v} = u_0 v_0 - u_1 v_1 - u_2 v_2$ in
signature $(+1, -1, -1)$. -/
def minkowskiDot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1 - u 2 * v 2

/-- Unfolding formula for `minkowskiDot`. -/
theorem minkowskiDot_def (u v : Fin 3 → ℝ) :
    minkowskiDot u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 := by rfl

/-- Representation of `minkowskiDot` via `minkowskiMetric`. -/
theorem minkowskiDot_eq_dotProduct_mulVec (u v : Fin 3 → ℝ) :
    minkowskiDot u v = u ⬝ᵥ (minkowskiMetric *ᵥ v) := by
  rw [minkowskiDot_def, Matrix.vec3_dotProduct]
  simp [minkowskiMetric_def, Matrix.mulVec_diagonal]; ring

@[grind =] lemma minkowskiDot_comm (u v : Fin 3 → ℝ) : minkowskiDot u v = minkowskiDot v u := by
  rw [minkowskiDot_def, minkowskiDot_def]; ring

@[simp, grind =] lemma minkowskiDot_add_left (u v w : Fin 3 → ℝ) :
    minkowskiDot (u + v) w = minkowskiDot u w + minkowskiDot v w := by
  simp only [minkowskiDot_def, Pi.add_apply]; ring
@[simp, grind =] lemma minkowskiDot_add_right (u v w : Fin 3 → ℝ) :
    minkowskiDot u (v + w) = minkowskiDot u v + minkowskiDot u w := by
  simp only [minkowskiDot_def, Pi.add_apply]; ring
@[simp, grind =] lemma minkowskiDot_sub_left (u v w : Fin 3 → ℝ) :
    minkowskiDot (u - v) w = minkowskiDot u w - minkowskiDot v w := by
  simp only [minkowskiDot_def, Pi.sub_apply]; ring
@[simp, grind =] lemma minkowskiDot_sub_right (u v w : Fin 3 → ℝ) :
    minkowskiDot u (v - w) = minkowskiDot u v - minkowskiDot u w := by
  simp only [minkowskiDot_def, Pi.sub_apply]; ring
@[simp, grind =] lemma minkowskiDot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowskiDot (c • u) v = c * minkowskiDot u v := by
  simp only [minkowskiDot_def, Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] lemma minkowskiDot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowskiDot u (c • v) = c * minkowskiDot u v := by
  simp only [minkowskiDot_def, Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] lemma minkowskiDot_neg_left (u v : Fin 3 → ℝ) :
    minkowskiDot (-u) v = -minkowskiDot u v := by
  simp only [minkowskiDot_def, Pi.neg_apply]; ring
@[simp, grind =] lemma minkowskiDot_neg_right (u v : Fin 3 → ℝ) :
    minkowskiDot u (-v) = -minkowskiDot u v := by
  simp only [minkowskiDot_def, Pi.neg_apply]; ring
@[simp, grind =] lemma minkowskiDot_zero_left (v : Fin 3 → ℝ) : minkowskiDot 0 v = 0 := by
  simp only [minkowskiDot_def, Pi.zero_apply, zero_mul, sub_zero]
@[simp, grind =] lemma minkowskiDot_zero_right (u : Fin 3 → ℝ) : minkowskiDot u 0 = 0 := by
  simp only [minkowskiDot_def, Pi.zero_apply, mul_zero, sub_zero]

/-- The Minkowski cross product $\mathbf{u} \wedge_- \mathbf{v}$ in signature $(+1, -1, -1)$,
characterized by $(\mathbf{u} \wedge_- \mathbf{v}) \circ_- \mathbf{w} =
\det[\mathbf{u}, \mathbf{v}, \mathbf{w}]$. -/
def minkowskiCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 0 * v 2 - u 2 * v 0, u 1 * v 0 - u 0 * v 1]

/-- Unfolding formula for `minkowskiCross`. -/
theorem minkowskiCross_def (u v : Fin 3 → ℝ) :
    minkowskiCross u v =
      ![u 1 * v 2 - u 2 * v 1, u 0 * v 2 - u 2 * v 0, u 1 * v 0 - u 0 * v 1] := by rfl

@[simp, grind =] lemma minkowskiCross_apply_zero (u v : Fin 3 → ℝ) :
    minkowskiCross u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl
@[simp, grind =] lemma minkowskiCross_apply_one (u v : Fin 3 → ℝ) :
    minkowskiCross u v 1 = u 0 * v 2 - u 2 * v 0 := by rfl
@[simp, grind =] lemma minkowskiCross_apply_two (u v : Fin 3 → ℝ) :
    minkowskiCross u v 2 = u 1 * v 0 - u 0 * v 1 := by rfl
@[simp, grind =] lemma minkowskiCross_self (u : Fin 3 → ℝ) : minkowskiCross u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring
lemma minkowskiCross_anticomm (u v : Fin 3 → ℝ) : minkowskiCross u v = -minkowskiCross v u := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_zero_left (v : Fin 3 → ℝ) : minkowskiCross 0 v = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] lemma minkowskiCross_zero_right (u : Fin 3 → ℝ) : minkowskiCross u 0 = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] lemma minkowskiCross_add_left (u v w : Fin 3 → ℝ) :
    minkowskiCross (u + v) w = minkowskiCross u w + minkowskiCross v w := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_add_right (u v w : Fin 3 → ℝ) :
    minkowskiCross u (v + w) = minkowskiCross u v + minkowskiCross u w := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_sub_left (u v w : Fin 3 → ℝ) :
    minkowskiCross (u - v) w = minkowskiCross u w - minkowskiCross v w := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_sub_right (u v w : Fin 3 → ℝ) :
    minkowskiCross u (v - w) = minkowskiCross u v - minkowskiCross u w := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowskiCross (c • u) v = c • minkowskiCross u v := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowskiCross u (c • v) = c • minkowskiCross u v := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_neg_left (u v : Fin 3 → ℝ) :
    minkowskiCross (-u) v = -minkowskiCross u v := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] lemma minkowskiCross_neg_right (u v : Fin 3 → ℝ) :
    minkowskiCross u (-v) = -minkowskiCross u v := by
  ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] lemma minkowskiDot_minkowskiCross_self_left (u v : Fin 3 → ℝ) :
    minkowskiDot u (minkowskiCross u v) = 0 := by
  rw [minkowskiDot_def]
  simp only [minkowskiCross_apply_zero, minkowskiCross_apply_one, minkowskiCross_apply_two]; ring

@[simp, grind =] lemma minkowskiDot_minkowskiCross_self_right (u v : Fin 3 → ℝ) :
    minkowskiDot v (minkowskiCross u v) = 0 := by
  rw [minkowskiDot_def]
  simp only [minkowskiCross_apply_zero, minkowskiCross_apply_one, minkowskiCross_apply_two]; ring

/-- The Minkowski scalar triple product $(\mathbf{u} \wedge_- \mathbf{v}) \circ_- \mathbf{w}$. -/
def minkowskiTripleProduct (u v w : Fin 3 → ℝ) : ℝ := minkowskiDot (minkowskiCross u v) w

/-- Unfolding formula for `minkowskiTripleProduct`. -/
theorem minkowskiTripleProduct_def (u v w : Fin 3 → ℝ) :
    minkowskiTripleProduct u v w = minkowskiDot (minkowskiCross u v) w := by rfl

/-- The Minkowski scalar triple product equals the determinant of the $3 \times 3$ matrix with
rows `u`, `v`, `w`. -/
theorem minkowskiTripleProduct_eq_det (u v w : Fin 3 → ℝ) :
    minkowskiTripleProduct u v w = Matrix.det (Matrix.of ![u, v, w]) := by
  rw [minkowskiTripleProduct_def, minkowskiDot_def, Matrix.det_fin_three]
  simp [minkowskiCross_apply_zero, minkowskiCross_apply_one, minkowskiCross_apply_two]; ring

/-- The upper sheet $\mathbb{H}^2 = \{v \in \mathbb{R}^{2,1} \mid v \circ_- v = 1,\; v_0 > 0\}$
of the two-sheeted hyperboloid in signature $(+1, -1, -1)$. -/
def hyperbolicSheet2 : Set (Fin 3 → ℝ) := {v | minkowskiDot v v = 1 ∧ 0 < v 0}

/-- Unfolding formula for `hyperbolicSheet2`. -/
theorem hyperbolicSheet2_def : hyperbolicSheet2 = {v | minkowskiDot v v = 1 ∧ 0 < v 0} := by rfl

@[simp, grind =] lemma mem_hyperbolicSheet2_iff {v : Fin 3 → ℝ} :
    v ∈ hyperbolicSheet2 ↔ minkowskiDot v v = 1 ∧ 0 < v 0 := Iff.rfl

/-- Canonical linear-isometric splitting $v \mapsto (v_0, (v_1, v_2))$ from `Fin 3 → ℝ` to
`ℝ × EuclideanSpace ℝ (Fin 2)` bridging to `TauCeti.hyperboloid`. -/
noncomputable def toMinkowskiSplit (v : Fin 3 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (v 0, WithLp.toLp 2 ![v 1, v 2])

/-- Unfolding formula for `toMinkowskiSplit`. -/
theorem toMinkowskiSplit_def (v : Fin 3 → ℝ) :
    toMinkowskiSplit v = (v 0, WithLp.toLp 2 ![v 1, v 2]) := by rfl

@[simp, grind =] lemma toMinkowskiSplit_fst (v : Fin 3 → ℝ) : (toMinkowskiSplit v).1 = v 0 := by
  rfl
@[simp, grind =] lemma toMinkowskiSplit_snd (v : Fin 3 → ℝ) :
    (toMinkowskiSplit v).2 = WithLp.toLp 2 ![v 1, v 2] := by rfl

/-- Compatibility between `TauCeti.minkowskiNormSq` and `minkowskiDot v v`. -/
@[simp, grind =] theorem minkowskiNormSq_toMinkowskiSplit (v : Fin 3 → ℝ) :
    TauCeti.minkowskiNormSq (toMinkowskiSplit v) = minkowskiDot v v := by
  rw [TauCeti.minkowskiNormSq_def, toMinkowskiSplit_fst, toMinkowskiSplit_snd,
    VortexFilament.norm_sq_toLp_real, minkowskiDot_def]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Compatibility between `TauCeti.lorentzForm` and `-minkowskiDot u v`. -/
@[grind =] theorem lorentzForm_toMinkowskiSplit (u v : Fin 3 → ℝ) :
    TauCeti.lorentzForm (toMinkowskiSplit u) (toMinkowskiSplit v) = -minkowskiDot u v := by
  rw [TauCeti.lorentzForm_apply, toMinkowskiSplit_fst, toMinkowskiSplit_fst,
    toMinkowskiSplit_snd, toMinkowskiSplit_snd, minkowskiDot_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Membership in `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` under `toMinkowskiSplit` is
equivalent to membership in `hyperbolicSheet2`. -/
@[grind =] theorem toMinkowskiSplit_mem_hyperboloid_iff {v : Fin 3 → ℝ} :
    toMinkowskiSplit v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) ↔
      v ∈ hyperbolicSheet2 := by
  rw [TauCeti.mem_hyperboloid, toMinkowskiSplit_fst, minkowskiNormSq_toMinkowskiSplit,
    mem_hyperbolicSheet2_iff, and_comm]

/-- A $3 \times 3$ real matrix belongs to the orthochronous Lorentz group $\mathrm{SO}^+(1,2)$ if
$L \eta L^\top = \eta$, $\det L = 1$, and $L_{0,0} > 0$. -/
def IsSO12 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  L * minkowskiMetric * Lᵀ = minkowskiMetric ∧ L.det = 1 ∧ 0 < L 0 0

/-- Defining equivalence for `IsSO12`. -/
theorem isSO12_def (L : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO12 L ↔ L * minkowskiMetric * Lᵀ = minkowskiMetric ∧ L.det = 1 ∧ 0 < L 0 0 := Iff.rfl

/-- Characterization of $\mathrm{SO}^+(1,2)$ via $L^\top \eta L = \eta$, $\det L = 1$, and
$L_{0,0} > 0$. -/
theorem isSO12_iff_transpose_mul (L : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO12 L ↔ Lᵀ * minkowskiMetric * L = minkowskiMetric ∧ L.det = 1 ∧ 0 < L 0 0 := by
  have h1 : L * minkowskiMetric * Lᵀ = minkowskiMetric ↔
      L * (minkowskiMetric * Lᵀ * minkowskiMetric) = 1 :=
    ⟨fun h ↦ by simp only [← Matrix.mul_assoc, h, minkowskiMetric_mul_self], fun h ↦ by
      calc L * minkowskiMetric * Lᵀ
          = L * (minkowskiMetric * Lᵀ * minkowskiMetric) * minkowskiMetric := by
              simp only [Matrix.mul_assoc, minkowskiMetric_mul_self, Matrix.mul_one]
        _ = minkowskiMetric := by rw [h, Matrix.one_mul]⟩
  have h2 : Lᵀ * minkowskiMetric * L = minkowskiMetric ↔
      (minkowskiMetric * Lᵀ * minkowskiMetric) * L = 1 :=
    ⟨fun h ↦ by simp only [Matrix.mul_assoc, h, minkowskiMetric_mul_self], fun h ↦ by
      calc Lᵀ * minkowskiMetric * L
          = minkowskiMetric * ((minkowskiMetric * Lᵀ * minkowskiMetric) * L) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc minkowskiMetric minkowskiMetric,
                minkowskiMetric_mul_self, Matrix.one_mul]
        _ = minkowskiMetric := by rw [h, Matrix.mul_one]⟩
  rw [isSO12_def, h1, h2, mul_eq_one_comm]

/-- The identity matrix lies in $\mathrm{SO}^+(1,2)$. -/
theorem isSO12_one : IsSO12 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [isSO12_def]

private lemma minkowski_entry_zero_zero_pos_mul {L M : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L * minkowskiMetric * Lᵀ = minkowskiMetric) (hL0 : 0 < L 0 0)
    (hM : Mᵀ * minkowskiMetric * M = minkowskiMetric) (hM0 : 0 < M 0 0) :
    0 < (L * M) 0 0 := by
  have hLrow : (L 0 1) ^ 2 + (L 0 2) ^ 2 = (L 0 0) ^ 2 - 1 := by
    have h00 := congr_fun (congr_fun hL 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetric_def,
      Matrix.diagonal_apply, Fin.sum_univ_three] at h00
    norm_num at h00; linarith
  have hMcol : (M 1 0) ^ 2 + (M 2 0) ^ 2 = (M 0 0) ^ 2 - 1 := by
    have h00 := congr_fun (congr_fun hM 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetric_def,
      Matrix.diagonal_apply, Fin.sum_univ_three] at h00
    norm_num at h00; linarith
  have hcs : (L 0 1 * M 1 0 + L 0 2 * M 2 0) ^ 2 ≤
      ((L 0 1) ^ 2 + (L 0 2) ^ 2) * ((M 1 0) ^ 2 + (M 2 0) ^ 2) := by
    nlinarith [sq_nonneg (L 0 1 * M 2 0 - L 0 2 * M 1 0)]
  have hstrict : (L 0 1 * M 1 0 + L 0 2 * M 2 0) ^ 2 < (L 0 0 * M 0 0) ^ 2 := by
    refine lt_of_le_of_lt hcs ?_
    rw [hLrow, hMcol]
    nlinarith [sq_nonneg (L 0 1), sq_nonneg (L 0 2), sq_nonneg (M 1 0), sq_nonneg (M 2 0)]
  have hpos : 0 < L 0 0 * M 0 0 := mul_pos hL0 hM0
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  nlinarith

/-- Closure of $\mathrm{SO}^+(1,2)$ under matrix multiplication. -/
theorem IsSO12.mul {L M : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L) (hM : IsSO12 M) :
    IsSO12 (L * M) := by
  refine ⟨?_, by rw [Matrix.det_mul, hL.2.1, hM.2.1, mul_one],
    minkowski_entry_zero_zero_pos_mul hL.1 hL.2.2 ((isSO12_iff_transpose_mul M).mp hM).1 hM.2.2⟩
  calc L * M * minkowskiMetric * (L * M)ᵀ
      = L * (M * minkowskiMetric * Mᵀ) * Lᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = minkowskiMetric := by rw [hM.1, hL.1]

/-- Closure of $\mathrm{SO}^+(1,2)$ under the Lorentz inverse $\eta L^\top \eta$. -/
theorem IsSO12.lorentzInv {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L) :
    IsSO12 (minkowskiMetric * Lᵀ * minkowskiMetric) := by
  have hLt := ((isSO12_iff_transpose_mul L).mp hL).1
  refine ⟨?_, ?_, ?_⟩
  · calc (minkowskiMetric * Lᵀ * minkowskiMetric) * minkowskiMetric *
            (minkowskiMetric * Lᵀ * minkowskiMetric)ᵀ
        = minkowskiMetric * (Lᵀ * (minkowskiMetric * minkowskiMetric) *
            minkowskiMetric * L) * minkowskiMetric := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              minkowskiMetric_transpose, Matrix.mul_assoc]
      _ = minkowskiMetric := by
            rw [minkowskiMetric_mul_self, Matrix.mul_one, hLt, minkowskiMetric_mul_self,
              Matrix.one_mul]
  · simp only [Matrix.det_mul, Matrix.det_transpose, minkowskiMetric_det, hL.2.1, mul_one]
  · have h00 : (minkowskiMetric * Lᵀ * minkowskiMetric) 0 0 = L 0 0 := by
      simp [minkowskiMetric_def, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h00]; exact hL.2.2

/-- The Lorentz inverse $\eta L^\top \eta$ is a left inverse of $L \in \mathrm{SO}^+(1,2)$. -/
theorem IsSO12.lorentzInv_mul {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L) :
    (minkowskiMetric * Lᵀ * minkowskiMetric) * L = 1 := by
  calc (minkowskiMetric * Lᵀ * minkowskiMetric) * L
      = minkowskiMetric * (Lᵀ * minkowskiMetric * L) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [((isSO12_iff_transpose_mul L).mp hL).1, minkowskiMetric_mul_self]

/-- The Lorentz inverse $\eta L^\top \eta$ is a right inverse of $L \in \mathrm{SO}^+(1,2)$. -/
theorem IsSO12.mul_lorentzInv {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L) :
    L * (minkowskiMetric * Lᵀ * minkowskiMetric) = 1 :=
  mul_eq_one_comm.mp hL.lorentzInv_mul

/-- Row $0$ of any matrix $L \in \mathrm{SO}^+(1,2)$ lies on the upper hyperbolic sheet
$\mathbb{H}^2$. -/
theorem IsSO12.row_zero_mem_hyperbolicSheet2 {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L) :
    L 0 ∈ hyperbolicSheet2 := by
  refine ⟨?_, hL.2.2⟩
  rw [minkowskiDot_def]
  have h00 := congr_fun (congr_fun hL.1 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetric_def, Matrix.diagonal_apply,
    Fin.sum_univ_three] at h00
  norm_num at h00; linarith

/-- Row $0$ of any matrix $L \in \mathrm{SO}^+(1,2)$ maps into `TauCeti.hyperboloid` under
`toMinkowskiSplit`. -/
theorem IsSO12.row_zero_toMinkowskiSplit_mem_hyperboloid {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsSO12 L) :
    toMinkowskiSplit (L 0) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  toMinkowskiSplit_mem_hyperboloid_iff.mpr hL.row_zero_mem_hyperbolicSheet2

/-- Right multiplication of row vectors by $L \in \mathrm{SO}^+(1,2)$ preserves `minkowskiDot`. -/
theorem IsSO12.minkowskiDot_vecMul {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L)
    (u v : Fin 3 → ℝ) :
    minkowskiDot (u ᵥ* L) (v ᵥ* L) = minkowskiDot u v := by
  rw [minkowskiDot_eq_dotProduct_mulVec, minkowskiDot_eq_dotProduct_mulVec,
    ← Matrix.mulVec_transpose L v, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hL.1, ← Matrix.dotProduct_mulVec]

/-- Right multiplication of row vectors by $L \in \mathrm{SO}^+(1,2)$ preserves
`minkowskiTripleProduct`. -/
theorem IsSO12.minkowskiTripleProduct_vecMul {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L)
    (u v w : Fin 3 → ℝ) :
    minkowskiTripleProduct (u ᵥ* L) (v ᵥ* L) (w ᵥ* L) = minkowskiTripleProduct u v w := by
  rw [minkowskiTripleProduct_eq_det, minkowskiTripleProduct_eq_det]
  have hmat : Matrix.of ![u ᵥ* L, v ᵥ* L, w ᵥ* L] = Matrix.of ![u, v, w] * L := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hmat, Matrix.det_mul, hL.2.1, mul_one]

/-- Right multiplication of row vectors by $L \in \mathrm{SO}^+(1,2)$ is equivariant with respect
to `minkowskiCross`. -/
theorem IsSO12.minkowskiCross_vecMul {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsSO12 L)
    (u v : Fin 3 → ℝ) :
    minkowskiCross (u ᵥ* L) (v ᵥ* L) = minkowskiCross u v ᵥ* L := by
  have hdot : ∀ w : Fin 3 → ℝ,
      minkowskiDot (minkowskiCross (u ᵥ* L) (v ᵥ* L)) (w ᵥ* L) =
        minkowskiDot (minkowskiCross u v ᵥ* L) (w ᵥ* L) := fun w ↦ by
    rw [← minkowskiTripleProduct_def, hL.minkowskiTripleProduct_vecMul, minkowskiTripleProduct_def,
      hL.minkowskiDot_vecMul]
  ext j
  have hw := hdot
    ((Pi.single j (1 : ℝ) ᵥ* minkowskiMetric) ᵥ* (minkowskiMetric * Lᵀ * minkowskiMetric))
  rw [Matrix.vecMul_vecMul, hL.lorentzInv_mul, Matrix.vecMul_one] at hw
  have hsingle : ∀ z : Fin 3 → ℝ,
      minkowskiDot z (Pi.single j (1 : ℝ) ᵥ* minkowskiMetric) = z j := fun z ↦ by
    fin_cases j <;> simp [minkowskiDot_def, minkowskiMetric_def]
  simpa only [hsingle] using hw

/-! ### Smooth Schrödinger map equation, vortex filament equation, and conservation laws -/

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun τ ↦ (![f₀ τ, f₁ τ, f₂ τ] : Fin 3 → ℝ)) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

/-- Smooth Euclidean Schrödinger map $\partial_t T = T \times \partial_{ss} T$. -/
def IsEuclideanSME (T : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  (∀ s t, DifferentiableAt ℝ (T s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ T s' t) s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ T u t) s') s) ∧
  ∀ s t, deriv (T s) t = T s t ⨯₃ deriv (fun s' ↦ deriv (fun u ↦ T u t) s') s

/-- Defining equivalence for `IsEuclideanSME`. -/
theorem isEuclideanSME_def (T : ℝ → ℝ → Fin 3 → ℝ) :
    IsEuclideanSME T ↔
      (∀ s t, DifferentiableAt ℝ (T s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ T s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ T u t) s') s) ∧
      ∀ s t, deriv (T s) t = T s t ⨯₃ deriv (fun s' ↦ deriv (fun u ↦ T u t) s') s := Iff.rfl

/-- Smooth hyperbolic Schrödinger map $\partial_t T = T \wedge_- \partial_{ss} T$. -/
def IsMinkowskiSME (T : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  (∀ s t, DifferentiableAt ℝ (T s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ T s' t) s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ T u t) s') s) ∧
  ∀ s t, deriv (T s) t = minkowskiCross (T s t) (deriv (fun s' ↦ deriv (fun u ↦ T u t) s') s)

/-- Defining equivalence for `IsMinkowskiSME`. -/
theorem isMinkowskiSME_def (T : ℝ → ℝ → Fin 3 → ℝ) :
    IsMinkowskiSME T ↔
      (∀ s t, DifferentiableAt ℝ (T s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ T s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ T u t) s') s) ∧
      ∀ s t, deriv (T s) t =
        minkowskiCross (T s t) (deriv (fun s' ↦ deriv (fun u ↦ T u t) s') s) := Iff.rfl

/-- Product rule for the Euclidean dot product on `Fin 3 → ℝ`. -/
theorem hasDerivAt_dotProduct_fin3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu0 := hasDerivAt_pi.mp hu; have hv0 := hasDerivAt_pi.mp hv
  refine (((((hu0 0).mul (hv0 0)).add ((hu0 1).mul (hv0 1))).add
    ((hu0 2).mul (hv0 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ Matrix.vec3_dotProduct (u τ) (v τ))).congr_deriv ?_
  simp only [Matrix.vec3_dotProduct]; ring

/-- Product rule for `minkowskiDot` on `Fin 3 → ℝ`. -/
theorem hasDerivAt_minkowskiDot {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ minkowskiDot (u τ) (v τ))
      (minkowskiDot u' (v t) + minkowskiDot (u t) v') t := by
  have hu0 := hasDerivAt_pi.mp hu; have hv0 := hasDerivAt_pi.mp hv
  refine (((((hu0 0).mul (hv0 0)).sub ((hu0 1).mul (hv0 1))).sub
    ((hu0 2).mul (hv0 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ minkowskiDot_def (u τ) (v τ))).congr_deriv ?_
  simp only [minkowskiDot_def]; ring

private lemma hasDerivAt_crossProduct_fin3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⨯₃ v τ) (u' ⨯₃ v t + u t ⨯₃ v') t := by
  have hu0 := hasDerivAt_pi.mp hu; have hv0 := hasDerivAt_pi.mp hv
  refine ((hasDerivAt_vec3 (((hu0 1).mul (hv0 2)).sub ((hu0 2).mul (hv0 1)))
    (((hu0 2).mul (hv0 0)).sub ((hu0 0).mul (hv0 2)))
    (((hu0 0).mul (hv0 1)).sub ((hu0 1).mul (hv0 0)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ cross_apply (u τ) (v τ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

private lemma hasDerivAt_minkowskiCross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ minkowskiCross (u τ) (v τ))
      (minkowskiCross u' (v t) + minkowskiCross (u t) v') t := by
  have hu0 := hasDerivAt_pi.mp hu; have hv0 := hasDerivAt_pi.mp hv
  refine ((hasDerivAt_vec3 (((hu0 1).mul (hv0 2)).sub ((hu0 2).mul (hv0 1)))
    (((hu0 0).mul (hv0 2)).sub ((hu0 2).mul (hv0 0)))
    (((hu0 1).mul (hv0 0)).sub ((hu0 0).mul (hv0 1)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ minkowskiCross_def (u τ) (v τ))).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

/-- Along any Euclidean SME solution, $\partial_t (T(s, t) \cdot T(s, t)) = 0$. -/
theorem IsEuclideanSME.deriv_dotProduct_self_eq_zero {T : ℝ → ℝ → Fin 3 → ℝ}
    (hT : IsEuclideanSME T) (s t : ℝ) :
    deriv (fun τ ↦ T s τ ⬝ᵥ T s τ) t = 0 := by
  have hd : HasDerivAt (T s) (deriv (T s) t) t := (hT.1 s t).hasDerivAt
  rw [(hasDerivAt_dotProduct_fin3 hd hd).deriv, dotProduct_comm (deriv (T s) t) (T s t),
    hT.2.2.2 s t, dot_self_cross, add_zero]

/-- A Euclidean SME solution starting on $\mathbb{S}^2$ at $t = 0$ stays on $\mathbb{S}^2$. -/
theorem IsEuclideanSME.mem_sphere {T : ℝ → ℝ → Fin 3 → ℝ} (hT : IsEuclideanSME T)
    (s t : ℝ) (h0 : WithLp.toLp 2 (T s 0) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    WithLp.toLp 2 (T s t) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [toLp_mem_sphere_iff] at h0 ⊢
  have hdiff : Differentiable ℝ (fun τ ↦ T s τ ⬝ᵥ T s τ) := fun τ ↦
    (hasDerivAt_dotProduct_fin3 (hT.1 s τ).hasDerivAt (hT.1 s τ).hasDerivAt).differentiableAt
  exact (is_const_of_deriv_eq_zero hdiff (hT.deriv_dotProduct_self_eq_zero s) t 0).trans h0

/-- Along any hyperbolic SME solution, $\partial_t (T(s, t) \circ_- T(s, t)) = 0$. -/
theorem IsMinkowskiSME.deriv_minkowskiDot_self_eq_zero {T : ℝ → ℝ → Fin 3 → ℝ}
    (hT : IsMinkowskiSME T) (s t : ℝ) :
    deriv (fun τ ↦ minkowskiDot (T s τ) (T s τ)) t = 0 := by
  have hd : HasDerivAt (T s) (deriv (T s) t) t := (hT.1 s t).hasDerivAt
  rw [(hasDerivAt_minkowskiDot hd hd).deriv, minkowskiDot_comm (deriv (T s) t) (T s t),
    hT.2.2.2 s t, minkowskiDot_minkowskiCross_self_left, add_zero]

/-- A hyperbolic SME solution starting on the upper hyperbolic sheet $\mathbb{H}^2$ at $t = 0$
remains on $\mathbb{H}^2$ for all time $t$. -/
theorem IsMinkowskiSME.mem_hyperbolicSheet2 {T : ℝ → ℝ → Fin 3 → ℝ} (hT : IsMinkowskiSME T)
    (s t : ℝ) (h0 : T s 0 ∈ hyperbolicSheet2) :
    T s t ∈ hyperbolicSheet2 := by
  rw [mem_hyperbolicSheet2_iff] at h0 ⊢
  have hdiff : Differentiable ℝ (fun τ ↦ minkowskiDot (T s τ) (T s τ)) := fun τ ↦
    (hasDerivAt_minkowskiDot (hT.1 s τ).hasDerivAt (hT.1 s τ).hasDerivAt).differentiableAt
  have hdot : ∀ τ, minkowskiDot (T s τ) (T s τ) = 1 := fun τ ↦
    (is_const_of_deriv_eq_zero hdiff (hT.deriv_minkowskiDot_self_eq_zero s) τ 0).trans h0.1
  refine ⟨hdot t, ?_⟩
  have hcont : Continuous (fun τ ↦ T s τ 0) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ((hasDerivAt_pi.mp (hT.1 s τ).hasDerivAt) 0).continuousAt
  by_contra hle; push Not at hle
  have hne : ∀ τ, T s τ 0 ≠ 0 := fun τ hzero ↦ by
    have hsq := hdot τ; rw [minkowskiDot_def, hzero] at hsq
    nlinarith [sq_nonneg (T s τ 1), sq_nonneg (T s τ 2)]
  have hmem : (0 : ℝ) ∈ Set.Icc (T s t 0) (T s 0 0) := ⟨hle, h0.2.le⟩
  rcases le_total 0 t with h0t | ht0
  · rcases intermediate_value_Icc' h0t hcont.continuousOn hmem with ⟨τ, -, hτ⟩; exact hne τ hτ
  · rcases intermediate_value_Icc ht0 hcont.continuousOn hmem with ⟨τ, -, hτ⟩; exact hne τ hτ

/-- Conservation of `TauCeti.hyperboloid` along any smooth hyperbolic SME solution. -/
theorem IsMinkowskiSME.toMinkowskiSplit_mem_hyperboloid {T : ℝ → ℝ → Fin 3 → ℝ}
    (hT : IsMinkowskiSME T) (s t : ℝ)
    (h0 : toMinkowskiSplit (T s 0) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))) :
    toMinkowskiSplit (T s t) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  toMinkowskiSplit_mem_hyperboloid_iff.mpr
    (hT.mem_hyperbolicSheet2 s t (toMinkowskiSplit_mem_hyperboloid_iff.mp h0))

/-- Equivalence between `IsEuclideanSME` and global pointwise satisfaction of the canonical
`VortexFilament.SatisfiesSchrodingerMap` predicate under argument swap `(s, t) ↔ (t, s)`. -/
theorem isEuclideanSME_iff_satisfiesSchrodingerMap (T : ℝ → ℝ → Fin 3 → ℝ) :
    IsEuclideanSME T ↔
      ∀ s t, VortexFilament.SatisfiesSchrodingerMap (Function.swap T) t s := by
  rw [isEuclideanSME_def]
  refine ⟨fun ⟨ht, hs, hss, hpde⟩ s t ↦
    VortexFilament.satisfiesSchrodingerMap_iff.mpr ⟨ht s t, hs s t, hss s t, hpde s t⟩, fun h ↦
    ⟨fun s t ↦ (VortexFilament.satisfiesSchrodingerMap_iff.mp (h s t)).1,
      fun s t ↦ (VortexFilament.satisfiesSchrodingerMap_iff.mp (h s t)).2.1,
      fun s t ↦ (VortexFilament.satisfiesSchrodingerMap_iff.mp (h s t)).2.2.1,
      fun s t ↦ (VortexFilament.satisfiesSchrodingerMap_iff.mp (h s t)).2.2.2⟩⟩

/-- Smooth Euclidean vortex filament equation $\partial_t X = \partial_s X \times \partial_{ss} X$
with commuting mixed derivatives on $\partial_s X$. -/
def IsEuclideanVFE (X : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  (∀ s t, DifferentiableAt ℝ (X s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ X s' t) s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ X u t) s') s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') s) ∧
  (∀ s t, DifferentiableAt ℝ (fun τ ↦ deriv (fun u ↦ X u τ) s) t) ∧
  (∀ s t, deriv (fun τ ↦ deriv (fun u ↦ X u τ) s) t = deriv (fun s' ↦ deriv (X s') t) s) ∧
  ∀ s t, deriv (X s) t = deriv (fun u ↦ X u t) s ⨯₃ deriv (fun s' ↦ deriv (fun u ↦ X u t) s') s

/-- Defining equivalence for `IsEuclideanVFE`. -/
theorem isEuclideanVFE_def (X : ℝ → ℝ → Fin 3 → ℝ) :
    IsEuclideanVFE X ↔
      (∀ s t, DifferentiableAt ℝ (X s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ X s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ X u t) s') s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') s) ∧
      (∀ s t, DifferentiableAt ℝ (fun τ ↦ deriv (fun u ↦ X u τ) s) t) ∧
      (∀ s t, deriv (fun τ ↦ deriv (fun u ↦ X u τ) s) t = deriv (fun s' ↦ deriv (X s') t) s) ∧
      ∀ s t, deriv (X s) t =
        deriv (fun u ↦ X u t) s ⨯₃ deriv (fun s' ↦ deriv (fun u ↦ X u t) s') s := Iff.rfl

/-- Every smooth Euclidean VFE solution satisfies `VortexFilament.SatisfiesBinormalFlow` under
argument swap `(s, t) ↔ (t, s)`. -/
theorem IsEuclideanVFE.satisfiesBinormalFlow {X : ℝ → ℝ → Fin 3 → ℝ} (hX : IsEuclideanVFE X)
    (s t : ℝ) : VortexFilament.SatisfiesBinormalFlow (Function.swap X) t s :=
  VortexFilament.satisfiesBinormalFlow_iff.mpr
    ⟨hX.1 s t, hX.2.1 s t, hX.2.2.1 s t, hX.2.2.2.2.2.2 s t⟩

/-- Smooth Minkowski vortex filament equation $\partial_t X = \partial_s X \wedge_- \partial_{ss} X$
with commuting mixed derivatives on $\partial_s X$. -/
def IsMinkowskiVFE (X : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  (∀ s t, DifferentiableAt ℝ (X s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ X s' t) s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ X u t) s') s) ∧
  (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') s) ∧
  (∀ s t, DifferentiableAt ℝ (fun τ ↦ deriv (fun u ↦ X u τ) s) t) ∧
  (∀ s t, deriv (fun τ ↦ deriv (fun u ↦ X u τ) s) t = deriv (fun s' ↦ deriv (X s') t) s) ∧
  ∀ s t, deriv (X s) t =
    minkowskiCross (deriv (fun u ↦ X u t) s) (deriv (fun s' ↦ deriv (fun u ↦ X u t) s') s)

/-- Defining equivalence for `IsMinkowskiVFE`. -/
theorem isMinkowskiVFE_def (X : ℝ → ℝ → Fin 3 → ℝ) :
    IsMinkowskiVFE X ↔
      (∀ s t, DifferentiableAt ℝ (X s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ X s' t) s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ X u t) s') s) ∧
      (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') s) ∧
      (∀ s t, DifferentiableAt ℝ (fun τ ↦ deriv (fun u ↦ X u τ) s) t) ∧
      (∀ s t, deriv (fun τ ↦ deriv (fun u ↦ X u τ) s) t = deriv (fun s' ↦ deriv (X s') t) s) ∧
      ∀ s t, deriv (X s) t =
        minkowskiCross (deriv (fun u ↦ X u t) s)
          (deriv (fun s' ↦ deriv (fun u ↦ X u t) s') s) := Iff.rfl

/-- The tangent field $T = \partial_s X$ of any Euclidean VFE solution solves the Euclidean SME. -/
theorem IsEuclideanVFE.tangent_isEuclideanSME {X : ℝ → ℝ → Fin 3 → ℝ} (hX : IsEuclideanVFE X) :
    IsEuclideanSME (fun s t ↦ deriv (fun u ↦ X u t) s) := by
  rcases hX with ⟨_, _, hXs, hXss, hTdiff_t, hcomm, hvfe⟩
  refine ⟨hTdiff_t, hXs, hXss, fun s t ↦ ?_⟩
  dsimp only
  have heq : (fun s' ↦ deriv (X s') t) = fun s' ↦
      deriv (fun u ↦ X u t) s' ⨯₃ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s' :=
    funext fun s' ↦ hvfe s' t
  rw [hcomm s t, heq,
    (hasDerivAt_crossProduct_fin3 (hXs s t).hasDerivAt (hXss s t).hasDerivAt).deriv,
    cross_self, zero_add]

/-- The tangent field $T = \partial_s X$ of any Minkowski VFE solution solves the hyperbolic SME. -/
theorem IsMinkowskiVFE.tangent_isMinkowskiSME {X : ℝ → ℝ → Fin 3 → ℝ} (hX : IsMinkowskiVFE X) :
    IsMinkowskiSME (fun s t ↦ deriv (fun u ↦ X u t) s) := by
  rcases hX with ⟨_, _, hXs, hXss, hTdiff_t, hcomm, hvfe⟩
  refine ⟨hTdiff_t, hXs, hXss, fun s t ↦ ?_⟩
  dsimp only
  have heq : (fun s' ↦ deriv (X s') t) = fun s' ↦
      minkowskiCross (deriv (fun u ↦ X u t) s') (deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') :=
    funext fun s' ↦ hvfe s' t
  rw [hcomm s t, heq,
    (hasDerivAt_minkowskiCross (hXs s t).hasDerivAt (hXss s t).hasDerivAt).deriv,
    minkowskiCross_self, zero_add]

/-! ### Explicit smooth benchmark solutions of the VFE -/

private lemma vfe_jet_of_hasDerivAt {op : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {X X_t X_s X_ss X_sss X_st : ℝ → ℝ → Fin 3 → ℝ}
    (hd_t : ∀ s t, HasDerivAt (X s) (X_t s t) t)
    (hd_s : ∀ s t, HasDerivAt (fun u ↦ X u t) (X_s s t) s)
    (hd_ss : ∀ s t, HasDerivAt (fun u ↦ X_s u t) (X_ss s t) s)
    (hd_sss : ∀ s t, HasDerivAt (fun u ↦ X_ss u t) (X_sss s t) s)
    (hd_st : ∀ s t, HasDerivAt (fun τ ↦ X_s s τ) (X_st s t) t)
    (hd_ts : ∀ s t, HasDerivAt (fun u ↦ X_t u t) (X_st s t) s)
    (hvfe : ∀ s t, X_t s t = op (X_s s t) (X_ss s t)) :
    (∀ s t, DifferentiableAt ℝ (X s) t) ∧ (∀ s t, DifferentiableAt ℝ (fun s' ↦ X s' t) s) ∧
    (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ X u t) s') s) ∧
    (∀ s t, DifferentiableAt ℝ (fun s' ↦ deriv (fun u ↦ deriv (fun v ↦ X v t) u) s') s) ∧
    (∀ s t, DifferentiableAt ℝ (fun τ ↦ deriv (fun u ↦ X u τ) s) t) ∧
    (∀ s t, deriv (fun τ ↦ deriv (fun u ↦ X u τ) s) t = deriv (fun s' ↦ deriv (X s') t) s) ∧
    ∀ s t, deriv (X s) t =
      op (deriv (fun u ↦ X u t) s) (deriv (fun s' ↦ deriv (fun u ↦ X u t) s') s) := by
  have hXs_eq : ∀ t, (fun u ↦ deriv (fun v ↦ X v t) u) = fun u ↦ X_s u t :=
    fun t ↦ funext fun u ↦ (hd_s u t).deriv
  have hXss_eq : ∀ t,
      (fun u ↦ deriv (fun v ↦ deriv (fun w ↦ X w t) v) u) = fun u ↦ X_ss u t :=
    fun t ↦ funext fun u ↦ by rw [hXs_eq t, (hd_ss u t).deriv]
  have hXt_eq : ∀ t, (fun u ↦ deriv (X u) t) = fun u ↦ X_t u t :=
    fun t ↦ funext fun u ↦ (hd_t u t).deriv
  have hXs_t_eq : ∀ s, (fun τ ↦ deriv (fun u ↦ X u τ) s) = fun τ ↦ X_s s τ :=
    fun s ↦ funext fun τ ↦ (hd_s s τ).deriv
  refine ⟨fun s t ↦ (hd_t s t).differentiableAt, fun s t ↦ (hd_s s t).differentiableAt,
    fun s t ↦ by rw [hXs_eq t]; exact (hd_ss s t).differentiableAt,
    fun s t ↦ by rw [hXss_eq t]; exact (hd_sss s t).differentiableAt,
    fun s t ↦ by rw [hXs_t_eq s]; exact (hd_st s t).differentiableAt,
    fun s t ↦ by rw [hXs_t_eq s, hXt_eq t, (hd_st s t).deriv, (hd_ts s t).deriv],
    fun s t ↦ by rw [(hd_t s t).deriv, (hd_s s t).deriv, hXs_eq t, (hd_ss s t).deriv, hvfe s t]⟩

/-- The stationary straight line $X(s, t) = (s, 0, 0)$ satisfies the Euclidean VFE. -/
theorem straightLine_isEuclideanVFE : IsEuclideanVFE (fun s _ ↦ ![s, 0, 0]) :=
  vfe_jet_of_hasDerivAt (op := (· ⨯₃ ·)) (X_t := fun _ _ ↦ 0) (X_s := fun _ _ ↦ ![1, 0, 0])
    (X_ss := fun _ _ ↦ 0) (X_sss := fun _ _ ↦ 0) (X_st := fun _ _ ↦ 0)
    (fun _ t ↦ hasDerivAt_const t _)
    (fun s _ ↦ hasDerivAt_vec3 (hasDerivAt_id' s) (hasDerivAt_const s 0) (hasDerivAt_const s 0))
    (fun s _ ↦ hasDerivAt_const s _) (fun s _ ↦ hasDerivAt_const s _)
    (fun _ t ↦ hasDerivAt_const t _) (fun s _ ↦ hasDerivAt_const s _) (fun _ _ ↦ by simp)

/-- The stationary straight line $X(s, t) = (s, 0, 0)$ satisfies the Minkowski VFE. -/
theorem straightLine_isMinkowskiVFE : IsMinkowskiVFE (fun s _ ↦ ![s, 0, 0]) :=
  vfe_jet_of_hasDerivAt (op := minkowskiCross) (X_t := fun _ _ ↦ 0) (X_s := fun _ _ ↦ ![1, 0, 0])
    (X_ss := fun _ _ ↦ 0) (X_sss := fun _ _ ↦ 0) (X_st := fun _ _ ↦ 0)
    (fun _ t ↦ hasDerivAt_const t _)
    (fun s _ ↦ hasDerivAt_vec3 (hasDerivAt_id' s) (hasDerivAt_const s 0) (hasDerivAt_const s 0))
    (fun s _ ↦ hasDerivAt_const s _) (fun s _ ↦ hasDerivAt_const s _)
    (fun _ t ↦ hasDerivAt_const t _) (fun s _ ↦ hasDerivAt_const s _) (fun _ _ ↦ by simp)

private lemma hasDerivAt_circularHelix_phase_s (b s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u - b * t) 1 s := by simpa using (hasDerivAt_id' s).sub_const (b * t)

private lemma hasDerivAt_circularHelix_phase_t (b s t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ s - b * τ) (-b) t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ b * τ) b t := by simpa using (hasDerivAt_id' t).const_mul b
  simpa using (hasDerivAt_const t s).fun_sub hmul

private lemma hasDerivAt_circularHelix_s (a b s t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        (![a * Real.cos (u - b * t), a * Real.sin (u - b * t), b * u + a ^ 2 * t] : Fin 3 → ℝ))
      ![-a * Real.sin (s - b * t), a * Real.cos (s - b * t), b] s :=
  hasDerivAt_vec3
    (((hasDerivAt_circularHelix_phase_s b s t).cos.const_mul a).congr_deriv (by ring))
    (((hasDerivAt_circularHelix_phase_s b s t).sin.const_mul a).congr_deriv (by ring))
    ((((hasDerivAt_id' s).const_mul b).add_const (a ^ 2 * t)).congr_deriv (by ring))

/-- The translating-rotating circular helix
$X(s, t) = (a \cos(s - b t),\, a \sin(s - b t),\, b s + a^2 t)$ solves the smooth Euclidean VFE
for all parameters $a, b \in \mathbb{R}$. -/
theorem circularHelix_isEuclideanVFE (a b : ℝ) :
    IsEuclideanVFE (fun s t ↦
      ![a * Real.cos (s - b * t), a * Real.sin (s - b * t), b * s + a ^ 2 * t]) := by
  refine vfe_jet_of_hasDerivAt (op := (· ⨯₃ ·))
    (X_t := fun s t ↦ ![a * b * Real.sin (s - b * t), -a * b * Real.cos (s - b * t), a ^ 2])
    (X_s := fun s t ↦ ![-a * Real.sin (s - b * t), a * Real.cos (s - b * t), b])
    (X_ss := fun s t ↦ ![-a * Real.cos (s - b * t), -a * Real.sin (s - b * t), 0])
    (X_sss := fun s t ↦ ![a * Real.sin (s - b * t), -a * Real.cos (s - b * t), 0])
    (X_st := fun s t ↦ ![a * b * Real.cos (s - b * t), a * b * Real.sin (s - b * t), 0])
    (fun s t ↦ hasDerivAt_vec3
      (((hasDerivAt_circularHelix_phase_t b s t).cos.const_mul a).congr_deriv (by ring))
      (((hasDerivAt_circularHelix_phase_t b s t).sin.const_mul a).congr_deriv (by ring))
      ((((hasDerivAt_id' t).const_mul (a ^ 2)).const_add (b * s)).congr_deriv (by ring)))
    (hasDerivAt_circularHelix_s a b)
    (fun s t ↦ hasDerivAt_vec3
      (((hasDerivAt_circularHelix_phase_s b s t).sin.const_mul (-a)).congr_deriv (by ring))
      (((hasDerivAt_circularHelix_phase_s b s t).cos.const_mul a).congr_deriv (by ring))
      (hasDerivAt_const s b))
    (fun s t ↦ hasDerivAt_vec3
      (((hasDerivAt_circularHelix_phase_s b s t).cos.const_mul (-a)).congr_deriv (by ring))
      (((hasDerivAt_circularHelix_phase_s b s t).sin.const_mul (-a)).congr_deriv (by ring))
      (hasDerivAt_const s 0))
    (fun s t ↦ hasDerivAt_vec3
      (((hasDerivAt_circularHelix_phase_t b s t).sin.const_mul (-a)).congr_deriv (by ring))
      (((hasDerivAt_circularHelix_phase_t b s t).cos.const_mul a).congr_deriv (by ring))
      (hasDerivAt_const t b))
    (fun s t ↦ hasDerivAt_vec3
      (((hasDerivAt_circularHelix_phase_s b s t).sin.const_mul (a * b)).congr_deriv (by ring))
      (((hasDerivAt_circularHelix_phase_s b s t).cos.const_mul (-a * b)).congr_deriv (by ring))
      (hasDerivAt_const s (a ^ 2)))
    (fun s t ↦ ?_)
  rw [cross_apply]; ext i; fin_cases i
  · simp; ring
  · simp; ring
  · change a ^ 2 = (-a * Real.sin (s - b * t)) * (-a * Real.sin (s - b * t)) -
        (a * Real.cos (s - b * t)) * (-a * Real.cos (s - b * t))
    nlinarith [Real.sin_sq_add_cos_sq (s - b * t)]

/-- Under the normalization $a^2 + b^2 = 1$, the circular helix VFE solution is arc-length
parametrized at every time $t$. -/
theorem circularHelix_isArclengthParametrized {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (t : ℝ) :
    VortexFilament.IsArclengthParametrized (fun s ↦
      ![a * Real.cos (s - b * t), a * Real.sin (s - b * t), b * s + a ^ 2 * t]) := by
  rw [VortexFilament.isArclengthParametrized_iff]; intro s
  rw [(hasDerivAt_circularHelix_s a b s t).deriv, Matrix.vec3_dotProduct]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  nlinarith [Real.sin_sq_add_cos_sq (s - b * t)]

/-- The translating unit circle $X(s, t) = (\cos s, \sin s, t)$ solves the smooth Euclidean VFE. -/
theorem unitCircle_isEuclideanVFE :
    IsEuclideanVFE (fun s t ↦ ![Real.cos s, Real.sin s, t]) := by
  simpa using circularHelix_isEuclideanVFE 1 0

private lemma hasDerivAt_hyperbola_s (s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (![Real.sinh u, Real.cosh u, -t] : Fin 3 → ℝ))
      ![Real.cosh s, Real.sinh s, 0] s :=
  hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s) (hasDerivAt_const s (-t))

/-- The translating hyperbolic curve $X(s, t) = (\sinh s, \cosh s, -t)$ solves the smooth Minkowski
VFE in signature $(+1, -1, -1)$. -/
theorem hyperbola_isMinkowskiVFE :
    IsMinkowskiVFE (fun s t ↦ ![Real.sinh s, Real.cosh s, -t]) := by
  refine vfe_jet_of_hasDerivAt (op := minkowskiCross) (X_t := fun _ _ ↦ ![0, 0, -1])
    (X_s := fun s _ ↦ ![Real.cosh s, Real.sinh s, 0])
    (X_ss := fun s _ ↦ ![Real.sinh s, Real.cosh s, 0])
    (X_sss := fun s _ ↦ ![Real.cosh s, Real.sinh s, 0]) (X_st := fun _ _ ↦ 0)
    (fun s t ↦ hasDerivAt_vec3 (hasDerivAt_const t (Real.sinh s))
      (hasDerivAt_const t (Real.cosh s)) (hasDerivAt_id' t).fun_neg) hasDerivAt_hyperbola_s
    (fun s _ ↦ hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s)
      (hasDerivAt_const s 0))
    (fun s _ ↦ hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s)
      (hasDerivAt_const s 0))
    (fun _ t ↦ hasDerivAt_const t _) (fun s _ ↦ hasDerivAt_const s _) (fun s _ ↦ ?_)
  ext i; fin_cases i
  · simp
  · simp
  · change (-1 : ℝ) = Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s
    nlinarith [Real.cosh_sq_sub_sinh_sq s]

/-- The tangent field of the translating hyperbolic VFE solution lies on `hyperbolicSheet2` at
every $(s, t)$. -/
theorem hyperbola_tangent_mem_hyperbolicSheet2 (s t : ℝ) :
    deriv (fun u ↦ (![Real.sinh u, Real.cosh u, -t] : Fin 3 → ℝ)) s ∈ hyperbolicSheet2 := by
  rw [(hasDerivAt_hyperbola_s s t).deriv, mem_hyperbolicSheet2_iff, minkowskiDot_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq s], Real.cosh_pos s⟩

end Papers.arxiv_2311_01611
