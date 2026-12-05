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

public import Papers.arxiv_2308_05499.EuclideanPrelim
public import Papers.arxiv_2308_05499.LorentzPrelim

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lorentzian Cross Product, Surfaces in $\mathbb{L}^3$, and Auxiliary Eq. (3)

Lorentzian scalar triple product `det3`, Lorentzian cross product `lorentzCross` ($\times_L$)
and its algebraic and differential calculus, fundamental forms and mean curvature of surfaces in
$\mathbb{L}^3$, the exact factor-of-$2$ bridge between Eq. `\eqref{smequationlorentz}` and
Eq. `\eqref{sin.min.lor.}`, its Euclidean counterpart, Lorentzian ruled surfaces, and the
hyperbolic catenary-cylinder witness from Section 2 of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), formalized under standard Lean axioms.

## Main declarations

- `det3`, `lorentzCross`, `lorentzInner_lorentzCross_eq_det3`, `lorentzCross_unique_iff`,
  `lorentzCross_lorentzCross_right`, `lorentzCross_lorentzCross_left`,
  `lorentzInner_lorentzCross_lorentzCross`, `lorentzInner_lorentzCross_self`,
  `hasDerivAt_lorentzCross`, `hasDerivAt_det3`.
- `lorentzNormalCross`, `lorentzUnitNormal`, `lorentzE`, `lorentzF`, `lorentzG`,
  `lorentzMetricDisc`, `IsSpacelikeSurfaceAt`, `IsTimelikeSurfaceAt`,
  `firstFundForm_posDef_iff_isSpacelikeSurfaceAt`, `lorentzSecondE`, `lorentzSecondF`,
  `lorentzSecondG`, `lorentzMeanCurvature`, `lorentzMeanCurvature_eq_meanCurv`.
- `IsAlphaSingularMaximalOn`, `SatisfiesLorentzAuxEqOn`,
  `isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn`,
  `isSingularMinimalOn_iff_euclideanAuxEqOn`, `lorentzRuledSurface`,
  `coordPartial_lorentzRuledSurface`, `secondPartial_lorentzRuledSurface`,
  `IsLorentzCylindricalOn`, `IsLorentzPlanarOn`, and
  `satisfiesLorentzAuxEqOn_lorentzCatenaryCylinder`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{smequationlorentz}`, lines 114–177): `det3`,
    `lorentzCross`, `lorentzNormalCross`, `lorentzUnitNormal`, `lorentzE`, `lorentzF`, `lorentzG`,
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

open Function Matrix Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Scalar Triple Product `det3` and Lorentzian Cross Product $\times_L$ -/

section LorentzCrossProduct

/-- Scalar triple determinant $(u, v, w) = \det [u; v; w]$ in $\mathbb{L}^3$ and
$\mathbb{R}^3$. -/
def det3 (u v w : 𝕃³) : ℝ :=
  Matrix.det ![u, v, w]

/-- Definitional unfolding of `det3`. -/
theorem det3_def (u v w : 𝕃³) : det3 u v w = Matrix.det ![u, v, w] := rfl

/-- Explicit polynomial expansion of `det3`. -/
theorem det3_apply (u v w : 𝕃³) :
    det3 u v w =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
        u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [det3_def]
  have hd := Matrix.det_fin_three (Matrix.of ![u, v, w])
  change Matrix.det (Matrix.of ![u, v, w]) = _
  rw [hd]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Cyclic symmetry of `det3`. -/
theorem det3_cyclic (u v w : 𝕃³) : det3 u v w = det3 v w u := by
  rw [det3_apply, det3_apply]; ring

/-- Antisymmetry of `det3` in the first two arguments. -/
theorem det3_swap_left (u v w : 𝕃³) : det3 u v w = -det3 v u w := by
  rw [det3_apply, det3_apply]; ring

/-- Antisymmetry of `det3` in the last two arguments. -/
theorem det3_swap_right (u v w : 𝕃³) : det3 u v w = -det3 u w v := by
  rw [det3_apply, det3_apply]; ring

@[simp, grind =] theorem det3_self_left (u w : 𝕃³) : det3 u u w = 0 := by
  rw [det3_apply]; ring

@[simp, grind =] theorem det3_self_right (u v : 𝕃³) : det3 u v v = 0 := by
  rw [det3_apply]; ring

@[simp, grind =] theorem det3_self_outer (u v : 𝕃³) : det3 u v u = 0 := by
  rw [det3_apply]; ring

@[simp, grind =] theorem det3_zero_left (v w : 𝕃³) : det3 0 v w = 0 := by
  rw [det3_apply]; simp

@[simp, grind =] theorem det3_zero_mid (u w : 𝕃³) : det3 u 0 w = 0 := by
  rw [det3_apply]; simp

@[simp, grind =] theorem det3_zero_right (u v : 𝕃³) : det3 u v 0 = 0 := by
  rw [det3_apply]; simp

/-- Additivity of `det3` in the first argument. -/
theorem det3_add_left (u₁ u₂ v w : 𝕃³) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  simp only [det3_apply, Pi.add_apply]; ring

/-- Additivity of `det3` in the second argument. -/
theorem det3_add_mid (u v₁ v₂ w : 𝕃³) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3_apply, Pi.add_apply]; ring

/-- Additivity of `det3` in the third argument. -/
theorem det3_add_right (u v w₁ w₂ : 𝕃³) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `det3` in the first argument. -/
theorem det3_smul_left (c : ℝ) (u v w : 𝕃³) : det3 (c • u) v w = c * det3 u v w := by
  simp only [det3_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `det3` in the second argument. -/
theorem det3_smul_mid (c : ℝ) (u v w : 𝕃³) : det3 u (c • v) w = c * det3 u v w := by
  simp only [det3_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `det3` in the third argument. -/
theorem det3_smul_right (c : ℝ) (u v w : 𝕃³) : det3 u v (c • w) = c * det3 u v w := by
  simp only [det3_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Lorentzian cross product
$u \times_L v = (u_1 v_2 - u_2 v_1, u_2 v_0 - u_0 v_2, -(u_0 v_1 - u_1 v_0))$
satisfying $\langle u \times_L v, w \rangle_L = \det(u, v, w)$ for all $w \in \mathbb{L}^3$. -/
def lorentzCross (u v : 𝕃³) : 𝕃³ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)]

/-- Definitional unfolding of `lorentzCross`. -/
theorem lorentzCross_def (u v : 𝕃³) :
    lorentzCross u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)] := rfl

@[simp, grind =] theorem lorentzCross_apply_zero (u v : 𝕃³) :
    lorentzCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem lorentzCross_apply_one (u v : 𝕃³) :
    lorentzCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem lorentzCross_apply_two (u v : 𝕃³) :
    lorentzCross u v 2 = -(u 0 * v 1 - u 1 * v 0) := rfl

/-- Identification `lorentzCross u v = -PseudoEuclidean.signedCross3 lorentzSign u v`. -/
theorem lorentzCross_eq_neg_signedCross3 (u v : 𝕃³) :
    lorentzCross u v = -PseudoEuclidean.signedCross3 lorentzSign u v := by
  ext i; fin_cases i <;> simp [PseudoEuclidean.signedCross3_def, lorentzSign_def]

/-- Defining triple-product identity $\langle u \times_L v, w \rangle_L = (u, v, w)$. -/
@[grind =]
theorem lorentzInner_lorentzCross_eq_det3 (u v w : 𝕃³) :
    lorentzInner (lorentzCross u v) w = det3 u v w := by
  rw [lorentzCross_eq_neg_signedCross3, lorentzInner_neg_left, lorentzInner_def]
  change -PseudoEuclidean.signedMixed3 lorentzSign u v w = det3 u v w
  rw [PseudoEuclidean.signedMixed3_eq_neg_det isCausalSignVec_lorentzSign, neg_neg, det3_def]

/-- Uniqueness characterization of the Lorentzian cross product:
`lorentzCross u v` is the unique vector `c` satisfying `⟨c, w⟩_L = det(u, v, w)` for all `w`. -/
theorem lorentzCross_unique_iff (u v c : 𝕃³) :
    (∀ w : 𝕃³, lorentzInner c w = det3 u v w) ↔ c = lorentzCross u v := by
  refine ⟨fun hc ↦ sub_eq_zero.mp (PseudoEuclidean.eq_zero_of_forall_signedInner
    isCausalSignVec_lorentzSign fun w ↦ ?_), fun h w ↦ h ▸ lorentzInner_lorentzCross_eq_det3 u v w⟩
  rw [PseudoEuclidean.signedInner_sub_left, ← lorentzInner_def, ← lorentzInner_def, hc w,
    lorentzInner_lorentzCross_eq_det3, sub_self]

/-- Antisymmetry of `lorentzCross`. -/
theorem lorentzCross_antisymm (u v : 𝕃³) : lorentzCross u v = -lorentzCross v u := by
  rw [lorentzCross_eq_neg_signedCross3, lorentzCross_eq_neg_signedCross3,
    PseudoEuclidean.signedCross3_antisymm lorentzSign u v, neg_neg]

@[simp, grind =]
theorem lorentzCross_self (u : 𝕃³) : lorentzCross u u = 0 := by
  rw [lorentzCross_eq_neg_signedCross3, PseudoEuclidean.signedCross3_self, neg_zero]

@[simp, grind =]
theorem lorentzCross_zero_left (v : 𝕃³) : lorentzCross 0 v = 0 := by
  rw [lorentzCross_eq_neg_signedCross3, PseudoEuclidean.signedCross3_zero_left, neg_zero]

@[simp, grind =]
theorem lorentzCross_zero_right (u : 𝕃³) : lorentzCross u 0 = 0 := by
  rw [lorentzCross_eq_neg_signedCross3, PseudoEuclidean.signedCross3_zero_right, neg_zero]

/-- Left additivity of `lorentzCross`. -/
theorem lorentzCross_add_left (u₁ u₂ v : 𝕃³) :
    lorentzCross (u₁ + u₂) v = lorentzCross u₁ v + lorentzCross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of `lorentzCross`. -/
theorem lorentzCross_add_right (u v₁ v₂ : 𝕃³) :
    lorentzCross u (v₁ + v₂) = lorentzCross u v₁ + lorentzCross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar homogeneity of `lorentzCross`. -/
theorem lorentzCross_smul_left (c : ℝ) (u v : 𝕃³) :
    lorentzCross (c • u) v = c • lorentzCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar homogeneity of `lorentzCross`. -/
theorem lorentzCross_smul_right (c : ℝ) (u v : 𝕃³) :
    lorentzCross u (c • v) = c • lorentzCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left negation for `lorentzCross`. -/
theorem lorentzCross_neg_left (u v : 𝕃³) : lorentzCross (-u) v = -lorentzCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right negation for `lorentzCross`. -/
theorem lorentzCross_neg_right (u v : 𝕃³) : lorentzCross u (-v) = -lorentzCross u v := by
  ext i; fin_cases i <;> simp <;> ring

/-- `u ×_L v` is Lorentz-orthogonal to `u`. -/
@[grind =]
theorem lorentzInner_lorentzCross_left (u v : 𝕃³) :
    lorentzInner (lorentzCross u v) u = 0 := by
  rw [lorentzInner_lorentzCross_eq_det3, det3_self_outer]

/-- `u ×_L v` is Lorentz-orthogonal to `v`. -/
@[grind =]
theorem lorentzInner_lorentzCross_right (u v : 𝕃³) :
    lorentzInner (lorentzCross u v) v = 0 := by
  rw [lorentzInner_lorentzCross_eq_det3, det3_self_right]

/-- Lorentzian double cross product (right-associated):
$u \times_L (v \times_L w) = \langle u, v \rangle_L w - \langle u, w \rangle_L v$. -/
theorem lorentzCross_lorentzCross_right (u v w : 𝕃³) :
    lorentzCross u (lorentzCross v w) = lorentzInner u v • w - lorentzInner u w • v := by
  ext i; fin_cases i <;> simp [lorentzCross_apply_zero, lorentzCross_apply_one,
    lorentzCross_apply_two, lorentzInner_apply] <;> ring

/-- Lorentzian double cross product (left-associated):
$(u \times_L v) \times_L w = \langle v, w \rangle_L u - \langle u, w \rangle_L v$. -/
theorem lorentzCross_lorentzCross_left (u v w : 𝕃³) :
    lorentzCross (lorentzCross u v) w = lorentzInner v w • u - lorentzInner u w • v := by
  ext i; fin_cases i <;> simp [lorentzCross_apply_zero, lorentzCross_apply_one,
    lorentzCross_apply_two, lorentzInner_apply] <;> ring

/-- Lorentzian Lagrange–Binet–Cauchy identity:
$\langle u \times_L v, w \times_L z \rangle_L =
\langle u, z \rangle_L \langle v, w \rangle_L - \langle u, w \rangle_L \langle v, z \rangle_L$. -/
theorem lorentzInner_lorentzCross_lorentzCross (u v w z : 𝕃³) :
    lorentzInner (lorentzCross u v) (lorentzCross w z) =
      -(lorentzInner u w * lorentzInner v z - lorentzInner u z * lorentzInner v w) := by
  rw [lorentzCross_eq_neg_signedCross3, lorentzCross_eq_neg_signedCross3,
    lorentzInner_neg_left, lorentzInner_neg_right, neg_neg, lorentzInner_def,
    PseudoEuclidean.signedInner_signedCross3_signedCross3 isCausalSignVec_lorentzSign]
  simp only [PseudoEuclidean.signedInner_apply, lorentzSign_zero, lorentzSign_one, lorentzSign_two,
    Fin.sum_univ_three, lorentzInner_apply]
  ring

/-- Lorentzian Lagrange identity:
$\langle u \times_L v, u \times_L v \rangle_L =
-(\langle u, u \rangle_L \langle v, v \rangle_L - \langle u, v \rangle_L^2)$. -/
theorem lorentzInner_lorentzCross_self (u v : 𝕃³) :
    lorentzInner (lorentzCross u v) (lorentzCross u v) =
      -(lorentzInner u u * lorentzInner v v - lorentzInner u v ^ 2) := by
  rw [lorentzInner_lorentzCross_lorentzCross, lorentzInner_comm v u, sq]

/-- Leibniz rule for `lorentzCross`. -/
theorem hasDerivAt_lorentzCross {u v : ℝ → 𝕃³} {u' v' : 𝕃³} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzCross (u s) (v s))
      (lorentzCross u' (v t) + lorentzCross (u t) v') t := by
  have hu_c := hasDerivAt_pi.mp hu
  have hv_c := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))).congr_deriv (by simp; ring)
  · exact (((hu_c 2).mul (hv_c 0)).sub ((hu_c 0).mul (hv_c 2))).congr_deriv (by simp; ring)
  · exact (((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))).neg.congr_deriv (by simp; ring)

/-- Leibniz rule for `det3`. -/
theorem hasDerivAt_det3 {u v w : ℝ → 𝕃³} {u' v' w' : 𝕃³} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ det3 (u s) (v s) (w s))
      (det3 u' (v t) (w t) + det3 (u t) v' (w t) + det3 (u t) (v t) w') t := by
  have hfun : (fun s ↦ det3 (u s) (v s) (w s)) =
      fun s ↦ lorentzInner (lorentzCross (u s) (v s)) (w s) := by
    funext s; rw [lorentzInner_lorentzCross_eq_det3]
  rw [hfun]
  have hc := hasDerivAt_lorentzInner (hasDerivAt_lorentzCross hu hv) hw
  simpa only [lorentzInner_add_left, lorentzInner_lorentzCross_eq_det3, add_assoc] using hc

end LorentzCrossProduct

/-! ### 2. Parametric Surfaces in $\mathbb{L}^3$, Singular Maximal Surfaces, and Eq. (3) -/

section LorentzSurfaces

/-- Unnormalized Lorentzian normal vector $X_s \times_L X_t$ of a surface
$X : (\mathrm{Fin}\,2 \to \mathbb{R}) \to \mathbb{L}^3$. -/
def lorentzNormalCross (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : 𝕃³ :=
  lorentzCross (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)

/-- Definitional unfolding of `lorentzNormalCross`. -/
theorem lorentzNormalCross_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzNormalCross X p =
      lorentzCross (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) := rfl

/-- Unit Lorentzian normal $N = (X_s \times_L X_t) / \|X_s \times_L X_t\|_L$. -/
def lorentzUnitNormal (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : 𝕃³ :=
  (lorentzNorm (lorentzNormalCross X p))⁻¹ • lorentzNormalCross X p

/-- Definitional unfolding of `lorentzUnitNormal`. -/
theorem lorentzUnitNormal_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzUnitNormal X p = (lorentzNorm (lorentzNormalCross X p))⁻¹ • lorentzNormalCross X p :=
  rfl

/-- First fundamental form coefficient $E = \langle X_s, X_s \rangle_L$. -/
def lorentzE (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 0 X p)

/-- Definitional unfolding of `lorentzE`. -/
theorem lorentzE_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzE X p =
      lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 0 X p) := rfl

/-- First fundamental form coefficient $F = \langle X_s, X_t \rangle_L$. -/
def lorentzF (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)

/-- Definitional unfolding of `lorentzF`. -/
theorem lorentzF_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzF X p =
      lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) := rfl

/-- First fundamental form coefficient $G = \langle X_t, X_t \rangle_L$. -/
def lorentzG (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.coordPartial 1 X p)

/-- Definitional unfolding of `lorentzG`. -/
theorem lorentzG_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzG X p =
      lorentzInner (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.coordPartial 1 X p) := rfl

/-- Induced metric discriminant $E G - F^2$ in $\mathbb{L}^3$. -/
def lorentzMetricDisc (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzE X p * lorentzG X p - lorentzF X p ^ 2

/-- Definitional unfolding of `lorentzMetricDisc`. -/
theorem lorentzMetricDisc_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzMetricDisc X p = lorentzE X p * lorentzG X p - lorentzF X p ^ 2 := rfl

/-- The discriminant `lorentzMetricDisc X p` equals the determinant of
`PseudoEuclidean.firstFundForm lorentzSign X p`. -/
theorem lorentzMetricDisc_eq_det_firstFundForm (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzMetricDisc X p = (PseudoEuclidean.firstFundForm lorentzSign X p).det := by
  rw [lorentzMetricDisc, lorentzE, lorentzF, lorentzG, Matrix.det_fin_two]
  simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def]
  rw [lorentzInner_comm (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.coordPartial 0 X p)]
  ring

/-- Lorentzian squared norm of $X_s \times_L X_t$ equals $-(E G - F^2)$. -/
theorem lorentzInner_lorentzNormalCross_self (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzInner (lorentzNormalCross X p) (lorentzNormalCross X p) = -lorentzMetricDisc X p := by
  rw [lorentzNormalCross, lorentzInner_lorentzCross_self, lorentzMetricDisc, lorentzE, lorentzF,
    lorentzG]

/-- Lorentzian norm $\|X_s \times_L X_t\|_L$ equals $\sqrt{|E G - F^2|}$. -/
theorem lorentzNorm_lorentzNormalCross (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzNorm (lorentzNormalCross X p) = √(|lorentzMetricDisc X p|) := by
  rw [lorentzNorm_def, lorentzInner_lorentzNormalCross_self, abs_neg]

/-- A parametrized surface $X$ is **spacelike** at $p$ if its induced metric
is Riemannian (positive definite), i.e., $E G - F^2 > 0$ and $E > 0$. -/
def IsSpacelikeSurfaceAt (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : Prop :=
  0 < lorentzMetricDisc X p ∧ 0 < lorentzE X p

/-- A parametrized surface $X$ is **timelike** at $p$ if its induced metric is Lorentzian, i.e.,
$E G - F^2 < 0$. -/
def IsTimelikeSurfaceAt (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : Prop :=
  lorentzMetricDisc X p < 0

@[simp, grind =]
theorem isSpacelikeSurfaceAt_iff (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    IsSpacelikeSurfaceAt X p ↔ 0 < lorentzMetricDisc X p ∧ 0 < lorentzE X p := Iff.rfl

@[simp, grind =]
theorem isTimelikeSurfaceAt_iff (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    IsTimelikeSurfaceAt X p ↔ lorentzMetricDisc X p < 0 := Iff.rfl

/-- Bridge: a $2 \times 2$ induced metric `PseudoEuclidean.firstFundForm lorentzSign X p` is
positive definite (`PosDef`) iff `IsSpacelikeSurfaceAt X p` ($E > 0$ and $E G - F^2 > 0$). -/
theorem firstFundForm_posDef_iff_isSpacelikeSurfaceAt (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    (PseudoEuclidean.firstFundForm lorentzSign X p).PosDef ↔ IsSpacelikeSurfaceAt X p := by
  let I := PseudoEuclidean.firstFundForm lorentzSign X p
  have hsymm : I.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (PseudoEuclidean.isSymm_firstFundForm lorentzSign X p)
  have h10 : I 1 0 = I 0 1 := (hsymm.apply 1 0).symm
  have hE : I 0 0 = lorentzE X p := rfl
  have hF : I 0 1 = lorentzF X p := rfl
  have hG : I 1 1 = lorentzG X p := rfl
  have hdisc : lorentzMetricDisc X p = I 0 0 * I 1 1 - I 0 1 ^ 2 := rfl
  constructor
  · intro hpd
    have hx0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0; norm_num at h0
    have hE_pos : 0 < I 0 0 := by
      have hq := hpd.dotProduct_mulVec_pos hx0
      have hsimp : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (I *ᵥ ![1, 0]) = I 0 0 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rwa [hsimp] at hq
    have hx1 : (![-I 0 1, I 0 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h1 := congr_fun h 1; simp at h1; linarith
    have hD_pos : 0 < I 0 0 * (I 0 0 * I 1 1 - I 0 1 ^ 2) := by
      have hq := hpd.dotProduct_mulVec_pos hx1
      have hsimp :
          star (![-I 0 1, I 0 0] : Fin 2 → ℝ) ⬝ᵥ (I *ᵥ ![-I 0 1, I 0 0]) =
            I 0 0 * (I 0 0 * I 1 1 - I 0 1 ^ 2) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
      rwa [hsimp] at hq
    exact ⟨pos_of_mul_pos_right hD_pos hE_pos.le, hE ▸ hE_pos⟩
  · rintro ⟨hdisc_pos, hE_pos⟩
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
    have hE_pos' : 0 < I 0 0 := hE ▸ hE_pos
    have hD_pos : 0 < I 0 0 * I 1 1 - I 0 1 ^ 2 := hdisc ▸ hdisc_pos
    have hquad : star x ⬝ᵥ (I *ᵥ x) =
        ((I 0 0 * x 0 + I 0 1 * x 1) ^ 2 + (I 0 0 * I 1 1 - I 0 1 ^ 2) * x 1 ^ 2) / I 0 0 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
      field_simp [hE_pos'.ne']; ring
    rw [hquad]
    refine div_pos ?_ hE_pos'
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, zero_pow (by norm_num), mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero hE_pos'.ne' hx0)
    · have h1 : 0 ≤ (I 0 0 * x 0 + I 0 1 * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (I 0 0 * I 1 1 - I 0 1 ^ 2) * x 1 ^ 2 :=
        mul_pos hD_pos (sq_pos_of_ne_zero hx1)
      linarith

/-- At a spacelike point, `lorentzUnitNormal X p` is unit timelike
($\langle N, N \rangle_L = -1$). -/
theorem lorentzInner_lorentzUnitNormal_self_of_isSpacelike {X : (Fin 2 → ℝ) → 𝕃³}
    {p : Fin 2 → ℝ} (hsp : IsSpacelikeSurfaceAt X p) :
    lorentzInner (lorentzUnitNormal X p) (lorentzUnitNormal X p) = -1 := by
  have hdisc : 0 < lorentzMetricDisc X p := hsp.1
  have hnorm_sq : lorentzNorm (lorentzNormalCross X p) ^ 2 = lorentzMetricDisc X p := by
    rw [lorentzNorm_sq, lorentzInner_lorentzNormalCross_self, abs_neg, abs_of_pos hdisc]
  have hnorm_ne : lorentzNorm (lorentzNormalCross X p) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hnorm_sq; linarith
  rw [lorentzUnitNormal, lorentzInner_smul_left, lorentzInner_smul_right,
    lorentzInner_lorentzNormalCross_self]
  field_simp [hnorm_ne]
  rw [hnorm_sq]

/-- At a timelike point, `lorentzUnitNormal X p` is unit spacelike
($\langle N, N \rangle_L = 1$). -/
theorem lorentzInner_lorentzUnitNormal_self_of_isTimelike {X : (Fin 2 → ℝ) → 𝕃³}
    {p : Fin 2 → ℝ} (htl : IsTimelikeSurfaceAt X p) :
    lorentzInner (lorentzUnitNormal X p) (lorentzUnitNormal X p) = 1 := by
  have hdisc : lorentzMetricDisc X p < 0 := htl
  have hnorm_sq : lorentzNorm (lorentzNormalCross X p) ^ 2 = -lorentzMetricDisc X p := by
    rw [lorentzNorm_sq, lorentzInner_lorentzNormalCross_self, abs_neg, abs_of_neg hdisc]
  have hnorm_ne : lorentzNorm (lorentzNormalCross X p) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hnorm_sq; linarith
  rw [lorentzUnitNormal, lorentzInner_smul_left, lorentzInner_smul_right,
    lorentzInner_lorentzNormalCross_self]
  field_simp [hnorm_ne]
  rw [hnorm_sq]

/-- At any non-degenerate point, `lorentzUnitNormal X` satisfies
`PseudoEuclidean.IsUnitNormalAt lorentzSign X`. -/
theorem isUnitNormalAt_lorentzUnitNormal {X : (Fin 2 → ℝ) → 𝕃³} {p : Fin 2 → ℝ}
    (hnd : lorentzMetricDisc X p ≠ 0) :
    PseudoEuclidean.IsUnitNormalAt lorentzSign X (lorentzUnitNormal X) p := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← lorentzInner_def]
    rcases lt_or_gt_of_ne hnd with hlt | hgt
    · rw [lorentzInner_lorentzUnitNormal_self_of_isTimelike hlt]; norm_num
    · have hnorm_sq : lorentzNorm (lorentzNormalCross X p) ^ 2 = lorentzMetricDisc X p := by
        rw [lorentzNorm_sq, lorentzInner_lorentzNormalCross_self, abs_neg, abs_of_pos hgt]
      have hnorm_ne : lorentzNorm (lorentzNormalCross X p) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hnorm_sq; linarith
      have hN : lorentzInner (lorentzUnitNormal X p) (lorentzUnitNormal X p) = -1 := by
        rw [lorentzUnitNormal, lorentzInner_smul_left, lorentzInner_smul_right,
          lorentzInner_lorentzNormalCross_self]
        field_simp [hnorm_ne]; rw [hnorm_sq]
      rw [hN]; norm_num
  · rw [← lorentzInner_def, lorentzUnitNormal, lorentzInner_smul_right, lorentzInner_comm,
      lorentzNormalCross]
    fin_cases i <;> dsimp
    · rw [lorentzInner_lorentzCross_left, mul_zero]
    · rw [lorentzInner_lorentzCross_right, mul_zero]

/-- Second fundamental form coefficient $e = \langle N, X_{ss} \rangle_L$. -/
def lorentzSecondE (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 0 0 X p)

/-- Definitional unfolding of `lorentzSecondE`. -/
theorem lorentzSecondE_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondE X p =
      lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 0 0 X p) := rfl

/-- Second fundamental form coefficient $f = \langle N, X_{st} \rangle_L$. -/
def lorentzSecondF (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 0 1 X p)

/-- Definitional unfolding of `lorentzSecondF`. -/
theorem lorentzSecondF_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondF X p =
      lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 0 1 X p) := rfl

/-- Second fundamental form coefficient $g = \langle N, X_{tt} \rangle_L$. -/
def lorentzSecondG (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 1 1 X p)

/-- Definitional unfolding of `lorentzSecondG`. -/
theorem lorentzSecondG_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondG X p =
      lorentzInner (lorentzUnitNormal X p) (PseudoEuclidean.secondPartial 1 1 X p) := rfl

/-- Scalar triple-product formula for the second fundamental form coefficient $e$. -/
theorem lorentzSecondE_eq_det3 (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondE X p =
      det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
        (PseudoEuclidean.secondPartial 0 0 X p) / √(|lorentzMetricDisc X p|) := by
  rw [lorentzSecondE, lorentzUnitNormal, lorentzNorm_lorentzNormalCross, lorentzInner_smul_left,
    lorentzNormalCross, lorentzInner_lorentzCross_eq_det3, div_eq_inv_mul]

/-- Scalar triple-product formula for the second fundamental form coefficient $f$. -/
theorem lorentzSecondF_eq_det3 (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondF X p =
      det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
        (PseudoEuclidean.secondPartial 0 1 X p) / √(|lorentzMetricDisc X p|) := by
  rw [lorentzSecondF, lorentzUnitNormal, lorentzNorm_lorentzNormalCross, lorentzInner_smul_left,
    lorentzNormalCross, lorentzInner_lorentzCross_eq_det3, div_eq_inv_mul]

/-- Scalar triple-product formula for the second fundamental form coefficient $g$. -/
theorem lorentzSecondG_eq_det3 (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzSecondG X p =
      det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
        (PseudoEuclidean.secondPartial 1 1 X p) / √(|lorentzMetricDisc X p|) := by
  rw [lorentzSecondG, lorentzUnitNormal, lorentzNorm_lorentzNormalCross, lorentzInner_smul_left,
    lorentzNormalCross, lorentzInner_lorentzCross_eq_det3, div_eq_inv_mul]

/-- Scalar mean curvature of a parametrized surface $X$ in $\mathbb{L}^3$ (line 170):
$H = -\frac{1}{2} \frac{G(X_s, X_t, X_{ss}) - 2F(X_s, X_t, X_{st}) +
E(X_s, X_t, X_{tt})}{|E G - F^2|^{3/2}}$. -/
def lorentzMeanCurvature (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    (lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
      2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
      lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p)) /
    (|lorentzMetricDisc X p| ^ (3 / 2 : ℝ))

/-- Definitional unfolding of `lorentzMeanCurvature`. -/
theorem lorentzMeanCurvature_def (X : (Fin 2 → ℝ) → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzMeanCurvature X p =
      -(1 / 2 : ℝ) *
        (lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
          2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
          lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p)) /
        (|lorentzMetricDisc X p| ^ (3 / 2 : ℝ)) := rfl

private lemma rpow_three_halves_eq_mul_sqrt {r : ℝ} (hr : 0 ≤ r) :
    r ^ (3 / 2 : ℝ) = r * √r := by
  have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [h32, Real.rpow_add hr_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- **Mean curvature bridge (`PseudoEuclidean.meanCurv`)**: at any $C^2$ non-degenerate point where
mixed partials commute ($X_{st} = X_{ts}$), `lorentzMeanCurvature X p` equals
`PseudoEuclidean.meanCurv lorentzSign X (lorentzUnitNormal X) p`. -/
theorem lorentzMeanCurvature_eq_meanCurv {X : (Fin 2 → ℝ) → 𝕃³} {p : Fin 2 → ℝ}
    (hnd : lorentzMetricDisc X p ≠ 0)
    (hsymm : PseudoEuclidean.secondPartial 1 0 X p = PseudoEuclidean.secondPartial 0 1 X p) :
    lorentzMeanCurvature X p =
      PseudoEuclidean.meanCurv lorentzSign X (lorentzUnitNormal X) p := by
  let I := PseudoEuclidean.firstFundForm lorentzSign X p
  let II := PseudoEuclidean.secondFundForm lorentzSign X (lorentzUnitNormal X) p
  have hdet_eq : I.det = lorentzMetricDisc X p := (lorentzMetricDisc_eq_det_firstFundForm X p).symm
  have hinv_eq : I⁻¹ = I.det⁻¹ • I.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hI10 : I 1 0 = I 0 1 := PseudoEuclidean.firstFundForm_comm lorentzSign X p 1 0
  have hII00 : II 0 0 = lorentzSecondE X p := by
    change PseudoEuclidean.signedInner lorentzSign (PseudoEuclidean.secondPartial 0 0 X p)
        (lorentzUnitNormal X p) = _
    rw [PseudoEuclidean.signedInner_comm]; rfl
  have hII01 : II 0 1 = lorentzSecondF X p := by
    change PseudoEuclidean.signedInner lorentzSign (PseudoEuclidean.secondPartial 0 1 X p)
        (lorentzUnitNormal X p) = _
    rw [PseudoEuclidean.signedInner_comm]; rfl
  have hII10 : II 1 0 = lorentzSecondF X p := by
    change PseudoEuclidean.signedInner lorentzSign (PseudoEuclidean.secondPartial 1 0 X p)
        (lorentzUnitNormal X p) = _
    rw [hsymm, PseudoEuclidean.signedInner_comm]; rfl
  have hII11 : II 1 1 = lorentzSecondG X p := by
    change PseudoEuclidean.signedInner lorentzSign (PseudoEuclidean.secondPartial 1 1 X p)
        (lorentzUnitNormal X p) = _
    rw [PseudoEuclidean.signedInner_comm]; rfl
  have htrace : (PseudoEuclidean.shapeOp lorentzSign X (lorentzUnitNormal X) p).trace =
      (lorentzG X p * lorentzSecondE X p - 2 * lorentzF X p * lorentzSecondF X p +
        lorentzE X p * lorentzSecondG X p) / lorentzMetricDisc X p := by
    rw [PseudoEuclidean.shapeOp_def, hinv_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.adjugate_fin_two, hdet_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hI10]
    change (lorentzMetricDisc X p)⁻¹ *
      (I 1 1 * II 0 0 + -I 0 1 * II 1 0 + (-I 0 1 * II 0 1 + I 0 0 * II 1 1)) = _
    rw [hII00, hII01, hII10, hII11]
    change (lorentzMetricDisc X p)⁻¹ *
      (lorentzG X p * lorentzSecondE X p + -lorentzF X p * lorentzSecondF X p +
        (-lorentzF X p * lorentzSecondF X p + lorentzE X p * lorentzSecondG X p)) = _
    ring
  have hN_sq : PseudoEuclidean.signedInner lorentzSign
      (lorentzUnitNormal X p) (lorentzUnitNormal X p) =
      -lorentzMetricDisc X p / |lorentzMetricDisc X p| := by
    rw [← lorentzInner_def]
    rcases lt_or_gt_of_ne hnd with hlt | hgt
    · rw [lorentzInner_lorentzUnitNormal_self_of_isTimelike hlt, abs_of_neg hlt]
      field_simp [hlt.ne]
    · have hnorm_sq : lorentzNorm (lorentzNormalCross X p) ^ 2 = lorentzMetricDisc X p := by
        rw [lorentzNorm_sq, lorentzInner_lorentzNormalCross_self, abs_neg, abs_of_pos hgt]
      have hnorm_ne : lorentzNorm (lorentzNormalCross X p) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hnorm_sq; linarith
      have hN : lorentzInner (lorentzUnitNormal X p) (lorentzUnitNormal X p) = -1 := by
        rw [lorentzUnitNormal, lorentzInner_smul_left, lorentzInner_smul_right,
          lorentzInner_lorentzNormalCross_self]
        field_simp [hnorm_ne]; rw [hnorm_sq]
      rw [hN, abs_of_pos hgt]; field_simp [hgt.ne']
  rw [PseudoEuclidean.meanCurv_def, htrace, hN_sq, lorentzMeanCurvature_def,
    lorentzSecondE_eq_det3, lorentzSecondF_eq_det3, lorentzSecondG_eq_det3,
    rpow_three_halves_eq_mul_sqrt (abs_nonneg _)]
  have hsq_pos : 0 < √(|lorentzMetricDisc X p|) := Real.sqrt_pos.mpr (abs_pos.mpr hnd)
  have hsq_ne : √(|lorentzMetricDisc X p|) ≠ 0 := hsq_pos.ne'
  have habs_ne : |lorentzMetricDisc X p| ≠ 0 := abs_ne_zero.mpr hnd
  simp only [Nat.cast_ofNat]
  field_simp [hnd, hsq_ne, habs_ne]

/-- A spacelike surface $X$ in $\mathbb{L}^3$ is an **$\alpha$-singular maximal surface** on $U$
with respect to $\vec{v}$ (Eq. `\eqref{smequationlorentz}`, line 118) if at every $p \in U$, $X$ is
spacelike, $X(p) \in \mathbb{L}^3_+(\vec{v})$, and
$H(p) = \alpha \langle N(p), \vec{v} \rangle_L / \langle X(p), \vec{v} \rangle_L$. -/
def IsAlphaSingularMaximalOn (α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³) (U : Set (Fin 2 → ℝ)) :
    Prop :=
  ∀ p ∈ U,
    IsSpacelikeSurfaceAt X p ∧
      X p ∈ lorentzHalfSpace v ∧
      lorentzMeanCurvature X p =
        α * (lorentzInner (lorentzUnitNormal X p) v / lorentzInner (X p) v)

/-- Definitional unfolding of `IsAlphaSingularMaximalOn`. -/
theorem isAlphaSingularMaximalOn_def (α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³)
    (U : Set (Fin 2 → ℝ)) :
    IsAlphaSingularMaximalOn α v X U =
      (∀ p ∈ U,
        IsSpacelikeSurfaceAt X p ∧
          X p ∈ lorentzHalfSpace v ∧
          lorentzMeanCurvature X p =
            α * (lorentzInner (lorentzUnitNormal X p) v / lorentzInner (X p) v)) := rfl

@[simp, grind =]
theorem isAlphaSingularMaximalOn_iff (α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³)
    (U : Set (Fin 2 → ℝ)) :
    IsAlphaSingularMaximalOn α v X U ↔
      ∀ p ∈ U,
        IsSpacelikeSurfaceAt X p ∧
          X p ∈ lorentzHalfSpace v ∧
          lorentzMeanCurvature X p =
            α * (lorentzInner (lorentzUnitNormal X p) v / lorentzInner (X p) v) := Iff.rfl

/-- Monotonicity of `IsAlphaSingularMaximalOn` under subset inclusion. -/
theorem IsAlphaSingularMaximalOn.mono {α : ℝ} {v : 𝕃³} {X : (Fin 2 → ℝ) → 𝕃³}
    {U V : Set (Fin 2 → ℝ)} (h : IsAlphaSingularMaximalOn α v X U) (hVU : V ⊆ U) :
    IsAlphaSingularMaximalOn α v X V := fun p hp ↦ h p (hVU hp)

/-- Auxiliary Lorentzian PDE Eq. `\eqref{sin.min.lor.}` (line 174):
$G(X_s, X_t, X_{ss}) - 2F(X_s, X_t, X_{st}) + E(X_s, X_t, X_{tt}) =
\varepsilon \alpha \frac{E G - F^2}{\langle X, \vec{v} \rangle_L} (X_s, X_t, \vec{v})$. -/
def SatisfiesLorentzAuxEqOn (ε α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³)
    (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ U,
    lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
      2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
      lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
        (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p) =
      ε * α * (lorentzMetricDisc X p / lorentzInner (X p) v) *
        det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) v

/-- Definitional unfolding of `SatisfiesLorentzAuxEqOn`. -/
theorem satisfiesLorentzAuxEqOn_def (ε α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³)
    (U : Set (Fin 2 → ℝ)) :
    SatisfiesLorentzAuxEqOn ε α v X U =
      (∀ p ∈ U,
        lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
          2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
          lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p) =
          ε * α * (lorentzMetricDisc X p / lorentzInner (X p) v) *
            det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) v) := rfl

@[simp, grind =]
theorem satisfiesLorentzAuxEqOn_iff (ε α : ℝ) (v : 𝕃³) (X : (Fin 2 → ℝ) → 𝕃³)
    (U : Set (Fin 2 → ℝ)) :
    SatisfiesLorentzAuxEqOn ε α v X U ↔
      ∀ p ∈ U,
        lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
          2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
          lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p) =
          ε * α * (lorentzMetricDisc X p / lorentzInner (X p) v) *
            det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) v :=
  Iff.rfl

/-- **Exact bridge between Eq. (2) and Eq. (3) in $\mathbb{L}^3$**: for a spacelike surface $X$
in $\mathbb{L}^3_+(\vec{v})$ ($\varepsilon = -1$), `IsAlphaSingularMaximalOn α v X U` holds iff
$X$ is spacelike in $\mathbb{L}^3_+(\vec{v})$ and satisfies Eq. (3) with $\varepsilon = -1$ and
parameter $2 \alpha$. -/
theorem isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn (α : ℝ) (v : 𝕃³)
    (X : (Fin 2 → ℝ) → 𝕃³) (U : Set (Fin 2 → ℝ)) :
    IsAlphaSingularMaximalOn α v X U ↔
      (∀ p ∈ U, IsSpacelikeSurfaceAt X p ∧ X p ∈ lorentzHalfSpace v) ∧
        SatisfiesLorentzAuxEqOn (-1) (2 * α) v X U := by
  constructor
  · intro h
    refine ⟨fun p hp ↦ ⟨(h p hp).1, (h p hp).2.1⟩, fun p hp ↦ ?_⟩
    obtain ⟨hsp, _, hH⟩ := h p hp
    have hdisc : 0 < lorentzMetricDisc X p := hsp.1
    have habs : |lorentzMetricDisc X p| = lorentzMetricDisc X p := abs_of_pos hdisc
    have hrpow : |lorentzMetricDisc X p| ^ (3 / 2 : ℝ) =
        lorentzMetricDisc X p * √(lorentzMetricDisc X p) := by
      rw [habs, rpow_three_halves_eq_mul_sqrt hdisc.le]
    have hsq_pos : 0 < √(lorentzMetricDisc X p) := Real.sqrt_pos.mpr hdisc
    rw [lorentzMeanCurvature_def, hrpow, lorentzUnitNormal, lorentzNorm_lorentzNormalCross,
      habs, lorentzInner_smul_left, lorentzNormalCross, lorentzInner_lorentzCross_eq_det3] at hH
    have hmul := congrArg (fun x ↦ -2 * (lorentzMetricDisc X p * √(lorentzMetricDisc X p)) * x) hH
    have hlhs :
        -2 * (lorentzMetricDisc X p * √(lorentzMetricDisc X p)) *
          (-(1 / 2 : ℝ) *
            (lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
                (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
              2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
                (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
              lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
                (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p)) /
            (lorentzMetricDisc X p * √(lorentzMetricDisc X p))) =
          lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
              (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
            2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
              (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
            lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
              (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p) := by
      field_simp [hdisc.ne', hsq_pos.ne']
    have hrhs :
        -2 * (lorentzMetricDisc X p * √(lorentzMetricDisc X p)) *
          (α * ((√(lorentzMetricDisc X p))⁻¹ *
            det3 (PseudoEuclidean.coordPartial 0 X p)
              (PseudoEuclidean.coordPartial 1 X p) v / lorentzInner (X p) v)) =
          -1 * (2 * α) * (lorentzMetricDisc X p / lorentzInner (X p) v) *
            det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) v := by
      field_simp [hsq_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  · rintro ⟨hreg, haux⟩ p hp
    obtain ⟨hsp, hhalf⟩ := hreg p hp
    have hdisc : 0 < lorentzMetricDisc X p := hsp.1
    have habs : |lorentzMetricDisc X p| = lorentzMetricDisc X p := abs_of_pos hdisc
    have hrpow : |lorentzMetricDisc X p| ^ (3 / 2 : ℝ) =
        lorentzMetricDisc X p * √(lorentzMetricDisc X p) := by
      rw [habs, rpow_three_halves_eq_mul_sqrt hdisc.le]
    have hsq_pos : 0 < √(lorentzMetricDisc X p) := Real.sqrt_pos.mpr hdisc
    refine ⟨hsp, hhalf, ?_⟩
    rw [lorentzMeanCurvature_def, hrpow, haux p hp, lorentzUnitNormal,
      lorentzNorm_lorentzNormalCross, habs, lorentzInner_smul_left, lorentzNormalCross,
      lorentzInner_lorentzCross_eq_det3]
    field_simp [hdisc.ne', hsq_pos.ne']

/-- **Euclidean counterpart of Eq. (3)** (Section 2, line 176): for a $C^2$ surface
$X : \mathbb{R}^2 \to \mathbb{R}^3$ on $U$, `IsSingularMinimalOn α v X U` holds iff at every
$p \in U$, $X$ is regular in $\mathbb{R}^3_+(\vec{v})$ and satisfies the auxiliary determinant
equation without $\varepsilon$:
$G(X_s, X_t, X_{ss}) - 2F(X_s, X_t, X_{st}) + E(X_s, X_t, X_{tt}) =
\alpha \frac{EG - F^2}{\langle X, \vec{v} \rangle} (X_s, X_t, \vec{v})$. -/
theorem isSingularMinimalOn_iff_euclideanAuxEqOn {α : ℝ} {v : ℝ³} {X : ℝ² → ℝ³}
    {U : Set ℝ²} (hX : ∀ p ∈ U, ContDiffAt ℝ 2 X p) :
    IsSingularMinimalOn α v X U ↔
      ∀ p ∈ U,
        ParametricSurface.normalCross X p ≠ 0 ∧
          X p ∈ euclideanHalfSpace v ∧
          let I := ParametricSurface.firstFundForm X p
          let Xs := (ParametricSurface.paramTangent X p 0).ofLp
          let Xt := (ParametricSurface.paramTangent X p 1).ofLp
          let Xss := (ParametricSurface.paramSecondDeriv X p 0 0).ofLp
          let Xst := (ParametricSurface.paramSecondDeriv X p 0 1).ofLp
          let Xtt := (ParametricSurface.paramSecondDeriv X p 1 1).ofLp
          I 1 1 * det3 Xs Xt Xss - 2 * I 0 1 * det3 Xs Xt Xst + I 0 0 * det3 Xs Xt Xtt =
            α * ((I 0 0 * I 1 1 - I 0 1 ^ 2) / inner ℝ (X p) v) * det3 Xs Xt v.ofLp := by
  refine forall₂_congr fun p hp ↦ ?_
  refine and_congr_right fun hnc ↦ and_congr_right fun _ ↦ ?_
  have hI_symm : ParametricSurface.firstFundForm X p 1 0 =
      ParametricSurface.firstFundForm X p 0 1 :=
    ((ParametricSurface.firstFundForm_isSymm X p).apply 1 0).symm
  have hdet_eq :
      ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
          ParametricSurface.firstFundForm X p 0 1 ^ 2 =
        ‖ParametricSurface.normalCross X p‖ ^ 2 := by
    rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two, hI_symm]
    ring
  have hdet_ne :
      ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
          ParametricSurface.firstFundForm X p 0 1 ^ 2 ≠ 0 := by
    rw [hdet_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hnorm_ne : ‖ParametricSurface.normalCross X p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hdet3_nc : ∀ w : ℝ³,
      det3 (ParametricSurface.paramTangent X p 0).ofLp
          (ParametricSurface.paramTangent X p 1).ofLp w.ofLp =
        inner ℝ w (ParametricSurface.normalCross X p) := fun w ↦ by
    rw [ParametricSurface.normalCross_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm, det3_apply]
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three]
    ring
  have hII00 : ParametricSurface.secondFundFormMat X p 0 0 =
      ‖ParametricSurface.normalCross X p‖⁻¹ *
        det3 (ParametricSurface.paramTangent X p 0).ofLp
          (ParametricSurface.paramTangent X p 1).ofLp
          (ParametricSurface.paramSecondDeriv X p 0 0).ofLp := by
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
      real_inner_smul_right, hdet3_nc]
  have hII01 : ParametricSurface.secondFundFormMat X p 0 1 =
      ‖ParametricSurface.normalCross X p‖⁻¹ *
        det3 (ParametricSurface.paramTangent X p 0).ofLp
          (ParametricSurface.paramTangent X p 1).ofLp
          (ParametricSurface.paramSecondDeriv X p 0 1).ofLp := by
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
      real_inner_smul_right, hdet3_nc]
  have hII11 : ParametricSurface.secondFundFormMat X p 1 1 =
      ‖ParametricSurface.normalCross X p‖⁻¹ *
        det3 (ParametricSurface.paramTangent X p 0).ofLp
          (ParametricSurface.paramTangent X p 1).ofLp
          (ParametricSurface.paramSecondDeriv X p 1 1).ofLp := by
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
      real_inner_smul_right, hdet3_nc]
  have hNv : inner ℝ (ParametricSurface.unitNormal X p) v =
      ‖ParametricSurface.normalCross X p‖⁻¹ *
        det3 (ParametricSurface.paramTangent X p 0).ofLp
          (ParametricSurface.paramTangent X p 1).ofLp v.ofLp := by
    rw [ParametricSurface.unitNormal_def, real_inner_smul_left, real_inner_comm, hdet3_nc]
  rw [ParametricSurface.meanCurvature_eq_div_symm (hX p hp) hnc, hII00, hII01, hII11, hNv]
  constructor <;> intro h
  · have hmul := congrArg (fun x ↦
        (ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
          ParametricSurface.firstFundForm X p 0 1 ^ 2) *
          ‖ParametricSurface.normalCross X p‖ * x) h
    have hL :
        (ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
            ParametricSurface.firstFundForm X p 0 1 ^ 2) *
          ‖ParametricSurface.normalCross X p‖ *
          (2 *
            ((‖ParametricSurface.normalCross X p‖⁻¹ *
                  det3 (ParametricSurface.paramTangent X p 0).ofLp
                    (ParametricSurface.paramTangent X p 1).ofLp
                    (ParametricSurface.paramSecondDeriv X p 0 0).ofLp *
                ParametricSurface.firstFundForm X p 1 1 -
              2 *
                  (‖ParametricSurface.normalCross X p‖⁻¹ *
                    det3 (ParametricSurface.paramTangent X p 0).ofLp
                      (ParametricSurface.paramTangent X p 1).ofLp
                      (ParametricSurface.paramSecondDeriv X p 0 1).ofLp) *
                ParametricSurface.firstFundForm X p 0 1 +
              ‖ParametricSurface.normalCross X p‖⁻¹ *
                  det3 (ParametricSurface.paramTangent X p 0).ofLp
                    (ParametricSurface.paramTangent X p 1).ofLp
                    (ParametricSurface.paramSecondDeriv X p 1 1).ofLp *
                ParametricSurface.firstFundForm X p 0 0) /
            (2 *
              (ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
                ParametricSurface.firstFundForm X p 0 1 ^ 2)))) =
          ParametricSurface.firstFundForm X p 1 1 *
              det3 (ParametricSurface.paramTangent X p 0).ofLp
                (ParametricSurface.paramTangent X p 1).ofLp
                (ParametricSurface.paramSecondDeriv X p 0 0).ofLp -
            2 * ParametricSurface.firstFundForm X p 0 1 *
              det3 (ParametricSurface.paramTangent X p 0).ofLp
                (ParametricSurface.paramTangent X p 1).ofLp
                (ParametricSurface.paramSecondDeriv X p 0 1).ofLp +
            ParametricSurface.firstFundForm X p 0 0 *
              det3 (ParametricSurface.paramTangent X p 0).ofLp
                (ParametricSurface.paramTangent X p 1).ofLp
                (ParametricSurface.paramSecondDeriv X p 1 1).ofLp := by
      field_simp [hdet_ne, hnorm_ne]
    have hR :
        (ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
            ParametricSurface.firstFundForm X p 0 1 ^ 2) *
          ‖ParametricSurface.normalCross X p‖ *
          (α *
            (‖ParametricSurface.normalCross X p‖⁻¹ *
                det3 (ParametricSurface.paramTangent X p 0).ofLp
                  (ParametricSurface.paramTangent X p 1).ofLp v.ofLp /
              inner ℝ (X p) v)) =
          α *
              ((ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
                  ParametricSurface.firstFundForm X p 0 1 ^ 2) /
                inner ℝ (X p) v) *
            det3 (ParametricSurface.paramTangent X p 0).ofLp
              (ParametricSurface.paramTangent X p 1).ofLp v.ofLp := by
      field_simp [hnorm_ne]
    rw [hL, hR] at hmul; exact hmul
  · have hmul := congrArg (fun x ↦
        ((ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
            ParametricSurface.firstFundForm X p 0 1 ^ 2) *
          ‖ParametricSurface.normalCross X p‖)⁻¹ * x) h
    field_simp [hdet_ne, hnorm_ne] at hmul ⊢
    linarith

/-- Standard Lorentzian ruled surface parametrization
$X(s, t) = \gamma(s) + t w(s)$ in $\mathbb{L}^3$. -/
def lorentzRuledSurface (γ w : ℝ → 𝕃³) (p : Fin 2 → ℝ) : 𝕃³ :=
  γ (p 0) + p 1 • w (p 0)

/-- Definitional unfolding of `lorentzRuledSurface`. -/
theorem lorentzRuledSurface_def (γ w : ℝ → 𝕃³) (p : Fin 2 → ℝ) :
    lorentzRuledSurface γ w p = γ (p 0) + p 1 • w (p 0) := rfl

@[simp, grind =]
theorem lorentzRuledSurface_apply (γ w : ℝ → 𝕃³) (s t : ℝ) :
    lorentzRuledSurface γ w ![s, t] = γ s + t • w s := rfl

private lemma update_fin2_zero (p : Fin 2 → ℝ) (r : ℝ) :
    Function.update p 0 r = ![r, p 1] := by
  ext i; fin_cases i <;> simp

private lemma update_fin2_one (p : Fin 2 → ℝ) (r : ℝ) :
    Function.update p 1 r = ![p 0, r] := by
  ext i; fin_cases i <;> simp

/-- First coordinate partial derivatives of a `C¹` Lorentzian ruled surface. -/
theorem coordPartial_lorentzRuledSurface {γ w : ℝ → 𝕃³} {p : Fin 2 → ℝ}
    (hγ : DifferentiableAt ℝ γ (p 0)) (hw : DifferentiableAt ℝ w (p 0)) (i : Fin 2) :
    PseudoEuclidean.coordPartial i (lorentzRuledSurface γ w) p =
      if i = 0 then deriv γ (p 0) + p 1 • deriv w (p 0) else w (p 0) := by
  fin_cases i <;> dsimp
  · refine HasDerivAt.coordPartial_eq ?_
    have hfun : (fun r ↦ lorentzRuledSurface γ w (Function.update p 0 r)) =
        fun r ↦ γ r + p 1 • w r := by
      funext r; simp [update_fin2_zero]
    rw [hfun]
    exact hγ.hasDerivAt.add ((hasDerivAt_const (p 0) (p 1)).smul hw.hasDerivAt |>.congr_deriv
      (by simp))
  · refine HasDerivAt.coordPartial_eq ?_
    have hfun : (fun r ↦ lorentzRuledSurface γ w (Function.update p 1 r)) =
        fun r ↦ γ (p 0) + r • w (p 0) := by
      funext r; simp [update_fin2_one]
    rw [hfun]
    exact ((hasDerivAt_const (p 1) (γ (p 0))).add
      ((hasDerivAt_id' (p 1)).smul_const (w (p 0)))).congr_deriv (by simp)

/-- Second coordinate partial derivatives of a `C²` Lorentzian ruled surface. -/
theorem secondPartial_lorentzRuledSurface {γ w : ℝ → 𝕃³} {p : Fin 2 → ℝ}
    (hγ : ContDiffAt ℝ 2 γ (p 0)) (hw : ContDiffAt ℝ 2 w (p 0)) (i j : Fin 2) :
    PseudoEuclidean.secondPartial i j (lorentzRuledSurface γ w) p =
      match i, j with
      | 0, 0 => deriv (deriv γ) (p 0) + p 1 • deriv (deriv w) (p 0)
      | 0, 1 => deriv w (p 0)
      | 1, 0 => deriv w (p 0)
      | 1, 1 => 0 := by
  have hγ_ev : ∀ᶠ s in nhds (p 0), DifferentiableAt ℝ γ s :=
    ((hγ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  have hw_ev : ∀ᶠ s in nhds (p 0), DifferentiableAt ℝ w s :=
    ((hw.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) (p 0) := by
    have hfn : deriv γ = fun t ↦ fderiv ℝ γ t 1 := by funext t; rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ 𝕃³ 1).differentiableAt.comp (p 0)
      ((hγ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hdw_diff : DifferentiableAt ℝ (deriv w) (p 0) := by
    have hfn : deriv w = fun t ↦ fderiv ℝ w t 1 := by funext t; rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ 𝕃³ 1).differentiableAt.comp (p 0)
      ((hw.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hw_diff : DifferentiableAt ℝ w (p 0) := hw.differentiableAt (by norm_num)
  fin_cases j <;> fin_cases i <;> dsimp <;> rw [PseudoEuclidean.secondPartial_def]
  · rw [PseudoEuclidean.coordPartial_def]
    have hev : (fun r ↦ PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w)
        (Function.update p 0 r)) =ᶠ[nhds (p 0)] fun r ↦ deriv γ r + p 1 • deriv w r := by
      filter_upwards [hγ_ev, hw_ev] with r hγr hwr
      have hupd0 : Function.update p 0 r 0 = r := by simp
      have hupd1 : Function.update p 0 r 1 = p 1 := by simp
      rw [coordPartial_lorentzRuledSurface (hupd0 ▸ hγr) (hupd0 ▸ hwr) 0, hupd0, hupd1]; rfl
    rw [hev.deriv_eq]
    exact (hdγ_diff.hasDerivAt.add ((hasDerivAt_const (p 0) (p 1)).smul hdw_diff.hasDerivAt
      |>.congr_deriv (by simp))).deriv
  · rw [PseudoEuclidean.coordPartial_def]
    have hfun : (fun r ↦ PseudoEuclidean.coordPartial 0 (lorentzRuledSurface γ w)
        (Function.update p 1 r)) = fun r ↦ deriv γ (p 0) + r • deriv w (p 0) := by
      funext r
      have hupd0 : Function.update p 1 r 0 = p 0 := by simp
      have hupd1 : Function.update p 1 r 1 = r := by simp
      rw [coordPartial_lorentzRuledSurface (hupd0 ▸ hγ.differentiableAt (by norm_num))
        (hupd0 ▸ hw_diff) 0, hupd0, hupd1]; rfl
    rw [hfun]
    have hd := ((hasDerivAt_const (p 1) (deriv γ (p 0))).add
      ((hasDerivAt_id' (p 1)).smul_const (deriv w (p 0)))).deriv
    simpa using hd
  · rw [PseudoEuclidean.coordPartial_def]
    have hev : (fun r ↦ PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w)
        (Function.update p 0 r)) =ᶠ[nhds (p 0)] fun r ↦ w r := by
      filter_upwards [hγ_ev, hw_ev] with r hγr hwr
      have hupd0 : Function.update p 0 r 0 = r := by simp
      rw [coordPartial_lorentzRuledSurface (hupd0 ▸ hγr) (hupd0 ▸ hwr) 1, hupd0]; rfl
    rw [hev.deriv_eq]
  · rw [PseudoEuclidean.coordPartial_def]
    have hfun : (fun r ↦ PseudoEuclidean.coordPartial 1 (lorentzRuledSurface γ w)
        (Function.update p 1 r)) = fun _ ↦ w (p 0) := by
      funext r
      have hupd0 : Function.update p 1 r 0 = p 0 := by simp
      rw [coordPartial_lorentzRuledSurface (hupd0 ▸ hγ.differentiableAt (by norm_num))
        (hupd0 ▸ hw_diff) 1, hupd0]; rfl
    rw [hfun, deriv_const]

/-- A Lorentzian ruling direction field $w : \mathbb{R} \to \mathbb{L}^3$ is **cylindrical** on
$I$ if $w'(s) = 0$ for every $s \in I$. -/
def IsLorentzCylindricalOn (w : ℝ → 𝕃³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, deriv w s = 0

@[simp, grind =]
theorem isLorentzCylindricalOn_iff (w : ℝ → 𝕃³) (I : Set ℝ) :
    IsLorentzCylindricalOn w I ↔ ∀ s ∈ I, deriv w s = 0 := Iff.rfl

/-- A parametrized surface $X : (\mathrm{Fin}\,2 \to \mathbb{R}) \to \mathbb{L}^3$ is **planar**
on $U$ if its image lies in a Lorentzian affine plane $\langle X(p), n \rangle_L = c$ for some
$n \ne 0$. -/
def IsLorentzPlanarOn (X : (Fin 2 → ℝ) → 𝕃³) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ n : 𝕃³, ∃ c : ℝ, n ≠ 0 ∧ ∀ p ∈ U, lorentzInner (X p) n = c

@[simp, grind =]
theorem isLorentzPlanarOn_iff (X : (Fin 2 → ℝ) → 𝕃³) (U : Set (Fin 2 → ℝ)) :
    IsLorentzPlanarOn X U ↔ ∃ n : 𝕃³, ∃ c : ℝ, n ≠ 0 ∧ ∀ p ∈ U, lorentzInner (X p) n = c :=
  Iff.rfl

private lemma hasDerivAt_lorentzCatenary (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (![0, Real.sinh r, Real.cosh r] : 𝕃³))
      ![0, Real.cosh s, Real.sinh s] s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact hasDerivAt_const s 0
  · exact Real.hasDerivAt_sinh s
  · exact Real.hasDerivAt_cosh s

private lemma hasDerivAt_lorentzCatenary_deriv (s : ℝ) :
    HasDerivAt (deriv (fun r : ℝ ↦ (![0, Real.sinh r, Real.cosh r] : 𝕃³)))
      ![0, Real.sinh s, Real.cosh s] s := by
  have hdfun : deriv (fun r : ℝ ↦ (![0, Real.sinh r, Real.cosh r] : 𝕃³)) =
      fun r ↦ ![0, Real.cosh r, Real.sinh r] := by
    funext r; exact (hasDerivAt_lorentzCatenary r).deriv
  rw [hdfun]
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact hasDerivAt_const s 0
  · exact Real.hasDerivAt_cosh s
  · exact Real.hasDerivAt_sinh s

/-- Benchmark witness: the Lorentzian hyperbolic-catenary cylinder
$(s, t) \mapsto (t, \sinh s, \cosh s)$ is spacelike everywhere, lies in the half-space
$\mathbb{L}^3_+(\vec{v})$ for $\vec{v} = (0, 0, -1)$, satisfies Eq. `\eqref{sin.min.lor.}` with
$\varepsilon = -1, \alpha = 1$, and is $(1/2)$-singular maximal
(`IsAlphaSingularMaximalOn (1/2)`). -/
theorem satisfiesLorentzAuxEqOn_lorentzCatenaryCylinder :
    let v : 𝕃³ := ![0, 0, -1]
    let X : (Fin 2 → ℝ) → 𝕃³ := fun p ↦ ![p 1, Real.sinh (p 0), Real.cosh (p 0)]
    (∀ p, IsSpacelikeSurfaceAt X p ∧ X p ∈ lorentzHalfSpace v) ∧
      SatisfiesLorentzAuxEqOn (-1) 1 v X Set.univ ∧
      IsAlphaSingularMaximalOn (1 / 2 : ℝ) v X Set.univ := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w₀ : 𝕃³ := ![1, 0, 0]
  let γ : ℝ → 𝕃³ := fun s ↦ ![0, Real.sinh s, Real.cosh s]
  let X : (Fin 2 → ℝ) → 𝕃³ := fun p ↦ ![p 1, Real.sinh (p 0), Real.cosh (p 0)]
  have hX_ruled : X = lorentzRuledSurface γ (fun _ ↦ w₀) := by
    funext p; ext k; fin_cases k <;> simp [X, γ, w₀, lorentzRuledSurface]
  have hγ_diff : ∀ s, DifferentiableAt ℝ γ s :=
    fun s ↦ (hasDerivAt_lorentzCatenary s).differentiableAt
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]
    intro k; fin_cases k
    · exact contDiff_const
    · exact contDiff_id.sinh
    · exact contDiff_id.cosh
  have hX_tan : ∀ p : Fin 2 → ℝ, ∀ i : Fin 2,
      PseudoEuclidean.coordPartial i X p =
        if i = 0 then ![0, Real.cosh (p 0), Real.sinh (p 0)] else w₀ := fun p i ↦ by
    rw [hX_ruled, coordPartial_lorentzRuledSurface (hγ_diff (p 0)) (differentiableAt_const w₀),
      deriv_const, smul_zero, add_zero, (hasDerivAt_lorentzCatenary (p 0)).deriv]
  have hX_sec : ∀ p : Fin 2 → ℝ, ∀ i j : Fin 2,
      PseudoEuclidean.secondPartial i j X p =
        if i = 0 ∧ j = 0 then ![0, Real.sinh (p 0), Real.cosh (p 0)] else 0 := fun p i j ↦ by
    rw [hX_ruled, secondPartial_lorentzRuledSurface (hγ_cd.contDiffAt) contDiffAt_const,
      (hasDerivAt_lorentzCatenary_deriv (p 0)).deriv]
    have hdw : deriv (fun _ : ℝ ↦ w₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    fin_cases i <;> fin_cases j <;> simp [hdw]
  have hE : ∀ p, lorentzE X p = 1 := fun p ↦ by
    rw [lorentzE, hX_tan p 0, lorentzInner_apply]; simp only [↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_add]
    linarith [Real.cosh_sq_sub_sinh_sq (p 0)]
  have hF : ∀ p, lorentzF X p = 0 := fun p ↦ by
    rw [lorentzF, hX_tan p 0, hX_tan p 1, lorentzInner_apply]; simp [w₀]
  have hG : ∀ p, lorentzG X p = 1 := fun p ↦ by
    rw [lorentzG, hX_tan p 1, lorentzInner_apply]; simp [w₀]
  have hdisc : ∀ p, lorentzMetricDisc X p = 1 := fun p ↦ by
    rw [lorentzMetricDisc, hE p, hF p, hG p]; norm_num
  have hsp : ∀ p, IsSpacelikeSurfaceAt X p ∧ X p ∈ lorentzHalfSpace v := fun p ↦ by
    refine ⟨⟨by rw [hdisc p]; norm_num, by rw [hE p]; norm_num⟩, ?_⟩
    rw [mem_lorentzHalfSpace_iff, lorentzInner_apply]
    simpa [X, v] using Real.cosh_pos (p 0)
  have haux : SatisfiesLorentzAuxEqOn (-1) 1 v X Set.univ := fun p _ ↦ by
    rw [hG p, hF p, hE p, hdisc p, hX_tan p 0, hX_tan p 1, hX_sec p 0 0, hX_sec p 0 1,
      hX_sec p 1 1]
    simp only [↓reduceIte, and_self, and_false, one_ne_zero, det3_zero_right, mul_zero,
      sub_zero, add_zero, one_mul, lorentzInner_apply]
    have hdet_Xss : det3 ![0, Real.cosh (p 0), Real.sinh (p 0)] w₀
        ![0, Real.sinh (p 0), Real.cosh (p 0)] = -1 := by
      rw [det3_apply]
      simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith [Real.cosh_sq_sub_sinh_sq (p 0)]
    have hdet_v : det3 ![0, Real.cosh (p 0), Real.sinh (p 0)] w₀ v = Real.cosh (p 0) := by
      rw [det3_apply]
      simp only [w₀, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hXv : (X p 0 * v 0 + X p 1 * v 1 - X p 2 * v 2) = Real.cosh (p 0) := by
      simp [X, v]
    rw [hdet_Xss, hdet_v, hXv]
    have hc0 : Real.cosh (p 0) ≠ 0 := (Real.cosh_pos (p 0)).ne'
    field_simp [hc0]
  have hmax : IsAlphaSingularMaximalOn (1 / 2 : ℝ) v X Set.univ := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn (1 / 2 : ℝ) v X Set.univ).mpr
      ⟨fun p _ ↦ hsp p, ?_⟩
    have h2 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2]; exact haux
  exact ⟨hsp, haux, hmax⟩

/-- Literal Eq. `\eqref{smequationlorentz}` disproof of the Section 2 factor-of-2 discrepancy
(`arXiv:2308.05499v1`, lines 118 and 170–174): the hyperbolic-catenary cylinder
$X(s, t) = (t, \sinh s, \cosh s)$ satisfies Eq. `\eqref{sin.min.lor.}` with $\varepsilon = -1$
and $\alpha = 1$, yet is **not** $1$-singular maximal in the sense of
`\eqref{smequationlorentz}` (`¬ IsAlphaSingularMaximalOn 1 v X Set.univ`). -/
theorem not_isAlphaSingularMaximalOn_one_lorentzCatenaryCylinder :
    let v : 𝕃³ := ![0, 0, -1]
    let X : (Fin 2 → ℝ) → 𝕃³ := fun p ↦ ![p 1, Real.sinh (p 0), Real.cosh (p 0)]
    SatisfiesLorentzAuxEqOn (-1) 1 v X Set.univ ∧ ¬ IsAlphaSingularMaximalOn 1 v X Set.univ := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let X : (Fin 2 → ℝ) → 𝕃³ := fun p ↦ ![p 1, Real.sinh (p 0), Real.cosh (p 0)]
  obtain ⟨hsp, haux, _⟩ := satisfiesLorentzAuxEqOn_lorentzCatenaryCylinder
  refine ⟨haux, fun h1 ↦ ?_⟩
  have haux2 : SatisfiesLorentzAuxEqOn (-1) (2 * 1) v X Set.univ :=
    ((isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn 1 v X Set.univ).mp h1).2
  let p₀ : Fin 2 → ℝ := ![0, 0]
  have h1_p := haux p₀ (mem_univ p₀)
  have h2_p := haux2 p₀ (mem_univ p₀)
  have heq :
      -1 * 1 * (lorentzMetricDisc X p₀ / lorentzInner (X p₀) v) *
          det3 (PseudoEuclidean.coordPartial 0 X p₀) (PseudoEuclidean.coordPartial 1 X p₀) v =
        -1 * (2 * 1) * (lorentzMetricDisc X p₀ / lorentzInner (X p₀) v) *
          det3 (PseudoEuclidean.coordPartial 0 X p₀) (PseudoEuclidean.coordPartial 1 X p₀) v :=
    h1_p.symm.trans h2_p
  let w₀ : 𝕃³ := ![1, 0, 0]
  let γ : ℝ → 𝕃³ := fun s ↦ ![0, Real.sinh s, Real.cosh s]
  have hX_ruled : X = lorentzRuledSurface γ (fun _ ↦ w₀) := by
    funext p; ext k; fin_cases k <;> simp [X, γ, w₀, lorentzRuledSurface]
  have hp0 : p₀ 0 = 0 := rfl
  have hX0 : PseudoEuclidean.coordPartial 0 X p₀ = ![0, 1, 0] := by
    rw [hX_ruled, coordPartial_lorentzRuledSurface
      (hp0 ▸ (hasDerivAt_lorentzCatenary 0).differentiableAt)
      (differentiableAt_const w₀) 0]
    simp only [↓reduceIte, hp0, deriv_const, smul_zero, add_zero]
    exact (hasDerivAt_lorentzCatenary 0).deriv.trans (by simp)
  have hX1 : PseudoEuclidean.coordPartial 1 X p₀ = ![1, 0, 0] := by
    rw [hX_ruled, coordPartial_lorentzRuledSurface
      (hp0 ▸ (hasDerivAt_lorentzCatenary 0).differentiableAt)
      (differentiableAt_const w₀) 1]
    simp [w₀]
  have hdet_v : det3 (PseudoEuclidean.coordPartial 0 X p₀)
      (PseudoEuclidean.coordPartial 1 X p₀) v = 1 := by
    rw [hX0, hX1, det3_apply]
    simp [v]
  have hdisc_pos : 0 < lorentzMetricDisc X p₀ := (hsp p₀).1.1
  have hXv_pos : 0 < lorentzInner (X p₀) v := (hsp p₀).2
  have hfrac_pos : 0 < lorentzMetricDisc X p₀ / lorentzInner (X p₀) v :=
    div_pos hdisc_pos hXv_pos
  rw [hdet_v, mul_one] at heq
  linarith

end LorentzSurfaces

end Papers.arxiv_2308_05499

end
