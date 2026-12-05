module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.CyclicCurvature

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cyclic Homogeneous $(\alpha, \beta)$ Metrics of Douglas Type

Formalization of Section 4 (Eq. `(4.1)`, Lemma 4.1, and Theorem 1.4) of Ju Tan and Ming Xu,
"Cyclic Finser metrics on homogeneous spaces" (`arXiv:2304.01034`).

## Main definitions

* `Papers.arxiv_2304_01034.alphaBetaNorm`: homogeneous $(\alpha, \beta)$ function
  $F(y) = \sqrt{\alpha(y, y)}\,\phi(\alpha(X, y) / \sqrt{\alpha(y, y)})$.
* `Papers.arxiv_2304_01034.alphaBetaPhi`: auxiliary differential expression
  $\Phi(r) = \phi(r)\phi'(r) - r\phi'(r)^2 - r\phi(r)\phi''(r)$.
* `Papers.arxiv_2304_01034.IsRiemannianAlphaBeta`: quadratic $(\alpha, \beta)$ Riemannian
  condition $F(y)^2 = c_1 \alpha(X, y)^2 + c_2 \alpha(y, y)$.
* `Papers.arxiv_2304_01034.IsCyclicBilinForm`: cyclic condition for a bilinear form $\alpha$ on
  a reductive decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$.
* `Papers.arxiv_2304_01034.alphaBetaPsi`: homogeneous polynomial $\Psi(u, v, y)$ appearing in
  Lemma 4.1 and Theorem 1.4.

## Main results

* `Papers.arxiv_2304_01034.alphaBetaNorm_zero`,
  `Papers.arxiv_2304_01034.alphaBetaNorm_smul_pos`: vanishing at $0$ and positive $1$-homogeneity
  of `alphaBetaNorm`.
* **Eq. `(4.1)`**: `Papers.arxiv_2304_01034.fundamentalTensor_alphaBetaNorm`
  computes `FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y u v` explicitly.
* **Lemma 4.1**:
  `Papers.arxiv_2304_01034.isCyclicFinsler_alphaBetaNorm_iff_mul_eq_zero` characterizes when a
  homogeneous Douglas $(\alpha, \beta)$ metric with cyclic $\alpha$ is cyclic via
  $\Phi(r)\,\Psi(u, v, y) = 0$.
* **ODE rigidity**: `Papers.arxiv_2304_01034.exists_sq_eq_quad_of_alphaBetaPhi_eq_zero` proves
  that solutions to $\Phi(r) = 0$ on $(-b_0, b_0)$ satisfy $\phi(r)^2 = c_1 r^2 + c_2$.
* **Theorem 1.4**:
  `Papers.arxiv_2304_01034.isCyclicFinsler_alphaBetaNorm_iff_psi_eq_zero` and
  `Papers.arxiv_2304_01034.isCyclicFinsler_alphaBetaNorm_iff_eq` establish the characterization
  $\Psi(u, v, y) = 0$ for non-Riemannian homogeneous Douglas $(\alpha, \beta)$ metrics with
  $X \ne 0$.

## Source correspondence

* Section 4 (`arXiv:2304.01034`, lines 571–660): Eq. `(4.1)`, Lemma 4.1, and Theorem 1.4.
-/

namespace Papers.arxiv_2304_01034

public section

open Filter Set Topology
open scoped ContDiff Polynomial

/-! ### 1. $(\alpha, \beta)$ Norms, Cyclic Inner Products, and Auxiliary Polynomials -/

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The $(\alpha, \beta)$ function $F(y) = \sqrt{\alpha(y, y)}\,\phi(\alpha(X, y) /
\sqrt{\alpha(y, y)})$ determined by a bilinear form $\alpha$, a vector $X$, and a smooth
function $\phi : \mathbb{R} \to \mathbb{R}$. -/
@[expose]
noncomputable def alphaBetaNorm (α : LinearMap.BilinForm ℝ V) (X : V) (φ : ℝ → ℝ) (y : V) : ℝ :=
  Real.sqrt (α y y) * φ (α X y / Real.sqrt (α y y))

/-- Pointwise evaluation of `alphaBetaNorm`. -/
theorem alphaBetaNorm_apply (α : LinearMap.BilinForm ℝ V) (X : V) (φ : ℝ → ℝ) (y : V) :
    alphaBetaNorm α X φ y = Real.sqrt (α y y) * φ (α X y / Real.sqrt (α y y)) := rfl

/-- At `y = 0`, `alphaBetaNorm α X φ 0 = 0`. -/
@[simp]
theorem alphaBetaNorm_zero (α : LinearMap.BilinForm ℝ V) (X : V) (φ : ℝ → ℝ) :
    alphaBetaNorm α X φ 0 = 0 := by
  simp [alphaBetaNorm_apply]

/-- Positive homogeneity of `alphaBetaNorm` for positive scalars `t > 0`. -/
theorem alphaBetaNorm_smul_pos {α : LinearMap.BilinForm ℝ V} (X : V) (φ : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (y : V) :
    alphaBetaNorm α X φ (t • y) = t * alphaBetaNorm α X φ y := by
  have hbilin : α (t • y) (t • y) = t ^ 2 * α y y := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hsqrt : Real.sqrt (α (t • y) (t • y)) = t * Real.sqrt (α y y) := by
    rw [hbilin, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [alphaBetaNorm_apply, alphaBetaNorm_apply, hsqrt]
  by_cases hs : Real.sqrt (α y y) = 0
  · simp [hs]
  · have hlin : α X (t • y) = t * α X y := by simp [map_smul, smul_eq_mul]
    rw [hlin, mul_div_mul_left _ _ ht.ne', mul_assoc]

/-- The auxiliary function $\Phi(r) = \phi(r)\phi'(r) - r\phi'(r)^2 - r\phi(r)\phi''(r)$
from Lemma 4.1. -/
@[expose]
noncomputable def alphaBetaPhi (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  φ r * deriv φ r - r * (deriv φ r) ^ 2 - r * φ r * deriv (deriv φ) r

/-- Pointwise evaluation of `alphaBetaPhi`. -/
theorem alphaBetaPhi_apply (φ : ℝ → ℝ) (r : ℝ) :
    alphaBetaPhi φ r =
      φ r * deriv φ r - r * (deriv φ r) ^ 2 - r * φ r * deriv (deriv φ) r := rfl

/-- An $(\alpha, \beta)$ function $F$ is *Riemannian* if $F(y)^2 = c_1 \alpha(X, y)^2 +
c_2 \alpha(y, y)$ for constants $c_1, c_2 \in \mathbb{R}$. -/
@[expose]
def IsRiemannianAlphaBeta (α : LinearMap.BilinForm ℝ V) (X : V) (F : V → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ y : V, (F y) ^ 2 = c₁ * (α X y) ^ 2 + c₂ * α y y

/-- Characterization of `IsRiemannianAlphaBeta`. -/
theorem isRiemannianAlphaBeta_iff (α : LinearMap.BilinForm ℝ V) (X : V) (F : V → ℝ) :
    IsRiemannianAlphaBeta α X F ↔
      ∃ c₁ c₂ : ℝ, ∀ y : V, (F y) ^ 2 = c₁ * (α X y) ^ 2 + c₂ * α y y := Iff.rfl

end Definitions

section HomogeneousDefinitions

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]

/-- A bilinear form $\alpha$ on $\mathfrak{g}$ is *cyclic* with respect to a reductive
decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$ if
$$\alpha([x, y]_{\mathfrak{m}}, z) + \alpha([y, z]_{\mathfrak{m}}, x) +
  \alpha([z, x]_{\mathfrak{m}}, y) = 0$$
for all $x, y, z \in \mathfrak{m}$. -/
@[expose]
def IsCyclicBilinForm {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (α : LinearMap.BilinForm ℝ 𝔤) : Prop :=
  ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∀ z ∈ 𝔪,
    α (h.projRight ⁅x, y⁆ : 𝔤) z +
      α (h.projRight ⁅y, z⁆ : 𝔤) x +
      α (h.projRight ⁅z, x⁆ : 𝔤) y = 0

/-- Characterization of `IsCyclicBilinForm`. -/
theorem isCyclicBilinForm_iff {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (α : LinearMap.BilinForm ℝ 𝔤) :
    IsCyclicBilinForm h α ↔
      ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∀ z ∈ 𝔪,
        α (h.projRight ⁅x, y⁆ : 𝔤) z +
          α (h.projRight ⁅y, z⁆ : 𝔤) x +
          α (h.projRight ⁅z, x⁆ : 𝔤) y = 0 := Iff.rfl

/-- The homogeneous polynomial $\Psi(u, v, y)$ from Lemma 4.1 and Theorem 1.4:
$$\Psi(u, v, y) = \alpha(y, [y, u]_{\mathfrak{m}})(\alpha(y, y)\alpha(X, v) -
  \alpha(y, v)\alpha(X, y)) + \alpha(y, [v, y]_{\mathfrak{m}})(\alpha(y, y)\alpha(X, u) -
  \alpha(y, u)\alpha(X, y)).$$ -/
@[expose]
noncomputable def alphaBetaPsi {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (α : LinearMap.BilinForm ℝ 𝔤)
    (X u v y : 𝔤) : ℝ :=
  α y (h.projRight ⁅y, u⁆ : 𝔤) * (α y y * α X v - α y v * α X y) +
    α y (h.projRight ⁅v, y⁆ : 𝔤) * (α y y * α X u - α y u * α X y)

/-- Pointwise evaluation of `alphaBetaPsi`. -/
theorem alphaBetaPsi_apply {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) (α : LinearMap.BilinForm ℝ 𝔤)
    (X u v y : 𝔤) :
    alphaBetaPsi h α X u v y =
      α y (h.projRight ⁅y, u⁆ : 𝔤) * (α y y * α X v - α y v * α X y) +
        α y (h.projRight ⁅v, y⁆ : 𝔤) * (α y y * α X u - α y u * α X y) := rfl

end HomogeneousDefinitions

/-! ### 2. Fundamental Tensor of an $(\alpha, \beta)$ Metric (Eq. `(4.1)`) -/

section AlphaBetaCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma hasFDerivAt_bilin_apply_right (α : LinearMap.BilinForm ℝ V) (w x : V) :
    HasFDerivAt (fun z : V ↦ α w z) (α w).toContinuousLinearMap x :=
  (α w).toContinuousLinearMap.hasFDerivAt

private lemma bilin_isSymm_eq {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {α : LinearMap.BilinForm ℝ V} (hα : LinearMap.IsSymm α) (x y : V) :
    α x y = α y x :=
  hα.eq x y

private lemma hasFDerivAt_bilin_apply_left {α : LinearMap.BilinForm ℝ V} (hα : LinearMap.IsSymm α)
    (u x : V) :
    HasFDerivAt (fun z : V ↦ α z u) (α u).toContinuousLinearMap x := by
  have heq : (fun z : V ↦ α z u) = (fun z : V ↦ α u z) :=
    funext fun z ↦ bilin_isSymm_eq hα z u
  rw [heq]
  exact hasFDerivAt_bilin_apply_right α u x

private lemma hasFDerivAt_bilin_diag {α : LinearMap.BilinForm ℝ V} (hα : LinearMap.IsSymm α)
    (x : V) :
    HasFDerivAt (fun z : V ↦ α z z) ((2 : ℝ) • (α x).toContinuousLinearMap) x := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap α
  have hB : HasFDerivAt (fun z : V ↦ B z z) ((2 : ℝ) • (α x).toContinuousLinearMap) x := by
    have hf : HasFDerivAt (fun p : V × V ↦ B p.1 p.2)
        (B.isBoundedBilinearMap.deriv (x, x)) (x, x) :=
      B.isBoundedBilinearMap.hasFDerivAt (x, x)
    have hg : HasFDerivAt (fun z : V ↦ (z, z))
        ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
    refine (HasFDerivAt.comp (g := fun p : V × V ↦ B p.1 p.2) (f := fun z : V ↦ (z, z))
      x hf hg).congr_fderiv ?_
    ext u
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
      ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, B,
      LinearMap.toContinuousBilinearMap_apply]
    rw [bilin_isSymm_eq hα u x]
    ring
  exact hB

private lemma hasFDerivAt_sqrt_bilin {α : LinearMap.BilinForm ℝ V} (hα : α.IsPosDef)
    {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun z : V ↦ Real.sqrt (α z z))
      ((Real.sqrt (α x x))⁻¹ • (α x).toContinuousLinearMap) x := by
  have hpos : 0 < α x x := hα.pos_of_ne_zero hx
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (α x x))) (α x x) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := HasDerivAt.comp_hasFDerivAt (f := fun z : V ↦ α z z) x hs
    (hasFDerivAt_bilin_diag hα.isSymm x)
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']

private noncomputable def ratioFDeriv (α : LinearMap.BilinForm ℝ V) (X x : V) : V →L[ℝ] ℝ :=
  let s := Real.sqrt (α x x)
  s⁻¹ • (α X).toContinuousLinearMap - (α X x / s ^ 3) • (α x).toContinuousLinearMap

private lemma ratioFDeriv_apply (α : LinearMap.BilinForm ℝ V) (X x u : V) :
    ratioFDeriv α X x u =
      α X u / Real.sqrt (α x x) - α X x * α x u / Real.sqrt (α x x) ^ 3 := by
  simp only [ratioFDeriv, sub_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  ring

private lemma hasFDerivAt_alphaBetaRatio {α : LinearMap.BilinForm ℝ V} (hα : α.IsPosDef)
    (X : V) {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun z : V ↦ α X z / Real.sqrt (α z z)) (ratioFDeriv α X x) x := by
  have hpos : 0 < α x x := hα.pos_of_ne_zero hx
  have hs_ne : Real.sqrt (α x x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv := (hasDerivAt_inv hs_ne).comp_hasFDerivAt x (hasFDerivAt_sqrt_bilin hα hx)
  have hdiv := (hasFDerivAt_bilin_apply_right α X x).mul hinv
  convert hdiv using 1
  · ext u
    simp only [Pi.mul_apply, Function.comp_apply, ← div_eq_mul_inv]
  · ext u
    rw [ratioFDeriv_apply]
    simp only [add_apply, smul_apply, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    have hsq : Real.sqrt (α x x) ^ 2 = α x x := Real.sq_sqrt hpos.le
    field_simp [hs_ne, hpos.ne']
    nlinarith [hsq]

omit [FiniteDimensional ℝ V] in
private lemma halfSq_alphaBetaNorm_eq {α : LinearMap.BilinForm ℝ V} (hα : α.IsPosDef)
    (X : V) (φ : ℝ → ℝ) :
    FinslerGeometry.halfSq (alphaBetaNorm α X φ) =
      fun z : V ↦ 2⁻¹ * (α z z * (φ (α X z / Real.sqrt (α z z))) ^ 2) := by
  ext z
  rw [FinslerGeometry.halfSq_apply, alphaBetaNorm_apply, mul_pow, Real.sq_sqrt]
  by_cases hz : z = 0
  · subst hz; simp
  · exact (hα.pos_of_ne_zero hz).le

private lemma fderiv_halfSq_alphaBetaNorm_apply {α : LinearMap.BilinForm ℝ V} (hα : α.IsPosDef)
    (X : V) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) {x : V} (hx : x ≠ 0) (u : V) :
    fderiv ℝ (FinslerGeometry.halfSq (alphaBetaNorm α X φ)) x u =
      α x u * (φ (α X x / Real.sqrt (α x x))) ^ 2 +
        φ (α X x / Real.sqrt (α x x)) * deriv φ (α X x / Real.sqrt (α x x)) *
          (Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x)) := by
  have hpos : 0 < α x x := hα.pos_of_ne_zero hx
  have hs_ne : Real.sqrt (α x x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdφ : HasDerivAt φ (deriv φ (α X x / Real.sqrt (α x x))) (α X x / Real.sqrt (α x x)) :=
    ((hφ.differentiable (by simp)).differentiableAt).hasDerivAt
  have hφ_comp : HasFDerivAt (fun z : V ↦ φ (α X z / Real.sqrt (α z z)))
      (deriv φ (α X x / Real.sqrt (α x x)) • ratioFDeriv α X x) x :=
    hdφ.comp_hasFDerivAt x (hasFDerivAt_alphaBetaRatio hα X hx)
  have hφ_sq : HasFDerivAt (fun z : V ↦ (φ (α X z / Real.sqrt (α z z))) ^ 2)
      ((2 * φ (α X x / Real.sqrt (α x x))) •
        (deriv φ (α X x / Real.sqrt (α x x)) • ratioFDeriv α X x)) x := by
    simpa [mul_smul] using hφ_comp.pow 2
  have hprod := ((hasFDerivAt_bilin_diag hα.isSymm x).mul hφ_sq).const_mul (2⁻¹ : ℝ)
  have hprod_eq : (fun z : V ↦ 2⁻¹ *
      (((fun w : V ↦ α w w) * fun w : V ↦ (φ (α X w / Real.sqrt (α w w))) ^ 2) z)) =
      fun z : V ↦ 2⁻¹ * (α z z * (φ (α X z / Real.sqrt (α z z))) ^ 2) := rfl
  rw [hprod_eq] at hprod
  rw [halfSq_alphaBetaNorm_eq hα X φ, hprod.fderiv]
  simp only [add_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul, ratioFDeriv_apply]
  have hsq : Real.sqrt (α x x) ^ 2 = α x x := Real.sq_sqrt hpos.le
  have hsq3 : Real.sqrt (α x x) ^ 3 = Real.sqrt (α x x) * α x x := by
    rw [pow_succ, hsq]
    ring
  have hsq4 : Real.sqrt (α x x) ^ 4 = α x x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  field_simp [hs_ne, hpos.ne']
  ring_nf
  rw [hsq4, hsq3, hsq]
  ring

/-- **Eq. `(4.1)`**: Explicit formula for the fundamental tensor of an
$(\alpha, \beta)$ norm $F = \alpha \phi(\beta / \alpha)$ at any nonzero vector $y \in V$. -/
theorem fundamentalTensor_alphaBetaNorm {α : LinearMap.BilinForm ℝ V} (hα : α.IsPosDef)
    (X : V) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) {y : V} (hy : y ≠ 0) (u v : V) :
    let r := α X y / Real.sqrt (α y y)
    FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y u v =
      (φ r) ^ 2 * α u v -
        φ r * deriv φ r * (α y u * α y v * α X y / Real.sqrt (α y y) ^ 3) +
        φ r * deriv φ r *
          ((α y v * α X u + α y u * α X v - α u v * α X y) / Real.sqrt (α y y)) +
        ((deriv φ r) ^ 2 + φ r * deriv (deriv φ) r) *
          (α X u - α y u * α X y / α y y) * (α X v - α y v * α X y / α y y) := by
  dsimp only
  have hpos : 0 < α y y := hα.pos_of_ne_zero hy
  have hs_pos : 0 < Real.sqrt (α y y) := Real.sqrt_pos.mpr hpos
  have hs_ne : Real.sqrt (α y y) ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt (α y y) ^ 2 = α y y := Real.sq_sqrt hpos.le
  have hd_bilin_u : HasFDerivAt (fun x : V ↦ α x u) (α u).toContinuousLinearMap y :=
    hasFDerivAt_bilin_apply_left hα.isSymm u y
  have hd_bilin_X : HasFDerivAt (fun x : V ↦ α X x) (α X).toContinuousLinearMap y :=
    hasFDerivAt_bilin_apply_right α X y
  have hd_sqrt : HasFDerivAt (fun x : V ↦ Real.sqrt (α x x))
      ((Real.sqrt (α y y))⁻¹ • (α y).toContinuousLinearMap) y :=
    hasFDerivAt_sqrt_bilin hα hy
  have hd_r : HasFDerivAt (fun x : V ↦ α X x / Real.sqrt (α x x)) (ratioFDeriv α X y) y :=
    hasFDerivAt_alphaBetaRatio hα X hy
  have hdφ1 : HasDerivAt φ (deriv φ (α X y / Real.sqrt (α y y))) (α X y / Real.sqrt (α y y)) :=
    ((hφ.differentiable (by simp)).differentiableAt).hasDerivAt
  have hdφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) (α X y / Real.sqrt (α y y)))
      (α X y / Real.sqrt (α y y)) :=
    ((((hφ.fderiv_right (m := 3) le_top).clm_apply contDiff_const).differentiable
      (by simp)).differentiableAt).hasDerivAt
  have h_comp1 : HasFDerivAt (fun x : V ↦ φ (α X x / Real.sqrt (α x x)))
      (deriv φ (α X y / Real.sqrt (α y y)) • ratioFDeriv α X y) y :=
    hdφ1.comp_hasFDerivAt y hd_r
  have h_comp2 : HasFDerivAt (fun x : V ↦ deriv φ (α X x / Real.sqrt (α x x)))
      (deriv (deriv φ) (α X y / Real.sqrt (α y y)) • ratioFDeriv α X y) y :=
    HasDerivAt.comp_hasFDerivAt (f := fun x : V ↦ α X x / Real.sqrt (α x x)) y hdφ2 hd_r
  have h_term1 : HasFDerivAt
      (fun x : V ↦ α x u * (φ (α X x / Real.sqrt (α x x))) ^ 2) _ y :=
    hd_bilin_u.mul (h_comp1.pow 2)
  have h_bracket : HasFDerivAt
      (fun x : V ↦ Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x)) _ y :=
    (hd_sqrt.mul_const (α X u)).sub
      ((hd_bilin_X.mul hd_bilin_u).mul ((hasDerivAt_inv hs_ne).comp_hasFDerivAt y hd_sqrt))
  have h_term2 : HasFDerivAt
      (fun x : V ↦ φ (α X x / Real.sqrt (α x x)) * deriv φ (α X x / Real.sqrt (α x x)) *
        (Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x))) _ y :=
    (h_comp1.mul h_comp2).mul h_bracket
  have h_sum := h_term1.add h_term2
  have hev :
      (fun x : V ↦ fderiv ℝ (FinslerGeometry.halfSq (alphaBetaNorm α X φ)) x u) =ᶠ[𝓝 y]
        (fun x : V ↦ α x u * (φ (α X x / Real.sqrt (α x x))) ^ 2 +
          φ (α X x / Real.sqrt (α x x)) * deriv φ (α X x / Real.sqrt (α x x)) *
            (Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x))) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with x hx
    exact fderiv_halfSq_alphaBetaNorm_apply hα X hφ hx u
  have hcont : ContDiffAt ℝ ⊤ (FinslerGeometry.halfSq (alphaBetaNorm α X φ)) y := by
    rw [halfSq_alphaBetaNorm_eq hα X φ]
    have hα_diag : ContDiffAt ℝ ⊤ (fun z : V ↦ α z z) y :=
      (LinearMap.toContinuousBilinearMap α).isBoundedBilinearMap.contDiff.comp_contDiffAt y
        (contDiffAt_id.prodMk contDiffAt_id)
    have hα_X : ContDiffAt ℝ ⊤ (fun z : V ↦ α X z) y :=
      (α X).toContinuousLinearMap.contDiff.contDiffAt
    have h_sq_cd : ContDiffAt ℝ ⊤ (fun z : V ↦ Real.sqrt (α z z)) y :=
      ContDiffAt.sqrt hα_diag hpos.ne'
    have h_rat_cd : ContDiffAt ℝ ⊤ (fun z : V ↦ α X z / Real.sqrt (α z z)) y :=
      hα_X.div h_sq_cd hs_ne
    exact contDiffAt_const.mul (hα_diag.mul ((hφ.contDiffAt.comp y h_rat_cd).pow 2))
  have hd_f : DifferentiableAt ℝ (fderiv ℝ (FinslerGeometry.halfSq (alphaBetaNorm α X φ))) y :=
    (hcont.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have ha := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y hd_f.hasFDerivAt).fderiv
  have hval :
      (fderiv ℝ (fderiv ℝ (FinslerGeometry.halfSq (alphaBetaNorm α X φ))) y v) u =
        fderiv ℝ (fun x : V ↦ fderiv ℝ (FinslerGeometry.halfSq (alphaBetaNorm α X φ)) x u)
          y v :=
    (DFunLike.congr_fun ha v).symm
  rw [FinslerGeometry.fundamentalTensor_symm (hcont.of_le (by simp)) u v,
    FinslerGeometry.fundamentalTensor_apply]
  have hsum_eq :
      (fun x : V ↦ α x u * (φ (α X x / Real.sqrt (α x x))) ^ 2 +
        φ (α X x / Real.sqrt (α x x)) * deriv φ (α X x / Real.sqrt (α x x)) *
          (Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x))) =
      ((fun x : V ↦ α x u * (φ (α X x / Real.sqrt (α x x))) ^ 2) + fun x : V ↦
        φ (α X x / Real.sqrt (α x x)) * deriv φ (α X x / Real.sqrt (α x x)) *
          (Real.sqrt (α x x) * α X u - α X x * α x u / Real.sqrt (α x x))) := rfl
  rw [hval, hev.fderiv_eq, hsum_eq, h_sum.fderiv]
  simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul, ratioFDeriv_apply,
    bilin_isSymm_eq hα.isSymm u v]
  have hsq3 : Real.sqrt (α y y) ^ 3 = Real.sqrt (α y y) * α y y := by
    rw [pow_succ, hsq]
    ring
  have hsq4 : Real.sqrt (α y y) ^ 4 = α y y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  field_simp [hs_ne, hpos.ne']
  ring_nf
  rw [hsq4, hsq3, hsq]
  ring

end AlphaBetaCalculus

/-! ### 3. Lemma 4.1, ODE Rigidity, and Theorem 1.4 -/

section Lemma41AndTheorem14

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- **Lemma 4.1**: Let $\alpha$ induce a cyclic Riemannian metric and
$F = \alpha \phi(\beta/\alpha)$ induce a homogeneous Douglas metric ($\alpha(X, [\mathfrak{m},
\mathfrak{m}]_{\mathfrak{m}}) = 0$). Then $(G/H, F)$ is cyclic if and only if
$\Phi(r) \cdot \Psi(u, v, y) = 0$ for all $u, v \in \mathfrak{m}$ and $y \in \mathfrak{m}
\setminus \{0\}$. -/
theorem isCyclicFinsler_alphaBetaNorm_iff_mul_eq_zero
    {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {α : LinearMap.BilinForm ℝ 𝔤}
    (hα : α.IsPosDef) (hα_cyc : IsCyclicBilinForm h α) (X : 𝔤)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hDouglas : ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, α X (h.projRight ⁅u, v⁆ : 𝔤) = 0) :
    IsCyclicFinsler h (alphaBetaNorm α X φ) ↔
      ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, ∀ y ∈ 𝔪, y ≠ 0 →
        alphaBetaPhi φ (α X y / Real.sqrt (α y y)) * alphaBetaPsi h α X u v y = 0 := by
  have hid (y : 𝔤) (hy0 : y ≠ 0) (u v : 𝔤) (hu : u ∈ 𝔪) (hv : v ∈ 𝔪) (hy : y ∈ 𝔪) :
      FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅y, u⁆ : 𝔤) v +
        FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅u, v⁆ : 𝔤) y +
        FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅v, y⁆ : 𝔤) u =
      (1 / Real.sqrt (α y y) ^ 3) *
        (alphaBetaPhi φ (α X y / Real.sqrt (α y y)) * alphaBetaPsi h α X u v y) := by
    have hpos : 0 < α y y := hα.pos_of_ne_zero hy0
    have hs_pos : 0 < Real.sqrt (α y y) := Real.sqrt_pos.mpr hpos
    have hs_ne : Real.sqrt (α y y) ≠ 0 := hs_pos.ne'
    have hsq : Real.sqrt (α y y) ^ 2 = α y y := Real.sq_sqrt hpos.le
    rw [fundamentalTensor_alphaBetaNorm hα X hφ hy0,
      fundamentalTensor_alphaBetaNorm hα X hφ hy0,
      fundamentalTensor_alphaBetaNorm hα X hφ hy0]
    have hQ1 : α X (h.projRight ⁅y, u⁆ : 𝔤) = 0 := hDouglas y hy u hu
    have hQ2 : α X (h.projRight ⁅u, v⁆ : 𝔤) = 0 := hDouglas u hu v hv
    have hQ3 : α X (h.projRight ⁅v, y⁆ : 𝔤) = 0 := hDouglas v hv y hy
    have hcyc1 : α (h.projRight ⁅y, u⁆ : 𝔤) v + α (h.projRight ⁅u, v⁆ : 𝔤) y +
        α (h.projRight ⁅v, y⁆ : 𝔤) u = 0 := hα_cyc y hy u hu v hv
    have hcyc2 : α v (h.projRight ⁅y, u⁆ : 𝔤) + α y (h.projRight ⁅u, v⁆ : 𝔤) +
        α u (h.projRight ⁅v, y⁆ : 𝔤) = 0 := by
      rw [bilin_isSymm_eq hα.isSymm v _, bilin_isSymm_eq hα.isSymm y _,
        bilin_isSymm_eq hα.isSymm u _]
      exact hcyc1
    have hcyc1' : α (h.projRight ⁅u, v⁆ : 𝔤) y =
        -(α (h.projRight ⁅y, u⁆ : 𝔤) v + α (h.projRight ⁅v, y⁆ : 𝔤) u) := by linarith
    have hcyc2' : α y (h.projRight ⁅u, v⁆ : 𝔤) =
        -(α v (h.projRight ⁅y, u⁆ : 𝔤) + α u (h.projRight ⁅v, y⁆ : 𝔤)) := by linarith
    rw [hQ1, hQ2, hQ3, hcyc1', hcyc2']
    simp only [alphaBetaPhi_apply, alphaBetaPsi_apply]
    have hsq3 : Real.sqrt (α y y) ^ 3 = Real.sqrt (α y y) * α y y := by
      rw [pow_succ, hsq]
      ring
    have hsq4 : Real.sqrt (α y y) ^ 4 = α y y ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    field_simp [hs_ne, hpos.ne']
    ring_nf
    rw [hsq4, hsq3]
    ring
  refine ⟨fun hcyc u hu v hv y hy hy0 ↦ ?_, fun hmul y hy hy0 x hx z hz ↦ ?_⟩
  · have hpos : 0 < α y y := hα.pos_of_ne_zero hy0
    have hs3_ne : Real.sqrt (α y y) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sqrt_pos.mpr hpos).ne'
    have h1 := hcyc y hy hy0 u hu v hv
    rw [← lie_skew u y, ← lie_skew v u] at h1
    have hskew_yv : ⁅y, v⁆ = -⁅v, y⁆ := (lie_skew y v).symm
    rw [hskew_yv] at h1
    simp only [map_neg, neg_apply, Submodule.coe_neg] at h1
    have h2 :
        FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅y, u⁆ : 𝔤) v +
          FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅u, v⁆ : 𝔤) y +
          FinslerGeometry.fundamentalTensor (alphaBetaNorm α X φ) y (h.projRight ⁅v, y⁆ : 𝔤) u =
        0 := by linarith
    rw [hid y hy0 u v hu hv hy] at h2
    rcases mul_eq_zero.mp h2 with hzero | hres
    · exact absurd hzero (div_ne_zero one_ne_zero hs3_ne)
    · exact hres
  · have h1 := hid y hy0 x z hx hz hy
    rw [hmul x hx z hz y hy hy0, mul_zero] at h1
    rw [← lie_skew x y, ← lie_skew y z, ← lie_skew z x]
    simp only [map_neg, neg_apply, Submodule.coe_neg]
    linarith

/-- **ODE Lemma (proof of Theorem 1.4)**: If $\Phi(r) = \phi(r)\phi'(r) - r\phi'(r)^2 -
r\phi(r)\phi''(r) = 0$ on $(-b_0, b_0)$ ($b_0 > 0$), then $\phi(r)^2 = c_1 r^2 + c_2$ on
$(-b_0, b_0)$ for some constants $c_1, c_2 \in \mathbb{R}$. -/
theorem exists_sq_eq_quad_of_alphaBetaPhi_eq_zero {b₀ : ℝ} (hb₀ : 0 < b₀)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hode : ∀ r ∈ Ioo (-b₀) b₀, alphaBetaPhi φ r = 0) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ Ioo (-b₀) b₀, (φ r) ^ 2 = c₁ * r ^ 2 + c₂ := by
  have hcd_d1 : ContDiff ℝ 3 (deriv φ) :=
    (hφ.fderiv_right (m := 3) le_top).clm_apply contDiff_const
  let g : ℝ → ℝ := fun r ↦ φ r * φ r - r * φ r * deriv φ r
  have hg_diff : Differentiable ℝ g := by
    have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hd2 : Differentiable ℝ (deriv φ) := hcd_d1.differentiable (by simp)
    exact (hd1.mul hd1).sub ((differentiable_id.mul hd1).mul hd2)
  have hg_deriv : ∀ r ∈ Ioo (-b₀) b₀, deriv g r = 0 := by
    intro r hr
    have hd1 : HasDerivAt φ (deriv φ r) r :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
      (hcd_d1.differentiable (by simp)).differentiableAt.hasDerivAt
    have hdg : HasDerivAt g
        ((deriv φ r * φ r + φ r * deriv φ r) -
          ((1 * φ r + r * deriv φ r) * deriv φ r + r * φ r * deriv (deriv φ) r)) r :=
      (hd1.mul hd1).sub (((hasDerivAt_id' r).mul hd1).mul hd2)
    rw [hdg.deriv]
    have h0 := hode r hr
    rw [alphaBetaPhi_apply] at h0
    linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-b₀) b₀ := ⟨by linarith, hb₀⟩
  let c : ℝ := (φ 0) ^ 2
  have hg_const : ∀ r ∈ Ioo (-b₀) b₀, g r = c := by
    intro r hr
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-b₀) b₀).isPreconnected
      (fun x _ ↦ hg_diff.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ hg_deriv x hx) hr h0_mem
    dsimp only [g, c] at h ⊢
    linarith [sq (φ 0)]
  have hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have h := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have heq : ((fun t : ℝ ↦ t) * fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 2 := by
      ext t
      simp [sq]
    rw [heq] at h
    convert h using 1
    ring
  let q : ℝ → ℝ := fun r ↦ ((φ r) ^ 2 - c) / r ^ 2
  have hq_deriv : ∀ r ∈ Ioo (-b₀) b₀, r ≠ 0 → deriv q r = 0 := by
    intro r hr hr0
    have hd1 : HasDerivAt φ (deriv φ r) r :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd_num : HasDerivAt (fun t ↦ (φ t) ^ 2 - c) (2 * φ r * deriv φ r) r := by
      simpa using (hd1.pow 2).sub_const c
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := hasDerivAt_sq_real r
    have hdq := hd_num.div hd_den (pow_ne_zero 2 hr0)
    have hq_eq_fn : q = (fun t ↦ (φ t) ^ 2 - c) / (fun t ↦ t ^ 2) := rfl
    rw [hq_eq_fn, hdq.deriv]
    have hgc : φ r * φ r - r * φ r * deriv φ r = c := hg_const r hr
    have hr4 : (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hr0)
    field_simp [hr0, hr4]
    nlinarith [hgc, sq (φ r)]
  let r₁ : ℝ := b₀ / 2
  have hr₁ : r₁ ∈ Ioo 0 b₀ := by
    dsimp only [r₁]
    exact ⟨by linarith, by linarith⟩
  let c₁ : ℝ := q r₁
  have hpos_branch : ∀ r ∈ Ioo 0 b₀, (φ r) ^ 2 = c₁ * r ^ 2 + c := by
    intro r hr
    have hq_eq : q r = c₁ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 b₀).isPreconnected
        (fun x (hx : x ∈ Ioo 0 b₀) ↦
          ((((hφ.differentiable (by simp)).pow 2).sub_const c).differentiableAt.div
            (differentiable_id.pow 2).differentiableAt
            (pow_ne_zero 2 hx.1.ne')).differentiableWithinAt)
        (fun x (hx : x ∈ Ioo 0 b₀) ↦ hq_deriv x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne') hr hr₁
    have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    dsimp only [q] at hq_eq
    rw [div_eq_iff hr0] at hq_eq
    linarith
  let r₂ : ℝ := -(b₀ / 2)
  have hr₂ : r₂ ∈ Ioo (-b₀) 0 := by
    dsimp only [r₂]
    exact ⟨by linarith, by linarith⟩
  let c₁' : ℝ := q r₂
  have hneg_branch : ∀ r ∈ Ioo (-b₀) 0, (φ r) ^ 2 = c₁' * r ^ 2 + c := by
    intro r hr
    have hq_eq : q r = c₁' :=
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-b₀) 0).isPreconnected
        (fun x (hx : x ∈ Ioo (-b₀) 0) ↦
          ((((hφ.differentiable (by simp)).pow 2).sub_const c).differentiableAt.div
            (differentiable_id.pow 2).differentiableAt
            (pow_ne_zero 2 hx.2.ne)).differentiableWithinAt)
        (fun x (hx : x ∈ Ioo (-b₀) 0) ↦ hq_deriv x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne) hr hr₂
    have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.2.ne
    dsimp only [q] at hq_eq
    rw [div_eq_iff hr0] at hq_eq
    linarith
  have hc₁_eq : c₁ = c₁' := by
    let hfn : ℝ → ℝ := fun r ↦ (φ r) ^ 2
    have hh_smooth : ContDiff ℝ ⊤ hfn := hφ.pow 2
    have hcont2 : Continuous (deriv (deriv hfn)) :=
      (((hh_smooth.fderiv_right (m := 3) le_top).clm_apply contDiff_const).fderiv_right
        (m := 2) (by norm_num)).clm_apply contDiff_const |>.continuous
    have hev_pos : deriv (deriv hfn) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 2 * c₁ := by
      filter_upwards [Ioo_mem_nhdsGT hb₀] with r hr
      have hd1 : deriv hfn =ᶠ[𝓝 r] fun t ↦ 2 * c₁ * t := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        have hev_t : hfn =ᶠ[𝓝 t] fun s ↦ c₁ * s ^ 2 + c := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hpos_branch s hs
        rw [hev_t.deriv_eq]
        have hdt : HasDerivAt (fun s : ℝ ↦ c₁ * s ^ 2 + c) (2 * c₁ * t) t := by
          convert ((hasDerivAt_sq_real t).const_mul c₁).add_const c using 1
          ring
        exact hdt.deriv
      rw [hd1.deriv_eq]
      have hdt2 : HasDerivAt (fun t : ℝ ↦ 2 * c₁ * t) (2 * c₁) r := by
        simpa using (hasDerivAt_id' r).const_mul (2 * c₁)
      exact hdt2.deriv
    have hev_neg : deriv (deriv hfn) =ᶠ[𝓝[<] (0 : ℝ)] fun _ ↦ 2 * c₁' := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hb₀)] with r hr
      have hd1 : deriv hfn =ᶠ[𝓝 r] fun t ↦ 2 * c₁' * t := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        have hev_t : hfn =ᶠ[𝓝 t] fun s ↦ c₁' * s ^ 2 + c := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hneg_branch s hs
        rw [hev_t.deriv_eq]
        have hdt : HasDerivAt (fun s : ℝ ↦ c₁' * s ^ 2 + c) (2 * c₁' * t) t := by
          convert ((hasDerivAt_sq_real t).const_mul c₁').add_const c using 1
          ring
        exact hdt.deriv
      rw [hd1.deriv_eq]
      have hdt2 : HasDerivAt (fun t : ℝ ↦ 2 * c₁' * t) (2 * c₁') r := by
        simpa using (hasDerivAt_id' r).const_mul (2 * c₁')
      exact hdt2.deriv
    have hlim_pos : Tendsto (deriv (deriv hfn)) (𝓝[>] 0) (𝓝 (2 * c₁)) :=
      tendsto_const_nhds.congr' hev_pos.symm
    have hlim_neg : Tendsto (deriv (deriv hfn)) (𝓝[<] 0) (𝓝 (2 * c₁')) :=
      tendsto_const_nhds.congr' hev_neg.symm
    have hlim0_pos : Tendsto (deriv (deriv hfn)) (𝓝[>] 0) (𝓝 (deriv (deriv hfn) 0)) :=
      hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0_neg : Tendsto (deriv (deriv hfn)) (𝓝[<] 0) (𝓝 (deriv (deriv hfn) 0)) :=
      hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have eq1 : deriv (deriv hfn) 0 = 2 * c₁ := tendsto_nhds_unique hlim0_pos hlim_pos
    have eq2 : deriv (deriv hfn) 0 = 2 * c₁' := tendsto_nhds_unique hlim0_neg hlim_neg
    linarith
  refine ⟨c₁, c, fun r hr ↦ ?_⟩
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [hc₁_eq]; exact hneg_branch r ⟨hr.1, hlt⟩
  · simp [c]
  · exact hpos_branch r ⟨hgt, hr.2⟩

omit [FiniteDimensional ℝ 𝔤] in
private lemma cauchy_schwarz_bilin {α : LinearMap.BilinForm ℝ 𝔤} (hα : α.IsPosDef)
    (X y : 𝔤) : (α X y) ^ 2 ≤ α X X * α y y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hyy : 0 < α y y := hα.pos_of_ne_zero hy
    let t : ℝ := -(α X y / α y y)
    have hnonneg : 0 ≤ α (X + t • y) (X + t • y) := by
      by_cases h0 : X + t • y = 0
      · simp [h0]
      · exact (hα.pos_of_ne_zero h0).le
    have hexp : α (X + t • y) (X + t • y) =
        α X X + 2 * t * α X y + t ^ 2 * α y y := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        bilin_isSymm_eq hα.isSymm y X]
      ring
    rw [hexp] at hnonneg
    dsimp only [t] at hnonneg
    have hne : α y y ≠ 0 := hyy.ne'
    have hmul := mul_le_mul_of_nonneg_left hnonneg hyy.le
    have halg : α y y * (α X X + 2 * -(α X y / α y y) * α X y + (-(α X y / α y y)) ^ 2 * α y y) =
        α X X * α y y - (α X y) ^ 2 := by
      field_simp [hne]; ring
    linarith

omit [FiniteDimensional ℝ 𝔤] in
private lemma isRiemannianAlphaBeta_of_forall_alphaBetaPhi_eq_zero
    {α : LinearMap.BilinForm ℝ 𝔤} (hα : α.IsPosDef) {X : 𝔤} (hX : X ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hode : ∀ r ∈ Ioo (-Real.sqrt (α X X)) (Real.sqrt (α X X)), alphaBetaPhi φ r = 0) :
    IsRiemannianAlphaBeta α X (alphaBetaNorm α X φ) := by
  let b₀ : ℝ := Real.sqrt (α X X)
  have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr (hα.pos_of_ne_zero hX)
  obtain ⟨c₁, c₂, hquad⟩ := exists_sq_eq_quad_of_alphaBetaPhi_eq_zero hb₀ hφ hode
  have hclosed : ∀ r ∈ Icc (-b₀) b₀, (φ r) ^ 2 = c₁ * r ^ 2 + c₂ := by
    have hcl : closure (Ioo (-b₀) b₀) = Icc (-b₀) b₀ := closure_Ioo (by linarith)
    intro r hr
    rw [← hcl] at hr
    exact Set.EqOn.closure hquad (hφ.continuous.pow 2)
      (continuous_const.mul (continuous_id.pow 2) |>.add continuous_const) hr
  rw [isRiemannianAlphaBeta_iff]
  refine ⟨c₁, c₂, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; simp
  · have hyy : 0 < α y y := hα.pos_of_ne_zero hy
    have hs_pos : 0 < Real.sqrt (α y y) := Real.sqrt_pos.mpr hyy
    have hs_sq : Real.sqrt (α y y) ^ 2 = α y y := Real.sq_sqrt hyy.le
    let r : ℝ := α X y / Real.sqrt (α y y)
    have hr_sq : r ^ 2 ≤ b₀ ^ 2 := by
      dsimp only [r, b₀]
      rw [div_pow, hs_sq, Real.sq_sqrt (hα.pos_of_ne_zero hX).le, div_le_iff₀ hyy]
      exact cauchy_schwarz_bilin hα X y
    have hr_mem : r ∈ Icc (-b₀) b₀ := by
      rw [mem_Icc]
      constructor <;> nlinarith [hb₀]
    rw [alphaBetaNorm_apply, mul_pow, hs_sq, hclosed r hr_mem]
    dsimp only [r]
    field_simp [hyy.ne']
    rw [hs_sq]

/-- **Theorem 1.4**: Let $G/H$ be a homogeneous manifold with reductive
decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$, $\alpha$ an inner product
inducing a cyclic Riemannian metric on $G/H$, and $X \in \mathfrak{m} \setminus \{0\}$. Suppose
$F = \alpha \phi(\beta/\alpha)$ ($\beta = \alpha(X, \cdot)$) induces a non-Riemannian
homogeneous Douglas metric ($\alpha(X, [\mathfrak{m}, \mathfrak{m}]_{\mathfrak{m}}) = 0$). Then
$(G/H, F)$ is cyclic if and only if
$$\alpha([y, u]_{\mathfrak{m}}, y)[\alpha(y,y)\alpha(X,v) - \alpha(X,y)\alpha(v,y)] =
  \alpha([y, v]_{\mathfrak{m}}, y)[\alpha(y,y)\alpha(X,u) - \alpha(X,y)\alpha(u,y)]$$
holds for all $u, v, y \in \mathfrak{m}$. -/
theorem isCyclicFinsler_alphaBetaNorm_iff_psi_eq_zero
    {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {α : LinearMap.BilinForm ℝ 𝔤}
    (hα : α.IsPosDef) (hα_cyc : IsCyclicBilinForm h α) {X : 𝔤} (hXm : X ∈ 𝔪) (hX : X ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hnonRiem : ¬IsRiemannianAlphaBeta α X (alphaBetaNorm α X φ))
    (hDouglas : ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, α X (h.projRight ⁅u, v⁆ : 𝔤) = 0) :
    IsCyclicFinsler h (alphaBetaNorm α X φ) ↔
      ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, ∀ y ∈ 𝔪, alphaBetaPsi h α X u v y = 0 := by
  rw [isCyclicFinsler_alphaBetaNorm_iff_mul_eq_zero h hα hα_cyc X hφ hDouglas]
  refine ⟨fun hmul u hu v hv y hy ↦ ?_, fun hpsi u hu v hv y hy _ ↦ ?_⟩
  · let b₀ : ℝ := Real.sqrt (α X X)
    have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr (hα.pos_of_ne_zero hX)
    have hex_r0 : ∃ r₀ ∈ Ioo (-b₀) b₀, alphaBetaPhi φ r₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnonRiem (isRiemannianAlphaBeta_of_forall_alphaBetaPhi_eq_zero hα hX hφ hall)
    obtain ⟨r₀, hr₀, hΦr₀⟩ := hex_r0
    by_cases hdim : Module.finrank ℝ 𝔪 ≤ 1
    · have hbr_zero (a b : 𝔪) : ⁅(a : 𝔤), (b : 𝔤)⁆ = 0 := by
        have hlin := finrank_le_one_iff.mp hdim
        obtain ⟨w, hw⟩ := hlin
        obtain ⟨ca, hca⟩ := hw a
        obtain ⟨cb, hcb⟩ := hw b
        have ha : (a : 𝔤) = ca • (w : 𝔤) := congrArg Subtype.val hca.symm
        have hb : (b : 𝔤) = cb • (w : 𝔤) := congrArg Subtype.val hcb.symm
        rw [ha, hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      rw [alphaBetaPsi_apply, hbr_zero ⟨y, hy⟩ ⟨u, hu⟩, hbr_zero ⟨v, hv⟩ ⟨y, hy⟩]
      simp only [map_zero, Submodule.coe_zero, zero_mul, add_zero]
    · push Not at hdim
      let fX : 𝔪 →ₗ[ℝ] ℝ :=
        { toFun := fun w : 𝔪 ↦ α X (w : 𝔤)
          map_add' := fun w₁ w₂ ↦ by simp [map_add]
          map_smul' := fun c w ↦ by simp [map_smul] }
      have hfX_ne : fX ≠ 0 := by
        intro hf0
        have hXX : fX ⟨X, hXm⟩ = 0 := by rw [hf0, LinearMap.zero_apply]
        change α X X = 0 at hXX
        linarith [hα.pos_of_ne_zero hX]
      have hker_ne : LinearMap.ker fX ≠ ⊥ := by
        intro hker
        have h1 := LinearMap.finrank_range_add_finrank_ker fX
        rw [hker, finrank_bot, add_zero] at h1
        have hrng : Module.finrank ℝ (LinearMap.range fX) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range fX)
        omega
      obtain ⟨z₀, hz₀_ker, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hz₀_orth : α X (z₀ : 𝔤) = 0 := hz₀_ker
      have hz₀_pos : 0 < α (z₀ : 𝔤) (z₀ : 𝔤) :=
        hα.pos_of_ne_zero (Subtype.coe_ne_coe.mpr hz₀_ne)
      let nz : ℝ := Real.sqrt (α (z₀ : 𝔤) (z₀ : 𝔤))
      have hnz_pos : 0 < nz := Real.sqrt_pos.mpr hz₀_pos
      let z : 𝔤 := nz⁻¹ • (z₀ : 𝔤)
      have hzm : z ∈ 𝔪 := 𝔪.smul_mem nz⁻¹ z₀.2
      have hz_orth : α X z = 0 := by
        simp only [z, map_smul, smul_eq_mul, hz₀_orth, mul_zero]
      have hz_norm : α z z = 1 := by
        simp only [z, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hsq_z : nz ^ 2 = α (z₀ : 𝔤) (z₀ : 𝔤) := Real.sq_sqrt hz₀_pos.le
        field_simp [hnz_pos.ne']
        nlinarith [hsq_z]
      have hr₀_sq : r₀ ^ 2 < α X X := by
        have hsq_b : b₀ ^ 2 = α X X := Real.sq_sqrt (hα.pos_of_ne_zero hX).le
        nlinarith [hr₀.1, hr₀.2, hb₀]
      have hrem_pos : 0 < 1 - r₀ ^ 2 / α X X := by
        rw [sub_pos, div_lt_one (hα.pos_of_ne_zero hX)]; exact hr₀_sq
      let cA : ℝ := r₀ / α X X
      let cB : ℝ := Real.sqrt (1 - r₀ ^ 2 / α X X)
      let y₀ : 𝔤 := cA • X + cB • z
      have hy₀m : y₀ ∈ 𝔪 := 𝔪.add_mem (𝔪.smul_mem cA hXm) (𝔪.smul_mem cB hzm)
      have hy₀_norm : α y₀ y₀ = 1 := by
        dsimp only [y₀]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          bilin_isSymm_eq hα.isSymm z X, hz_orth, hz_norm]
        have hX_ne : α X X ≠ 0 := (hα.pos_of_ne_zero hX).ne'
        have hcB_sq : cB ^ 2 = 1 - r₀ ^ 2 / α X X := Real.sq_sqrt hrem_pos.le
        have hmul_cB : α X X * cB ^ 2 = α X X - r₀ ^ 2 := by
          rw [hcB_sq]
          field_simp [hX_ne]
        dsimp only [cA]
        field_simp [hX_ne]
        have hsimp_alg : r₀ * (r₀ + cB * 0) + cB * (r₀ * 0 + α X X * cB) =
            r₀ ^ 2 + α X X * cB ^ 2 := by ring
        rw [hsimp_alg]
        linarith
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hy₀_norm
        exact zero_ne_one hy₀_norm
      have hy₀_r : α X y₀ / Real.sqrt (α y₀ y₀) = r₀ := by
        rw [hy₀_norm, Real.sqrt_one, div_one]
        dsimp only [y₀, cA]
        simp only [map_add, map_smul, smul_eq_mul, hz_orth, mul_zero, add_zero]
        exact div_mul_cancel₀ r₀ (hα.pos_of_ne_zero hX).ne'
      have hcont_Φ : ContinuousAt
          (fun w : 𝔤 ↦ alphaBetaPhi φ (α X w / Real.sqrt (α w w))) y₀ := by
        have hαX_cont : Continuous (fun w : 𝔤 ↦ α X w) :=
          (α X).toContinuousLinearMap.continuous
        have hαw_cont : Continuous (fun w : 𝔤 ↦ α w w) :=
          ((LinearMap.toContinuousBilinearMap α).isBoundedBilinearMap.continuous).comp
            (continuous_id.prodMk continuous_id)
        have hsqrt_cont : Continuous (fun w : 𝔤 ↦ Real.sqrt (α w w)) :=
          Real.continuous_sqrt.comp hαw_cont
        have hs0 : Real.sqrt (α y₀ y₀) ≠ 0 := by rw [hy₀_norm]; simp
        have hrat_cont : ContinuousAt (fun w : 𝔤 ↦ α X w / Real.sqrt (α w w)) y₀ :=
          hαX_cont.continuousAt.div hsqrt_cont.continuousAt hs0
        have hΦ_cont : Continuous (alphaBetaPhi φ) := by
          have hΦ_eq : alphaBetaPhi φ = fun r ↦
              φ r * deriv φ r - r * (deriv φ r) ^ 2 - r * φ r * deriv (deriv φ) r :=
            funext (alphaBetaPhi_apply φ)
          rw [hΦ_eq]
          have hd1 : ContDiff ℝ 3 (deriv φ) :=
            (hφ.fderiv_right (m := 3) le_top).clm_apply contDiff_const
          have hd2 : ContDiff ℝ 2 (deriv (deriv φ)) :=
            (hd1.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
          exact ((hφ.continuous.mul hd1.continuous).sub
            (continuous_id.mul (hd1.continuous.pow 2))).sub
            ((continuous_id.mul hφ.continuous).mul hd2.continuous)
        exact hΦ_cont.continuousAt.comp hrat_cont
      have hne_nhds : ∀ᶠ w in 𝓝 y₀,
          alphaBetaPhi φ (α X w / Real.sqrt (α w w)) ≠ 0 :=
        hcont_Φ.eventually_ne (hy₀_r ▸ hΦr₀)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hne_nhds
      let d : 𝔤 := y - y₀
      have hdm : d ∈ 𝔪 := 𝔪.sub_mem hy hy₀m
      have hd_cont : Continuous (fun t : ℝ ↦ dist (y₀ + t • d) y₀) :=
        (continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const
      have hd0 : dist (y₀ + (0 : ℝ) • d) y₀ < δ := by simpa using hδ_pos
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp
        (hd_cont.continuousAt.eventually (gt_mem_nhds hd0))
      have hpsi_t : ∀ t ∈ Ioo (-ε) ε, alphaBetaPsi h α X u v (y₀ + t • d) = 0 := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨ht.1, ht.2⟩
        have hwt_m : y₀ + t • d ∈ 𝔪 := 𝔪.add_mem hy₀m (𝔪.smul_mem t hdm)
        have hdist : dist (y₀ + t • d) y₀ < δ := hε_ball ht_ball
        have hΦ_ne : alphaBetaPhi φ
            (α X (y₀ + t • d) / Real.sqrt (α (y₀ + t • d) (y₀ + t • d))) ≠ 0 :=
          hδ_ball hdist
        by_cases h0 : y₀ + t • d = 0
        · rw [h0]
          simp [alphaBetaPsi_apply]
        · exact (mul_eq_zero.mp (hmul u hu v hv (y₀ + t • d) hwt_m h0)).resolve_left hΦ_ne
      let a₁ : ℝ := α y₀ (h.projRight ⁅y₀, u⁆ : 𝔤)
      let b₁ : ℝ := α d (h.projRight ⁅y₀, u⁆ : 𝔤) + α y₀ (h.projRight ⁅d, u⁆ : 𝔤)
      let c₁ : ℝ := α d (h.projRight ⁅d, u⁆ : 𝔤)
      let a₂ : ℝ := α y₀ y₀ * α X v - α y₀ v * α X y₀
      let b₂ : ℝ := 2 * α y₀ d * α X v - α d v * α X y₀ - α y₀ v * α X d
      let c₂ : ℝ := α d d * α X v - α d v * α X d
      let a₃ : ℝ := α y₀ (h.projRight ⁅v, y₀⁆ : 𝔤)
      let b₃ : ℝ := α d (h.projRight ⁅v, y₀⁆ : 𝔤) + α y₀ (h.projRight ⁅v, d⁆ : 𝔤)
      let c₃ : ℝ := α d (h.projRight ⁅v, d⁆ : 𝔤)
      let a₄ : ℝ := α y₀ y₀ * α X u - α y₀ u * α X y₀
      let b₄ : ℝ := 2 * α y₀ d * α X u - α d u * α X y₀ - α y₀ u * α X d
      let c₄ : ℝ := α d d * α X u - α d u * α X d
      let P : ℝ[X] :=
        (Polynomial.C a₁ + Polynomial.C b₁ * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 2) *
          (Polynomial.C a₂ + Polynomial.C b₂ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2) +
        (Polynomial.C a₃ + Polynomial.C b₃ * Polynomial.X + Polynomial.C c₃ * Polynomial.X ^ 2) *
          (Polynomial.C a₄ + Polynomial.C b₄ * Polynomial.X + Polynomial.C c₄ * Polynomial.X ^ 2)
      have hP_eval (t : ℝ) : P.eval t = alphaBetaPsi h α X u v (y₀ + t • d) := by
        simp only [P, alphaBetaPsi_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
          add_lie, lie_add, smul_lie, lie_smul, map_add, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
          smul_eq_mul, bilin_isSymm_eq hα.isSymm d y₀]
        ring
      have hP_zero : P = 0 := by
        apply P.eq_zero_of_infinite_isRoot
        refine (Set.Ioo_infinite (by linarith : -ε < ε)).mono fun t ht ↦ ?_
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hP_eval t]
        exact hpsi_t t ht
      have hP1 := congrArg (Polynomial.eval 1) hP_zero
      rw [hP_eval 1, Polynomial.eval_zero, one_smul] at hP1
      simpa [d] using hP1
  · rw [hpsi u hu v hv y hy, mul_zero]

/-- **Theorem 1.4 (`\label{main-thm-3}`, displayed equation)**: Equivalent symmetric form
$$\alpha([y, u]_{\mathfrak{m}}, y)[\alpha(y,y)\alpha(X,v) - \alpha(X,y)\alpha(v,y)] =
  \alpha([y, v]_{\mathfrak{m}}, y)[\alpha(y,y)\alpha(X,u) - \alpha(X,y)\alpha(u,y)].$$ -/
theorem isCyclicFinsler_alphaBetaNorm_iff_eq
    {𝔥 : LieSubalgebra ℝ 𝔤} {𝔪 : Submodule ℝ 𝔤}
    (h : LieAlgebra.IsReductiveDecomposition 𝔥 𝔪) {α : LinearMap.BilinForm ℝ 𝔤}
    (hα : α.IsPosDef) (hα_cyc : IsCyclicBilinForm h α) {X : 𝔤} (hXm : X ∈ 𝔪) (hX : X ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hnonRiem : ¬IsRiemannianAlphaBeta α X (alphaBetaNorm α X φ))
    (hDouglas : ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, α X (h.projRight ⁅u, v⁆ : 𝔤) = 0) :
    IsCyclicFinsler h (alphaBetaNorm α X φ) ↔
      ∀ u ∈ 𝔪, ∀ v ∈ 𝔪, ∀ y ∈ 𝔪,
        α (h.projRight ⁅y, u⁆ : 𝔤) y * (α y y * α X v - α X y * α v y) =
          α (h.projRight ⁅y, v⁆ : 𝔤) y * (α y y * α X u - α X y * α u y) := by
  rw [isCyclicFinsler_alphaBetaNorm_iff_psi_eq_zero h hα hα_cyc hXm hX hφ hnonRiem hDouglas]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [alphaBetaPsi_apply, ← lie_skew y v, map_neg, Submodule.coe_neg, map_neg, LinearMap.neg_apply,
    bilin_isSymm_eq hα.isSymm y (h.projRight ⁅y, u⁆ : 𝔤),
    bilin_isSymm_eq hα.isSymm y (h.projRight ⁅v, y⁆ : 𝔤),
    bilin_isSymm_eq hα.isSymm y v, bilin_isSymm_eq hα.isSymm y u]
  constructor <;> intro heq <;> linarith

end Lemma41AndTheorem14

end

end Papers.arxiv_2304_01034
