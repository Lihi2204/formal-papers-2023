module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v2),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Papers.arxiv_2312_01997.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.MatrixLaplacian
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Section 2: Flattening Coordinates, Pullback Metric, and Perturbative Spectrum

Formalization of Section 2 of Bórquez and Droguett (*Casimir effect of a rough membrane in
2+1 Horava-Lifshitz theory*, `arXiv:2312.01997v2`, *Eur. Phys. J. C* 84, 62 (2024)):

1. Coordinate flattening diffeomorphism `flattenMap` / `flattenInv`, induced spatial metric
   `roughMetricMatrix`, its determinant, inverse `roughMetricInv`, pullback from the Euclidean
   metric, local Riemannian isometry, and vanishing scalar curvature.
2. Exact coordinate Laplace–Beltrami formula `roughLaplaceBeltramiExpr`, pullback relation to
   the Euclidean Laplacian, and eigenvalue identity for the anisotropic operator
   `anisotropicSpatialOp`.
3. Dimensionless rescaling `(u, v) = (x / L, ρ / a)`, second-order Taylor remainder identity and
   sharp bound `10 |t|³` for `|t| ≤ 1/2`, and operator approximation estimate against
   `pertLaplacianExpr`.
4. Dirichlet boundary conditions, `L²([0, 1]²)` orthonormality, unperturbed eigenvalues,
   first-order Rayleigh–Schrödinger shift `firstOrderShift`, the counterexample at finite `L`
   to the periodicity-orthogonality claim (`main.tex:334`), its sharp Fourier-orthogonality
   condition, and `L → ∞` asymptotic vanishing for `periodicRoughness`.

## Source correspondence
- `main.tex` (`arXiv:2312.01997v2`), Section 2 (lines 147–336).

## Formalization notes
- `main.tex:334` claims that periodicity of `h` implies vanishing of the `cos(2mπ u)` Fourier
  integral in `pertEigenvalue` for all `m`; `periodic_cosine_fourier_counterexample` refutes
  this at finite `L`, while `pertEigenvalue_eq_roughParams_of_cosine_orth` supplies the sharp
  hypothesis and `tendsto_cosine_fourier_periodicRoughness` establishes `L → ∞` decay.
-/

noncomputable section
public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Laplacian Manifold Matrix Real Topology

namespace Papers.arxiv_2312_01997

/-! ### Part 1: Flattening Diffeomorphism and Pullback Metric -/

section FlatteningMetric

/-- Composing `flattenMap a h` after `flattenInv a h` is the identity when `a ≠ 0` and
`a + h (q 0) ≠ 0`. -/
theorem flattenMap_flattenInv {a : ℝ} {h : ℝ → ℝ} (ha : a ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : a + h (q 0) ≠ 0) :
    flattenMap a h (flattenInv a h q) = q := by
  ext i
  fin_cases i
  · simp [flattenMap_apply_zero, flattenInv_apply_zero]
  · simp only [Fin.mk_one, Fin.isValue, flattenMap_apply_one, flattenInv_apply_zero,
      flattenInv_apply_one]
    field_simp [ha, hq]

/-- Composing `flattenInv a h` after `flattenMap a h` is the identity when `a ≠ 0` and
`a + h (p 0) ≠ 0`. -/
theorem flattenInv_flattenMap {a : ℝ} {h : ℝ → ℝ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : a + h (p 0) ≠ 0) :
    flattenInv a h (flattenMap a h p) = p := by
  ext i
  fin_cases i
  · simp [flattenInv_apply_zero, flattenMap_apply_zero]
  · simp only [Fin.mk_one, Fin.isValue, flattenInv_apply_one, flattenMap_apply_zero,
      flattenMap_apply_one]
    field_simp [ha, hp]

/-- The flattening map identifies the flat strip `[0, L] × [0, a]` with the rough membrane
region `{ (x, y) | 0 ≤ x ≤ L, 0 ≤ y ≤ a + h(x) }`. -/
theorem flattenMap_mem_strip_iff {a L : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hpos : ∀ x, 0 < a + h x) (p : EuclideanSpace ℝ (Fin 2)) :
    (p 0 ∈ Icc 0 L ∧ p 1 ∈ Icc 0 a) ↔
      ((flattenMap a h p) 0 ∈ Icc 0 L ∧
        (flattenMap a h p) 1 ∈ Icc 0 (a + h ((flattenMap a h p) 0))) := by
  have h1 : 0 < 1 + h (p 0) / a := by
    have hdiv : 0 < (a + h (p 0)) / a := div_pos (hpos (p 0)) ha
    have heq : 1 + h (p 0) / a = (a + h (p 0)) / a := by field_simp [ha.ne']
    rwa [heq]
  simp only [flattenMap_apply_zero, flattenMap_apply_one, mem_Icc]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨hp0, hpa⟩ ↦ ⟨mul_nonneg hp0 h1.le, ?_⟩, fun ⟨hq0, hqa⟩ ↦ ?_⟩
  · calc
      p 1 * (1 + h (p 0) / a) ≤ a * (1 + h (p 0) / a) :=
        mul_le_mul_of_nonneg_right hpa h1.le
      _ = a + h (p 0) := by field_simp [ha.ne']
  · refine ⟨nonneg_of_mul_nonneg_left hq0 h1, ?_⟩
    have hmul : p 1 * (1 + h (p 0) / a) ≤ a * (1 + h (p 0) / a) := by
      have heq : a * (1 + h (p 0) / a) = a + h (p 0) := by field_simp [ha.ne']
      rwa [heq]
    exact le_of_mul_le_mul_right hmul h1

/-- Smoothness (`C^m`) of `flattenMap a h` whenever `h` is `C^m`. -/
theorem contDiff_flattenMap {m : ℕ∞ω} (a : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ m h) :
    ContDiff ℝ m (flattenMap a h) := by
  rw [show flattenMap a h = fun p ↦ !₂[p 0, p 1 * (1 + h (p 0) / a)] from
    funext (flattenMap_def a h)]
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa using (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2)) (n := m))
  · simpa using (contDiff_piLp_apply (p := 2) (i := 1)).mul
      (contDiff_const.add ((hh.comp (contDiff_piLp_apply (p := 2) (i := 0))).div_const a))

/-- Smoothness (`C^m`) of `flattenInv a h` whenever `h` is `C^m` and `a + h` is nowhere
zero. -/
theorem contDiff_flattenInv {m : ℕ∞ω} (a : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ m h)
    (hpos : ∀ x, a + h x ≠ 0) : ContDiff ℝ m (flattenInv a h) := by
  rw [show flattenInv a h = fun q ↦ !₂[q 0, a * q 1 / (a + h (q 0))] from
    funext (flattenInv_def a h)]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · exact contDiff_piLp_apply (p := 2) (i := 0)
  · have hc0 : ContDiff ℝ m (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      contDiff_piLp_apply (p := 2) (i := 0)
    have hinv : ContDiff ℝ m (fun q : EuclideanSpace ℝ (Fin 2) ↦ (a + h (q 0))⁻¹) :=
      (contDiff_const.add (hh.comp hc0)).inv fun q ↦ hpos (q 0)
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (!₂[x 0, a * x 1 / (a + h (x 0))] : EuclideanSpace ℝ (Fin 2)) 1) =
        fun q ↦ (a * q 1) * (a + h (q 0))⁻¹ by ext q; simp [div_eq_mul_inv]]
    exact (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := 1))).mul hinv

/-- Bundled `C^∞` manifold diffeomorphism of `EuclideanSpace ℝ (Fin 2)` induced by
`flattenMap a h` and `flattenInv a h`. -/
def flattenDiffeomorph {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ x, a + h x ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun := flattenMap a h
  invFun := flattenInv a h
  left_inv p := flattenInv_flattenMap ha (hpos (p 0))
  right_inv q := flattenMap_flattenInv ha (hpos (q 0))
  contMDiff_toFun := (contDiff_flattenMap a hh).contMDiff
  contMDiff_invFun := (contDiff_flattenInv a hh hpos).contMDiff

/-- `roughMetricMatrix a h p` is symmetric. -/
theorem roughMetricMatrix_isSymm (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (roughMetricMatrix a h p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant formula `det (g_{ij}(x, ρ)) = (1 + h(x) / a)^2`. -/
theorem roughMetricMatrix_det (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (roughMetricMatrix a h p).det = (1 + h (p 0) / a) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [roughMetricMatrix_zero_zero, roughMetricMatrix_zero_one, roughMetricMatrix_one_zero,
    roughMetricMatrix_one_one]
  ring

/-- `roughMetricMatrix a h p` is positive definite whenever `a ≠ 0` and `∀ x, a + h x ≠ 0`. -/
theorem roughMetricMatrix_posDef {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hpos : ∀ x, a + h x ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (roughMetricMatrix a h p).PosDef := by
  rw [TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos]
  refine ⟨roughMetricMatrix_isSymm a h p, fun v hv ↦ ?_⟩
  set α : ℝ := 1 + h (p 0) / a
  set β : ℝ := deriv h (p 0) * p 1 / a
  have hα : α ≠ 0 := by
    rw [show α = (a + h (p 0)) / a by dsimp [α]; field_simp [ha]]
    exact div_ne_zero (hpos (p 0)) ha
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, roughMetricMatrix a h p i j * v i * v j) =
      v 0 ^ 2 + (β * v 0 + α * v 1) ^ 2 := by
    simp only [Fin.sum_univ_two, roughMetricMatrix_zero_zero, roughMetricMatrix_zero_one,
      roughMetricMatrix_one_zero, roughMetricMatrix_one_one, α, β]
    ring
  rw [hsum]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext k; fin_cases k <;> simp [hv0, hv1])
    rw [hv0]
    have hsq : 0 < (α * v 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hα hv1)
    nlinarith
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (sq_nonneg _)

/-- Entrywise `C^m` smoothness of `roughMetricMatrix a h` when `h` is `C^(m + 1)`. -/
theorem roughMetricMatrix_contDiff {m : ℕ∞ω} (a : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ (m + 1) h) (i j : Fin 2) :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 2) ↦ roughMetricMatrix a h p i j) := by
  have hc0 : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    contDiff_piLp_apply (p := 2) (i := 0)
  have hc1 : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    contDiff_piLp_apply (p := 2) (i := 1)
  have hh_m : ContDiff ℝ m h := hh.of_le le_self_add
  have hdh_m : ContDiff ℝ m (deriv h) := hh.deriv'
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ roughMetricMatrix a h p 0 0) =
        fun p ↦ 1 + (deriv h (p 0) * p 1 / a) ^ 2 from funext (roughMetricMatrix_zero_zero a h)]
    exact contDiff_const.add ((((hdh_m.comp hc0).mul hc1).div_const a).pow 2)
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ roughMetricMatrix a h p 0 1) =
        fun p ↦ (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a) from
      funext (roughMetricMatrix_zero_one a h)]
    exact (contDiff_const.add ((hh_m.comp hc0).div_const a)).mul
      (((hdh_m.comp hc0).mul hc1).div_const a)
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ roughMetricMatrix a h p 1 0) =
        fun p ↦ (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a) from
      funext (roughMetricMatrix_one_zero a h)]
    exact (contDiff_const.add ((hh_m.comp hc0).div_const a)).mul
      (((hdh_m.comp hc0).mul hc1).div_const a)
  · rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ roughMetricMatrix a h p 1 1) =
        fun p ↦ (1 + h (p 0) / a) ^ 2 from funext (roughMetricMatrix_one_one a h)]
    exact (contDiff_const.add ((hh_m.comp hc0).div_const a)).pow 2

/-- `roughMetricMatrix a h p * roughMetricInv a h p = 1` when `a ≠ 0` and `a + h (p 0) ≠ 0`. -/
theorem roughMetricMatrix_mul_roughMetricInv {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : a + h (p 0) ≠ 0) :
    roughMetricMatrix a h p * roughMetricInv a h p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, roughMetricMatrix_zero_zero,
      roughMetricMatrix_zero_one, roughMetricMatrix_one_zero, roughMetricMatrix_one_one,
      roughMetricInv_zero_zero, roughMetricInv_zero_one, roughMetricInv_one_zero,
      roughMetricInv_one_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true] <;>
    · field_simp [ha, hp]; ring

/-- `(roughMetricMatrix a h p)⁻¹ = roughMetricInv a h p` when `a ≠ 0` and `a + h (p 0) ≠ 0`. -/
theorem roughMetricMatrix_inv {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : a + h (p 0) ≠ 0) :
    (roughMetricMatrix a h p)⁻¹ = roughMetricInv a h p :=
  Matrix.inv_eq_right_inv (roughMetricMatrix_mul_roughMetricInv ha hp)

private lemma hasFDerivAt_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) p :=
  PiLp.hasFDerivAt_apply 2 p i

private lemma fderiv_flattenMap_coord (a : ℝ) {h : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h (p 0)) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ flattenMap a h y 0) p v = v 0 ∧
      fderiv ℝ (fun y ↦ flattenMap a h y 1) p v =
        (deriv h (p 0) * p 1 / a) * v 0 + (1 + h (p 0) / a) * v 1 := by
  have hc0 := hasFDerivAt_coord 0 p
  have hc1 := hasFDerivAt_coord 1 p
  have hcomp0 : (fun y ↦ flattenMap a h y 0) = fun y ↦ y 0 := funext (flattenMap_apply_zero a h)
  have hcomp1 : (fun y ↦ flattenMap a h y 1) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) * fun y ↦ 1 + h (y 0) / a :=
    funext (flattenMap_apply_one a h)
  have h0 : fderiv ℝ (fun y ↦ flattenMap a h y 0) p v = v 0 := by rw [hcomp0, hc0.fderiv]; rfl
  have hh0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + h (y 0) / a)
      ((deriv h (p 0) / a) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) p := by
    have hhd := ((hh.hasDerivAt.comp_hasFDerivAt p hc0).mul_const a⁻¹).const_add (1 : ℝ)
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + h (y 0) / a) =
      fun y ↦ 1 + h (y 0) * a⁻¹ by ext y; rw [div_eq_mul_inv]]
    simpa [div_eq_mul_inv, smul_smul, mul_comm] using hhd
  have h1 : fderiv ℝ (fun y ↦ flattenMap a h y 1) p v =
      (deriv h (p 0) * p 1 / a) * v 0 + (1 + h (p 0) / a) * v 1 := by
    rw [hcomp1, (hc1.mul hh0).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  exact ⟨h0, h1⟩

/-- Jacobian matrix factorization `Jᵀ * J = roughMetricMatrix` and `J * g⁻¹ * Jᵀ = 1` for
`flattenMap a h`. -/
theorem roughMetricInv_jacobian_orth {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hpos : ∀ x, a + h x ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∑ c : Fin 2, ∑ d : Fin 2,
      (roughMetricMatrix a h p)⁻¹ c d *
        fderiv ℝ (fun y ↦ flattenMap a h y i) p (EuclideanSpace.single c 1) *
        fderiv ℝ (fun y ↦ flattenMap a h y j) p (EuclideanSpace.single d 1) =
      if i = j then 1 else 0 := by
  have hd := fderiv_flattenMap_coord a (hh (p 0))
  have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 ∧
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [EuclideanSpace.single]
  have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 ∧
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp [EuclideanSpace.single]
  rw [roughMetricMatrix_inv ha (hpos (p 0))]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    · simp only [Fin.sum_univ_two, roughMetricInv_zero_zero, roughMetricInv_zero_one,
        roughMetricInv_one_zero, roughMetricInv_one_one, (hd _).1, (hd _).2, hs0.1, hs0.2,
        hs1.1, hs1.2, ↓reduceIte, zero_ne_one, one_ne_zero]
      field_simp [ha, hpos (p 0)]; ring

/-- Pulling back the standard Euclidean Riemannian metric along `flattenMap a h` yields
`TauCeti.Manifold.matrixRiemannianMetric (roughMetricMatrix a h)`. -/
theorem pullback_euclidean_eq_roughMetric {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ x, a + h x ≠ 0) :
    let hg_smooth : ∀ i j, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        roughMetricMatrix a h p i j) :=
      roughMetricMatrix_contDiff a (hh.of_le (by simp))
    let hg_pos : ∀ p, (roughMetricMatrix a h p).PosDef := roughMetricMatrix_posDef ha hpos
    let hΨ : ContDiff ℝ ∞ (flattenMap a h) := contDiff_flattenMap a hh
    let hinj : ∀ p, Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (flattenMap a h) p) := fun p ↦ by
      rw [mfderiv_eq_fderiv]
      obtain ⟨e, he⟩ :=
        (TauCeti.Manifold.fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian
          hg_pos (hΨ.differentiable (by simp))
          (roughMetricInv_jacobian_orth ha (hh.differentiable (by simp)) hpos)).1 p
      exact he ▸ e.injective
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top).pullback
        (flattenMap a h) (hΨ.contMDiff.of_le (by simp)) hinj =
      TauCeti.Manifold.matrixRiemannianMetric (roughMetricMatrix a h) hg_smooth hg_pos := by
  exact TauCeti.Manifold.pullback_riemannianMetricVectorSpace_eq_matrixRiemannianMetric
    (roughMetricMatrix_contDiff a (hh.of_le (by simp))) (roughMetricMatrix_posDef ha hpos)
    (contDiff_flattenMap a hh)
    (roughMetricInv_jacobian_orth ha (hh.differentiable (by simp)) hpos)

/-- `flattenMap a h ∘ WithMetric.ofWithMetric` is a local Riemannian isometry from
`WithMetric (matrixRiemannianMetric (roughMetricMatrix a h) ...)` to Euclidean `ℝ²`. -/
theorem isLocalRiemannianIsometry_flattenMap {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ x, a + h x ≠ 0) :
    let gM := TauCeti.Manifold.matrixRiemannianMetric (m := ∞) (roughMetricMatrix a h)
      (roughMetricMatrix_contDiff a (hh.of_le (by simp))) (roughMetricMatrix_posDef ha hpos)
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (flattenMap a h ∘ (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric gM → EuclideanSpace ℝ (Fin 2))) := by
  intro gM
  have hΨ : ContDiff ℝ ∞ (flattenMap a h) := contDiff_flattenMap a hh
  have horth := roughMetricInv_jacobian_orth ha (hh.differentiable (by simp)) hpos
  have hinv_euc := TauCeti.Manifold.fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian
    (roughMetricMatrix_posDef ha hpos) (hΨ.differentiable (by simp)) horth
  have hcomp_eq : ∀ q : TauCeti.WithMetric gM,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (flattenMap a h ∘ TauCeti.WithMetric.ofWithMetric) q =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (flattenMap a h) q.ofWithMetric).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            TauCeti.WithMetric.ofWithMetric q) := fun q ↦
    mfderiv_comp q ((hΨ.differentiable (by simp) q.ofWithMetric).mdifferentiableAt)
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric q).mdifferentiableAt
  refine ⟨hΨ.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric, fun q ↦ ?_,
    fun q v w ↦ ?_⟩
  · obtain ⟨e, he⟩ := hinv_euc.1 q.ofWithMetric
    refine ⟨e, ?_⟩
    ext u
    rw [hcomp_eq q, ContinuousLinearMap.comp_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_eq_fderiv, ← he]
    rfl
  · rw [hcomp_eq q, ContinuousLinearMap.comp_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      ContinuousLinearMap.comp_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_eq_fderiv]
    exact (hinv_euc.2 q.ofWithMetric
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q v)
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q w)).trans
      (TauCeti.Manifold.inner_withMetric_matrixRiemannianMetric q v w).symm

/-- Because `roughMetricMatrix a h` is pulled back from the flat Euclidean metric along the
diffeomorphism `flattenMap a h`, its scalar curvature vanishes identically. -/
theorem scalarCurvature_roughMetric_eq_zero {a : ℝ} (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ x, a + h x ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.Manifold.matrixRiemannianMetric (m := ∞) (roughMetricMatrix a h)
      (roughMetricMatrix_contDiff a (hh.of_le (by simp)))
      (roughMetricMatrix_posDef ha hpos)).scalarCurvature p = 0 := by
  let gE : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top
  have hpb := pullback_euclidean_eq_roughMetric ha hh hpos
  have hΨ : ContDiff ℝ ∞ (flattenMap a h) := contDiff_flattenMap a hh
  have hinv : ∀ x, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (flattenMap a h) x).IsInvertible := fun x ↦ by
    rw [mfderiv_eq_fderiv]
    exact (TauCeti.Manifold.fderiv_isInvertible_and_inner_eq_of_inverse_matrix_jacobian
      (roughMetricMatrix_posDef ha hpos) (hΨ.differentiable (by simp))
      (roughMetricInv_jacobian_orth ha (hh.differentiable (by simp)) hpos)).1 x
  have hsc := Bundle.ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible
    gE (hΨ.contMDiff.of_le (by simp)) hinv p
  have hcongr : (gE.pullback (flattenMap a h) (hΨ.contMDiff.of_le (by simp))
      (fun x ↦ (hinv x).injective)).scalarCurvature p =
      (TauCeti.Manifold.matrixRiemannianMetric (m := ∞) (roughMetricMatrix a h)
        (roughMetricMatrix_contDiff a (hh.of_le (by simp)))
        (roughMetricMatrix_posDef ha hpos)).scalarCurvature p := by rw [hpb]
  have hflat :=
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      gE (by rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl)
      (flattenMap a h p)
  rw [← hcongr, hsc, hflat]
  exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space (flattenMap a h p)

end FlatteningMetric

/-! ### Part 2: Exact Coordinate Laplace–Beltrami Formula and Anisotropic Operator -/

section LaplaceBeltramiFormula

private lemma fderiv_single_eq_deriv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    fderiv ℝ f p (EuclideanSpace.single i 1) =
      deriv (fun t : ℝ ↦ f (p + t • EuclideanSpace.single i 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).deriv.symm

private lemma hasDerivAt_partialDeriv_line {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ partialDeriv j φ (p + t • EuclideanSpace.single i 1))
      (secondPartialDeriv i j φ p) 0 := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have hpd : DifferentiableAt ℝ (fun z ↦ partialDeriv j φ z) p := by
    rw [show (fun z ↦ partialDeriv j φ z) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ from
      funext fun z ↦ partialDeriv_def j φ z]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp p
      (hfd.differentiable one_ne_zero p)
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
  have hpd0 : HasFDerivAt (fun z ↦ partialDeriv j φ z)
      (fderiv ℝ (fun z ↦ partialDeriv j φ z) p)
      (p + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hpd.hasFDerivAt
  rw [secondPartialDeriv_def]
  exact hpd0.comp_hasDerivAt 0 hline

/-- Symmetry of mixed second partial derivatives (Clairaut's theorem) for `C²` functions on `ℝ²`.
-/
theorem secondPartialDeriv_comm {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    secondPartialDeriv i j φ p = secondPartialDeriv j i φ p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  have hsym := (hφ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have hval (u v : Fin 2) : secondPartialDeriv u v φ p =
      fderiv ℝ (fderiv ℝ φ) p (EuclideanSpace.single u 1) (EuclideanSpace.single v 1) := by
    rw [secondPartialDeriv_def, show (fun z ↦ partialDeriv v φ z) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single v 1)) ∘ fderiv ℝ φ from
      funext fun z ↦ partialDeriv_def v φ z]
    rw [((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single v 1)).hasFDerivAt.comp
      p hfd.hasFDerivAt).fderiv]
    rfl
  rw [hval i j, hval j i]; exact hsym.eq _ _

private lemma line_zero_coord (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (p + t • EuclideanSpace.single (ι := Fin 2) 0 (1 : ℝ)) 0 = p 0 + t ∧
      (p + t • EuclideanSpace.single (ι := Fin 2) 0 (1 : ℝ)) 1 = p 1 := by simp

private lemma line_one_coord (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (p + t • EuclideanSpace.single (ι := Fin 2) 1 (1 : ℝ)) 0 = p 0 ∧
      (p + t • EuclideanSpace.single (ι := Fin 2) 1 (1 : ℝ)) 1 = p 1 + t := by simp

private lemma laplaceBeltrami_roughMetric_eq_aux {m : ℕ∞ω} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    {h : ℝ → ℝ} (hh : ContDiff ℝ (m + 1) h) (hpos : ∀ x, 0 < a + h x)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 2) ↦
      roughMetricMatrix a h p i j))
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (EuclideanSpace ℝ (Fin 2))
      (fun q : TauCeti.WithMetric (TauCeti.Manifold.matrixRiemannianMetric (m := m)
        (roughMetricMatrix a h) hg_smooth (roughMetricMatrix_posDef ha.ne' fun x ↦
          (hpos x).ne')) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q)]
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (φ ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.Manifold.matrixRiemannianMetric (m := m) (roughMetricMatrix a h)
            hg_smooth (roughMetricMatrix_posDef ha.ne' fun x ↦ (hpos x).ne')) p) =
      roughLaplaceBeltramiExpr a h φ p := by
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by
    have h2 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
    rw [← h2]; exact add_le_add hm le_rfl)
  have hh_diff : Differentiable ℝ h := hh2.differentiable (by simp)
  have hdh_diff : Differentiable ℝ (deriv h) := hh2.deriv'.differentiable one_ne_zero
  have hsqrt : ∀ z : EuclideanSpace ℝ (Fin 2),
      Real.sqrt (roughMetricMatrix a h z).det = 1 + h (z 0) / a := fun z ↦ by
    rw [roughMetricMatrix_det]
    exact Real.sqrt_sq (by
      rw [show 1 + h (z 0) / a = (a + h (z 0)) / a by field_simp [ha.ne']]
      exact (div_pos (hpos (z 0)) ha).le)
  have hfd_cont : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have hpd_cont (j : Fin 2) : ContDiff ℝ 1 (fun w ↦ partialDeriv j φ w) := by
    rw [show (fun w ↦ partialDeriv j φ w) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ from
      funext fun w ↦ partialDeriv_def j φ w]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp hfd_cont
  let w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (1 + h (z 0) / a) * partialDeriv 0 φ z - (z 1 * deriv h (z 0) / a) * partialDeriv 1 φ z
  let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    -(z 1 * deriv h (z 0) / a) * partialDeriv 0 φ z +
      ((a ^ 2 + (z 1 * deriv h (z 0)) ^ 2) / (a * (a + h (z 0)))) * partialDeriv 1 φ z
  have hw₀_eq : (fun z ↦ Real.sqrt (roughMetricMatrix a h z).det *
      ∑ j : Fin 2, (roughMetricMatrix a h z)⁻¹ 0 j *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) = w₀ := by
    ext z; rw [hsqrt z, roughMetricMatrix_inv ha.ne' (hpos (z 0)).ne', Fin.sum_univ_two]
    simp only [roughMetricInv_zero_zero, roughMetricInv_zero_one, ← partialDeriv_def]
    dsimp only [w₀]; field_simp [ha.ne', (hpos (z 0)).ne']; ring
  have hw₁_eq : (fun z ↦ Real.sqrt (roughMetricMatrix a h z).det *
      ∑ j : Fin 2, (roughMetricMatrix a h z)⁻¹ 1 j *
        fderiv ℝ φ z (EuclideanSpace.single j 1)) = w₁ := by
    ext z; rw [hsqrt z, roughMetricMatrix_inv ha.ne' (hpos (z 0)).ne', Fin.sum_univ_two]
    simp only [roughMetricInv_one_zero, roughMetricInv_one_one, ← partialDeriv_def]
    dsimp only [w₁]; field_simp [ha.ne', (hpos (z 0)).ne']
  have hc0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    contDiff_piLp_apply (p := 2) (i := 0)
  have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    contDiff_piLp_apply (p := 2) (i := 1)
  have hh0_c : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ h (z 0)) :=
    (hh2.of_le one_le_two).comp hc0
  have hdh0_c : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ deriv h (z 0)) :=
    hh2.deriv'.comp hc0
  have hw₀_diff : DifferentiableAt ℝ w₀ p :=
    (((contDiff_const.add (hh0_c.div_const a)).mul (hpd_cont 0)).sub
      (((hc1.mul hdh0_c).div_const a).mul (hpd_cont 1))).differentiable one_ne_zero p
  have hw₁_diff : DifferentiableAt ℝ w₁ p := by
    have hinv_den : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (a * (a + h (z 0)))⁻¹) :=
      (contDiff_const.mul (contDiff_const.add hh0_c)).inv
        fun z ↦ mul_ne_zero ha.ne' (hpos (z 0)).ne'
    have hcw₁_eq : w₁ = fun z ↦ -(z 1 * deriv h (z 0) / a) * partialDeriv 0 φ z +
        ((a ^ 2 + (z 1 * deriv h (z 0)) ^ 2) * (a * (a + h (z 0)))⁻¹) * partialDeriv 1 φ z := by
      ext z; simp [w₁, div_eq_mul_inv]
    rw [show DifferentiableAt ℝ w₁ p ↔ _ from Iff.rfl, hcw₁_eq]
    exact ((((hc1.mul hdh0_c).div_const a).neg.mul (hpd_cont 0)).add
      ((((contDiff_const.add ((hc1.mul hdh0_c).pow 2)).mul hinv_den)).mul
        (hpd_cont 1))).differentiable one_ne_zero p
  have hline0 : HasDerivAt (fun t : ℝ ↦ p 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hline1 : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  have hd_w₀ : fderiv ℝ w₀ p (EuclideanSpace.single 0 1) =
      (deriv h (p 0) / a) * partialDeriv 0 φ p +
        (1 + h (p 0) / a) * secondPartialDeriv 0 0 φ p -
        ((p 1 * deriv (deriv h) (p 0) / a) * partialDeriv 1 φ p +
          (p 1 * deriv h (p 0) / a) * secondPartialDeriv 0 1 φ p) := by
    rw [fderiv_single_eq_deriv hw₀_diff 0]
    have hA : HasDerivAt (fun t : ℝ ↦ 1 + h (p 0 + t) / a) (deriv h (p 0) / a) 0 := by
      have hh_pt : HasDerivAt h (deriv h (p 0)) (p 0 + 0) := by
        simpa using (hh_diff (p 0)).hasDerivAt
      simpa using ((hh_pt.comp 0 hline0).div_const a).const_add (1 : ℝ)
    have hB : HasDerivAt (fun t : ℝ ↦ p 1 * deriv h (p 0 + t) / a)
        (p 1 * deriv (deriv h) (p 0) / a) 0 := by
      have hdh_pt : HasDerivAt (deriv h) (deriv (deriv h) (p 0)) (p 0 + 0) := by
        simpa using (hdh_diff (p 0)).hasDerivAt
      simpa using ((hdh_pt.comp 0 hline0).const_mul (p 1)).div_const a
    have hcomb := (hA.mul (hasDerivAt_partialDeriv_line hφ p 0 0)).sub
      (hB.mul (hasDerivAt_partialDeriv_line hφ p 0 1))
    rw [show ((fun t : ℝ ↦ 1 + h (p 0 + t) / a) *
        fun t ↦ partialDeriv 0 φ (p + t • EuclideanSpace.single 0 1)) -
        ((fun t : ℝ ↦ p 1 * deriv h (p 0 + t) / a) *
        fun t ↦ partialDeriv 1 φ (p + t • EuclideanSpace.single 0 1)) =
        fun t ↦ w₀ (p + t • EuclideanSpace.single 0 1) from funext fun t ↦ by
      simp [w₀, (line_zero_coord p t).1, (line_zero_coord p t).2]] at hcomb
    simpa [add_zero] using hcomb.deriv
  have hd_w₁ : fderiv ℝ w₁ p (EuclideanSpace.single 1 1) =
      -(deriv h (p 0) / a) * partialDeriv 0 φ p -
        (p 1 * deriv h (p 0) / a) * secondPartialDeriv 1 0 φ p +
        ((2 * p 1 * deriv h (p 0) ^ 2 / (a * (a + h (p 0)))) * partialDeriv 1 φ p +
          ((a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a * (a + h (p 0)))) *
            secondPartialDeriv 1 1 φ p) := by
    rw [fderiv_single_eq_deriv hw₁_diff 1]
    have hC : HasDerivAt (fun t : ℝ ↦ -((p 1 + t) * deriv h (p 0) / a))
        (-(deriv h (p 0) / a)) 0 := by
      convert ((hline1.mul_const (deriv h (p 0))).div_const a).neg using 1; simp
    have hD : HasDerivAt
        (fun t : ℝ ↦ (a ^ 2 + ((p 1 + t) * deriv h (p 0)) ^ 2) / (a * (a + h (p 0))))
        (2 * p 1 * deriv h (p 0) ^ 2 / (a * (a + h (p 0)))) 0 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ ((p 1 + t) * deriv h (p 0)) ^ 2)
          (2 * ((p 1 + 0) * deriv h (p 0)) * (1 * deriv h (p 0))) 0 := by
        convert (hline1.mul_const (deriv h (p 0))).pow 2 using 1; ring
      convert (hsq.const_add (a ^ 2)).div_const (a * (a + h (p 0))) using 1; ring
    have hcomb := (hC.mul (hasDerivAt_partialDeriv_line hφ p 1 0)).add
      (hD.mul (hasDerivAt_partialDeriv_line hφ p 1 1))
    rw [show ((fun t : ℝ ↦ -((p 1 + t) * deriv h (p 0) / a)) *
        fun t ↦ partialDeriv 0 φ (p + t • EuclideanSpace.single 1 1)) +
        ((fun t : ℝ ↦ (a ^ 2 + ((p 1 + t) * deriv h (p 0)) ^ 2) / (a * (a + h (p 0)))) *
        fun t ↦ partialDeriv 1 φ (p + t • EuclideanSpace.single 1 1)) =
        fun t ↦ w₁ (p + t • EuclideanSpace.single 1 1) from funext fun t ↦ by
      simp [w₁, (line_one_coord p t).1, (line_one_coord p t).2]] at hcomb
    rw [hcomb.deriv]; simp only [add_zero, zero_smul]; ring
  rw [TauCeti.Manifold.laplaceBeltrami_withMetric_matrixRiemannianMetric hm hφ p,
    Fin.sum_univ_two, hsqrt p, hw₀_eq, hw₁_eq, hd_w₀, hd_w₁,
    secondPartialDeriv_comm hφ p 1 0, roughLaplaceBeltramiExpr_def]
  field_simp [ha.ne', (hpos (p 0)).ne']; ring

/-- Exact coordinate Laplace–Beltrami formula (Eq. 2.8) for `C²` roughness profiles `h` and `C²`
functions `φ`. -/
theorem laplaceBeltrami_roughMetric_eq {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hpos : ∀ x, 0 < a + h x) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (φ ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.Manifold.matrixRiemannianMetric (m := 1) (roughMetricMatrix a h)
            (roughMetricMatrix_contDiff a (hh.of_le (by norm_num)))
            (roughMetricMatrix_posDef ha.ne' fun x ↦ (hpos x).ne')) p) =
      roughLaplaceBeltramiExpr a h φ p :=
  laplaceBeltrami_roughMetric_eq_aux le_rfl ha (hh.of_le (by norm_num)) hpos _ hφ p

/-- Smooth (`C^∞`) specialization of `laplaceBeltrami_roughMetric_eq`, matching the `C^∞`
pullback isometry setup. -/
theorem laplaceBeltrami_roughMetric_eq_smooth {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ x, 0 < a + h x) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (φ ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.Manifold.matrixRiemannianMetric (m := ∞) (roughMetricMatrix a h)
            (roughMetricMatrix_contDiff a (hh.of_le (by simp)))
            (roughMetricMatrix_posDef ha.ne' fun x ↦ (hpos x).ne')) p) =
      roughLaplaceBeltramiExpr a h φ p := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : TauCeti.WithMetric (TauCeti.Manifold.matrixRiemannianMetric (m := ∞)
        (roughMetricMatrix a h) (roughMetricMatrix_contDiff a (hh.of_le (by simp)))
        (roughMetricMatrix_posDef ha.ne' fun x ↦ (hpos x).ne')) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp : (1 : ℕ∞ω) ≤ ∞)
  exact laplaceBeltrami_roughMetric_eq_aux (by simp) ha (hh.of_le (by simp)) hpos _ hφ p

/-- Under the flattening isometry `flattenMap a h`, the Laplace–Beltrami operator of the rough
metric equals the flat Euclidean Laplacian of `φ ∘ flattenInv a h` evaluated at
`flattenMap a h p`. -/
theorem laplaceBeltrami_roughMetric_eq_euclidean_pullback {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ x, 0 < a + h x) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughLaplaceBeltramiExpr a h φ p =
      Δ (φ ∘ flattenInv a h) (flattenMap a h p) := by
  have hiso := isLocalRiemannianIsometry_flattenMap ha.ne' hh fun x ↦ (hpos x).ne'
  set gM := TauCeti.Manifold.matrixRiemannianMetric (m := ∞) (roughMetricMatrix a h)
    (roughMetricMatrix_contDiff a (hh.of_le (by simp)))
    (roughMetricMatrix_posDef ha.ne' fun x ↦ (hpos x).ne')
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : TauCeti.WithMetric gM ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hcomp_id : (φ ∘ flattenInv a h) ∘
      (flattenMap a h ∘ (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric gM → EuclideanSpace ℝ (Fin 2))) =
      φ ∘ TauCeti.WithMetric.ofWithMetric := by
    ext q; simp only [Function.comp_apply]
    rw [flattenInv_flattenMap ha.ne' (hpos (q.ofWithMetric 0)).ne']
  have hcont_c : ContDiff ℝ 2 (φ ∘ flattenInv a h) :=
    hφ.comp ((contDiff_flattenInv a hh fun x ↦ (hpos x).ne').of_le (by simp))
  have hlap := hiso.laplaceBeltrami_comp (u := φ ∘ flattenInv a h)
    (x := TauCeti.WithMetric.toWithMetric gM p) hcont_c.contMDiff.contMDiffAt
  dsimp only [Function.comp_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric] at hlap
  rw [hcomp_id] at hlap
  have hflat : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (φ ∘ flattenInv a h) (flattenMap a h p) = Δ (φ ∘ flattenInv a h) (flattenMap a h p) :=
    TauCeti.Manifold.laplaceBeltrami_eq_laplacian hcont_c (flattenMap a h p)
  rw [← hflat, ← hlap]
  exact (laplaceBeltrami_roughMetric_eq_smooth ha hh hpos hφ p).symm

/-- Anisotropic Hořava–Lifshitz spatial operator eigenvalue identity (Eq. 2.11): if `lap φ =
-lam * φ` and `lap` commutes with scalar multiplication, then `(-1)^z l^{2(z-1)} Δ^z φ =
l^{2(z-1)} lam^z φ`. -/
theorem anisotropicSpatialOp_eigenvalue {X : Type*} (l lam : ℝ) (z : ℕ)
    (lap : (X → ℝ) → (X → ℝ)) (φ : X → ℝ)
    (hlap_smul : ∀ (c : ℝ) (ψ : X → ℝ) (x : X), lap (fun y ↦ c * ψ y) x = c * lap ψ x)
    (heig : ∀ x, lap φ x = -lam * φ x) (x : X) :
    anisotropicSpatialOp l z lap φ x = l ^ (2 * (z - 1)) * lam ^ z * φ x := by
  have hiter : ∀ k : ℕ, ∀ y : X, (lap^[k] φ) y = (-lam) ^ k * φ y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply', funext ih, hlap_smul, heig y]; ring
  rw [anisotropicSpatialOp_def, hiter z x]
  have hsign : (-1 : ℝ) ^ z * (-lam) ^ z = lam ^ z := by rw [← mul_pow]; simp
  calc (-1 : ℝ) ^ z * l ^ (2 * (z - 1)) * ((-lam) ^ z * φ x)
      = l ^ (2 * (z - 1)) * ((-1 : ℝ) ^ z * (-lam) ^ z) * φ x := by ring
    _ = l ^ (2 * (z - 1)) * lam ^ z * φ x := by rw [hsign]

/-- Specialization of `anisotropicSpatialOp_eigenvalue` to the Riemannian Laplace–Beltrami
operator on any `C²` manifold. -/
theorem laplaceBeltrami_anisotropicSpatialOp_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (l lam : ℝ) (z : ℕ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (heig : ∀ x, TauCeti.Manifold.laplaceBeltrami I φ x = -lam * φ x) (x : M) :
    anisotropicSpatialOp l z (TauCeti.Manifold.laplaceBeltrami I) φ x =
      l ^ (2 * (z - 1)) * lam ^ z * φ x := by
  have hiter : ∀ k : ℕ, ∀ y : M,
      ((TauCeti.Manifold.laplaceBeltrami I)^[k] φ) y = (-lam) ^ k * φ y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply']
      have heq : (TauCeti.Manifold.laplaceBeltrami I)^[k] φ = ((-lam) ^ k : ℝ) • φ := funext ih
      rw [heq, TauCeti.Manifold.laplaceBeltrami_smul I _ hφ y, heig y]; ring
  rw [anisotropicSpatialOp_def, hiter z x]
  have hsign : (-1 : ℝ) ^ z * (-lam) ^ z = lam ^ z := by rw [← mul_pow]; simp
  calc (-1 : ℝ) ^ z * l ^ (2 * (z - 1)) * ((-lam) ^ z * φ x)
      = l ^ (2 * (z - 1)) * ((-1 : ℝ) ^ z * (-lam) ^ z) * φ x := by ring
    _ = l ^ (2 * (z - 1)) * lam ^ z * φ x := by rw [hsign]

end LaplaceBeltramiFormula

/-! ### Part 3: Dimensionless Coordinates and Perturbative Expansion -/

section DimensionlessPerturbation

private lemma rescale_line (a L u v t : ℝ) (i : Fin 2) :
    !₂[((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 0 * L,
      ((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 1 * a] =
      !₂[u * L, v * a] + (t * (if i = 0 then L else a)) • EuclideanSpace.single i 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma differentiableAt_rescale_comp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (a L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ f !₂[z 0 * L, z 1 * a]) q := by
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.smulRight (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)
        (L • EuclideanSpace.single (ι := Fin 2) 0 (1 : ℝ))) +
      (ContinuousLinearMap.smulRight (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
        (a • EuclideanSpace.single (ι := Fin 2) 1 (1 : ℝ)))
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ f !₂[z 0 * L, z 1 * a]) = f ∘ S by
    ext z; congr 1; ext i; fin_cases i <;> simp [S]]
  exact (hf (S q)).comp q S.differentiableAt

private lemma deriv_comp_rescale_line {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (a L u v : ℝ) (i : Fin 2) :
    deriv (fun t : ℝ ↦ f !₂[((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 0 * L,
      ((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 1 * a]) 0 =
      (if i = 0 then L else a) * partialDeriv i f !₂[u * L, v * a] := by
  set c : ℝ := if i = 0 then L else a
  have hline : HasDerivAt (fun t : ℝ ↦ !₂[u * L, v * a] + (t * c) • EuclideanSpace.single i 1)
      (c • EuclideanSpace.single i 1) 0 := by
    have ht : HasDerivAt (fun t : ℝ ↦ t * c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    simpa using (ht.smul_const (EuclideanSpace.single i 1)).const_add !₂[u * L, v * a]
  have hf0 : HasFDerivAt f (fderiv ℝ f !₂[u * L, v * a])
      (!₂[u * L, v * a] + ((0 : ℝ) * c) • EuclideanSpace.single i 1) := by
    simpa using (hf !₂[u * L, v * a]).hasFDerivAt
  have heq : (fun t : ℝ ↦ f !₂[((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 0 * L,
      ((!₂[u, v] + t • EuclideanSpace.single (ι := Fin 2) i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) 1 * a]) =
      f ∘ fun t : ℝ ↦ !₂[u * L, v * a] + (t * c) • EuclideanSpace.single i 1 := by
    ext t; exact congrArg f (rescale_line a L u v t i)
  rw [heq, (hf0.comp_hasDerivAt 0 hline).deriv, map_smul, smul_eq_mul, partialDeriv_def]

/-- First partial derivatives of the rescaled field `ψ(u, v) = φ(u L, v a)`. -/
theorem partialDeriv_rescaled (a L : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Differentiable ℝ φ) (u v : ℝ) :
    partialDeriv 0 (fun q ↦ φ !₂[q 0 * L, q 1 * a]) !₂[u, v] =
        L * partialDeriv 0 φ !₂[u * L, v * a] ∧
      partialDeriv 1 (fun q ↦ φ !₂[q 0 * L, q 1 * a]) !₂[u, v] =
        a * partialDeriv 1 φ !₂[u * L, v * a] := by
  have hd := differentiableAt_rescale_comp hφ a L !₂[u, v]
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_def, fderiv_single_eq_deriv hd 0]
    simpa using deriv_comp_rescale_line hφ a L u v 0
  · rw [partialDeriv_def, fderiv_single_eq_deriv hd 1]
    simpa using deriv_comp_rescale_line hφ a L u v 1

private lemma secondPartialDeriv_rescaled_aux (a L : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (j i : Fin 2) (u v : ℝ) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ !₂[q 0 * L, q 1 * a]
    secondPartialDeriv i j ψ !₂[u, v] =
      (if j = 0 then L else a) * (if i = 0 then L else a) *
        secondPartialDeriv i j φ !₂[u * L, v * a] := by
  intro ψ
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have hpd_diff : Differentiable ℝ (fun z ↦ partialDeriv j φ z) := by
    rw [show (fun z ↦ partialDeriv j φ z) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ from
      funext fun z ↦ partialDeriv_def j φ z]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiable.comp
      (hfd.differentiable one_ne_zero)
  have hpd_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ partialDeriv j ψ q) =
      fun q ↦ (if j = 0 then L else a) * partialDeriv j φ !₂[q 0 * L, q 1 * a] := by
    ext q
    have hq : q = !₂[q 0, q 1] := by ext k; fin_cases k <;> rfl
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simpa [← hq, ψ] using (partialDeriv_rescaled a L hφd (q 0) (q 1)).1
    · simpa [← hq, ψ] using (partialDeriv_rescaled a L hφd (q 0) (q 1)).2
  have hd : DifferentiableAt ℝ (fun q ↦ partialDeriv j ψ q) !₂[u, v] :=
    hpd_eq ▸ (differentiableAt_rescale_comp hpd_diff a L !₂[u, v]).const_mul _
  have hline : HasDerivAt (fun t : ℝ ↦ !₂[u, v] + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add !₂[u, v]
  have hcomp_da : DifferentiableAt ℝ (fun t : ℝ ↦
      partialDeriv j φ !₂[((!₂[u, v] + t • EuclideanSpace.single i 1) :
          EuclideanSpace ℝ (Fin 2)) 0 * L,
        ((!₂[u, v] + t • EuclideanSpace.single i 1) :
          EuclideanSpace ℝ (Fin 2)) 1 * a]) 0 := by
    have hda : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        partialDeriv j φ !₂[z 0 * L, z 1 * a]) (!₂[u, v] + (0 : ℝ) • EuclideanSpace.single i 1) :=
      differentiableAt_rescale_comp hpd_diff a L _
    change DifferentiableAt ℝ ((fun z : EuclideanSpace ℝ (Fin 2) ↦
        partialDeriv j φ !₂[z 0 * L, z 1 * a]) ∘
      (fun t : ℝ ↦ !₂[u, v] + t • EuclideanSpace.single i 1)) 0
    exact hda.comp 0 hline.differentiableAt
  have hfn : (fun t : ℝ ↦ partialDeriv j ψ (!₂[u, v] + t • EuclideanSpace.single i 1)) =
      fun t ↦ (if j = 0 then L else a) *
        partialDeriv j φ !₂[((!₂[u, v] + t • EuclideanSpace.single i 1) :
            EuclideanSpace ℝ (Fin 2)) 0 * L,
          ((!₂[u, v] + t • EuclideanSpace.single i 1) :
            EuclideanSpace ℝ (Fin 2)) 1 * a] := funext fun t ↦ congrFun hpd_eq _
  rw [secondPartialDeriv_def, fderiv_single_eq_deriv hd i, hfn, deriv_const_mul _ hcomp_da,
    deriv_comp_rescale_line hpd_diff a L u v i, secondPartialDeriv_def, partialDeriv_def]
  ring

/-- Second partial derivatives of the rescaled field `ψ(u, v) = φ(u L, v a)`. -/
theorem secondPartialDeriv_rescaled (a L : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (u v : ℝ) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ !₂[q 0 * L, q 1 * a]
    secondPartialDeriv 0 0 ψ !₂[u, v] = L ^ 2 * secondPartialDeriv 0 0 φ !₂[u * L, v * a] ∧
      secondPartialDeriv 1 1 ψ !₂[u, v] = a ^ 2 * secondPartialDeriv 1 1 φ !₂[u * L, v * a] ∧
      secondPartialDeriv 0 1 ψ !₂[u, v] = L * a * secondPartialDeriv 0 1 φ !₂[u * L, v * a] :=
  ⟨by simpa [sq] using secondPartialDeriv_rescaled_aux a L hφ 0 0 u v,
   by simpa [sq] using secondPartialDeriv_rescaled_aux a L hφ 1 1 u v,
   by simpa [mul_comm] using secondPartialDeriv_rescaled_aux a L hφ 1 0 u v⟩

/-- Exact coordinate rescaling identity for `roughLaplaceBeltramiExpr` under the dimensionless
parameterization `x = u * L`, `ρ = v * a`. -/
theorem roughLaplaceBeltramiExpr_rescaled {a L : ℝ} (ha : a ≠ 0) (hL : L ≠ 0) (h : ℝ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ) (u v : ℝ) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ !₂[q 0 * L, q 1 * a]
    roughLaplaceBeltramiExpr a h φ !₂[u * L, v * a] =
      (1 / L ^ 2) * secondPartialDeriv 0 0 ψ !₂[u, v] +
        ((1 / a ^ 2) * (1 + rescaledRoughness L h u / a)⁻¹ ^ 2 +
          (v * deriv h (u * L)) ^ 2 / (a + rescaledRoughness L h u) ^ 2) *
          secondPartialDeriv 1 1 ψ !₂[u, v] -
        (2 * v * deriv h (u * L) / (L * (a + rescaledRoughness L h u))) *
          secondPartialDeriv 0 1 ψ !₂[u, v] +
        (-(v * deriv (deriv h) (u * L) / (a + rescaledRoughness L h u)) +
          2 * v * deriv h (u * L) ^ 2 / (a + rescaledRoughness L h u) ^ 2) *
          partialDeriv 1 ψ !₂[u, v] := by
  intro ψ
  have h1 := partialDeriv_rescaled a L (hφ.differentiable (by simp)) u v
  have h2 := secondPartialDeriv_rescaled a L hφ u v
  dsimp only [ψ] at h1 h2 ⊢
  rw [roughLaplaceBeltramiExpr_def, h2.1, h2.2.1, h2.2.2, h1.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rescaledRoughness_apply]
  rw [show 1 + h (u * L) / a = (a + h (u * L)) / a by field_simp [ha], inv_div]
  field_simp [ha, hL]

/-- Exact algebraic remainder of the 2nd-order Taylor expansion of `(1 + t)⁻²`. -/
theorem inv_one_add_sq_taylor_remainder {t : ℝ} (ht : 1 + t ≠ 0) :
    (1 + t)⁻¹ ^ 2 - (1 - 2 * t + 3 * t ^ 2) = -(t ^ 3 * (4 + 3 * t)) / (1 + t) ^ 2 := by
  field_simp [ht]; ring

/-- Sharp remainder bound `|(1 + t)⁻² - (1 - 2 t + 3 t²)| ≤ 10 |t|³` for `|t| ≤ 1 / 2`. -/
theorem abs_inv_one_add_sq_taylor_remainder_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t)⁻¹ ^ 2 - (1 - 2 * t + 3 * t ^ 2)| ≤ 10 * |t| ^ 3 := by
  have ⟨htl, htu⟩ := abs_le.1 ht
  have ht1 : 0 < 1 + t := by linarith
  have hnum : 0 ≤ 4 + 3 * t := by linarith
  have hquad : 4 + 3 * t ≤ 10 * (1 + t) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * t + 1) (by linarith : 0 ≤ 5 * t + 6)]
  rw [inv_one_add_sq_taylor_remainder ht1.ne', abs_div, abs_neg, abs_mul, abs_pow,
    abs_of_nonneg hnum, abs_of_pos (sq_pos_of_pos ht1), div_le_iff₀ (sq_pos_of_pos ht1)]
  nlinarith [pow_nonneg (abs_nonneg t) 3]

/-- Pointwise operator approximation bound between the exact rescaled Laplace–Beltrami operator
and the simplified second-order perturbative operator `pertLaplacianExpr`. -/
theorem abs_roughLaplaceBeltramiExpr_sub_pertLaplacianExpr_le {a L : ℝ} (ha : 0 < a) (hL : L ≠ 0)
    (h : ℝ → ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ) {u v : ℝ}
    (hv : |v| ≤ 1) (ht : |rescaledRoughness L h u| ≤ a / 2) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ φ !₂[q 0 * L, q 1 * a]
    |roughLaplaceBeltramiExpr a h φ !₂[u * L, v * a] - pertLaplacianExpr a L h ψ !₂[u, v]| ≤
      (10 * |rescaledRoughness L h u| ^ 3 / a ^ 5 + 4 * deriv h (u * L) ^ 2 / a ^ 2) *
          |secondPartialDeriv 1 1 ψ !₂[u, v]| +
        (4 * |deriv h (u * L)| / (|L| * a)) * |secondPartialDeriv 0 1 ψ !₂[u, v]| +
        (2 * |deriv (deriv h) (u * L)| / a + 8 * deriv h (u * L) ^ 2 / a ^ 2) *
          |partialDeriv 1 ψ !₂[u, v]| := by
  intro ψ
  set r : ℝ := rescaledRoughness L h u
  set t : ℝ := r / a
  have ht_abs : |t| ≤ 1 / 2 := by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
  have hah_lb : a / 2 ≤ a + r := by linarith [(abs_le.1 ht).1]
  have hah_pos : 0 < a + r := lt_of_lt_of_le (half_pos ha) hah_lb
  have hden : (a / 2) ^ 2 ≤ (a + r) ^ 2 := pow_le_pow_left₀ (half_pos ha).le hah_lb 2
  have hvsq : v ^ 2 ≤ 1 := by simpa using sq_le_sq.2 (by simpa using hv : |v| ≤ |(1 : ℝ)|)
  have hdiff : roughLaplaceBeltramiExpr a h φ !₂[u * L, v * a] -
      pertLaplacianExpr a L h ψ !₂[u, v] =
      ((1 / a ^ 2) * ((1 + t)⁻¹ ^ 2 - (1 - 2 * t + 3 * t ^ 2)) +
        (v * deriv h (u * L)) ^ 2 / (a + r) ^ 2) * secondPartialDeriv 1 1 ψ !₂[u, v] -
      (2 * v * deriv h (u * L) / (L * (a + r))) * secondPartialDeriv 0 1 ψ !₂[u, v] +
      (-(v * deriv (deriv h) (u * L) / (a + r)) + 2 * v * deriv h (u * L) ^ 2 / (a + r) ^ 2) *
        partialDeriv 1 ψ !₂[u, v] := by
    rw [roughLaplaceBeltramiExpr_rescaled ha.ne' hL h hφ u v, pertLaplacianExpr_def,
      pertPotential_def]
    simp only [Matrix.cons_val_zero]
    change _ - ((1 / L ^ 2) * secondPartialDeriv 0 0 ψ !₂[u, v] +
      (1 / a ^ 2 - (1 / a ^ 2) * (2 * r / a - 3 * (r / a) ^ 2)) *
        secondPartialDeriv 1 1 ψ !₂[u, v]) = _
    dsimp only [t]; ring
  have hc1a :
      |(1 / a ^ 2) * ((1 + t)⁻¹ ^ 2 - (1 - 2 * t + 3 * t ^ 2))| ≤ 10 * |r| ^ 3 / a ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / a ^ 2 * |(1 + t)⁻¹ ^ 2 - (1 - 2 * t + 3 * t ^ 2)|
        ≤ 1 / a ^ 2 * (10 * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left
            (abs_inv_one_add_sq_taylor_remainder_le ht_abs) (by positivity)
      _ = 10 * |r| ^ 3 / a ^ 5 := by rw [abs_div, abs_of_pos ha, div_pow]; ring
  have hc1b : |(v * deriv h (u * L)) ^ 2 / (a + r) ^ 2| ≤ 4 * deriv h (u * L) ^ 2 / a ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc (v * deriv h (u * L)) ^ 2 / (a + r) ^ 2
        ≤ deriv h (u * L) ^ 2 / (a / 2) ^ 2 :=
          div_le_div₀ (sq_nonneg _) (by nlinarith [sq_nonneg (deriv h (u * L))])
            (sq_pos_of_pos (half_pos ha)) hden
      _ = 4 * deriv h (u * L) ^ 2 / a ^ 2 := by ring
  have hc2 : |2 * v * deriv h (u * L) / (L * (a + r))| ≤ 4 * |deriv h (u * L)| / (|L| * a) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hah_pos]
    calc 2 * |v| * |deriv h (u * L)| / (|L| * (a + r))
        ≤ 2 * 1 * |deriv h (u * L)| / (|L| * (a / 2)) :=
          div_le_div₀ (by positivity) (by gcongr) (mul_pos (abs_pos.2 hL) (half_pos ha))
            (mul_le_mul_of_nonneg_left hah_lb (abs_nonneg L))
      _ = 4 * |deriv h (u * L)| / (|L| * a) := by ring
  have hc3a : |v * deriv (deriv h) (u * L) / (a + r)| ≤ 2 * |deriv (deriv h) (u * L)| / a := by
    rw [abs_div, abs_mul, abs_of_pos hah_pos]
    calc |v| * |deriv (deriv h) (u * L)| / (a + r)
        ≤ 1 * |deriv (deriv h) (u * L)| / (a / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (half_pos ha) hah_lb
      _ = 2 * |deriv (deriv h) (u * L)| / a := by ring
  have hc3b : |2 * v * deriv h (u * L) ^ 2 / (a + r) ^ 2| ≤ 8 * deriv h (u * L) ^ 2 / a ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_sq, abs_of_pos (sq_pos_of_pos hah_pos)]
    calc 2 * |v| * deriv h (u * L) ^ 2 / (a + r) ^ 2
        ≤ 2 * 1 * deriv h (u * L) ^ 2 / (a / 2) ^ 2 :=
          div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos (half_pos ha)) hden
      _ = 8 * deriv h (u * L) ^ 2 / a ^ 2 := by ring
  rw [hdiff]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  simp only [abs_mul]
  gcongr
  · exact (abs_add_le _ _).trans (add_le_add hc1a hc1b)
  · exact (abs_add_le _ _).trans (add_le_add (by simpa [abs_neg] using hc3a) hc3b)

end DimensionlessPerturbation

/-! ### Part 4: Unperturbed Eigenfunctions, First-Order Shift, and Line 334 Periodicity Claim -/

section EigenfunctionsAndShift

/-- Dirichlet boundary condition at `v = 0`. -/
theorem unpertEigenfunction_zero_bottom (n m : ℕ) (u : ℝ) :
    unpertEigenfunction n m !₂[u, 0] = 0 := by simp [unpertEigenfunction_def]

/-- Dirichlet boundary condition at `v = 1`. -/
theorem unpertEigenfunction_zero_top (n m : ℕ) (u : ℝ) :
    unpertEigenfunction n m !₂[u, 1] = 0 := by simp [unpertEigenfunction_def, Real.sin_nat_mul_pi]

/-- Dirichlet boundary condition at `u = 0`. -/
theorem unpertEigenfunction_zero_left (n m : ℕ) (v : ℝ) :
    unpertEigenfunction n m !₂[0, v] = 0 := by simp [unpertEigenfunction_def]

/-- Dirichlet boundary condition at `u = 1`. -/
theorem unpertEigenfunction_zero_right (n m : ℕ) (v : ℝ) :
    unpertEigenfunction n m !₂[1, v] = 0 := by simp [unpertEigenfunction_def, Real.sin_nat_mul_pi]

private lemma cos_mul_cos_eq (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma integral_cos_mul_add (w φ : ℝ) (hw : w ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.cos (w * u + φ) = (Real.sin (w + φ) - Real.sin φ) / w := by
  rw [intervalIntegral.integral_comp_mul_add (f := Real.cos) hw φ]
  simp only [mul_zero, zero_add, mul_one, integral_cos, smul_eq_mul, div_eq_inv_mul]

private lemma integral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * u) = 0 := by
  have hc : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero
  rw [show (fun u : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * u)) =
      fun u ↦ Real.cos (((k : ℝ) * Real.pi) * u + 0) by ext u; rw [add_zero],
    integral_cos_mul_add _ 0 hc]
  simp [Real.sin_int_mul_pi]

private lemma integral_sin_mul_sin_unit {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * Real.sin ((n' : ℝ) * Real.pi * x) =
      if n = n' then 1 / 2 else 0 := by
  have heq : (fun x : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * x) * Real.sin ((n' : ℝ) * Real.pi * x)) =
      fun x ↦ (Real.cos (((n : ℤ) - (n' : ℤ) : ℤ) * Real.pi * x) -
        Real.cos (((n : ℤ) + (n' : ℤ) : ℤ) * Real.pi * x)) / 2 := by
    ext x; rw [show Real.sin ((n : ℝ) * Real.pi * x) * Real.sin ((n' : ℝ) * Real.pi * x) =
      (Real.cos ((n : ℝ) * Real.pi * x - (n' : ℝ) * Real.pi * x) -
        Real.cos ((n : ℝ) * Real.pi * x + (n' : ℝ) * Real.pi * x)) / 2 by
      rw [Real.cos_sub, Real.cos_add]; ring]; push_cast; ring_nf
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((n : ℤ) - (n' : ℤ) : ℤ) * Real.pi * x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((n : ℤ) + (n' : ℤ) : ℤ) * Real.pi * x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h2,
    integral_cos_int_mul_pi (by omega : (n : ℤ) + (n' : ℤ) ≠ 0)]
  by_cases hnn : n = n'
  · subst hnn; simp
  · rw [integral_cos_int_mul_pi (by omega : (n : ℤ) - (n' : ℤ) ≠ 0)]; simp [hnn]

/-- `L²([0, 1]²)` orthonormality of the unperturbed Dirichlet modes `unpertEigenfunction`. -/
theorem unpertEigenfunction_orthonormal {n m n' m' : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hn' : 1 ≤ n') (hm' : 1 ≤ m') :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        unpertEigenfunction n m !₂[u, v] * unpertEigenfunction n' m' !₂[u, v] =
      if n = n' ∧ m = m' then 1 else 0 := by
  have hrew (u : ℝ) : (fun v : ℝ ↦
      unpertEigenfunction n m !₂[u, v] * unpertEigenfunction n' m' !₂[u, v]) =
      fun v ↦ (4 * (Real.sin ((m : ℝ) * Real.pi * u) * Real.sin ((m' : ℝ) * Real.pi * u))) *
        (Real.sin ((n : ℝ) * Real.pi * v) * Real.sin ((n' : ℝ) * Real.pi * v)) := by
    ext v; simp only [unpertEigenfunction_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_sin_unit hn hn',
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_sin_mul_sin_unit hm hm']
  by_cases hn_eq : n = n' <;> by_cases hm_eq : m = m' <;> simp [hn_eq, hm_eq]; norm_num

private lemma diff_sin_prod (a b c : ℝ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * f (b * z 1) * g (c * z 0)) :=
  ((contDiff_const.mul (hf.comp (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := 1))))).mul
    (hg.comp (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := 0))))).differentiable
      one_ne_zero

private lemma partialDeriv_zero_unpertEigenfunction (n m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (unpertEigenfunction n m) p =
      2 * ((m : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * p 1) *
        Real.cos ((m : ℝ) * Real.pi * p 0) := by
  have hd_u : DifferentiableAt ℝ (unpertEigenfunction n m) p := by
    rw [show unpertEigenfunction n m = fun z ↦
        2 * Real.sin ((n : ℝ) * Real.pi * z 1) * Real.sin ((m : ℝ) * Real.pi * z 0) from
      funext (unpertEigenfunction_def n m)]
    exact diff_sin_prod 2 _ _ Real.sin Real.sin Real.contDiff_sin Real.contDiff_sin p
  rw [partialDeriv_def, fderiv_single_eq_deriv hd_u 0,
    show (fun t : ℝ ↦ unpertEigenfunction n m (p + t • EuclideanSpace.single 0 1)) =
      fun t ↦ (2 * Real.sin ((n : ℝ) * Real.pi * p 1)) *
        Real.sin ((m : ℝ) * Real.pi * (p 0 + t)) from funext fun t ↦ by
      rw [unpertEigenfunction_def, (line_zero_coord p t).1, (line_zero_coord p t).2]]
  have hline : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * (p 0 + t)) ((m : ℝ) * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul ((m : ℝ) * Real.pi)
  have hmul := ((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * (p 0 + 0))).comp 0 hline).const_mul
    (2 * Real.sin ((n : ℝ) * Real.pi * p 1))
  rw [show deriv (fun t : ℝ ↦ (2 * Real.sin ((n : ℝ) * Real.pi * p 1)) *
      Real.sin ((m : ℝ) * Real.pi * (p 0 + t))) 0 = _ from hmul.deriv]
  simp only [add_zero]; ring

private lemma partialDeriv_one_unpertEigenfunction (n m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 (unpertEigenfunction n m) p =
      2 * ((n : ℝ) * Real.pi) * Real.cos ((n : ℝ) * Real.pi * p 1) *
        Real.sin ((m : ℝ) * Real.pi * p 0) := by
  have hd_u : DifferentiableAt ℝ (unpertEigenfunction n m) p := by
    rw [show unpertEigenfunction n m = fun z ↦
        2 * Real.sin ((n : ℝ) * Real.pi * z 1) * Real.sin ((m : ℝ) * Real.pi * z 0) from
      funext (unpertEigenfunction_def n m)]
    exact diff_sin_prod 2 _ _ Real.sin Real.sin Real.contDiff_sin Real.contDiff_sin p
  rw [partialDeriv_def, fderiv_single_eq_deriv hd_u 1,
    show (fun t : ℝ ↦ unpertEigenfunction n m (p + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (2 * Real.sin ((m : ℝ) * Real.pi * p 0)) *
        Real.sin ((n : ℝ) * Real.pi * (p 1 + t)) from funext fun t ↦ by
      rw [unpertEigenfunction_def, (line_one_coord p t).1, (line_one_coord p t).2]; ring]
  have hline : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * (p 1 + t)) ((n : ℝ) * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul ((n : ℝ) * Real.pi)
  have hmul := ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * (p 1 + 0))).comp 0 hline).const_mul
    (2 * Real.sin ((m : ℝ) * Real.pi * p 0))
  rw [show deriv (fun t : ℝ ↦ (2 * Real.sin ((m : ℝ) * Real.pi * p 0)) *
      Real.sin ((n : ℝ) * Real.pi * (p 1 + t))) 0 = _ from hmul.deriv]
  simp only [add_zero]; ring

/-- Second `u`-derivative of `unpertEigenfunction n m`. -/
theorem secondPartialDeriv_zero_zero_unpertEigenfunction (n m : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    secondPartialDeriv 0 0 (unpertEigenfunction n m) p =
      -((m : ℝ) * Real.pi) ^ 2 * unpertEigenfunction n m p := by
  have hpd : DifferentiableAt ℝ (fun z ↦ partialDeriv 0 (unpertEigenfunction n m) z) p := by
    rw [show (fun z ↦ partialDeriv 0 (unpertEigenfunction n m) z) = fun z ↦
        2 * ((m : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z 1) *
          Real.cos ((m : ℝ) * Real.pi * z 0) from
      funext (partialDeriv_zero_unpertEigenfunction n m)]
    exact diff_sin_prod (2 * ((m : ℝ) * Real.pi)) _ _ Real.sin Real.cos
      Real.contDiff_sin Real.contDiff_cos p
  rw [secondPartialDeriv_def, fderiv_single_eq_deriv hpd 0,
    show (fun t : ℝ ↦ partialDeriv 0 (unpertEigenfunction n m)
      (p + t • EuclideanSpace.single 0 1)) =
      fun t ↦ (2 * ((m : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * p 1)) *
        Real.cos ((m : ℝ) * Real.pi * (p 0 + t)) from funext fun t ↦ by
      rw [partialDeriv_zero_unpertEigenfunction, (line_zero_coord p t).1,
        (line_zero_coord p t).2]]
  have hline : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * (p 0 + t)) ((m : ℝ) * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul ((m : ℝ) * Real.pi)
  have hmul := ((Real.hasDerivAt_cos ((m : ℝ) * Real.pi * (p 0 + 0))).comp 0 hline).const_mul
    (2 * ((m : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * p 1))
  rw [show deriv (fun t : ℝ ↦ (2 * ((m : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * p 1)) *
      Real.cos ((m : ℝ) * Real.pi * (p 0 + t))) 0 = _ from hmul.deriv, unpertEigenfunction_def]
  simp only [add_zero]; ring

/-- Second `v`-derivative of `unpertEigenfunction n m`. -/
theorem secondPartialDeriv_one_one_unpertEigenfunction (n m : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    secondPartialDeriv 1 1 (unpertEigenfunction n m) p =
      -((n : ℝ) * Real.pi) ^ 2 * unpertEigenfunction n m p := by
  have hpd : DifferentiableAt ℝ (fun z ↦ partialDeriv 1 (unpertEigenfunction n m) z) p := by
    rw [show (fun z ↦ partialDeriv 1 (unpertEigenfunction n m) z) = fun z ↦
        2 * ((n : ℝ) * Real.pi) * Real.cos ((n : ℝ) * Real.pi * z 1) *
          Real.sin ((m : ℝ) * Real.pi * z 0) from
      funext (partialDeriv_one_unpertEigenfunction n m)]
    exact diff_sin_prod (2 * ((n : ℝ) * Real.pi)) _ _ Real.cos Real.sin
      Real.contDiff_cos Real.contDiff_sin p
  rw [secondPartialDeriv_def, fderiv_single_eq_deriv hpd 1,
    show (fun t : ℝ ↦ partialDeriv 1 (unpertEigenfunction n m)
      (p + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (2 * ((n : ℝ) * Real.pi) * Real.sin ((m : ℝ) * Real.pi * p 0)) *
        Real.cos ((n : ℝ) * Real.pi * (p 1 + t)) from funext fun t ↦ by
      rw [partialDeriv_one_unpertEigenfunction, (line_one_coord p t).1, (line_one_coord p t).2]
      ring]
  have hline : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * (p 1 + t)) ((n : ℝ) * Real.pi) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul ((n : ℝ) * Real.pi)
  have hmul := ((Real.hasDerivAt_cos ((n : ℝ) * Real.pi * (p 1 + 0))).comp 0 hline).const_mul
    (2 * ((n : ℝ) * Real.pi) * Real.sin ((m : ℝ) * Real.pi * p 0))
  rw [show deriv (fun t : ℝ ↦ (2 * ((n : ℝ) * Real.pi) * Real.sin ((m : ℝ) * Real.pi * p 0)) *
      Real.cos ((n : ℝ) * Real.pi * (p 1 + t))) 0 = _ from hmul.deriv, unpertEigenfunction_def]
  simp only [add_zero]; ring

/-- Eigenvalue equation (Eq. 2.13–2.15) for `unpertLaplacianExpr` on `unpertEigenfunction`. -/
theorem unpertLaplacianExpr_unpertEigenfunction (a L : ℝ) (n m : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    -unpertLaplacianExpr a L (unpertEigenfunction n m) p =
      unpertEigenvalue a L n m * unpertEigenfunction n m p := by
  rw [unpertLaplacianExpr_def, secondPartialDeriv_zero_zero_unpertEigenfunction,
    secondPartialDeriv_one_one_unpertEigenfunction, unpertEigenvalue_def]; ring

/-- First-order Rayleigh–Schrödinger eigenvalue shift formula (Eq. 2.16–2.17). -/
theorem firstOrderShift_eq {a L : ℝ} {h : ℝ → ℝ}
    (hint : IntervalIntegrable (pertPotential a L h) volume 0 1) (n m : ℕ) :
    firstOrderShift a L h n m =
      -((n : ℝ) * Real.pi) ^ 2 * (∫ u in (0 : ℝ)..1, pertPotential a L h u) +
        ((n : ℝ) * Real.pi) ^ 2 *
          (∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * pertPotential a L h u) := by
  rw [firstOrderShift_def]
  have hinner (u : ℝ) : (fun v : ℝ ↦
      unpertEigenfunction n m !₂[u, v] * pertPotential a L h u *
        secondPartialDeriv 1 1 (unpertEigenfunction n m) !₂[u, v]) =
      fun v ↦ (-((n : ℝ) * Real.pi) ^ 2 * pertPotential a L h u *
        (4 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2)) *
          (Real.sin ((n : ℝ) * Real.pi * v) * Real.sin ((n : ℝ) * Real.pi * v)) := by
    ext v; rw [secondPartialDeriv_one_one_unpertEigenfunction, unpertEigenfunction_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [integral_sin_mul_sin_unit hn1 hn1, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have htrig (u : ℝ) : (-((n : ℝ) * Real.pi) ^ 2 * pertPotential a L h u *
        (4 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2)) * (1 / 2) =
        -((n : ℝ) * Real.pi) ^ 2 * pertPotential a L h u +
          ((n : ℝ) * Real.pi) ^ 2 * (Real.cos (2 * (m : ℝ) * Real.pi * u) *
            pertPotential a L h u) := by
      have h2sin : 2 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2 =
          1 - Real.cos (2 * (m : ℝ) * Real.pi * u) := by
        rw [show 2 * (m : ℝ) * Real.pi * u = 2 * ((m : ℝ) * Real.pi * u) by ring,
          Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi * u)]
      rw [show (-((n : ℝ) * Real.pi) ^ 2 * pertPotential a L h u *
          (4 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2)) * (1 / 2) =
          -((n : ℝ) * Real.pi) ^ 2 * pertPotential a L h u *
            (2 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2) by ring, h2sin]
      ring
    simp_rw [htrig]
    have hmul_int : IntervalIntegrable
        (fun u ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) * pertPotential a L h u) volume 0 1 :=
      hint.continuousOn_mul (by fun_prop)
    rw [intervalIntegral.integral_add (hint.const_mul _) (hmul_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Total first-order perturbed eigenvalue `λ_{n,m}` (Eq. 2.17). -/
theorem pertEigenvalue_eq {a L : ℝ} {h : ℝ → ℝ}
    (hint : IntervalIntegrable (pertPotential a L h) volume 0 1) (n m : ℕ) :
    pertEigenvalue a L h n m =
      ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * (∫ u in (0 : ℝ)..1, pertPotential a L h u) +
        ((n : ℝ) * Real.pi) ^ 2 *
          (∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * pertPotential a L h u) := by
  rw [pertEigenvalue_def, unpertEigenvalue_def, firstOrderShift_eq hint]; ring

/-- Counterexample to `main.tex:334`: for `a = 1`, `L = 1`, and `h(x) = (1/10) cos(2π x)`, `h` is
smooth and `L`-periodic with `|h(x)| < a` everywhere, yet the `m = 1` Fourier cosine integral in
`pertEigenvalue` equals `1 / 10 ≠ 0`. -/
theorem periodic_cosine_fourier_counterexample :
    let a : ℝ := 1
    let L : ℝ := 1
    let h := periodicRoughness (1 / 10) (2 * Real.pi) 0
    Function.Periodic h L ∧ ContDiff ℝ ∞ h ∧ (∀ x, |h x| < a) ∧ (∀ x, 0 < a + h x) ∧
      (∫ u in (0 : ℝ)..1, Real.cos (2 * (1 : ℕ) * Real.pi * u) * pertPotential a L h u = 1 / 10) ∧
      (∫ u in (0 : ℝ)..1, Real.cos (2 * (1 : ℕ) * Real.pi * u) * pertPotential a L h u ≠ 0) := by
  intro a L h
  have hper : Function.Periodic h L := fun x ↦ by
    simp only [h, periodicRoughness_apply, L, add_zero]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hsmooth : ContDiff ℝ ∞ h := by
    rw [show h = fun x ↦ (1 / 10 : ℝ) * Real.cos (2 * Real.pi * x + 0) from
      funext (periodicRoughness_apply _ _ _)]
    exact contDiff_const.mul (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hbd : ∀ x, |h x| < a := fun x ↦ by
    simp only [h, periodicRoughness_apply, a, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [Real.abs_cos_le_one (2 * Real.pi * x + 0)]
  have hpos : ∀ x, 0 < a + h x := fun x ↦ by linarith [(abs_lt.1 (hbd x)).1]
  have hint_val : ∫ u in (0 : ℝ)..1,
      Real.cos (2 * (1 : ℕ) * Real.pi * u) * pertPotential a L h u = 1 / 10 := by
    have heq_int : (fun u ↦ Real.cos (2 * (1 : ℕ) * Real.pi * u) * pertPotential a L h u) =
        fun u ↦ (1 / 10 : ℝ) + (1 / 10 : ℝ) * Real.cos ((4 : ℤ) * Real.pi * u) -
          (3 / 400 : ℝ) * Real.cos ((6 : ℤ) * Real.pi * u) -
          (9 / 400 : ℝ) * Real.cos ((2 : ℤ) * Real.pi * u) := by
      ext u
      rw [pertPotential_def, rescaledRoughness_apply]
      dsimp only [h]; rw [periodicRoughness_apply]
      simp only [a, L, Nat.cast_one, mul_one, add_zero, one_div, one_pow, div_one]
      have hc2 : Real.cos (2 * Real.pi * u) ^ 2 = (1 + Real.cos (4 * Real.pi * u)) / 2 := by
        rw [show 4 * Real.pi * u = 2 * (2 * Real.pi * u) by ring, Real.cos_two_mul]; ring
      have hc3 : Real.cos (2 * Real.pi * u) ^ 3 =
          (3 * Real.cos (2 * Real.pi * u) + Real.cos (6 * Real.pi * u)) / 4 := by
        rw [show 6 * Real.pi * u = 3 * (2 * Real.pi * u) by ring, Real.cos_three_mul]; ring
      calc Real.cos (2 * Real.pi * u) *
            (1 * (2 * (10⁻¹ * Real.cos (2 * Real.pi * u)) -
              3 * (10⁻¹ * Real.cos (2 * Real.pi * u)) ^ 2))
          = (1 / 5 : ℝ) * Real.cos (2 * Real.pi * u) ^ 2 -
              (3 / 100 : ℝ) * Real.cos (2 * Real.pi * u) ^ 3 := by ring
        _ = (1 / 5 : ℝ) * ((1 + Real.cos (4 * Real.pi * u)) / 2) -
              (3 / 100 : ℝ) *
                ((3 * Real.cos (2 * Real.pi * u) + Real.cos (6 * Real.pi * u)) / 4) := by
            rw [hc2, hc3]
        _ = _ := by push_cast; ring
    have ic {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
      hf.intervalIntegrable 0 1
    rw [heq_int, intervalIntegral.integral_sub ((ic (by fun_prop)).add (ic (by fun_prop)) |>.sub
        (ic (by fun_prop))) (ic (by fun_prop)),
      intervalIntegral.integral_sub ((ic (by fun_prop)).add (ic (by fun_prop)))
        (ic (by fun_prop)),
      intervalIntegral.integral_add (ic (by fun_prop)) (ic (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_int_mul_pi (by decide : (4 : ℤ) ≠ 0),
      integral_cos_int_mul_pi (by decide : (6 : ℤ) ≠ 0),
      integral_cos_int_mul_pi (by decide : (2 : ℤ) ≠ 0)]
    simp
  exact ⟨hper, hsmooth, hbd, hpos, hint_val, by rw [hint_val]; norm_num⟩

/-- Negation of the universal periodicity-implies-vanishing claim at `main.tex:334`. -/
theorem not_forall_periodic_cosine_fourier_zero :
    ¬ ∀ (a L : ℝ), 0 < a → 0 < L → ∀ h : ℝ → ℝ,
      Function.Periodic h L → ContDiff ℝ ∞ h → (∀ x, |h x| < a) →
      ∀ m : ℕ, 1 ≤ m →
        ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * pertPotential a L h u = 0 := by
  intro hall
  obtain ⟨hper, hsmooth, hbd, _, _, hne⟩ := periodic_cosine_fourier_counterexample
  exact hne (hall 1 1 one_pos one_pos _ hper hsmooth hbd 1 le_rfl)

/-- Sharp form of `pertEigenvalue` in terms of `roughParamR1` and `roughParamR2` (Eq. 3.1/3.3),
valid under exact orthogonality of `pertPotential a L h` to `cos(2 m π ·)` for `m ≥ 1`. -/
theorem pertEigenvalue_eq_roughParams_of_cosine_orth {a L : ℝ} {h : ℝ → ℝ}
    (hint : IntervalIntegrable (pertPotential a L h) volume 0 1)
    (horth : ∀ m : ℕ, 1 ≤ m →
      ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * pertPotential a L h u = 0)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    pertEigenvalue a L h n m =
      roughParamR1 a L h * (n : ℝ) ^ 2 + roughParamR2 L * (m : ℝ) ^ 2 := by
  rw [pertEigenvalue_eq hint, horth m hm, roughParamR1_def, roughParamR2_def]; ring

/-- Asymptotic justification of the `cos(2 m π u)` elimination for the periodic cosine border
`h(x) = ε cos(α x + θ)`: for fixed `m ≥ 1` and `α ≠ 0`, the Fourier integral tends to `0` as
`L → ∞`. -/
theorem tendsto_cosine_fourier_periodicRoughness {a ε α θ : ℝ} (_ha : a ≠ 0) (hα : α ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun L : ℝ ↦
      ∫ u in (0 : ℝ)..1,
        Real.cos (2 * (m : ℝ) * Real.pi * u) *
          pertPotential a L (periodicRoughness ε α θ) u) atTop (𝓝 0) := by
  have hm0 : (2 * (m : ℤ) : ℤ) ≠ 0 := by omega
  let C : ℝ := (|ε| / |a| ^ 3 + 3 * ε ^ 2 / (4 * |a| ^ 4)) * 8
  have hfreq : ∀ᶠ L : ℝ in atTop,
      |∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) *
        pertPotential a L (periodicRoughness ε α θ) u| ≤ C / (|α| * L) := by
    filter_upwards [eventually_ge_atTop ((4 * (m : ℝ) * Real.pi + 1) / |α|),
      eventually_gt_atTop (0 : ℝ)] with L hL hLpos
    have hαL : 4 * (m : ℝ) * Real.pi ≤ |α * L| := by
      have h1 := (div_le_iff₀ (abs_pos.2 hα)).1 hL
      rw [abs_mul, abs_of_pos hLpos]; linarith
    have hpos_half : 0 < |α * L| / 2 := by rw [abs_mul, abs_of_pos hLpos]; positivity
    have hsub_lb (k : ℝ) (hk : 1 ≤ k) : |α * L| / 2 ≤ |k * α * L - 2 * (m : ℝ) * Real.pi| := by
      have htri := abs_sub_abs_le_abs_sub (k * α * L) (2 * (m : ℝ) * Real.pi)
      rw [show |k * α * L| = k * |α * L| by rw [mul_assoc, abs_mul, abs_of_pos (by linarith)],
        abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) * Real.pi)] at htri
      linarith [le_mul_of_one_le_left (abs_nonneg (α * L)) hk]
    have hadd_lb (k : ℝ) (hk : 1 ≤ k) : |α * L| / 2 ≤ |k * α * L + 2 * (m : ℝ) * Real.pi| := by
      have htri := abs_sub_abs_le_abs_sub (k * α * L) (-(2 * (m : ℝ) * Real.pi))
      rw [show |k * α * L| = k * |α * L| by rw [mul_assoc, abs_mul, abs_of_pos (by linarith)],
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) * Real.pi),
        sub_neg_eq_add] at htri
      linarith [le_mul_of_one_le_left (abs_nonneg (α * L)) hk]
    have hdecomp : (fun u : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) *
          pertPotential a L (periodicRoughness ε α θ) u) =
        fun u ↦ (ε / a ^ 3) * (Real.cos ((α * L - 2 * (m : ℝ) * Real.pi) * u + θ) +
            Real.cos ((α * L + 2 * (m : ℝ) * Real.pi) * u + θ)) -
          (3 * ε ^ 2 / (2 * a ^ 4)) * Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi * u) -
          (3 * ε ^ 2 / (4 * a ^ 4)) *
            (Real.cos ((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ) +
              Real.cos ((2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) := by
      ext u; rw [pertPotential_def, rescaledRoughness_apply, periodicRoughness_apply]
      have hsq : Real.cos (α * (u * L) + θ) ^ 2 = (1 + Real.cos (2 * (α * (u * L) + θ))) / 2 := by
        rw [Real.cos_two_mul]; ring
      have hc1 : Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (α * (u * L) + θ) =
          (Real.cos ((α * L - 2 * (m : ℝ) * Real.pi) * u + θ) +
            Real.cos ((α * L + 2 * (m : ℝ) * Real.pi) * u + θ)) / 2 := by
        rw [cos_mul_cos_eq, show 2 * (m : ℝ) * Real.pi * u - (α * (u * L) + θ) =
            -((α * L - 2 * (m : ℝ) * Real.pi) * u + θ) by ring, Real.cos_neg,
          show 2 * (m : ℝ) * Real.pi * u + (α * (u * L) + θ) =
            (α * L + 2 * (m : ℝ) * Real.pi) * u + θ by ring]
      have hc2 : Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (α * (u * L) + θ)) =
          (Real.cos ((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ) +
            Real.cos ((2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) / 2 := by
        rw [cos_mul_cos_eq, show 2 * (m : ℝ) * Real.pi * u - 2 * (α * (u * L) + θ) =
            -((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ) by ring, Real.cos_neg,
          show 2 * (m : ℝ) * Real.pi * u + 2 * (α * (u * L) + θ) =
            (2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ by ring]
      calc Real.cos (2 * (m : ℝ) * Real.pi * u) *
            ((1 / a ^ 2) * (2 * (ε * Real.cos (α * (u * L) + θ)) / a -
              3 * (ε * Real.cos (α * (u * L) + θ) / a) ^ 2))
          = (2 * ε / a ^ 3) *
              (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (α * (u * L) + θ)) -
              (3 * ε ^ 2 / (a ^ 4)) *
                (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (α * (u * L) + θ) ^ 2) := by ring
        _ = (2 * ε / a ^ 3) *
              (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (α * (u * L) + θ)) -
              (3 * ε ^ 2 / (2 * a ^ 4)) * Real.cos (2 * (m : ℝ) * Real.pi * u) -
              (3 * ε ^ 2 / (2 * a ^ 4)) * (Real.cos (2 * (m : ℝ) * Real.pi * u) *
                Real.cos (2 * (α * (u * L) + θ))) := by rw [hsq]; ring
        _ = _ := by rw [hc1, hc2]; push_cast; ring
    have hint_eq :
        ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) *
          pertPotential a L (periodicRoughness ε α θ) u =
          (ε / a ^ 3) *
            ((∫ u in (0 : ℝ)..1, Real.cos ((α * L - 2 * (m : ℝ) * Real.pi) * u + θ)) +
              ∫ u in (0 : ℝ)..1, Real.cos ((α * L + 2 * (m : ℝ) * Real.pi) * u + θ)) -
          (3 * ε ^ 2 / (4 * a ^ 4)) *
            ((∫ u in (0 : ℝ)..1, Real.cos ((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) +
              ∫ u in (0 : ℝ)..1,
                Real.cos ((2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) := by
      have ic {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
        hf.intervalIntegrable 0 1
      rw [hdecomp, intervalIntegral.integral_sub ((ic (by fun_prop)).sub (ic (by fun_prop)))
          (ic (by fun_prop)),
        intervalIntegral.integral_sub (ic (by fun_prop)) (ic (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_int_mul_pi hm0, mul_zero, sub_zero,
        intervalIntegral.integral_add (ic (by fun_prop)) (ic (by fun_prop)),
        intervalIntegral.integral_add (ic (by fun_prop)) (ic (by fun_prop))]
    have hcos_bd (w φ : ℝ) (hw : |α * L| / 2 ≤ |w|) :
        |∫ u in (0 : ℝ)..1, Real.cos (w * u + φ)| ≤ 4 / (|α| * L) := by
      rw [integral_cos_mul_add w φ (abs_pos.1 (lt_of_lt_of_le hpos_half hw)), abs_div]
      calc |Real.sin (w + φ) - Real.sin φ| / |w|
          ≤ 2 / (|α * L| / 2) := div_le_div₀ (by positivity)
            ((abs_sub _ _).trans
              (by linarith [Real.abs_sin_le_one (w + φ), Real.abs_sin_le_one φ]))
            hpos_half hw
        _ = 4 / (|α| * L) := by rw [abs_mul, abs_of_pos hLpos]; ring
    have hb1a := hcos_bd (α * L - 2 * (m : ℝ) * Real.pi) θ (by simpa using hsub_lb 1 le_rfl)
    have hb1b := hcos_bd (α * L + 2 * (m : ℝ) * Real.pi) θ (by simpa using hadd_lb 1 le_rfl)
    have hb3a := hcos_bd (2 * α * L - 2 * (m : ℝ) * Real.pi) (2 * θ) (hsub_lb 2 (by norm_num))
    have hb3b := hcos_bd (2 * α * L + 2 * (m : ℝ) * Real.pi) (2 * θ) (hadd_lb 2 (by norm_num))
    rw [hint_eq]
    refine (abs_sub _ _).trans ?_
    have hsum1 : |(∫ u in (0 : ℝ)..1, Real.cos ((α * L - 2 * (m : ℝ) * Real.pi) * u + θ)) +
        ∫ u in (0 : ℝ)..1, Real.cos ((α * L + 2 * (m : ℝ) * Real.pi) * u + θ)| ≤
        8 / (|α| * L) :=
      (abs_add_le _ _).trans ((add_le_add hb1a hb1b).trans (le_of_eq (by ring)))
    have hsum3 :
        |(∫ u in (0 : ℝ)..1, Real.cos ((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) +
          ∫ u in (0 : ℝ)..1, Real.cos ((2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ)| ≤
        8 / (|α| * L) :=
      (abs_add_le _ _).trans ((add_le_add hb3a hb3b).trans (le_of_eq (by ring)))
    have h1 : |(ε / a ^ 3) *
        ((∫ u in (0 : ℝ)..1, Real.cos ((α * L - 2 * (m : ℝ) * Real.pi) * u + θ)) +
          ∫ u in (0 : ℝ)..1, Real.cos ((α * L + 2 * (m : ℝ) * Real.pi) * u + θ))| ≤
        (|ε| / |a| ^ 3) * (8 / (|α| * L)) := by
      rw [abs_mul, abs_div, abs_pow]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    have h3 : |(3 * ε ^ 2 / (4 * a ^ 4)) *
        ((∫ u in (0 : ℝ)..1, Real.cos ((2 * α * L - 2 * (m : ℝ) * Real.pi) * u + 2 * θ)) +
          ∫ u in (0 : ℝ)..1, Real.cos ((2 * α * L + 2 * (m : ℝ) * Real.pi) * u + 2 * θ))| ≤
        (3 * ε ^ 2 / (4 * |a| ^ 4)) * (8 / (|α| * L)) := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hsum3 (by positivity)
    linarith [show C / (|α| * L) =
      (|ε| / |a| ^ 3) * (8 / (|α| * L)) + (3 * ε ^ 2 / (4 * |a| ^ 4)) * (8 / (|α| * L)) by
      dsimp only [C]; ring]
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hfreq)
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (abs_pos.2 hα)))

end EigenfunctionsAndShift

end Papers.arxiv_2312_01997
