module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.Curvature

import Papers.arxiv_2308_13308.AdaptedCalculus
import Papers.arxiv_2308_13308.DConnection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Ricci Curvature d-Tensors, Curvature Scalars, and Conformal Decompositions

Formalizes the horizontal, vertical, and base Ricci curvature tensors (`R_{νρ}`, `S_{bc}`,
`K_{νρ}`), the corresponding curvature scalars (`R`, `S`, `K`, `ℛ`), symmetry of the base and
vertical Ricci tensors (and horizontal Ricci symmetry for integrable nonlinear connections), the
repaired general-`n` conformal decomposition theorems, and the paper's stated contraction formulas
from Section 2 (Eqs. (241)--(284)) of *Anisotropic Conformal Dark Gravity on the
Lorentz Tangent Bundle Spacetime* (`arXiv:2308.13308v1`).

## Main declarations

* Contracted Ricci tensors and scalars: `baseRicci`, `horizRicci`, `vertRicci`, `baseScalarK`,
  `horizScalarR`, `vertScalarS`, `bundleScalarR`.
* Symmetry: `baseRicci_symm`, `vertRicci_symm`, `horizRicci_sub_swap`,
  `horizRicci_symm_of_integrable`.
* Conformal decomposition operators and repaired decompositions: `horizCovDerivF`,
  `horizLaplacianF`, `horizGradSqF`, `vertLaplacianF`, `vertGradSqF`, `repairedRicciL`,
  `repairedRicciM`, `repairedRicciL_eq_symmCore`, `horizRicci_eq_decomp`, `vertRicci_eq_decomp`,
  `horizScalarR_eq_decomp`, `vertScalarS_eq_decomp`, `bundleScalarR_eq_decomp`.
* Constant-factor and Riemannian-limit reductions: `horizRicci_const_factor`,
  `horizRicci_riemannianLimit`, `vertRicci_base_factor`, `vertRicci_const_factor`,
  `horizScalarR_const_factor`, `vertScalarS_base_factor`, `vertScalarS_const_factor`,
  `bundleScalarR_const_factor`.
* Paper's stated formulas (for errata comparison): `paperRicciL`, `paperRicciM`,
  `paperVertRicci`, `paperScalarL`, `paperScalarM`, `paperVertScalarSTilde`, `paperVertScalarS`.

## Source correspondence

* `apssamp.tex` (Sec. 2, Eqs. (241)--(284)): Ricci contractions `(R_{νρ}, K_{νρ}, S_{bc})`
  and curvature scalars `(R, K, S, ℛ)`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2308_13308/ErrataCounterexamples.lean`
for the discrepancies in Eqs. (245), (249), (257), (269)--(271), (279), and (283).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology FinslerGeometry
open scoped ContDiff

/-! ### 1. Contracted Ricci Tensors and Curvature Scalars (Eqs. (241)--(280)) -/

section RicciDefs

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  (x : EuclideanSpace ℝ (Fin n))

/-- Base Riemannian Ricci tensor `K_{νρ} = ∑ μ, K_ν^μ_{ρμ}` (Eq. (253)). -/
@[nolint defsWithUnderscore]
def baseRicci (nu rho : Fin n) : ℝ :=
  ∑ mu : Fin n, baseRiemannK γ x nu mu rho mu

/-- Definitional formula for `baseRicci`. -/
theorem baseRicci_def (nu rho : Fin n) :
    baseRicci γ x nu rho = ∑ mu : Fin n, baseRiemannK γ x nu mu rho mu := by rfl

/-- Horizontal Ricci curvature d-tensor `R_{νρ} = ∑ μ, R_ν^μ_{ρμ}` (Eq. (241)). -/
@[nolint defsWithUnderscore]
def horizRicci (nu rho : Fin n) : ℝ :=
  ∑ mu : Fin n, horizCurvR γ N f p nu mu rho mu

/-- Definitional formula for `horizRicci`. -/
theorem horizRicci_def (nu rho : Fin n) :
    horizRicci γ N f p nu rho = ∑ mu : Fin n, horizCurvR γ N f p nu mu rho mu := by rfl

/-- Vertical Ricci curvature d-tensor `S_{bc} = ∑ a, S_b^a_{ca}` (Eq. (257) contraction). -/
@[nolint defsWithUnderscore]
def vertRicci (b c : Fin n) : ℝ :=
  ∑ a : Fin n, vertCurvS γ f p b a c a

/-- Definitional formula for `vertRicci`. -/
theorem vertRicci_def (b c : Fin n) :
    vertRicci γ f p b c = ∑ a : Fin n, vertCurvS γ f p b a c a := by rfl

/-- Base Riemannian scalar curvature `K = ∑ ν, ∑ ρ, γ^{νρ} K_{νρ}` (Eq. (275)). -/
@[nolint defsWithUnderscore]
def baseScalarK : ℝ :=
  ∑ nu : Fin n, ∑ rho : Fin n, metricInv γ x nu rho * baseRicci γ x nu rho

/-- Definitional formula for `baseScalarK`. -/
theorem baseScalarK_def :
    baseScalarK γ x =
      ∑ nu : Fin n, ∑ rho : Fin n, metricInv γ x nu rho * baseRicci γ x nu rho := by rfl

/-- Horizontal scalar curvature `R = ∑ ν, ∑ ρ, g^{νρ} R_{νρ}` (Eq. (265)). -/
@[nolint defsWithUnderscore]
def horizScalarR : ℝ :=
  ∑ nu : Fin n, ∑ rho : Fin n, conformalMetricInv γ f p nu rho * horizRicci γ N f p nu rho

/-- Definitional formula for `horizScalarR`. -/
theorem horizScalarR_def :
    horizScalarR γ N f p =
      ∑ nu : Fin n, ∑ rho : Fin n,
        conformalMetricInv γ f p nu rho * horizRicci γ N f p nu rho := by rfl

/-- Vertical scalar curvature `S = ∑ b, ∑ c, g^{bc} S_{bc}` (Eq. (279)). -/
@[nolint defsWithUnderscore]
def vertScalarS : ℝ :=
  ∑ b : Fin n, ∑ c : Fin n, conformalMetricInv γ f p b c * vertRicci γ f p b c

/-- Definitional formula for `vertScalarS`. -/
theorem vertScalarS_def :
    vertScalarS γ f p =
      ∑ b : Fin n, ∑ c : Fin n, conformalMetricInv γ f p b c * vertRicci γ f p b c := by rfl

/-- Total bundle scalar curvature `ℛ = R + S` (Eq. (261)). -/
@[nolint defsWithUnderscore]
def bundleScalarR : ℝ :=
  horizScalarR γ N f p + vertScalarS γ f p

/-- Definitional formula for `bundleScalarR`. -/
theorem bundleScalarR_def :
    bundleScalarR γ N f p = horizScalarR γ N f p + vertScalarS γ f p := by rfl

end RicciDefs

/-! ### 2. Repaired Conformal Differential Operators and Decomposition Definitions -/

section DecompDefs

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Base-covariant adapted horizontal Hessian `∇_ρ (δ_ν f)` of `f`. -/
@[nolint defsWithUnderscore]
def horizCovDerivF (rho nu : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ adaptedDeriv N f nu q) rho p -
    ∑ kap : Fin n, baseChristoffel γ p.1 kap nu rho * adaptedDeriv N f kap p

/-- Definitional formula for `horizCovDerivF`. -/
theorem horizCovDerivF_def (rho nu : Fin n) :
    horizCovDerivF γ N f p rho nu =
      adaptedDeriv N (fun q ↦ adaptedDeriv N f nu q) rho p -
        ∑ kap : Fin n, baseChristoffel γ p.1 kap nu rho * adaptedDeriv N f kap p := by rfl

/-- Adapted horizontal Laplacian `Δ_H f = ∑ a, ∑ b, γ^{ab} ∇_a (δ_b f)`. -/
@[nolint defsWithUnderscore]
def horizLaplacianF : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * horizCovDerivF γ N f p a b

/-- Definitional formula for `horizLaplacianF`. -/
theorem horizLaplacianF_def :
    horizLaplacianF γ N f p =
      ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * horizCovDerivF γ N f p a b := by rfl

/-- Adapted horizontal squared gradient `|∇_H f|² = ∑ a, ∑ b, γ^{ab} (δ_a f) (δ_b f)`. -/
@[nolint defsWithUnderscore]
def horizGradSqF : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * adaptedDeriv N f a p * adaptedDeriv N f b p

/-- Definitional formula for `horizGradSqF`. -/
theorem horizGradSqF_def :
    horizGradSqF γ N f p =
      ∑ a : Fin n, ∑ b : Fin n,
        metricInv γ p.1 a b * adaptedDeriv N f a p * adaptedDeriv N f b p := by rfl

/-- Vertical coordinate Laplacian `Δ_V f = ∑ a, ∑ b, γ^{ab} ∂̄_a (∂̄_b f)`. -/
@[nolint defsWithUnderscore]
def vertLaplacianF : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * vertPartial (vertPartial f b) a p

/-- Definitional formula for `vertLaplacianF`. -/
theorem vertLaplacianF_def :
    vertLaplacianF γ f p =
      ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * vertPartial (vertPartial f b) a p := by rfl

/-- Vertical squared gradient `|∇_V f|² = ∑ a, ∑ b, γ^{ab} (∂̄_a f) (∂̄_b f)`. -/
@[nolint defsWithUnderscore]
def vertGradSqF : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * vertPartial f a p * vertPartial f b p

/-- Definitional formula for `vertGradSqF`. -/
theorem vertGradSqF_def :
    vertGradSqF γ f p =
      ∑ a : Fin n, ∑ b : Fin n, metricInv γ p.1 a b * vertPartial f a p * vertPartial f b p := by
  rfl

/-- Repaired linear horizontal Ricci correction `𝓛_{νρ}` obtained by contracting
`curvDecompL γ N f p nu mu rho mu` over `μ`. -/
@[nolint defsWithUnderscore]
def repairedRicciL (nu rho : Fin n) : ℝ :=
  -((n : ℝ) - 1) * horizCovDerivF γ N f p rho nu + horizCovDerivF γ N f p nu rho -
    metricMatrix γ p.1 nu rho * horizLaplacianF γ N f p +
    ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p

/-- Definitional formula for `repairedRicciL`. -/
theorem repairedRicciL_def (nu rho : Fin n) :
    repairedRicciL γ N f p nu rho =
      -((n : ℝ) - 1) * horizCovDerivF γ N f p rho nu + horizCovDerivF γ N f p nu rho -
        metricMatrix γ p.1 nu rho * horizLaplacianF γ N f p +
        ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p := by rfl

/-- Repaired quadratic horizontal Ricci correction `M_{νρ}` obtained by contracting
`curvDecompM γ N f p nu mu rho mu` over `μ`. -/
@[nolint defsWithUnderscore]
def repairedRicciM (nu rho : Fin n) : ℝ :=
  ((n : ℝ) - 2) *
    (adaptedDeriv N f nu p * adaptedDeriv N f rho p -
      metricMatrix γ p.1 nu rho * horizGradSqF γ N f p)

/-- Definitional formula for `repairedRicciM`. -/
theorem repairedRicciM_def (nu rho : Fin n) :
    repairedRicciM γ N f p nu rho =
      ((n : ℝ) - 2) *
        (adaptedDeriv N f nu p * adaptedDeriv N f rho p -
          metricMatrix γ p.1 nu rho * horizGradSqF γ N f p) := by rfl

end DecompDefs

/-! ### 3. Base Ricci Symmetry via Jacobi's Determinant Formula -/

section BaseRicciSymm

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ProdVec (n : ℕ) := Vec n × Vec n
private abbrev MetricField (n : ℕ) := Vec n → Vec n →L[ℝ] Vec n →L[ℝ] ℝ
private abbrev NConn (n : ℕ) := ProdVec n → Fin n → Fin n → ℝ

variable {n : ℕ}

private lemma contDiffAt_metricMatrix {γ : MetricField n} {x : Vec n} {m : WithTop ℕ∞}
    (hγ : ContDiffAt ℝ m γ x) (i j : Fin n) :
    ContDiffAt ℝ m (fun z ↦ metricMatrix γ z i j) x := by
  let ev : (Vec n →L[ℝ] Vec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] ℝ) (EuclideanSpace.single i 1))
  have hfun : (fun z ↦ metricMatrix γ z i j) = ev ∘ γ := by ext z; simp [ev, metricMatrix_apply]
  rw [hfun]
  exact ev.contDiff.contDiffAt.comp x hγ

private lemma differentiableAt_baseChristoffel {γ : MetricField n} {x : Vec n}
    (hγ : ContDiffAt ℝ 2 γ x) (hnd : (γ x).toBilinForm.Nondegenerate) (lam mu nu : Fin n) :
    DifferentiableAt ℝ (fun z ↦ baseChristoffel γ z lam mu nu) x := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hfun : (fun z ↦ baseChristoffel γ z lam mu nu) =
      fun z ↦ b.repr (TauCeti.Manifold.christoffelSecondKind γ z (b mu) (b nu)) lam := by
    ext z; simp [baseChristoffel_def, b, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [hfun]
  exact (TauCeti.Manifold.hasFDerivAt_repr_christoffelSecondKind
    b hγ hnd mu nu lam).differentiableAt

private lemma contDiffAt_det_metricMatrix {γ : MetricField n} {x : Vec n}
    (hγ : ContDiffAt ℝ 2 γ x) :
    ContDiffAt ℝ 2 (fun z ↦ (metricMatrix γ z).det) x := by
  have hfun : (fun z ↦ (metricMatrix γ z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, metricMatrix γ z (σ i) i := by
    ext z; simp only [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact ContDiffAt.sum fun σ _ ↦
    contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ contDiffAt_metricMatrix hγ (σ i) i)

private lemma partialDeriv_partialDeriv_comm {g : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (rho sigma : Fin n) :
    partialDeriv (fun z ↦ partialDeriv g z rho) x sigma =
      partialDeriv (fun z ↦ partialDeriv g z sigma) x rho := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (r s : Fin n) : partialDeriv (fun z ↦ partialDeriv g z r) x s =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
    rw [partialDeriv_apply]
    let ev : (Vec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)
    have hcomp : (fun z ↦ partialDeriv g z r) = ev ∘ fderiv ℝ g := rfl
    rw [hcomp, (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl
  rw [hcalc rho sigma, hcalc sigma rho]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

private lemma differentiableAt_partialDeriv_of_contDiffAt {g : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (mu : Fin n) :
    DifferentiableAt ℝ (fun z ↦ partialDeriv g z mu) x := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun z ↦ partialDeriv g z mu) =
      fun z ↦ fderiv ℝ g z (EuclideanSpace.single mu 1) := by ext z; rfl
  rw [hfun]; exact hd.clm_apply (differentiableAt_const _)

section MatrixDetJacobi

open scoped Matrix.Norms.Operator

private lemma partialDeriv_det_metricMatrix {γ : MetricField n} {z : Vec n}
    (hγ : DifferentiableAt ℝ γ z) (hsymm : (γ z).toBilinForm.IsSymm)
    (hnd : (γ z).toBilinForm.Nondegenerate) (nu : Fin n) :
    partialDeriv (fun w ↦ (metricMatrix γ w).det) z nu =
      (metricMatrix γ z).det * ∑ mu : Fin n, ∑ lam : Fin n,
        metricInv γ z mu lam * partialDeriv (fun w ↦ metricMatrix γ w mu lam) z nu := by
  let D : Vec n →L[ℝ] Fin n → Fin n → ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      fderiv ℝ (fun w ↦ metricMatrix γ w i j) z
  have hD : HasFDerivAt (fun w i j ↦ metricMatrix γ w i j) D z := by
    refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
    have hfun : (fun w ↦ metricMatrix γ w i j) =
        fun w ↦ γ w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext w; simp [metricMatrix_apply]
    have hdij : DifferentiableAt ℝ (fun w ↦ metricMatrix γ w i j) z := by
      rw [hfun]
      exact (hγ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    exact hdij.hasFDerivAt
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hrows (M : Fin n → Fin n → ℝ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M
  have hmat_eq : metricMatrix γ = rowsToMatrix ∘ (fun w i j ↦ metricMatrix γ w i j) := by
    ext w i j; simp [hrows]
  have hMz : HasFDerivAt (metricMatrix γ) (rowsToMatrix.comp D) z := by
    rw [hmat_eq]; exact rowsToMatrix.hasFDerivAt.comp z hD
  have hdet : HasFDerivAt (fun w ↦ (metricMatrix γ w).det)
      ((fderiv ℝ Matrix.det (metricMatrix γ z)).comp (rowsToMatrix.comp D)) z :=
    (Matrix.differentiable_det (metricMatrix γ z)).hasFDerivAt.comp z hMz
  rw [partialDeriv_apply, hdet.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Matrix.fderiv_det_apply (isUnit_det_metricMatrix hnd)]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← metricInv_def]
  have hent (lam mu : Fin n) :
      rowsToMatrix (D (EuclideanSpace.single nu 1)) lam mu =
        partialDeriv (fun w ↦ metricMatrix γ w lam mu) z nu := by
    simp [hrows, D, partialDeriv_apply]
  calc ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z mu lam *
        rowsToMatrix (D (EuclideanSpace.single nu 1)) lam mu
      = ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z lam mu *
          partialDeriv (fun w ↦ metricMatrix γ w lam mu) z nu :=
        Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun lam _ ↦ by
          rw [hent lam mu, metricInv_comm hsymm mu lam]
    _ = ∑ lam : Fin n, ∑ mu : Fin n, metricInv γ z lam mu *
          partialDeriv (fun w ↦ metricMatrix γ w lam mu) z nu := Finset.sum_comm

end MatrixDetJacobi

private lemma sum_baseChristoffel_diag_eq {γ : MetricField n} {z : Vec n}
    (hγ : DifferentiableAt ℝ γ z) (hsymm : ∀ᶠ w in 𝓝 z, (γ w).toBilinForm.IsSymm)
    (hnd : (γ z).toBilinForm.Nondegenerate) (nu : Fin n) :
    ∑ mu : Fin n, baseChristoffel γ z mu mu nu =
      2⁻¹ * ((metricMatrix γ z).det⁻¹ * partialDeriv (fun w ↦ (metricMatrix γ w).det) z nu) := by
  have hs0 := hsymm.self_of_nhds
  have hdet_ne : (metricMatrix γ z).det ≠ 0 := (isUnit_det_metricMatrix hnd).ne_zero
  have hd_comm (a b c : Fin n) :
      partialDeriv (fun w ↦ metricMatrix γ w a b) z c =
        partialDeriv (fun w ↦ metricMatrix γ w b a) z c := by
    have heq : (fun w ↦ metricMatrix γ w a b) =ᶠ[𝓝 z] fun w ↦ metricMatrix γ w b a :=
      hsymm.mono fun w hw ↦ metricMatrix_comm hw a b
    simp only [partialDeriv_apply, heq.fderiv_eq]
  have hcan :
      ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z mu lam *
          partialDeriv (fun w ↦ metricMatrix γ w nu lam) z mu =
        ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z mu lam *
          partialDeriv (fun w ↦ metricMatrix γ w mu nu) z lam := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [metricInv_comm hs0 mu lam, hd_comm nu lam mu]
  calc ∑ mu : Fin n, baseChristoffel γ z mu mu nu
      = 2⁻¹ * ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z mu lam *
          (partialDeriv (fun w ↦ metricMatrix γ w nu lam) z mu +
            partialDeriv (fun w ↦ metricMatrix γ w mu lam) z nu -
            partialDeriv (fun w ↦ metricMatrix γ w mu nu) z lam) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mu _ ↦ baseChristoffel_eq hγ hs0 hnd mu mu nu
    _ = 2⁻¹ * ∑ mu : Fin n, ∑ lam : Fin n, metricInv γ z mu lam *
          partialDeriv (fun w ↦ metricMatrix γ w mu lam) z nu := by
        congr 1; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hcan]; ring
    _ = 2⁻¹ * ((metricMatrix γ z).det⁻¹ * partialDeriv (fun w ↦ (metricMatrix γ w).det) z nu) := by
        rw [partialDeriv_det_metricMatrix hγ hs0 hnd nu]; field_simp [hdet_ne]

private lemma partialDeriv_sum_baseChristoffel_diag_comm {γ : MetricField n} {x : Vec n}
    (hγ : ContDiffAt ℝ 2 γ x) (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm)
    (hnd : (γ x).toBilinForm.Nondegenerate) (nu rho : Fin n) :
    partialDeriv (fun z ↦ ∑ mu : Fin n, baseChristoffel γ z mu mu nu) x rho =
      partialDeriv (fun z ↦ ∑ mu : Fin n, baseChristoffel γ z mu mu rho) x nu := by
  let D : Vec n → ℝ := fun z ↦ (metricMatrix γ z).det
  have hD : ContDiffAt ℝ 2 D x := contDiffAt_det_metricMatrix hγ
  have hD_diff : DifferentiableAt ℝ D x := hD.differentiableAt (by norm_num)
  have hD_ne : D x ≠ 0 := (isUnit_det_metricMatrix hnd).ne_zero
  have hnd_nhds : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.Nondegenerate := by
    refine (hD_diff.continuousAt.eventually_ne hD_ne).mono fun z hz ↦ ?_
    have hz' : (metricMatrix γ z).det ≠ 0 := hz
    rw [metricMatrix_eq_toMatrix₂] at hz'
    exact (LinearMap.nondegenerate_iff_det_ne_zero
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).mpr hz'
  have h_eq (k : Fin n) :
      (fun z ↦ ∑ mu : Fin n, baseChristoffel γ z mu mu k) =ᶠ[𝓝 x]
        fun z ↦ 2⁻¹ * ((D z)⁻¹ * partialDeriv D z k) := by
    filter_upwards [hγ.eventually_differentiableAt one_le_two, hsymm.eventually_nhds,
      hnd_nhds] with z hzγ hzsymm hznd
    exact sum_baseChristoffel_diag_eq hzγ hzsymm hznd k
  have hdD_inv : DifferentiableAt ℝ (fun z ↦ (D z)⁻¹) x := hD_diff.inv hD_ne
  have hdD_inv_val (s : Fin n) :
      partialDeriv (fun z ↦ (D z)⁻¹) x s = -((D x) ^ 2)⁻¹ * partialDeriv D x s := by
    have hinv : HasFDerivAt (fun z ↦ (D z)⁻¹)
        (-((D x) ^ 2)⁻¹ • fderiv ℝ D x) x :=
      (hasDerivAt_inv hD_ne).comp_hasFDerivAt x hD_diff.hasFDerivAt
    rw [partialDeriv_apply, hinv.fderiv, smul_apply, smul_eq_mul, partialDeriv_apply]
  have hd_prod (k s : Fin n) :
      partialDeriv (fun z ↦ 2⁻¹ * ((D z)⁻¹ * partialDeriv D z k)) x s =
        2⁻¹ * (partialDeriv (fun z ↦ (D z)⁻¹) x s * partialDeriv D x k +
          (D x)⁻¹ * partialDeriv (fun z ↦ partialDeriv D z k) x s) := by
    have hd_k := differentiableAt_partialDeriv_of_contDiffAt hD k
    have hm := (hdD_inv.hasFDerivAt.fun_mul hd_k.hasFDerivAt).const_mul (2⁻¹ : ℝ)
    rw [partialDeriv_apply, hm.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, partialDeriv_apply]; ring
  have h_pd (k s : Fin n) :
      partialDeriv (fun z ↦ ∑ mu : Fin n, baseChristoffel γ z mu mu k) x s =
        partialDeriv (fun z ↦ 2⁻¹ * ((D z)⁻¹ * partialDeriv D z k)) x s := by
    rw [partialDeriv_apply, (h_eq k).fderiv_eq, ← partialDeriv_apply]
  rw [h_pd nu rho, h_pd rho nu, hd_prod nu rho, hd_prod rho nu,
    hdD_inv_val rho, hdD_inv_val nu, partialDeriv_partialDeriv_comm hD nu rho]
  ring

/-- Symmetry of the base Riemannian Ricci tensor: `K_{νρ} = K_{ρν}` (Eq. (253)). -/
theorem baseRicci_symm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ x) (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm)
    (hnd : (γ x).toBilinForm.Nondegenerate) (nu rho : Fin n) :
    baseRicci γ x nu rho = baseRicci γ x rho nu := by
  have hd_chr (a b c : Fin n) : DifferentiableAt ℝ (fun z ↦ baseChristoffel γ z a b c) x :=
    differentiableAt_baseChristoffel hγ hnd a b c
  have hsum_d (k s : Fin n) :
      ∑ mu : Fin n, partialDeriv (fun z ↦ baseChristoffel γ z mu mu k) x s =
        partialDeriv (fun z ↦ ∑ mu : Fin n, baseChristoffel γ z mu mu k) x s := by
    rw [partialDeriv_apply,
      (HasFDerivAt.fun_sum (u := Finset.univ) fun mu _ ↦ (hd_chr mu mu k).hasFDerivAt).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, partialDeriv_apply]
  have h_d1 (a b : Fin n) :
      ∑ mu : Fin n, partialDeriv (fun z ↦ baseChristoffel γ z mu a b) x mu =
        ∑ mu : Fin n, partialDeriv (fun z ↦ baseChristoffel γ z mu b a) x mu := by
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    have heq : (fun z ↦ baseChristoffel γ z mu a b) =ᶠ[𝓝 x]
        fun z ↦ baseChristoffel γ z mu b a :=
      hsymm.eventually_nhds.mono fun z hz ↦ baseChristoffel_comm hz mu a b
    simp only [partialDeriv_apply, heq.fderiv_eq]
  have h_q1 :
      ∑ mu : Fin n, ∑ k : Fin n, baseChristoffel γ x k nu rho * baseChristoffel γ x mu mu k =
        ∑ mu : Fin n, ∑ k : Fin n, baseChristoffel γ x k rho nu * baseChristoffel γ x mu mu k :=
    Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [baseChristoffel_comm hsymm k nu rho]
  have h_q2 :
      ∑ mu : Fin n, ∑ k : Fin n, baseChristoffel γ x k nu mu * baseChristoffel γ x mu rho k =
        ∑ mu : Fin n, ∑ k : Fin n, baseChristoffel γ x k rho mu * baseChristoffel γ x mu nu k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun mu _ ↦ by ring
  simp only [baseRicci_def, baseRiemannK_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h_d1 rho nu, hsum_d nu rho, partialDeriv_sum_baseChristoffel_diag_comm hγ hsymm hnd nu rho,
    ← hsum_d rho nu, h_q1, h_q2]

end BaseRicciSymm

/-! ### 4. Repaired Ricci and Scalar Conformal Decompositions -/

section RepairedDecomp

variable {n : ℕ}

private lemma contDiffAt_pair_right {f : ProdVec n → ℝ} {p : ProdVec n}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2 :=
  hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma sum_ite_left_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (F : ι → ℝ) :
    ∑ k : ι, (if a = k then (1 : ℝ) else 0) * F k = F a := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_right_fn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (F : ι → ℝ) :
    ∑ k : ι, (if k = a then (1 : ℝ) else 0) * F k = F a := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_const_real (c : ℝ) : ∑ _ : Fin n, c = (n : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_metricInv_mul_metricMatrix_self {γ : MetricField n} {x : Vec n}
    (hsymm : (γ x).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate) :
    ∑ a : Fin n, ∑ b : Fin n, metricInv γ x a b * metricMatrix γ x a b = (n : ℝ) := by
  calc ∑ a : Fin n, ∑ b : Fin n, metricInv γ x a b * metricMatrix γ x a b
      = ∑ a : Fin n, ∑ b : Fin n, metricInv γ x a b * metricMatrix γ x b a :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [metricMatrix_comm hsymm a b]
    _ = ∑ a : Fin n, (if a = a then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun a _ ↦ sum_metricInv_mul_metricMatrix hnd a a
    _ = (n : ℝ) := by simp

private lemma double_sum_mul_const {α : Type*} [Fintype α] (c : ℝ) (F : α → α → ℝ) :
    ∑ a : α, ∑ b : α, c * F a b = c * ∑ a : α, ∑ b : α, F a b := by
  simp_rw [← Finset.mul_sum]

private lemma triple_sum_mul_const {α : Type*} [Fintype α] (c : ℝ) (F : α → α → α → ℝ) :
    ∑ a : α, ∑ b : α, ∑ d : α, c * F a b d = c * ∑ a : α, ∑ b : α, ∑ d : α, F a b d := by
  simp_rw [← Finset.mul_sum]

private lemma sum_curvDecompL_diag {γ : MetricField n} (N : NConn n) (f : ProdVec n → ℝ)
    {p : ProdVec n} (hγ : ContDiffAt ℝ 2 γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (nu rho : Fin n) :
    ∑ mu : Fin n, curvDecompL γ N f p nu mu rho mu = repairedRicciL γ N f p nu rho := by
  have hs0 := hsymm.self_of_nhds
  have hdγ := hγ.differentiableAt (by norm_num)
  have hγ_nhds := hγ.eventually_differentiableAt one_le_two
  have ht1 : ∑ mu : Fin n,
        ((if mu = rho then (1 : ℝ) else 0) * adaptedDeriv N (adaptedDeriv N f nu) mu p -
          (if mu = mu then 1 else 0) * adaptedDeriv N (adaptedDeriv N f nu) rho p) =
      -((n : ℝ) - 1) * adaptedDeriv N (adaptedDeriv N f nu) rho p := by
    simp [Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
    ring
  have ht2 : ∑ mu : Fin n, (if mu = nu then (1 : ℝ) else 0) *
        (adaptedDeriv N (adaptedDeriv N f rho) mu p -
          adaptedDeriv N (adaptedDeriv N f mu) rho p) =
      adaptedDeriv N (adaptedDeriv N f rho) nu p -
        adaptedDeriv N (adaptedDeriv N f nu) rho p :=
    sum_ite_right_fn nu _
  have ht3 : ∑ mu : Fin n,
        (partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
          partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu) *
          ∑ lam : Fin n, metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
      ∑ kap : Fin n, baseChristoffel γ p.1 kap rho nu * adaptedDeriv N f kap p -
        ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          baseChristoffel γ p.1 kap mu nu * metricMatrix γ p.1 rho kap *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p := by
    have hdiff (mu : Fin n) :
        partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
          partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu =
        ∑ kap : Fin n,
          (baseChristoffel γ p.1 kap rho nu * metricMatrix γ p.1 mu kap -
            baseChristoffel γ p.1 kap mu nu * metricMatrix γ p.1 rho kap) := by
      rw [partialDeriv_metricMatrix_eq_christoffel hdγ hsymm hnd mu nu rho,
        partialDeriv_metricMatrix_eq_christoffel hdγ hsymm hnd rho nu mu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun kap _ ↦ ?_
      rw [baseChristoffel_comm hsymm kap rho mu]; ring
    simp_rw [hdiff, Finset.sum_mul, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have hswap1 :
          ∑ mu : Fin n, ∑ kap : Fin n, ∑ lam : Fin n,
              baseChristoffel γ p.1 kap rho nu * metricMatrix γ p.1 mu kap *
                (metricInv γ p.1 mu lam * adaptedDeriv N f lam p) =
            ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
              baseChristoffel γ p.1 kap rho nu * metricMatrix γ p.1 mu kap *
                (metricInv γ p.1 mu lam * adaptedDeriv N f lam p) :=
        Finset.sum_congr rfl fun mu _ ↦ Finset.sum_comm
      rw [hswap1, Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.sum_comm]
      calc ∑ kap : Fin n, ∑ mu : Fin n,
            baseChristoffel γ p.1 kap rho nu * metricMatrix γ p.1 mu kap *
              (metricInv γ p.1 mu lam * adaptedDeriv N f lam p)
          = ∑ kap : Fin n,
              (∑ mu : Fin n, metricMatrix γ p.1 kap mu * metricInv γ p.1 mu lam) *
                (baseChristoffel γ p.1 kap rho nu * adaptedDeriv N f lam p) :=
            Finset.sum_congr rfl fun kap _ ↦ by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun mu _ ↦ by rw [metricMatrix_comm hs0 kap mu]; ring
        _ = baseChristoffel γ p.1 lam rho nu * adaptedDeriv N f lam p := by
            simp_rw [sum_metricMatrix_mul_metricInv hnd]
            exact sum_ite_right_fn lam (fun kap ↦ baseChristoffel γ p.1 kap rho nu *
              adaptedDeriv N f lam p)
    · refine Finset.sum_congr rfl fun mu _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun kap _ ↦ by ring
  have ht4 : ∑ mu : Fin n, ∑ lam : Fin n,
        (metricMatrix γ p.1 nu mu * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 rho -
          metricMatrix γ p.1 nu rho * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 mu) *
          adaptedDeriv N f lam p =
      (-∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          metricMatrix γ p.1 nu mu * baseChristoffel γ p.1 mu rho kap *
            metricInv γ p.1 kap lam * adaptedDeriv N f lam p -
        ∑ lam : Fin n, baseChristoffel γ p.1 lam rho nu * adaptedDeriv N f lam p) +
        metricMatrix γ p.1 nu rho *
          (∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
              baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
            ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap *
                adaptedDeriv N f lam p) := by
    have hdgi (mu lam s : Fin n) :
        partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 s =
          -∑ kap : Fin n,
            (baseChristoffel γ p.1 mu s kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam s kap * metricInv γ p.1 mu kap) :=
      partialDeriv_metricInv_eq_christoffel hγ_nhds hsymm hnd mu lam s
    simp_rw [hdgi]
    have h4a : ∑ mu : Fin n, ∑ lam : Fin n,
          metricMatrix γ p.1 nu mu *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu rho kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam rho kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p =
        -∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
            metricMatrix γ p.1 nu mu * baseChristoffel γ p.1 mu rho kap *
              metricInv γ p.1 kap lam * adaptedDeriv N f lam p -
          ∑ lam : Fin n, baseChristoffel γ p.1 lam rho nu * adaptedDeriv N f lam p := by
      have h_sp (mu lam : Fin n) :
          metricMatrix γ p.1 nu mu *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu rho kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam rho kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p =
            -(∑ kap : Fin n, metricMatrix γ p.1 nu mu * baseChristoffel γ p.1 mu rho kap *
                metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
              ∑ kap : Fin n, metricMatrix γ p.1 nu mu * metricInv γ p.1 mu kap *
                baseChristoffel γ p.1 lam rho kap * adaptedDeriv N f lam p) := by
        simp_rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun kap _ ↦ by ring
      simp_rw [h_sp, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [neg_add, ← sub_eq_add_neg]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [Finset.sum_comm]
      have hsum : ∑ kap : Fin n, ∑ mu : Fin n,
            metricMatrix γ p.1 nu mu * metricInv γ p.1 mu kap *
              baseChristoffel γ p.1 lam rho kap * adaptedDeriv N f lam p =
          ∑ kap : Fin n, (∑ mu : Fin n, metricMatrix γ p.1 nu mu * metricInv γ p.1 mu kap) *
            (baseChristoffel γ p.1 lam rho kap * adaptedDeriv N f lam p) :=
        Finset.sum_congr rfl fun kap _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun mu _ ↦ by ring
      rw [hsum]; simp_rw [sum_metricMatrix_mul_metricInv hnd]
      exact sum_ite_left_fn nu (fun kap ↦ baseChristoffel γ p.1 lam rho kap *
        adaptedDeriv N f lam p)
    have h4b : ∑ mu : Fin n, ∑ lam : Fin n,
          metricMatrix γ p.1 nu rho *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p =
        -metricMatrix γ p.1 nu rho * ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
            baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap *
              adaptedDeriv N f lam p) := by
      have h_in (mu lam : Fin n) :
          metricMatrix γ p.1 nu rho *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p =
            -(metricMatrix γ p.1 nu rho * ∑ kap : Fin n,
              (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
                baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap *
                  adaptedDeriv N f lam p)) := by
        simp_rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun kap _ ↦ by ring
      simp_rw [h_in, Finset.sum_neg_distrib]
      rw [double_sum_mul_const]; ring
    have hexp (mu lam : Fin n) :
        (metricMatrix γ p.1 nu mu *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu rho kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam rho kap * metricInv γ p.1 mu kap)) -
          metricMatrix γ p.1 nu rho *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap))) *
            adaptedDeriv N f lam p =
        metricMatrix γ p.1 nu mu *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu rho kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam rho kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p -
          metricMatrix γ p.1 nu rho *
            (-∑ kap : Fin n, (baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam +
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap)) *
            adaptedDeriv N f lam p := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, h4a, h4b]
    simp_rw [Finset.sum_add_distrib]; ring
  have ht5 : ∑ mu : Fin n, ∑ lam : Fin n,
        (metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
            adaptedDeriv N (adaptedDeriv N f lam) rho p -
          metricMatrix γ p.1 nu rho * metricInv γ p.1 mu lam *
            adaptedDeriv N (adaptedDeriv N f lam) mu p) =
      adaptedDeriv N (adaptedDeriv N f nu) rho p -
        metricMatrix γ p.1 nu rho * ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) mu p := by
    simp_rw [Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_comm]
      have hs : ∑ lam : Fin n, ∑ mu : Fin n,
            metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
              adaptedDeriv N (adaptedDeriv N f lam) rho p =
          ∑ lam : Fin n, (∑ mu : Fin n, metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam) *
            adaptedDeriv N (adaptedDeriv N f lam) rho p :=
        Finset.sum_congr rfl fun lam _ ↦ by rw [Finset.sum_mul]
      rw [hs]; simp_rw [sum_metricMatrix_mul_metricInv hnd]
      exact sum_ite_left_fn nu (fun lam ↦ adaptedDeriv N (adaptedDeriv N f lam) rho p)
    · rw [← double_sum_mul_const]
      refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun lam _ ↦ by ring
  have ht6 : ∑ mu : Fin n, ∑ k : Fin n,
        (baseChristoffel γ p.1 k nu rho * (if mu = mu then 1 else 0) -
          baseChristoffel γ p.1 k nu mu * (if mu = rho then 1 else 0)) *
          adaptedDeriv N f k p =
      ((n : ℝ) - 1) * ∑ k : Fin n, baseChristoffel γ p.1 k nu rho * adaptedDeriv N f k p := by
    rw [Finset.sum_comm]
    have h_in (k : Fin n) : ∑ mu : Fin n,
          (baseChristoffel γ p.1 k nu rho * (if mu = mu then (1 : ℝ) else 0) -
            baseChristoffel γ p.1 k nu mu * (if mu = rho then 1 else 0)) *
            adaptedDeriv N f k p =
        (n : ℝ) * (baseChristoffel γ p.1 k nu rho * adaptedDeriv N f k p) -
          baseChristoffel γ p.1 k nu rho * adaptedDeriv N f k p := by
      simp [sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, Finset.sum_ite_eq',
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ h_in k, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have ht7 : ∑ mu : Fin n, ∑ k : Fin n, ∑ lam : Fin n,
        (baseChristoffel γ p.1 k nu mu * metricMatrix γ p.1 rho k -
          baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 mu k) *
          metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
      ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          baseChristoffel γ p.1 kap mu nu * metricMatrix γ p.1 rho kap *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
        ∑ kap : Fin n, baseChristoffel γ p.1 kap nu rho * adaptedDeriv N f kap p := by
    have hsp (mu k lam : Fin n) :
        (baseChristoffel γ p.1 k nu mu * metricMatrix γ p.1 rho k -
            baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 mu k) *
          metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
        baseChristoffel γ p.1 k nu mu * metricMatrix γ p.1 rho k *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
          baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 mu k *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p := by ring
    simp_rw [hsp, Finset.sum_sub_distrib]; congr 1
    · refine Finset.sum_congr rfl fun mu _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun kap _ ↦ by
        rw [baseChristoffel_comm hsymm kap nu mu]
    · rw [Finset.sum_comm]
      have hs1 : ∑ k : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
            baseChristoffel γ p.1 k nu rho * metricMatrix γ p.1 mu k *
              metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
          ∑ k : Fin n, ∑ lam : Fin n,
            (∑ mu : Fin n, metricMatrix γ p.1 k mu * metricInv γ p.1 mu lam) *
              (baseChristoffel γ p.1 k nu rho * adaptedDeriv N f lam p) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun lam _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun mu _ ↦ by
              rw [metricMatrix_comm hs0 k mu]; ring
      rw [hs1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [sum_metricMatrix_mul_metricInv hnd]
      exact sum_ite_left_fn k (fun lam ↦ baseChristoffel γ p.1 k nu rho * adaptedDeriv N f lam p)
  have ht8 : ∑ mu : Fin n, ∑ k : Fin n, ∑ lam : Fin n,
        (baseChristoffel γ p.1 mu k rho * metricMatrix γ p.1 mu nu -
          baseChristoffel γ p.1 mu k mu * metricMatrix γ p.1 rho nu) *
          metricInv γ p.1 k lam * adaptedDeriv N f lam p =
      ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          metricMatrix γ p.1 nu mu * baseChristoffel γ p.1 mu rho kap *
            metricInv γ p.1 kap lam * adaptedDeriv N f lam p -
        metricMatrix γ p.1 nu rho * ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          baseChristoffel γ p.1 mu mu kap * metricInv γ p.1 kap lam * adaptedDeriv N f lam p := by
    have hsp (mu k lam : Fin n) :
        (baseChristoffel γ p.1 mu k rho * metricMatrix γ p.1 mu nu -
            baseChristoffel γ p.1 mu k mu * metricMatrix γ p.1 rho nu) *
          metricInv γ p.1 k lam * adaptedDeriv N f lam p =
        metricMatrix γ p.1 nu mu * baseChristoffel γ p.1 mu rho k *
            metricInv γ p.1 k lam * adaptedDeriv N f lam p -
          metricMatrix γ p.1 nu rho *
            (baseChristoffel γ p.1 mu mu k * metricInv γ p.1 k lam * adaptedDeriv N f lam p) := by
      rw [metricMatrix_comm hs0 mu nu, metricMatrix_comm hs0 rho nu,
        baseChristoffel_comm hsymm mu k rho, baseChristoffel_comm hsymm mu k mu]; ring
    simp_rw [hsp, Finset.sum_sub_distrib]; congr 1
    · refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_comm
    · rw [← triple_sum_mul_const]; refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_comm
  have ht9 : ∑ mu : Fin n, (if mu = nu then (1 : ℝ) else 0) *
        ∑ c : Fin n, nonlinIntegrability N p c rho mu * vertPartial f c p =
      ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p :=
    sum_ite_right_fn nu _
  have hlap : metricMatrix γ p.1 nu rho * horizLaplacianF γ N f p =
      metricMatrix γ p.1 nu rho * ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 mu lam * adaptedDeriv N (adaptedDeriv N f lam) mu p -
        metricMatrix γ p.1 nu rho * ∑ mu : Fin n, ∑ lam : Fin n, ∑ kap : Fin n,
          baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap * adaptedDeriv N f lam p := by
    rw [horizLaplacianF_def]
    have h_in (mu : Fin n) :
        ∑ kap : Fin n, metricInv γ p.1 mu kap * horizCovDerivF γ N f p mu kap =
          ∑ kap : Fin n, metricInv γ p.1 mu kap * adaptedDeriv N (adaptedDeriv N f kap) mu p -
            ∑ kap : Fin n, ∑ lam : Fin n,
              baseChristoffel γ p.1 lam mu kap * metricInv γ p.1 mu kap *
                adaptedDeriv N f lam p := by
      simp_rw [horizCovDerivF_def, mul_sub, Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun kap _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [baseChristoffel_comm hsymm lam kap mu]; ring
    simp_rw [h_in, Finset.sum_sub_distrib, mul_sub]; congr 1
    refine congrArg (metricMatrix γ p.1 nu rho * ·) ?_
    exact Finset.sum_congr rfl fun mu _ ↦ Finset.sum_comm
  have hchr_symm :
      ∑ k : Fin n, baseChristoffel γ p.1 k rho nu * adaptedDeriv N f k p =
        ∑ k : Fin n, baseChristoffel γ p.1 k nu rho * adaptedDeriv N f k p :=
    Finset.sum_congr rfl fun k _ ↦ by rw [baseChristoffel_comm hsymm k rho nu]
  rw [Finset.sum_congr rfl fun mu _ ↦ curvDecompL_def γ N f p nu mu rho mu]
  repeat rw [Finset.sum_add_distrib]
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, repairedRicciL_def,
    horizCovDerivF_def, horizCovDerivF_def, hchr_symm, hlap]
  ring

private lemma sum_curvDecompM_diag {γ : MetricField n} (N : NConn n) (f : ProdVec n → ℝ)
    {p : ProdVec n} (hsymm : (γ p.1).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (nu rho : Fin n) :
    ∑ mu : Fin n, curvDecompM γ N f p nu mu rho mu = repairedRicciM γ N f p nu rho := by
  have ht1 : ∑ mu : Fin n, ((if mu = mu then (1 : ℝ) else 0) * adaptedDeriv N f rho p -
        (if mu = rho then 1 else 0) * adaptedDeriv N f mu p) * adaptedDeriv N f nu p =
      ((n : ℝ) - 1) * (adaptedDeriv N f nu p * adaptedDeriv N f rho p) := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq', Finset.sum_const,
      nsmul_eq_mul]; ring
  have ht2 : ∑ mu : Fin n, ∑ lam : Fin n,
        (metricMatrix γ p.1 nu rho * adaptedDeriv N f mu p -
          metricMatrix γ p.1 nu mu * adaptedDeriv N f rho p) *
          metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
      metricMatrix γ p.1 nu rho * horizGradSqF γ N f p -
        adaptedDeriv N f nu p * adaptedDeriv N f rho p := by
    have hsp (mu lam : Fin n) :
        (metricMatrix γ p.1 nu rho * adaptedDeriv N f mu p -
            metricMatrix γ p.1 nu mu * adaptedDeriv N f rho p) *
          metricInv γ p.1 mu lam * adaptedDeriv N f lam p =
          metricMatrix γ p.1 nu rho *
              (metricInv γ p.1 mu lam * adaptedDeriv N f mu p * adaptedDeriv N f lam p) -
            metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
              (adaptedDeriv N f rho p * adaptedDeriv N f lam p) := by ring
    simp_rw [hsp, Finset.sum_sub_distrib]; congr 1
    · rw [horizGradSqF_def, double_sum_mul_const]
    · rw [Finset.sum_comm]
      have hs : ∑ lam : Fin n, ∑ mu : Fin n,
            metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
              (adaptedDeriv N f rho p * adaptedDeriv N f lam p) =
          ∑ lam : Fin n, (∑ mu : Fin n, metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam) *
            (adaptedDeriv N f rho p * adaptedDeriv N f lam p) :=
        Finset.sum_congr rfl fun lam _ ↦ by rw [Finset.sum_mul]
      rw [hs]; simp_rw [sum_metricMatrix_mul_metricInv hnd]
      rw [sum_ite_left_fn nu (fun lam ↦ adaptedDeriv N f rho p * adaptedDeriv N f lam p)]; ring
  have ht3 : ∑ mu : Fin n, ((if mu = rho then (1 : ℝ) else 0) * metricMatrix γ p.1 mu nu -
        (if mu = mu then 1 else 0) * metricMatrix γ p.1 rho nu) * horizGradSqF γ N f p =
      -((n : ℝ) - 1) * (metricMatrix γ p.1 nu rho * horizGradSqF γ N f p) := by
    simp [-metricMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq',
      Finset.sum_const, nsmul_eq_mul, metricMatrix_comm hsymm rho nu]
  rw [Finset.sum_congr rfl fun mu _ ↦ curvDecompM_def γ N f p nu mu rho mu,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← horizGradSqF_def, ht1, ht2, ht3,
    repairedRicciM_def]
  ring

/-- Symmetry core identity for `repairedRicciL`: the non-integrability term cancels with the
adapted horizontal commutator, leaving `-((n : ℝ) - 2) * horizCovDerivF γ N f p rho nu -
metricMatrix γ p.1 nu rho * horizLaplacianF γ N f p`. -/
theorem repairedRicciL_eq_symmCore
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    (nu rho : Fin n) :
    repairedRicciL γ N f p nu rho =
      -((n : ℝ) - 2) * horizCovDerivF γ N f p rho nu -
        metricMatrix γ p.1 nu rho * horizLaplacianF γ N f p := by
  have hcomm : horizCovDerivF γ N f p nu rho = horizCovDerivF γ N f p rho nu -
      ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p := by
    rw [horizCovDerivF_def, horizCovDerivF_def]
    have hchr : ∑ kap : Fin n, baseChristoffel γ p.1 kap rho nu * adaptedDeriv N f kap p =
        ∑ kap : Fin n, baseChristoffel γ p.1 kap nu rho * adaptedDeriv N f kap p :=
      Finset.sum_congr rfl fun kap _ ↦ by rw [baseChristoffel_comm hsymm kap rho nu]
    linarith [hchr, adaptedDeriv_comm_sub N hf hN rho nu]
  rw [repairedRicciL_def, hcomm]; ring

/-- Exact general-`n` decomposition of the horizontal Ricci d-tensor `R_{νρ}` (Eq. (241)
repaired). -/
theorem horizRicci_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) (nu rho : Fin n) :
    horizRicci γ N f p nu rho =
      baseRicci γ p.1 nu rho + 2⁻¹ * repairedRicciL γ N f p nu rho +
        4⁻¹ * repairedRicciM γ N f p nu rho := by
  rw [horizRicci_def]
  simp_rw [horizCurvR_eq_decomp N hγ hsymm hnd hf hN, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← baseRicci_def, sum_curvDecompL_diag N f hγ hsymm hnd nu rho,
    sum_curvDecompM_diag N f hsymm.self_of_nhds hnd nu rho]

/-- Exact antisymmetric part `R_{νρ} - R_{ρν}` of the horizontal Ricci d-tensor, governed by the
non-integrability tensor `R^c_{νρ}`. -/
theorem horizRicci_sub_swap
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) (nu rho : Fin n) :
    horizRicci γ N f p nu rho - horizRicci γ N f p rho nu =
      2⁻¹ * ((n : ℝ) - 2) * ∑ c : Fin n, nonlinIntegrability N p c nu rho * vertPartial f c p := by
  have hs0 := hsymm.self_of_nhds
  rw [horizRicci_eq_decomp N hγ hsymm hnd hf hN nu rho,
    horizRicci_eq_decomp N hγ hsymm hnd hf hN rho nu,
    repairedRicciL_eq_symmCore N hsymm hf hN nu rho,
    repairedRicciL_eq_symmCore N hsymm hf hN rho nu,
    baseRicci_symm hγ hsymm hnd nu rho]
  have hM : repairedRicciM γ N f p nu rho = repairedRicciM γ N f p rho nu := by
    simp only [repairedRicciM_def, metricMatrix_comm hs0 nu rho]; ring
  have hcov : horizCovDerivF γ N f p nu rho = horizCovDerivF γ N f p rho nu +
      ∑ c : Fin n, nonlinIntegrability N p c nu rho * vertPartial f c p := by
    rw [horizCovDerivF_def, horizCovDerivF_def]
    have hchr : ∑ kap : Fin n, baseChristoffel γ p.1 kap rho nu * adaptedDeriv N f kap p =
        ∑ kap : Fin n, baseChristoffel γ p.1 kap nu rho * adaptedDeriv N f kap p :=
      Finset.sum_congr rfl fun kap _ ↦ by rw [baseChristoffel_comm hsymm kap rho nu]
    have hanti : ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p =
        -∑ c : Fin n, nonlinIntegrability N p c nu rho * vertPartial f c p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [nonlinIntegrability_antisymm N p c rho nu]; ring
    linarith [hchr, adaptedDeriv_comm_sub N hf hN rho nu, hanti]
  rw [hM, hcov, metricMatrix_comm hs0 rho nu]; ring

/-- When the nonlinear connection is integrable at `(p, nu, rho)`, the horizontal Ricci d-tensor
is symmetric: `R_{νρ} = R_{ρν}`. -/
theorem horizRicci_symm_of_integrable
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    {nu rho : Fin n} (hR : ∀ c : Fin n, nonlinIntegrability N p c nu rho = 0) :
    horizRicci γ N f p nu rho = horizRicci γ N f p rho nu := by
  have hsub := horizRicci_sub_swap N hγ hsymm hnd hf hN nu rho
  have h0 : ∑ c : Fin n, nonlinIntegrability N p c nu rho * vertPartial f c p = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rw [hR c, zero_mul]
  rw [h0, mul_zero] at hsub; linarith

/-- Exact general-`n` decomposition of the vertical Ricci d-tensor `S_{bc}` (Eq. (257)
repaired). -/
theorem vertRicci_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (b c : Fin n) :
    vertRicci γ f p b c =
      -(((n : ℝ) - 2) / 2) *
          (vertPartial (vertPartial f b) c p - 2⁻¹ * vertPartial f b p * vertPartial f c p) -
        2⁻¹ * metricMatrix γ p.1 b c *
          (vertLaplacianF γ f p + (((n : ℝ) - 2) / 2) * vertGradSqF γ f p) := by
  have ht1 : ∑ a : Fin n,
        ((if a = c then (1 : ℝ) else 0) * vertPartial (vertPartial f b) a p -
          (if a = a then 1 else 0) * vertPartial (vertPartial f b) c p) =
      -((n : ℝ) - 1) * vertPartial (vertPartial f b) c p := by
    simp [Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
    ring
  have ht2 : ∑ a : Fin n, ∑ e : Fin n,
        (metricMatrix γ p.1 b a * metricInv γ p.1 a e * vertPartial (vertPartial f e) c p -
          metricMatrix γ p.1 b c * metricInv γ p.1 a e * vertPartial (vertPartial f e) a p) =
      vertPartial (vertPartial f b) c p - metricMatrix γ p.1 b c * vertLaplacianF γ f p := by
    simp_rw [Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_comm]
      have hs : ∑ e : Fin n, ∑ a : Fin n,
            metricMatrix γ p.1 b a * metricInv γ p.1 a e * vertPartial (vertPartial f e) c p =
          ∑ e : Fin n, (∑ a : Fin n, metricMatrix γ p.1 b a * metricInv γ p.1 a e) *
            vertPartial (vertPartial f e) c p :=
        Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_mul]
      rw [hs]; simp_rw [sum_metricMatrix_mul_metricInv hnd]
      exact sum_ite_left_fn b (fun e ↦ vertPartial (vertPartial f e) c p)
    · rw [vertLaplacianF_def, ← double_sum_mul_const]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have ht3 : ∑ a : Fin n,
        ((if a = a then (1 : ℝ) else 0) * vertPartial f b p * vertPartial f c p -
          (if a = c then 1 else 0) * vertPartial f b p * vertPartial f a p) =
      ((n : ℝ) - 1) * (vertPartial f b p * vertPartial f c p) := by
    simp [Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
    ring
  have ht4 : ∑ a : Fin n,
        ((if a = c then (1 : ℝ) else 0) * metricMatrix γ p.1 a b -
          (if a = a then 1 else 0) * metricMatrix γ p.1 c b) * vertGradSqF γ f p =
      -((n : ℝ) - 1) * (metricMatrix γ p.1 b c * vertGradSqF γ f p) := by
    simp [-metricMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq',
      Finset.sum_const, nsmul_eq_mul, metricMatrix_comm hsymm c b]
  have ht5 : ∑ a : Fin n, ∑ e : Fin n,
        (metricMatrix γ p.1 b c * metricInv γ p.1 a e * vertPartial f a p * vertPartial f e p -
          metricMatrix γ p.1 b a * metricInv γ p.1 a e * vertPartial f c p * vertPartial f e p) =
      metricMatrix γ p.1 b c * vertGradSqF γ f p - vertPartial f b p * vertPartial f c p := by
    simp_rw [Finset.sum_sub_distrib]; congr 1
    · rw [vertGradSqF_def, ← double_sum_mul_const]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    · rw [Finset.sum_comm]
      have hs : ∑ e : Fin n, ∑ a : Fin n,
            metricMatrix γ p.1 b a * metricInv γ p.1 a e * vertPartial f c p * vertPartial f e p =
          ∑ e : Fin n, (∑ a : Fin n, metricMatrix γ p.1 b a * metricInv γ p.1 a e) *
            (vertPartial f c p * vertPartial f e p) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hs]; simp_rw [sum_metricMatrix_mul_metricInv hnd]
      rw [sum_ite_left_fn b (fun e ↦ vertPartial f c p * vertPartial f e p)]; ring
  rw [vertRicci_def, Finset.sum_congr rfl fun a _ ↦ vertCurvS_eq_decomp hsymm hnd hf b a c a,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← vertGradSqF_def,
    ht1, ht2, ht3, ht4, ht5]
  ring

private lemma vertPartial_vertPartial_comm {f : ProdVec n → ℝ} {p : ProdVec n}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (b c : Fin n) :
    vertPartial (vertPartial f b) c p = vertPartial (vertPartial f c) b p := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (r s : Fin n) : vertPartial (vertPartial f r) s p =
      fderiv ℝ (fderiv ℝ (fun w ↦ f (p.1, w))) p.2
        (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
    simp only [vertPartial_apply]
    let ev : (Vec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)
    have hcomp : (fun w ↦ fderiv ℝ (fun u ↦ f (p.1, u)) w (EuclideanSpace.single r 1)) =
        ev ∘ fderiv ℝ (fun u ↦ f (p.1, u)) := rfl
    rw [hcomp, (ev.hasFDerivAt.comp p.2 hd.hasFDerivAt).fderiv]; rfl
  rw [hcalc b c, hcalc c b]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-- Symmetry of the vertical Ricci d-tensor: `S_{bc} = S_{cb}`. -/
theorem vertRicci_symm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (b c : Fin n) :
    vertRicci γ f p b c = vertRicci γ f p c b := by
  rw [vertRicci_eq_decomp hsymm hnd hf b c, vertRicci_eq_decomp hsymm hnd hf c b,
    vertPartial_vertPartial_comm hf b c, metricMatrix_comm hsymm b c]; ring

/-- Exact general-`n` decomposition of the horizontal scalar curvature `R` (Eq. (265) repaired). -/
theorem horizScalarR_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizScalarR γ N f p =
      Real.exp (-f p) *
        (baseScalarK γ p.1 - ((n : ℝ) - 1) * horizLaplacianF γ N f p -
          (((n : ℝ) - 1) * ((n : ℝ) - 2) / 4) * horizGradSqF γ N f p) := by
  have hs0 := hsymm.self_of_nhds
  have htr_g := sum_metricInv_mul_metricMatrix_self hs0 hnd
  have htr_H :
      ∑ nu : Fin n, ∑ rho : Fin n, metricInv γ p.1 nu rho * horizCovDerivF γ N f p rho nu =
        horizLaplacianF γ N f p := by
    rw [horizLaplacianF_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [metricInv_comm hs0 nu rho]
  have h_pt (nu rho : Fin n) :
      conformalMetricInv γ f p nu rho * horizRicci γ N f p nu rho =
        Real.exp (-f p) * (metricInv γ p.1 nu rho * baseRicci γ p.1 nu rho -
          2⁻¹ * ((n : ℝ) - 2) * (metricInv γ p.1 nu rho * horizCovDerivF γ N f p rho nu) -
          2⁻¹ * horizLaplacianF γ N f p *
            (metricInv γ p.1 nu rho * metricMatrix γ p.1 nu rho) +
          4⁻¹ * ((n : ℝ) - 2) *
            (metricInv γ p.1 nu rho * adaptedDeriv N f nu p * adaptedDeriv N f rho p) -
          4⁻¹ * ((n : ℝ) - 2) * horizGradSqF γ N f p *
            (metricInv γ p.1 nu rho * metricMatrix γ p.1 nu rho)) := by
    rw [conformalMetricInv_apply, horizRicci_eq_decomp N hγ hsymm hnd hf hN nu rho,
      repairedRicciL_eq_symmCore N hsymm hf hN nu rho, repairedRicciM_def]; ring
  rw [horizScalarR_def]
  simp_rw [h_pt, double_sum_mul_const]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, double_sum_mul_const]
  rw [← baseScalarK_def, htr_H, htr_g, ← horizGradSqF_def]
  ring

/-- Exact general-`n` decomposition of the vertical scalar curvature `S` (Eq. (279) repaired). -/
theorem vertScalarS_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertScalarS γ f p =
      Real.exp (-f p) *
        (-((n : ℝ) - 1) * vertLaplacianF γ f p -
          (((n : ℝ) - 1) * ((n : ℝ) - 2) / 4) * vertGradSqF γ f p) := by
  have htr_g := sum_metricInv_mul_metricMatrix_self hsymm hnd
  have htr_V :
      ∑ b : Fin n, ∑ c : Fin n, metricInv γ p.1 b c * vertPartial (vertPartial f b) c p =
        vertLaplacianF γ f p := by
    rw [vertLaplacianF_def]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [vertPartial_vertPartial_comm hf b c]
  have h_pt (b c : Fin n) :
      conformalMetricInv γ f p b c * vertRicci γ f p b c =
        Real.exp (-f p) * (-(((n : ℝ) - 2) / 2) *
            (metricInv γ p.1 b c * vertPartial (vertPartial f b) c p) +
          (((n : ℝ) - 2) / 4) *
            (metricInv γ p.1 b c * vertPartial f b p * vertPartial f c p) -
          2⁻¹ * (vertLaplacianF γ f p + (((n : ℝ) - 2) / 2) * vertGradSqF γ f p) *
            (metricInv γ p.1 b c * metricMatrix γ p.1 b c)) := by
    rw [conformalMetricInv_apply, vertRicci_eq_decomp hsymm hnd hf b c]; ring
  rw [vertScalarS_def]
  simp_rw [h_pt, double_sum_mul_const]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, double_sum_mul_const]
  rw [htr_V, htr_g, ← vertGradSqF_def]
  ring

/-- Exact general-`n` decomposition of the total bundle scalar curvature `ℛ = R + S`
(Eq. (261) repaired). -/
theorem bundleScalarR_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffAt ℝ 2 γ p.1) (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (hf : ContDiffAt ℝ 2 f p)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    bundleScalarR γ N f p =
      Real.exp (-f p) *
        (baseScalarK γ p.1 -
          ((n : ℝ) - 1) * (horizLaplacianF γ N f p + vertLaplacianF γ f p) -
          (((n : ℝ) - 1) * ((n : ℝ) - 2) / 4) *
            (horizGradSqF γ N f p + vertGradSqF γ f p)) := by
  rw [bundleScalarR_def, horizScalarR_eq_decomp N hγ hsymm hnd hf hN,
    vertScalarS_eq_decomp hsymm.self_of_nhds hnd (contDiffAt_pair_right hf)]
  ring

/-- For a constant conformal factor `f = const`, `horizRicci` reduces to `baseRicci`. -/
theorem horizRicci_const_factor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (nu rho : Fin n) :
    horizRicci γ N (fun _ ↦ c) p nu rho = baseRicci γ p.1 nu rho := by
  rw [horizRicci_def, baseRicci_def]
  exact Finset.sum_congr rfl fun mu _ ↦ horizCurvR_const_factor N c hsymm nu mu rho mu

/-- In the Riemannian limit (`N = 0`, `f = 0`), `horizRicci` reduces to `baseRicci`. -/
theorem horizRicci_riemannianLimit
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (nu rho : Fin n) :
    horizRicci γ (fun _ _ _ ↦ 0) (fun _ ↦ 0) p nu rho = baseRicci γ p.1 nu rho :=
  horizRicci_const_factor (fun _ _ _ ↦ 0) 0 hsymm nu rho

/-- For a direction-independent conformal factor `f(x, y) = f₀(x)`, `vertRicci = 0`. -/
theorem vertRicci_base_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b c : Fin n) :
    vertRicci γ (fun q ↦ f₀ q.1) p b c = 0 := by
  rw [vertRicci_def]
  exact Finset.sum_eq_zero fun a _ ↦ vertCurvS_base_factor γ f₀ p b a c a

/-- For a constant conformal factor `f = const`, `vertRicci = 0`. -/
theorem vertRicci_const_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (k : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b c : Fin n) :
    vertRicci γ (fun _ ↦ k) p b c = 0 :=
  vertRicci_base_factor γ (fun _ ↦ k) p b c

/-- For a constant conformal factor `f = c`, `horizScalarR = exp (-c) * baseScalarK`. -/
theorem horizScalarR_const_factor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) :
    horizScalarR γ N (fun _ ↦ c) p = Real.exp (-c) * baseScalarK γ p.1 := by
  rw [horizScalarR_def, baseScalarK_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rho _ ↦ ?_
  rw [conformalMetricInv_apply, horizRicci_const_factor N c hsymm nu rho]; ring

/-- For a direction-independent conformal factor `f(x, y) = f₀(x)`, `vertScalarS = 0`. -/
theorem vertScalarS_base_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertScalarS γ (fun q ↦ f₀ q.1) p = 0 := by
  rw [vertScalarS_def]
  exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
    rw [vertRicci_base_factor, mul_zero]

/-- For a constant conformal factor `f = const`, `vertScalarS = 0`. -/
theorem vertScalarS_const_factor
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (k : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertScalarS γ (fun _ ↦ k) p = 0 :=
  vertScalarS_base_factor γ (fun _ ↦ k) p

/-- For a constant conformal factor `f = c`, `bundleScalarR = exp (-c) * baseScalarK`. -/
theorem bundleScalarR_const_factor
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) :
    bundleScalarR γ N (fun _ ↦ c) p = Real.exp (-c) * baseScalarK γ p.1 := by
  rw [bundleScalarR_def, horizScalarR_const_factor N c hsymm, vertScalarS_const_factor, add_zero]

end RepairedDecomp

/-! ### 5. Paper's Stated Contraction Formulas (Eqs. (245), (249), (257), (269)--(283)) -/

section PaperFormulas

variable {n : ℕ}
variable (γ : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
  (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Paper's stated linear horizontal Ricci piece `𝓛_{νρ}` (Eq. (245)). -/
@[nolint defsWithUnderscore]
def paperRicciL (nu rho : Fin n) : ℝ :=
  (adaptedDeriv N (fun q ↦ adaptedDeriv N f rho q) nu p -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f nu q) rho p) +
    ∑ mu : Fin n, ∑ lam : Fin n,
      (metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) rho p -
        metricMatrix γ p.1 nu rho * metricInv γ p.1 mu lam *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) mu p) +
    ∑ mu : Fin n, ∑ lam : Fin n,
      (partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
          partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
    ∑ mu : Fin n, ∑ lam : Fin n,
      (metricMatrix γ p.1 nu mu * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 rho -
          metricMatrix γ p.1 nu rho * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 mu) *
        adaptedDeriv N f lam p +
    ∑ kap : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
      (baseChristoffel γ p.1 kap nu mu * metricMatrix γ p.1 rho kap -
          baseChristoffel γ p.1 kap nu rho * metricMatrix γ p.1 mu kap) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
    ∑ mu : Fin n, ∑ kap : Fin n, ∑ lam : Fin n,
      (baseChristoffel γ p.1 mu kap rho * metricMatrix γ p.1 mu nu -
          baseChristoffel γ p.1 mu kap mu * metricMatrix γ p.1 rho nu) *
        metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
    ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p

/-- Definitional formula for `paperRicciL`. -/
theorem paperRicciL_def (nu rho : Fin n) :
    paperRicciL γ N f p nu rho =
      (adaptedDeriv N (fun q ↦ adaptedDeriv N f rho q) nu p -
          adaptedDeriv N (fun q ↦ adaptedDeriv N f nu q) rho p) +
        ∑ mu : Fin n, ∑ lam : Fin n,
          (metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) rho p -
            metricMatrix γ p.1 nu rho * metricInv γ p.1 mu lam *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) mu p) +
        ∑ mu : Fin n, ∑ lam : Fin n,
          (partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
              partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu) *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
        ∑ mu : Fin n, ∑ lam : Fin n,
          (metricMatrix γ p.1 nu mu * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 rho -
              metricMatrix γ p.1 nu rho * partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 mu) *
            adaptedDeriv N f lam p +
        ∑ kap : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
          (baseChristoffel γ p.1 kap nu mu * metricMatrix γ p.1 rho kap -
              baseChristoffel γ p.1 kap nu rho * metricMatrix γ p.1 mu kap) *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p +
        ∑ mu : Fin n, ∑ kap : Fin n, ∑ lam : Fin n,
          (baseChristoffel γ p.1 mu kap rho * metricMatrix γ p.1 mu nu -
              baseChristoffel γ p.1 mu kap mu * metricMatrix γ p.1 rho nu) *
            metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
        ∑ c : Fin n, nonlinIntegrability N p c rho nu * vertPartial f c p := by rfl

/-- Paper's stated quadratic horizontal Ricci piece `M_{νρ}` (Eq. (249)). -/
@[nolint defsWithUnderscore]
def paperRicciM (nu rho : Fin n) : ℝ :=
  ∑ mu : Fin n, ∑ lam : Fin n,
    (metricMatrix γ p.1 nu rho * metricInv γ p.1 mu lam * adaptedDeriv N f mu p -
        metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam * adaptedDeriv N f rho p) *
      adaptedDeriv N f lam p

/-- Definitional formula for `paperRicciM`. -/
theorem paperRicciM_def (nu rho : Fin n) :
    paperRicciM γ N f p nu rho =
      ∑ mu : Fin n, ∑ lam : Fin n,
        (metricMatrix γ p.1 nu rho * metricInv γ p.1 mu lam * adaptedDeriv N f mu p -
            metricMatrix γ p.1 nu mu * metricInv γ p.1 mu lam * adaptedDeriv N f rho p) *
          adaptedDeriv N f lam p := by rfl

/-- Paper's stated vertical Ricci tensor `S_{bc}` (Eq. (257)). -/
@[nolint defsWithUnderscore]
def paperVertRicci (b c : Fin n) : ℝ :=
  4⁻¹ * (2 * ∑ a : Fin n, ∑ d : Fin n,
      (metricMatrix γ p.1 b a * metricInv γ p.1 a d * vertPartial (vertPartial f d) c p -
        metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial (vertPartial f d) a p) +
    ∑ a : Fin n, ∑ d : Fin n,
      (metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f a p -
        metricMatrix γ p.1 b a * metricInv γ p.1 a d * vertPartial f c p) * vertPartial f d p)

/-- Definitional formula for `paperVertRicci`. -/
theorem paperVertRicci_def (b c : Fin n) :
    paperVertRicci γ f p b c =
      4⁻¹ * (2 * ∑ a : Fin n, ∑ d : Fin n,
          (metricMatrix γ p.1 b a * metricInv γ p.1 a d * vertPartial (vertPartial f d) c p -
            metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial (vertPartial f d) a p) +
        ∑ a : Fin n, ∑ d : Fin n,
          (metricMatrix γ p.1 b c * metricInv γ p.1 a d * vertPartial f a p -
            metricMatrix γ p.1 b a * metricInv γ p.1 a d * vertPartial f c p) *
          vertPartial f d p) := by rfl

/-- Paper's stated linear horizontal scalar piece `𝓛` (Eqs. (269)--(270)). -/
@[nolint defsWithUnderscore]
def paperScalarL : ℝ :=
  -((n : ℝ) - 1) * ∑ mu : Fin n, ∑ lam : Fin n,
      metricInv γ p.1 mu lam * adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) mu p +
    ∑ nu : Fin n, ∑ rho : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
      metricInv γ p.1 nu rho *
        (partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
          partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
    ((n : ℝ) - 1) * ∑ mu : Fin n, ∑ lam : Fin n,
      partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 mu * adaptedDeriv N f lam p +
    ∑ nu : Fin n, ∑ rho : Fin n, ∑ kap : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
      metricInv γ p.1 nu rho *
        (baseChristoffel γ p.1 kap nu mu * metricMatrix γ p.1 rho kap -
          baseChristoffel γ p.1 kap nu rho * metricMatrix γ p.1 mu kap) *
        metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
    ((n : ℝ) - 1) * ∑ mu : Fin n, ∑ kap : Fin n, ∑ lam : Fin n,
      baseChristoffel γ p.1 mu kap mu * metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
    ∑ nu : Fin n, ∑ rho : Fin n, ∑ c : Fin n,
      metricInv γ p.1 nu rho * nonlinIntegrability N p c rho nu * vertPartial f c p

/-- Definitional formula for `paperScalarL`. -/
theorem paperScalarL_def :
    paperScalarL γ N f p =
      -((n : ℝ) - 1) * ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 mu lam * adaptedDeriv N (fun q ↦ adaptedDeriv N f lam q) mu p +
        ∑ nu : Fin n, ∑ rho : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 nu rho *
            (partialDeriv (fun z ↦ metricMatrix γ z mu nu) p.1 rho -
              partialDeriv (fun z ↦ metricMatrix γ z rho nu) p.1 mu) *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
        ((n : ℝ) - 1) * ∑ mu : Fin n, ∑ lam : Fin n,
          partialDeriv (fun z ↦ metricInv γ z mu lam) p.1 mu * adaptedDeriv N f lam p +
        ∑ nu : Fin n, ∑ rho : Fin n, ∑ kap : Fin n, ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 nu rho *
            (baseChristoffel γ p.1 kap nu mu * metricMatrix γ p.1 rho kap -
              baseChristoffel γ p.1 kap nu rho * metricMatrix γ p.1 mu kap) *
            metricInv γ p.1 mu lam * adaptedDeriv N f lam p -
        ((n : ℝ) - 1) * ∑ mu : Fin n, ∑ kap : Fin n, ∑ lam : Fin n,
          baseChristoffel γ p.1 mu kap mu * metricInv γ p.1 kap lam * adaptedDeriv N f lam p +
        ∑ nu : Fin n, ∑ rho : Fin n, ∑ c : Fin n,
          metricInv γ p.1 nu rho * nonlinIntegrability N p c rho nu * vertPartial f c p := by rfl

/-- Paper's stated quadratic horizontal scalar piece `M` (Eq. (271)). -/
@[nolint defsWithUnderscore]
def paperScalarM : ℝ :=
  Real.exp (-f p) / 4 * ((n : ℝ) - 1) *
    ∑ mu : Fin n, ∑ lam : Fin n,
      metricInv γ p.1 mu lam * adaptedDeriv N f mu p * adaptedDeriv N f lam p

/-- Definitional formula for `paperScalarM`. -/
theorem paperScalarM_def :
    paperScalarM γ N f p =
      Real.exp (-f p) / 4 * ((n : ℝ) - 1) *
        ∑ mu : Fin n, ∑ lam : Fin n,
          metricInv γ p.1 mu lam * adaptedDeriv N f mu p * adaptedDeriv N f lam p := by rfl

/-- Paper's stated auxiliary vertical scalar `S̃` (Eq. (283)). -/
@[nolint defsWithUnderscore]
def paperVertScalarSTilde : ℝ :=
  3⁻¹ * (-2 * ((n : ℝ) - 1) * vertLaplacianF γ f p + ((n : ℝ) - 1) * vertGradSqF γ f p)

/-- Definitional formula for `paperVertScalarSTilde`. -/
theorem paperVertScalarSTilde_def :
    paperVertScalarSTilde γ f p =
      3⁻¹ * (-2 * ((n : ℝ) - 1) * vertLaplacianF γ f p +
        ((n : ℝ) - 1) * vertGradSqF γ f p) := by rfl

/-- Paper's stated vertical scalar curvature `S = (3/4) e^{-f} S̃` (Eq. (279)). -/
@[nolint defsWithUnderscore]
def paperVertScalarS : ℝ :=
  3 / 4 * Real.exp (-f p) * paperVertScalarSTilde γ f p

/-- Definitional formula for `paperVertScalarS`. -/
theorem paperVertScalarS_def :
    paperVertScalarS γ f p = 3 / 4 * Real.exp (-f p) * paperVertScalarSTilde γ f p := by rfl

/-- Simplified evaluation of `paperVertScalarS` in terms of `vertLaplacianF` and
`vertGradSqF`. -/
theorem paperVertScalarS_eq :
    paperVertScalarS γ f p =
      Real.exp (-f p) *
        (-(((n : ℝ) - 1) / 2) * vertLaplacianF γ f p +
          (((n : ℝ) - 1) / 4) * vertGradSqF γ f p) := by
  rw [paperVertScalarS_def, paperVertScalarSTilde_def]; ring

end PaperFormulas

end Papers.arxiv_2308_13308
