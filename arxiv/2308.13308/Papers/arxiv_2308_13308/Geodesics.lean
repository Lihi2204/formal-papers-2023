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

import Papers.arxiv_2308_13308.AdaptedCalculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Geodesic Spray, Vertical Metric Tensor, and Riemannian Reduction

Formalizes Section 3 of *Anisotropic Conformal Dark Gravity on the Lorentz
Tangent Bundle Spacetime* (`arXiv:2308.13308v1`): the absolute energy `absEnergy`, the vertical
Hessian metric `geodMetricTilde`, its matrix inverse `geodMetricTildeInv` compared with the
raised-index tensor `paperGeodMetricTildeRaised`, the geodesic spray coefficients `sprayCoeff`, the
Riemannian and generalized-Lagrange conformal parts `riemConformalGeodPart`,
`trueLagrangeGeodPart`, and `raisedLagrangeGeodPart`, the bundle geodesic equation
`IsBundleGeodesic`, and the Riemannian reduction when the conformal factor depends only on the
base coordinates.

## Main declarations

* `absEnergy`, `absEnergy_eq_conformalMetricMatrix`, `geodMetricTilde`, `geodMetricTilde_eq`,
  `geodMetricTilde_comm`.
* `geodMetricTildeMatrix`, `geodMetricTildeInv`, `paperGeodMetricTildeRaised`,
  `sigmaVertGrad`, `sigmaVertHess`, `paperGeodMetricTildeRaised_eq`,
  `paperGeodMetricTildeRaised_eq_sigmaVert`, `geodMetricTilde_eq_of_vertDeriv_zero`,
  `geodMetricTildeInv_eq_of_vertDeriv_zero`, `paperGeodMetricTildeRaised_eq_inv_of_vertDeriv_zero`.
* `sprayBracket`, `sprayBracket_eq`, `sprayCoeff`, `repairedRaisedSprayCoeff`,
  `riemConformalGeodPart`, `baseChristoffelFirstKind`,
  `sum_metricInv_mul_baseChristoffelFirstKind`, `trueLagrangeGeodPart`, `raisedLagrangeGeodPart`,
  `sprayCoeff_eq_decomp`, `repairedRaisedSprayCoeff_eq_decomp`.
* `IsBundleGeodesic`, `IsBundleGeodesicOn`, `trueLagrangeGeodPart_eq_zero_of_vertDeriv_zero`,
  `trueLagrangeGeodPart_baseOnly`, `sprayCoeff_baseOnly`,
  `isBundleGeodesic_iff_riem_of_baseOnly`, `isBundleGeodesicOn_iff_riem_of_baseOnly`.

## Source correspondence

* `apssamp.tex` (Sec. 3, Eqs. (308)--(347)): absolute energy, vertical Hessian metric,
  inverse/raised-index comparison, geodesic spray, conformal parts `r^a` and `l^a`, geodesic ODE,
  and Riemannian reduction when `σ = σ(x)`.

## Formalization Notes

* Eq. (316) defines `\tilde{g}^{ab}` by raising indices of `\tilde{g}_{cd}` with `g^{ac} g^{db}`,
  which agrees with `geodMetricTildeInv` when vertical derivatives of `f` vanish but differs in
  general when `f` depends on `y`; moreover Eq. (316) divides by `σ^3` and `σ^2` assuming
  `γ`-raised `σ^{ab}, σ^a`, whereas Eqs. (324) and (341) use `g`-raised `σ^{ab}, σ^a`.
* Eq. (325) has `+ δ^μ_b (E/σ) σ_μ` where differentiating `-∂_b E` gives `- (E/σ) ∂_b σ`.
* Eq. (341) for `l^a` omits a factor of `2` in `2 σ γ_{bcμ} y^c y^μ`, repeats the `+` sign
  erratum from Eq. (325), and omits `1/2` and `σ` factors in the trailing terms.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology
open scoped ContDiff

section PrivateHelpers

variable {n : ℕ}

private def quadForm (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, M a b * w a * w b

private lemma differentiableAt_quadForm (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (quadForm M) w := by
  refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ ?_
  exact ((differentiableAt_const (M a b)).mul
    (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt).mul
    (EuclideanSpace.proj (𝕜 := ℝ) b).differentiableAt

private lemma fderiv_quadForm_apply (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (w : EuclideanSpace ℝ (Fin n)) (c : Fin n) :
    fderiv ℝ (quadForm M) w (EuclideanSpace.single c 1) = 2 * ∑ a : Fin n, M a c * w a := by
  have hd (a b : Fin n) :
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ M a b * u a * u b)
        ((M a b * w a) • EuclideanSpace.proj (𝕜 := ℝ) b +
          w b • (M a b • EuclideanSpace.proj (𝕜 := ℝ) a)) w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_mul (M a b)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt
  have hsum : HasFDerivAt (quadForm M)
      (∑ a : Fin n, ∑ b : Fin n,
        ((M a b * w a) • EuclideanSpace.proj (𝕜 := ℝ) b +
          w b • (M a b • EuclideanSpace.proj (𝕜 := ℝ) a))) w :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ hd a b
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hswap : (∑ x : Fin n, ∑ x_1 : Fin n, if x = c then w x_1 * M x x_1 else 0) =
      ∑ x_1 : Fin n, w x_1 * M c x_1 := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsym : (∑ x : Fin n, w x * M c x) = ∑ a : Fin n, M a c * w a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hca : M c a = M a c := by
      have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N a c) hM.eq
      simpa [Matrix.transpose_apply] using h
    rw [hca, mul_comm]
  rw [hswap, hsym]; ring

private lemma differentiableAt_linForm (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ a : Fin n, M a c * u a) w :=
  DifferentiableAt.fun_sum fun a _ ↦
    (differentiableAt_const (M a c)).mul (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt

private lemma fderiv_linForm_apply (M : Matrix (Fin n) (Fin n) ℝ) (c d : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ a : Fin n, M a c * u a) w
        (EuclideanSpace.single d 1) = M d c := by
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ a : Fin n, M a c * u a)
      (∑ a : Fin n, M a c • EuclideanSpace.proj (𝕜 := ℝ) a) w :=
    HasFDerivAt.fun_sum fun a _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_mul (M a c)
  rw [hsum.fderiv]
  simp [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]

private lemma differentiableAt_slice_left
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ (x, y)) :
    DifferentiableAt ℝ (fun z ↦ ψ (z, y)) x :=
  (hψ.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).differentiableAt

private lemma differentiableAt_slice_right
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ (x, y)) :
    DifferentiableAt ℝ (fun w ↦ ψ (x, w)) y :=
  (hψ.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).differentiableAt

private lemma differentiableAt_vertPartial_slice
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffAt ℝ 2 (fun w ↦ ψ (p.1, w)) p.2) (c : Fin n) :
    DifferentiableAt ℝ (fun w ↦ vertPartial ψ c (p.1, w)) p.2 := by
  have hd_fd := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun w ↦ vertPartial ψ c (p.1, w)) =
      fun w ↦ fderiv ℝ (fun u ↦ ψ (p.1, u)) w (EuclideanSpace.single c 1) := by
    ext w; exact vertPartial_apply ψ c (p.1, w)
  rw [heq]; exact hd_fd.clm_apply (differentiableAt_const _)

private lemma vertPartial_vertPartial_comm_slice
    {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffAt ℝ 2 (fun w ↦ ψ (p.1, w)) p.2) (c d : Fin n) :
    vertPartial (vertPartial ψ c) d p = vertPartial (vertPartial ψ d) c p := by
  have hd_fd := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 (a b : Fin n) :
      vertPartial (vertPartial ψ a) b p =
        fderiv ℝ (fderiv ℝ (fun w ↦ ψ (p.1, w))) p.2
          (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    have heq : (fun w ↦ vertPartial ψ a (p.1, w)) =
        fun w ↦ fderiv ℝ (fun u ↦ ψ (p.1, u)) w (EuclideanSpace.single a 1) := by
      ext w; exact vertPartial_apply ψ a (p.1, w)
    rw [vertPartial_apply, heq,
      (hd_fd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a 1) p.2)).fderiv]
    simp [ContinuousLinearMap.flip_apply]
  rw [h1 c d, h1 d c]; exact (hψ.isSymmSndFDerivAt (by simp)).eq _ _

private lemma partialDeriv_metricMatrix_diffAt
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : DifferentiableAt ℝ γ x) (c d : Fin n) :
    DifferentiableAt ℝ (fun z ↦ metricMatrix γ z c d) x := by
  have hfun : (fun z ↦ metricMatrix γ z c d) =
      fun z ↦ γ z (EuclideanSpace.single c 1) (EuclideanSpace.single d 1) := by
    ext z; exact metricMatrix_apply γ z c d
  rw [hfun]; exact (hγ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)

private lemma partialDeriv_metricMatrix_symm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm)
    (mu : Fin n) :
    (Matrix.of fun c d ↦
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) x mu).IsSymm := by
  ext c d
  simp only [Matrix.transpose_apply, Matrix.of_apply, FinslerGeometry.partialDeriv_apply]
  have heq : (fun z ↦ metricMatrix γ z d c) =ᶠ[𝓝 x] fun z ↦ metricMatrix γ z c d :=
    hsymm.mono fun z hz ↦ metricMatrix_comm hz d c
  rw [heq.fderiv_eq]

private lemma vertPartial_sigmaFactor_slice
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (fun u ↦ f (x, u)) w) (c : Fin n) :
    vertPartial (sigmaFactor f) c (x, w) =
      sigmaFactor f (x, w) * fderiv ℝ (fun u ↦ f (x, u)) w (EuclideanSpace.single c 1) := by
  have hfun : (fun u ↦ sigmaFactor f (x, u)) = Real.exp ∘ fun u ↦ f (x, u) := by
    ext u; exact sigmaFactor_def f (x, u)
  rw [vertPartial_apply, hfun, ((Real.hasDerivAt_exp _).comp_hasFDerivAt w hf.hasFDerivAt).fderiv]
  simp only [smul_apply, smul_eq_mul, sigmaFactor_def]

end PrivateHelpers

/-! ### 1. Absolute Energy and Vertical Metric Tensor -/

section VerticalMetric

variable {n : ℕ}

/-- Absolute energy `ℰ(x, y) = σ(x, y) ∑_{a, b} γ_{ab}(x) y^a y^b`. -/
@[nolint defsWithUnderscore]
def absEnergy
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  sigmaFactor f p * ∑ a : Fin n, ∑ b : Fin n, metricMatrix γ p.1 a b * p.2 a * p.2 b

/-- Definitional formula for `absEnergy`. -/
theorem absEnergy_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    absEnergy γ f p =
      sigmaFactor f p * ∑ a : Fin n, ∑ b : Fin n, metricMatrix γ p.1 a b * p.2 a * p.2 b := by
  rfl

/-- Expressing `absEnergy` in terms of `conformalMetricMatrix`. -/
theorem absEnergy_eq_conformalMetricMatrix
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    absEnergy γ f p =
      ∑ a : Fin n, ∑ b : Fin n, conformalMetricMatrix γ f p a b * p.2 a * p.2 b := by
  rw [absEnergy_def, sigmaFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [conformalMetricMatrix_apply]; ring

/-- Vertical Hessian metric tensor `g̃_{cd} = 2⁻¹ ∂̄_c ∂̄_d ℰ`. -/
@[nolint defsWithUnderscore]
def geodMetricTilde
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c d : Fin n) : ℝ :=
  2⁻¹ * vertPartial (vertPartial (absEnergy γ f) c) d p

/-- Definitional formula for `geodMetricTilde`. -/
theorem geodMetricTilde_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c d : Fin n) :
    geodMetricTilde γ f p c d =
      2⁻¹ * vertPartial (vertPartial (absEnergy γ f) c) d p := by rfl

/-- Expanded formula for `geodMetricTilde` in terms of vertical derivatives of `sigmaFactor`. -/
theorem geodMetricTilde_eq
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (c d : Fin n) :
    geodMetricTilde γ f p c d =
      (absEnergy γ f p / (2 * sigmaFactor f p)) *
          vertPartial (vertPartial (sigmaFactor f) c) d p +
        (∑ a : Fin n, metricMatrix γ p.1 a d * p.2 a) * vertPartial (sigmaFactor f) c p +
        (∑ a : Fin n, metricMatrix γ p.1 a c * p.2 a) * vertPartial (sigmaFactor f) d p +
        metricMatrix γ p.1 c d * sigmaFactor f p := by
  let M := metricMatrix γ p.1
  have hMsym : M.IsSymm := metricMatrix_isSymm hsymm
  let σ := sigmaFactor f
  have hσ2 : ContDiffAt ℝ 2 (fun w ↦ σ (p.1, w)) p.2 := by
    have hfun : (fun w ↦ σ (p.1, w)) = Real.exp ∘ fun w ↦ f (p.1, w) := by
      ext w; exact sigmaFactor_def f (p.1, w)
    rw [hfun]; exact Real.contDiff_exp.contDiffAt.comp p.2 hf
  have hσ_nhds := hσ2.eventually_differentiableAt one_le_two
  have hV_eq : (fun w ↦ vertPartial (absEnergy γ f) c (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ vertPartial σ c (p.1, w) * quadForm M w +
        σ (p.1, w) * (2 * ∑ a : Fin n, M a c * w a) := by
    refine hσ_nhds.mono fun w hw ↦ ?_
    dsimp only
    have hfun : (fun u ↦ absEnergy γ f (p.1, u)) = fun u ↦ σ (p.1, u) * quadForm M u := rfl
    have hmul := hw.hasFDerivAt.fun_mul (differentiableAt_quadForm M w).hasFDerivAt
    rw [vertPartial_apply, hfun, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_quadForm_apply M hMsym w c]
    have hVc : fderiv ℝ (fun u ↦ σ (p.1, u)) w (EuclideanSpace.single c 1) =
        vertPartial σ c (p.1, w) := by rw [vertPartial_apply]
    rw [hVc]; ring
  have hd_sum := ((differentiableAt_vertPartial_slice hσ2 c).hasFDerivAt.fun_mul
      (differentiableAt_quadForm M p.2).hasFDerivAt).fun_add
    (hσ_nhds.self_of_nhds.hasFDerivAt.fun_mul
      ((differentiableAt_linForm M c p.2).const_mul 2).hasFDerivAt)
  have hvert2 : vertPartial (vertPartial (absEnergy γ f) c) d p =
      vertPartial (vertPartial σ c) d p * quadForm M p.2 +
        vertPartial σ c p * (2 * ∑ a : Fin n, M a d * p.2 a) +
        vertPartial σ d p * (2 * ∑ a : Fin n, M a c * p.2 a) +
        σ p * (2 * M d c) := by
    rw [vertPartial_apply, hV_eq.fderiv_eq, hd_sum.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h4_val : fderiv ℝ (fun w ↦ 2 * ∑ a : Fin n, M a c * w a) p.2
        (EuclideanSpace.single d 1) = 2 * M d c := by
      rw [((differentiableAt_linForm M c p.2).hasFDerivAt.const_mul 2).fderiv]
      simp [fderiv_linForm_apply M c d p.2]
    have hV1 : fderiv ℝ (fun w ↦ vertPartial σ c (p.1, w)) p.2 (EuclideanSpace.single d 1) =
        vertPartial (vertPartial σ c) d p := by rw [vertPartial_apply]
    have hV2 : fderiv ℝ (fun w ↦ σ (p.1, w)) p.2 (EuclideanSpace.single d 1) =
        vertPartial σ d p := by rw [vertPartial_apply]
    rw [fderiv_quadForm_apply M hMsym p.2 d, h4_val, hV1, hV2]; ring
  have hMdc : M d c = M c d := metricMatrix_comm hsymm d c
  have hE : absEnergy γ f p = σ p * quadForm M p.2 := rfl
  have hσ_ne : σ p ≠ 0 := sigmaFactor_ne_zero f p
  rw [geodMetricTilde_def, hvert2, hMdc, hE]
  simp only [M, σ]; field_simp

/-- Symmetry of `geodMetricTilde` in its vertical indices. -/
theorem geodMetricTilde_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) (c d : Fin n) :
    geodMetricTilde γ f p c d = geodMetricTilde γ f p d c := by
  have hE : ContDiffAt ℝ 2 (fun w ↦ absEnergy γ f (p.1, w)) p.2 := by
    have hfun : (fun w ↦ absEnergy γ f (p.1, w)) =
        fun w ↦ Real.exp (f (p.1, w)) * quadForm (metricMatrix γ p.1) w := by
      ext w; simp only [absEnergy_def, sigmaFactor_def, quadForm]
    rw [hfun]
    refine (Real.contDiff_exp.contDiffAt.comp p.2 hf).mul
      (ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ ?_)
    exact (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt).mul
      (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt
  rw [geodMetricTilde_def, geodMetricTilde_def, vertPartial_vertPartial_comm_slice hE c d]

end VerticalMetric

/-! ### 2. True Inverse Metric Tensor vs. Raised-Index Formula -/

section InverseAndRaised

variable {n : ℕ}

/-- Matrix representation of `geodMetricTilde γ f p`. -/
@[nolint defsWithUnderscore]
def geodMetricTildeMatrix
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun c d ↦ geodMetricTilde γ f p c d

/-- Definitional formula for `geodMetricTildeMatrix`. -/
theorem geodMetricTildeMatrix_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    geodMetricTildeMatrix γ f p = Matrix.of fun c d ↦ geodMetricTilde γ f p c d := by rfl

/-- Entrywise evaluation of `geodMetricTildeMatrix`. -/
@[simp]
theorem geodMetricTildeMatrix_apply
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c d : Fin n) :
    geodMetricTildeMatrix γ f p c d = geodMetricTilde γ f p c d := by rfl

/-- True matrix inverse `(geodMetricTildeMatrix γ f p)⁻¹`. -/
@[nolint defsWithUnderscore]
def geodMetricTildeInv
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (geodMetricTildeMatrix γ f p)⁻¹

/-- Definitional formula for `geodMetricTildeInv`. -/
theorem geodMetricTildeInv_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    geodMetricTildeInv γ f p = (geodMetricTildeMatrix γ f p)⁻¹ := by rfl

/-- Index-raised tensor `g^{ac} g^{db} g̃_{cd}`. -/
@[nolint defsWithUnderscore]
def paperGeodMetricTildeRaised
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b : Fin n) : ℝ :=
  ∑ c : Fin n, ∑ d : Fin n,
    conformalMetricInv γ f p a c * conformalMetricInv γ f p d b * geodMetricTilde γ f p c d

/-- Definitional formula for `paperGeodMetricTildeRaised`. -/
theorem paperGeodMetricTildeRaised_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    paperGeodMetricTildeRaised γ f p a b =
      ∑ c : Fin n, ∑ d : Fin n,
        conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
          geodMetricTilde γ f p c d := by rfl

/-- Vertical conformal gradient `σ^a = ∑ b, g^{ab} ∂̄_b σ`. -/
@[nolint defsWithUnderscore]
def sigmaVertGrad
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  ∑ b : Fin n, conformalMetricInv γ f p a b * vertPartial (sigmaFactor f) b p

/-- Definitional formula for `sigmaVertGrad`. -/
theorem sigmaVertGrad_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    sigmaVertGrad γ f p a =
      ∑ b : Fin n, conformalMetricInv γ f p a b * vertPartial (sigmaFactor f) b p := by rfl

/-- Vertical conformal Hessian `σ^{ab} = ∑ c d, g^{ac} g^{db} ∂̄_c ∂̄_d σ`. -/
@[nolint defsWithUnderscore]
def sigmaVertHess
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b : Fin n) : ℝ :=
  ∑ c : Fin n, ∑ d : Fin n,
    conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
      vertPartial (vertPartial (sigmaFactor f) c) d p

/-- Definitional formula for `sigmaVertHess`. -/
theorem sigmaVertHess_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    sigmaVertHess γ f p a b =
      ∑ c : Fin n, ∑ d : Fin n,
        conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
          vertPartial (vertPartial (sigmaFactor f) c) d p := by rfl

/-- Expansion of `paperGeodMetricTildeRaised` in terms of `sigmaVertHess` and `sigmaVertGrad`. -/
theorem paperGeodMetricTildeRaised_eq_sigmaVert
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (a b : Fin n) :
    paperGeodMetricTildeRaised γ f p a b =
      (sigmaFactor f p)⁻¹ *
        ((absEnergy γ f p / 2) * sigmaVertHess γ f p a b +
          p.2 a * sigmaVertGrad γ f p b + p.2 b * sigmaVertGrad γ f p a +
          metricInv γ p.1 a b) := by
  have hexp_inv : Real.exp (-f p) = (sigmaFactor f p)⁻¹ := by rw [sigmaFactor_def, Real.exp_neg]
  have hσ_ne : sigmaFactor f p ≠ 0 := sigmaFactor_ne_zero f p
  have hcol (i : Fin n) :
      (∑ d : Fin n, conformalMetricInv γ f p d i * ∑ k : Fin n, metricMatrix γ p.1 k d * p.2 k) =
        (sigmaFactor f p)⁻¹ * p.2 i := by
    calc _ = (sigmaFactor f p)⁻¹ * ∑ k : Fin n,
            p.2 k * ∑ d : Fin n, metricMatrix γ p.1 k d * metricInv γ p.1 d i := by
          simp_rw [conformalMetricInv_apply, hexp_inv, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
      _ = (sigmaFactor f p)⁻¹ * p.2 i := by
          simp_rw [sum_metricMatrix_mul_metricInv hnd, mul_ite, mul_one, mul_zero]; simp
  have hrow (i : Fin n) :
      (∑ c : Fin n, conformalMetricInv γ f p i c * ∑ k : Fin n, metricMatrix γ p.1 k c * p.2 k) =
        (sigmaFactor f p)⁻¹ * p.2 i := by
    calc _ = (sigmaFactor f p)⁻¹ * ∑ k : Fin n,
            p.2 k * ∑ c : Fin n, metricInv γ p.1 i c * metricMatrix γ p.1 c k := by
          simp_rw [conformalMetricInv_apply, hexp_inv, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [metricMatrix_comm hsymm k c]; ring
      _ = (sigmaFactor f p)⁻¹ * p.2 i := by
          simp_rw [sum_metricInv_mul_metricMatrix hnd, mul_ite, mul_one, mul_zero]; simp
  have ht2 :
      (∑ c : Fin n, ∑ d : Fin n, conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
        ((∑ k : Fin n, metricMatrix γ p.1 k d * p.2 k) * vertPartial (sigmaFactor f) c p)) =
        (sigmaFactor f p)⁻¹ * p.2 b * sigmaVertGrad γ f p a := by
    calc _ = (∑ c : Fin n, conformalMetricInv γ f p a c * vertPartial (sigmaFactor f) c p) *
          ∑ d : Fin n, conformalMetricInv γ f p d b *
            ∑ k : Fin n, metricMatrix γ p.1 k d * p.2 k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      _ = (sigmaFactor f p)⁻¹ * p.2 b * sigmaVertGrad γ f p a := by
          rw [hcol b, ← sigmaVertGrad_def]; ring
  have ht3 :
      (∑ c : Fin n, ∑ d : Fin n, conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
        ((∑ k : Fin n, metricMatrix γ p.1 k c * p.2 k) * vertPartial (sigmaFactor f) d p)) =
        (sigmaFactor f p)⁻¹ * p.2 a * sigmaVertGrad γ f p b := by
    calc _ = (∑ d : Fin n, conformalMetricInv γ f p b d * vertPartial (sigmaFactor f) d p) *
          ∑ c : Fin n, conformalMetricInv γ f p a c *
            ∑ k : Fin n, metricMatrix γ p.1 k c * p.2 k := by
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [conformalMetricInv_apply, metricInv_comm hsymm d b]; ring
      _ = (sigmaFactor f p)⁻¹ * p.2 a * sigmaVertGrad γ f p b := by
          rw [hrow a, ← sigmaVertGrad_def]; ring
  have ht4 :
      (∑ c : Fin n, ∑ d : Fin n, conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
        (metricMatrix γ p.1 c d * sigmaFactor f p)) =
        (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b := by
    calc _ = (sigmaFactor f p)⁻¹ * (sigmaFactor f p)⁻¹ * sigmaFactor f p *
          ∑ c : Fin n, metricInv γ p.1 a c *
            ∑ d : Fin n, metricMatrix γ p.1 c d * metricInv γ p.1 d b := by
          simp only [conformalMetricInv_apply, hexp_inv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
      _ = (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b := by
          simp_rw [sum_metricMatrix_mul_metricInv hnd, mul_ite, mul_one, mul_zero]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; field_simp
  have ht1 :
      (∑ c : Fin n, ∑ d : Fin n, conformalMetricInv γ f p a c * conformalMetricInv γ f p d b *
        ((absEnergy γ f p / (2 * sigmaFactor f p)) *
          vertPartial (vertPartial (sigmaFactor f) c) d p)) =
        (absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b := by
    rw [sigmaVertHess_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [paperGeodMetricTildeRaised_def]
  simp_rw [geodMetricTilde_eq hf hsymm, mul_add, Finset.sum_add_distrib]
  rw [ht1, ht2, ht3, ht4]; field_simp; ring

/-- Expansion of `paperGeodMetricTildeRaised` with explicit `sigmaFactor` denominators. -/
theorem paperGeodMetricTildeRaised_eq
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (a b : Fin n) :
    paperGeodMetricTildeRaised γ f p a b =
      (absEnergy γ f p / (2 * sigmaFactor f p ^ 3)) *
          (∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c * metricInv γ p.1 d b *
            vertPartial (vertPartial (sigmaFactor f) c) d p) +
        p.2 a * ((∑ d : Fin n, metricInv γ p.1 b d * vertPartial (sigmaFactor f) d p) /
          sigmaFactor f p ^ 2) +
        p.2 b * ((∑ c : Fin n, metricInv γ p.1 a c * vertPartial (sigmaFactor f) c p) /
          sigmaFactor f p ^ 2) +
        metricInv γ p.1 a b / sigmaFactor f p := by
  have hexp_inv : Real.exp (-f p) = (sigmaFactor f p)⁻¹ := by rw [sigmaFactor_def, Real.exp_neg]
  have hσ_ne : sigmaFactor f p ≠ 0 := sigmaFactor_ne_zero f p
  have hgrad (x : Fin n) :
      sigmaVertGrad γ f p x =
        (sigmaFactor f p)⁻¹ *
          ∑ c : Fin n, metricInv γ p.1 x c * vertPartial (sigmaFactor f) c p := by
    rw [sigmaVertGrad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [conformalMetricInv_apply, hexp_inv, mul_assoc]
  have hhess :
      sigmaVertHess γ f p a b =
        (sigmaFactor f p)⁻¹ ^ 2 *
          ∑ c : Fin n, ∑ d : Fin n, metricInv γ p.1 a c * metricInv γ p.1 d b *
            vertPartial (vertPartial (sigmaFactor f) c) d p := by
    rw [sigmaVertHess_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [conformalMetricInv_apply, conformalMetricInv_apply, hexp_inv]; ring
  rw [paperGeodMetricTildeRaised_eq_sigmaVert hf hsymm hnd, hhess, hgrad a, hgrad b]; field_simp

private lemma vertPartial_sigmaFactor_eq_zero
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvert2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0) (c d : Fin n) :
    vertPartial (sigmaFactor f) c p = 0 ∧
      vertPartial (vertPartial (sigmaFactor f) c) d p = 0 := by
  have hf_nhds := hf.eventually_differentiableAt one_le_two
  have h1 : vertPartial (sigmaFactor f) c p = 0 := by
    rw [vertPartial_sigmaFactor_slice hf_nhds.self_of_nhds c]
    have hc : fderiv ℝ (fun u ↦ f (p.1, u)) p.2 (EuclideanSpace.single c 1) = 0 := by
      rw [← vertPartial_apply]; exact hvert1 c
    rw [hc, mul_zero]
  refine ⟨h1, ?_⟩
  have hV_eq : (fun w ↦ vertPartial (sigmaFactor f) c (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ sigmaFactor f (p.1, w) * vertPartial f c (p.1, w) :=
    hf_nhds.mono fun w hw ↦ by
      dsimp only; rw [vertPartial_sigmaFactor_slice hw c, vertPartial_apply]
  have hσ_diff : DifferentiableAt ℝ (fun w ↦ sigmaFactor f (p.1, w)) p.2 := by
    have hfun : (fun w ↦ sigmaFactor f (p.1, w)) = Real.exp ∘ fun w ↦ f (p.1, w) := by
      ext w; exact sigmaFactor_def f (p.1, w)
    rw [hfun]; exact (Real.contDiff_exp.contDiffAt.comp p.2 hf).differentiableAt (by norm_num)
  rw [vertPartial_apply, hV_eq.fderiv_eq,
    (hσ_diff.hasFDerivAt.fun_mul (differentiableAt_vertPartial_slice hf c).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hVcd : fderiv ℝ (fun w ↦ vertPartial f c (p.1, w)) p.2 (EuclideanSpace.single d 1) =
      vertPartial (vertPartial f c) d p := by rw [vertPartial_apply]
  have hσd : fderiv ℝ (fun w ↦ sigmaFactor f (p.1, w)) p.2 (EuclideanSpace.single d 1) =
      vertPartial (sigmaFactor f) d p := by rw [vertPartial_apply]
  rw [hVcd, hσd, hvert1 c, hvert2 c d, mul_zero, zero_mul, add_zero]

/-- When first and second vertical derivatives of `f` vanish at `p`, `geodMetricTilde` equals
`conformalMetricMatrix`. -/
theorem geodMetricTilde_eq_of_vertDeriv_zero
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvert2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0) (c d : Fin n) :
    geodMetricTilde γ f p c d = sigmaFactor f p * metricMatrix γ p.1 c d := by
  obtain ⟨hc1, hcd⟩ := vertPartial_sigmaFactor_eq_zero hf hvert1 hvert2 c d
  obtain ⟨hd1, _⟩ := vertPartial_sigmaFactor_eq_zero hf hvert1 hvert2 d c
  rw [geodMetricTilde_eq hf hsymm, hcd, hc1, hd1]; ring

/-- When first and second vertical derivatives of `f` vanish at `p`, `geodMetricTildeInv` equals
`conformalMetricInv`. -/
theorem geodMetricTildeInv_eq_of_vertDeriv_zero
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvert2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0) (a b : Fin n) :
    geodMetricTildeInv γ f p a b = conformalMetricInv γ f p a b := by
  have hmat : geodMetricTildeMatrix γ f p = conformalMetricMatrix γ f p := by
    ext c d; rw [geodMetricTildeMatrix_apply, conformalMetricMatrix_apply, ← sigmaFactor_def]
    exact geodMetricTilde_eq_of_vertDeriv_zero hf hsymm hvert1 hvert2 c d
  have hleft : conformalMetricInv γ f p * geodMetricTildeMatrix γ f p = 1 := by
    rw [hmat]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    exact sum_conformalMetricInv_mul_conformalMetricMatrix f hnd i j
  rw [geodMetricTildeInv_def, Matrix.inv_eq_left_inv hleft]

/-- When first and second vertical derivatives of `f` vanish at `p`, `paperGeodMetricTildeRaised`
agrees with the true matrix inverse `geodMetricTildeInv`. -/
theorem paperGeodMetricTildeRaised_eq_inv_of_vertDeriv_zero
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvert2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0) (a b : Fin n) :
    paperGeodMetricTildeRaised γ f p a b = geodMetricTildeInv γ f p a b := by
  rw [geodMetricTildeInv_eq_of_vertDeriv_zero hf hsymm hnd hvert1 hvert2,
    paperGeodMetricTildeRaised_eq hf hsymm hnd]
  have hσ1 (x : Fin n) : vertPartial (sigmaFactor f) x p = 0 :=
    (vertPartial_sigmaFactor_eq_zero hf hvert1 hvert2 x x).1
  have hσ2 (c d : Fin n) : vertPartial (vertPartial (sigmaFactor f) c) d p = 0 :=
    (vertPartial_sigmaFactor_eq_zero hf hvert1 hvert2 c d).2
  simp only [hσ1, hσ2, mul_zero, Finset.sum_const_zero, zero_div, add_zero, zero_add]
  rw [conformalMetricInv_apply, sigmaFactor_def, Real.exp_neg]; ring

end InverseAndRaised

/-! ### 3. Spray Coefficients, Conformal Parts, and Geodesic Equations -/

section GeodesicSpray

variable {n : ℕ}

/-- Spray bracket `∑ μ, y^μ ∂̄_b ∂_μ ℰ - ∂_b ℰ`. -/
@[nolint defsWithUnderscore]
def sprayBracket
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b : Fin n) : ℝ :=
  ∑ mu : Fin n, p.2 mu * vertPartial (horizPartial (absEnergy γ f) mu) b p -
    horizPartial (absEnergy γ f) b p

/-- Definitional formula for `sprayBracket`. -/
theorem sprayBracket_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (b : Fin n) :
    sprayBracket γ f p b =
      ∑ mu : Fin n, p.2 mu * vertPartial (horizPartial (absEnergy γ f) mu) b p -
        horizPartial (absEnergy γ f) b p := by rfl

private lemma horizPartial_absEnergy_slice
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (x w : EuclideanSpace ℝ (Fin n)) (hγ : DifferentiableAt ℝ γ x)
    (hf_w : DifferentiableAt ℝ (fun z ↦ f (z, w)) x) (mu : Fin n) :
    horizPartial (absEnergy γ f) mu (x, w) =
      horizPartial (sigmaFactor f) mu (x, w) * quadForm (metricMatrix γ x) w +
        sigmaFactor f (x, w) *
          quadForm (Matrix.of fun c d ↦
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) x mu) w := by
  have hσ_z : DifferentiableAt ℝ (fun z ↦ sigmaFactor f (z, w)) x := by
    have hfun : (fun z ↦ sigmaFactor f (z, w)) = fun z ↦ Real.exp (f (z, w)) := by
      ext z; exact sigmaFactor_def f (z, w)
    rw [hfun]; exact hf_w.exp
  have hQ_z : HasFDerivAt (fun z ↦ quadForm (metricMatrix γ z) w)
      (∑ c : Fin n, ∑ d : Fin n,
        (w c * w d) • fderiv ℝ (fun z ↦ metricMatrix γ z c d) x) x := by
    refine HasFDerivAt.fun_sum fun c _ ↦ HasFDerivAt.fun_sum fun d _ ↦ ?_
    have hmul := ((partialDeriv_metricMatrix_diffAt hγ c d).hasFDerivAt.mul_const
      (w c)).mul_const (w d)
    convert hmul using 1; ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hfun : (fun z ↦ absEnergy γ f (z, w)) =
      fun z ↦ sigmaFactor f (z, w) * quadForm (metricMatrix γ z) w := rfl
  have hmul := hσ_z.hasFDerivAt.fun_mul hQ_z
  simp only [horizPartial_apply]
  rw [hfun, hmul.fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    FinslerGeometry.partialDeriv_apply, quadForm, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Repaired expansion of `sprayBracket` with the `- (E/σ) ∂_b σ` sign correction. -/
theorem sprayBracket_eq
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (b : Fin n) :
    sprayBracket γ f p b =
      vertPartial (sigmaFactor f) b p *
          (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
              p.2 c * p.2 d * p.2 mu) +
        2 * sigmaFactor f p *
          (∑ mu : Fin n, ∑ c : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) p.1 mu *
              p.2 c * p.2 mu) +
        2 * (∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
        (absEnergy γ f p / sigmaFactor f p) *
          (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) -
        sigmaFactor f p *
          (∑ c : Fin n, ∑ d : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 b *
              p.2 c * p.2 d) -
        (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) b p := by
  let σ := sigmaFactor f
  have hσ2 : ContDiffAt ℝ 2 σ p := by
    have hfun : σ = Real.exp ∘ f := by ext q; exact sigmaFactor_def f q
    rw [hfun]; exact Real.contDiff_exp.contDiffAt.comp p hf
  have hf_right : ∀ᶠ w in 𝓝 p.2, DifferentiableAt ℝ f (p.1, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (by simpa [Prod.mk.eta] using hf.eventually_differentiableAt one_le_two)
  have hσ_p : DifferentiableAt ℝ σ p := hσ2.differentiableAt (by norm_num)
  let M₀ := metricMatrix γ p.1
  have hM₀sym : M₀.IsSymm := metricMatrix_isSymm hsymm.self_of_nhds
  let M₁ (mu : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun c d ↦ FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu
  have hM₁sym (mu : Fin n) : (M₁ mu).IsSymm := partialDeriv_metricMatrix_symm hsymm mu
  have hVH (mu : Fin n) :
      vertPartial (horizPartial (absEnergy γ f) mu) b p =
        vertPartial (horizPartial σ mu) b p * quadForm M₀ p.2 +
          horizPartial σ mu p * (2 * ∑ c : Fin n, M₀ b c * p.2 c) +
          vertPartial σ b p * quadForm (M₁ mu) p.2 +
          σ p * (2 * ∑ c : Fin n, M₁ mu b c * p.2 c) := by
    have heq : (fun w ↦ horizPartial (absEnergy γ f) mu (p.1, w)) =ᶠ[𝓝 p.2]
        fun w ↦ horizPartial σ mu (p.1, w) * quadForm M₀ w + σ (p.1, w) * quadForm (M₁ mu) w :=
      hf_right.mono fun w hw ↦
        horizPartial_absEnergy_slice p.1 w hγ (differentiableAt_slice_left hw) mu
    have hd1 := (differentiableAt_slice_right (differentiableAt_horizPartial hσ2 mu)).hasFDerivAt
    have hd := (hd1.fun_mul (differentiableAt_quadForm M₀ p.2).hasFDerivAt).fun_add
      ((differentiableAt_slice_right hσ_p).hasFDerivAt.fun_mul
        (differentiableAt_quadForm (M₁ mu) p.2).hasFDerivAt)
    rw [vertPartial_apply, heq.fderiv_eq, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      fderiv_quadForm_apply M₀ hM₀sym p.2 b, fderiv_quadForm_apply (M₁ mu) (hM₁sym mu) p.2 b]
    have hsym_M₀ : ∀ c : Fin n, M₀ c b = M₀ b c := fun c ↦ metricMatrix_comm hsymm.self_of_nhds c b
    have hsym_M₁ : ∀ c : Fin n, M₁ mu c b = M₁ mu b c := fun c ↦ by
      have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N b c) (hM₁sym mu).eq
      simpa [Matrix.transpose_apply] using h
    have hV1 : fderiv ℝ (fun w ↦ horizPartial σ mu (p.1, w)) p.2 (EuclideanSpace.single b 1) =
        vertPartial (horizPartial σ mu) b p := by rw [vertPartial_apply]
    have hV2 : fderiv ℝ (fun w ↦ σ (p.1, w)) p.2 (EuclideanSpace.single b 1) =
        vertPartial σ b p := by rw [vertPartial_apply]
    simp_rw [hsym_M₀, hsym_M₁, hV1, hV2, Prod.mk.eta]; ring
  have hHb : horizPartial (absEnergy γ f) b p =
      horizPartial σ b p * quadForm M₀ p.2 + σ p * quadForm (M₁ b) p.2 :=
    horizPartial_absEnergy_slice p.1 p.2 hγ (differentiableAt_slice_left hf_right.self_of_nhds) b
  have hQ0 : quadForm M₀ p.2 = absEnergy γ f p / σ p := by
    have hE : absEnergy γ f p = σ p * quadForm M₀ p.2 := rfl
    rw [hE, mul_div_cancel_left₀ _ (sigmaFactor_ne_zero f p)]
  rw [sprayBracket_def]
  simp_rw [hVH, hHb, hQ0, mul_add, Finset.sum_add_distrib]
  have ha :
      (∑ mu : Fin n, p.2 mu * (vertPartial (horizPartial σ mu) b p * (absEnergy γ f p / σ p))) =
        (absEnergy γ f p / σ p) * ∑ mu : Fin n, vertPartial (horizPartial σ mu) b p * p.2 mu := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb :
      (∑ mu : Fin n, p.2 mu * (horizPartial σ mu p * (2 * ∑ c : Fin n, M₀ b c * p.2 c))) =
        2 * ∑ mu : Fin n, ∑ c : Fin n, horizPartial σ mu p * M₀ b c * p.2 c * p.2 mu := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc :
      (∑ mu : Fin n, p.2 mu * (vertPartial σ b p * quadForm (M₁ mu) p.2)) =
        vertPartial σ b p * ∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          M₁ mu c d * p.2 c * p.2 d * p.2 mu := by
    simp_rw [quadForm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd :
      (∑ mu : Fin n, p.2 mu * (σ p * (2 * ∑ c : Fin n, M₁ mu b c * p.2 c))) =
        2 * σ p * ∑ mu : Fin n, ∑ c : Fin n, M₁ mu b c * p.2 c * p.2 mu := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha, hb, hc, hd]
  simp only [M₁, M₀, σ, quadForm, Matrix.of_apply]; ring

/-- True inverse geodesic spray coefficients `G^a = 4⁻¹ ∑ b, g̃^{ab} (y^μ ∂̄_b ∂_μ ℰ - ∂_b ℰ)`. -/
@[nolint defsWithUnderscore]
def sprayCoeff
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  4⁻¹ * ∑ b : Fin n, geodMetricTildeInv γ f p a b * sprayBracket γ f p b

/-- Definitional formula for `sprayCoeff`. -/
theorem sprayCoeff_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    sprayCoeff γ f p a =
      4⁻¹ * ∑ b : Fin n, geodMetricTildeInv γ f p a b * sprayBracket γ f p b := by rfl

/-- Repaired geodesic spray using `paperGeodMetricTildeRaised`. -/
@[nolint defsWithUnderscore]
def repairedRaisedSprayCoeff
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  4⁻¹ * ∑ b : Fin n, paperGeodMetricTildeRaised γ f p a b * sprayBracket γ f p b

/-- Definitional formula for `repairedRaisedSprayCoeff`. -/
theorem repairedRaisedSprayCoeff_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    repairedRaisedSprayCoeff γ f p a =
      4⁻¹ * ∑ b : Fin n, paperGeodMetricTildeRaised γ f p a b * sprayBracket γ f p b := by rfl

/-- Riemannian conformal geodesic contribution `r^a`. -/
@[nolint defsWithUnderscore]
def riemConformalGeodPart
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  (2 * sigmaFactor f p)⁻¹ *
    (2 * (∑ mu : Fin n, horizPartial (sigmaFactor f) mu p * p.2 a * p.2 mu) -
      (absEnergy γ f p / sigmaFactor f p) *
        (∑ beta : Fin n, metricInv γ p.1 a beta * horizPartial (sigmaFactor f) beta p))

/-- Definitional formula for `riemConformalGeodPart`. -/
theorem riemConformalGeodPart_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    riemConformalGeodPart γ f p a =
      (2 * sigmaFactor f p)⁻¹ *
        (2 * (∑ mu : Fin n, horizPartial (sigmaFactor f) mu p * p.2 a * p.2 mu) -
          (absEnergy γ f p / sigmaFactor f p) *
            (∑ beta : Fin n, metricInv γ p.1 a beta * horizPartial (sigmaFactor f) beta p)) := by
  rfl

/-- Christoffel symbol of the first kind `γ_{bcμ} = 2⁻¹ (∂_μ γ_{cb} + ∂_c γ_{μb} - ∂_b γ_{cμ})`. -/
@[nolint defsWithUnderscore]
def baseChristoffelFirstKind
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b c mu : Fin n) : ℝ :=
  2⁻¹ * (FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c b) x mu +
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu b) x c -
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c mu) x b)

/-- Definitional formula for `baseChristoffelFirstKind`. -/
theorem baseChristoffelFirstKind_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b c mu : Fin n) :
    baseChristoffelFirstKind γ x b c mu =
      2⁻¹ * (FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c b) x mu +
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu b) x c -
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c mu) x b) := by rfl

/-- Raising the first index of `baseChristoffelFirstKind` yields `baseChristoffel`. -/
theorem sum_metricInv_mul_baseChristoffelFirstKind
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : DifferentiableAt ℝ γ x)
    (hsymm : (γ x).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate)
    (a c mu : Fin n) :
    ∑ b : Fin n, metricInv γ x a b * baseChristoffelFirstKind γ x b c mu =
      baseChristoffel γ x a c mu := by
  rw [baseChristoffel_eq hγ hsymm hnd a c mu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [baseChristoffelFirstKind_def]; ring

/-- True generalized-Lagrange conformal part `l^a = 2 G^a - γ^a_{μν} y^μ y^ν - r^a`. -/
@[nolint defsWithUnderscore]
def trueLagrangeGeodPart
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  2 * sprayCoeff γ f p a -
    ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu -
    riemConformalGeodPart γ f p a

/-- Definitional formula for `trueLagrangeGeodPart`. -/
theorem trueLagrangeGeodPart_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    trueLagrangeGeodPart γ f p a =
      2 * sprayCoeff γ f p a -
        ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu -
        riemConformalGeodPart γ f p a := by rfl

/-- Repaired raised-index generalized-Lagrange conformal part `l^a_raised`. -/
@[nolint defsWithUnderscore]
def raisedLagrangeGeodPart
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  2⁻¹ * ∑ b : Fin n,
      ((absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b +
        p.2 a * (sigmaVertGrad γ f p b / sigmaFactor f p) +
        p.2 b * (sigmaVertGrad γ f p a / sigmaFactor f p)) *
        sprayBracket γ f p b +
    2⁻¹ * sigmaVertGrad γ f p a *
      (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
          p.2 c * p.2 d * p.2 mu) +
    2⁻¹ * (absEnergy γ f p / sigmaFactor f p) *
      ∑ mu : Fin n,
        (∑ b : Fin n, conformalMetricInv γ f p a b *
          vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu

/-- Definitional formula for `raisedLagrangeGeodPart`. -/
theorem raisedLagrangeGeodPart_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    raisedLagrangeGeodPart γ f p a =
      2⁻¹ * ∑ b : Fin n,
          ((absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b +
            p.2 a * (sigmaVertGrad γ f p b / sigmaFactor f p) +
            p.2 b * (sigmaVertGrad γ f p a / sigmaFactor f p)) *
            sprayBracket γ f p b +
        2⁻¹ * sigmaVertGrad γ f p a *
          (∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu *
              p.2 c * p.2 d * p.2 mu) +
        2⁻¹ * (absEnergy γ f p / sigmaFactor f p) *
          ∑ mu : Fin n,
            (∑ b : Fin n, conformalMetricInv γ f p a b *
              vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu := by rfl

/-- Spray decomposition for the true inverse spray `sprayCoeff`. -/
theorem sprayCoeff_eq_decomp
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    sprayCoeff γ f p a =
      2⁻¹ * (∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu) +
        2⁻¹ * riemConformalGeodPart γ f p a +
        2⁻¹ * trueLagrangeGeodPart γ f p a := by
  rw [trueLagrangeGeodPart_def]; ring

private lemma sum_baseChristoffelFirstKind_eq
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm)
    (y : EuclideanSpace ℝ (Fin n)) (b : Fin n) :
    2 * ∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ x b c mu * y c * y mu =
      2 * (∑ mu : Fin n, ∑ c : Fin n,
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu * y c * y mu) -
        ∑ c : Fin n, ∑ d : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) x b * y c * y d := by
  have hsym_p : ∀ mu c : Fin n,
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c b) x mu =
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu := fun mu c ↦ by
    have heq : (fun z ↦ metricMatrix γ z c b) =ᶠ[𝓝 x] fun z ↦ metricMatrix γ z b c :=
      hsymm.mono fun z hz ↦ metricMatrix_comm hz c b
    rw [FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply, heq.fderiv_eq]
  rw [Finset.mul_sum]; simp_rw [baseChristoffelFirstKind_def, hsym_p, Finset.mul_sum]
  have hterm : ∀ c mu : Fin n,
      2 * (2⁻¹ * (FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu +
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b mu) x c -
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c mu) x b) * y c * y mu) =
      FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu * y c * y mu +
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b mu) x c * y c * y mu -
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c mu) x b * y c * y mu :=
    fun _ _ ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      (∑ c : Fin n, ∑ mu : Fin n,
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu * y c * y mu) =
        ∑ mu : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu * y c * y mu :=
    Finset.sum_comm
  have h2 :
      (∑ c : Fin n, ∑ mu : Fin n,
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b mu) x c * y c * y mu) =
        ∑ mu : Fin n, ∑ c : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z b c) x mu * y c * y mu :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun mu _ ↦ by ring
  rw [h1, h2, ← two_mul]
  simp only [Finset.mul_sum]

private lemma sum_metricInv_christoffelPart
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : DifferentiableAt ℝ γ x)
    (hsymm : (γ x).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : s ≠ 0) (a : Fin n) :
    ∑ b : Fin n, s⁻¹ * metricInv γ x a b *
        (2 * s * ∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ x b c mu * y c * y mu) =
      2 * ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ x a mu nu * y mu * y nu := by
  calc _ = 2 * (s⁻¹ * s) * ∑ c : Fin n, ∑ mu : Fin n,
          (∑ b : Fin n, metricInv γ x a b * baseChristoffelFirstKind γ x b c mu) * y c * y mu := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ x a mu nu * y mu * y nu := by
        rw [inv_mul_cancel₀ hs, mul_one]
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun mu _ ↦ ?_)
        rw [sum_metricInv_mul_baseChristoffelFirstKind hγ hsymm hnd a c mu]

private lemma sum_metricInv_riemPart
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (a : Fin n) :
    4⁻¹ * ((∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
        (2 * ∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu)) -
        ∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
          ((absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) b p)) =
      2⁻¹ * riemConformalGeodPart γ f p a := by
  have hσ_ne : sigmaFactor f p ≠ 0 := sigmaFactor_ne_zero f p
  have h1 :
      (∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
        (2 * ∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu)) =
        (sigmaFactor f p)⁻¹ * 2 *
          ∑ mu : Fin n, horizPartial (sigmaFactor f) mu p * p.2 a * p.2 mu := by
    calc _ = (sigmaFactor f p)⁻¹ * 2 * ∑ mu : Fin n, ∑ c : Fin n,
            (∑ b : Fin n, metricInv γ p.1 a b * metricMatrix γ p.1 b c) *
              horizPartial (sigmaFactor f) mu p * p.2 c * p.2 mu := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (sigmaFactor f p)⁻¹ * 2 *
            ∑ mu : Fin n, horizPartial (sigmaFactor f) mu p * p.2 a * p.2 mu := by
          simp_rw [sum_metricInv_mul_metricMatrix hnd, ite_mul, one_mul, zero_mul]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 :
      (∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
        ((absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) b p)) =
        (sigmaFactor f p)⁻¹ * (absEnergy γ f p / sigmaFactor f p) *
          ∑ beta : Fin n, metricInv γ p.1 a beta * horizPartial (sigmaFactor f) beta p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomm :
      (∑ mu : Fin n, horizPartial (sigmaFactor f) mu p * p.2 a * p.2 mu) =
        ∑ mu : Fin n, p.2 a * horizPartial (sigmaFactor f) mu p * p.2 mu :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, riemConformalGeodPart_def, hcomm]; field_simp; ring

/-- Spray decomposition for `repairedRaisedSprayCoeff` with `raisedLagrangeGeodPart`. -/
theorem repairedRaisedSprayCoeff_eq_decomp
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (a : Fin n) :
    repairedRaisedSprayCoeff γ f p a =
      2⁻¹ * (∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu) +
        2⁻¹ * riemConformalGeodPart γ f p a +
        2⁻¹ * raisedLagrangeGeodPart γ f p a := by
  have hσ_ne : sigmaFactor f p ≠ 0 := sigmaFactor_ne_zero f p
  have hexp_inv : Real.exp (-f p) = (sigmaFactor f p)⁻¹ := by rw [sigmaFactor_def, Real.exp_neg]
  let S : ℝ := ∑ mu : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu * p.2 c * p.2 d * p.2 mu
  have hsb (b : Fin n) :
      sprayBracket γ f p b =
        2 * sigmaFactor f p *
            (∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) +
          vertPartial (sigmaFactor f) b p * S +
          2 * (∑ mu : Fin n, ∑ c : Fin n,
            horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) +
          (absEnergy γ f p / sigmaFactor f p) *
            (∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) -
          (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) b p := by
    rw [sprayBracket_eq hf hγ hsymm b]
    have hmet := sum_baseChristoffelFirstKind_eq hsymm p.2 b
    have heq : 2 * sigmaFactor f p *
        ∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu =
        sigmaFactor f p * (2 * ∑ c : Fin n, ∑ mu : Fin n,
          baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) := by ring
    rw [heq, hmet]; dsimp only [S]; ring
  have hsplit (b : Fin n) :
      paperGeodMetricTildeRaised γ f p a b =
        ((absEnergy γ f p / (2 * sigmaFactor f p)) * sigmaVertHess γ f p a b +
          p.2 a * (sigmaVertGrad γ f p b / sigmaFactor f p) +
          p.2 b * (sigmaVertGrad γ f p a / sigmaFactor f p)) +
          (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b := by
    have hf_slice := hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    rw [paperGeodMetricTildeRaised_eq_sigmaVert hf_slice hsymm.self_of_nhds hnd a b]; field_simp
  have ht2 :
      4⁻¹ * ∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
          (vertPartial (sigmaFactor f) b p * S) =
        2⁻¹ * (2⁻¹ * sigmaVertGrad γ f p a * S) := by
    calc _ = 4⁻¹ * (∑ b : Fin n, conformalMetricInv γ f p a b *
            vertPartial (sigmaFactor f) b p) * S := by
          simp only [conformalMetricInv_apply, hexp_inv, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 2⁻¹ * (2⁻¹ * sigmaVertGrad γ f p a * S) := by rw [← sigmaVertGrad_def]; ring
  have ht4 :
      4⁻¹ * ∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b *
          ((absEnergy γ f p / sigmaFactor f p) *
            ∑ mu : Fin n, vertPartial (horizPartial (sigmaFactor f) mu) b p * p.2 mu) =
        2⁻¹ * (2⁻¹ * (absEnergy γ f p / sigmaFactor f p) *
          ∑ mu : Fin n,
            (∑ b : Fin n, conformalMetricInv γ f p a b *
              vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu) := by
    calc _ = 4⁻¹ * (absEnergy γ f p / sigmaFactor f p) * ∑ mu : Fin n,
            (∑ b : Fin n, conformalMetricInv γ f p a b *
              vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu := by
          simp only [conformalMetricInv_apply, hexp_inv, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by ring
  have hbase :
      4⁻¹ * ∑ b : Fin n, (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b * sprayBracket γ f p b =
        2⁻¹ * (∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu) +
          2⁻¹ * riemConformalGeodPart γ f p a +
          2⁻¹ * (2⁻¹ * sigmaVertGrad γ f p a * S +
            2⁻¹ * (absEnergy γ f p / sigmaFactor f p) *
              ∑ mu : Fin n,
                (∑ b : Fin n, conformalMetricInv γ f p a b *
                  vertPartial (horizPartial (sigmaFactor f) mu) b p) * p.2 mu) := by
    simp_rw [hsb, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1 := sum_metricInv_christoffelPart hγ hsymm.self_of_nhds hnd p.2
      (sigmaFactor f p) hσ_ne a
    have ht35 := sum_metricInv_riemPart (γ := γ) (f := f) (p := p) hnd a
    linarith [ht1, ht2, ht35, ht4]
  rw [repairedRaisedSprayCoeff_def, raisedLagrangeGeodPart_def]
  simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_add]
  dsimp only [S] at hbase; linarith [hbase]

/-- Tangent-bundle geodesic equation on all of `ℝ` (`d²x^a/dt² + 2 G^a(x, dx/dt) = 0`). -/
@[nolint defsWithUnderscore]
def IsBundleGeodesic
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, ∀ a : Fin n,
    deriv (deriv (fun s ↦ curve s a)) t + 2 * sprayCoeff γ f (curve t, deriv curve t) a = 0

/-- Unfolding characterization of `IsBundleGeodesic`. -/
@[simp]
theorem isBundleGeodesic_iff
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBundleGeodesic γ f curve ↔
      ∀ t : ℝ, ∀ a : Fin n,
        deriv (deriv (fun s ↦ curve s a)) t +
          2 * sprayCoeff γ f (curve t, deriv curve t) a = 0 := Iff.rfl

/-- Tangent-bundle geodesic equation on a parameter subset `s ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
def IsBundleGeodesicOn
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set ℝ) (curve : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ s, ∀ a : Fin n,
    deriv (deriv (fun u ↦ curve u a)) t + 2 * sprayCoeff γ f (curve t, deriv curve t) a = 0

/-- Unfolding characterization of `IsBundleGeodesicOn`. -/
@[simp]
theorem isBundleGeodesicOn_iff
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set ℝ) (curve : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBundleGeodesicOn γ f s curve ↔
      ∀ t ∈ s, ∀ a : Fin n,
        deriv (deriv (fun u ↦ curve u a)) t +
          2 * sprayCoeff γ f (curve t, deriv curve t) a = 0 := Iff.rfl

private lemma vertPartial_horizPartial_sigmaFactor_eq_zero
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvertMix : ∀ mu b : Fin n, vertPartial (horizPartial f mu) b p = 0)
    (mu b : Fin n) :
    vertPartial (horizPartial (sigmaFactor f) mu) b p = 0 := by
  have hf_right := (continuousAt_const.prodMk continuousAt_id).eventually
    (by simpa [Prod.mk.eta] using hf.eventually_differentiableAt one_le_two)
  have heq : (fun w ↦ horizPartial (sigmaFactor f) mu (p.1, w)) =ᶠ[𝓝 p.2]
      fun w ↦ sigmaFactor f (p.1, w) * horizPartial f mu (p.1, w) :=
    hf_right.mono fun w hw ↦ by
      dsimp only
      have hfun : sigmaFactor f = fun q ↦ Real.exp (f q) := by ext q; exact sigmaFactor_def f q
      rw [hfun]; exact horizPartial_exp hw mu
  have hσ_diff : DifferentiableAt ℝ (fun w ↦ sigmaFactor f (p.1, w)) p.2 := by
    have hfun : (fun w ↦ sigmaFactor f (p.1, w)) = Real.exp ∘ fun w ↦ f (p.1, w) := by
      ext w; exact sigmaFactor_def f (p.1, w)
    rw [hfun]; exact (Real.contDiff_exp.contDiffAt.comp p.2
      (hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
  have hH_diff := differentiableAt_slice_right (differentiableAt_horizPartial hf mu)
  rw [vertPartial_apply, heq.fderiv_eq, (hσ_diff.hasFDerivAt.fun_mul hH_diff.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hf_slice := hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hσ1 : vertPartial (sigmaFactor f) b p = 0 := by
    have hdiff := (hf_slice.eventually_differentiableAt one_le_two).self_of_nhds
    rw [vertPartial_sigmaFactor_slice hdiff b]
    have hb : fderiv ℝ (fun u ↦ f (p.1, u)) p.2 (EuclideanSpace.single b 1) = 0 := by
      rw [← vertPartial_apply]; exact hvert1 b
    rw [hb, mul_zero]
  have hVmix : fderiv ℝ (fun w ↦ horizPartial f mu (p.1, w)) p.2 (EuclideanSpace.single b 1) =
      vertPartial (horizPartial f mu) b p := by rw [vertPartial_apply]
  have hσb : fderiv ℝ (fun w ↦ sigmaFactor f (p.1, w)) p.2 (EuclideanSpace.single b 1) =
      vertPartial (sigmaFactor f) b p := by rw [vertPartial_apply]
  rw [hVmix, hσb, hvertMix mu b, hσ1, mul_zero, mul_zero, add_zero]

/-- Vanishing of `trueLagrangeGeodPart` and `raisedLagrangeGeodPart` when vertical and mixed
derivatives of `f` vanish at `p`. -/
theorem trueLagrangeGeodPart_eq_zero_of_vertDeriv_zero
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f p) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate)
    (hvert1 : ∀ c : Fin n, vertPartial f c p = 0)
    (hvert2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0)
    (hvertMix : ∀ mu b : Fin n, vertPartial (horizPartial f mu) b p = 0) (a : Fin n) :
    trueLagrangeGeodPart γ f p a = 0 ∧ raisedLagrangeGeodPart γ f p a = 0 := by
  have hf_slice := hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hσ1 (c : Fin n) : vertPartial (sigmaFactor f) c p = 0 :=
    (vertPartial_sigmaFactor_eq_zero hf_slice hvert1 hvert2 c c).1
  have hσ2 (c d : Fin n) : vertPartial (vertPartial (sigmaFactor f) c) d p = 0 :=
    (vertPartial_sigmaFactor_eq_zero hf_slice hvert1 hvert2 c d).2
  have hσmix := vertPartial_horizPartial_sigmaFactor_eq_zero hf hvert1 hvertMix
  have hgrad0 (x : Fin n) : sigmaVertGrad γ f p x = 0 := by
    simp only [sigmaVertGrad_def, hσ1, mul_zero, Finset.sum_const_zero]
  have hhess0 (x y : Fin n) : sigmaVertHess γ f p x y = 0 := by
    simp only [sigmaVertHess_def, hσ2, mul_zero, Finset.sum_const_zero]
  have hraised0 : raisedLagrangeGeodPart γ f p a = 0 := by
    simp only [raisedLagrangeGeodPart_def, hgrad0, hhess0, hσmix, zero_div, mul_zero, zero_mul,
      add_zero, Finset.sum_const_zero]
  have hspray_eq : sprayCoeff γ f p a = repairedRaisedSprayCoeff γ f p a := by
    rw [sprayCoeff_def, repairedRaisedSprayCoeff_def]
    refine congrArg (4⁻¹ * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [paperGeodMetricTildeRaised_eq_inv_of_vertDeriv_zero hf_slice hsymm.self_of_nhds hnd
      hvert1 hvert2]
  have hdecomp := repairedRaisedSprayCoeff_eq_decomp hf hγ hsymm hnd a
  rw [hraised0, ← hspray_eq] at hdecomp
  have htrue0 : trueLagrangeGeodPart γ f p a = 0 := by rw [trueLagrangeGeodPart_def]; linarith
  exact ⟨htrue0, hraised0⟩

private lemma sprayBracket_baseOnly
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f₀ p.1) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm) (b : Fin n) :
    sprayBracket γ (fun q ↦ f₀ q.1) p b =
      2 * sigmaFactor (fun q ↦ f₀ q.1) p *
          (∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) +
        2 * (∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor (fun q ↦ f₀ q.1)) mu p * metricMatrix γ p.1 b c *
            p.2 c * p.2 mu) -
        (absEnergy γ (fun q ↦ f₀ q.1) p / sigmaFactor (fun q ↦ f₀ q.1) p) *
          horizPartial (sigmaFactor (fun q ↦ f₀ q.1)) b p := by
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ f₀ q.1
  let M₀ := metricMatrix γ p.1
  have hM₀sym : M₀.IsSymm := metricMatrix_isSymm hsymm.self_of_nhds
  let M₁ (mu : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun c d ↦ FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z c d) p.1 mu
  have hM₁sym (mu : Fin n) : (M₁ mu).IsSymm := partialDeriv_metricMatrix_symm hsymm mu
  have hVH (mu : Fin n) :
      vertPartial (horizPartial (absEnergy γ f) mu) b p =
        horizPartial (sigmaFactor f) mu p * (2 * ∑ c : Fin n, M₀ b c * p.2 c) +
          sigmaFactor f p * (2 * ∑ c : Fin n, M₁ mu b c * p.2 c) := by
    have heq : (fun w ↦ horizPartial (absEnergy γ f) mu (p.1, w)) =
        fun w ↦ horizPartial (sigmaFactor f) mu p * quadForm M₀ w +
          sigmaFactor f p * quadForm (M₁ mu) w := by
      ext w; rw [horizPartial_absEnergy_slice p.1 w hγ hf₀ mu]
      have hH : horizPartial (sigmaFactor f) mu (p.1, w) = horizPartial (sigmaFactor f) mu p := by
        simp [horizPartial_apply, f, sigmaFactor_def]
      have hS : sigmaFactor f (p.1, w) = sigmaFactor f p := by simp [sigmaFactor_def, f]
      rw [hH, hS]
    have h1 := (differentiableAt_quadForm M₀ p.2).hasFDerivAt.const_mul
      (horizPartial (sigmaFactor f) mu p)
    have h2 := (differentiableAt_quadForm (M₁ mu) p.2).hasFDerivAt.const_mul (sigmaFactor f p)
    rw [vertPartial_apply, heq, (h1.fun_add h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      fderiv_quadForm_apply M₀ hM₀sym p.2 b, fderiv_quadForm_apply (M₁ mu) (hM₁sym mu) p.2 b]
    have hsym_M₀ : ∀ c : Fin n, M₀ c b = M₀ b c := fun c ↦ metricMatrix_comm hsymm.self_of_nhds c b
    have hsym_M₁ : ∀ c : Fin n, M₁ mu c b = M₁ mu b c := fun c ↦ by
      have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N b c) (hM₁sym mu).eq
      simpa [Matrix.transpose_apply] using h
    simp_rw [hsym_M₀, hsym_M₁]
  have hHb : horizPartial (absEnergy γ f) b p =
      horizPartial (sigmaFactor f) b p * quadForm M₀ p.2 + sigmaFactor f p * quadForm (M₁ b) p.2 :=
    horizPartial_absEnergy_slice p.1 p.2 hγ hf₀ b
  have hQ0 : quadForm M₀ p.2 = absEnergy γ f p / sigmaFactor f p := by
    have hE : absEnergy γ f p = sigmaFactor f p * quadForm M₀ p.2 := rfl
    rw [hE, mul_div_cancel_left₀ _ (sigmaFactor_ne_zero f p)]
  dsimp only [f] at hVH hHb hQ0
  rw [sprayBracket_def]; simp_rw [hVH, hHb, hQ0, mul_add, Finset.sum_add_distrib]
  have h_hor :
      (∑ mu : Fin n, p.2 mu *
          (horizPartial (sigmaFactor f) mu p * (2 * ∑ c : Fin n, M₀ b c * p.2 c))) =
        2 * ∑ mu : Fin n, ∑ c : Fin n,
          horizPartial (sigmaFactor f) mu p * M₀ b c * p.2 c * p.2 mu := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_met :
      (∑ mu : Fin n, p.2 mu * (sigmaFactor f p * (2 * ∑ c : Fin n, M₁ mu b c * p.2 c))) -
          sigmaFactor f p * quadForm (M₁ b) p.2 =
        2 * sigmaFactor f p *
          ∑ c : Fin n, ∑ mu : Fin n, baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu := by
    have h1 :
        (∑ mu : Fin n, p.2 mu * (sigmaFactor f p * (2 * ∑ c : Fin n, M₁ mu b c * p.2 c))) =
          sigmaFactor f p * (2 * ∑ mu : Fin n, ∑ c : Fin n, M₁ mu b c * p.2 c * p.2 mu) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← mul_sub]
    simp only [M₁, quadForm, Matrix.of_apply]
    rw [← sum_baseChristoffelFirstKind_eq hsymm p.2 b]; ring
  dsimp only [f] at h_hor h_met
  rw [h_hor]; change _ + _ - (_ + _) = _; linarith [h_met]

/-- Riemannian reduction of `trueLagrangeGeodPart` when `f(x, y) = f₀(x)` depends only on `x`. -/
theorem trueLagrangeGeodPart_baseOnly
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f₀ p.1) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (a : Fin n) :
    trueLagrangeGeodPart γ (fun q ↦ f₀ q.1) p a = 0 := by
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ f₀ q.1
  have hf_slice : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2 := contDiffAt_const (c := f₀ p.1)
  have hv1 : ∀ c : Fin n, vertPartial f c p = 0 := fun c ↦ vertPartial_base f₀ c p
  have hv2 : ∀ c d : Fin n, vertPartial (vertPartial f c) d p = 0 := fun c d ↦ by
    have hc : (fun w ↦ vertPartial f c (p.1, w)) = fun _ ↦ 0 := by
      ext w; exact vertPartial_base f₀ c (p.1, w)
    rw [vertPartial_apply, hc]; simp
  have hinv (b : Fin n) :
      geodMetricTildeInv γ f p a b = (sigmaFactor f p)⁻¹ * metricInv γ p.1 a b := by
    rw [geodMetricTildeInv_eq_of_vertDeriv_zero hf_slice hsymm.self_of_nhds hnd hv1 hv2,
      conformalMetricInv_apply, sigmaFactor_def, Real.exp_neg]
  have hsb : ∀ b : Fin n,
      sprayBracket γ f p b =
        2 * sigmaFactor f p *
            (∑ c : Fin n, ∑ mu : Fin n,
              baseChristoffelFirstKind γ p.1 b c mu * p.2 c * p.2 mu) +
          2 * (∑ mu : Fin n, ∑ c : Fin n,
            horizPartial (sigmaFactor f) mu p * metricMatrix γ p.1 b c * p.2 c * p.2 mu) -
          (absEnergy γ f p / sigmaFactor f p) * horizPartial (sigmaFactor f) b p :=
    sprayBracket_baseOnly hf₀ hγ hsymm
  have h2G :
      2 * sprayCoeff γ f p a =
        ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu +
          riemConformalGeodPart γ f p a := by
    rw [sprayCoeff_def]
    simp_rw [hinv, hsb, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hchr := sum_metricInv_christoffelPart hγ hsymm.self_of_nhds hnd p.2
      (sigmaFactor f p) (sigmaFactor_ne_zero f p) a
    have hr := sum_metricInv_riemPart (γ := γ) (f := f) (p := p) hnd a
    linarith [hchr, hr]
  rw [trueLagrangeGeodPart_def]; linarith

/-- Riemannian reduction of `2 * sprayCoeff` when `f(x, y) = f₀(x)` depends only on `x`. -/
theorem sprayCoeff_baseOnly
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf₀ : DifferentiableAt ℝ f₀ p.1) (hγ : DifferentiableAt ℝ γ p.1)
    (hsymm : ∀ᶠ z in 𝓝 p.1, (γ z).toBilinForm.IsSymm)
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (a : Fin n) :
    2 * sprayCoeff γ (fun q ↦ f₀ q.1) p a =
      ∑ mu : Fin n, ∑ nu : Fin n, baseChristoffel γ p.1 a mu nu * p.2 mu * p.2 nu +
        riemConformalGeodPart γ (fun q ↦ f₀ q.1) p a := by
  have h0 := trueLagrangeGeodPart_baseOnly (p := p) hf₀ hγ hsymm hnd a
  rw [trueLagrangeGeodPart_def] at h0; linarith

/-- Riemannian reduction of `IsBundleGeodesicOn` when `f(x, y) = f₀(x)` depends only on `x`. -/
theorem isBundleGeodesicOn_iff_riem_of_baseOnly
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ}
    {curve : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf₀ : ∀ t ∈ s, DifferentiableAt ℝ f₀ (curve t))
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ (curve t))
    (hsymm : ∀ t ∈ s, ∀ᶠ z in 𝓝 (curve t), (γ z).toBilinForm.IsSymm)
    (hnd : ∀ t ∈ s, (γ (curve t)).toBilinForm.Nondegenerate) :
    IsBundleGeodesicOn γ (fun q ↦ f₀ q.1) s curve ↔
      ∀ t ∈ s, ∀ a : Fin n,
        deriv (deriv (fun u ↦ curve u a)) t +
          ∑ mu : Fin n, ∑ nu : Fin n,
            baseChristoffel γ (curve t) a mu nu * deriv curve t mu * deriv curve t nu +
          riemConformalGeodPart γ (fun q ↦ f₀ q.1) (curve t, deriv curve t) a = 0 := by
  refine ⟨fun h t ht a ↦ ?_, fun h t ht a ↦ ?_⟩
  · have hsp := sprayCoeff_baseOnly (p := (curve t, deriv curve t))
      (hf₀ t ht) (hγ t ht) (hsymm t ht) (hnd t ht) a
    have hgeod := h t ht a; linarith
  · have hsp := sprayCoeff_baseOnly (p := (curve t, deriv curve t))
      (hf₀ t ht) (hγ t ht) (hsymm t ht) (hnd t ht) a
    have hgeod := h t ht a; linarith

/-- Global Riemannian reduction of `IsBundleGeodesic` for base-only conformal factors. -/
theorem isBundleGeodesic_iff_riem_of_baseOnly
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₀ : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ f₀ x)
    (hγ : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ γ x)
    (hsymm : ∀ x : EuclideanSpace ℝ (Fin n), (γ x).toBilinForm.IsSymm)
    (hnd : ∀ x : EuclideanSpace ℝ (Fin n), (γ x).toBilinForm.Nondegenerate)
    (curve : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBundleGeodesic γ (fun q ↦ f₀ q.1) curve ↔
      ∀ t : ℝ, ∀ a : Fin n,
        deriv (deriv (fun s ↦ curve s a)) t +
          ∑ mu : Fin n, ∑ nu : Fin n,
            baseChristoffel γ (curve t) a mu nu * deriv curve t mu * deriv curve t nu +
          riemConformalGeodPart γ (fun q ↦ f₀ q.1) (curve t, deriv curve t) a = 0 := by
  have hsymm_nhds : ∀ x : EuclideanSpace ℝ (Fin n), ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm :=
    fun x ↦ Eventually.of_forall hsymm
  have hiff := isBundleGeodesicOn_iff_riem_of_baseOnly (s := Set.univ) (curve := curve)
    (fun t _ ↦ hf₀ (curve t)) (fun t _ ↦ hγ (curve t)) (fun t _ ↦ hsymm_nhds (curve t))
    (fun t _ ↦ hnd (curve t))
  simpa [IsBundleGeodesic, IsBundleGeodesicOn] using hiff

end GeodesicSpray

end Papers.arxiv_2308_13308
