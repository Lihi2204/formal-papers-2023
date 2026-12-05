module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Zelig, Shai Dekel, "Numerical Methods
   For PDEs Over Manifolds Using Spectral Physics Informed Neural Networks", arXiv:2302.05322
   (v1), https://arxiv.org/abs/2302.05322. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Spectral PINN Architectures for Allen–Cahn on $\mathbb{S}^2$ and $\mathbb{T}$

Formalization of Sections 5 and 6 of Yuval Zelig and Shai Dekel, *Numerical Methods For PDEs Over
Manifolds Using Spectral Physics Informed Neural Networks* (`arXiv:2302.05322v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Section 5.1**: `spherePoint`, `spherePointUnit`, `sphereCoordLaplacian`,
  `laplaceBeltrami_unitSphereTwo_eq_sphereCoordLaplacian`, `sphereAllenCahnResidual`,
  `IsSphereAllenCahnSolution`, `IsSphereCoordAllenCahnSolution`, `sphereComplexHarmonic`,
  `sphereComplexHarmonic_orthonormal`, `sphereRealHarmonic`, `sphereRealHarmonic_orthonormal`,
  `sphereCoordLaplacianC_complexHarmonic`, `sphereCoordLaplacian_realHarmonic`,
  `laplaceBeltrami_unitSphereTwo_eigenfunction`, `laplaceBeltrami_realTesseralPoly2Neg1_witness`,
  `sphere_deg9_mode_count`, `sphereModeDeg`, `sphereModeOrder`, `sphereDifferentialLoss`,
  `sphereTimeZeroCoeffLoss`, `SphereTransformBlock`, `SphereTimeStepVariantA`,
  `SphereTimeStepVariantB`, `SphereTimeStepVariantC`, `SphereReconstructionBlock`,
  `SphereSpectralPINN`, `exists_sphereSpectralPINN_inhabited`.
- **Section 6**: `torusEmbedding`, `EmbeddedTorus`, `torus_firstFundForm_E`,
  `torus_firstFundForm_F`, `torus_firstFundForm_G`, `torusLaplacian`,
  `torusLaplacianDiv_eq_torusLaplacian`, `torusLaplacianMisprint_ne_torusLaplacian`,
  `IsTorusAllenCahnSolution`, `torusSineExpansion`, `torusTrainSet`, `torusGenSet`,
  `TorusNumSpectralBlocks`, `TorusAutoEncoderDecoderBlocks`, `torusAutoEncoderLoss`,
  `TorusTimeStepVariantA`, `TorusTimeStepVariantB`, `TorusSpectralPINN`,
  `exists_torusSpectralPINN_inhabited`.
-/
@[expose] public section
noncomputable section
open Bundle Filter Finset Function Manifold MeasureTheory Metric Module NeuralNetwork Polynomial
  PaperLib.SphericalHarmonic Real Set SphericalHarmonic TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Matrix RealInnerProductSpace
namespace Papers.arxiv_2302_05322
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact
/-- Append scalar $t$ to vector $x \in \mathbb{R}^d$. -/
abbrev snocR {d : ℕ} (x : Fin d → ℝ) (t : ℝ) : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x t
/-- Typed `ANN` with fixed input dimension `m` and output dimension `n`. -/
@[ext] structure DimANN (m n : ℕ) where
  /-- Underlying network. -/ net : ANN
  /-- Input dimension. -/ inEq : net.inDim = m
  /-- Output dimension. -/ outEq : net.outDim = n
/-- Evaluate a `DimANN m n` with `Real.tanh` activation on `Fin m → ℝ`. -/
def DimANN.evalTanh {m n : ℕ} (N : DimANN m n) (x : Fin m → ℝ) : Fin n → ℝ :=
  N.net.realizeAt tanh N.inEq N.outEq x
@[simp, grind =] theorem DimANN.evalTanh_eq {m n : ℕ} (N : DimANN m n) (x : Fin m → ℝ) :
    N.evalTanh x = N.net.realizeAt tanh N.inEq N.outEq x := rfl
/-- Typed `ANN` with fixed input dimension `m`, output dimension `n`, and layer count `L`. -/
@[ext] structure SizedANN (m n L : ℕ) extends DimANN m n where
  /-- Layer count. -/ lenEq : net.length = L
private lemma hasDerivAt_euclid3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ} (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s]) (WithLp.toLp 2 ![d₀, d₁, d₂]) t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)
private lemma inner_euclid3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (WithLp.toLp 2 ![a₀, a₁, a₂] : EllipsoidAmbient)
      (WithLp.toLp 2 ![b₀, b₁, b₂]) = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp only [
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, star_trivial]; ring

/-! ### Section 1: Sphere $\mathbb{S}^2$ Coordinates, Laplace–Beltrami Operator, and Allen–Cahn -/
section SphereAllenCahn
/-- Spherical-coordinate parameterization of $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def spherePoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin θ * cos φ, sin θ * sin φ, cos θ]
@[simp, grind =] theorem spherePoint_apply (θ φ : ℝ) :
    spherePoint θ φ = WithLp.toLp 2 ![sin θ * cos φ, sin θ * sin φ, cos θ] := rfl
theorem norm_spherePoint (θ φ : ℝ) : ‖spherePoint θ φ‖ = 1 := by
  have hsq : ‖spherePoint θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp only [spherePoint_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination sin θ ^ 2 * cos_sq_add_sin_sq φ + sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (spherePoint θ φ)]
theorem spherePoint_mem_sphere (θ φ : ℝ) :
    spherePoint θ φ ∈ Metric.sphere (0 : EllipsoidAmbient) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_spherePoint θ φ)
/-- Point on `UnitSphereTwo` with polar angle $\theta$ and azimuth $\phi$. -/
def spherePointUnit (θ φ : ℝ) : UnitSphereTwo := ⟨spherePoint θ φ, spherePoint_mem_sphere θ φ⟩
@[simp, grind =] theorem coe_spherePointUnit (θ φ : ℝ) :
    (spherePointUnit θ φ : EuclideanSpace ℝ (Fin 3)) = spherePoint θ φ := rfl
theorem contDiff_spherePoint : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ spherePoint p.1 p.2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    by fin_cases i
       · exact (contDiff_sin.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)
       · exact (contDiff_sin.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd)
       · exact contDiff_cos.comp contDiff_fst)
/-- Spherical-coordinate Laplace–Beltrami operator on $(\theta, \phi)$. -/
def sphereCoordLaplacian (u : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ + (cos θ / sin θ) * deriv (fun τ ↦ u τ φ) θ +
    (1 / sin θ ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ
@[simp, grind =] theorem sphereCoordLaplacian_apply (u : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphereCoordLaplacian u θ φ = deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ +
      (cos θ / sin θ) * deriv (fun τ ↦ u τ φ) θ +
      (1 / sin θ ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ := rfl
/-- Complex-valued spherical-coordinate Laplace–Beltrami operator. -/
def sphereCoordLaplacianC (u : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ +
    ((cos θ / sin θ : ℝ) : ℂ) * deriv (fun τ ↦ u τ φ) θ +
    ((1 / sin θ ^ 2 : ℝ) : ℂ) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ
@[simp, grind =] theorem sphereCoordLaplacianC_apply (u : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    sphereCoordLaplacianC u θ φ = deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ +
      ((cos θ / sin θ : ℝ) : ℂ) * deriv (fun τ ↦ u τ φ) θ +
      ((1 / sin θ ^ 2 : ℝ) : ℂ) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ := rfl
private lemma laplaceBeltrami_unitSphereTwo_frame {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ 2 F) (θ φ : ℝ) :
    let p : EllipsoidAmbient := spherePoint θ φ
    let e0 : EllipsoidAmbient := p
    let e1 : EllipsoidAmbient := WithLp.toLp 2 ![cos θ * cos φ, cos θ * sin φ, -sin θ]
    let e2 : EllipsoidAmbient := WithLp.toLp 2 ![-sin φ, cos φ, 0]
    laplaceBeltrami (𝓡 2) (F ∘ Subtype.val) (spherePointUnit θ φ) =
      fderiv ℝ (fderiv ℝ F) p e1 e1 + fderiv ℝ (fderiv ℝ F) p e2 e2 - 2 * fderiv ℝ F p e0 := by
  intro p e0 e1 e2
  have hnorm : ∀ v : EllipsoidAmbient, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; exact hv
    nlinarith [norm_nonneg v]
  have hon : Orthonormal ℝ ![e0, e1, e2] := ⟨fun i ↦ by
    fin_cases i
    · exact norm_spherePoint θ φ
    · refine hnorm e1 ?_; change (cos θ * cos φ) ^ 2 + (cos θ * sin φ) ^ 2 + (-sin θ) ^ 2 = 1
      linear_combination cos θ ^ 2 * cos_sq_add_sin_sq φ + cos_sq_add_sin_sq θ
    · refine hnorm e2 ?_; change (-sin φ) ^ 2 + cos φ ^ 2 + 0 ^ 2 = 1
      linear_combination sin_sq_add_cos_sq φ, fun i j hij ↦ by
    have h01 : inner ℝ e0 e1 = 0 := by
      dsimp only [e0, e1, p, spherePoint]; rw [inner_euclid3]
      linear_combination cos θ * sin θ * cos_sq_add_sin_sq φ
    have h02 : inner ℝ e0 e2 = 0 := by dsimp [e0, e2, p, spherePoint]; rw [inner_euclid3]; ring
    have h12 : inner ℝ e1 e2 = 0 := by dsimp [e1, e2]; rw [inner_euclid3]; ring
    fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]⟩
  let B : OrthonormalBasis (Fin 3) ℝ EllipsoidAmbient :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hB (i : Fin 3) : B i = ![e0, e1, e2] i := by
    simp [B, Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hΔ : Δ F p = fderiv ℝ (fderiv ℝ F) p e0 e0 + fderiv ℝ (fderiv ℝ F) p e1 e1 +
      fderiv ℝ (fderiv ℝ F) p e2 e2 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply B hDF_d, Fin.sum_univ_three,
      hB 0, hB 1, hB 2]
    have hclm (v : EllipsoidAmbient) : fderiv ℝ (fun y ↦ fderiv ℝ F y v) p =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) p) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hDF_d.hasFDerivAt).fderiv
    simp only [hclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; rfl
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere (n := 2) (p := spherePointUnit θ φ)
    hF.contDiffAt, coe_spherePointUnit, hΔ]
  change _ - fderiv ℝ (fderiv ℝ F) p e0 e0 - (2 : ℝ) * fderiv ℝ F p e0 = _; ring
private lemma sphere_deriv2_phi {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ 2 F)
    (θ φ : ℝ) :
    let p : EllipsoidAmbient := spherePoint θ φ
    let e0 : EllipsoidAmbient := p
    let e1 : EllipsoidAmbient := WithLp.toLp 2 ![cos θ * cos φ, cos θ * sin φ, -sin θ]
    let e2 : EllipsoidAmbient := WithLp.toLp 2 ![-sin φ, cos φ, 0]
    deriv (fun ψ ↦ deriv (fun α ↦ F (spherePoint θ α)) ψ) φ =
      sin θ ^ 2 * fderiv ℝ (fderiv ℝ F) p e2 e2 -
        sin θ ^ 2 * fderiv ℝ F p e0 - sin θ * cos θ * fderiv ℝ F p e1 := by
  intro p e0 e1 e2
  have hF_d (x) : DifferentiableAt ℝ F x := (hF.differentiable two_ne_zero).differentiableAt
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hdp_p (ψ) : HasDerivAt (fun α ↦ spherePoint θ α)
      (WithLp.toLp 2 ![-(sin θ * sin ψ), sin θ * cos ψ, 0]) ψ :=
    hasDerivAt_euclid3 (((hasDerivAt_cos ψ).const_mul (sin θ)).congr_deriv (by ring))
      (((hasDerivAt_sin ψ).const_mul (sin θ)).congr_deriv (by ring)) (hasDerivAt_const ψ _)
  have hd_p (ψ) : deriv (fun α ↦ F (spherePoint θ α)) ψ = fderiv ℝ F (spherePoint θ ψ)
      (WithLp.toLp 2 ![-(sin θ * sin ψ), sin θ * cos ψ, 0]) :=
    ((hF_d _).hasFDerivAt.comp_hasDerivAt ψ (hdp_p ψ)).deriv
  simp_rw [hd_p]
  let w : ℝ → EllipsoidAmbient := fun ψ ↦ WithLp.toLp 2 ![-(sin θ * sin ψ), sin θ * cos ψ, 0]
  have hw_eq : w φ = sin θ • e2 := PiLp.ext fun i ↦ by fin_cases i <;> simp [w, e2]
  have hw : HasDerivAt w (-(sin θ ^ 2) • e0 - (sin θ * cos θ) • e1) φ :=
    (hasDerivAt_euclid3
      (((hasDerivAt_sin φ).const_mul (sin θ)).neg)
      ((hasDerivAt_cos φ).const_mul (sin θ))
      (hasDerivAt_const φ (0 : ℝ))).congr_deriv (PiLp.ext fun i ↦ by
        fin_cases i <;> simp [e0, e1, p]
        · linear_combination (sin θ * cos φ) * sin_sq_add_cos_sq θ
        · linear_combination (sin θ * sin φ) * sin_sq_add_cos_sq θ
        · ring)
  change deriv (fun y ↦ ((fderiv ℝ F ∘ fun α ↦ spherePoint θ α) y) (w y)) φ = _
  rw [(hDF_d.hasFDerivAt.comp_hasDerivAt φ ((hdp_p φ).congr_deriv hw_eq) |>.clm_apply hw).deriv,
    hw_eq]
  simp only [Function.comp_apply, map_smul, smul_apply, map_sub, smul_eq_mul, p]; ring
/-- Intrinsic-to-coordinate Laplace–Beltrami identity on `UnitSphereTwo` for ambient $C^2$ $F$. -/
theorem laplaceBeltrami_unitSphereTwo_eq_sphereCoordLaplacian {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) :
    laplaceBeltrami (𝓡 2) (F ∘ Subtype.val) (spherePointUnit θ φ) =
      sphereCoordLaplacian (fun ϑ ψ ↦ F (spherePoint ϑ ψ)) θ φ := by
  set p := spherePoint θ φ; set e0 : EllipsoidAmbient := p
  set e1 : EllipsoidAmbient := WithLp.toLp 2 ![cos θ * cos φ, cos θ * sin φ, -sin θ]
  set e2 : EllipsoidAmbient := WithLp.toLp 2 ![-sin φ, cos φ, 0]
  have hsin_ne : sin θ ≠ 0 := (sin_pos_of_mem_Ioo hθ).ne'
  have hF_d (x) : DifferentiableAt ℝ F x := (hF.differentiable two_ne_zero).differentiableAt
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hLB : laplaceBeltrami (𝓡 2) (F ∘ Subtype.val) (spherePointUnit θ φ) =
      fderiv ℝ (fderiv ℝ F) p e1 e1 + fderiv ℝ (fderiv ℝ F) p e2 e2 - 2 * fderiv ℝ F p e0 :=
    laplaceBeltrami_unitSphereTwo_frame hF θ φ
  have hdp_t (ϑ) : HasDerivAt (fun τ ↦ spherePoint τ φ)
      (WithLp.toLp 2 ![cos ϑ * cos φ, cos ϑ * sin φ, -sin ϑ]) ϑ :=
    hasDerivAt_euclid3 ((hasDerivAt_sin ϑ).mul_const _) ((hasDerivAt_sin ϑ).mul_const _)
      (hasDerivAt_cos ϑ)
  have hd_t (ϑ) : deriv (fun τ ↦ F (spherePoint τ φ)) ϑ = fderiv ℝ F (spherePoint ϑ φ)
      (WithLp.toLp 2 ![cos ϑ * cos φ, cos ϑ * sin φ, -sin ϑ]) :=
    ((hF_d _).hasFDerivAt.comp_hasDerivAt ϑ (hdp_t ϑ)).deriv
  have hd_t2 : deriv (fun ϑ ↦ deriv (fun τ ↦ F (spherePoint τ φ)) ϑ) θ =
      fderiv ℝ (fderiv ℝ F) p e1 e1 - fderiv ℝ F p e0 := by
    simp_rw [hd_t]
    let v : ℝ → EllipsoidAmbient := fun ϑ ↦ WithLp.toLp 2 ![cos ϑ * cos φ, cos ϑ * sin φ, -sin ϑ]
    have hv_eq : v θ = e1 := rfl
    have hv : HasDerivAt v (-e0) θ := (hasDerivAt_euclid3 ((hasDerivAt_cos θ).mul_const _)
      ((hasDerivAt_cos θ).mul_const _) (hasDerivAt_sin θ).neg).congr_deriv
      (PiLp.ext fun i ↦ by fin_cases i <;> simp [e0, p])
    have hd := (hDF_d.hasFDerivAt.comp_hasDerivAt θ ((hdp_t θ).congr_deriv hv_eq.symm)).clm_apply
      hv
    change deriv (fun y ↦ ((fderiv ℝ F ∘ fun τ ↦ spherePoint τ φ) y) (v y)) θ = _
    rw [hd.deriv, hv_eq, Function.comp_apply, map_neg]; ring
  have hd_p2 : deriv (fun ψ ↦ deriv (fun α ↦ F (spherePoint θ α)) ψ) φ =
      sin θ ^ 2 * fderiv ℝ (fderiv ℝ F) p e2 e2 -
        sin θ ^ 2 * fderiv ℝ F p e0 - sin θ * cos θ * fderiv ℝ F p e1 :=
    sphere_deriv2_phi hF θ φ
  have hdt_eq : deriv (fun τ ↦ F (spherePoint τ φ)) θ = fderiv ℝ F p e1 := hd_t θ
  rw [hLB, sphereCoordLaplacian_apply, hd_t2, hdt_eq, hd_p2]; field_simp [hsin_ne]; ring
/-- Allen–Cahn PDE residual on `UnitSphereTwo × ℝ` via `physicsResidual`. -/
def sphereAllenCahnResidual (ε : ℝ) (u : UnitSphereTwo × ℝ → ℝ) (p : UnitSphereTwo × ℝ) : ℝ :=
  physicsResidual (fun v q ↦ deriv (fun s ↦ v (q.1, s)) q.2 -
    (ε * laplaceBeltrami (𝓡 2) (fun y ↦ v (y, q.2)) q.1 + v q - v q ^ 3)) 0 u p
@[simp, grind =] theorem sphereAllenCahnResidual_apply (ε : ℝ) (u : UnitSphereTwo × ℝ → ℝ)
    (p : UnitSphereTwo × ℝ) : sphereAllenCahnResidual ε u p = deriv (fun s ↦ u (p.1, s)) p.2 -
      (ε * laplaceBeltrami (𝓡 2) (fun y ↦ u (y, p.2)) p.1 + u p - u p ^ 3) := by
  simp [sphereAllenCahnResidual]
/-- Predicate asserting $u_t = \varepsilon \Delta_{\mathbb{S}^2} u + u - u^3$. -/
def IsSphereAllenCahnSolution (ε : ℝ) (u : UnitSphereTwo × ℝ → ℝ) : Prop :=
  0 < ε ∧ ∀ p, sphereAllenCahnResidual ε u p = 0
@[simp, grind =] theorem isSphereAllenCahnSolution_iff (ε : ℝ) (u : UnitSphereTwo × ℝ → ℝ) :
    IsSphereAllenCahnSolution ε u ↔ 0 < ε ∧ ∀ p, deriv (fun s ↦ u (p.1, s)) p.2 =
      ε * laplaceBeltrami (𝓡 2) (fun y ↦ u (y, p.2)) p.1 + u p - u p ^ 3 := by
  simp [IsSphereAllenCahnSolution, sub_eq_zero]
/-- Spherical-coordinate Allen–Cahn PDE residual via `physicsResidual`. -/
def sphereCoordAllenCahnResidual (ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  physicsResidual (fun v q ↦ deriv (fun s ↦ v (q.1, q.2.1, s)) q.2.2 -
    (ε * sphereCoordLaplacian (fun ϑ ψ ↦ v (ϑ, ψ, q.2.2)) q.1 q.2.1 + v q - v q ^ 3)) 0 u p
@[simp, grind =] theorem sphereCoordAllenCahnResidual_apply (ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : sphereCoordAllenCahnResidual ε u p =
      deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2 -
        (ε * sphereCoordLaplacian (fun ϑ ψ ↦ u (ϑ, ψ, p.2.2)) p.1 p.2.1 + u p - u p ^ 3) := by
  simp [sphereCoordAllenCahnResidual]
/-- Predicate asserting $u(\theta,\phi,t)$ solves Allen–Cahn on $(0,\pi)\times\mathbb{R}^2$. -/
def IsSphereCoordAllenCahnSolution (ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) : Prop :=
  0 < ε ∧ ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ t : ℝ, sphereCoordAllenCahnResidual ε u (θ, φ, t) = 0
@[simp, grind =] theorem isSphereCoordAllenCahnSolution_iff (ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) :
    IsSphereCoordAllenCahnSolution ε u ↔ 0 < ε ∧ ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ t : ℝ,
      deriv (fun s ↦ u (θ, φ, s)) t =
        ε * sphereCoordLaplacian (fun ϑ ψ ↦ u (ϑ, ψ, t)) θ φ + u (θ, φ, t) - u (θ, φ, t) ^ 3 := by
  simp [IsSphereCoordAllenCahnSolution, sub_eq_zero]
theorem isSphereCoordAllenCahnSolution_of_ambient {ε : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hF : ∀ t, ContDiff ℝ 2 (fun x ↦ F x t))
    (hsol : IsSphereAllenCahnSolution ε (fun p ↦ F p.1 p.2)) :
    IsSphereCoordAllenCahnSolution ε (fun p ↦ F (spherePoint p.1 p.2.1) p.2.2) := by
  rcases hsol with ⟨hε, hpde⟩; refine ⟨hε, fun θ hθ φ t ↦ ?_⟩
  have h1 := hpde (spherePointUnit θ φ, t); simp only [sphereAllenCahnResidual_apply,
    coe_spherePointUnit] at h1
  rw [show (fun y : UnitSphereTwo ↦ F (y : EllipsoidAmbient) t) = (fun x ↦ F x t) ∘ Subtype.val
    from rfl, laplaceBeltrami_unitSphereTwo_eq_sphereCoordLaplacian (hF t) hθ φ] at h1
  simpa [sphereCoordAllenCahnResidual_apply] using h1
theorem exists_sphereAllenCahnSolution_witness {ε : ℝ} (hε : 0 < ε) :
    IsSphereAllenCahnSolution ε (fun _ ↦ (1 : ℝ)) ∧
      IsSphereCoordAllenCahnSolution ε (fun _ ↦ (1 : ℝ)) :=
  ⟨(isSphereAllenCahnSolution_iff ε _).mpr ⟨hε, fun _ ↦ by simp [laplaceBeltrami_const]⟩,
    (isSphereCoordAllenCahnSolution_iff ε _).mpr ⟨hε, fun _ _ _ _ ↦ by simp⟩⟩
end SphereAllenCahn

/-! ### Section 2: Complex and Real Spherical Harmonics, Orthonormality, and Eigenvalues -/
section SphericalHarmonicEigenfunctions
/-- Complex spherical harmonic $Y_l^m(\theta, \phi)$ in polar-first coordinates. -/
def sphereComplexHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ := sphericalHarmonic l m φ θ
@[simp, grind =] theorem sphereComplexHarmonic_apply (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphereComplexHarmonic l m θ φ = sphericalHarmonic l m φ θ := rfl
theorem sphereComplexHarmonic_formula {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) (θ φ : ℝ) :
    sphereComplexHarmonic l m θ φ = ((sqrt (((2 * (l : ℝ) + 1) * ((l - m).toNat.factorial : ℝ))
      / (4 * π * ((l + m).toNat.factorial : ℝ))) * assocLegendre l m (cos θ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [sphereComplexHarmonic_apply, sphericalHarmonic_def, normFactor_of_abs_le hm]
/-- Condon–Shortley form of $Y_l^m(\theta, \phi)$ ($0 \le m \le l$) with unsigned $P_l^m$. -/
theorem sphereComplexHarmonic_formula_nonneg {l : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hml : m ≤ (l : ℤ))
    (θ φ : ℝ) : sphereComplexHarmonic l m θ φ = (-1 : ℂ) ^ m.toNat *
      ((sqrt (((2 * (l : ℝ) + 1) * ((l - m).toNat.factorial : ℝ)) /
          (4 * π * ((l + m).toNat.factorial : ℝ))) * assocLegendreUnsigned l m (cos θ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [sphereComplexHarmonic_apply, sphericalHarmonic_eq_neg_one_pow_mul_unsigned l hm0,
    sphericalHarmonicUnsigned_def, normFactor_of_abs_le (by rwa [abs_of_nonneg hm0]), ← mul_assoc]
theorem sphereComplexHarmonic_orthonormal {l₁ l₂ : ℕ} {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ (l₁ : ℤ))
    (hm₂ : |m₂| ≤ (l₂ : ℤ)) : sphericalInner (fun φ θ ↦ sphereComplexHarmonic l₁ m₁ θ φ)
      (fun φ θ ↦ sphereComplexHarmonic l₂ m₂ θ φ) = if (l₁, m₁) = (l₂, m₂) then 1 else 0 :=
  sphericalInner_sphericalHarmonic hm₁ hm₂
/-- Real spherical harmonic $Y_{lm}(\theta, \phi)$ via `realTesseralHarmonic`. -/
def sphereRealHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) : ℝ := realTesseralHarmonic l m φ θ
@[simp, grind =] theorem sphereRealHarmonic_apply (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphereRealHarmonic l m θ φ = realTesseralHarmonic l m φ θ := rfl
theorem sphereRealHarmonic_of_neg (l : ℕ) {m : ℤ} (hm : m < 0) (θ φ : ℝ) :
    sphereRealHarmonic l m θ φ =
      sqrt 2 * (-1 : ℝ) ^ m * (sphereComplexHarmonic l |m| θ φ).im := by
  rw [sphereRealHarmonic_apply, realTesseralHarmonic_of_neg l hm, abs_of_neg hm]; rfl
theorem sphereRealHarmonic_zero (l : ℕ) (θ φ : ℝ) :
    (sphereRealHarmonic l 0 θ φ : ℂ) = sphereComplexHarmonic l 0 θ φ := by
  rw [sphereRealHarmonic_apply, realTesseralHarmonic_zero_right, sphereComplexHarmonic_apply,
    sphericalHarmonic_eq_re_add_im, sphericalHarmonicIm_zero_right]; simp
theorem sphereRealHarmonic_of_pos (l : ℕ) {m : ℤ} (hm : 0 < m) (θ φ : ℝ) :
    sphereRealHarmonic l m θ φ = sqrt 2 * (-1 : ℝ) ^ m * (sphereComplexHarmonic l m θ φ).re := by
  rw [sphereRealHarmonic_apply, realTesseralHarmonic_of_pos l hm]; rfl
theorem sphereRealHarmonic_orthonormal {l₁ l₂ : ℕ} {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ (l₁ : ℤ))
    (hm₂ : |m₂| ≤ (l₂ : ℤ)) : sphericalInnerReal (fun φ θ ↦ sphereRealHarmonic l₁ m₁ θ φ)
      (fun φ θ ↦ sphereRealHarmonic l₂ m₂ θ φ) = if (l₁, m₁) = (l₂, m₂) then 1 else 0 :=
  sphericalInnerReal_realTesseralHarmonic hm₁ hm₂
private lemma hasDerivAt_polarMode (l k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ sin t ^ k * ((derivative^[k]) (legendre l)).eval (cos t))
      ((k : ℝ) * sin θ ^ (k - 1) * cos θ * ((derivative^[k]) (legendre l)).eval (cos θ) -
        sin θ ^ (k + 1) * ((derivative^[k + 1]) (legendre l)).eval (cos θ)) θ := by
  have hp := ((derivative^[k]) (legendre l)).hasDerivAt (cos θ)
  rw [← iterate_succ_apply' derivative k] at hp
  refine (((hasDerivAt_pow k (sin θ)).comp θ (hasDerivAt_sin θ)).mul
    (hp.comp θ (hasDerivAt_cos θ))).congr_deriv ?_
  change (k : ℝ) * sin θ ^ (k - 1) * cos θ * _ + sin θ ^ k * (_ * (-sin θ)) = _
  simp only [comp_apply, Nat.succ_eq_add_one, pow_succ]; ring
private lemma polarMode_ode (l k : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    let g : ℝ → ℝ := fun t ↦ sin t ^ k * ((derivative^[k]) (legendre l)).eval (cos t)
    deriv (fun ϑ ↦ deriv g ϑ) θ + (cos θ / sin θ) * deriv g θ -
      ((k : ℝ) ^ 2 / sin θ ^ 2) * g θ = -((l : ℝ) * ((l : ℝ) + 1)) * g θ := by
  intro g; set s := sin θ; set c := cos θ; set Q0 := ((derivative^[k]) (legendre l)).eval c
  set Q1 := ((derivative^[k + 1]) (legendre l)).eval c
  set Q2 := ((derivative^[k + 2]) (legendre l)).eval c
  have hs_ne : s ≠ 0 := (sin_pos_of_mem_Ioo hθ).ne'
  have hg1 (t) : deriv g t = (k : ℝ) * sin t ^ (k - 1) * cos t *
      ((derivative^[k]) (legendre l)).eval (cos t) -
    sin t ^ (k + 1) * ((derivative^[k + 1]) (legendre l)).eval (cos t) :=
    (hasDerivAt_polarMode l k t).deriv
  have hd1 : HasDerivAt (fun t ↦ (k : ℝ) * sin t ^ (k - 1) * cos t *
      ((derivative^[k]) (legendre l)).eval (cos t))
      ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * c) * c * Q0 +
        (k : ℝ) * s ^ (k - 1) * (-s) * Q0 + (k : ℝ) * s ^ (k - 1) * c * (Q1 * (-s))) θ := by
    have hp := ((derivative^[k]) (legendre l)).hasDerivAt c
    rw [← iterate_succ_apply' derivative k] at hp
    refine (((((hasDerivAt_pow (k - 1) s).comp θ (hasDerivAt_sin θ)).const_mul (k : ℝ)).mul
      (hasDerivAt_cos θ)).mul (hp.comp θ (hasDerivAt_cos θ))).congr_deriv ?_
    change ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * s ^ (k - 1 - 1) * c) * c +
      (k : ℝ) * s ^ (k - 1) * (-s)) * Q0 + (k : ℝ) * s ^ (k - 1) * c * (Q1 * (-s)) = _
    simp only [show k - 1 - 1 = k - 2 by omega]; ring
  have hd2 : HasDerivAt (fun t ↦ sin t ^ (k + 1) *
      ((derivative^[k + 1]) (legendre l)).eval (cos t))
      (((k + 1 : ℕ) : ℝ) * s ^ k * c * Q1 + s ^ (k + 1) * (Q2 * (-s))) θ := by
    have hp := ((derivative^[k + 1]) (legendre l)).hasDerivAt c
    rw [← iterate_succ_apply' derivative (k + 1)] at hp
    refine (((hasDerivAt_pow (k + 1) s).comp θ (hasDerivAt_sin θ)).mul
      (hp.comp θ (hasDerivAt_cos θ))).congr_deriv ?_
    change ((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1) * c * Q1 + s ^ (k + 1) * (Q2 * (-s)) = _
    simp only [Nat.add_sub_cancel]
  have hk2 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * s ^ 2 * s ^ (k - 2) =
      (k : ℝ) * ((k : ℝ) - 1) * s ^ k := by
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
        show k + 1 + 1 = 2 + k by omega, pow_add]; push_cast; ring
  have hk1 : (k : ℝ) * s * s ^ (k - 1) = (k : ℝ) * s ^ k := by
    rcases k with _ | k <;> [simp; (rw [Nat.add_sub_cancel, pow_succ]; ring)]
  have hode := iterate_derivative_legendre_eval_ode l k c
  change (1 - c ^ 2) * Q2 - 2 * ((k : ℝ) + 1) * c * Q1 + ((l : ℝ) - k) * (l + k + 1) * Q0 = 0
    at hode
  have hg2 : deriv (fun ϑ ↦ deriv g ϑ) θ = ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * c) *
      c * Q0 + (k : ℝ) * s ^ (k - 1) * (-s) * Q0 + (k : ℝ) * s ^ (k - 1) * c * (Q1 * (-s))) -
      (((k + 1 : ℕ) : ℝ) * s ^ k * c * Q1 + s ^ (k + 1) * (Q2 * (-s))) := by
    simp_rw [hg1]; exact (hd1.sub hd2).deriv
  rw [hg2, hg1 θ, show g θ = s ^ k * Q0 from rfl, pow_succ', Nat.cast_add_one]; field_simp [hs_ne]
  linear_combination (c ^ 2 * Q0) * hk2 + (c ^ 2 * Q0 - s ^ 2 * Q0 - s ^ 2 * c * Q1) * hk1 +
    (s ^ 2 * s ^ k) * hode + (s ^ 2 * s ^ k * Q2 + (k : ℝ) ^ 2 * s ^ k * Q0) * sin_sq_add_cos_sq θ
private lemma polar_factor_diff_and_ode (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    let f : ℝ → ℝ := fun t ↦ normFactor l m * assocLegendre l m (cos t)
    DifferentiableAt ℝ f θ ∧ DifferentiableAt ℝ (deriv f) θ ∧
      deriv (fun ϑ ↦ deriv f ϑ) θ + (cos θ / sin θ) * deriv f θ -
        ((m : ℝ) ^ 2 / sin θ ^ 2) * f θ = -((l : ℝ) * ((l : ℝ) + 1)) * f θ := by
  intro f; set k := m.natAbs; let c : ℝ := normFactor l m * (if 0 ≤ m then (-1 : ℝ) ^ k else
    ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ))
  let g : ℝ → ℝ := fun t ↦ sin t ^ k * ((derivative^[k]) (legendre l)).eval (cos t)
  have hev_on : ∀ t ∈ Ioo (0 : ℝ) π, f t = c * g t := fun t ht ↦ by
    rw [show f t = normFactor l m * assocLegendre l m (cos t) from rfl,
      assocLegendre_cos l m (Ioo_subset_Icc_self ht)]; dsimp [c, g, k]; ring
  have hev : f =ᶠ[𝓝 θ] fun t ↦ c * g t := by filter_upwards [Ioo_mem_nhds hθ.1 hθ.2]; exact hev_on
  have hd1 : deriv f =ᶠ[𝓝 θ] fun t ↦ c * deriv g t := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hev_on),
      deriv_const_mul_field]
  have hdiff_g : Differentiable ℝ (fun ϑ ↦ deriv g ϑ) := fun t ↦ by
    rw [show (fun ϑ ↦ deriv g ϑ) = fun ϑ ↦ (k : ℝ) * sin ϑ ^ (k - 1) * cos ϑ *
          ((derivative^[k]) (legendre l)).eval (cos ϑ) -
        sin ϑ ^ (k + 1) * ((derivative^[k + 1]) (legendre l)).eval (cos ϑ) from
      funext fun ϑ ↦ (hasDerivAt_polarMode l k ϑ).deriv]; fun_prop
  refine ⟨((by fun_prop : Differentiable ℝ (fun t ↦ c * g t)) θ).congr_of_eventuallyEq hev,
    ((hdiff_g θ).const_mul c).congr_of_eventuallyEq hd1, ?_⟩
  rw [hd1.deriv_eq, deriv_const_mul_field, hev.deriv_eq, deriv_const_mul_field, hev.eq_of_nhds,
    show (m : ℝ) ^ 2 = (k : ℝ) ^ 2 by exact_mod_cast (Int.natAbs_sq m).symm]
  linear_combination c * polarMode_ode l k hθ
/-- Eigenfunction theorem: $\Delta Y_l^m(\theta, \phi) = -l(l + 1) Y_l^m(\theta, \phi)$. -/
theorem sphereCoordLaplacianC_complexHarmonic (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π)
    (φ : ℝ) : sphereCoordLaplacianC (sphereComplexHarmonic l m) θ φ =
      -((l : ℂ) * ((l : ℂ) + 1)) * sphereComplexHarmonic l m θ φ := by
  let f : ℝ → ℝ := fun t ↦ normFactor l m * assocLegendre l m (cos t)
  obtain ⟨_, hf2, hode⟩ := polar_factor_diff_and_ode l m hθ
  let e : ℝ → ℂ := fun ψ ↦ Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ))
  have he_d (ψ) : HasDerivAt e (Complex.I * (m : ℂ) * e ψ) ψ := by
    simpa [e, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (m : ℂ))).cexp
  have ht1 : (fun ϑ ↦ deriv (fun τ ↦ sphereComplexHarmonic l m τ φ) ϑ) =ᶠ[𝓝 θ]
      fun ϑ ↦ ((deriv f ϑ : ℝ) : ℂ) * e φ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with ϑ hϑ
    exact (((polar_factor_diff_and_ode l m hϑ).1.hasDerivAt.ofReal_comp).mul_const (e φ)).deriv
  have ht2 : deriv (fun ϑ ↦ deriv (fun τ ↦ sphereComplexHarmonic l m τ φ) ϑ) θ =
      ((deriv (fun ϑ ↦ deriv f ϑ) θ : ℝ) : ℂ) * e φ := by
    rw [ht1.deriv_eq]; exact ((hf2.hasDerivAt.ofReal_comp).mul_const (e φ)).deriv
  have hp1 (ψ) : deriv (fun α ↦ sphereComplexHarmonic l m θ α) ψ =
      ((f θ : ℝ) : ℂ) * (Complex.I * (m : ℂ) * e ψ) := ((he_d ψ).const_mul ((f θ : ℝ) : ℂ)).deriv
  have hp2 : deriv (fun ψ ↦ deriv (fun α ↦ sphereComplexHarmonic l m θ α) ψ) φ =
      -((m : ℂ) ^ 2) * ((f θ : ℝ) : ℂ) * e φ := by
    simp_rw [hp1]; simpa [mul_assoc] using (((he_d φ).const_mul (((f θ : ℝ) : ℂ) *
      (Complex.I * (m : ℂ)))).congr_deriv
      (by linear_combination ((m : ℂ) ^ 2 * ((f θ : ℝ) : ℂ) * e φ) * Complex.I_mul_I)).deriv
  have hodeC := congrArg (fun r : ℝ ↦ (r : ℂ)) hode
  rw [sphereCoordLaplacianC_apply, ht2, ht1.eq_of_nhds, hp2,
    show sphereComplexHarmonic l m = fun ϑ ψ ↦ ((f ϑ : ℝ) : ℂ) * e ψ from rfl]
  dsimp only [f] at hodeC ⊢; push_cast at hodeC ⊢; linear_combination e φ * hodeC
private lemma sphereCoordLaplacian_sep (f g : ℝ → ℝ) (θ φ : ℝ) :
    sphereCoordLaplacian (fun ϑ ψ ↦ f ϑ * g ψ) θ φ =
      (deriv (fun ϑ ↦ deriv f ϑ) θ + (cos θ / sin θ) * deriv f θ) * g φ +
        (1 / sin θ ^ 2) * f θ * deriv (fun ψ ↦ deriv g ψ) φ := by
  rw [sphereCoordLaplacian_apply]; simp_rw [show ∀ ϑ, deriv (fun τ ↦ f τ * g φ) ϑ =
      deriv f ϑ * g φ from fun _ ↦ deriv_mul_const_field _,
    show ∀ ψ, deriv (fun α ↦ f θ * g α) ψ = f θ * deriv g ψ from fun _ ↦ deriv_const_mul_field _]
  rw [deriv_mul_const_field (g φ), deriv_const_mul_field (f θ)]; ring
private lemma sphereCoordLaplacian_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphereCoordLaplacian (fun ϑ ψ ↦ c * u ϑ ψ) θ φ = c * sphereCoordLaplacian u θ φ := by
  rw [sphereCoordLaplacian_apply, sphereCoordLaplacian_apply]
  simp_rw [show ∀ ϑ, deriv (fun τ ↦ c * u τ φ) ϑ = c * deriv (fun τ ↦ u τ φ) ϑ from
    fun _ ↦ deriv_const_mul_field c, show ∀ ψ, deriv (fun α ↦ c * u θ α) ψ =
      c * deriv (fun α ↦ u θ α) ψ from fun _ ↦ deriv_const_mul_field c]
  rw [deriv_const_mul_field c, deriv_const_mul_field c]; ring
/-- Eigenfunction theorem: $\Delta Y_{lm}(\theta, \phi) = -l(l + 1) Y_{lm}(\theta, \phi)$. -/
theorem sphereCoordLaplacian_realHarmonic (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π)
    (φ : ℝ) : sphereCoordLaplacian (sphereRealHarmonic l m) θ φ =
      -((l : ℝ) * ((l : ℝ) + 1)) * sphereRealHarmonic l m θ φ := by
  have hcos (k : ℤ) : deriv (fun ψ ↦ deriv (fun α ↦ cos ((k : ℝ) * α)) ψ) φ =
      -((k : ℝ) ^ 2) * cos ((k : ℝ) * φ) := by
    simp_rw [show ∀ ψ, deriv (fun α ↦ cos ((k : ℝ) * α)) ψ = -((k : ℝ) * sin ((k : ℝ) * ψ)) from
      fun ψ ↦ ((((hasDerivAt_id ψ).const_mul (k : ℝ)).cos).congr_deriv (by simp; ring)).deriv]
    exact (by simpa [mul_comm, mul_left_comm, mul_assoc, sq] using
      (((hasDerivAt_id φ).const_mul (k : ℝ)).sin).const_mul (-(k : ℝ)) :
      HasDerivAt (fun ψ ↦ -((k : ℝ) * sin ((k : ℝ) * ψ)))
        (-((k : ℝ) ^ 2) * cos ((k : ℝ) * φ)) φ).deriv
  have hsin (k : ℤ) : deriv (fun ψ ↦ deriv (fun α ↦ sin ((k : ℝ) * α)) ψ) φ =
      -((k : ℝ) ^ 2) * sin ((k : ℝ) * φ) := by
    simp_rw [show ∀ ψ, deriv (fun α ↦ sin ((k : ℝ) * α)) ψ = (k : ℝ) * cos ((k : ℝ) * ψ) from
      fun ψ ↦ ((((hasDerivAt_id ψ).const_mul (k : ℝ)).sin).congr_deriv (by simp; ring)).deriv]
    exact (by simpa [mul_comm, mul_left_comm, mul_assoc, sq] using
      (((hasDerivAt_id φ).const_mul (k : ℝ)).cos).const_mul (k : ℝ) :
      HasDerivAt (fun ψ ↦ (k : ℝ) * cos ((k : ℝ) * ψ))
        (-((k : ℝ) ^ 2) * sin ((k : ℝ) * φ)) φ).deriv
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨_, _, hode⟩ := polar_factor_diff_and_ode l (-m) hθ
    rw [show sphereRealHarmonic l m = fun ϑ ψ ↦ (sqrt 2 * (-1 : ℝ) ^ m) *
          ((normFactor l (-m) * assocLegendre l (-m) (cos ϑ)) * sin (((-m : ℤ) : ℝ) * ψ)) by
        ext ϑ ψ; rw [sphereRealHarmonic_apply, realTesseralHarmonic_of_neg l hm,
          sphericalHarmonicIm_eq], sphereCoordLaplacian_const_mul, sphereCoordLaplacian_sep,
      hsin (-m)]; linear_combination (sqrt 2 * (-1 : ℝ) ^ m * sin (((-m : ℤ) : ℝ) * φ)) * hode
  · obtain ⟨_, _, hode⟩ := polar_factor_diff_and_ode l 0 hθ
    rw [show sphereRealHarmonic l 0 = fun ϑ ψ ↦
          (normFactor l 0 * assocLegendre l 0 (cos ϑ)) * cos (((0 : ℤ) : ℝ) * ψ) by
        ext ϑ ψ; rw [sphereRealHarmonic_apply, realTesseralHarmonic_zero_right,
          sphericalHarmonicRe_eq], sphereCoordLaplacian_sep, hcos 0]
    linear_combination cos (((0 : ℤ) : ℝ) * φ) * hode
  · obtain ⟨_, _, hode⟩ := polar_factor_diff_and_ode l m hθ
    rw [show sphereRealHarmonic l m = fun ϑ ψ ↦ (sqrt 2 * (-1 : ℝ) ^ m) *
          ((normFactor l m * assocLegendre l m (cos ϑ)) * cos ((m : ℝ) * ψ)) by
        ext ϑ ψ; rw [sphereRealHarmonic_apply, realTesseralHarmonic_of_pos l hm,
          sphericalHarmonicRe_eq],
      sphereCoordLaplacian_const_mul, sphereCoordLaplacian_sep, hcos m]
    linear_combination (sqrt 2 * (-1 : ℝ) ^ m * cos ((m : ℝ) * φ)) * hode
theorem laplaceBeltrami_unitSphereTwo_eigenfunction {l : ℕ} {Y : C(UnitSphereTwo, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) l) (p : UnitSphereTwo) :
    laplaceBeltrami (𝓡 2) (Y : UnitSphereTwo → ℝ) p = -((l : ℝ) * ((l : ℝ) + 1)) * Y p := by
  rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule (n := 2) hY p]; ring_nf
/-- Ambient polynomial $\sqrt{15 / (4\pi)}\, y z$ realizing $Y_{2,-1}$ on $\mathbb{S}^2$. -/
def realTesseralPoly2Neg1 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sqrt (15 / (4 * π)) * (x 1 * x 2)
private lemma contDiff_realTesseralPoly2Neg1 : ContDiff ℝ ⊤ realTesseralPoly2Neg1 :=
  contDiff_const.mul
    (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).mul
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff))
theorem laplaceBeltrami_realTesseralPoly2Neg1_witness {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) :
    realTesseralPoly2Neg1 (spherePoint θ φ) = sphereRealHarmonic 2 (-1) θ φ ∧
      laplaceBeltrami (𝓡 2) (realTesseralPoly2Neg1 ∘ Subtype.val) (spherePointUnit θ φ) =
        -6 * sphereRealHarmonic 2 (-1) θ φ ∧
      sphereCoordLaplacian (sphereRealHarmonic 2 (-1)) θ φ =
        -6 * sphereRealHarmonic 2 (-1) θ φ := by
  have hpt : ∀ {ϑ} (hϑ : ϑ ∈ Ioo (0 : ℝ) π) (ψ : ℝ),
      realTesseralPoly2Neg1 (spherePoint ϑ ψ) = sphereRealHarmonic 2 (-1) ϑ ψ := by
    intro ϑ hϑ ψ
    have hsin : 0 ≤ sin ϑ := (sin_pos_of_mem_Ioo hϑ).le
    have hrt : (1 - cos ϑ ^ 2) ^ (1 / 2 : ℝ) = sin ϑ := by
      rw [← sin_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hsin]
    have hconst : sqrt (15 / (4 * π)) =
        3 * sqrt 2 * sqrt (((2 * ((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) - (1 : ℤ)).toNat.factorial : ℝ)) /
          (4 * π * (((2 : ℕ) + (1 : ℤ)).toNat.factorial : ℝ))) := by
      rw [show (3 : ℝ) = sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)],
        ← sqrt_mul (by norm_num), ← sqrt_mul (by norm_num)]
      congr 1
      norm_num [Nat.factorial]
      ring
    rw [sphereRealHarmonic_apply, realTesseralHarmonic_of_neg 2 (by norm_num),
      show -(-1 : ℤ) = (1 : ℤ) by norm_num, sphericalHarmonicIm_eq,
      normFactor_of_abs_le (by norm_num), assocLegendre_two_one, hrt,
      realTesseralPoly2Neg1, spherePoint_apply, hconst]
    simp only [Int.cast_one, one_mul, zpow_neg_one, inv_neg, inv_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have heig : sphereCoordLaplacian (sphereRealHarmonic 2 (-1)) θ φ =
      -6 * sphereRealHarmonic 2 (-1) θ φ := by
    rw [sphereCoordLaplacian_realHarmonic 2 (-1) hθ φ]; norm_num
  have ht1 : (fun ϑ ↦ deriv (fun τ ↦ realTesseralPoly2Neg1 (spherePoint τ φ)) ϑ) =ᶠ[𝓝 θ]
      fun ϑ ↦ deriv (fun τ ↦ sphereRealHarmonic 2 (-1) τ φ) ϑ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with ϑ hϑ
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hϑ.1 hϑ.2) fun _ hτ ↦ hpt hτ φ)
  refine ⟨hpt hθ φ, ?_, heig⟩; rw [laplaceBeltrami_unitSphereTwo_eq_sphereCoordLaplacian
    (contDiff_realTesseralPoly2Neg1.of_le (by simp)) hθ φ, sphereCoordLaplacian_apply,
    ht1.deriv_eq, ht1.eq_of_nhds, show (fun α ↦ realTesseralPoly2Neg1 (spherePoint θ α)) =
      fun α ↦ sphereRealHarmonic 2 (-1) θ α from funext fun α ↦ hpt hθ α,
    ← sphereCoordLaplacian_apply, heig]
end SphericalHarmonicEigenfunctions

/-! ### Section 3: Spherical Spectral PINN Architecture and Loss Functions -/
section SphereSpectralPINNArch
theorem sphere_deg9_mode_count : ∑ l ∈ Finset.range 10, (2 * l + 1) = 100 := by
  simpa using sum_two_mul_add_one_eq_sq 9
/-- Spherical harmonic degree $l \in \{0, \dots, 9\}$ of mode index $k \in \mathrm{Fin}\,100$. -/
def sphereModeDeg (k : Fin 100) : ℕ := Nat.sqrt k.val
@[simp, grind =] theorem sphereModeDeg_def (k : Fin 100) : sphereModeDeg k = Nat.sqrt k.val := rfl
/-- Spherical harmonic order $m \in \{-l, \dots, l\}$ of mode index $k \in \mathrm{Fin}\,100$. -/
def sphereModeOrder (k : Fin 100) : ℤ :=
  (k.val : ℤ) - (sphereModeDeg k : ℤ) ^ 2 - (sphereModeDeg k : ℤ)
@[simp, grind =] theorem sphereModeOrder_def (k : Fin 100) :
    sphereModeOrder k = (k.val : ℤ) - (sphereModeDeg k : ℤ) ^ 2 - (sphereModeDeg k : ℤ) := rfl
theorem sphereModeDeg_le_nine (k : Fin 100) : sphereModeDeg k ≤ 9 := by
  have := Nat.sqrt_lt'.mpr (by omega : k.val < 10 ^ 2); rw [sphereModeDeg_def]; omega
theorem abs_sphereModeOrder_le (k : Fin 100) : |sphereModeOrder k| ≤ (sphereModeDeg k : ℤ) := by
  rw [sphereModeOrder_def, sphereModeDeg_def, abs_le]
  have hle : (Nat.sqrt k.val : ℤ) ^ 2 ≤ k.val := by rw [sq]; exact_mod_cast Nat.sqrt_le k.val
  have hlt : (k.val : ℤ) < (Nat.sqrt k.val + 1 : ℤ) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.lt_succ_sqrt k.val
  constructor <;> nlinarith
/-- Uniform $20$-point polar grid $\theta_j = \frac{\pi}{19} j$ for $j \in \mathrm{Fin}\,20$. -/
def sphereThetaGrid (j : Fin 20) : ℝ := (π / 19) * (j : ℝ)
@[simp, grind =] theorem sphereThetaGrid_apply (j : Fin 20) :
    sphereThetaGrid j = (π / 19) * (j : ℝ) := rfl
/-- Uniform $20$-point azimuth grid $\phi_k = \frac{2\pi}{20} k$ for $k \in \mathrm{Fin}\,20$. -/
def spherePhiGrid (k : Fin 20) : ℝ := (2 * π / 20) * (k : ℝ)
@[simp, grind =] theorem spherePhiGrid_apply (k : Fin 20) :
    spherePhiGrid k = (2 * π / 20) * (k : ℝ) := rfl
/-- Flattened $20 \times 20$ spherical grid sampling vector $\vec{F} \in \mathbb{R}^{400}$. -/
def sampleSphereGrid (f : ℝ → ℝ → ℝ) : Fin 400 → ℝ :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; f (sphereThetaGrid p.1) (spherePhiGrid p.2)
@[simp, grind =] theorem sampleSphereGrid_apply (f : ℝ → ℝ → ℝ) (idx : Fin 400) :
    sampleSphereGrid f idx =
      let p := finProdFinEquiv.symm idx; f (sphereThetaGrid p.1) (spherePhiGrid p.2) := rfl
/-- Real spherical harmonic expansion $\sum_{l=0}^L \sum_{m=-l}^l c_{lm} Y_{lm}(\theta, \phi)$. -/
def sphereHarmonicExpansion (L : ℕ) (c : ℕ → ℤ → ℝ) (θ φ : ℝ) : ℝ := ∑ l ∈ Finset.range (L + 1),
  ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m * sphereRealHarmonic l m θ φ
@[simp, grind =] theorem sphereHarmonicExpansion_apply (L : ℕ) (c : ℕ → ℤ → ℝ) (θ φ : ℝ) :
    sphereHarmonicExpansion L c θ φ = ∑ l ∈ Finset.range (L + 1),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m * sphereRealHarmonic l m θ φ := rfl
/-- Normalized degree-$L$ real spherical harmonic initial-condition set. -/
def sphereInitSet (L : ℕ) : Set (ℝ → ℝ → ℝ) :=
  {f | ∃ c : ℕ → ℤ → ℝ, (∀ l m, c l m ∈ Set.Icc (-1 : ℝ) 1) ∧
    sqrt (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m ^ 2) = 1 ∧
    f = sphereHarmonicExpansion L c}
@[simp, grind =] theorem mem_sphereInitSet_iff (L : ℕ) (f : ℝ → ℝ → ℝ) :
    f ∈ sphereInitSet L ↔ ∃ c : ℕ → ℤ → ℝ, (∀ l m, c l m ∈ Set.Icc (-1 : ℝ) 1) ∧
      sqrt (∑ l ∈ Finset.range (L + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m ^ 2) = 1 ∧
      f = sphereHarmonicExpansion L c := Iff.rfl
/-- Training initial-condition set $W$ on $\mathbb{S}^2$ ($L = 9$, $100$ modes). -/
def sphereTrainSet : Set (ℝ → ℝ → ℝ) := sphereInitSet 9
/-- Generalization initial-condition set $W_G$ on $\mathbb{S}^2$ ($L = 14$, $225$ modes). -/
def sphereGenSet : Set (ℝ → ℝ → ℝ) := sphereInitSet 14
@[simp, grind =] theorem sphereTrainSet_def : sphereTrainSet = sphereInitSet 9 := rfl
@[simp, grind =] theorem sphereGenSet_def : sphereGenSet = sphereInitSet 14 := rfl
theorem sphereInitSet_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) : sphereInitSet L₁ ⊆ sphereInitSet L₂ := by
  rintro f ⟨c, hc_bnd, hc_norm, rfl⟩; let c' : ℕ → ℤ → ℝ := fun l m ↦ if l ≤ L₁ then c l m else 0
  have hsum (g : ℕ → ℤ → ℝ) :
      (∑ l ∈ Finset.range (L₁ + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m * g l m) =
        ∑ l ∈ Finset.range (L₂ + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c' l m * g l m :=
    sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hL))
      (fun l hl ↦ sum_eq_zero fun m _ ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_range] at hl; simp [c', show ¬ l ≤ L₁ by omega])
      (fun l hl ↦ sum_congr rfl fun m _ ↦ by
        simp [c', show l ≤ L₁ from Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)])
  refine ⟨c', fun l m ↦ by dsimp only [c']; split_ifs <;> [exact hc_bnd l m; norm_num], ?_,
    funext₂ fun θ φ ↦ hsum (fun l m ↦ sphereRealHarmonic l m θ φ)⟩
  rw [show (∑ l ∈ Finset.range (L₂ + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c' l m ^ 2) =
      ∑ l ∈ Finset.range (L₁ + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), c l m ^ 2 by
    simp only [sq]; refine (hsum c').symm.trans (sum_congr rfl fun l hl ↦ sum_congr rfl fun _ _ ↦
      by simp only [Finset.mem_range] at hl; simp [c', show l ≤ L₁ by omega]), hc_norm]
theorem sphereTrainSet_subset_sphereGenSet : sphereTrainSet ⊆ sphereGenSet :=
  sphereInitSet_mono (by omega)
theorem sphereTrainSet_nonempty :
    sphereRealHarmonic 0 0 ∈ sphereTrainSet ∧ sphereRealHarmonic 0 0 ∈ sphereGenSet := by
  have hmem : sphereRealHarmonic 0 0 ∈ sphereTrainSet := ⟨fun l m ↦
    if l = 0 ∧ m = 0 then 1 else 0, fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, by
      rw [show (∑ l ∈ Finset.range 10, ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        (if l = 0 ∧ m = 0 then (1 : ℝ) else 0) ^ 2) = 1 by rw [sum_eq_single 0] <;> simp_all,
        sqrt_one], by ext θ φ; rw [sphereHarmonicExpansion_apply, sum_eq_single 0] <;> simp_all⟩
  exact ⟨hmem, sphereTrainSet_subset_sphereGenSet hmem⟩
/-- Spherical Allen–Cahn differential collocation loss $L_D$ on $N$ space-time collocation pts. -/
def sphereDifferentialLoss (ε : ℝ) {N : ℕ} (fSamples : Fin N → Fin 400 → ℝ)
    (θPts φPts tPts : Fin N → ℝ) (uNet : (Fin 400 → ℝ) → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  physicsLoss (fun (u : Fin N → ℝ) (i : Fin N) ↦
    deriv (fun s ↦ uNet (fSamples i) (θPts i) (φPts i) s) (tPts i) - (ε * sphereCoordLaplacian
      (fun ϑ ψ ↦ uNet (fSamples i) ϑ ψ (tPts i)) (θPts i) (φPts i) + u i - u i ^ 3))
    0 id (fun i ↦ uNet (fSamples i) (θPts i) (φPts i) (tPts i))
@[simp, grind =] theorem sphereDifferentialLoss_eq (ε : ℝ) {N : ℕ}
    (fSamples : Fin N → Fin 400 → ℝ) (θPts φPts tPts : Fin N → ℝ)
    (uNet : (Fin 400 → ℝ) → ℝ → ℝ → ℝ → ℝ) :
    sphereDifferentialLoss ε fSamples θPts φPts tPts uNet = (∑ i : Fin N,
      |deriv (fun s ↦ uNet (fSamples i) (θPts i) (φPts i) s) (tPts i) -
        (ε * sphereCoordLaplacian (fun ϑ ψ ↦ uNet (fSamples i) ϑ ψ (tPts i)) (θPts i) (φPts i) +
          uNet (fSamples i) (θPts i) (φPts i) (tPts i) -
          uNet (fSamples i) (θPts i) (φPts i) (tPts i) ^ 3)| ^ 2) / (N : ℝ) := by
  simp [sphereDifferentialLoss, physicsLoss_def]
theorem sphereDifferentialLoss_nonneg (ε : ℝ) {N : ℕ} (fSamples : Fin N → Fin 400 → ℝ)
    (θPts φPts tPts : Fin N → ℝ) (uNet : (Fin 400 → ℝ) → ℝ → ℝ → ℝ → ℝ) :
    0 ≤ sphereDifferentialLoss ε fSamples θPts φPts tPts uNet := physicsLoss_nonneg _ _ _ _
/-- Time-zero spectral coefficient consistency loss on $100$ spherical harmonic modes. -/
def sphereTimeZeroCoeffLoss {N : ℕ} (fSamples : Fin N → Fin 400 → ℝ)
    (cNet : (Fin 400 → ℝ) → (Fin 100 → ℝ)) (dNet : (Fin 100 → ℝ) → ℝ → (Fin 100 → ℝ)) : ℝ :=
  (∑ i : Fin N, ‖WithLp.toLp 2 (dNet (cNet (fSamples i)) 0 - cNet (fSamples i))‖ ^ 2) / (100 * N)
@[simp, grind =] theorem sphereTimeZeroCoeffLoss_eq {N : ℕ} (fSamples : Fin N → Fin 400 → ℝ)
    (cNet : (Fin 400 → ℝ) → (Fin 100 → ℝ)) (dNet : (Fin 100 → ℝ) → ℝ → (Fin 100 → ℝ)) :
    sphereTimeZeroCoeffLoss fSamples cNet dNet = (∑ i : Fin N, ∑ k : Fin 100,
      (dNet (cNet (fSamples i)) 0 k - cNet (fSamples i) k) ^ 2) / (100 * (N : ℝ)) := by
  simp [sphereTimeZeroCoeffLoss, EuclideanSpace.real_norm_sq_eq]
theorem sphereTimeZeroCoeffLoss_nonneg {N : ℕ} (fSamples : Fin N → Fin 400 → ℝ)
    (cNet : (Fin 400 → ℝ) → (Fin 100 → ℝ)) (dNet : (Fin 100 → ℝ) → ℝ → (Fin 100 → ℝ)) :
    0 ≤ sphereTimeZeroCoeffLoss fSamples cNet dNet := by
  rw [sphereTimeZeroCoeffLoss_eq]; positivity
theorem sphereTimeZeroCoeffLoss_eq_zero_iff {N : ℕ} (hN : 0 < N) (fSamples : Fin N → Fin 400 → ℝ)
    (cNet : (Fin 400 → ℝ) → (Fin 100 → ℝ)) (dNet : (Fin 100 → ℝ) → ℝ → (Fin 100 → ℝ)) :
    sphereTimeZeroCoeffLoss fSamples cNet dNet = 0 ↔
      ∀ i : Fin N, dNet (cNet (fSamples i)) 0 = cNet (fSamples i) := by
  rw [sphereTimeZeroCoeffLoss_eq, div_eq_zero_iff, or_iff_left (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [sum_eq_zero_iff_of_nonneg, sq_nonneg, sub_eq_zero, funext_iff]
/-- Element-wise Hadamard product $(x \odot y)_i = x_i y_i$ on $\mathbb{R}^d$. -/
def hadamardProd {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ := fun i ↦ x i * y i
@[simp, grind =] theorem hadamardProd_apply {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    hadamardProd x y i = x i * y i := rfl
/-- Coordinatewise Allen–Cahn cubic nonlinearity $\vec{F} - \vec{F}^3$. -/
def cubicNonlin {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ x i - x i ^ 3
@[simp, grind =] theorem cubicNonlin_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    cubicNonlin x i = x i - x i ^ 3 := rfl
/-- Diagonal-weight zero-bias `AffineLayer m n` constructor for witnesses. -/
def constDiagLayer (m n : ℕ) (c : ℝ) : AffineLayer m n :=
  ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then c else 0, 0⟩
/-- Auxiliary `ANNChain m n` of length `k + 1` with constant diagonal layers. -/
def constDiagChain (m n : ℕ) (c : ℝ) : ℕ → ANNChain m n
  | 0 => ANNChain.single (constDiagLayer m n c)
  | k + 1 => ANNChain.cons (constDiagLayer m m c) (constDiagChain m n c k)
@[simp] theorem hasPosDims_constDiagChain {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ) :
    ∀ k : ℕ, (constDiagChain m n c k).HasPosDims
  | 0 => by simp [constDiagChain, hm, hn]
  | k + 1 => by simp [constDiagChain, hm, hasPosDims_constDiagChain hm hn c k]
/-- Concrete `SizedANN m n (k + 1)` inhabitant with constant diagonal weights. -/
def constSizedANN (m n k : ℕ) (c : ℝ) : SizedANN m n (k + 1) :=
  ⟨⟨⟨m, n, constDiagChain m n c k⟩, rfl, rfl⟩,
    by rw [ANN.length_mk]; induction k <;> simp [constDiagChain, *]⟩
@[simp] theorem hasPosDims_constSizedANN {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ) :
    (constSizedANN m n k c).net.HasPosDims := hasPosDims_constDiagChain hm hn c k
/-- Spherical Transformation Block $\tilde{\mathcal{C}} : \mathbb{R}^{400}\to\mathbb{R}^{100}$. -/
@[ext] structure SphereTransformBlock where
  /-- Dense weight matrix $W$. -/ weight : Matrix (Fin 100) (Fin 400) ℝ
/-- Convert `SphereTransformBlock` into a 1-layer `ANN`. -/
def SphereTransformBlock.toANN (B : SphereTransformBlock) : ANN := ANN.matrixANN B.weight
/-- Evaluate $\tilde{\mathcal{C}}(\vec{F}) = W \vec{F} \in \mathbb{R}^{100}$. -/
def SphereTransformBlock.eval (B : SphereTransformBlock) (fVec : Fin 400 → ℝ) : Fin 100 → ℝ :=
  B.toANN.realize id fVec
@[simp, grind =] theorem SphereTransformBlock.toANN_def (B : SphereTransformBlock) :
    B.toANN = ANN.matrixANN B.weight := rfl
@[simp, grind =] theorem SphereTransformBlock.eval_eq (B : SphereTransformBlock)
    (fVec : Fin 400 → ℝ) : B.eval fVec = B.weight.mulVec fVec :=
  ANN.realize_matrixANN B.weight id fVec
/-- Spherical Time Stepping Exponential Block with cubic nonlinear input. -/
@[ext] structure SphereTimeStepVariantA where
  /-- Vector $V \in \mathbb{R}^{100}$. -/ expWeights : Fin 100 → ℝ
  /-- 6-layer $\tanh$ MLP $\tilde{\mathcal{D}}_{1,2}$. -/ expNet : SizedANN 200 100 6
  /-- 6-layer $\tanh$ MLP $\tilde{\mathcal{D}}_2$. -/ pinnNet : SizedANN 201 100 6
/-- Evaluate temporal linear layer $\tilde{\mathcal{D}}_{1,1}(t) \in \mathbb{R}^{100}$. -/
def SphereTimeStepVariantA.timeLinear (B : SphereTimeStepVariantA) (t : ℝ) : Fin 100 → ℝ :=
  (ANN.matrixANN (Matrix.of fun i (_ : Fin 1) ↦ B.expWeights i)).realize id (fun _ : Fin 1 ↦ t)
@[simp, grind =] theorem SphereTimeStepVariantA.timeLinear_apply (B : SphereTimeStepVariantA)
    (t : ℝ) (i : Fin 100) : B.timeLinear t i = B.expWeights i * t := by
  simp [timeLinear, ANN.realize_matrixANN, Matrix.mulVec, dotProduct]
/-- Evaluate $\tilde{\mathcal{D}}(c, c_{\mathrm{nl}}, t)$ for exponential + cubic-input block. -/
def SphereTimeStepVariantA.eval (B : SphereTimeStepVariantA) (c cNl : Fin 100 → ℝ) (t : ℝ) :
    Fin 100 → ℝ := @hadamardProd 100 (fun i ↦ exp (B.timeLinear t i))
  (B.expNet.evalTanh (Fin.append c cNl)) + B.pinnNet.evalTanh (snocR (Fin.append c cNl) t)
@[simp, grind =] theorem SphereTimeStepVariantA.eval_apply (B : SphereTimeStepVariantA)
    (c cNl : Fin 100 → ℝ) (t : ℝ) (i : Fin 100) : B.eval c cNl t i =
      exp (B.expWeights i * t) * B.expNet.evalTanh (Fin.append c cNl) i +
        B.pinnNet.evalTanh (snocR (Fin.append c cNl) t) i := by simp [eval]
/-- Spherical Time Stepping Standard Exponential Block (11-layer MLPs). -/
@[ext] structure SphereTimeStepVariantB where
  /-- Vector $V \in \mathbb{R}^{100}$. -/ expWeights : Fin 100 → ℝ
  /-- 11-layer $\tanh$ MLP $\tilde{\mathcal{D}}_{1,2}$. -/ expNet : SizedANN 100 100 11
  /-- 11-layer $\tanh$ MLP $\tilde{\mathcal{D}}_2$. -/ pinnNet : SizedANN 101 100 11
/-- Evaluate $\tilde{\mathcal{D}}(c, t) \in \mathbb{R}^{100}$ for standard exponential block. -/
def SphereTimeStepVariantB.eval (B : SphereTimeStepVariantB) (c : Fin 100 → ℝ) (t : ℝ) :
    Fin 100 → ℝ := @hadamardProd 100 (fun i ↦ exp (B.expWeights i * t)) (B.expNet.evalTanh c) +
  B.pinnNet.evalTanh (snocR c t)
@[simp, grind =] theorem SphereTimeStepVariantB.eval_apply (B : SphereTimeStepVariantB)
    (c : Fin 100 → ℝ) (t : ℝ) (i : Fin 100) : B.eval c t i =
      exp (B.expWeights i * t) * B.expNet.evalTanh c i + B.pinnNet.evalTanh (snocR c t) i := by
  simp [eval]
/-- Spherical Time Stepping 12-layer $\tanh$ MLP block. -/
@[ext] structure SphereTimeStepVariantC where
  /-- 12-layer $\tanh$ MLP. -/ mlpNet : SizedANN 101 100 12
/-- Evaluate $\tilde{\mathcal{D}}(c, t) \in \mathbb{R}^{100}$ for 12-layer MLP block. -/
def SphereTimeStepVariantC.eval (B : SphereTimeStepVariantC) (c : Fin 100 → ℝ) (t : ℝ) :
    Fin 100 → ℝ := B.mlpNet.evalTanh (snocR c t)
@[simp, grind =] theorem SphereTimeStepVariantC.eval_eq (B : SphereTimeStepVariantC)
    (c : Fin 100 → ℝ) (t : ℝ) : B.eval c t = B.mlpNet.evalTanh (snocR c t) := rfl
/-- Spherical Reconstruction Block $\tilde{\mathcal{R}}(c,\theta,\phi)$ ($\sin^l,\cos^l$). -/
@[ext] structure SphereReconstructionBlock where
  /-- $\sin$ pre-nets. -/ sinPre : Fin 10 → DimANN 2 2
  /-- $\cos$ pre-nets. -/ cosPre : Fin 10 → DimANN 2 2
  /-- $\sin$ post-nets. -/ sinPost : Fin 10 → DimANN 2 100
  /-- $\cos$ post-nets. -/ cosPost : Fin 10 → DimANN 2 100
  /-- Coefficient network $\mathcal{R}_d$. -/ coeffNet : DimANN 100 100
/-- Local angular feature network $\mathcal{R}_{\mathrm{loc}}(\theta,\phi)\in\mathbb{R}^{100}$. -/
def SphereReconstructionBlock.evalLoc (B : SphereReconstructionBlock) (θ φ : ℝ) : Fin 100 → ℝ :=
  ∑ l : Fin 10, hadamardProd
    ((B.sinPost l).evalTanh (multidimAct (fun x ↦ sin x ^ l.val) ((B.sinPre l).evalTanh ![θ, φ])))
    ((B.cosPost l).evalTanh (multidimAct (fun x ↦ cos x ^ l.val) ((B.cosPre l).evalTanh ![θ, φ])))
@[simp, grind =] theorem SphereReconstructionBlock.evalLoc_apply (B : SphereReconstructionBlock)
    (θ φ : ℝ) (i : Fin 100) : B.evalLoc θ φ i = ∑ l : Fin 10,
      (B.sinPost l).evalTanh (multidimAct (fun x ↦ sin x ^ l.val)
        ((B.sinPre l).evalTanh ![θ, φ])) i *
      (B.cosPost l).evalTanh (multidimAct (fun x ↦ cos x ^ l.val)
        ((B.cosPre l).evalTanh ![θ, φ])) i := by simp [evalLoc]
/-- Reconstruction $\langle \mathcal{R}_d(c), \mathcal{R}_{\mathrm{loc}}(\theta,\phi) \rangle$. -/
def SphereReconstructionBlock.eval (B : SphereReconstructionBlock) (c : Fin 100 → ℝ) (θ φ : ℝ) :
    ℝ := inner ℝ (WithLp.toLp 2 (B.coeffNet.evalTanh c)) (WithLp.toLp 2 (B.evalLoc θ φ))
@[simp, grind =] theorem SphereReconstructionBlock.eval_eq (B : SphereReconstructionBlock)
    (c : Fin 100 → ℝ) (θ φ : ℝ) :
    B.eval c θ φ = ∑ i : Fin 100, B.coeffNet.evalTanh c i * B.evalLoc θ φ i := by
  rw [eval, PiLp.inner_apply]; refine sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
/-- Full 3-block Spherical Spectral PINN architecture. -/
@[ext] structure SphereSpectralPINN where
  /-- Transformation block $\tilde{\mathcal{C}}$. -/ transform : SphereTransformBlock
  /-- Exponential + cubic-input time stepping block. -/ timeStepA : SphereTimeStepVariantA
  /-- Standard exponential time stepping block. -/ timeStepB : SphereTimeStepVariantB
  /-- 12-layer MLP time stepping block. -/ timeStepC : SphereTimeStepVariantC
  /-- Reconstruction block $\tilde{\mathcal{R}}$. -/ reconstruct : SphereReconstructionBlock
/-- Evaluate Spherical Spectral PINN with exponential + cubic-input time stepping. -/
def SphereSpectralPINN.evalVariantA (M : SphereSpectralPINN) (fVec : Fin 400 → ℝ) (θ φ t : ℝ) :
    ℝ := M.reconstruct.eval
  (M.timeStepA.eval (M.transform.eval fVec) (M.transform.eval (cubicNonlin fVec)) t) θ φ
/-- Evaluate Spherical Spectral PINN with standard exponential time stepping. -/
def SphereSpectralPINN.evalVariantB (M : SphereSpectralPINN) (fVec : Fin 400 → ℝ) (θ φ t : ℝ) :
    ℝ := M.reconstruct.eval (M.timeStepB.eval (M.transform.eval fVec) t) θ φ
/-- Evaluate Spherical Spectral PINN with 12-layer MLP time stepping. -/
def SphereSpectralPINN.evalVariantC (M : SphereSpectralPINN) (fVec : Fin 400 → ℝ) (θ φ t : ℝ) :
    ℝ := M.reconstruct.eval (M.timeStepC.eval (M.transform.eval fVec) t) θ φ
@[simp, grind =] theorem SphereSpectralPINN.evalVariantA_eq (M : SphereSpectralPINN)
    (fVec : Fin 400 → ℝ) (θ φ t : ℝ) : M.evalVariantA fVec θ φ t =
      M.reconstruct.eval (M.timeStepA.eval (M.transform.eval fVec)
        (M.transform.eval (cubicNonlin fVec)) t) θ φ := rfl
@[simp, grind =] theorem SphereSpectralPINN.evalVariantB_eq (M : SphereSpectralPINN)
    (fVec : Fin 400 → ℝ) (θ φ t : ℝ) : M.evalVariantB fVec θ φ t =
      M.reconstruct.eval (M.timeStepB.eval (M.transform.eval fVec) t) θ φ := rfl
@[simp, grind =] theorem SphereSpectralPINN.evalVariantC_eq (M : SphereSpectralPINN)
    (fVec : Fin 400 → ℝ) (θ φ t : ℝ) : M.evalVariantC fVec θ φ t =
      M.reconstruct.eval (M.timeStepC.eval (M.transform.eval fVec) t) θ φ := rfl
/-- Non-trivial concrete inhabitant of `SphereSpectralPINN`. -/
def sphereSpectralPINNWitness : SphereSpectralPINN where
  transform := ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0⟩
  timeStepA := ⟨fun _ ↦ -1, constSizedANN 200 100 5 1, constSizedANN 201 100 5 1⟩
  timeStepB := ⟨fun _ ↦ -1, constSizedANN 100 100 10 1, constSizedANN 101 100 10 1⟩
  timeStepC := ⟨constSizedANN 101 100 11 1⟩
  reconstruct := ⟨fun _ ↦ (constSizedANN 2 2 1 1).toDimANN,
    fun _ ↦ (constSizedANN 2 2 1 1).toDimANN, fun _ ↦ (constSizedANN 2 100 1 1).toDimANN,
    fun _ ↦ (constSizedANN 2 100 1 1).toDimANN, (constSizedANN 100 100 1 1).toDimANN⟩
theorem exists_sphereSpectralPINN_inhabited : ∃ M : SphereSpectralPINN,
    M.timeStepA.expNet.net.HasPosDims ∧ M.timeStepA.pinnNet.net.HasPosDims ∧
    M.timeStepB.expNet.net.HasPosDims ∧ M.timeStepC.mlpNet.net.HasPosDims ∧
    0 ≤ sphereTimeZeroCoeffLoss (fun _ : Fin 1 ↦ sampleSphereGrid (sphereRealHarmonic 0 0))
      M.transform.eval M.timeStepB.eval :=
  ⟨sphereSpectralPINNWitness, hasPosDims_constSizedANN (by norm_num) (by norm_num) 1,
    hasPosDims_constSizedANN (by norm_num) (by norm_num) 1,
    hasPosDims_constSizedANN (by norm_num) (by norm_num) 1,
    hasPosDims_constSizedANN (by norm_num) (by norm_num) 1, sphereTimeZeroCoeffLoss_nonneg _ _ _⟩
end SphereSpectralPINNArch

/-! ### Section 4: Embedded Torus $\mathbb{T} \subset \mathbb{R}^3$, Metric, Laplacian, PINNs -/
section EmbeddedTorusSection
/-- Smooth parameterization $\Phi(\theta, \phi) \in \mathbb{R}^3$ of the embedded torus. -/
def torusEmbedding (R r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(R + r * cos θ) * cos φ, (R + r * cos θ) * sin φ, r * sin θ]
@[simp, grind =] theorem torusEmbedding_apply (R r θ φ : ℝ) : torusEmbedding R r θ φ =
    WithLp.toLp 2 ![(R + r * cos θ) * cos φ, (R + r * cos θ) * sin φ, r * sin θ] := rfl
theorem contDiff_torusEmbedding (R r : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ torusEmbedding R r p.1 p.2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    by fin_cases i
       · exact (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp contDiff_fst))).mul
           (contDiff_cos.comp contDiff_snd)
       · exact (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp contDiff_fst))).mul
           (contDiff_sin.comp contDiff_snd)
       · exact contDiff_const.mul (contDiff_sin.comp contDiff_fst))
/-- Implicit defining locus $(\sqrt{x_1^2 + x_2^2} - R)^2 + x_3^2 = r^2$ of $\mathbb{T}$. -/
def EmbeddedTorus (R r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 = r ^ 2}
@[simp, grind =] theorem mem_embeddedTorus_iff (R r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ EmbeddedTorus R r ↔ (sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 = r ^ 2 := Iff.rfl
theorem torusEmbedding_mem_embeddedTorus {R r : ℝ} (hr : 0 < r) (hrR : r < R) (θ φ : ℝ) :
    torusEmbedding R r θ φ ∈ EmbeddedTorus R r := by
  rw [mem_embeddedTorus_iff, torusEmbedding_apply]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show ((R + r * cos θ) * cos φ) ^ 2 + ((R + r * cos θ) * sin φ) ^ 2 = (R + r * cos θ) ^ 2 by
      linear_combination (R + r * cos θ) ^ 2 * cos_sq_add_sin_sq φ,
    sqrt_sq (by nlinarith [neg_one_le_cos θ])]; linear_combination r ^ 2 * cos_sq_add_sin_sq θ
/-- Coordinate tangent vector $\partial_\theta \Phi(\theta, \phi) \in \mathbb{R}^3$. -/
def torusDTheta (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(r * sin θ) * cos φ, -(r * sin θ) * sin φ, r * cos θ]
@[simp, grind =] theorem torusDTheta_apply (r θ φ : ℝ) : torusDTheta r θ φ =
    WithLp.toLp 2 ![-(r * sin θ) * cos φ, -(r * sin θ) * sin φ, r * cos θ] := rfl
/-- Coordinate tangent vector $\partial_\phi \Phi(\theta, \phi) \in \mathbb{R}^3$. -/
def torusDPhi (R r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(R + r * cos θ) * sin φ, (R + r * cos θ) * cos φ, 0]
@[simp, grind =] theorem torusDPhi_apply (R r θ φ : ℝ) : torusDPhi R r θ φ =
    WithLp.toLp 2 ![-(R + r * cos θ) * sin φ, (R + r * cos θ) * cos φ, 0] := rfl
theorem hasDerivAt_torusEmbedding_theta (R r θ φ : ℝ) :
    HasDerivAt (fun ϑ ↦ torusEmbedding R r ϑ φ) (torusDTheta r θ φ) θ :=
  (hasDerivAt_euclid3 ((((hasDerivAt_cos θ).const_mul r).const_add R).mul_const (cos φ))
    ((((hasDerivAt_cos θ).const_mul r).const_add R).mul_const (sin φ))
    ((hasDerivAt_sin θ).const_mul r)).congr_deriv
    (PiLp.ext fun i ↦ by fin_cases i <;> simp [torusDTheta])
theorem hasDerivAt_torusEmbedding_phi (R r θ φ : ℝ) :
    HasDerivAt (fun ψ ↦ torusEmbedding R r θ ψ) (torusDPhi R r θ φ) φ :=
  (hasDerivAt_euclid3 ((hasDerivAt_cos φ).const_mul (R + r * cos θ))
    ((hasDerivAt_sin φ).const_mul (R + r * cos θ)) (hasDerivAt_const φ (r * sin θ))).congr_deriv
    (PiLp.ext fun i ↦ by fin_cases i <;> [(simp [torusDPhi]; ring); simp [torusDPhi];
      simp [torusDPhi]])
theorem fderiv_torusEmbedding_apply (R r θ φ v₁ v₂ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ torusEmbedding R r p.1 p.2) (θ, φ) (v₁, v₂) =
      v₁ • torusDTheta r θ φ + v₂ • torusDPhi R r θ φ := by
  have hF := (((contDiff_torusEmbedding R r).differentiable (by norm_num)).differentiableAt
    (x := (θ, φ))).hasFDerivAt
  rw [show (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, (HasFDerivAt.comp_hasDerivAt θ
      (l := fun p : ℝ × ℝ ↦ torusEmbedding R r p.1 p.2) hF
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))).unique
      (hasDerivAt_torusEmbedding_theta R r θ φ), (HasFDerivAt.comp_hasDerivAt φ
      (l := fun p : ℝ × ℝ ↦ torusEmbedding R r p.1 p.2) hF
      ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ))).unique
      (hasDerivAt_torusEmbedding_phi R r θ φ)]
theorem torus_firstFundForm_E (R r θ φ : ℝ) : inner ℝ (deriv (fun ϑ ↦ torusEmbedding R r ϑ φ) θ)
    (deriv (fun ϑ ↦ torusEmbedding R r ϑ φ) θ) = r ^ 2 := by
  rw [(hasDerivAt_torusEmbedding_theta R r θ φ).deriv, torusDTheta_apply, inner_euclid3]
  linear_combination r ^ 2 * sin θ ^ 2 * cos_sq_add_sin_sq φ + r ^ 2 * sin_sq_add_cos_sq θ
theorem torus_firstFundForm_F (R r θ φ : ℝ) : inner ℝ (deriv (fun ϑ ↦ torusEmbedding R r ϑ φ) θ)
    (deriv (fun ψ ↦ torusEmbedding R r θ ψ) φ) = 0 := by
  rw [(hasDerivAt_torusEmbedding_theta R r θ φ).deriv,
    (hasDerivAt_torusEmbedding_phi R r θ φ).deriv, torusDTheta_apply, torusDPhi_apply,
    inner_euclid3]; ring
theorem torus_firstFundForm_G (R r θ φ : ℝ) : inner ℝ (deriv (fun ψ ↦ torusEmbedding R r θ ψ) φ)
    (deriv (fun ψ ↦ torusEmbedding R r θ ψ) φ) = (R + r * cos θ) ^ 2 := by
  rw [(hasDerivAt_torusEmbedding_phi R r θ φ).deriv, torusDPhi_apply, inner_euclid3]
  linear_combination (R + r * cos θ) ^ 2 * sin_sq_add_cos_sq φ
/-- Exact Laplace–Beltrami operator $\Delta_{\mathbb{T}}$ on the embedded torus $\mathbb{T}$. -/
def torusLaplacian (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  (1 / r ^ 2) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ -
    (sin θ / (r * (R + r * cos θ))) * deriv (fun τ ↦ u τ φ) θ +
    (1 / (R + r * cos θ) ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ
@[simp, grind =] theorem torusLaplacian_apply (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    torusLaplacian R r u θ φ = (1 / r ^ 2) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ -
      (sin θ / (r * (R + r * cos θ))) * deriv (fun τ ↦ u τ φ) θ +
      (1 / (R + r * cos θ) ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ := rfl
/-- Divergence-form Riemannian Laplace–Beltrami on $(E = r^2, F = 0, G = (R + r\cos\theta)^2)$. -/
def torusLaplacianDiv (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  (1 / sqrt (r ^ 2 * (R + r * cos θ) ^ 2)) *
    (deriv (fun ϑ ↦ sqrt ((R + r * cos ϑ) ^ 2 / r ^ 2) * deriv (fun τ ↦ u τ φ) ϑ) θ +
      deriv (fun ψ ↦ sqrt (r ^ 2 / (R + r * cos θ) ^ 2) * deriv (fun α ↦ u θ α) ψ) φ)
@[simp, grind =] theorem torusLaplacianDiv_apply (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    torusLaplacianDiv R r u θ φ = (1 / sqrt (r ^ 2 * (R + r * cos θ) ^ 2)) *
      (deriv (fun ϑ ↦ sqrt ((R + r * cos ϑ) ^ 2 / r ^ 2) * deriv (fun τ ↦ u τ φ) ϑ) θ +
        deriv (fun ψ ↦ sqrt (r ^ 2 / (R + r * cos θ) ^ 2) * deriv (fun α ↦ u θ α) ψ) φ) := rfl
theorem torusLaplacianDiv_eq_torusLaplacian {R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (uncurry u)) (θ φ : ℝ) :
    torusLaplacianDiv R r u θ φ = torusLaplacian R r u θ φ := by
  let U : ℝ × ℝ → ℝ := uncurry u; have hU : Differentiable ℝ U := hu.differentiable (by norm_num)
  have hDF : Differentiable ℝ (fderiv ℝ U) :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hd_t (ϑ) : deriv (fun τ ↦ u τ φ) ϑ = fderiv ℝ U (ϑ, φ) ((1 : ℝ), (0 : ℝ)) :=
    (HasFDerivAt.comp_hasDerivAt ϑ (l := U) (hU (ϑ, φ)).hasFDerivAt
      ((hasDerivAt_id' ϑ).prodMk (hasDerivAt_const ϑ φ))).deriv
  have hd_t_has : HasDerivAt (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ)
      (deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ) θ := by
    refine DifferentiableAt.hasDerivAt ?_; rw [show (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) =
      fun ϑ ↦ fderiv ℝ U (ϑ, φ) ((1 : ℝ), (0 : ℝ)) from funext hd_t]
    exact ((HasFDerivAt.comp_hasDerivAt θ (l := fderiv ℝ U) (hDF (θ, φ)).hasFDerivAt
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))).differentiableAt).clm_apply
      (differentiableAt_const ((1 : ℝ), 0))
  have hsqrt_ge (ϑ) : sqrt ((R + r * cos ϑ) ^ 2 / r ^ 2) = (R + r * cos ϑ) / r := by
    have : 0 < R + r * cos ϑ := by nlinarith [neg_one_le_cos ϑ]
    rw [← div_pow, sqrt_sq (by positivity)]
  have hterm1 : deriv (fun ϑ ↦ sqrt ((R + r * cos ϑ) ^ 2 / r ^ 2) * deriv (fun τ ↦ u τ φ) ϑ) θ =
      (-sin θ) * deriv (fun τ ↦ u τ φ) θ +
        ((R + r * cos θ) / r) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ := by
    simp_rw [hsqrt_ge]; exact (((((hasDerivAt_cos θ).const_mul r).const_add R
      |>.div_const r).congr_deriv (by field_simp [hr.ne'])).mul hd_t_has).deriv
  have h1 : 0 < R + r * cos θ := by nlinarith [neg_one_le_cos θ]
  rw [torusLaplacianDiv_apply, show r ^ 2 * (R + r * cos θ) ^ 2 = (r * (R + r * cos θ)) ^ 2 by
      ring, sqrt_sq (by positivity), hterm1, show deriv (fun ψ ↦ sqrt (r ^ 2 /
      (R + r * cos θ) ^ 2) * deriv (fun α ↦ u θ α) ψ) φ = (r / (R + r * cos θ)) *
      deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ by
      rw [← div_pow, sqrt_sq (by positivity), deriv_const_mul_field], torusLaplacian_apply]
  field_simp [hr.ne', h1.ne']; ring
/-- Modified torus operator with $\partial^2_\theta$ in the first-order polar drift term. -/
def torusLaplacianMisprint (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  (1 / r ^ 2) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ -
    (sin θ / (r * (R + r * cos θ))) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ +
    (1 / (R + r * cos θ) ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ
@[simp, grind =] theorem torusLaplacianMisprint_apply (R r : ℝ) (u : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    torusLaplacianMisprint R r u θ φ = (1 / r ^ 2) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ -
      (sin θ / (r * (R + r * cos θ))) * deriv (fun ϑ ↦ deriv (fun τ ↦ u τ φ) ϑ) θ +
      (1 / (R + r * cos θ) ^ 2) * deriv (fun ψ ↦ deriv (fun α ↦ u θ α) ψ) φ := rfl
theorem torusLaplacianMisprint_ne_torusLaplacian {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    torusLaplacianMisprint R r (fun θ _ ↦ sin θ) (π / 2) 0 ≠
      torusLaplacian R r (fun θ _ ↦ sin θ) (π / 2) 0 := by
  have h1 (ϑ) : deriv (fun τ ↦ sin τ) ϑ = cos ϑ := (hasDerivAt_sin ϑ).deriv
  rw [torusLaplacianMisprint_apply, torusLaplacian_apply,
    show deriv (fun ϑ ↦ deriv (fun τ ↦ sin τ) ϑ) (π / 2) = -1 by simp_rw [h1]; simp, h1]
  simp only [sin_pi_div_two, cos_pi_div_two, mul_zero, add_zero, sub_zero]
  exact fun heq ↦ (one_div_pos.mpr (by nlinarith)).ne' (by linarith : (1 : ℝ) / (r * R) = 0)
/-- Allen–Cahn PDE residual on $\mathbb{T}$ via `physicsResidual`. -/
def torusAllenCahnResidual (R r ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  physicsResidual (fun v q ↦ deriv (fun s ↦ v (q.1, q.2.1, s)) q.2.2 -
    (ε * torusLaplacian R r (fun ϑ ψ ↦ v (ϑ, ψ, q.2.2)) q.1 q.2.1 + v q - v q ^ 3)) 0 u p
@[simp, grind =] theorem torusAllenCahnResidual_apply (R r ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : torusAllenCahnResidual R r ε u p = deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2 -
      (ε * torusLaplacian R r (fun ϑ ψ ↦ u (ϑ, ψ, p.2.2)) p.1 p.2.1 + u p - u p ^ 3) := by
  simp [torusAllenCahnResidual]
/-- Predicate asserting $u_t = \varepsilon \Delta_{\mathbb{T}} u + u - u^3$ on $\mathbb{T}$. -/
def IsTorusAllenCahnSolution (R r ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) : Prop :=
  0 < r ∧ r < R ∧ 0 < ε ∧ ∀ p, torusAllenCahnResidual R r ε u p = 0
@[simp, grind =] theorem isTorusAllenCahnSolution_iff (R r ε : ℝ) (u : ℝ × ℝ × ℝ → ℝ) :
    IsTorusAllenCahnSolution R r ε u ↔ 0 < r ∧ r < R ∧ 0 < ε ∧
      ∀ p, deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2 =
        ε * torusLaplacian R r (fun ϑ ψ ↦ u (ϑ, ψ, p.2.2)) p.1 p.2.1 + u p - u p ^ 3 := by
  simp [IsTorusAllenCahnSolution, sub_eq_zero]
theorem exists_torusAllenCahnSolution_witness {R r ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hε : 0 < ε) : IsTorusAllenCahnSolution R r ε (fun _ ↦ (-1 : ℝ)) :=
  (isTorusAllenCahnSolution_iff R r ε _).mpr ⟨hr, hrR, hε, fun _ ↦ by simp; ring⟩
/-- Double sine expansion $\sum_{k=1}^M \sum_{l=1}^M c_{k,l}\sin(k\theta)\sin(l\phi)$. -/
def torusSineExpansion (M : ℕ) (c : Fin M → Fin M → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ k : Fin M, ∑ l : Fin M, c k l * sin (((k : ℕ) + 1 : ℝ) * θ) * sin (((l : ℕ) + 1 : ℝ) * φ)
@[simp, grind =] theorem torusSineExpansion_apply (M : ℕ) (c : Fin M → Fin M → ℝ) (θ φ : ℝ) :
    torusSineExpansion M c θ φ = ∑ k : Fin M, ∑ l : Fin M,
      c k l * sin (((k : ℕ) + 1 : ℝ) * θ) * sin (((l : ℕ) + 1 : ℝ) * φ) := rfl
/-- Normalized $M \times M$ double-sine initial-condition set on $\mathbb{T}$. -/
def torusSineInitSet (M : ℕ) : Set (ℝ → ℝ → ℝ) := {f | ∃ c : Fin M → Fin M → ℝ,
  sqrt (∑ k : Fin M, ∑ l : Fin M, c k l ^ 2) = 1 ∧ f = torusSineExpansion M c}
@[simp, grind =] theorem mem_torusSineInitSet_iff (M : ℕ) (f : ℝ → ℝ → ℝ) :
    f ∈ torusSineInitSet M ↔ ∃ c : Fin M → Fin M → ℝ,
      sqrt (∑ k : Fin M, ∑ l : Fin M, c k l ^ 2) = 1 ∧ f = torusSineExpansion M c := Iff.rfl
/-- Training initial-condition set $W$ on $\mathbb{T}$ ($5 \times 5$ sine modes). -/
def torusTrainSet : Set (ℝ → ℝ → ℝ) := torusSineInitSet 5
/-- Generalization initial-condition set $W_G$ on $\mathbb{T}$ ($10 \times 10$ sine modes). -/
def torusGenSet : Set (ℝ → ℝ → ℝ) := torusSineInitSet 10
@[simp, grind =] theorem torusTrainSet_def : torusTrainSet = torusSineInitSet 5 := rfl
@[simp, grind =] theorem torusGenSet_def : torusGenSet = torusSineInitSet 10 := rfl
private lemma sum_fin_dite {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (f : Fin M₁ → ℝ) :
    (∑ i : Fin M₂, if h : (i : ℕ) < M₁ then f ⟨i, h⟩ else 0) = ∑ i : Fin M₁, f i := by
  rw [← sum_subset (subset_univ ((univ : Finset (Fin M₁)).image (Fin.castLE hM)))
      (fun j _ hj ↦ ?_), sum_image (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)]
  · exact sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castLE] at hj
    split_ifs with h <;> [exact (hj ⟨⟨j, h⟩, rfl⟩).elim; rfl]
theorem torusSineInitSet_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    torusSineInitSet M₁ ⊆ torusSineInitSet M₂ := by
  rintro f ⟨c, hc_norm, rfl⟩; let c' : Fin M₂ → Fin M₂ → ℝ := fun k l ↦
    if hk : (k : ℕ) < M₁ then if hl : (l : ℕ) < M₁ then c ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0
  have hsum2 (g : Fin M₂ → Fin M₂ → ℝ) : (∑ k : Fin M₂, ∑ l : Fin M₂, c' k l * g k l) =
      ∑ k : Fin M₁, ∑ l : Fin M₁, c k l * g (Fin.castLE hM k) (Fin.castLE hM l) := by
    have hk_eq (k : Fin M₂) : (∑ l : Fin M₂, c' k l * g k l) = if hk : (k : ℕ) < M₁ then
        ∑ l : Fin M₁, c ⟨k, hk⟩ l * g k (Fin.castLE hM l) else 0 := by
      by_cases hk : (k : ℕ) < M₁
      · simp only [hk, ↓reduceDIte, c']; convert sum_fin_dite hM (fun l : Fin M₁ ↦
          c ⟨k, hk⟩ l * g k (Fin.castLE hM l)) using 2 with l; split_ifs <;> simp
      · simp [c', hk]
    simp_rw [hk_eq]; exact sum_fin_dite hM
      (fun k ↦ ∑ l : Fin M₁, c k l * g (Fin.castLE hM k) (Fin.castLE hM l))
  refine ⟨c', ?_, funext₂ fun θ φ ↦ by simpa [torusSineExpansion_apply, mul_assoc] using
    (hsum2 fun k l ↦ sin (((k : ℕ) + 1 : ℝ) * θ) * sin (((l : ℕ) + 1 : ℝ) * φ)).symm⟩
  rw [show (∑ k : Fin M₂, ∑ l : Fin M₂, c' k l ^ 2) = ∑ k : Fin M₁, ∑ l : Fin M₁, c k l ^ 2 by
    simpa only [sq, c', Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta] using hsum2 c', hc_norm]
theorem torusTrainSet_subset_torusGenSet : torusTrainSet ⊆ torusGenSet :=
  torusSineInitSet_mono (by omega)
theorem torusTrainSet_nonempty : (fun θ φ ↦ sin θ * sin φ) ∈ torusTrainSet ∧
    (fun θ φ ↦ sin θ * sin φ) ∈ torusGenSet := by
  have hmem : (fun θ φ ↦ sin θ * sin φ) ∈ torusTrainSet := ⟨fun k l ↦ if k = 0 ∧ l = 0 then 1
    else 0, by rw [show (∑ k : Fin 5, ∑ l : Fin 5, (if k = 0 ∧ l = 0 then (1 : ℝ) else 0) ^ 2) = 1
      by rw [sum_eq_single 0] <;> simp_all, sqrt_one],
    by ext θ φ; rw [torusSineExpansion_apply, sum_eq_single 0] <;> simp_all⟩
  exact ⟨hmem, torusTrainSet_subset_torusGenSet hmem⟩
/-- Uniform $15$-point parametric angle grid on $[0, 2\pi)$ for $\mathbb{T}$. -/
def torusGridAngle (j : Fin 15) : ℝ := (2 * π / 15) * (j : ℝ)
@[simp, grind =] theorem torusGridAngle_apply (j : Fin 15) :
    torusGridAngle j = (2 * π / 15) * (j : ℝ) := rfl
/-- Flattened $15 \times 15$ torus sampling vector $\vec{F} \in \mathbb{R}^{225}$. -/
def sampleTorusGrid (f : ℝ → ℝ → ℝ) : Fin 225 → ℝ := fun idx ↦
  let p := finProdFinEquiv.symm idx; f (torusGridAngle p.1) (torusGridAngle p.2)
@[simp, grind =] theorem sampleTorusGrid_apply (f : ℝ → ℝ → ℝ) (idx : Fin 225) :
    sampleTorusGrid f idx =
      let p := finProdFinEquiv.symm idx; f (torusGridAngle p.1) (torusGridAngle p.2) := rfl
/-- Numerical Spectral Basis Blocks on $\mathbb{T}$ ($K = 225$). -/
@[ext] structure TorusNumSpectralBlocks where
  /-- 4-layer transformation net. -/ transformNet : SizedANN 225 225 4
  /-- 15-layer MLP reconstruction net. -/ reconstructNet : SizedANN 227 1 15
/-- Evaluate numerical spectral transform $\tilde{\mathcal{C}}(\vec{F}) \in \mathbb{R}^{225}$. -/
def TorusNumSpectralBlocks.evalTransform (B : TorusNumSpectralBlocks) (fVec : Fin 225 → ℝ) :
    Fin 225 → ℝ := B.transformNet.evalTanh fVec
/-- Evaluate numerical spectral reconstruction $\tilde{\mathcal{R}}(c, \theta, \phi)$. -/
def TorusNumSpectralBlocks.evalReconstruct (B : TorusNumSpectralBlocks) (c : Fin 225 → ℝ)
    (θ φ : ℝ) : ℝ := B.reconstructNet.evalTanh (Fin.append c ![θ, φ]) 0
@[simp, grind =] theorem TorusNumSpectralBlocks.evalTransform_eq (B : TorusNumSpectralBlocks)
    (fVec : Fin 225 → ℝ) : B.evalTransform fVec = B.transformNet.evalTanh fVec := rfl
@[simp, grind =] theorem TorusNumSpectralBlocks.evalReconstruct_eq (B : TorusNumSpectralBlocks)
    (c : Fin 225 → ℝ) (θ φ : ℝ) :
    B.evalReconstruct c θ φ = B.reconstructNet.evalTanh (Fin.append c ![θ, φ]) 0 := rfl
/-- Auto-Encoder-Decoder Blocks on $\mathbb{T}$ ($M = 225 \to K = 150$). -/
@[ext] structure TorusAutoEncoderDecoderBlocks where
  /-- 6-layer encoder net. -/ encoderNet : SizedANN 225 150 6
  /-- 17-layer dense decoder net. -/ decoderNet : SizedANN 152 1 17
/-- Evaluate compressed latent code $\tilde{\mathcal{C}}(\vec{F}) \in \mathbb{R}^{150}$. -/
def TorusAutoEncoderDecoderBlocks.evalEncoder (B : TorusAutoEncoderDecoderBlocks)
    (fVec : Fin 225 → ℝ) : Fin 150 → ℝ := B.encoderNet.evalTanh fVec
/-- Evaluate decoder reconstruction $\tilde{\mathcal{R}}(z, \theta, \phi) \in \mathbb{R}$. -/
def TorusAutoEncoderDecoderBlocks.evalDecoder (B : TorusAutoEncoderDecoderBlocks)
    (z : Fin 150 → ℝ) (θ φ : ℝ) : ℝ := B.decoderNet.evalTanh (Fin.append z ![θ, φ]) 0
@[simp, grind =] theorem TorusAutoEncoderDecoderBlocks.evalEncoder_eq
    (B : TorusAutoEncoderDecoderBlocks) (fVec : Fin 225 → ℝ) :
    B.evalEncoder fVec = B.encoderNet.evalTanh fVec := rfl
@[simp, grind =] theorem TorusAutoEncoderDecoderBlocks.evalDecoder_eq
    (B : TorusAutoEncoderDecoderBlocks) (z : Fin 150 → ℝ) (θ φ : ℝ) :
    B.evalDecoder z θ φ = B.decoderNet.evalTanh (Fin.append z ![θ, φ]) 0 := rfl
/-- Auto-encoder-decoder training loss on $\mathbb{T}$ via `dataLoss`. -/
def torusAutoEncoderLoss {N : ℕ} (fSamples : Fin N → Fin 225 → ℝ) (θPts φPts fVals : Fin N → ℝ)
    (cNet : (Fin 225 → ℝ) → (Fin 150 → ℝ)) (rNet : (Fin 150 → ℝ) → ℝ → ℝ → ℝ) : ℝ :=
  dataLoss id fVals (fun i : Fin N ↦ rNet (cNet (fSamples i)) (θPts i) (φPts i))
@[simp, grind =] theorem torusAutoEncoderLoss_eq {N : ℕ} (fSamples : Fin N → Fin 225 → ℝ)
    (θPts φPts fVals : Fin N → ℝ) (cNet : (Fin 225 → ℝ) → (Fin 150 → ℝ))
    (rNet : (Fin 150 → ℝ) → ℝ → ℝ → ℝ) : torusAutoEncoderLoss fSamples θPts φPts fVals cNet rNet =
      (∑ i : Fin N, |rNet (cNet (fSamples i)) (θPts i) (φPts i) - fVals i| ^ 2) / (N : ℝ) := by
  simp [torusAutoEncoderLoss, dataLoss_def]
theorem torusAutoEncoderLoss_nonneg {N : ℕ} (fSamples : Fin N → Fin 225 → ℝ)
    (θPts φPts fVals : Fin N → ℝ) (cNet : (Fin 225 → ℝ) → (Fin 150 → ℝ))
    (rNet : (Fin 150 → ℝ) → ℝ → ℝ → ℝ) :
    0 ≤ torusAutoEncoderLoss fSamples θPts φPts fVals cNet rNet := dataLoss_nonneg _ _ _
/-- Torus 9-layer $\tanh$ MLP time-stepping block with cubic nonlinear input. -/
@[ext] structure TorusTimeStepVariantA (K : ℕ) where
  /-- 9-layer $\tanh$ MLP. -/ mlpNet : SizedANN (K + K + 1) K 9
/-- Evaluate 9-layer torus time-stepping block on $(c, c_{\mathrm{nl}}, t)$. -/
def TorusTimeStepVariantA.eval {K : ℕ} (B : TorusTimeStepVariantA K) (c cNl : Fin K → ℝ) (t : ℝ) :
    Fin K → ℝ := B.mlpNet.evalTanh (snocR (Fin.append c cNl) t)
@[simp, grind =] theorem TorusTimeStepVariantA.eval_eq {K : ℕ} (B : TorusTimeStepVariantA K)
    (c cNl : Fin K → ℝ) (t : ℝ) :
    B.eval c cNl t = B.mlpNet.evalTanh (snocR (Fin.append c cNl) t) := rfl
/-- Torus 15-layer $\tanh$ MLP time-stepping block $\mathbb{R}^{K+1}\to\mathbb{R}^K$. -/
@[ext] structure TorusTimeStepVariantB (K : ℕ) where
  /-- 15-layer $\tanh$ MLP. -/ mlpNet : SizedANN (K + 1) K 15
/-- Evaluate 15-layer torus time-stepping block on $(c, t)$. -/
def TorusTimeStepVariantB.eval {K : ℕ} (B : TorusTimeStepVariantB K) (c : Fin K → ℝ) (t : ℝ) :
    Fin K → ℝ := B.mlpNet.evalTanh (snocR c t)
@[simp, grind =] theorem TorusTimeStepVariantB.eval_eq {K : ℕ} (B : TorusTimeStepVariantB K)
    (c : Fin K → ℝ) (t : ℝ) : B.eval c t = B.mlpNet.evalTanh (snocR c t) := rfl
/-- Complete Torus Spectral PINN suite ($K = 225$ numerical, $M = 225\to K = 150$ AED). -/
@[ext] structure TorusSpectralPINN where
  /-- Numerical spectral blocks ($K = 225$). -/ numBlocks : TorusNumSpectralBlocks
  /-- Auto-encoder-decoder blocks ($M=225\to K=150$). -/ aedBlocks : TorusAutoEncoderDecoderBlocks
  /-- Cubic-input time stepping ($K = 225$). -/ numTimeA : TorusTimeStepVariantA 225
  /-- Standard MLP time stepping ($K = 225$). -/ numTimeB : TorusTimeStepVariantB 225
  /-- Cubic-input time stepping ($K = 150$). -/ aedTimeA : TorusTimeStepVariantA 150
/-- Numerical Spectral Basis blocks with cubic-input time stepping on $\mathbb{T}$. -/
def TorusSpectralPINN.evalNumVariantA (M : TorusSpectralPINN) (fVec : Fin 225 → ℝ) (θ φ t : ℝ) :
    ℝ := M.numBlocks.evalReconstruct (M.numTimeA.eval (M.numBlocks.evalTransform fVec)
  (M.numBlocks.evalTransform (cubicNonlin fVec)) t) θ φ
/-- Auto-Encoder-Decoder blocks with cubic-input time stepping on $\mathbb{T}$. -/
def TorusSpectralPINN.evalAEDVariantA (M : TorusSpectralPINN) (fVec : Fin 225 → ℝ) (θ φ t : ℝ) :
    ℝ := M.aedBlocks.evalDecoder (M.aedTimeA.eval (M.aedBlocks.evalEncoder fVec)
  (M.aedBlocks.evalEncoder (cubicNonlin fVec)) t) θ φ
/-- Numerical Spectral Basis blocks with 15-layer MLP time stepping on $\mathbb{T}$. -/
def TorusSpectralPINN.evalNumVariantB (M : TorusSpectralPINN) (fVec : Fin 225 → ℝ) (θ φ t : ℝ) :
    ℝ := M.numBlocks.evalReconstruct (M.numTimeB.eval (M.numBlocks.evalTransform fVec) t) θ φ
@[simp, grind =] theorem TorusSpectralPINN.evalNumVariantA_eq (M : TorusSpectralPINN)
    (fVec : Fin 225 → ℝ) (θ φ t : ℝ) : M.evalNumVariantA fVec θ φ t = M.numBlocks.evalReconstruct
      (M.numTimeA.eval (M.numBlocks.evalTransform fVec)
        (M.numBlocks.evalTransform (cubicNonlin fVec)) t) θ φ := rfl
@[simp, grind =] theorem TorusSpectralPINN.evalAEDVariantA_eq (M : TorusSpectralPINN)
    (fVec : Fin 225 → ℝ) (θ φ t : ℝ) : M.evalAEDVariantA fVec θ φ t = M.aedBlocks.evalDecoder
      (M.aedTimeA.eval (M.aedBlocks.evalEncoder fVec)
        (M.aedBlocks.evalEncoder (cubicNonlin fVec)) t) θ φ := rfl
@[simp, grind =] theorem TorusSpectralPINN.evalNumVariantB_eq (M : TorusSpectralPINN)
    (fVec : Fin 225 → ℝ) (θ φ t : ℝ) : M.evalNumVariantB fVec θ φ t =
      M.numBlocks.evalReconstruct (M.numTimeB.eval (M.numBlocks.evalTransform fVec) t) θ φ := rfl
/-- Non-trivial concrete inhabitant of `TorusSpectralPINN`. -/
def torusSpectralPINNWitness : TorusSpectralPINN where
  numBlocks := ⟨constSizedANN 225 225 3 1, constSizedANN 227 1 14 1⟩
  aedBlocks := ⟨constSizedANN 225 150 5 1, constSizedANN 152 1 16 1⟩
  numTimeA := ⟨constSizedANN 451 225 8 1⟩; numTimeB := ⟨constSizedANN 226 225 14 1⟩
  aedTimeA := ⟨constSizedANN 301 150 8 1⟩
theorem exists_torusSpectralPINN_inhabited : ∃ M : TorusSpectralPINN,
    M.numBlocks.transformNet.net.HasPosDims ∧ M.numBlocks.reconstructNet.net.HasPosDims ∧
    M.aedBlocks.encoderNet.net.HasPosDims ∧ M.aedBlocks.decoderNet.net.HasPosDims ∧
    M.numTimeA.mlpNet.net.HasPosDims ∧ M.numTimeB.mlpNet.net.HasPosDims ∧
    0 ≤ torusAutoEncoderLoss (fun _ : Fin 1 ↦ sampleTorusGrid (fun θ φ ↦ sin θ * sin φ))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) M.aedBlocks.evalEncoder M.aedBlocks.evalDecoder :=
  have h {m n k} (hm : 0 < m) (hn : 0 < n) := hasPosDims_constSizedANN (m := m) (n := n) (k := k)
    hm hn 1
  ⟨torusSpectralPINNWitness, h (by omega) (by omega), h (by omega) (by omega),
    h (by omega) (by omega), h (by omega) (by omega), h (by omega) (by omega),
    h (by omega) (by omega), torusAutoEncoderLoss_nonneg _ _ _ _ _ _⟩
end EmbeddedTorusSection
end Papers.arxiv_2302_05322
end
end
