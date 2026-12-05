module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.ComplexTwoSphere
public import Papers.arxiv_2312_12931.MoebiusInvariants
public import Papers.arxiv_2312_12931.OmegaSpectralSynthesis
public import Papers.arxiv_2312_12931.PFMSchauderBasis
public import Papers.arxiv_2312_12931.SphericalHarmonicLaplacian
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.Compactification.OnePoint.Antipode

/-!
# $\mathrm{SU}(2)$ Invariance of Fubini–Study Pairing and Spherical Eigenspace Synthesis

Formalization of $\mathrm{SU}(2)$ / rigid-motion invariance of `omegaPairing` (including the
involutions `omegaTzw z (-conj z)`, unitary scalings `omegaRho γ` with `‖γ‖ = 1`,
`omegaSwap`, and `omegaFlip`), self-adjointness of `sphericalLaplaceSphere` with respect to
Fubini–Study measure via $2$D integration by parts, and completeness of `{pfmOmega m n}` showing
that every smooth spherical Laplacian eigenfunction $f \in X_\mu(\widehat{\mathbb{C}})$ belongs
to the shadow algebra $\mathcal{A}(\widehat{\mathbb{C}})$ and lifts to a unique element of
$X_\mu(\Omega)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.omegaPairing_comp_specialUnitary`,
  `Papers.arxiv_2312_12931.omegaPairing_comp_omegaTzw_neg_conj`,
  `Papers.arxiv_2312_12931.omegaPairing_comp_omegaRho_unit`,
  `Papers.arxiv_2312_12931.omegaPairing_comp_omegaSwap`,
  `Papers.arxiv_2312_12931.omegaPairing_comp_omegaFlip`.
* `Papers.arxiv_2312_12931.integral_sphericalLaplaceSphere_mul_conj_eq`,
  `Papers.arxiv_2312_12931.eigenspaceSphere_subset_shadowAlgebraSphere`,
  `Papers.arxiv_2312_12931.existsUnique_eigenspaceOmega_shadowSphere_eq`,
  `Papers.arxiv_2312_12931.eigenspaceSphere_eq_bot_of_forall_ne`.
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Orthogonal-group invariance of `uniformSphereMeasure` and `SU(2)` rotations -/

private def orthogonalLinearIsometryEquiv (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  invFun x := WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)
  left_inv x := by
    have hmul : Aᵀ * A = 1 := by rw [Matrix.mem_orthogonalGroup_iff'] at hA; exact hA
    ext i
    change (Aᵀ *ᵥ (A *ᵥ x.ofLp)) i = x i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  right_inv x := by
    have hmul : A * Aᵀ = 1 := by rw [Matrix.mem_orthogonalGroup_iff] at hA; exact hA
    ext i
    change (A *ᵥ (Aᵀ *ᵥ x.ofLp)) i = x i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  norm_map' x := by
    have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hA x.ofLp x.ofLp
    have hsq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using hdot
    change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), hsq]

private def conjDiagMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (TauCeti.orthogonalDiagonalReflection ℝ (1 : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ)

private lemma conjDiagMatrix_mem : conjDiagMatrix ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  (TauCeti.orthogonalDiagonalReflection ℝ (1 : Fin 3)).2

private def conjDiagIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  orthogonalLinearIsometryEquiv conjDiagMatrix conjDiagMatrix_mem

private lemma coe_conjDiagIso (x : EuclideanSpace ℝ (Fin 3)) :
    (conjDiagIso x : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![x 0, -x 1, x 2] := by
  have hc : conjDiagMatrix = Matrix.diagonal ![1, -1, 1] := by
    rw [conjDiagMatrix, TauCeti.coe_orthogonalDiagonalReflection]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Function.update]
  ext i; fin_cases i <;>
    simp [conjDiagIso, orthogonalLinearIsometryEquiv, hc, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma diffeomorphSphere_coe_coords_aux (z : ℂ) :
    (OnePoint.diffeomorphSphere sphereNorthPole sphereEquatorIso (z : OnePoint ℂ) :
      EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![2 * z.re / (1 + ‖z‖ ^ 2),
        2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)] := by
  rw [OnePoint.coe_diffeomorphSphere_coe, coe_sphereEquatorIso_apply, coe_sphereNorthPole]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

private lemma sphereStereo_symm_eq_conjDiagIso (x : OnePoint ℂ) :
    (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) =
      conjDiagIso (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) := by
  rw [coe_conjDiagIso, OnePoint.coe_homeomorphSphere]
  induction x using OnePoint.rec with
  | infty =>
    rw [sphereStereo_symm_eq_diffeomorphSphere,
      OnePoint.diffeomorphSphere_infty sphereNorthPole sphereEquatorIso,
      coe_sphereNorthPole, OnePoint.sphereCoords_infty]
    ext i; fin_cases i <;> simp
  | coe z =>
    rw [sphereStereo_symm_eq_diffeomorphSphere, diffeomorphSphere_coe_coords_aux z,
      OnePoint.sphereCoords_coe]
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    ext i; fin_cases i <;> simp [hns] <;> ring

private lemma sphereStereo_symm_toPSL_smul (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : OnePoint ℂ) :
    (sphereStereo.symm (Matrix.specialUnitaryGroup.toPSL U • x) : EuclideanSpace ℝ (Fin 3)) =
      (conjDiagIso.trans
        ((orthogonalLinearIsometryEquiv (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ)
          (by rw [TauCeti.SU2.coe_toSO3]; exact TauCeti.pauliRotation_mem_orthogonalGroup _)).trans
        conjDiagIso)) (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) := by
  rw [sphereStereo_symm_eq_conjDiagIso, OnePoint.coe_homeomorphSphere,
    Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul]
  have hback : conjDiagIso (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (OnePoint.sphereCoords x) := by
    rw [sphereStereo_symm_eq_conjDiagIso, coe_conjDiagIso, coe_conjDiagIso,
      OnePoint.coe_homeomorphSphere]
    ext i; fin_cases i <;> simp
  simp only [LinearIsometryEquiv.trans_apply, hback]
  congr 1

private lemma integral_fubiniStudy_comp_orthogonal (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin 3)) (τ : OnePoint ℂ → OnePoint ℂ)
    (hτ : ∀ x : OnePoint ℂ,
      (sphereStereo.symm (τ x) : EuclideanSpace ℝ (Fin 3)) =
        L (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)))
    {g : OnePoint ℂ → ℂ} (hg : Continuous g) :
    ∫ z : ℂ, g (τ (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ) =
      ∫ z : ℂ, g (z : OnePoint ℂ) * (OnePoint.fubiniStudyDensity z : ℂ) := by
  let h : RealTwoSphere → ℂ := fun x ↦ g (sphereStereo x)
  have hh : Continuous h := hg.comp sphereStereo.continuous
  let φ : RealTwoSphere → RealTwoSphere := Subtype.map L fun x hx ↦ by simpa using hx
  have hφ_cont : Continuous φ := (L.continuous.comp continuous_subtype_val).subtype_mk _
  have hcomp : ∀ z : ℂ, g (τ (z : OnePoint ℂ)) =
      (h ∘ φ) (sphereStereo.symm (z : OnePoint ℂ)) := fun z ↦ by
    have hφ_eq : φ (sphereStereo.symm (z : OnePoint ℂ)) =
        sphereStereo.symm (τ (z : OnePoint ℂ)) := Subtype.ext (hτ (z : OnePoint ℂ)).symm
    rw [Function.comp_apply, hφ_eq]
    dsimp only [h]
    rw [Diffeomorph.apply_symm_apply]
  have hrhs : (fun z : ℂ ↦ g (z : OnePoint ℂ) * (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ h (sphereStereo.symm (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := funext fun z ↦ by
    dsimp only [h]; rw [Diffeomorph.apply_symm_apply]
  simp_rw [hcomp]
  rw [← integral_uniformSphereMeasure_eq_fubiniStudy (hh.comp hφ_cont),
    hrhs, ← integral_uniformSphereMeasure_eq_fubiniStudy hh]
  conv_rhs => rw [← L.map_uniformSphereMeasure,
    integral_map hφ_cont.aemeasurable hh.aestronglyMeasurable]
  rfl

private lemma ellHatC_induced_toPSL (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (ψ : RiemannSphereAut) (hψ : ∀ x, ψ x = Matrix.specialUnitaryGroup.toPSL U • x)
    (x : OnePoint ℂ) :
    inducedOmegaAut ψ (ellHatC x) = ellHatC (ψ x) := by
  refine OmegaDomain.ext (Prod.ext ?_ ?_)
  · change (inducedOmegaAut ψ (ellHatC x)).fst = (ellHatC (ψ x)).fst; simp
  · change (inducedOmegaAut ψ (ellHatC x)).snd = (ellHatC (ψ x)).snd
    rw [snd_inducedOmegaAut, snd_ellHatC, snd_ellHatC, invOnePoint_negConjOnePoint, hψ, hψ,
      Matrix.specialUnitaryGroup.toPSL_smul_antipode, invOnePoint_antipode]

/-- Any rigid motion `ψ x = toPSL U • x` (`U ∈ SU(2)`) preserves `omegaPairing`. -/
theorem omegaPairing_comp_specialUnitary (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (ψ : RiemannSphereAut) (hψ : ∀ x, ψ x = Matrix.specialUnitaryGroup.toPSL U • x)
    (F G : holomorphicFunctionsOmega) :
    omegaPairing (compOmegaAutCLM (inducedOmegaAut ψ) F)
        (compOmegaAutCLM (inducedOmegaAut ψ) G) =
      omegaPairing F G := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := conjDiagIso.trans
    ((orthogonalLinearIsometryEquiv (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ)
      (by rw [TauCeti.SU2.coe_toSO3]; exact TauCeti.pauliRotation_mem_orthogonalGroup _)).trans
    conjDiagIso)
  let g : OnePoint ℂ → ℂ := fun x ↦
    (F : C(OmegaDomain, ℂ)) (ellHatC x) * conj ((G : C(OmegaDomain, ℂ)) (ellHatC x))
  have hg : Continuous g :=
    ((F : C(OmegaDomain, ℂ)).continuous.comp continuous_ellHatC).mul
      (Complex.continuous_conj.comp ((G : C(OmegaDomain, ℂ)).continuous.comp continuous_ellHatC))
  rw [omegaPairing_def, omegaPairing_def]
  have h1 : (fun z : ℂ ↦ ((compOmegaAutCLM (inducedOmegaAut ψ) F : C(OmegaDomain, ℂ))
        (ellHatC (z : OnePoint ℂ))) *
      conj ((compOmegaAutCLM (inducedOmegaAut ψ) G : C(OmegaDomain, ℂ))
        (ellHatC (z : OnePoint ℂ))) *
      (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ g (Matrix.specialUnitaryGroup.toPSL U • (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := by
    ext z; simp [g, ellHatC_induced_toPSL U ψ hψ, hψ]
  have h2 : (fun z : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) *
        conj ((G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ g (z : OnePoint ℂ) * (OnePoint.fubiniStudyDensity z : ℂ) := rfl
  rw [h1, h2]
  exact integral_fubiniStudy_comp_orthogonal L (fun x ↦ Matrix.specialUnitaryGroup.toPSL U • x)
    (sphereStereo_symm_toPSL_smul U) hg

/-- The involutive automorphism $T_{z, -\bar{z}} \in \mathcal{M}$ preserves `omegaPairing`. -/
theorem omegaPairing_comp_omegaTzw_neg_conj (z : ℂ) (F G : holomorphicFunctionsOmega) :
    omegaPairing (compOmegaAutCLM (omegaTzw z (-conj z) (mul_neg_conj_ne_one z)) F)
        (compOmegaAutCLM (omegaTzw z (-conj z) (mul_neg_conj_ne_one z)) G) =
      omegaPairing F G := by
  obtain ⟨U, hU⟩ := psiTzw_neg_conj_mem_specialUnitary z
  rw [omegaTzw_def]
  exact omegaPairing_comp_specialUnitary U (psiTzw z (-conj z) (mul_neg_conj_ne_one z)) hU F G

/-- Unitary scaling $\varrho_\gamma$ (`‖γ‖ = 1`) preserves `omegaPairing`. -/
theorem omegaPairing_comp_omegaRho_unit {γ : ℂˣ} (hγ : ‖(γ : ℂ)‖ = 1)
    (F G : holomorphicFunctionsOmega) :
    omegaPairing (compOmegaAutCLM (omegaRho γ) F) (compOmegaAutCLM (omegaRho γ) G) =
      omegaPairing F G := by
  let a : ℂ := (γ : ℂ) ^ (1 / 2 : ℂ)
  have ha0 : a ≠ 0 := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero γ.ne_zero]; exact Complex.exp_ne_zero _
  have ha_sq : a ^ 2 = (γ : ℂ) := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero γ.ne_zero, sq, ← Complex.exp_add,
      show Complex.log (γ : ℂ) * (1 / 2 : ℂ) + Complex.log (γ : ℂ) * (1 / 2 : ℂ) =
        Complex.log (γ : ℂ) by ring, Complex.exp_log γ.ne_zero]
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]
    rw [Complex.cpow_def_of_ne_zero γ.ne_zero, Complex.norm_exp]
    have hre : (Complex.log (γ : ℂ) * (1 / 2 : ℂ)).re = 0 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re, hγ,
        Real.log_one, zero_mul]
    rw [hre, Real.exp_zero]
  have ha_conj : conj a = a⁻¹ := by
    have hmul : a * conj a = 1 := by rw [Complex.mul_conj', ha_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, 0], ![0, a⁻¹]]
  have hdetM : M.det = 1 := by simp [M, mul_inv_cancel₀ ha0]
  have hunit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, ha_conj, inv_mul_cancel₀ ha0, mul_inv_cancel₀ ha0]
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, ⟨hunit, hdetM⟩⟩
  have hψ : ∀ x : OnePoint ℂ, scaleOnePointAut γ x = Matrix.specialUnitaryGroup.toPSL U • x := by
    intro x
    have hgl : (Matrix.specialUnitaryGroup.toSL U : GL (Fin 2) ℂ) =
        GeneralLinearGroup.scalar (Fin 2) (Units.mk0 a⁻¹ (inv_ne_zero ha0)) *
          GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(γ : ℂ), 0], ![0, 1]])
            (by simp [γ.ne_zero]) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j
      · have ha_eq : a = a⁻¹ * (γ : ℂ) := calc
          a = a⁻¹ * a ^ 2 := by field_simp [ha0]
          _ = a⁻¹ * (γ : ℂ) := by rw [ha_sq]
        simpa [U, M] using ha_eq
      · simp [U, M]
      · simp [U, M]
      · simp [U, M]
    rw [Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul, hgl, mul_smul,
      TauCeti.scalar_smul_onePoint_eq_self]
    induction x using OnePoint.rec with
    | infty => simp [smul_infty_eq_ite]
    | coe z => simp [smul_some_eq_ite]
  rw [← inducedOmegaAut_scaleOnePointAut]
  exact omegaPairing_comp_specialUnitary U (scaleOnePointAut γ) hψ F G

/-- The coordinate swap $\mathcal{S}(z, w) = (w, z)$ preserves `omegaPairing`. -/
theorem omegaPairing_comp_omegaSwap (F G : holomorphicFunctionsOmega) :
    omegaPairing (compOmegaAutCLM omegaSwap F) (compOmegaAutCLM omegaSwap G) =
      omegaPairing F G := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    (TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ)
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    orthogonalLinearIsometryEquiv A (TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 3)).2
  have hA : A = Matrix.diagonal ![-1, 1, 1] := by
    dsimp only [A]
    rw [TauCeti.coe_orthogonalDiagonalReflection]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Function.update]
  have hτ : ∀ x : OnePoint ℂ,
      (sphereStereo.symm (negConjOnePoint x) : EuclideanSpace ℝ (Fin 3)) =
        L (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) := by
    intro x
    have hL : ∀ y : EuclideanSpace ℝ (Fin 3), L y = WithLp.toLp 2 ![-(y 0), y 1, y 2] := by
      intro y; ext i; fin_cases i <;>
        simp [L, orthogonalLinearIsometryEquiv, hA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hL, sphereStereo_symm_eq_diffeomorphSphere]
    induction x using OnePoint.rec with
    | infty =>
      rw [negConjOnePoint_infty,
        OnePoint.diffeomorphSphere_infty sphereNorthPole sphereEquatorIso, coe_sphereNorthPole]
      ext i; fin_cases i <;> simp
    | coe z =>
      rw [negConjOnePoint_coe, diffeomorphSphere_coe_coords_aux (-conj z),
        diffeomorphSphere_coe_coords_aux z]
      have hnorm : ‖-conj z‖ = ‖z‖ := by rw [norm_neg, Complex.norm_conj]
      ext i; fin_cases i <;> simp [hnorm]; ring
  have hswap : ∀ x : OnePoint ℂ, omegaSwap (ellHatC x) = ellHatC (negConjOnePoint x) := fun x ↦
    OmegaDomain.ext (Prod.ext rfl (by
      change x = negConjOnePoint (negConjOnePoint x)
      rw [negConjOnePoint_negConjOnePoint]))
  let g : OnePoint ℂ → ℂ := fun x ↦
    (F : C(OmegaDomain, ℂ)) (ellHatC x) * conj ((G : C(OmegaDomain, ℂ)) (ellHatC x))
  have hg : Continuous g :=
    ((F : C(OmegaDomain, ℂ)).continuous.comp continuous_ellHatC).mul
      (Complex.continuous_conj.comp ((G : C(OmegaDomain, ℂ)).continuous.comp continuous_ellHatC))
  rw [omegaPairing_def, omegaPairing_def]
  have h1 : (fun z : ℂ ↦ ((compOmegaAutCLM omegaSwap F : C(OmegaDomain, ℂ))
        (ellHatC (z : OnePoint ℂ))) *
      conj ((compOmegaAutCLM omegaSwap G : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ))) *
      (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ g (negConjOnePoint (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := by
    ext z; simp [g, hswap]
  rw [h1]
  exact integral_fubiniStudy_comp_orthogonal L negConjOnePoint hτ hg

/-- The flip involution $\mathcal{F}$ preserves `omegaPairing`. -/
theorem omegaPairing_comp_omegaFlip (F G : holomorphicFunctionsOmega) :
    omegaPairing (compOmegaAutCLM omegaFlip F) (compOmegaAutCLM omegaFlip G) =
      omegaPairing F G := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![Complex.I, 0]]
  have hunit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hdetM : M.det = 1 := by simp [M]
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, ⟨hunit, hdetM⟩⟩
  have hψ : ∀ x : OnePoint ℂ, invOnePointAut x = Matrix.specialUnitaryGroup.toPSL U • x := by
    intro x
    rw [invOnePointAut_apply, Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul]
    induction x using OnePoint.rec with
    | infty => simp [U, M, smul_infty_eq_ite, Complex.I_ne_zero]
    | coe z =>
      by_cases hz : z = 0
      · subst hz; simp [U, M, smul_some_eq_ite]
      · simp [U, M, smul_some_eq_ite, hz]; field_simp [Complex.I_ne_zero]
  have hfl_id : omegaFlip = omegaSwap * inducedOmegaAut invOnePointAut := by
    rw [inducedOmegaAut_invOnePointAut, ← mul_assoc, omegaSwap_mul_omegaFlip,
      mul_assoc, omegaSwap_mul_self, mul_one]
  have hfl : compOmegaAutCLM omegaFlip F =
      compOmegaAutCLM (inducedOmegaAut invOnePointAut) (compOmegaAutCLM omegaSwap F) := by
    rw [hfl_id, compOmegaAutCLM_mul]
  have hflG : compOmegaAutCLM omegaFlip G =
      compOmegaAutCLM (inducedOmegaAut invOnePointAut) (compOmegaAutCLM omegaSwap G) := by
    rw [hfl_id, compOmegaAutCLM_mul]
  rw [hfl, hflG, omegaPairing_comp_specialUnitary U invOnePointAut hψ,
    omegaPairing_comp_omegaSwap]

/-! ### 2. Self-adjointness of `sphericalLaplaceSphere` via $2$D integration by parts -/

private noncomputable def dx (k : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ k z 1
private noncomputable def dy (k : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ k z Complex.I

private lemma dx_def (k : ℂ → ℂ) (z : ℂ) : dx k z = fderiv ℝ k z 1 := rfl
private lemma dy_def (k : ℂ → ℂ) (z : ℂ) : dy k z = fderiv ℝ k z Complex.I := rfl

private lemma four_mul_wirtingerZZBar_eq {k : ℂ → ℂ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (z : ℂ) :
    4 * wirtingerZZBar k z = dx (dx k) z + dy (dy k) z := by
  have hk_d : ∀ u, DifferentiableAt ℝ k u := fun u ↦ (hk.differentiable (by simp)).differentiableAt
  have hk_f : Differentiable ℝ (fderiv ℝ k) :=
    (hk.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hdx_d : Differentiable ℝ (dx k) := fun u ↦
    (hk_f u).clm_apply (differentiableAt_const 1)
  have hdy_d : Differentiable ℝ (dy k) := fun u ↦
    (hk_f u).clm_apply (differentiableAt_const Complex.I)
  have hev_bar : wirtingerZBar k =
      fun u ↦ (2 : ℂ)⁻¹ * (dx k u + Complex.I * dy k u) := by
    ext u; rw [wirtingerZBar_def, dx, dy]
  have hdz_bar_fd : HasFDerivAt (wirtingerZBar k)
      ((2 : ℂ)⁻¹ • (fderiv ℝ (dx k) z + Complex.I • fderiv ℝ (dy k) z)) z := by
    rw [hev_bar]
    exact (((hdx_d z).hasFDerivAt.add
      ((hdy_d z).hasFDerivAt.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hsymm : fderiv ℝ (fderiv ℝ k) z 1 Complex.I = fderiv ℝ (fderiv ℝ k) z Complex.I 1 :=
    second_derivative_symmetric (fun y ↦ (hk_d y).hasFDerivAt) (hk_f z).hasFDerivAt 1 Complex.I
  have hclm_dx : fderiv ℝ (dx k) z =
      (ContinuousLinearMap.apply ℝ ℂ 1).comp (fderiv ℝ (fderiv ℝ k) z) :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z (hk_f z).hasFDerivAt).fderiv
  have hclm_dy : fderiv ℝ (dy k) z =
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).comp (fderiv ℝ (fderiv ℝ k) z) :=
    ((ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z (hk_f z).hasFDerivAt).fderiv
  have hxy : dx (dy k) z = dy (dx k) z := by
    rw [dx, dy, hclm_dx, hclm_dy]
    exact hsymm.symm.symm
  rw [wirtingerZZBar_def, wirtingerZ_def, hdz_bar_fd.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← dx_def, ← dx_def, ← dy_def, ← dy_def, hxy]
  linear_combination -dy (dy k) z * Complex.I_sq

private lemma dx_conj {k : ℂ → ℂ} {z : ℂ} (hk : DifferentiableAt ℝ k z) :
    dx (fun u ↦ conj (k u)) z = conj (dx k z) := by
  have h := (Complex.conjCLE.hasFDerivAt.comp z hk.hasFDerivAt).fderiv
  rw [dx, dx, show (fun u ↦ conj (k u)) = Complex.conjCLE ∘ k from rfl, h]
  rfl

private lemma dy_conj {k : ℂ → ℂ} {z : ℂ} (hk : DifferentiableAt ℝ k z) :
    dy (fun u ↦ conj (k u)) z = conj (dy k z) := by
  have h := (Complex.conjCLE.hasFDerivAt.comp z hk.hasFDerivAt).fderiv
  rw [dy, dy, show (fun u ↦ conj (k u)) = Complex.conjCLE ∘ k from rfl, h]
  rfl

private lemma contDiff_conj_smoothSphere (g : smoothFunctionsSphere) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ conj ((g : C(OnePoint ℂ, ℂ)) u)) :=
  Complex.conjCLE.contDiff.comp
    (isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp g.2)).1

private lemma hasDerivAt_x {k : ℂ → ℂ} (hk : Differentiable ℝ k) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ k ((t : ℂ) + Complex.I * (y : ℂ)))
      (dx k ((x : ℂ) + Complex.I * (y : ℂ))) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (y : ℂ)) 1 x :=
    ((hasDerivAt_id x).ofReal_comp.add_const (Complex.I * (y : ℂ))).congr_deriv (by simp)
  exact (hk ((x : ℂ) + Complex.I * (y : ℂ))).hasFDerivAt.comp_hasDerivAt x hline

private lemma hasDerivAt_y {k : ℂ → ℂ} (hk : Differentiable ℝ k) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ k ((x : ℂ) + Complex.I * (t : ℂ)))
      (dy k ((x : ℂ) + Complex.I * (y : ℂ))) y := by
  have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + Complex.I * (t : ℂ)) Complex.I y := by
    have ht := (hasDerivAt_id y).ofReal_comp.const_mul Complex.I
    simpa using ht.const_add (x : ℂ)
  exact (hk ((x : ℂ) + Complex.I * (y : ℂ))).hasFDerivAt.comp_hasDerivAt y hline

private lemma smoothSphere_decay (φ : smoothFunctionsSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z : ℂ, ‖(φ : C(OnePoint ℂ, ℂ)) z‖ ≤ C) ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ →
        ‖fderiv ℝ (fun u : ℂ ↦ (φ : C(OnePoint ℂ, ℂ)) u) z‖ ≤ C / ‖z‖ ^ 2) := by
  have hbd0 : BddAbove (Set.range fun x : OnePoint ℂ ↦ ‖(φ : C(OnePoint ℂ, ℂ)) x‖) :=
    (isCompact_univ.image (continuous_norm.comp (φ : C(OnePoint ℂ, ℂ)).continuous)).bddAbove.mono
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, mem_univ x, rfl⟩)
  obtain ⟨M₀, hM₀⟩ := hbd0
  let φ₂ : ℂ → ℂ := fun w ↦ (φ : C(OnePoint ℂ, ℂ)) (OnePoint.invChart.symm w)
  have hφ₂ : ContDiff ℝ (⊤ : ℕ∞) φ₂ :=
    (isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp φ.2)).2
  have hfderiv_cont : Continuous (fderiv ℝ φ₂) := hφ₂.continuous_fderiv (by simp)
  have hbd1 : BddAbove ((fun w : ℂ ↦ ‖fderiv ℝ φ₂ w‖) '' Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image (continuous_norm.comp hfderiv_cont)).bddAbove
  obtain ⟨M₁, hM₁⟩ := hbd1
  let C : ℝ := max 0 (max M₀ M₁)
  refine ⟨C, le_max_left _ _, fun z ↦ (hM₀ ⟨z, rfl⟩).trans (le_trans (le_max_left _ _)
    (le_max_right _ _)), fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv_ball : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hM₁_le : ‖fderiv ℝ φ₂ z⁻¹‖ ≤ C :=
    (hM₁ ⟨z⁻¹, hinv_ball, rfl⟩).trans ((le_max_right M₀ M₁).trans (le_max_right 0 _))
  have hev : (fun u : ℂ ↦ (φ : C(OnePoint ℂ, ℂ)) u) =ᶠ[𝓝 z] (φ₂ ∘ Inv.inv) := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with u hu
    dsimp only [φ₂, Function.comp_apply]
    rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hu), inv_inv]
  have hfd_inv : HasFDerivAt (Inv.inv : ℂ → ℂ)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ
  have hfd_comp := ((hφ₂.differentiable (by simp) z⁻¹).hasFDerivAt.comp z hfd_inv)
  rw [hev.fderiv_eq, hfd_comp.fderiv]
  have hnorm_inv : ‖(ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ‖ ≤
      (‖z‖ ^ 2)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_neg, norm_neg,
      Complex.norm_mul, norm_inv, norm_pow]
    rw [mul_comm]
  calc ‖(fderiv ℝ φ₂ z⁻¹).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ)‖
      ≤ ‖fderiv ℝ φ₂ z⁻¹‖ *
          ‖(ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * (‖z‖ ^ 2)⁻¹ := mul_le_mul hM₁_le hnorm_inv (norm_nonneg _) (le_max_left _ _)
    _ = C / ‖z‖ ^ 2 := by rw [div_eq_mul_inv]

/-- Self-adjointness of `sphericalLaplaceSphere` with respect to `fubiniStudyDensity` on
$C^\infty(\widehat{\mathbb{C}})$ via $2$D integration by parts. -/
theorem integral_sphericalLaplaceSphere_mul_conj_eq (f g : smoothFunctionsSphere) :
    ∫ z : ℂ, sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj ((g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ) =
      ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (sphericalLaplaceSphere (g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := by
  let F : ℂ → ℂ := fun z ↦ (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)
  let G : ℂ → ℂ := fun z ↦ (g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)
  let H : ℂ → ℂ := fun z ↦ conj (G z)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp f.2)).1
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    (isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp g.2)).1
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_conj_smoothSphere g
  have hF_d : Differentiable ℝ F := hF_cd.differentiable (by simp)
  have hH_d : Differentiable ℝ H := hH_cd.differentiable (by simp)
  have hdxF_d : Differentiable ℝ (dx F) :=
    ((hF_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
      (differentiable_const 1)
  have hdyF_d : Differentiable ℝ (dy F) :=
    ((hF_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
      (differentiable_const Complex.I)
  have hdxH_d : Differentiable ℝ (dx H) :=
    ((hH_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
      (differentiable_const 1)
  have hdyH_d : Differentiable ℝ (dy H) :=
    ((hH_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
      (differentiable_const Complex.I)
  let L1 : ℂ → ℂ := fun z ↦
    sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
      conj ((g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ)
  let L2 : ℂ → ℂ := fun z ↦
    (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
      conj (sphericalLaplaceSphere (g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ)
  have hL1_int : Integrable L1 := by
    let φ1 : C(OnePoint ℂ, ℂ) :=
      ⟨fun x ↦ sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) x * conj ((g : C(OnePoint ℂ, ℂ)) x),
        ((mem_smoothFunctionsSphere_iff.mp f.2).sphericalLaplaceSphere.continuous).mul
          (Complex.continuous_conj.comp (g : C(OnePoint ℂ, ℂ)).continuous)⟩
    refine ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul
        ‖φ1‖).mono'
      ((φ1.continuous.comp OnePoint.continuous_coe).mul (Complex.continuous_ofReal.comp
        (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hd := (OnePoint.fubiniStudyDensity_pos z).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ1 (z : OnePoint ℂ)) hd
  have hL2_int : Integrable L2 := by
    let φ2 : C(OnePoint ℂ, ℂ) :=
      ⟨fun x ↦ (f : C(OnePoint ℂ, ℂ)) x * conj (sphericalLaplaceSphere (g : C(OnePoint ℂ, ℂ)) x),
        (f : C(OnePoint ℂ, ℂ)).continuous.mul (Complex.continuous_conj.comp
          (mem_smoothFunctionsSphere_iff.mp g.2).sphericalLaplaceSphere.continuous)⟩
    refine ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul
        ‖φ2‖).mono'
      ((φ2.continuous.comp OnePoint.continuous_coe).mul (Complex.continuous_ofReal.comp
        (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hd := (OnePoint.fubiniStudyDensity_pos z).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ2 (z : OnePoint ℂ)) hd
  let Φ : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * (L1 z - L2 z)
  have hΦ_int : Integrable Φ := (hL1_int.sub hL2_int).const_mul (Real.pi : ℂ)
  have hΦ_eq : ∀ z : ℂ, Φ z =
      ((dx (dx F) z + dy (dy F) z) * H z - F z * (dx (dx H) z + dy (dy H) z)) := fun z ↦ by
    have h4F : (4 : ℂ) * wirtingerZZBar F z = dx (dx F) z + dy (dy F) z :=
      four_mul_wirtingerZZBar_eq hF_cd z
    have h4H : (4 : ℂ) * wirtingerZZBar H z = dx (dx H) z + dy (dy H) z :=
      four_mul_wirtingerZZBar_eq hH_cd z
    have hconj_w : conj (wirtingerZZBar G z) = wirtingerZZBar H z := by
      have h4G : (4 : ℂ) * wirtingerZZBar G z = dx (dx G) z + dy (dy G) z :=
        four_mul_wirtingerZZBar_eq hG_cd z
      have hdx2 : dx (dx H) z = conj (dx (dx G) z) := by
        have h1 : dx H = fun u ↦ conj (dx G u) :=
          funext fun u ↦ dx_conj (hG_cd.differentiable (by simp) u)
        rw [h1]; exact dx_conj
          (((hG_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
            (differentiable_const 1) z)
      have hdy2 : dy (dy H) z = conj (dy (dy G) z) := by
        have h1 : dy H = fun u ↦ conj (dy G u) :=
          funext fun u ↦ dy_conj (hG_cd.differentiable (by simp) u)
        rw [h1]; exact dy_conj
          (((hG_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).clm_apply
            (differentiable_const Complex.I) z)
      apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      rw [h4H, hdx2, hdy2, ← map_add, ← h4G, map_mul, map_ofNat]
    have hdens : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * (OnePoint.fubiniStudyDensity z : ℂ) =
        (Real.pi : ℂ)⁻¹ := by
      rw [OnePoint.fubiniStudyDensity_def]; push_cast
      have h1z : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : 1 + ‖z‖ ^ 2 ≠ 0)
      field_simp [h1z, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    dsimp [Φ, L1, L2]
    rw [sphericalLaplaceSphere_coe, sphericalLaplaceSphere_coe, sphericalLaplaceChart_def,
      sphericalLaplaceChart_def, map_mul, map_mul, map_ofNat, map_pow, Complex.conj_ofReal,
      hconj_w]
    change (Real.pi : ℂ) *
        (4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar F z * H z *
            (OnePoint.fubiniStudyDensity z : ℂ) -
          F z * (4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar H z) *
            (OnePoint.fubiniStudyDensity z : ℂ)) = _
    calc (Real.pi : ℂ) *
          (4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar F z * H z *
              (OnePoint.fubiniStudyDensity z : ℂ) -
            F z * (4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar H z) *
              (OnePoint.fubiniStudyDensity z : ℂ))
        = (Real.pi : ℂ) * (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * (OnePoint.fubiniStudyDensity z : ℂ)) *
            ((4 * wirtingerZZBar F z) * H z - F z * (4 * wirtingerZZBar H z)) := by ring
      _ = _ := by
        rw [hdens, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul, h4F, h4H]
  obtain ⟨Cf, hCf0, hCf_bd, hCf_der⟩ := smoothSphere_decay f
  obtain ⟨Cg, hCg0, hCg_bd, hCg_der⟩ := smoothSphere_decay g
  let C : ℝ := max Cf Cg
  have hC0 : 0 ≤ C := le_max_of_le_left hCf0
  have hF_bd : ∀ z : ℂ, ‖F z‖ ≤ C := fun z ↦ (hCf_bd z).trans (le_max_left _ _)
  have hH_bd : ∀ z : ℂ, ‖H z‖ ≤ C := fun z ↦ by
    calc ‖H z‖ = ‖G z‖ := Complex.norm_conj (G z)
      _ ≤ Cg := hCg_bd z
      _ ≤ C := le_max_right Cf Cg
  have hF_der : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖fderiv ℝ F z‖ ≤ C / ‖z‖ ^ 2 := fun z hz ↦
    (hCf_der z hz).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hH_der : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖fderiv ℝ H z‖ ≤ C / ‖z‖ ^ 2 := fun z hz ↦ by
    have heq : fderiv ℝ H z = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G z) :=
      (Complex.conjCLE.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [heq]
    calc ‖Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ G z)‖
        ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖fderiv ℝ G z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (Cg / ‖z‖ ^ 2) := by
          refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_)
            (hCg_der z hz) (norm_nonneg _) zero_le_one
          simp
      _ ≤ C / ‖z‖ ^ 2 := by
          rw [one_mul]; exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hbox_bound : ∀ (N : ℕ),
      ‖∫ x in (-(N + 1 : ℝ))..(N + 1 : ℝ),
        ∫ y in (-(N + 1 : ℝ))..(N + 1 : ℝ), Φ ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤
        16 * C ^ 2 / (N + 1 : ℝ) := by
    intro N
    let R : ℝ := (N : ℝ) + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hR0 : 0 < R := by linarith
    have hF_dx_cd : ContDiff ℝ (⊤ : ℕ∞) (dx F) :=
      (hF_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hF_dy_cd : ContDiff ℝ (⊤ : ℕ∞) (dy F) :=
      (hF_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hH_dx_cd : ContDiff ℝ (⊤ : ℕ∞) (dx H) :=
      (hH_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hH_dy_cd : ContDiff ℝ (⊤ : ℕ∞) (dy H) :=
      (hH_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hdx2F_c : Continuous (dx (dx F)) :=
      (hF_dx_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdy2F_c : Continuous (dy (dy F)) :=
      (hF_dy_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdx2H_c : Continuous (dx (dx H)) :=
      (hH_dx_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdy2H_c : Continuous (dy (dy H)) :=
      (hH_dy_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
    have hφ_c : Continuous φ :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    let Ax : ℂ → ℂ := fun z ↦ dx (dx F) z * H z - F z * dx (dx H) z
    let Ay : ℂ → ℂ := fun z ↦ dy (dy F) z * H z - F z * dy (dy H) z
    let Bx : ℂ → ℂ := fun z ↦ dx F z * H z - F z * dx H z
    let By : ℂ → ℂ := fun z ↦ dy F z * H z - F z * dy H z
    have hAx_c : Continuous (Ax ∘ φ) :=
      ((hdx2F_c.comp hφ_c).mul (hH_cd.continuous.comp hφ_c)).sub
        ((hF_cd.continuous.comp hφ_c).mul (hdx2H_c.comp hφ_c))
    have hAy_c : Continuous (Ay ∘ φ) :=
      ((hdy2F_c.comp hφ_c).mul (hH_cd.continuous.comp hφ_c)).sub
        ((hF_cd.continuous.comp hφ_c).mul (hdy2H_c.comp hφ_c))
    have hΦ_split : ∀ p : ℝ × ℝ, Φ (φ p) = Ax (φ p) + Ay (φ p) := fun p ↦ by
      rw [hΦ_eq]; dsimp [Ax, Ay]; ring
    have hint_in : ∀ x : ℝ,
        ∫ y in (-R)..R, Φ (φ (x, y)) =
          (∫ y in (-R)..R, Ax (φ (x, y))) + (∫ y in (-R)..R, Ay (φ (x, y))) := fun x ↦ by
      have h1 : IntervalIntegrable (fun y ↦ Ax (φ (x, y))) volume (-R) R :=
        (hAx_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun y ↦ Ay (φ (x, y))) volume (-R) R :=
        (hAy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      simp_rw [show (fun y ↦ Φ (φ (x, y))) = fun y ↦ Ax (φ (x, y)) + Ay (φ (x, y)) from
        funext fun y ↦ hΦ_split (x, y)]
      exact intervalIntegral.integral_add h1 h2
    have hAx_out : IntervalIntegrable (fun x ↦ ∫ y in (-R)..R, Ax (φ (x, y))) volume (-R) R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ Ax (φ (x, y))) (hAx_c.comp (continuous_fst.prodMk continuous_snd))
        (-R) R).intervalIntegrable _ _
    have hAy_out : IntervalIntegrable (fun x ↦ ∫ y in (-R)..R, Ay (φ (x, y))) volume (-R) R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ Ay (φ (x, y))) (hAy_c.comp (continuous_fst.prodMk continuous_snd))
        (-R) R).intervalIntegrable _ _
    have hsplit_out :
        (∫ x in (-R)..R, ∫ y in (-R)..R, Φ (φ (x, y))) =
          (∫ x in (-R)..R, ∫ y in (-R)..R, Ax (φ (x, y))) +
            (∫ x in (-R)..R, ∫ y in (-R)..R, Ay (φ (x, y))) := by
      simp_rw [hint_in]
      exact intervalIntegral.integral_add hAx_out hAy_out
    have hAx_intOn : IntegrableOn (Function.uncurry fun x y ↦ Ax (φ (x, y)))
        (uIoc (-R) R ×ˢ uIoc (-R) R) := by
      refine ((hAx_c.comp (continuous_fst.prodMk continuous_snd)).continuousOn.integrableOn_compact
        ((isCompact_uIcc (a := -R) (b := R)).prod
          (isCompact_uIcc (a := -R) (b := R)))).mono_set ?_
      exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
    have hAx_swap :
        (∫ x in (-R)..R, ∫ y in (-R)..R, Ax (φ (x, y))) =
          ∫ y in (-R)..R, ∫ x in (-R)..R, Ax (φ (x, y)) :=
      MeasureTheory.intervalIntegral_intervalIntegral_swap hAx_intOn
    have hFTCx : ∀ y : ℝ, ∫ x in (-R)..R, Ax (φ (x, y)) = Bx (φ (R, y)) - Bx (φ (-R, y)) :=
      fun y ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
        (f := fun x ↦ Bx (φ (x, y))) (f' := fun x ↦ Ax (φ (x, y))) (fun x _ ↦ ?_)
        ((hAx_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      have hd1 := (hasDerivAt_x hdxF_d x y).mul (hasDerivAt_x hH_d x y)
      have hd2 := (hasDerivAt_x hF_d x y).mul (hasDerivAt_x hdxH_d x y)
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp [Ax]; ring
    have hFTCy : ∀ x : ℝ, ∫ y in (-R)..R, Ay (φ (x, y)) = By (φ (x, R)) - By (φ (x, -R)) :=
      fun x ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
        (f := fun y ↦ By (φ (x, y))) (f' := fun y ↦ Ay (φ (x, y))) (fun y _ ↦ ?_)
        ((hAy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      have hd1 := (hasDerivAt_y hdyF_d x y).mul (hasDerivAt_y hH_d x y)
      have hd2 := (hasDerivAt_y hF_d x y).mul (hasDerivAt_y hdyH_d x y)
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp [Ay]; ring
    have hbd_Bx : ∀ z : ℂ, R ≤ ‖z‖ → ‖Bx z‖ ≤ 2 * C ^ 2 / R ^ 2 := fun z hz ↦ by
      have hz1 : 1 ≤ ‖z‖ := hR1.trans hz
      have hR2 : R ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR0.le hz 2
      have hdxFz : ‖dx F z‖ ≤ C / R ^ 2 := calc
        ‖dx F z‖ = ‖fderiv ℝ F z 1‖ := rfl
        _ ≤ ‖fderiv ℝ F z‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ F z‖ := by simp
        _ ≤ C / ‖z‖ ^ 2 := hF_der z hz1
        _ ≤ C / R ^ 2 := div_le_div_of_nonneg_left hC0 (by positivity) hR2
      have hdxHz : ‖dx H z‖ ≤ C / R ^ 2 := calc
        ‖dx H z‖ = ‖fderiv ℝ H z 1‖ := rfl
        _ ≤ ‖fderiv ℝ H z‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ H z‖ := by simp
        _ ≤ C / ‖z‖ ^ 2 := hH_der z hz1
        _ ≤ C / R ^ 2 := div_le_div_of_nonneg_left hC0 (by positivity) hR2
      calc ‖Bx z‖ ≤ ‖dx F z * H z‖ + ‖F z * dx H z‖ := norm_sub_le _ _
        _ = ‖dx F z‖ * ‖H z‖ + ‖F z‖ * ‖dx H z‖ := by simp only [norm_mul]
        _ ≤ (C / R ^ 2) * C + C * (C / R ^ 2) := add_le_add
            (mul_le_mul hdxFz (hH_bd z) (norm_nonneg _) (by positivity))
            (mul_le_mul (hF_bd z) hdxHz (norm_nonneg _) hC0)
        _ = 2 * C ^ 2 / R ^ 2 := by ring
    have hbd_By : ∀ z : ℂ, R ≤ ‖z‖ → ‖By z‖ ≤ 2 * C ^ 2 / R ^ 2 := fun z hz ↦ by
      have hz1 : 1 ≤ ‖z‖ := hR1.trans hz
      have hR2 : R ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR0.le hz 2
      have hdyFz : ‖dy F z‖ ≤ C / R ^ 2 := calc
        ‖dy F z‖ = ‖fderiv ℝ F z Complex.I‖ := rfl
        _ ≤ ‖fderiv ℝ F z‖ * ‖Complex.I‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ F z‖ := by simp
        _ ≤ C / ‖z‖ ^ 2 := hF_der z hz1
        _ ≤ C / R ^ 2 := div_le_div_of_nonneg_left hC0 (by positivity) hR2
      have hdyHz : ‖dy H z‖ ≤ C / R ^ 2 := calc
        ‖dy H z‖ = ‖fderiv ℝ H z Complex.I‖ := rfl
        _ ≤ ‖fderiv ℝ H z‖ * ‖Complex.I‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ H z‖ := by simp
        _ ≤ C / ‖z‖ ^ 2 := hH_der z hz1
        _ ≤ C / R ^ 2 := div_le_div_of_nonneg_left hC0 (by positivity) hR2
      calc ‖By z‖ ≤ ‖dy F z * H z‖ + ‖F z * dy H z‖ := norm_sub_le _ _
        _ = ‖dy F z‖ * ‖H z‖ + ‖F z‖ * ‖dy H z‖ := by simp only [norm_mul]
        _ ≤ (C / R ^ 2) * C + C * (C / R ^ 2) := add_le_add
            (mul_le_mul hdyFz (hH_bd z) (norm_nonneg _) (by positivity))
            (mul_le_mul (hF_bd z) hdyHz (norm_nonneg _) hC0)
        _ = 2 * C ^ 2 / R ^ 2 := by ring
    have hnorm_re : ∀ x y : ℝ, |x| ≤ ‖φ (x, y)‖ := fun x y ↦ by
      have hre : (φ (x, y)).re = x := by simp [φ]
      simpa only [hre] using Complex.abs_re_le_norm (φ (x, y))
    have hnorm_im : ∀ x y : ℝ, |y| ≤ ‖φ (x, y)‖ := fun x y ↦ by
      have him : (φ (x, y)).im = y := by simp [φ]
      simpa only [him] using Complex.abs_im_le_norm (φ (x, y))
    have hIx_bd : ‖∫ x in (-R)..R, ∫ y in (-R)..R, Ax (φ (x, y))‖ ≤ 8 * C ^ 2 / R := by
      rw [hAx_swap]; simp_rw [hFTCx]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun y ↦ Bx (φ (R, y)) - Bx (φ (-R, y))) (C := 4 * C ^ 2 / R ^ 2)
        (fun y _ ↦ by
          have hr1 : R ≤ ‖φ (R, y)‖ := le_trans (le_abs_self R) (hnorm_re R y)
          have hr2 : R ≤ ‖φ (-R, y)‖ :=
            le_trans (by rw [abs_neg]; exact le_abs_self R) (hnorm_re (-R) y)
          calc ‖Bx (φ (R, y)) - Bx (φ (-R, y))‖
              ≤ ‖Bx (φ (R, y))‖ + ‖Bx (φ (-R, y))‖ := norm_sub_le _ _
            _ ≤ 2 * C ^ 2 / R ^ 2 + 2 * C ^ 2 / R ^ 2 :=
                add_le_add (hbd_Bx _ hr1) (hbd_Bx _ hr2)
            _ = 4 * C ^ 2 / R ^ 2 := by ring)
      have habs : |R - -R| = 2 * R := by
        rw [show R - -R = 2 * R by ring]; exact abs_of_pos (by positivity)
      rw [habs] at hle
      calc ‖∫ y in (-R)..R, Bx (φ (R, y)) - Bx (φ (-R, y))‖
          ≤ 4 * C ^ 2 / R ^ 2 * (2 * R) := hle
        _ = 8 * C ^ 2 / R := by field_simp [hR0.ne']; ring
    have hIy_bd : ‖∫ x in (-R)..R, ∫ y in (-R)..R, Ay (φ (x, y))‖ ≤ 8 * C ^ 2 / R := by
      simp_rw [hFTCy]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun x ↦ By (φ (x, R)) - By (φ (x, -R))) (C := 4 * C ^ 2 / R ^ 2)
        (fun x _ ↦ by
          have hr1 : R ≤ ‖φ (x, R)‖ := le_trans (le_abs_self R) (hnorm_im x R)
          have hr2 : R ≤ ‖φ (x, -R)‖ :=
            le_trans (by rw [abs_neg]; exact le_abs_self R) (hnorm_im x (-R))
          calc ‖By (φ (x, R)) - By (φ (x, -R))‖
              ≤ ‖By (φ (x, R))‖ + ‖By (φ (x, -R))‖ := norm_sub_le _ _
            _ ≤ 2 * C ^ 2 / R ^ 2 + 2 * C ^ 2 / R ^ 2 :=
                add_le_add (hbd_By _ hr1) (hbd_By _ hr2)
            _ = 4 * C ^ 2 / R ^ 2 := by ring)
      have habs : |R - -R| = 2 * R := by
        rw [show R - -R = 2 * R by ring]; exact abs_of_pos (by positivity)
      rw [habs] at hle
      calc ‖∫ x in (-R)..R, By (φ (x, R)) - By (φ (x, -R))‖
          ≤ 4 * C ^ 2 / R ^ 2 * (2 * R) := hle
        _ = 8 * C ^ 2 / R := by field_simp [hR0.ne']; ring
    rw [hsplit_out]
    calc ‖(∫ x in (-R)..R, ∫ y in (-R)..R, Ax (φ (x, y))) +
            (∫ x in (-R)..R, ∫ y in (-R)..R, Ay (φ (x, y)))‖
        ≤ ‖∫ x in (-R)..R, ∫ y in (-R)..R, Ax (φ (x, y))‖ +
            ‖∫ x in (-R)..R, ∫ y in (-R)..R, Ay (φ (x, y))‖ := norm_add_le _ _
      _ ≤ 8 * C ^ 2 / R + 8 * C ^ 2 / R := add_le_add hIx_bd hIy_bd
      _ = 16 * C ^ 2 / R := by ring
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Φ ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hΨ_eq : Ψ = Φ ∘ Complex.measurableEquivRealProd.symm := funext fun p ↦ by
    dsimp [Ψ]; congr 1
    apply Complex.ext <;> simp
  have hΨ_int : Integrable Ψ := by
    rw [hΨ_eq]
    exact hmp.integrable_comp_of_integrable hΦ_int
  have hΨ_integral : ∫ p : ℝ × ℝ, Ψ p = ∫ z : ℂ, Φ z := by
    rw [hΨ_eq, Function.comp_def, hmp.integral_comp']
  let s : ℕ → Set (ℝ × ℝ) := fun N ↦
    Ioc (-(N + 1 : ℝ)) (N + 1 : ℝ) ×ˢ Ioc (-(N + 1 : ℝ)) (N + 1 : ℝ)
  have hs_meas : ∀ N : ℕ, MeasurableSet (s N) := fun N ↦
    measurableSet_Ioc.prod measurableSet_Ioc
  have hbox_eq : ∀ N : ℕ, ∫ p : ℝ × ℝ, (s N).indicator Ψ p =
      ∫ x in (-(N + 1 : ℝ))..(N + 1 : ℝ),
        ∫ y in (-(N + 1 : ℝ))..(N + 1 : ℝ), Φ ((x : ℂ) + Complex.I * (y : ℂ)) := fun N ↦ by
    let R : ℝ := (N : ℝ) + 1
    have hRle : -R ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦
        Set.indicator_of_notMem hp _)]
    rw [setIntegral_congr_fun (hs_meas N) (fun p hp ↦ Set.indicator_of_mem hp _)]
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod Ψ (hΨ_int.integrableOn)]
    rw [← intervalIntegral.integral_of_le hRle]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_of_le hRle]
  have htend_box : Tendsto (fun N : ℕ ↦ ∫ p : ℝ × ℝ, (s N).indicator Ψ p) atTop (𝓝 0) := by
    simp_rw [hbox_eq]
    have hinv : Tendsto (fun N : ℕ ↦ 16 * C ^ 2 / (N + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) hbox_bound hinv
  have htend_dom : Tendsto (fun N : ℕ ↦ ∫ p : ℝ × ℝ, (s N).indicator Ψ p)
      atTop (𝓝 (∫ p : ℝ × ℝ, Ψ p)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun p ↦ ‖Ψ p‖)
      (fun N ↦ hΨ_int.aestronglyMeasurable.indicator (hs_meas N)) hΨ_int.norm
      (fun N ↦ Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · by_cases hp : p ∈ s N
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max |p.1| |p.2|)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hN₀' : max |p.1| |p.2| < (N : ℝ) + 1 :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
      have h1 : |p.1| < (N : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) hN₀'
      have h2 : |p.2| < (N : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) hN₀'
      have hmem : p ∈ s N := ⟨⟨by linarith [neg_abs_le p.1],
        (le_abs_self p.1 |>.trans_lt h1).le⟩,
        ⟨by linarith [neg_abs_le p.2], (le_abs_self p.2 |>.trans_lt h2).le⟩⟩
      exact Set.indicator_of_mem hmem Ψ
  have hΦ_zero : ∫ z : ℂ, Φ z = 0 := by
    rw [← hΨ_integral]
    exact tendsto_nhds_unique htend_dom htend_box
  have hsub_zero : (Real.pi : ℂ) * ∫ z : ℂ, L1 z - L2 z = 0 := by
    rwa [← integral_const_mul]
  have hint_sub : ∫ z : ℂ, L1 z - L2 z = 0 :=
    (mul_eq_zero.mp hsub_zero).resolve_left (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [integral_sub hL1_int hL2_int, sub_eq_zero] at hint_sub
  exact hint_sub

/-! ### 3. Completeness of $\{P_n^{-m}\}$ and synthesis for spherical Laplacian eigenfunctions -/

private lemma shadowSphereFun_pfmOmega_deg_one (x : OnePoint ℂ) :
    shadowSphereFun (pfmOmega 1 0) x =
      -(((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) 2 : ℝ) : ℂ) ∧
    shadowSphereFun (pfmOmega 1 1) x =
      ((((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) -
        Complex.I * (((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ)) / 2 ∧
    shadowSphereFun (pfmOmega 1 (-1)) x =
      -((((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
        Complex.I * (((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ)) / 2 := by
  let σ : ComplexTwoSphere := realToComplexSphere (sphereStereo.symm x)
  have hσ_eq : complexSphereToOmega σ = ellHatC x := by
    rw [complexSphereToOmega_realToComplexSphere, Diffeomorph.apply_symm_apply]
  have h0 :=
    complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere (m := 1) (n := 0) (by norm_num) σ
  have h1 :=
    complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere (m := 1) (n := 1) (by norm_num) σ
  have hm1 :=
    complexSphericalHarmonicHat_pfmOmega_neg_of_mem_sphere (m := 1) (n := 1) (by norm_num) σ
  rw [complexSphericalHarmonicHat_of_mem_sphere, coe_pfmOmega_apply, hσ_eq] at h0 h1 hm1
  have hj00 : (Polynomial.jacobiPoly ℂ (0 : ℂ) (0 : ℂ) 1).eval ((σ : Fin 3 → ℂ) 2) =
      (σ : Fin 3 → ℂ) 2 := by
    rw [Polynomial.jacobiPoly_one]; norm_num
  have hj11 : (Polynomial.jacobiPoly ℂ (1 : ℂ) (1 : ℂ) 0).eval ((σ : Fin 3 → ℂ) 2) = 1 := by
    rw [Polynomial.jacobiPoly_zero, Polynomial.eval_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    mul_one, hj00, hj11] at h0 h1 hm1
  simp only [σ, coe_realToComplexSphere_apply] at h0 h1 hm1
  refine ⟨?_, ?_, ?_⟩
  · rw [shadowSphereFun_apply, coe_pfmOmega_apply, h0]; simp
  · rw [shadowSphereFun_apply, coe_pfmOmega_apply, h1]; ring
  · rw [shadowSphereFun_apply, coe_pfmOmega_apply, hm1]; ring

private lemma starSubalgebra_sphere_dense :
    ∀ (h : C(OnePoint ℂ, ℂ)) (ε : ℝ), 0 < ε →
      ∃ F : holomorphicFunctionsOmega,
        ∀ x : OnePoint ℂ, ‖shadowSphereFun F x - h x‖ < ε := by
  let P : Fin 3 → holomorphicFunctionsOmega :=
    ![pfmOmega 1 1 - pfmOmega 1 (-1),
      Complex.I • (pfmOmega 1 1 + pfmOmega 1 (-1)),
      -pfmOmega 1 0]
  let c : Fin 3 → C(OnePoint ℂ, ℂ) :=
    fun k ↦ ((shadowSphereAlgHom (P k) : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ))
  have hc_real : ∀ k : Fin 3, ∀ x : OnePoint ℂ,
      c k x = (((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) k : ℝ) : ℂ) := by
    intro k x
    dsimp only [c]
    rw [shadowSphereAlgHom_apply]
    obtain ⟨h0, h1, hm1⟩ := shadowSphereFun_pfmOmega_deg_one x
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · change shadowSphereFun (pfmOmega 1 1 - pfmOmega 1 (-1)) x = _
      rw [shadowSphereFun_apply, Subalgebra.coe_sub, ContinuousMap.sub_apply,
        ← shadowSphereFun_apply, ← shadowSphereFun_apply, h1, hm1]; ring
    · change shadowSphereFun (Complex.I • (pfmOmega 1 1 + pfmOmega 1 (-1))) x = _
      rw [shadowSphereFun_apply, Subalgebra.coe_smul, Subalgebra.coe_add, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, smul_eq_mul, ← shadowSphereFun_apply, ← shadowSphereFun_apply,
        h1, hm1]
      ring_nf; rw [Complex.I_sq]; ring
    · change shadowSphereFun (-pfmOmega 1 0) x = _
      rw [shadowSphereFun_apply, Subalgebra.coe_neg, ContinuousMap.neg_apply,
        ← shadowSphereFun_apply, h0]; ring
  have hc_star : ∀ k : Fin 3, star (c k) = c k := fun k ↦ by
    ext x; simp [hc_real k x]
  let A0 : Subalgebra ℂ C(OnePoint ℂ, ℂ) := Algebra.adjoin ℂ (Set.range c)
  let A : StarSubalgebra ℂ C(OnePoint ℂ, ℂ) :=
    { A0 with
      star_mem' := by
        intro g hg
        refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ by simpa using A0.add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ by rw [star_mul]; exact A0.mul_mem hb ha) hg
        · rintro _ ⟨k, rfl⟩; rw [hc_star k]; exact Algebra.subset_adjoin ⟨k, rfl⟩
        · intro r; simpa [Algebra.algebraMap_eq_smul_one] using
            A0.algebraMap_mem (star r) }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hs : sphereStereo.symm x ≠ sphereStereo.symm y :=
      fun h ↦ hxy (sphereStereo.symm.injective h)
    have hcoord : ∃ k : Fin 3,
        (sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) k ≠
          (sphereStereo.symm y : EuclideanSpace ℝ (Fin 3)) k := by
      by_contra hall; push Not at hall
      exact hs (Subtype.ext (by ext k; exact hall k))
    obtain ⟨k, hk⟩ := hcoord
    refine ⟨c k, ⟨c k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
    rw [hc_real k x, hc_real k y]
    exact Complex.ofReal_injective.ne hk
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let toCM : holomorphicFunctionsOmega →ₐ[ℂ] C(OnePoint ℂ, ℂ) :=
    (Subalgebra.val smoothFunctionsSphere).comp shadowSphereAlgHom
  have hA_sub : (A : Set C(OnePoint ℂ, ℂ)) ⊆ toCM.range := by
    change (A0 : Set C(OnePoint ℂ, ℂ)) ⊆ toCM.range
    rw [SetLike.coe_subset_coe, Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact ⟨P k, rfl⟩
  intro h ε hε
  have hmem : h ∈ A.topologicalClosure := by rw [htop]; trivial
  change h ∈ closure (A : Set C(OnePoint ℂ, ℂ)) at hmem
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, hgA, hdist⟩ := hmem ε hε
  obtain ⟨F, rfl⟩ := hA_sub hgA
  refine ⟨F, fun x ↦ ?_⟩
  have hcoe : ‖toCM F - h‖ < ε := by rw [← dist_eq_norm, dist_comm]; exact hdist
  have hx := (ContinuousMap.norm_coe_le_norm (toCM F - h) x).trans_lt hcoe
  simpa [toCM, shadowSphereAlgHom_apply] using hx

private lemma spherePairInt_integrable (φ : C(OnePoint ℂ, ℂ)) (g : C(OnePoint ℂ, ℂ)) :
    Integrable (fun z : ℂ ↦ φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ)) := by
  have hcont : Continuous (fun z : ℂ ↦ φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ)) :=
    ((φ.continuous.comp OnePoint.continuous_coe).mul
      (Complex.continuous_conj.comp (g.continuous.comp OnePoint.continuous_coe))).mul
      (Complex.continuous_ofReal.comp (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous)
  refine ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul
    (‖φ‖ * ‖g‖)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  have hd := (OnePoint.fubiniStudyDensity_pos z).le
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm g _)
      (norm_nonneg _) (norm_nonneg _)) hd

private noncomputable def spherePairRightRCLM (φ : C(OnePoint ℂ, ℂ)) : C(OnePoint ℂ, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ z : ℂ, φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ)
      map_add' := fun g₁ g₂ ↦ by
        simp only [ContinuousMap.add_apply, map_add, mul_add, add_mul]
        exact integral_add (spherePairInt_integrable φ g₁) (spherePairInt_integrable φ g₂)
      map_smul' := fun r g ↦ by
        simp only [ContinuousMap.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
          RingHom.id_apply]
        have heq : (fun z : ℂ ↦ φ (z : OnePoint ℂ) * ((r : ℂ) * conj (g (z : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity z : ℂ)) =
            fun z : ℂ ↦ (r : ℂ) * (φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
              (OnePoint.fubiniStudyDensity z : ℂ)) := funext fun z ↦ by ring
        rw [heq, integral_const_mul] }
    ‖φ‖ (fun g ↦ by
      have hnorm : ∀ z : ℂ, ‖φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
          (OnePoint.fubiniStudyDensity z : ℂ)‖ ≤
          (‖φ‖ * ‖g‖) * OnePoint.fubiniStudyDensity z := fun z ↦ by
        have hd := (OnePoint.fubiniStudyDensity_pos z).le
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm g _)
            (norm_nonneg _) (norm_nonneg _)) hd
      calc ‖∫ z : ℂ, φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
              (OnePoint.fubiniStudyDensity z : ℂ)‖
          ≤ ∫ z : ℂ, ‖φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
              (OnePoint.fubiniStudyDensity z : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℂ, (‖φ‖ * ‖g‖) * OnePoint.fubiniStudyDensity z :=
            integral_mono (spherePairInt_integrable φ g).norm
              ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul _)
              hnorm
        _ = ‖φ‖ * ‖g‖ := by
            rw [integral_const_mul, OnePoint.integral_fubiniStudyDensity, mul_one])

private lemma spherePairRightRCLM_apply (φ g : C(OnePoint ℂ, ℂ)) :
    spherePairRightRCLM φ g =
      ∫ z : ℂ, φ (z : OnePoint ℂ) * conj (g (z : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity z : ℂ) := rfl

private lemma continuous_eq_zero_of_integral_fubiniStudy_self {φ : C(OnePoint ℂ, ℂ)}
    (h0 : ∫ z : ℂ, φ (z : OnePoint ℂ) * conj (φ (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ) = 0) :
    φ = 0 := by
  let h : ℂ → ℝ := fun z ↦ ‖φ (z : OnePoint ℂ)‖ ^ 2 * OnePoint.fubiniStudyDensity z
  have hcont : Continuous h :=
    ((continuous_norm.comp (φ.continuous.comp OnePoint.continuous_coe)).pow 2).mul
      (OnePoint.contDiff_fubiniStudyDensity (n := 1)).continuous
  have hnn : ∀ z : ℂ, 0 ≤ h z := fun z ↦
    mul_nonneg (sq_nonneg _) (OnePoint.fubiniStudyDensity_pos z).le
  have hint : Integrable h := by
    refine ((integrable_of_integral_eq_one OnePoint.integral_fubiniStudyDensity).const_mul
      (‖φ‖ ^ 2)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hnn z)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm φ _) 2)
      (OnePoint.fubiniStudyDensity_pos z).le
  have hcomp_eq : (fun z : ℂ ↦ φ (z : OnePoint ℂ) * conj (φ (z : OnePoint ℂ)) *
      (OnePoint.fubiniStudyDensity z : ℂ)) = fun z : ℂ ↦ (h z : ℂ) := by
    ext z; simp only [h, Complex.mul_conj', ← Complex.ofReal_pow]; push_cast; rfl
  have hint_eq : ∫ z : ℂ, (h z : ℂ) = ((∫ z : ℂ, h z : ℝ) : ℂ) := integral_ofReal
  rw [hcomp_eq, hint_eq] at h0
  have hreal0 : ∫ z : ℂ, h z = 0 := Complex.ofReal_injective h0
  have hae : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hnn hint).mp hreal0
  have hhz_all : ∀ z : ℂ, h z = 0 := fun z₀ ↦ by
    by_contra hz₀
    have hU : IsOpen {z : ℂ | h z ≠ 0} := isOpen_ne.preimage hcont
    exact hU.measure_ne_zero volume ⟨z₀, hz₀⟩ (ae_iff.mp hae)
  have hz_eq : ∀ z : ℂ, φ (z : OnePoint ℂ) = 0 := fun z ↦ by
    have hhz : h z = 0 := hhz_all z
    have hsq : ‖φ (z : OnePoint ℂ)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hhz).resolve_right (OnePoint.fubiniStudyDensity_pos z).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  ext x
  induction x using OnePoint.rec with
  | coe z => exact hz_eq z
  | infty =>
    have hcl : IsClosed {y : OnePoint ℂ | φ y = 0} :=
      isClosed_eq φ.continuous continuous_const
    have hsub : Set.range (OnePoint.some : ℂ → OnePoint ℂ) ⊆ {y : OnePoint ℂ | φ y = 0} := by
      rintro _ ⟨z, rfl⟩; exact hz_eq z
    exact hcl.closure_subset_iff.mpr hsub (OnePoint.denseRange_coe (∞ : OnePoint ℂ))

private lemma integral_fubiniStudy_sphere_orthog_all {f : smoothFunctionsSphere}
    (horth : ∀ (m : ℕ) (n : ℤ),
      ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ) = 0) :
    f = 0 := by
  let L := spherePairRightRCLM (f : C(OnePoint ℂ, ℂ))
  let J : holomorphicFunctionsOmega →L[ℂ] C(OnePoint ℂ, ℂ) :=
    shadowSpaceSphereToContinuousMapCLM.comp holomorphicOmegaEquivShadowSphere.toContinuousLinearMap
  have hJ_apply : ∀ (F : holomorphicFunctionsOmega) (x : OnePoint ℂ),
      J F x = shadowSphereFun F x := fun F x ↦ by
    simp [J]
  have hint_F : ∀ F : holomorphicFunctionsOmega, L (J F) = 0 := by
    intro F
    have hsum : HasSum (fun u : pfmIndex ↦
        L (J (pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2))) (L (J F)) :=
      (L.comp (J.restrictScalars ℝ)).hasSum (hasSum_pfmOmega F)
    have hzero_term : ∀ u : pfmIndex,
        L (J (pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2)) = 0 := by
      intro u
      let c := pfmCoeff u.1.1 u.1.2 F
      have heq : ∀ z : ℂ,
          (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
            conj (J (c • pfmOmega u.1.1 u.1.2) (z : OnePoint ℂ)) *
            (OnePoint.fubiniStudyDensity z : ℂ) =
          conj c * ((f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
            conj (pfmFun u.1.1 u.1.2 (ellHatC (z : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity z : ℂ)) := fun z ↦ by
        rw [hJ_apply, shadowSphereFun_apply, Subalgebra.coe_smul, ContinuousMap.smul_apply,
          smul_eq_mul, coe_pfmOmega_apply, map_mul]
        ring
      rw [spherePairRightRCLM_apply]
      have hint_eq : (fun z : ℂ ↦ (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
          conj (J (c • pfmOmega u.1.1 u.1.2) (z : OnePoint ℂ)) *
          (OnePoint.fubiniStudyDensity z : ℂ)) =
          fun z : ℂ ↦ conj c * ((f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
            conj (pfmFun u.1.1 u.1.2 (ellHatC (z : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity z : ℂ)) := funext heq
      rw [hint_eq, integral_const_mul, horth u.1.1 u.1.2, mul_zero]
    have hsum0 : HasSum (fun _ : pfmIndex ↦ (0 : ℂ)) (L (J F)) := by
      refine hsum.congr_fun fun u ↦ ?_
      exact (hzero_term u).symm
    exact (hasSum_zero.unique hsum0).symm
  have hself : L (f : C(OnePoint ℂ, ℂ)) = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    let C := ‖(L : C(OnePoint ℂ, ℂ) →L[ℝ] ℂ)‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨F, hF⟩ := starSubalgebra_sphere_dense (f : C(OnePoint ℂ, ℂ)) (ε / C) (div_pos hε hC)
    have hdist : ‖J F - (f : C(OnePoint ℂ, ℂ))‖ ≤ ε / C := by
      refine ContinuousMap.norm_le _ (div_pos hε hC).le |>.mpr fun x ↦ ?_
      rw [ContinuousMap.sub_apply, hJ_apply]
      exact (hF x).le
    calc ‖L (f : C(OnePoint ℂ, ℂ))‖
        = ‖L (J F - (f : C(OnePoint ℂ, ℂ)))‖ := by
            rw [L.map_sub, hint_F F, zero_sub, norm_neg]
      _ ≤ ‖(L : C(OnePoint ℂ, ℂ) →L[ℝ] ℂ)‖ * ‖J F - (f : C(OnePoint ℂ, ℂ))‖ := L.le_opNorm _
      _ ≤ ‖(L : C(OnePoint ℂ, ℂ) →L[ℝ] ℂ)‖ * (ε / C) :=
          mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hC).le
      _ = 0 + ε := by rw [zero_add, mul_div_cancel₀ _ hC.ne']
  exact Subtype.ext (continuous_eq_zero_of_integral_fubiniStudy_self hself)

private lemma spherePair_eigen_orthog {μ : ℂ} {f : smoothFunctionsSphere}
    (hf : f ∈ eigenspaceSphere μ) {m : ℕ} (n : ℤ)
    (hμ : 4 * (m : ℂ) * ((m : ℂ) + 1) ≠ μ) :
    ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
      conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) *
      (OnePoint.fubiniStudyDensity z : ℂ) = 0 := by
  have h1 := integral_sphericalLaplaceSphere_mul_conj_eq f (shadowSphereAlgHom (pfmOmega m n))
  have hL : sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) = (-μ) • ⇑(f : C(OnePoint ℂ, ℂ)) :=
    mem_eigenspaceSphere_iff.mp hf
  have hR : sphericalLaplaceSphere ((shadowSphereAlgHom (pfmOmega m n) : smoothFunctionsSphere) :
        C(OnePoint ℂ, ℂ)) =
      (-(4 * (m : ℂ) * ((m : ℂ) + 1))) •
        ⇑((shadowSphereAlgHom (pfmOmega m n) : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) := by
    have heig := (sphericalLaplaceSphere_shadowSphereFun_degree m
      (pfmOmega_mem_eigenspaceOmega m n)).1
    have hfun : ⇑((shadowSphereAlgHom (pfmOmega m n) : smoothFunctionsSphere) :
        C(OnePoint ℂ, ℂ)) = shadowSphereFun (pfmOmega m n) :=
      funext fun y ↦ shadowSphereAlgHom_apply (pfmOmega m n) y
    rw [hfun]
    ext x
    exact congrFun heig x
  rw [hL, hR] at h1
  have hleft : (fun z : ℂ ↦ ((-μ) • ⇑(f : C(OnePoint ℂ, ℂ))) (z : OnePoint ℂ) *
        conj (((shadowSphereAlgHom (pfmOmega m n) : smoothFunctionsSphere) :
          C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ (-μ) * ((f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) * (OnePoint.fubiniStudyDensity z : ℂ)) := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, shadowSphereAlgHom_apply, shadowSphereFun_apply,
      coe_pfmOmega_apply]; ring
  have hright : (fun z : ℂ ↦ (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (((-(4 * (m : ℂ) * ((m : ℂ) + 1))) •
          ⇑((shadowSphereAlgHom (pfmOmega m n) : smoothFunctionsSphere) :
            C(OnePoint ℂ, ℂ))) (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ (-(4 * (m : ℂ) * ((m : ℂ) + 1))) * ((f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) * (OnePoint.fubiniStudyDensity z : ℂ)) := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, shadowSphereAlgHom_apply, shadowSphereFun_apply,
      coe_pfmOmega_apply, map_mul, map_neg, map_ofNat, Complex.conj_natCast, map_add, map_one]
    ring
  rw [hleft, hright, integral_const_mul, integral_const_mul] at h1
  have hfac : (4 * (m : ℂ) * ((m : ℂ) + 1) - μ) *
      (∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
        conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity z : ℂ)) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hμ)

/-- Every complex scalar $\mu \notin \{4 m (m + 1) \mid m \in \mathbb{N}\}$ has trivial
spherical eigenspace $X_\mu(\widehat{\mathbb{C}}) = \{0\}$. -/
theorem eigenspaceSphere_eq_bot_of_forall_ne {μ : ℂ}
    (hμ : ∀ m : ℕ, μ ≠ 4 * (m : ℂ) * ((m : ℂ) + 1)) : eigenspaceSphere μ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  exact integral_fubiniStudy_sphere_orthog_all fun m n ↦
    spherePair_eigen_orthog hf n (hμ m).symm

/-- Every smooth spherical Laplacian eigenfunction $f \in X_\mu(\widehat{\mathbb{C}})$ lies in the
shadow algebra $\mathcal{A}(\widehat{\mathbb{C}})$. -/
theorem eigenspaceSphere_subset_shadowAlgebraSphere (μ : ℂ) :
    ∀ f ∈ eigenspaceSphere μ, f ∈ shadowAlgebraSphere := by
  by_cases h : ∃ m : ℕ, μ = 4 * (m : ℂ) * ((m : ℂ) + 1)
  · rcases h with ⟨m, rfl⟩
    intro f hf
    let coeff : ℤ → ℂ := fun n ↦
      (2 * (m : ℂ) + 1) * (((m + n.natAbs).choose n.natAbs : ℕ) : ℂ) /
        ((m.choose n.natAbs : ℕ) : ℂ) *
        ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
          conj (pfmFun m n (ellHatC (z : OnePoint ℂ))) * (OnePoint.fubiniStudyDensity z : ℂ)
    let F₀ : holomorphicFunctionsOmega :=
      ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), coeff n • pfmOmega m n
    have hF₀ : F₀ ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (pfmOmega_mem_eigenspaceOmega m n)
    let g : smoothFunctionsSphere := f - shadowSphereAlgHom F₀
    have hg_eig : g ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
      (eigenspaceSphere _).sub_mem hf (shadowSphereAlgHom_mem_eigenspaceSphere hF₀).1
    have hg_zero : g = 0 := by
      refine integral_fubiniStudy_sphere_orthog_all fun p q ↦ ?_
      by_cases hpm : p = m
      · subst hpm
        by_cases hqm : q.natAbs ≤ p
        · have hq_mem : q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          let ψ : C(OnePoint ℂ, ℂ) :=
            ((shadowSphereAlgHom F₀ : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ))
          let χ : C(OnePoint ℂ, ℂ) :=
            ((shadowSphereAlgHom (pfmOmega p q) : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ))
          have hχ : ∀ z : ℂ, χ (z : OnePoint ℂ) = pfmFun p q (ellHatC (z : OnePoint ℂ)) :=
            fun z ↦ by simp [χ, shadowSphereAlgHom_apply, shadowSphereFun_apply]
          have hsub :
              (fun z : ℂ ↦ (g : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
                conj (pfmFun p q (ellHatC (z : OnePoint ℂ))) *
                (OnePoint.fubiniStudyDensity z : ℂ)) =
              fun z : ℂ ↦
                ((f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
                  conj (χ (z : OnePoint ℂ)) * (OnePoint.fubiniStudyDensity z : ℂ)) -
                (ψ (z : OnePoint ℂ) * conj (χ (z : OnePoint ℂ)) *
                  (OnePoint.fubiniStudyDensity z : ℂ)) := by
            ext z; simp [g, ψ, hχ]; ring
          rw [hsub, integral_sub (spherePairInt_integrable _ χ) (spherePairInt_integrable ψ χ)]
          have hpair :
              ∫ z : ℂ, ψ (z : OnePoint ℂ) * conj (χ (z : OnePoint ℂ)) *
                (OnePoint.fubiniStudyDensity z : ℂ) =
              omegaPairing F₀ (pfmOmega p q) := by
            rw [omegaPairing_def]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            simp [ψ, hχ, shadowSphereAlgHom_apply, shadowSphereFun_apply]
          rw [hpair, omegaPairing_sum_left]
          simp_rw [hχ]
          have hsum_pair :
              (∑ n ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
                omegaPairing (coeff n • pfmOmega p n) (pfmOmega p q)) =
              ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
                conj (pfmFun p q (ellHatC (z : OnePoint ℂ))) *
                (OnePoint.fubiniStudyDensity z : ℂ) := by
            have hterm : ∀ n ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
                omegaPairing (coeff n • pfmOmega p n) (pfmOmega p q) =
                if n = q then
                  ∫ z : ℂ, (f : C(OnePoint ℂ, ℂ)) (z : OnePoint ℂ) *
                    conj (pfmFun p q (ellHatC (z : OnePoint ℂ))) *
                    (OnePoint.fubiniStudyDensity z : ℂ)
                else 0 := fun n _ ↦ by
              rw [omegaPairing_smul_left, omegaPairing_pfmOmega]
              by_cases hnq : n = q
              · subst hnq
                simp only [↓reduceIte, and_self, coeff]
                have hc1 : ((p.choose n.natAbs : ℕ) : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.choose_pos hqm).ne'
                have hc2 : (((p + n.natAbs).choose n.natAbs : ℕ) : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
                have h2p1 : 2 * (p : ℂ) + 1 ≠ 0 := by
                  exact_mod_cast (by positivity : (2 * (p : ℝ) + 1) ≠ 0)
                field_simp [hc1, hc2, h2p1]
              · simp [hnq]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            simp only [hq_mem, ↓reduceIte]
          rw [hsum_pair, sub_self]
        · have hpfm0 : pfmOmega p q = 0 := pfmOmega_eq_zero_of_lt (not_le.mp hqm)
          have hfun0 : pfmFun p q = 0 := by
            ext x; simpa using congrArg (fun F : holomorphicFunctionsOmega ↦
              (F : C(OmegaDomain, ℂ)) x) hpfm0
          simp [hfun0]
      · exact spherePair_eigen_orthog hg_eig q (fun heq ↦ hpm (four_mul_add_one_injective heq))
    have hf_eq : f = shadowSphereAlgHom F₀ := sub_eq_zero.mp hg_zero
    exact mem_shadowAlgebraSphere_iff.mpr ⟨F₀, hf_eq.symm⟩
  · push Not at h
    intro f hf
    rw [eigenspaceSphere_eq_bot_of_forall_ne h, Submodule.mem_bot] at hf
    rw [hf]
    exact (shadowAlgebraSphere).zero_mem

/-- **Bijective correspondence of Laplacian eigenspaces on $\widehat{\mathbb{C}}$ and $\Omega$
(`l.1464`, `l.1539`)**: every $f \in X_\mu(\widehat{\mathbb{C}})$ is the spherical shadow of a
unique $F \in X_\mu(\Omega)$. -/
theorem existsUnique_eigenspaceOmega_shadowSphere_eq (μ : ℂ) {f : smoothFunctionsSphere}
    (hf : f ∈ eigenspaceSphere μ) :
    ∃! F : eigenspaceOmega μ, shadowSphereAlgHom (F : holomorphicFunctionsOmega) = f := by
  obtain ⟨F, hF⟩ := mem_shadowAlgebraSphere_iff.mp
    (eigenspaceSphere_subset_shadowAlgebraSphere μ f hf)
  have hFeig : F ∈ eigenspaceOmega μ := by
    rw [mem_eigenspaceOmega_iff]
    apply shadowSphereAlgHom_injective
    ext x
    have hsp := sphericalLaplaceSphere_shadowSphereFun F x
    have hm := congrFun (mem_eigenspaceSphere_iff.mp hf) x
    have hfun : ⇑((f : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) = shadowSphereFun F :=
      funext fun y ↦ by rw [← hF, shadowSphereAlgHom_apply]
    rw [hfun, Pi.smul_apply, smul_eq_mul, hsp] at hm
    have heq_neg :
        ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC x) =
          μ * shadowSphereFun F x := by
      linear_combination -hm
    change ((shadowSphereAlgHom (laplaceOmega F) : smoothFunctionsSphere) :
        C(OnePoint ℂ, ℂ)) x =
      ((shadowSphereAlgHom (μ • F) : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) x
    simp only [shadowSphereAlgHom_apply, shadowSphereFun_apply, Subalgebra.coe_smul,
      ContinuousMap.smul_apply, smul_eq_mul, heq_neg]
  refine ⟨⟨F, hFeig⟩, hF, ?_⟩
  rintro ⟨G, _⟩ hG
  exact Subtype.ext (shadowSphereAlgHom_injective (hG.trans hF.symm))

end

end Papers.arxiv_2312_12931

end
