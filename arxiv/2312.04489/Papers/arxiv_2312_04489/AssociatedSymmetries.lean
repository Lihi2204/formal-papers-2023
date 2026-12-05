module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2312_04489.AssociatedMetric
public import Papers.arxiv_2312_04489.FlowBox
public import Papers.arxiv_2312_04489.ODESymmetries

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Symmetries, Jacobi Fields, Flatness, and Examples on Associated Surfaces

This module formalizes the remaining results of Section 3 of `arXiv:2312.04489` under standard Lean
axioms: the orthogonal component `V^⊥ = V - g(V, A) A` of a vector field on an associated surface,
its Lie bracket and symmetrizing-factor properties, the equivalence between Lie point symmetries
that are Jacobi fields relative to `A` and first integrals of `A` on the proportionality factor,
the second-order Jacobi PDE `A²(δ) + K δ = 0` for `∂_u`-symmetrizing factors, constant-curvature
spherical (`K = 1`) and hyperbolic (`K = -1`) nonlinear ODE examples, local quadrature and
antiderivative integration of ODEs with flat associated surfaces (`K = 0`), and the explicit
Lambert-`W` flat-surface example.

## Main declarations

* `orthCompODE`, `liftVecField_orthCompODE`, `orthCompODE_eq_smul_partialUField`,
  `liePointSymmetry_factor_eq_neg_dirDeriv`, `orthCompODE_isLiePointSymmetry_and_comm`,
  `inner_partialUField_isSymmetrizingFactor`: orthogonal projection `V^⊥`, coordinate expansion
  `V^⊥ = g(V, ∂_u) ∂_u`, proportionality formula `ρ = -A(g(V, A))`, commutation `[V^⊥, A] = 0`,
  and symmetrizing-factor property of `g(V, ∂_u)`.
* `orthCompODE_isRelativeJacobiField_via_flowBox`, `orthCompODE_isRelativeJacobiField`,
  `isRelativeJacobiField_assoc_iff_isFirstIntegral`,
  `isRelativeJacobiField_of_isLiePointSymmetry_orthogonal`,
  `dirDeriv_twice_add_gaussianCurvature_mul_eq_zero_of_isSymmetrizingFactor`: relative Jacobi
  property of `V^⊥`, characterization of relative-Jacobi Lie point symmetries, orthogonal symmetry
  corollary, and `A²(δ) + K δ = 0`.
* `exSphereDomain`, `exSpherePhi`, `gaussianCurvature_exSpherePhi`, `exHypPhi`,
  `gaussianCurvature_exHypPhi`: constant-curvature nonlinear ODE examples (`K = 1` and `K = -1`).
* `phi_sub_antideriv_isFirstIntegral`, `isODESolution_iff_phi_sub_antideriv_eq_const`,
  `flatAssoc_phi_sub_psi_const_counterexample`,
  `exists_nhds_quadrature_of_gaussianCurvature_assoc_eq_zero`: antiderivative first integrals,
  degeneracy counterexample when `φ_u = 0`, and unconditional local quadrature when `K = 0`.
* `lambertODEDomain`, `lambertODEPhi`, `lambertODE_normalForm_iff`,
  `gaussianCurvature_lambertODEPhi`, `lambertFirstIntegral`, `lambertSolDomain`, `lambertSol`:
  normal form, zero Gaussian curvature, first integral, and general solution via `Real.lambertW`.

## Source correspondence

* Section 3 (`arXiv:2312.04489v4`): Theorem 3.6 (`th:integr`), Example 3.7 (`odeEx`), and
  supplementary symmetry/Jacobi-field results.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Differentiability and Scalar Chain Rule Helpers -/

private lemma mdiffAt {U : Opens Plane} {f : U → ℝ} (hf : ContMDiff I2 𝓘(ℝ) ∞ f) (p : U) :
    MDifferentiableAt I2 𝓘(ℝ) f p :=
  (hf p).mdifferentiableAt (by simp)

private lemma dirDeriv_scalar_comp {U : Opens Plane} (V : Π x : U, TangentSpace I2 x)
    {g : ℝ → ℝ} {g' : ℝ} {f : U → ℝ} {x : U}
    (hf : MDifferentiableAt I2 𝓘(ℝ) f x) (hg : HasDerivAt g g' (f x)) :
    dirDeriv V (fun y ↦ g (f y)) x = g' * dirDeriv V f x := by
  rw [dirDeriv_def, dirDeriv_def]
  have h := congrFun (congrArg DFunLike.coe
    (TauCeti.mvfderiv_scalar_comp hf hg.differentiableAt)) (V x)
  rw [Function.comp_def, hg.deriv] at h
  exact h.trans (smul_eq_mul _ _)

/-! ### Orthogonal Component `V^⊥`, Lemma 3.8, and Remark 3.9 -/

section OrthogonalComponent

variable {U : Opens Plane}

/-- The component `V^⊥ = V - g(V, A) A` of a vector field `V` on `U` orthogonal to the ODE vector
field `A` with respect to the associated metric `g`. -/
def orthCompODE (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : U) : TangentSpace I2 p :=
  V p - (assocMetric φ hφ).inner p (V p) (odeVecField φ p) • odeVecField φ p

theorem orthCompODE_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) :
    orthCompODE φ hφ V =
      fun p ↦ V p - (assocMetric φ hφ).inner p (V p) (odeVecField φ p) • odeVecField φ p := by
  funext p; rw [orthCompODE]

@[simp]
theorem orthCompODE_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : U) :
    orthCompODE φ hφ V p =
      V p - (assocMetric φ hφ).inner p (V p) (odeVecField φ p) • odeVecField φ p := by
  rw [orthCompODE]

/-- Lifted to `AssocSurface φ hφ`, `orthCompODE φ hφ V` equals `V_lift - ⟨V_lift, A⟩ A`. -/
theorem liftVecField_orthCompODE (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : AssocSurface φ hφ) :
    liftVecField (assocMetric φ hφ) (orthCompODE φ hφ V) p =
      liftVecField (assocMetric φ hφ) V p -
        ⟪liftVecField (assocMetric φ hφ) V p, assocVecA φ hφ p⟫_ℝ • assocVecA φ hφ p := by
  rw [assocVecA_def, inner_liftVecField, liftVecField_apply, orthCompODE_apply, map_sub, map_smul]
  rfl

/-- Characteristic-form representation `V^⊥ = ω(V) ∂_u` on `U`. -/
theorem orthCompODE_eq_odeForm_smul_partialUField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : U) :
    orthCompODE φ hφ V p = (odeForm φ hφ).1 p ![V p] • partialUField U p := by
  rw [orthCompODE_apply, assocMetric_inner_odeVecField_right, odeForm_apply]
  apply (tangentSpaceCastModel I2 p).injective
  simp only [map_sub, map_smul, tangentSpaceCastModel_odeVecField, partialUField_apply]
  ext i; fin_cases i
  · simp [coordX_def]
  · simp [coordU_def]; ring

/-- Coordinate representation `V^⊥ = g(V, ∂_u) ∂_u` on `U`. -/
theorem orthCompODE_eq_smul_partialUField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : U) :
    orthCompODE φ hφ V p =
      (assocMetric φ hφ).inner p (V p) (partialUField U p) • partialUField U p := by
  rw [orthCompODE_eq_odeForm_smul_partialUField, assocMetric_inner_partialUField_right]

/-- `orthCompODE φ hφ V` is orthogonal to `odeVecField φ` under `assocMetric φ hφ`. -/
theorem assocMetric_inner_orthCompODE_odeVecField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (V : Π p : U, TangentSpace I2 p) (p : U) :
    (assocMetric φ hφ).inner p (orthCompODE φ hφ V p) (odeVecField φ p) = 0 := by
  rw [orthCompODE_eq_smul_partialUField, assocMetric_inner_odeVecField_right, map_smul,
    partialUField_apply, coordX_smul, coordX_basisU, mul_zero]

/-- Smoothness of `q ↦ g(V q, A q)` for a smooth vector field `V`. -/
theorem contMDiff_assocMetric_inner_odeVecField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ (assocMetric φ hφ).inner q (V q) (odeVecField φ q)) := by
  have heq : (fun q : U ↦ (assocMetric φ hφ).inner q (V q) (odeVecField φ q)) =
      dirDeriv V (fun q : U ↦ coordX q.1) :=
    funext fun q ↦ (assocMetric_inner_odeVecField_right φ hφ q (V q)).trans
      (dirDeriv_coordX V q).symm
  rw [heq]; exact contMDiff_dirDeriv hV (contMDiff_coordX U)

/-- Smoothness of `q ↦ g(V q, ∂_u)` for a smooth vector field `V`. -/
theorem contMDiff_assocMetric_inner_partialUField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ (assocMetric φ hφ).inner q (V q) (partialUField U q)) := by
  have hVx : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) :=
    (contMDiff_dirDeriv hV (contMDiff_coordX U)).congr fun q ↦ by simp
  have hVu : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) :=
    (contMDiff_dirDeriv hV (contMDiff_coordU U)).congr fun q ↦ by simp
  have heq : (fun q : U ↦ (assocMetric φ hφ).inner q (V q) (partialUField U q)) =
      fun q : U ↦ -φ q * coordX (tangentSpaceCastModel I2 q (V q)) +
        coordU (tangentSpaceCastModel I2 q (V q)) := by
    funext q; rw [assocMetric_inner_partialUField_right, odeForm_apply]
  rw [heq]; exact (hφ.neg.mul hVx).add hVu

/-- Smoothness of `orthCompODE φ hφ V` for a smooth vector field `V`. -/
theorem contMDiff_orthCompODE (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) :
    ContMDiff I2 I2.tangent ∞
      (fun p : U ↦ (orthCompODE φ hφ V p : TangentBundle I2 U)) := by
  rw [show orthCompODE φ hφ V =
      fun p : U ↦ (assocMetric φ hφ).inner p (V p) (partialUField U p) • partialUField U p from
    funext (orthCompODE_eq_smul_partialUField φ hφ V)]
  exact (contMDiff_assocMetric_inner_partialUField φ hφ hV).smul_section (contMDiff_partialUField U)

private theorem mlieBracket_smul_partialUField_odeVecField_eq (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {δ : U → ℝ} (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ) (p : U) :
    mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p =
      (δ p * dirDeriv (partialUField U) φ p - dirDeriv (odeVecField φ) δ p) •
        partialUField U p := by
  have hW : ContMDiff I2 I2.tangent ∞
      (fun q : U ↦ ((δ q • partialUField U q : TangentSpace I2 q) : TangentBundle I2 U)) :=
    hδ.smul_section (contMDiff_partialUField U)
  have hA := contMDiff_odeVecField hφ
  apply (tangentSpaceCastModel I2 p).injective
  ext i; fin_cases i
  · change coordX (tangentSpaceCastModel I2 p
        (mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p)) = _
    rw [coordX_mlieBracket hW hA p]
    simp [dirDeriv_const]
  · change coordU (tangentSpaceCastModel I2 p
        (mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p)) = _
    rw [coordU_mlieBracket hW hA p]
    have hfun : (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (δ q • partialUField U q))) = δ :=
      funext fun q ↦ by simp
    rw [hfun, show (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (odeVecField φ q))) = φ from
      funext (coordU_odeVecField φ), dirDeriv_smul_field δ (partialUField U) φ p]
    simp

private theorem mlieBracket_vec_odeVecField_decomp (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) (p : U) :
    let σ : U → ℝ := fun q ↦ (assocMetric φ hφ).inner q (V q) (odeVecField φ q)
    let δ : U → ℝ := fun q ↦ (assocMetric φ hφ).inner q (V q) (partialUField U q)
    mlieBracket I2 V (odeVecField φ) p =
      (-dirDeriv (odeVecField φ) σ p) • odeVecField φ p +
        (δ p * dirDeriv (partialUField U) φ p - dirDeriv (odeVecField φ) δ p) •
          partialUField U p := by
  intro σ δ
  have hσ := contMDiff_assocMetric_inner_odeVecField φ hφ hV
  have hδ := contMDiff_assocMetric_inner_partialUField φ hφ hV
  have hA := contMDiff_odeVecField hφ
  have hV_eq : V = σ • odeVecField φ + δ • partialUField U := by
    funext q
    have h1 := (orthCompODE_apply φ hφ V q).symm.trans (orthCompODE_eq_smul_partialUField φ hφ V q)
    exact eq_add_of_sub_eq' h1
  have hσA_br : mlieBracket I2 (σ • odeVecField φ) (odeVecField φ) p =
      (-dirDeriv (odeVecField φ) σ p) • odeVecField φ p := by
    rw [VectorField.mlieBracket_smul_left (I := I2) (mdiffAt hσ p)
      ((hA p).mdifferentiableAt (by simp)), mlieBracket_self, Pi.zero_apply, smul_zero, add_zero]
    rfl
  rw [hV_eq, VectorField.mlieBracket_add_left (I := I2)
    (((hσ.smul_section hA) p).mdifferentiableAt (by simp))
    (((hδ.smul_section (contMDiff_partialUField U)) p).mdifferentiableAt (by simp)),
    hσA_br]
  exact congrArg (_ + ·) (mlieBracket_smul_partialUField_odeVecField_eq φ hφ hδ p)

/-- For a smooth vector field `V` satisfying `[V, A] = ρ A`, the proportionality factor satisfies
`ρ = -A(g(V, A))`. -/
theorem liePointSymmetry_factor_eq_neg_dirDeriv (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    {ρ : U → ℝ} (hbr : ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p)
    (p : U) :
    ρ p = -dirDeriv (odeVecField φ)
      (fun q ↦ (assocMetric φ hφ).inner q (V q) (odeVecField φ q)) p := by
  have hdec := mlieBracket_vec_odeVecField_decomp φ hφ hV p
  rw [hbr p] at hdec
  have hx := congrArg (fun w ↦ coordX (tangentSpaceCastModel I2 p w)) hdec
  simpa only [map_add, map_smul, coordX_add, coordX_smul, coordX_odeVecField,
    partialUField_apply, coordX_basisU, mul_one, mul_zero, add_zero] using hx

/-- If `V` is a Lie point symmetry of `du/dx = φ`, then its orthogonal component `V^⊥` is also a
Lie point symmetry of `du/dx = φ` and commutes with `A` (`[V^⊥, A] = 0`). -/
theorem orthCompODE_isLiePointSymmetry_and_comm (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p} (hsymm : IsLiePointSymmetry φ V) :
    IsLiePointSymmetry φ (orthCompODE φ hφ V) ∧
      ∀ p : U, mlieBracket I2 (orthCompODE φ hφ V) (odeVecField φ) p = 0 := by
  obtain ⟨hV, ρ, _, hbr⟩ := hsymm
  have hcomm : ∀ p : U, mlieBracket I2 (orthCompODE φ hφ V) (odeVecField φ) p = 0 := fun p ↦ by
    have hδ := contMDiff_assocMetric_inner_partialUField φ hφ hV
    have hdec := mlieBracket_vec_odeVecField_decomp φ hφ hV p
    rw [hbr p, liePointSymmetry_factor_eq_neg_dirDeriv φ hφ hV hbr p] at hdec
    have hzero := add_left_cancel (hdec.symm.trans (add_zero _).symm)
    rw [show orthCompODE φ hφ V =
        fun q : U ↦ (assocMetric φ hφ).inner q (V q) (partialUField U q) • partialUField U q from
      funext (orthCompODE_eq_smul_partialUField φ hφ V),
      mlieBracket_smul_partialUField_odeVecField_eq φ hφ hδ p, hzero]
  refine ⟨⟨contMDiff_orthCompODE φ hφ hV, fun _ ↦ 0, contMDiff_const, fun p ↦ ?_⟩, hcomm⟩
  rw [hcomm p, zero_smul]

/-- Combined orthogonal-decomposition properties: for smooth `V` with `[V, A] = ρ A`,
`ρ = -A(g(V, A))`, `V^⊥` is a Lie point symmetry, and `[V^⊥, A] = 0`. -/
theorem liePointSymmetry_orthCompODE_and_factor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    {ρ : U → ℝ} (hbr : ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p) :
    (∀ p : U, ρ p = -dirDeriv (odeVecField φ)
      (fun q ↦ (assocMetric φ hφ).inner q (V q) (odeVecField φ q)) p) ∧
    IsLiePointSymmetry φ (orthCompODE φ hφ V) ∧
    (∀ p : U, mlieBracket I2 (orthCompODE φ hφ V) (odeVecField φ) p = 0) := by
  have hρ_eq := fun p ↦ liePointSymmetry_factor_eq_neg_dirDeriv φ hφ hV hbr p
  have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := by
    rw [funext hρ_eq]
    exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ)
      (contMDiff_assocMetric_inner_odeVecField φ hφ hV)).neg
  exact ⟨hρ_eq, orthCompODE_isLiePointSymmetry_and_comm φ hφ ⟨hV, ρ, hρ_sm, hbr⟩⟩

/-- For any Lie point symmetry `V` of `du/dx = φ`, the characteristic function `g(V, ∂_u)` is a
symmetrizing factor for `∂_u`. -/
theorem inner_partialUField_isSymmetrizingFactor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p} (hsymm : IsLiePointSymmetry φ V) :
    IsSymmetrizingFactor φ (partialUField U)
      (fun p : U ↦ (assocMetric φ hφ).inner p (V p) (partialUField U p)) := by
  refine ⟨contMDiff_assocMetric_inner_partialUField φ hφ hsymm.1, ?_⟩
  rw [show (fun p : U ↦ (assocMetric φ hφ).inner p (V p) (partialUField U p) •
      partialUField U p) = orthCompODE φ hφ V from
    funext fun p ↦ (orthCompODE_eq_smul_partialUField φ hφ V p).symm]
  exact (orthCompODE_isLiePointSymmetry_and_comm φ hφ hsymm).1

end OrthogonalComponent

/-! ### Relative Jacobi Fields, Symmetries, and Curvature PDE -/

section RelativeJacobiSymmetries

variable {U : Opens Plane}

/-- Covariant derivative along `A` of `σ A + δ ∂_u` on `AssocSurface φ hφ`:
`∇_A (σ A + δ ∂_u) = A(σ) A + A(δ) ∂_u`. -/
theorem covDerivVec_assocVecA_linearComb (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {σ δ : U → ℝ} (hσ : ContMDiff I2 𝓘(ℝ) ∞ σ) (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ)
    (p : AssocSurface φ hφ) :
    let g := assocMetric φ hφ
    covDerivVec (assocVecA φ hφ)
        (fun q ↦ liftScalar g σ q • assocVecA φ hφ q +
          liftScalar g δ q • assocVecU φ hφ q) p =
      dirDeriv (odeVecField φ) σ p.ofWithMetric • assocVecA φ hφ p +
        dirDeriv (odeVecField φ) δ p.ofWithMetric • assocVecU φ hφ p := by
  intro g
  let S := AssocSurface φ hφ
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  have hσ_l := contMDiff_liftScalar g hσ
  have hδ_l := contMDiff_liftScalar g hδ
  let Y : Π q : S, TangentSpace I2 q :=
    fun q ↦ liftScalar g σ q • assocVecA φ hφ q + liftScalar g δ q • assocVecU φ hφ q
  have hY_sm : ContMDiff I2 I2.tangent ∞ (fun q : S ↦ (Y q : TangentBundle I2 S)) :=
    (hσ_l.smul_section hF.smooth_fst).add_section (hδ_l.smul_section hF.smooth_snd)
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hY_sm p
  have hx1 : ⟪assocVecA φ hφ p, assocVecA φ hφ p⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_assocVecA φ hφ p)
  have hx2 : ⟪assocVecA φ hφ p, assocVecU φ hφ p⟫_ℝ = 0 := inner_assocVecA_assocVecU φ hφ p
  have hy1 : (fun q ↦ ⟪Y q, assocVecA φ hφ q⟫_ℝ) = liftScalar g σ := by
    funext q
    have h11 : ⟪assocVecA φ hφ q, assocVecA φ hφ q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_assocVecA φ hφ q)
    have h21 : ⟪assocVecU φ hφ q, assocVecA φ hφ q⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (inner_assocVecA_assocVecU φ hφ q)
    simp only [Y, inner_add_left, real_inner_smul_left, h11, h21, mul_one, mul_zero, add_zero]
  have hy2 : (fun q ↦ ⟪Y q, assocVecU φ hφ q⟫_ℝ) = liftScalar g δ := by
    funext q
    have h12 : ⟪assocVecA φ hφ q, assocVecU φ hφ q⟫_ℝ = 0 := inner_assocVecA_assocVecU φ hφ q
    have h22 : ⟪assocVecU φ hφ q, assocVecU φ hφ q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_assocVecU φ hφ q)
    simp only [Y, inner_add_left, real_inner_smul_left, h12, h22, mul_zero, mul_one, zero_add]
  have hdσ : mvfderiv I2 (liftScalar g σ) p (assocVecA φ hφ p) =
      dirDeriv (odeVecField φ) σ p.ofWithMetric := by
    rw [assocVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def]
  have hdδ : mvfderiv I2 (liftScalar g δ) p (assocVecA φ hφ p) =
      dirDeriv (odeVecField φ) δ p.ofWithMetric := by
    rw [assocVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def]
  dsimp only at hc1 hc2
  rw [hy1, T12_1_assoc, hx1, hx2, hdσ] at hc1
  rw [hy2, T12_1_assoc, hx1, hx2, hdδ] at hc2
  have h1 : ⟪covDerivVec (assocVecA φ hφ) Y p, assocVecA φ hφ p⟫_ℝ =
      dirDeriv (odeVecField φ) σ p.ofWithMetric := by linarith
  have h2 : ⟪covDerivVec (assocVecA φ hφ) Y p, assocVecU φ hφ p⟫_ℝ =
      dirDeriv (odeVecField φ) δ p.ofWithMetric := by linarith
  rw [frame_repr hF p (covDerivVec (assocVecA φ hφ) Y p), h1, h2]

private lemma covDerivVec_assocVecA_smul_assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {δ : U → ℝ} (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ) (p : AssocSurface φ hφ) :
    CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)
        (fun q ↦ liftScalar (assocMetric φ hφ) δ q • assocVecU φ hφ q) p (assocVecA φ hφ p) =
      dirDeriv (odeVecField φ) δ p.ofWithMetric • assocVecU φ hφ p := by
  let g := assocMetric φ hφ
  have h := covDerivVec_assocVecA_linearComb φ hφ (σ := fun _ ↦ 0)
    (contMDiff_const (c := (0 : ℝ))) hδ p
  dsimp only at h
  have heq : (fun q : AssocSurface φ hφ ↦ liftScalar g (fun _ ↦ 0) q • assocVecA φ hφ q +
      liftScalar g δ q • assocVecU φ hφ q) =
      fun q ↦ liftScalar g δ q • assocVecU φ hφ q := by
    funext q; rw [liftScalar_apply, zero_smul, zero_add]
  rw [covDerivVec_apply, heq, dirDeriv_const, zero_smul, zero_add] at h
  exact h

private lemma covDerivVec_twice_assocVecA_smul_assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {δ : U → ℝ} (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ)
    {J : Π q : AssocSurface φ hφ, TangentSpace I2 q}
    (hJ : J = fun q ↦ liftScalar (assocMetric φ hφ) δ q • assocVecU φ hφ q)
    (p : AssocSurface φ hφ) :
    CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ)
      (fun q ↦ CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ) J q
        (assocVecA φ hφ q)) p (assocVecA φ hφ p) =
      dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) p.ofWithMetric •
        assocVecU φ hφ p := by
  have hc1 : (fun q ↦ CovariantDerivative.leviCivitaConnection I2 (AssocSurface φ hφ) J q
      (assocVecA φ hφ q)) =
      fun q ↦ liftScalar (assocMetric φ hφ) (dirDeriv (odeVecField φ) δ) q •
        assocVecU φ hφ q := by
    funext q; rw [hJ, covDerivVec_assocVecA_smul_assocVecU φ hφ hδ q, liftScalar_apply]
  rw [hc1]
  exact covDerivVec_assocVecA_smul_assocVecU φ hφ
    (contMDiff_dirDeriv (contMDiff_odeVecField hφ) hδ) p

/-- Pointwise linear independence of `V` and `A` implies pointwise linear independence of `V^⊥`
and `A`. -/
theorem isPointwiseIndep_orthCompODE_of_isPointwiseIndep (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p} (hindep : IsPointwiseIndep V (odeVecField φ)) :
    IsPointwiseIndep (orthCompODE φ hφ V) (odeVecField φ) := by
  intro p; rw [Fintype.linearIndependent_iff]; intro c hc i
  have hsum : c 0 • orthCompODE φ hφ V p + c 1 • odeVecField φ p = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
  let α : ℝ := (assocMetric φ hφ).inner p (V p) (odeVecField φ p)
  have hsum' : c 0 • V p + (c 1 - c 0 * α) • odeVecField φ p = 0 := by
    rw [orthCompODE_apply] at hsum
    calc c 0 • V p + (c 1 - c 0 * α) • odeVecField φ p
        = c 0 • (V p - α • odeVecField φ p) + c 1 • odeVecField φ p := by module
      _ = 0 := hsum
  have hlin := (Fintype.linearIndependent_iff.1 (hindep p)) ![c 0, c 1 - c 0 * α]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hsum')
  have hc0 : c 0 = 0 := by simpa using hlin 0
  have hc1_sub : c 1 - c 0 * α = 0 := by simpa using hlin 1
  fin_cases i
  · exact hc0
  · change c 1 = 0; rw [hc0, zero_mul, sub_zero] at hc1_sub; exact hc1_sub

private lemma isMIntegralCurveOn_of_curveVelocity {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] {X : Π p : S, TangentSpace I2 p} {γ : ℝ → S} {I : Set ℝ}
    (hγ_md : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℝ) I2 γ t)
    (hvel : ∀ t ∈ I, TauCeti.Manifold.curveVelocity I2 γ t = X (γ t)) :
    IsMIntegralCurveOn γ X I := fun t ht ↦ by
  refine (hγ_md t ht).hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv
    (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_)
  have hx : x • (1 : ℝ) = x := mul_one x
  calc mfderiv 𝓘(ℝ, ℝ) I2 γ t x
      = mfderiv 𝓘(ℝ, ℝ) I2 γ t (x • (1 : ℝ)) := by rw [hx]
    _ = x • mfderiv 𝓘(ℝ, ℝ) I2 γ t (1 : ℝ) := (mfderiv 𝓘(ℝ, ℝ) I2 γ t).map_smul x 1
    _ = x • X (γ t) := by rw [← TauCeti.Manifold.curveVelocity_apply, hvel t ht]

/-- Geometric flow-box and geodesic-variation proof that for any Lie point symmetry `V` pointwise
linearly independent of `A`, `V^⊥` lifts to a Jacobi field relative to `A` on `AssocSurface φ hφ`.
-/
theorem orthCompODE_isRelativeJacobiField_via_flowBox (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p} (hsymm : IsLiePointSymmetry φ V)
    (hindep : IsPointwiseIndep V (odeVecField φ)) :
    IsRelativeJacobiField (AssocSurface φ hφ) (assocVecA φ hφ)
      (liftVecField (assocMetric φ hφ) (orthCompODE φ hφ V)) := by
  let g := assocMetric φ hφ
  let S := AssocSurface φ hφ
  let cov := CovariantDerivative.leviCivitaConnection I2 S
  let J : Π q : S, TangentSpace I2 q := liftVecField g (orthCompODE φ hφ V)
  have hX_geod := odeVecField_isGeodesicVecField_assoc φ hφ
  have hunit : ∀ q : S, ‖assocVecA φ hφ q‖ = 1 := norm_assocVecA φ hφ
  have hVp_sm := contMDiff_orthCompODE φ hφ hsymm.1
  have hJ_sm : ContMDiff I2 I2.tangent ∞ (fun q : S ↦ (J q : TangentBundle I2 S)) :=
    contMDiff_liftVecField g hVp_sm
  rw [isRelativeJacobiField_iff hX_geod hunit hJ_sm]
  intro p
  have hcomm := (orthCompODE_isLiePointSymmetry_and_comm φ hφ hsymm).2
  have hindep' := isPointwiseIndep_orthCompODE_of_isPointwiseIndep φ hφ hindep
  obtain ⟨ε₁, hε₁, ε₂, hε₂, Γ₀, hΓ₀_sm, hΓ₀_00, hΓ₀_vel⟩ :=
    exists_flowBox_rect hVp_sm (contMDiff_odeVecField hφ) hindep' hcomm p.ofWithMetric
  let Γ : ℝ → ℝ → S := fun s t ↦ TauCeti.WithMetric.toWithMetric g (Γ₀ s t)
  let I : Set ℝ := Ioo (-ε₂) ε₂
  have hI_open : IsOpen I := isOpen_Ioo
  have h0_I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε₂, hε₂⟩
  have h0_I1 : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_lt_zero.mpr hε₁, hε₁⟩
  have hrect_open : IsOpen (Ioo (-ε₁) ε₁ ×ˢ I) := isOpen_Ioo.prod isOpen_Ioo
  have hΓ_sm_on : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ Γ z.1 z.2)
      (Ioo (-ε₁) ε₁ ×ˢ I) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hΓ₀_sm
  have hΓ_slice_sm (q : ℝ) (hq : q ∈ Ioo (-ε₁) ε₁) : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ (Γ q) I :=
    hΓ_sm_on.comp (contMDiff_const.prodMk_space contMDiff_id).contMDiffOn fun t ht ↦ ⟨hq, ht⟩
  have hΓ_slice_int (q : ℝ) (hq : q ∈ Ioo (-ε₁) ε₁) :
      IsMIntegralCurveOn (Γ q) (assocVecA φ hφ) I := by
    refine isMIntegralCurveOn_of_curveVelocity
      (fun t ht ↦ ((hΓ_slice_sm q hq).contMDiffAt (hI_open.mem_nhds ht)).mdifferentiableAt
        (by simp)) fun t ht ↦ ?_
    have hΓ₀_md : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (Γ₀ q) t :=
      ((hΓ₀_sm.comp (contMDiff_const.prodMk_space contMDiff_id).contMDiffOn
        fun r hr ↦ ⟨hq, hr⟩).contMDiffAt (hI_open.mem_nhds ht)).mdifferentiableAt (by simp)
    change TauCeti.Manifold.curveVelocity I2 (liftCurve g (Γ₀ q)) t = assocVecA φ hφ (Γ q t)
    rw [curveVelocity_liftCurve g hΓ₀_md, (hΓ₀_vel q hq t ht).2, assocVecA_def,
      liftVecField_apply]
  have hjac_var : TauCeti.Manifold.IsJacobiFieldOn I2 (Γ 0)
      (TauCeti.Manifold.variationField I2 Γ) I := by
    refine isJacobiFieldOn_of_variationField hI_open
      (fun t ht ↦ (hΓ_sm_on.contMDiffAt (hrect_open.mem_nhds ⟨h0_I1, ht⟩)).of_le (by simp))
      fun t ht ↦ ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0_I1] with q hq
    exact ((isGeodesicCurveOn_iff_isPregeodesicCurveOn_zero hI_open).1
      (hX_geod.integralCurve_isGeodesic hI_open (hΓ_slice_int q hq))).2 t ht
  have hvar_eq : ∀ t ∈ I, TauCeti.Manifold.variationField I2 Γ t = J (Γ 0 t) := fun t ht ↦ by
    rw [TauCeti.Manifold.variationField_apply]
    have hΓ₀_s_md : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (fun s ↦ Γ₀ s t) 0 :=
      ((hΓ₀_sm.comp (contMDiff_id.prodMk_space contMDiff_const).contMDiffOn
        fun s hs ↦ ⟨hs, ht⟩).contMDiffAt (isOpen_Ioo.mem_nhds h0_I1)).mdifferentiableAt (by simp)
    change TauCeti.Manifold.curveVelocity I2 (liftCurve g fun s ↦ Γ₀ s t) 0 = J (Γ 0 t)
    rw [curveVelocity_liftCurve g hΓ₀_s_md, (hΓ₀_vel 0 h0_I1 t ht).1]
    simp [J, Γ, liftVecField_apply]
  have hvel0 (t : ℝ) (ht : t ∈ I) :
      TauCeti.Manifold.curveVelocity I2 (Γ 0) t = assocVecA φ hφ (Γ 0 t) := by
    rw [TauCeti.Manifold.curveVelocity_apply,
      (((hΓ_slice_int 0 h0_I1) t ht).hasMFDerivAt (hI_open.mem_nhds ht)).mfderiv]
    exact one_smul ℝ _
  have hunit0 : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocity I2 (Γ 0) t‖ = 1 := fun t ht ↦ by
    rw [hvel0 t ht, hunit (Γ 0 t)]
  have hjac_eq := ((isJacobiFieldOn_iff_gaussianCurvature_of_isOpen hI_open
    (hX_geod.integralCurve_isGeodesic hI_open (hΓ_slice_int 0 h0_I1)) hunit0).1
    hjac_var).2 0 h0_I
  have hAJ_sm := CovariantDerivative.contMDiff_apply cov hX_geod.smooth hJ_sm
  have halong1 : ∀ᶠ r in 𝓝 (0 : ℝ),
      alongCurve cov (Γ 0) (TauCeti.Manifold.variationField I2 Γ) r =
        cov J (Γ 0 r) (assocVecA φ hφ (Γ 0 r)) := by
    filter_upwards [hI_open.mem_nhds h0_I] with r hr
    have hcongr : ∀ᶠ u in 𝓝 r, TauCeti.Manifold.variationField I2 Γ u = J (Γ 0 u) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hr) fun u hu ↦ hvar_eq u hu
    have hmd_r := ((hΓ_slice_sm 0 h0_I1).contMDiffAt (hI_open.mem_nhds hr)).mdifferentiableAt
      (by simp)
    rw [alongCurve_congr cov (Γ 0) _ hcongr,
      alongCurve_pullback cov (Γ 0) J (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd_r)
        ((hJ_sm (Γ 0 r)).mdifferentiableAt (by simp)), hvel0 r hr]
  have hmd_0 := ((hΓ_slice_sm 0 h0_I1).contMDiffAt (hI_open.mem_nhds h0_I)).mdifferentiableAt
    (by simp)
  have halong2 : alongCurve cov (Γ 0)
      (alongCurve cov (Γ 0) (TauCeti.Manifold.variationField I2 Γ)) 0 =
      cov (fun q ↦ cov J q (assocVecA φ hφ q)) (Γ 0 0) (assocVecA φ hφ (Γ 0 0)) := by
    rw [alongCurve_congr cov (Γ 0) _ halong1,
      alongCurve_pullback cov (Γ 0) (fun q ↦ cov J q (assocVecA φ hφ q))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd_0)
        ((hAJ_sm (Γ 0 0)).mdifferentiableAt (by simp)), hvel0 0 h0_I]
  have hΓ00 : Γ 0 0 = p := by simp [Γ, hΓ₀_00, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  change alongCurve cov (Γ 0) (alongCurve cov (Γ 0) (TauCeti.Manifold.variationField I2 Γ)) 0 +
      gaussianCurvature S (Γ 0 0) •
        (TauCeti.Manifold.variationField I2 Γ 0 -
          ⟪TauCeti.Manifold.variationField I2 Γ 0, TauCeti.Manifold.curveVelocity I2 (Γ 0) 0⟫_ℝ •
            TauCeti.Manifold.curveVelocity I2 (Γ 0) 0) = 0 at hjac_eq
  rw [halong2, hvar_eq 0 h0_I, hvel0 0 h0_I, hΓ00] at hjac_eq
  exact hjac_eq

/-- Unconditional relative-Jacobi property: for EVERY Lie point symmetry `V` of `du/dx = φ`,
`V^⊥` lifts to a Jacobi field relative to `A` on `AssocSurface φ hφ`. -/
theorem orthCompODE_isRelativeJacobiField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p} (hsymm : IsLiePointSymmetry φ V) :
    IsRelativeJacobiField (AssocSurface φ hφ) (assocVecA φ hφ)
      (liftVecField (assocMetric φ hφ) (orthCompODE φ hφ V)) := by
  let g := assocMetric φ hφ
  let S := AssocSurface φ hφ
  let δ : U → ℝ := fun q ↦ g.inner q (V q) (partialUField U q)
  obtain ⟨hδ_sm, hpde⟩ := (isSymmetrizingFactor_partialUField_iff φ hφ δ).1
    (inner_partialUField_isSymmetrizingFactor φ hφ hsymm)
  let J : Π q : S, TangentSpace I2 q := liftVecField g (orthCompODE φ hφ V)
  have hJ_sm : ContMDiff I2 I2.tangent ∞ (fun q : S ↦ (J q : TangentBundle I2 S)) :=
    contMDiff_liftVecField g (contMDiff_orthCompODE φ hφ hsymm.1)
  have hJ_eq : J = fun q : S ↦ liftScalar g δ q • assocVecU φ hφ q := by
    funext q
    change liftVecField g (orthCompODE φ hφ V) q = liftScalar g δ q • assocVecU φ hφ q
    rw [liftScalar_apply, liftVecField_apply, orthCompODE_eq_smul_partialUField, map_smul,
      assocVecU_def, liftVecField_apply]
  rw [isRelativeJacobiField_iff (odeVecField_isGeodesicVecField_assoc φ hφ)
    (norm_assocVecA φ hφ) hJ_sm]
  intro p
  have horth_p : ⟪J p, assocVecA φ hφ p⟫_ℝ = 0 := by
    rw [show J p = liftVecField g (orthCompODE φ hφ V) p from rfl, assocVecA_def,
      inner_liftVecField, assocMetric_inner_orthCompODE_odeVecField]
  have hφu_sm : ContMDiff I2 𝓘(ℝ) ∞ (dirDeriv (partialUField U) φ) :=
    contMDiff_dirDeriv (contMDiff_partialUField U) hφ
  have hA2δ : dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) p.ofWithMetric =
      -gaussianCurvature S p * δ p.ofWithMetric := by
    rw [show dirDeriv (odeVecField φ) δ = δ * dirDeriv (partialUField U) φ from funext hpde,
      dirDeriv_mul (odeVecField φ) (mdiffAt hδ_sm p.ofWithMetric) (mdiffAt hφu_sm p.ofWithMetric),
      hpde p.ofWithMetric, gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq φ hφ p]
    ring
  have hJp : J p = δ p.ofWithMetric • assocVecU φ hφ p := by
    rw [hJ_eq]; dsimp only; rw [liftScalar_apply]
  rw [covDerivVec_twice_assocVecA_smul_assocVecU φ hφ hδ_sm hJ_eq p, horth_p, zero_smul,
    sub_zero, hJp, hA2δ, smul_smul, ← add_smul]
  have h0 : -gaussianCurvature S p * δ p.ofWithMetric + gaussianCurvature S p * δ p.ofWithMetric =
      0 := by ring
  rw [h0, zero_smul]

/-- Relative-Jacobi operator identity for a Lie point symmetry `V` with `[V, A] = ρ A`:
`∇_A ∇_A V + K (V - ⟨V, A⟩ A) = -A(ρ) A`. -/
theorem relativeJacobiOp_eq_neg_dirDeriv_factor (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    {ρ : U → ℝ} (hbr : ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p)
    (p : AssocSurface φ hφ) :
    let g := assocMetric φ hφ
    let S := AssocSurface φ hφ
    let V_lift := liftVecField g V
    CovariantDerivative.leviCivitaConnection I2 S
        (fun q ↦ CovariantDerivative.leviCivitaConnection I2 S V_lift q (assocVecA φ hφ q))
        p (assocVecA φ hφ p) +
      gaussianCurvature S p • (V_lift p - ⟪V_lift p, assocVecA φ hφ p⟫_ℝ • assocVecA φ hφ p) =
      (-dirDeriv (odeVecField φ) ρ p.ofWithMetric) • assocVecA φ hφ p := by
  intro g S V_lift
  let σ : U → ℝ := fun q ↦ g.inner q (V q) (odeVecField φ q)
  let δ : U → ℝ := fun q ↦ g.inner q (V q) (partialUField U q)
  have hσ_sm := contMDiff_assocMetric_inner_odeVecField φ hφ hV
  have hδ_sm := contMDiff_assocMetric_inner_partialUField φ hφ hV
  obtain ⟨hρ_eq, _, _⟩ := liePointSymmetry_orthCompODE_and_factor φ hφ hV hbr
  have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := by
    rw [funext hρ_eq]; exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ) hσ_sm).neg
  have hV_eq : V_lift = fun q : S ↦
      liftScalar g σ q • assocVecA φ hφ q + liftScalar g δ q • assocVecU φ hφ q := by
    funext q
    have hrep := frame_repr (isGlobalOrthonormalFrame_assoc φ hφ) q (V_lift q)
    have h1 : ⟪V_lift q, assocVecA φ hφ q⟫_ℝ = liftScalar g σ q := by
      rw [assocVecA_def, inner_liftVecField]; rfl
    have h2 : ⟪V_lift q, assocVecU φ hφ q⟫_ℝ = liftScalar g δ q := by
      rw [assocVecU_def, inner_liftVecField]; rfl
    rw [h1, h2] at hrep; exact hrep
  have hAσ_sm := contMDiff_dirDeriv (contMDiff_odeVecField hφ) hσ_sm
  have hAδ_sm := contMDiff_dirDeriv (contMDiff_odeVecField hφ) hδ_sm
  have hcov1 : (fun q : S ↦ CovariantDerivative.leviCivitaConnection I2 S V_lift q
      (assocVecA φ hφ q)) =
      fun q : S ↦ liftScalar g (dirDeriv (odeVecField φ) σ) q • assocVecA φ hφ q +
        liftScalar g (dirDeriv (odeVecField φ) δ) q • assocVecU φ hφ q := by
    funext q; rw [hV_eq]; exact covDerivVec_assocVecA_linearComb φ hφ hσ_sm hδ_sm q
  have hcov2 : CovariantDerivative.leviCivitaConnection I2 S
      (fun q ↦ CovariantDerivative.leviCivitaConnection I2 S V_lift q (assocVecA φ hφ q))
      p (assocVecA φ hφ p) =
      dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) σ) p.ofWithMetric • assocVecA φ hφ p +
        dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) p.ofWithMetric •
          assocVecU φ hφ p := by
    rw [hcov1]; exact covDerivVec_assocVecA_linearComb φ hφ hAσ_sm hAδ_sm p
  have hVp_eq := (isRelativeJacobiField_iff (odeVecField_isGeodesicVecField_assoc φ hφ)
    (norm_assocVecA φ hφ) (contMDiff_liftVecField g (contMDiff_orthCompODE φ hφ hV))).1
    (orthCompODE_isRelativeJacobiField φ hφ ⟨hV, ρ, hρ_sm, hbr⟩) p
  have hJ_eq : liftVecField g (orthCompODE φ hφ V) =
      fun q : S ↦ liftScalar g δ q • assocVecU φ hφ q := by
    funext q
    rw [liftScalar_apply, liftVecField_apply, orthCompODE_eq_smul_partialUField, map_smul,
      assocVecU_def, liftVecField_apply]
  have horth_Vp : ⟪liftVecField g (orthCompODE φ hφ V) p, assocVecA φ hφ p⟫_ℝ = 0 := by
    rw [assocVecA_def, inner_liftVecField, assocMetric_inner_orthCompODE_odeVecField]
  rw [covDerivVec_twice_assocVecA_smul_assocVecU φ hφ hδ_sm hJ_eq p, horth_Vp, zero_smul,
    sub_zero, liftVecField_orthCompODE] at hVp_eq
  have hAρ : dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) σ) p.ofWithMetric =
      -dirDeriv (odeVecField φ) ρ p.ofWithMetric := by
    rw [funext hρ_eq, dirDeriv_neg, neg_neg]
  rw [hcov2, add_assoc, hVp_eq, add_zero, hAρ]

/-- A Lie point symmetry `V` of `du/dx = φ` with `[V, A] = ρ A` lifts to a Jacobi field relative to
`A` on `AssocSurface φ hφ` if and only if `ρ` is a first integral of `A`. -/
theorem isRelativeJacobiField_assoc_iff_isFirstIntegral (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    {ρ : U → ℝ} (hbr : ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p) :
    IsRelativeJacobiField (AssocSurface φ hφ) (assocVecA φ hφ)
      (liftVecField (assocMetric φ hφ) V) ↔ IsFirstIntegral (odeVecField φ) ρ := by
  let g := assocMetric φ hφ
  let S := AssocSurface φ hφ
  have hρ_eq := fun q ↦ liePointSymmetry_factor_eq_neg_dirDeriv φ hφ hV hbr q
  have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := by
    rw [funext hρ_eq]
    exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ)
      (contMDiff_assocMetric_inner_odeVecField φ hφ hV)).neg
  rw [isRelativeJacobiField_iff (odeVecField_isGeodesicVecField_assoc φ hφ)
    (norm_assocVecA φ hφ) (contMDiff_liftVecField g hV), isFirstIntegral_iff]
  constructor
  · intro hjac
    refine ⟨hρ_sm, fun q ↦ ?_⟩
    let p : S := TauCeti.WithMetric.toWithMetric g q
    have hp := hjac p
    rw [relativeJacobiOp_eq_neg_dirDeriv_factor φ hφ hV hbr p] at hp
    have hA_ne : assocVecA φ hφ p ≠ 0 := fun h0 ↦ by
      have hn := norm_assocVecA φ hφ p; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have h0 := (smul_eq_zero.mp hp).resolve_right hA_ne
    rwa [TauCeti.WithMetric.ofWithMetric_toWithMetric (g := g) q, neg_eq_zero] at h0
  · rintro ⟨_, hAρ⟩ p
    rw [relativeJacobiOp_eq_neg_dirDeriv_factor φ hφ hV hbr p, hAρ p.ofWithMetric,
      neg_zero, zero_smul]

/-- Any Lie point symmetry `V` of `du/dx = φ` orthogonal to `A` on `AssocSurface φ hφ` is a
Jacobi field relative to `A`. -/
theorem isRelativeJacobiField_of_isLiePointSymmetry_orthogonal (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hsymm : IsLiePointSymmetry φ V)
    (horth : ∀ p : AssocSurface φ hφ,
      ⟪liftVecField (assocMetric φ hφ) V p, assocVecA φ hφ p⟫_ℝ = 0) :
    IsRelativeJacobiField (AssocSurface φ hφ) (assocVecA φ hφ)
      (liftVecField (assocMetric φ hφ) V) := by
  have heq : liftVecField (assocMetric φ hφ) V =
      liftVecField (assocMetric φ hφ) (orthCompODE φ hφ V) := by
    funext p; rw [liftVecField_orthCompODE, horth p, zero_smul, sub_zero]
  rw [heq]; exact orthCompODE_isRelativeJacobiField φ hφ hsymm

/-- Every symmetrizing factor `δ` for `∂_u` with respect to `du/dx = φ` satisfies the Jacobi PDE
`A²(δ) + K δ = 0` on `AssocSurface φ hφ`. -/
theorem dirDeriv_twice_add_gaussianCurvature_mul_eq_zero_of_isSymmetrizingFactor
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {δ : U → ℝ}
    (hδ : IsSymmetrizingFactor φ (partialUField U) δ) (p : AssocSurface φ hφ) :
    dirDeriv (odeVecField φ) (dirDeriv (odeVecField φ) δ) p.ofWithMetric +
      gaussianCurvature (AssocSurface φ hφ) p * δ p.ofWithMetric = 0 := by
  let g := assocMetric φ hφ
  let S := AssocSurface φ hφ
  let V : Π q : U, TangentSpace I2 q := fun q ↦ δ q • partialUField U q
  have hV_sm : ContMDiff I2 I2.tangent ∞ (fun q : U ↦ (V q : TangentBundle I2 U)) :=
    hδ.1.smul_section (contMDiff_partialUField U)
  have horth : ∀ q : S, ⟪liftVecField g V q, assocVecA φ hφ q⟫_ℝ = 0 := fun q ↦ by
    rw [liftVecField_apply, map_smul, ← liftVecField_apply, ← assocVecU_def,
      real_inner_smul_left, real_inner_comm, inner_assocVecA_assocVecU, mul_zero]
  have hjac_p := (isRelativeJacobiField_iff (odeVecField_isGeodesicVecField_assoc φ hφ)
    (norm_assocVecA φ hφ) (contMDiff_liftVecField g hV_sm)).1
    (isRelativeJacobiField_of_isLiePointSymmetry_orthogonal φ hφ hδ.2 horth) p
  have hV_eq : liftVecField g V = fun q : S ↦ liftScalar g δ q • assocVecU φ hφ q := by
    funext q; rw [liftScalar_apply, liftVecField_apply, map_smul, assocVecU_def, liftVecField_apply]
  have hVp : liftVecField g V p = δ p.ofWithMetric • assocVecU φ hφ p := by
    rw [hV_eq]; dsimp only; rw [liftScalar_apply]
  rw [covDerivVec_twice_assocVecA_smul_assocVecU φ hφ hδ.1 hV_eq p, horth p, zero_smul,
    sub_zero, hVp, smul_smul, ← add_smul] at hjac_p
  have hU_ne : assocVecU φ hφ p ≠ 0 := fun h0 ↦ by
    have hn := norm_assocVecU φ hφ p; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  exact (smul_eq_zero.mp hjac_p).resolve_right hU_ne

end RelativeJacobiSymmetries

/-! ### Constant-Curvature Spherical (`K = 1`) and Hyperbolic (`K = -1`) Nonlinear ODEs -/

section ConstantCurvatureExamples

private lemma contMDiff_signed_sqrt {U : Opens Plane} (s : ℝ)
    (hpos : ∀ q : U, 0 < 1 + s * (coordX q.1 + coordU q.1) ^ 2) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ -1 + √(1 + s * (coordX q.1 + coordU q.1) ^ 2)) := fun p ↦ by
  have hrad : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ 1 + s * (coordX q.1 + coordU q.1) ^ 2) :=
    contMDiff_const.add (contMDiff_const.mul
      (((contMDiff_coordX U).add (contMDiff_coordU U)).pow 2))
  exact contMDiffAt_const.add ((contDiffAt_id.sqrt (hpos p).ne').contMDiffAt.comp p (hrad p))

private lemma gaussianCurvature_signed_sqrt {U : Opens Plane} (s : ℝ)
    (hpos : ∀ q : U, 0 < 1 + s * (coordX q.1 + coordU q.1) ^ 2)
    (φ : U → ℝ) (hφ_eq : ∀ q : U, φ q = -1 + √(1 + s * (coordX q.1 + coordU q.1) ^ 2))
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : AssocSurface φ hφ) :
    gaussianCurvature (AssocSurface φ hφ) p = -s := by
  let z : U → ℝ := (fun r ↦ coordX r.1) + fun r ↦ coordU r.1
  have hz_sm : ContMDiff I2 𝓘(ℝ) ∞ z := (contMDiff_coordX U).add (contMDiff_coordU U)
  have hAφ : dirDeriv (odeVecField φ) φ = fun q : U ↦ s * z q := by
    funext q
    let rad : U → ℝ := (fun _ : U ↦ (1 : ℝ)) + fun r : U ↦ s • z r ^ 2
    have hc1_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : U ↦ (1 : ℝ)) := contMDiff_const
    have hs_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun _ : U ↦ s) := contMDiff_const
    have hsz_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun r : U ↦ s • z r ^ 2) := hs_sm.smul (hz_sm.pow 2)
    have hrad_sm : ContMDiff I2 𝓘(ℝ) ∞ rad := hc1_sm.add hsz_sm
    have hrad_pos : 0 < rad q := by simpa [rad, z, smul_eq_mul] using hpos q
    have hAz : dirDeriv (odeVecField φ) z q = √(rad q) := by
      rw [dirDeriv_add (odeVecField φ) (mdiffAt (contMDiff_coordX U) q)
        (mdiffAt (contMDiff_coordU U) q), dirDeriv_coordX, dirDeriv_coordU,
        coordX_odeVecField, coordU_odeVecField, hφ_eq q]
      simp [rad, z, smul_eq_mul]
    have hArad : dirDeriv (odeVecField φ) rad q = 2 * s * z q * √(rad q) := by
      have hsq : dirDeriv (odeVecField φ) (fun r ↦ z r ^ 2) q =
          2 * z q * dirDeriv (odeVecField φ) z q :=
        dirDeriv_scalar_comp (odeVecField φ) (mdiffAt hz_sm q)
          (by simpa using (hasDerivAt_pow 2 (z q)))
      rw [dirDeriv_add (odeVecField φ) (mdiffAt hc1_sm q) (mdiffAt hsz_sm q), dirDeriv_const,
        dirDeriv_const_smul (odeVecField φ) s (mdiffAt (hz_sm.pow 2) q), hsq, hAz, smul_eq_mul]
      ring
    let sqr : U → ℝ := fun r ↦ √(rad r)
    have hsqr_md : MDifferentiableAt I2 𝓘(ℝ) sqr q :=
      ((contDiffAt_id.sqrt hrad_pos.ne').contMDiffAt.comp q (hrad_sm q)).mdifferentiableAt
        (by simp)
    have hAsqrt : dirDeriv (odeVecField φ) sqr q = s * z q := by
      rw [dirDeriv_scalar_comp (odeVecField φ) (mdiffAt hrad_sm q)
        (Real.hasDerivAt_sqrt hrad_pos.ne'), hArad]
      have hne : √(rad q) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      field_simp [hne]
    have hφ_fun : φ = (fun _ : U ↦ (-1 : ℝ)) + sqr := by
      funext r; simpa [sqr, rad, z, smul_eq_mul] using hφ_eq r
    conv_lhs => arg 2; rw [hφ_fun]
    rw [dirDeriv_add (odeVecField φ) (mdiffAt (contMDiff_const (c := (-1 : ℝ))) q) hsqr_md,
      dirDeriv_const, zero_add, hAsqrt]
  rw [gaussianCurvature_assoc, hAφ]
  change -dirDeriv (partialUField U) (fun q : U ↦ s • z q) p.ofWithMetric = -s
  rw [dirDeriv_const_smul (partialUField U) s (mdiffAt hz_sm p.ofWithMetric),
    dirDeriv_add (partialUField U) (mdiffAt (contMDiff_coordX U) p.ofWithMetric)
      (mdiffAt (contMDiff_coordU U) p.ofWithMetric),
    dirDeriv_partialUField_coordX, dirDeriv_partialUField_coordU, smul_eq_mul]
  ring

/-- Open strip `U = {(x, u) ∈ ℝ² : (x + u)² < 1}` for the spherical-curvature ODE example. -/
def exSphereDomain : Opens Plane :=
  ⟨{p : Plane | (coordX p + coordU p) ^ 2 < 1},
    isOpen_lt (((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous.add
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous).pow 2) continuous_const⟩

theorem exSphereDomain_def :
    (exSphereDomain : Set Plane) = {p : Plane | (coordX p + coordU p) ^ 2 < 1} := by
  rw [exSphereDomain]; rfl

@[simp]
theorem mem_exSphereDomain (p : Plane) : p ∈ exSphereDomain ↔ (coordX p + coordU p) ^ 2 < 1 := by
  rw [← SetLike.mem_coe, exSphereDomain_def]; rfl

/-- The origin belongs to `exSphereDomain`, witnessing that `exSphereDomain` is nonempty. -/
theorem zero_mem_exSphereDomain : (0 : Plane) ∈ exSphereDomain := by
  rw [mem_exSphereDomain]; norm_num

/-- Right-hand side `φ(x, u) = -1 + √(1 - (x + u)²)` of the spherical-curvature ODE. -/
def exSpherePhi (p : exSphereDomain) : ℝ := -1 + √(1 - (coordX p.1 + coordU p.1) ^ 2)

theorem exSpherePhi_def (p : exSphereDomain) :
    exSpherePhi p = -1 + √(1 - (coordX p.1 + coordU p.1) ^ 2) := by rw [exSpherePhi]

@[simp]
theorem exSpherePhi_apply (p : exSphereDomain) :
    exSpherePhi p = -1 + √(1 - (coordX p.1 + coordU p.1) ^ 2) := by rw [exSpherePhi]

/-- Smoothness of `exSpherePhi` on `exSphereDomain`. -/
theorem contMDiff_exSpherePhi : ContMDiff I2 𝓘(ℝ) ∞ exSpherePhi :=
  (contMDiff_signed_sqrt (-1) fun q ↦ by
    have hq := (mem_exSphereDomain q.1).mp q.2; linarith).congr fun q ↦ by
    rw [exSpherePhi_apply]; congr 2; ring

/-- Algebraic circle equation `(φ(x, u) + 1)² + (x + u)² = 1` under `Y = φ + 1`, `Z = x + u`. -/
theorem exSpherePhi_circle_eq (p : exSphereDomain) :
    (exSpherePhi p + 1) ^ 2 + (coordX p.1 + coordU p.1) ^ 2 = 1 := by
  have hz : 0 ≤ 1 - (coordX p.1 + coordU p.1) ^ 2 :=
    (sub_pos.mpr ((mem_exSphereDomain p.1).mp p.2)).le
  rw [exSpherePhi_apply, show -1 + √(1 - (coordX p.1 + coordU p.1) ^ 2) + 1 =
    √(1 - (coordX p.1 + coordU p.1) ^ 2) by ring, Real.sq_sqrt hz]; ring

/-- The associated surface of `du/dx = -1 + √(1 - (x + u)²)` has constant Gaussian curvature `1`. -/
theorem gaussianCurvature_exSpherePhi
    (p : AssocSurface exSpherePhi contMDiff_exSpherePhi) :
    gaussianCurvature (AssocSurface exSpherePhi contMDiff_exSpherePhi) p = 1 := by
  simpa using gaussianCurvature_signed_sqrt (-1)
    (fun q ↦ by have hq := (mem_exSphereDomain q.1).mp q.2; linarith) exSpherePhi
    (fun q ↦ by rw [exSpherePhi_apply]; congr 2; ring) contMDiff_exSpherePhi p

/-- Right-hand side `φ(x, u) = -1 + √(1 + (x + u)²)` of the hyperbolic-curvature ODE on `ℝ²`. -/
def exHypPhi (p : (⊤ : Opens Plane)) : ℝ := -1 + √(1 + (coordX p.1 + coordU p.1) ^ 2)

theorem exHypPhi_def (p : (⊤ : Opens Plane)) :
    exHypPhi p = -1 + √(1 + (coordX p.1 + coordU p.1) ^ 2) := by rw [exHypPhi]

@[simp]
theorem exHypPhi_apply (p : (⊤ : Opens Plane)) :
    exHypPhi p = -1 + √(1 + (coordX p.1 + coordU p.1) ^ 2) := by rw [exHypPhi]

/-- Smoothness of `exHypPhi` on `⊤ : Opens Plane`. -/
theorem contMDiff_exHypPhi : ContMDiff I2 𝓘(ℝ) ∞ exHypPhi :=
  (contMDiff_signed_sqrt 1 fun _ ↦ by positivity).congr fun q ↦ by
    rw [exHypPhi_apply]; congr 2; ring

/-- Algebraic hyperbola equation `(φ(x, u) + 1)² - (x + u)² = 1` under `Y = φ + 1`, `Z = x + u`. -/
theorem exHypPhi_hyperbola_eq (p : (⊤ : Opens Plane)) :
    (exHypPhi p + 1) ^ 2 - (coordX p.1 + coordU p.1) ^ 2 = 1 := by
  have hz : 0 ≤ 1 + (coordX p.1 + coordU p.1) ^ 2 := by positivity
  rw [exHypPhi_apply, show -1 + √(1 + (coordX p.1 + coordU p.1) ^ 2) + 1 =
    √(1 + (coordX p.1 + coordU p.1) ^ 2) by ring, Real.sq_sqrt hz]; ring

/-- The associated surface of `du/dx = -1 + √(1 + (x + u)²)` has constant Gaussian curvature `-1`.
-/
theorem gaussianCurvature_exHypPhi
    (p : AssocSurface exHypPhi contMDiff_exHypPhi) :
    gaussianCurvature (AssocSurface exHypPhi contMDiff_exHypPhi) p = -1 := by
  simpa using gaussianCurvature_signed_sqrt 1 (fun _ ↦ by positivity) exHypPhi
    (fun q ↦ by rw [exHypPhi_apply]; congr 2; ring) contMDiff_exHypPhi p

end ConstantCurvatureExamples

/-! ### Flatness (`K = 0`), Antiderivative First Integrals, Counterexample, and Quadrature -/

section FlatnessAndIntegrability

variable {U : Opens Plane}

/-- On a flat associated surface (`K = 0`), `∂_u(A(φ))` vanishes identically on `U`, so `A(φ)` is
constant along every vertical segment contained in `U`. -/
theorem dirDeriv_odeVecField_const_on_u_of_flat (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (hflat : ∀ p : AssocSurface φ hφ, gaussianCurvature (AssocSurface φ hφ) p = 0) :
    (∀ q : U, dirDeriv (partialUField U) (dirDeriv (odeVecField φ) φ) q = 0) ∧
      ∀ (x u₁ u₂ : ℝ), (∀ u ∈ uIcc u₁ u₂, mkPlane x u ∈ U) →
        ∀ (hu₁ : mkPlane x u₁ ∈ U) (hu₂ : mkPlane x u₂ ∈ U),
          dirDeriv (odeVecField φ) φ ⟨mkPlane x u₁, hu₁⟩ =
            dirDeriv (odeVecField φ) φ ⟨mkPlane x u₂, hu₂⟩ := by
  have hzero : ∀ q : U, dirDeriv (partialUField U) (dirDeriv (odeVecField φ) φ) q = 0 := fun q ↦ by
    have hq := hflat (TauCeti.WithMetric.toWithMetric (assocMetric φ hφ) q)
    rw [gaussianCurvature_assoc] at hq; exact neg_eq_zero.mp hq
  refine ⟨hzero, fun x u₁ u₂ hseg hu₁ hu₂ ↦ ?_⟩
  let Aφ : U → ℝ := dirDeriv (odeVecField φ) φ
  have hAφ_sm : ContMDiff I2 𝓘(ℝ) ∞ Aφ := contMDiff_dirDeriv (contMDiff_odeVecField hφ) hφ
  let V : Set ℝ := {u : ℝ | mkPlane x u ∈ U}
  have hV_open : IsOpen V :=
    U.isOpen.preimage (contDiff_mkPlane.continuous.comp (continuous_const.prodMk continuous_id))
  let p₀ : U := ⟨mkPlane x u₁, hu₁⟩
  classical
  let σ : ℝ → U := fun u ↦ if hu : mkPlane x u ∈ U then ⟨mkPlane x u, hu⟩ else p₀
  have hderiv_zero : ∀ u ∈ V, HasDerivAt (Aφ ∘ σ) 0 u := fun u hu ↦ by
    have hmk_d : HasDerivAt (fun r : ℝ ↦ mkPlane x r) basisU u := by
      refine (((hasFDerivAt_mkPlane x u).comp u
        ((hasDerivAt_const u x).hasFDerivAt.prodMk
          (hasDerivAt_id u).hasFDerivAt)).hasDerivAt).congr_deriv ?_
      ext i; fin_cases i <;> simp [basisU_def]
    have hval_ev : (Subtype.val ∘ σ) =ᶠ[𝓝 u] fun r ↦ mkPlane x r := by
      filter_upwards [hV_open.mem_nhds hu] with r hr
      exact congrArg Subtype.val (dite_eq_left hr)
    have hσ_sm : ContMDiffAt 𝓘(ℝ, ℝ) I2 ∞ σ u := by
      rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U]
      exact (contDiff_mkPlane.contDiffAt.comp u
        (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt.congr_of_eventuallyEq hval_ev
    have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I2 σ u := hσ_sm.mdifferentiableAt (by simp)
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) I2 (Subtype.val ∘ σ) u (1 : ℝ) = basisU := by
      rw [((hmk_d.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hval_ev).mfderiv]
      exact one_smul ℝ basisU
    have hchain := hcomp_mf.symm.trans (DFunLike.congr_fun (mfderiv_comp u
      ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero) hσ_md) (1 : ℝ))
    change basisU = mfderiv I2 I2 (Subtype.val : U → Plane) (σ u)
      (mfderiv 𝓘(ℝ, ℝ) I2 σ u (1 : ℝ)) at hchain
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hchain
    have hchain' : tangentSpaceCastModel I2 (σ u) (mfderiv 𝓘(ℝ, ℝ) I2 σ u (1 : ℝ)) = basisU :=
      hchain.symm
    have hvel : mfderiv 𝓘(ℝ, ℝ) I2 σ u (1 : ℝ) = partialUField U (σ u) :=
      (tangentSpaceCastModel I2 (σ u)).injective (hchain'.trans (partialUField_apply U _).symm)
    have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) I2 σ u
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (partialUField U (σ u))) := by
      refine hσ_md.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
      have hr1 : r • (1 : ℝ) = r := mul_one r
      calc mfderiv 𝓘(ℝ, ℝ) I2 σ u r
          = mfderiv 𝓘(ℝ, ℝ) I2 σ u (r • (1 : ℝ)) := by rw [hr1]
        _ = r • mfderiv 𝓘(ℝ, ℝ) I2 σ u (1 : ℝ) := (mfderiv 𝓘(ℝ, ℝ) I2 σ u).map_smul r 1
        _ = r • partialUField U (σ u) := by rw [hvel]
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve (mdiffAt hAφ_sm (σ u)) hcurve
    rwa [← dirDeriv_def, hzero (σ u)] at hd
  let a := min u₁ u₂
  let b := max u₁ u₂
  have hab_sub : Icc a b ⊆ V := fun u hu ↦ hseg u hu
  have hconst_ab : (Aφ ∘ σ) u₁ = (Aφ ∘ σ) u₂ := by
    by_cases heq : a = b
    · have hu_eq : u₁ = u₂ := by
        linarith [min_le_left u₁ u₂, le_max_left u₁ u₂, min_le_right u₁ u₂, le_max_right u₁ u₂]
      rw [hu_eq]
    · have hu_diff : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (lt_of_le_of_ne min_le_max heq)
      refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hderiv_zero u (hab_sub hu)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_) ⟨min_le_left u₁ u₂, le_max_left u₁ u₂⟩
        ⟨min_le_right u₁ u₂, le_max_right u₁ u₂⟩
      rw [(hderiv_zero u (hab_sub hu)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu_diff u hu)]
      exact ContinuousLinearMap.ext fun (_ : ℝ) ↦ by simp
  simpa only [Function.comp_apply, σ, dite_eq_left hu₁, dite_eq_left hu₂] using hconst_ab

/-- If `Ψ : ℝ → ℝ` is smooth on the `x`-projection of `U` and satisfies `Ψ'(x) = A(φ)(x, u)` for
every `(x, u) ∈ U`, then `F(x, u) = φ(x, u) - Ψ(x)` is a smooth first integral of `A` with
`∂_u F = ∂_u φ`, and the associated surface has zero Gaussian curvature. -/
theorem phi_sub_antideriv_isFirstIntegral (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {Ψ : ℝ → ℝ} (hΨ_sm : ∀ p : U, ContDiffAt ℝ ∞ Ψ (coordX p.1))
    (hΨ_deriv : ∀ p : U, HasDerivAt Ψ (dirDeriv (odeVecField φ) φ p) (coordX p.1)) :
    let F : U → ℝ := fun p ↦ φ p - Ψ (coordX p.1)
    IsFirstIntegral (odeVecField φ) F ∧
      (∀ p : U, dirDeriv (partialUField U) F p = dirDeriv (partialUField U) φ p) ∧
      (∀ p : AssocSurface φ hφ, gaussianCurvature (AssocSurface φ hφ) p = 0) := by
  intro F
  have hΨ_comp_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Ψ (coordX p.1)) := fun p ↦
    (hΨ_sm p).contMDiffAt.comp p ((contMDiff_coordX U) p)
  have hF_sm : ContMDiff I2 𝓘(ℝ) ∞ F := hφ.sub hΨ_comp_sm
  have hAF : ∀ p : U, dirDeriv (odeVecField φ) F p = 0 := fun p ↦ by
    have hAΨ : dirDeriv (odeVecField φ) (fun q : U ↦ Ψ (coordX q.1)) p =
        dirDeriv (odeVecField φ) φ p := by
      rw [dirDeriv_scalar_comp (odeVecField φ) (mdiffAt (contMDiff_coordX U) p) (hΨ_deriv p),
        dirDeriv_coordX, coordX_odeVecField, mul_one]
    change dirDeriv (odeVecField φ) (φ - fun q : U ↦ Ψ (coordX q.1)) p = 0
    rw [dirDeriv_sub (odeVecField φ) (mdiffAt hφ p) (mdiffAt hΨ_comp_sm p), hAΨ, sub_self]
  have huF : ∀ p : U, dirDeriv (partialUField U) F p = dirDeriv (partialUField U) φ p := fun p ↦ by
    have huΨ : dirDeriv (partialUField U) (fun q : U ↦ Ψ (coordX q.1)) p = 0 := by
      rw [dirDeriv_scalar_comp (partialUField U) (mdiffAt (contMDiff_coordX U) p) (hΨ_deriv p),
        dirDeriv_partialUField_coordX, mul_zero]
    change dirDeriv (partialUField U) (φ - fun q : U ↦ Ψ (coordX q.1)) p = _
    rw [dirDeriv_sub (partialUField U) (mdiffAt hφ p) (mdiffAt hΨ_comp_sm p), huΨ, sub_zero]
  refine ⟨⟨hF_sm, hAF⟩, huF, fun p ↦ ?_⟩
  have hAφ_eq : dirDeriv (odeVecField φ) φ = fun q : U ↦ fderiv ℝ Ψ (coordX q.1) 1 := by
    funext q; simpa using (DFunLike.congr_fun (hΨ_deriv q).hasFDerivAt.fderiv 1).symm
  have hdΨ_diff : DifferentiableAt ℝ (fun x ↦ fderiv ℝ Ψ x 1) (coordX p.ofWithMetric.1) :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp _
      ((hΨ_sm p.ofWithMetric).fderiv_right (m := ∞) (by simp))).differentiableAt (by simp)
  rw [gaussianCurvature_assoc, hAφ_eq,
    dirDeriv_scalar_comp (partialUField U) (mdiffAt (contMDiff_coordX U) p.ofWithMetric)
      hdΨ_diff.hasDerivAt, dirDeriv_partialUField_coordX, mul_zero, neg_zero]

/-- Under the nondegeneracy condition `φ_u ≠ 0` on `U`, when `Ψ'(x) = A(φ)(x, u)`, a smooth
function `f` on an open interval `I` solves `du/dx = φ(x, u)` if and only if `φ(x, f x) - Ψ(x)` is
constant on `I`. -/
theorem isODESolution_iff_phi_sub_antideriv_eq_const (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {Ψ : ℝ → ℝ} (hΨ_deriv : ∀ p : U, HasDerivAt Ψ (dirDeriv (odeVecField φ) φ p) (coordX p.1))
    (hφu : ∀ p : U, dirDeriv (partialUField U) φ p ≠ 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    {f : ℝ → ℝ} (hf_sm : ContDiffOn ℝ ∞ f I) (hmem : ∀ x ∈ I, mkPlane x (f x) ∈ U) :
    IsODESolution φ f I ↔
      ∃ C : ℝ, ∀ (x : ℝ) (hx : x ∈ I), φ ⟨mkPlane x (f x), hmem x hx⟩ - Ψ x = C := by
  have hderiv_along (x : ℝ) (hx : x ∈ I) :
      let px : U := ⟨mkPlane x (f x), hmem x hx⟩
      HasDerivAt (fun r ↦ φ (graphCurve U px f r) - Ψ r)
        ((deriv f x - φ px) * dirDeriv (partialUField U) φ px) x := by
    intro px
    have hx_nhds : I ∈ 𝓝 x := hI_open.mem_nhds hx
    have hfd : HasDerivAt f (deriv f x) x :=
      ((hf_sm.contDiffAt hx_nhds).differentiableAt (by simp)).hasDerivAt
    have hmk : HasDerivAt (fun r ↦ mkPlane r (f r)) (basisX + deriv f x • basisU) x := by
      refine (((hasFDerivAt_mkPlane x (f x)).comp x
        ((hasDerivAt_id x).hasFDerivAt.prodMk hfd.hasFDerivAt)).hasDerivAt).congr_deriv ?_
      ext i; fin_cases i <;> simp [basisX_def, basisU_def]
    have hval : (Subtype.val ∘ graphCurve U px f) =ᶠ[𝓝 x] fun r ↦ mkPlane r (f r) := by
      filter_upwards [hx_nhds] with r hr; simp [graphCurve_of_mem (hmem r hr)]
    have hcomp_mf : HasMFDerivAt 𝓘(ℝ, ℝ) I2 (Subtype.val ∘ graphCurve U px f) x
        ((1 : ℝ →L[ℝ] ℝ).smulRight (basisX + deriv f x • basisU)) :=
      (hmk.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hval
    have hmd_graph : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x :=
      ((contMDiffOn_graphCurve hf_sm hmem).contMDiffAt hx_nhds).mdifferentiableAt (by simp)
    have hchain := DFunLike.congr_fun (hcomp_mf.mfderiv.symm.trans (mfderiv_comp x
      ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero) hmd_graph)) 1
    change (1 : ℝ) • (basisX + deriv f x • basisU) =
      mfderiv I2 I2 (Subtype.val : U → Plane) (graphCurve U px f x)
        (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x (1 : ℝ)) at hchain
    rw [one_smul, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hchain
    let q : U := graphCurve U px f x
    have hgx : q = px := graphCurve_of_mem (hmem x hx)
    have hchain' : tangentSpaceCastModel I2 q (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x 1) =
        basisX + deriv f x • basisU := hchain.symm
    have hvel : mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x 1 =
        odeVecField φ q + (deriv f x - φ q) • partialUField U q := by
      apply (tangentSpaceCastModel I2 q).injective
      rw [hchain', map_add, map_smul, tangentSpaceCastModel_odeVecField, partialUField_apply]
      ext i; fin_cases i <;> simp
    have hcurve_mf : HasMFDerivAt 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x 1)) := by
      refine hmd_graph.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
      have hr1 : r • (1 : ℝ) = r := mul_one r
      calc mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x r
          = mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x (r • (1 : ℝ)) := by rw [hr1]
        _ = r • mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x 1 :=
            (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x).map_smul r 1
    have hφ_curve : HasDerivAt (φ ∘ graphCurve U px f)
        (mvfderiv I2 φ q (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U px f) x 1)) x :=
      TauCeti.Manifold.hasDerivAt_comp_curve (mdiffAt hφ q) hcurve_mf
    rw [hvel, map_add, map_smul, smul_eq_mul, ← dirDeriv_def, ← dirDeriv_def, hgx] at hφ_curve
    have hΨ_x : HasDerivAt Ψ (dirDeriv (odeVecField φ) φ px) x := by simpa [px] using hΨ_deriv px
    exact (hφ_curve.sub hΨ_x).congr_deriv (by ring)
  constructor
  · intro hsol
    by_cases hne : I.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let p₀ : U := ⟨mkPlane x₀ (f x₀), hmem x₀ hx₀⟩
      let g : ℝ → ℝ := fun r ↦ φ (graphCurve U p₀ f r) - Ψ r
      have hg_deriv : ∀ x ∈ I, HasDerivAt g 0 x := fun x hx ↦ by
        let px : U := ⟨mkPlane x (f x), hmem x hx⟩
        have hd := hderiv_along x hx; dsimp only at hd
        have hd0 : (deriv f x - φ px) * dirDeriv (partialUField U) φ px = 0 := by
          rw [hsol.deriv_eq x hx (hmem x hx), sub_self, zero_mul]
        rw [hd0] at hd
        have hev : g =ᶠ[𝓝 x] fun r ↦ φ (graphCurve U px f r) - Ψ r := by
          filter_upwards [hI_open.mem_nhds hx] with r hr
          simp only [g, graphCurve_of_mem (hmem r hr)]
        exact hd.congr_of_eventuallyEq hev
      refine ⟨g x₀, fun x hx ↦ ?_⟩
      have hc := hI_open.is_const_of_deriv_eq_zero hI_ord.isPreconnected
        (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hg_deriv r hr).deriv) hx hx₀
      simpa only [g, graphCurve_of_mem (hmem x hx)] using hc
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun x hx ↦ ?_⟩; rw [hne] at hx; exact False.elim hx
  · rintro ⟨C, hC⟩
    refine ⟨hI_open, hI_ord, hf_sm, hmem, fun x hx hxU ↦ ?_⟩
    let px : U := ⟨mkPlane x (f x), hmem x hx⟩
    have hd := hderiv_along x hx; dsimp only at hd
    have hev_const : (fun r ↦ φ (graphCurve U px f r) - Ψ r) =ᶠ[𝓝 x] fun _ ↦ C := by
      filter_upwards [hI_open.mem_nhds hx] with r hr
      rw [graphCurve_of_mem (hmem r hr), hC r hr]
    have hd0 := (hasDerivAt_const x C).congr_of_eventuallyEq hev_const
    have hsub0 : deriv f x - φ px = 0 := (mul_eq_zero.mp (hd.unique hd0)).resolve_right (hφu px)
    exact sub_eq_zero.mp hsub0

/-- Degeneracy counterexample when `φ_u = 0`: for `du/dx = x` on `ℝ²`, the associated surface is
flat (`K = 0`) and `Ψ(x) = x` satisfies `Ψ'(x) = 1 = A(φ)`, yet `φ(x, u) - Ψ(x) = 0` identically,
so `f(x) = 0` satisfies `φ(x, f x) - Ψ(x) = 0` everywhere while `f` is not a solution of
`du/dx = x`. -/
theorem flatAssoc_phi_sub_psi_const_counterexample :
    let U0 : Opens Plane := ⊤
    let φ : U0 → ℝ := fun p ↦ coordX p.1
    let hφ : ContMDiff I2 𝓘(ℝ) ∞ φ := contMDiff_coordX U0
    let Ψ : ℝ → ℝ := fun x ↦ x
    let f : ℝ → ℝ := fun _ ↦ 0
    (∀ p : AssocSurface φ hφ, gaussianCurvature (AssocSurface φ hφ) p = 0) ∧
      (∀ p : U0, HasDerivAt Ψ (dirDeriv (odeVecField φ) φ p) (coordX p.1)) ∧
      (∀ p : U0, φ p - Ψ (coordX p.1) = 0) ∧
      (∀ x : ℝ, φ ⟨mkPlane x (f x), trivial⟩ - Ψ x = 0) ∧
      ¬ IsODESolution φ f univ := by
  intro U0 φ hφ Ψ f
  have hΨ_d : ∀ p : U0, HasDerivAt Ψ (dirDeriv (odeVecField φ) φ p) (coordX p.1) := fun p ↦ by
    have hAφ : dirDeriv (odeVecField φ) φ p = 1 := by
      change dirDeriv (odeVecField φ) (fun q : U0 ↦ coordX q.1) p = 1
      rw [dirDeriv_coordX, coordX_odeVecField]
    rw [hAφ]; exact hasDerivAt_id (coordX p.1)
  have hflat := (phi_sub_antideriv_isFirstIntegral φ hφ (fun _ ↦ contDiffAt_id) hΨ_d).2.2
  refine ⟨hflat, hΨ_d, fun p ↦ sub_self (coordX p.1), fun x ↦ by simp [φ, Ψ], fun hsol ↦ ?_⟩
  have h1 := hsol.deriv_eq 1 trivial trivial; simp [f, φ] at h1

/-- Unconditional local quadrature for flat associated surfaces: if `K = 0` everywhere on
`AssocSurface φ hφ`, then for every point `p₀ ∈ U` there exist a global smooth integrating factor
`μ : U → ℝ` with `μ p₀ ≠ 0` and a neighborhood `W ∈ 𝓝 p₀` with a smooth first integral `F : U → ℝ`
satisfying `dF = μ ω`, `A(F) = 0`, and `∂_u F = μ ≠ 0` on `W`. -/
theorem exists_nhds_quadrature_of_gaussianCurvature_assoc_eq_zero
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (hflat : ∀ p : AssocSurface φ hφ, gaussianCurvature (AssocSurface φ hφ) p = 0) (p₀ : U) :
    ∃ μ : U → ℝ, IsIntegratingFactor φ hφ μ ∧ μ p₀ ≠ 0 ∧
      ∃ W ∈ 𝓝 p₀, ∃ F : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ F ∧
        (∀ p ∈ W,
          (∀ v : TangentSpace I2 p, mvfderiv I2 F p v = μ p * (odeForm φ hφ).1 p ![v]) ∧
          dirDeriv (odeVecField φ) F p = 0 ∧
          dirDeriv (partialUField U) F p = μ p ∧ μ p ≠ 0) := by
  let c₀ : ℝ := dirDeriv (partialUField U) φ p₀ + 1
  let δ : U → ℝ := fun p ↦ 1 + c₀ * (coordX p.1 - coordX p₀.1)
  have hδ_sm : ContMDiff I2 𝓘(ℝ) ∞ δ :=
    contMDiff_const.add (contMDiff_const.mul ((contMDiff_coordX U).sub contMDiff_const))
  have hAδ : dirDeriv (odeVecField φ) δ = fun _ ↦ c₀ := by
    funext p
    have hg_d : HasDerivAt (fun x : ℝ ↦ 1 + c₀ * (x - coordX p₀.1)) c₀ (coordX p.1) :=
      ((hasDerivAt_const _ (1 : ℝ)).add
        (((hasDerivAt_id _).sub_const (coordX p₀.1)).const_mul c₀)).congr_deriv (by ring)
    rw [show δ = fun q : U ↦ (fun x : ℝ ↦ 1 + c₀ * (x - coordX p₀.1)) (coordX q.1) from rfl,
      dirDeriv_scalar_comp (odeVecField φ) (mdiffAt (contMDiff_coordX U) p) hg_d,
      dirDeriv_coordX, coordX_odeVecField, mul_one]
  let φu : U → ℝ := dirDeriv (partialUField U) φ
  have hφu_sm : ContMDiff I2 𝓘(ℝ) ∞ φu := contMDiff_dirDeriv (contMDiff_partialUField U) hφ
  let μ : U → ℝ := fun p ↦ c₀ - φu p * δ p
  have hμ_sm : ContMDiff I2 𝓘(ℝ) ∞ μ := contMDiff_const.sub (hφu_sm.mul hδ_sm)
  have hμ_int : IsIntegratingFactor φ hφ μ := by
    rw [isIntegratingFactor_iff_pde φ hφ hμ_sm]
    intro p
    have hAμ : dirDeriv (odeVecField φ) μ p =
        -(φu p * c₀ + dirDeriv (odeVecField φ) φu p * δ p) := by
      change dirDeriv (odeVecField φ) ((fun _ : U ↦ c₀) - φu * δ) p = _
      rw [dirDeriv_sub (odeVecField φ) (mdiffAt (contMDiff_const (c := c₀)) p)
        (mdiffAt (hφu_sm.mul hδ_sm) p), dirDeriv_const,
        dirDeriv_mul (odeVecField φ) (mdiffAt hφu_sm p) (mdiffAt hδ_sm p), hAδ]
      ring
    have hKq := hflat (TauCeti.WithMetric.toWithMetric (assocMetric φ hφ) p)
    rw [gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq φ hφ,
      TauCeti.WithMetric.ofWithMetric_toWithMetric] at hKq
    have hAφu : dirDeriv (odeVecField φ) φu p = -φu p ^ 2 := by
      change -dirDeriv (odeVecField φ) φu p - φu p ^ 2 = 0 at hKq; linarith
    rw [hAμ, hAφu]; dsimp only [μ]; ring
  have hμ0 : μ p₀ ≠ 0 := by
    have h1 : μ p₀ = 1 := by simp [μ, c₀, δ, φu]
    rw [h1]; exact one_ne_zero
  obtain ⟨W, hW, F, hF_sm, hF1, hF2⟩ :=
    exists_nhds_nonconstant_firstIntegral_of_isIntegratingFactor φ hφ hμ_int hμ0
  exact ⟨μ, hμ_int, hμ0, W, hW, F, hF_sm,
    fun p hp ↦ ⟨(hF1 p hp).1, (hF1 p hp).2, (hF2 p hp).1, (hF2 p hp).2⟩⟩

end FlatnessAndIntegrability

/-! ### Flat Associated Surface and Integration of the Lambert-`W` ODE Example -/

section LambertWExample

private theorem contDiffAt_lambertW {z : ℝ} (hz : -Real.exp (-1) < z) :
    ContDiffAt ℝ ∞ Real.lambertW z := by
  let f : ℝ → ℝ := fun w ↦ w * Real.exp w
  let w₀ : ℝ := Real.lambertW z
  have hw₀_gt : -1 < w₀ := Real.lambertW_neg_one_lt hz
  have hfw₀ : f w₀ = z := Real.lambertW_mul_exp hz.le
  have hf_sm : ContDiffAt ℝ ∞ f w₀ := (contDiff_id.mul Real.contDiff_exp).contDiffAt
  have hf_sd : HasStrictDerivAt f ((w₀ + 1) * Real.exp w₀) w₀ :=
    ((hasStrictDerivAt_id w₀).mul (Real.hasStrictDerivAt_exp w₀)).congr_deriv
      (by simp only [id_eq]; ring)
  have hf'_ne : (w₀ + 1) * Real.exp w₀ ≠ 0 := mul_ne_zero (by linarith) (Real.exp_ne_zero w₀)
  have hf_fd := (hf_sd.hasStrictFDerivAt_equiv hf'_ne).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv_sm : ContDiffAt ℝ ∞ (hf_sm.localInverse hf_fd hn) (f w₀) :=
    hf_sm.to_localInverse hf_fd hn
  have hleft : ∀ᶠ w in 𝓝 w₀, Real.lambertW (f w) = w :=
    Filter.eventually_of_mem (Ici_mem_nhds hw₀_gt) fun w hw ↦ Real.lambertW_mul_exp_self hw
  have heq : Real.lambertW =ᶠ[𝓝 (f w₀)] hf_sm.localInverse hf_fd hn :=
    (hf_sm.hasStrictFDerivAt hf_fd hn).localInverse_unique hleft
  rw [← hfw₀]; exact hinv_sm.congr_of_eventuallyEq heq

/-- Normal-form equivalence for `(1 - x) v = e^{(x - 1) v - u} + 1` away from `x = 1`:
`(1 - x) v = e^{(x - 1) v - u} + 1 ↔ v = (W₀(e^{-u - 1}) + 1) / (1 - x)`. -/
theorem lambertODE_normalForm_iff {x : ℝ} (hx : x ≠ 1) (u v : ℝ) :
    (1 - x) * v = Real.exp ((x - 1) * v - u) + 1 ↔
      v = (Real.lambertW (Real.exp (-u - 1)) + 1) / (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  let w : ℝ := (1 - x) * v - 1
  have hv_iff : v = (Real.lambertW (Real.exp (-u - 1)) + 1) / (1 - x) ↔
      Real.lambertW (Real.exp (-u - 1)) = w := by
    rw [eq_div_iff h1x]; dsimp only [w]; constructor <;> intro h <;> linarith
  rw [hv_iff]
  have hexp_ge : -Real.exp (-1) ≤ Real.exp (-u - 1) := by
    linarith [Real.exp_pos (-1 : ℝ), Real.exp_pos (-u - 1)]
  have hexp_split : Real.exp ((x - 1) * v - u) = Real.exp (-u - 1) * Real.exp (-w) := by
    rw [← Real.exp_add]; congr 1; dsimp only [w]; ring
  constructor
  · intro h
    have hw_eq : w = Real.exp (-u - 1) * Real.exp (-w) := by
      rw [← hexp_split]; dsimp only [w]; linarith
    have hw_pos : 0 < w := by rw [hw_eq]; exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [Real.lambertW_eq_iff hexp_ge (by linarith)]
    calc w * Real.exp w
        = (Real.exp (-u - 1) * Real.exp (-w)) * Real.exp w := by rw [← hw_eq]
      _ = Real.exp (-u - 1) * (Real.exp (-w) * Real.exp w) := by ring
      _ = Real.exp (-u - 1) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · intro hW
    have hw_pos : 0 < w := by rw [← hW]; exact Real.lambertW_pos (Real.exp_pos _)
    have hmul : w * Real.exp w = Real.exp (-u - 1) :=
      (Real.lambertW_eq_iff hexp_ge (by linarith)).mp hW
    have hw_eq : w = Real.exp (-u - 1) * Real.exp (-w) := by
      rw [← hmul]
      calc w = w * (Real.exp w * Real.exp (-w)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = (w * Real.exp w) * Real.exp (-w) := by ring
    rw [hexp_split, ← hw_eq]; dsimp only [w]; ring

/-- Open domain `U = {(x, u) ∈ ℝ² : x ≠ 1}` of the normal-form Lambert-`W` ODE. -/
def lambertODEDomain : Opens Plane :=
  ⟨{p : Plane | coordX p ≠ 1},
    isOpen_ne.preimage (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous⟩

theorem lambertODEDomain_def : (lambertODEDomain : Set Plane) = {p : Plane | coordX p ≠ 1} := by
  rw [lambertODEDomain]; rfl

@[simp]
theorem mem_lambertODEDomain (p : Plane) : p ∈ lambertODEDomain ↔ coordX p ≠ 1 := by
  rw [← SetLike.mem_coe, lambertODEDomain_def]; rfl

/-- The origin belongs to `lambertODEDomain`, witnessing that `lambertODEDomain` is nonempty. -/
theorem zero_mem_lambertODEDomain : (0 : Plane) ∈ lambertODEDomain := by
  rw [mem_lambertODEDomain]; norm_num

/-- Normal-form right-hand side `φ(x, u) = (W₀(e^{-u - 1}) + 1) / (1 - x)` on `lambertODEDomain`. -/
def lambertODEPhi (p : lambertODEDomain) : ℝ :=
  (Real.lambertW (Real.exp (-coordU p.1 - 1)) + 1) / (1 - coordX p.1)

theorem lambertODEPhi_def (p : lambertODEDomain) :
    lambertODEPhi p = (Real.lambertW (Real.exp (-coordU p.1 - 1)) + 1) / (1 - coordX p.1) := by
  rw [lambertODEPhi]

@[simp]
theorem lambertODEPhi_apply (p : lambertODEDomain) :
    lambertODEPhi p = (Real.lambertW (Real.exp (-coordU p.1 - 1)) + 1) / (1 - coordX p.1) := by
  rw [lambertODEPhi]

/-- Smoothness of `lambertODEPhi` on `lambertODEDomain`. -/
theorem contMDiff_lambertODEPhi : ContMDiff I2 𝓘(ℝ) ∞ lambertODEPhi := fun p ↦ by
  have hexp_sm : ContMDiff I2 𝓘(ℝ) ∞
      (fun q : lambertODEDomain ↦ Real.exp (-coordU q.1 - 1)) :=
    Real.contDiff_exp.contMDiff.comp
      ((contMDiff_coordU lambertODEDomain).neg.sub contMDiff_const)
  have hz_gt : -Real.exp (-1) < Real.exp (-coordU p.1 - 1) :=
    lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) (Real.exp_pos _)
  have hW_sm : ContMDiffAt I2 𝓘(ℝ) ∞
      (fun q : lambertODEDomain ↦ Real.lambertW (Real.exp (-coordU q.1 - 1))) p :=
    (contDiffAt_lambertW hz_gt).contMDiffAt.comp p (hexp_sm p)
  have hden_sm : ContMDiffAt I2 𝓘(ℝ) ∞ (fun q : lambertODEDomain ↦ 1 - coordX q.1) p :=
    contMDiffAt_const.sub ((contMDiff_coordX lambertODEDomain) p)
  have hden_ne : 1 - coordX p.1 ≠ 0 := sub_ne_zero.mpr ((mem_lambertODEDomain p.1).mp p.2).symm
  exact (hW_sm.add contMDiffAt_const).div₀ hden_sm hden_ne

/-- Along the associated vector field `A`, `A(lambertODEPhi)(x, u) = 1 / (x - 1)²`. -/
theorem dirDeriv_odeVecField_lambertODEPhi (p : lambertODEDomain) :
    dirDeriv (odeVecField lambertODEPhi) lambertODEPhi p = 1 / (coordX p.1 - 1) ^ 2 := by
  let U_L := lambertODEDomain
  let W_u : U_L → ℝ := fun q ↦ Real.lambertW (Real.exp (-coordU q.1 - 1))
  let g_u : U_L → ℝ := W_u + fun _ ↦ (1 : ℝ)
  let h_x : U_L → ℝ := fun q ↦ (1 - coordX q.1)⁻¹
  have h1x_ne : 1 - coordX p.1 ≠ 0 := sub_ne_zero.mpr ((mem_lambertODEDomain p.1).mp p.2).symm
  have hx1_ne : coordX p.1 - 1 ≠ 0 := sub_ne_zero.mpr ((mem_lambertODEDomain p.1).mp p.2)
  have hexp_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U_L ↦ Real.exp (-coordU q.1 - 1)) :=
    Real.contDiff_exp.contMDiff.comp ((contMDiff_coordU U_L).neg.sub contMDiff_const)
  have hWu_sm : ContMDiff I2 𝓘(ℝ) ∞ W_u := fun q ↦
    (contDiffAt_lambertW (lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1)))
      (Real.exp_pos _))).contMDiffAt.comp q (hexp_sm q)
  have hgu_sm : ContMDiff I2 𝓘(ℝ) ∞ g_u := hWu_sm.add contMDiff_const
  have hhx_sm : ContMDiff I2 𝓘(ℝ) ∞ h_x := fun q ↦
    (contMDiffAt_const.sub ((contMDiff_coordX U_L) q)).inv₀
      (sub_ne_zero.mpr ((mem_lambertODEDomain q.1).mp q.2).symm)
  have hφ_eq : lambertODEPhi = g_u * h_x := funext fun q ↦ div_eq_mul_inv _ _
  let z0 : ℝ := Real.exp (-coordU p.1 - 1)
  have hz0_gt : -Real.exp (-1) < z0 :=
    lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) (Real.exp_pos _)
  have hz0_ne : z0 ≠ 0 := Real.exp_ne_zero _
  let W0 : ℝ := Real.lambertW z0
  have h1W_ne : 1 + W0 ≠ 0 := by linarith [Real.lambertW_pos (Real.exp_pos (-coordU p.1 - 1))]
  have hAgu : dirDeriv (odeVecField lambertODEPhi) g_u p =
      -(W0 / (1 + W0)) * lambertODEPhi p := by
    have hA_arg : dirDeriv (odeVecField lambertODEPhi) (fun q : U_L ↦ -coordU q.1 - 1) p =
        -lambertODEPhi p := by
      change dirDeriv (odeVecField lambertODEPhi)
        ((fun q : U_L ↦ -coordU q.1) - fun _ : U_L ↦ (1 : ℝ)) p = -lambertODEPhi p
      rw [dirDeriv_sub (odeVecField lambertODEPhi) (mdiffAt (contMDiff_coordU U_L).neg p)
        (mdiffAt (contMDiff_const (c := (1 : ℝ))) p), dirDeriv_neg, dirDeriv_coordU,
        coordU_odeVecField, dirDeriv_const, sub_zero]
    have hA_exp : dirDeriv (odeVecField lambertODEPhi)
        (fun q : U_L ↦ Real.exp (-coordU q.1 - 1)) p = -z0 * lambertODEPhi p := by
      rw [dirDeriv_exp (odeVecField lambertODEPhi)
        (mdiffAt ((contMDiff_coordU U_L).neg.sub contMDiff_const) p), hA_arg]
      dsimp only [z0]; ring
    have hA_W : dirDeriv (odeVecField lambertODEPhi) W_u p =
        -(W0 / (1 + W0)) * lambertODEPhi p := by
      rw [show W_u = fun q : U_L ↦ Real.lambertW (Real.exp (-coordU q.1 - 1)) from rfl,
        dirDeriv_scalar_comp (odeVecField lambertODEPhi) (mdiffAt hexp_sm p)
          (Real.hasDerivAt_lambertW_of_ne_zero hz0_gt hz0_ne), hA_exp]
      dsimp only [W0, z0] at hz0_ne h1W_ne ⊢
      field_simp [hz0_ne, h1W_ne]
    rw [dirDeriv_add (odeVecField lambertODEPhi) (mdiffAt hWu_sm p)
      (mdiffAt (contMDiff_const (c := (1 : ℝ))) p), hA_W, dirDeriv_const, add_zero]
  have hAhx : dirDeriv (odeVecField lambertODEPhi) h_x p = 1 / (1 - coordX p.1) ^ 2 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) (1 / (1 - coordX p.1) ^ 2) (coordX p.1) :=
      (((hasDerivAt_id (coordX p.1)).const_sub (1 : ℝ)).inv h1x_ne).congr_deriv
        (by ring : - -1 / (1 - coordX p.1) ^ 2 = 1 / (1 - coordX p.1) ^ 2)
    rw [show h_x = fun q : U_L ↦ (fun x : ℝ ↦ (1 - x)⁻¹) (coordX q.1) from rfl,
      dirDeriv_scalar_comp (odeVecField lambertODEPhi) (mdiffAt (contMDiff_coordX U_L) p) hd,
      dirDeriv_coordX, coordX_odeVecField, mul_one]
  conv_lhs => arg 2; rw [hφ_eq]
  rw [dirDeriv_mul (odeVecField lambertODEPhi) (mdiffAt hgu_sm p) (mdiffAt hhx_sm p), hAgu, hAhx]
  dsimp only [g_u, W_u, h_x, Pi.add_apply]
  rw [lambertODEPhi_apply]
  change (W0 + 1) * (1 / (1 - coordX p.1) ^ 2) +
    -(W0 / (1 + W0)) * ((W0 + 1) / (1 - coordX p.1)) * (1 - coordX p.1)⁻¹ =
    1 / (coordX p.1 - 1) ^ 2
  field_simp [h1x_ne, hx1_ne, h1W_ne]; ring

private lemma lambertAntideriv_props :
    (∀ q : lambertODEDomain, ContDiffAt ℝ ∞ (fun x : ℝ ↦ 1 / (1 - x)) (coordX q.1)) ∧
      ∀ q : lambertODEDomain, HasDerivAt (fun x : ℝ ↦ 1 / (1 - x))
        (dirDeriv (odeVecField lambertODEPhi) lambertODEPhi q) (coordX q.1) := by
  refine ⟨fun q ↦ contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
    (sub_ne_zero.mpr ((mem_lambertODEDomain q.1).mp q.2).symm), fun q ↦ ?_⟩
  have h1x : 1 - coordX q.1 ≠ 0 := sub_ne_zero.mpr ((mem_lambertODEDomain q.1).mp q.2).symm
  have hd := (hasDerivAt_const (coordX q.1) (1 : ℝ)).div
    ((hasDerivAt_const (coordX q.1) (1 : ℝ)).sub (hasDerivAt_id (coordX q.1))) h1x
  rw [dirDeriv_odeVecField_lambertODEPhi q]
  exact hd.congr_deriv (by
    dsimp only [Pi.sub_apply, id_eq]
    field_simp [h1x, sub_ne_zero.mpr ((mem_lambertODEDomain q.1).mp q.2)]; ring)

/-- The associated surface of the Lambert-`W` ODE is flat (`K = 0` everywhere). -/
theorem gaussianCurvature_lambertODEPhi
    (p : AssocSurface lambertODEPhi contMDiff_lambertODEPhi) :
    gaussianCurvature (AssocSurface lambertODEPhi contMDiff_lambertODEPhi) p = 0 :=
  (phi_sub_antideriv_isFirstIntegral lambertODEPhi contMDiff_lambertODEPhi
    lambertAntideriv_props.1 lambertAntideriv_props.2).2.2 p

/-- Explicit first integral `F(x, u) = W₀(e^{-u - 1}) / (1 - x)` of the Lambert-`W` ODE. -/
def lambertFirstIntegral (p : lambertODEDomain) : ℝ :=
  Real.lambertW (Real.exp (-coordU p.1 - 1)) / (1 - coordX p.1)

theorem lambertFirstIntegral_def (p : lambertODEDomain) :
    lambertFirstIntegral p = Real.lambertW (Real.exp (-coordU p.1 - 1)) / (1 - coordX p.1) := by
  rw [lambertFirstIntegral]

@[simp]
theorem lambertFirstIntegral_apply (p : lambertODEDomain) :
    lambertFirstIntegral p = Real.lambertW (Real.exp (-coordU p.1 - 1)) / (1 - coordX p.1) := by
  rw [lambertFirstIntegral]

/-- Antiderivative decomposition `F(x, u) = φ(x, u) - 1 / (1 - x)`. -/
theorem lambertFirstIntegral_eq_sub (p : lambertODEDomain) :
    lambertFirstIntegral p = lambertODEPhi p - 1 / (1 - coordX p.1) := by
  rw [lambertFirstIntegral_apply, lambertODEPhi_apply]; ring

/-- `lambertFirstIntegral` is a smooth first integral of `odeVecField lambertODEPhi`. -/
theorem lambertFirstIntegral_isFirstIntegral :
    IsFirstIntegral (odeVecField lambertODEPhi) lambertFirstIntegral := by
  have hfi := (phi_sub_antideriv_isFirstIntegral lambertODEPhi contMDiff_lambertODEPhi
    lambertAntideriv_props.1 lambertAntideriv_props.2).1
  rwa [show (fun p : lambertODEDomain ↦ lambertODEPhi p - 1 / (1 - coordX p.1)) =
      lambertFirstIntegral from funext fun p ↦ (lambertFirstIntegral_eq_sub p).symm] at hfi

/-- Pointwise isolation of `u` from the level-set equation `W₀(e^{-u - 1}) / (1 - x) = C` when
`0 < C (1 - x)`: `x ≠ 1` and `W₀(e^{-u - 1}) / (1 - x) = C ↔ u = -ln(C(1 - x)) - C(1 - x) - 1`. -/
theorem lambertFirstIntegral_eq_const_iff {C x : ℝ} (hxC : 0 < C * (1 - x)) (u : ℝ) :
    x ≠ 1 ∧
      (Real.lambertW (Real.exp (-u - 1)) / (1 - x) = C ↔
        u = -Real.log (C * (1 - x)) - C * (1 - x) - 1) := by
  have h1x : 1 - x ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hxC; exact lt_irrefl 0 hxC
  refine ⟨fun h1 ↦ h1x (by linarith), ?_⟩
  let w : ℝ := C * (1 - x)
  have hexp_ge : -Real.exp (-1) ≤ Real.exp (-u - 1) := by
    linarith [Real.exp_pos (-1 : ℝ), Real.exp_pos (-u - 1)]
  rw [div_eq_iff h1x, Real.lambertW_eq_iff hexp_ge (by linarith [hxC])]
  have hw_exp : w * Real.exp w = Real.exp (Real.log w + w) := by
    rw [Real.exp_add, Real.exp_log hxC]
  change w * Real.exp w = Real.exp (-u - 1) ↔ u = -Real.log w - w - 1
  rw [hw_exp, Real.exp_eq_exp]; constructor <;> intro h <;> linarith

/-- Open half-line domain `{x ∈ ℝ : 0 < C (1 - x)}` of the explicit Lambert-`W` general solution.
-/
def lambertSolDomain (C : ℝ) : Set ℝ := {x : ℝ | 0 < C * (1 - x)}

theorem lambertSolDomain_def (C : ℝ) : lambertSolDomain C = {x : ℝ | 0 < C * (1 - x)} := by
  rw [lambertSolDomain]

@[simp]
theorem mem_lambertSolDomain (C x : ℝ) : x ∈ lambertSolDomain C ↔ 0 < C * (1 - x) := by
  rw [lambertSolDomain_def]; rfl

/-- Explicit closed-form solution family `u_C(x) = -ln(C(1 - x)) - C(1 - x) - 1`. -/
def lambertSol (C x : ℝ) : ℝ := -Real.log (C * (1 - x)) - C * (1 - x) - 1

theorem lambertSol_def (C x : ℝ) : lambertSol C x = -Real.log (C * (1 - x)) - C * (1 - x) - 1 := by
  rw [lambertSol]

@[simp]
theorem lambertSol_apply (C x : ℝ) :
    lambertSol C x = -Real.log (C * (1 - x)) - C * (1 - x) - 1 := by rw [lambertSol]

/-- For every nonzero constant `C ≠ 0`, `lambertSolDomain C` is nonempty and `lambertSol C` solves
both the normal-form ODE `du/dx = lambertODEPhi(x, u)` and the implicit equation
`(1 - x) u'(x) = e^{(x - 1) u'(x) - u(x)} + 1` on `lambertSolDomain C`. -/
theorem lambertSol_isODESolution {C : ℝ} (hC : C ≠ 0) :
    (lambertSolDomain C).Nonempty ∧
      IsODESolution lambertODEPhi (lambertSol C) (lambertSolDomain C) ∧
      ∀ x ∈ lambertSolDomain C,
        (1 - x) * deriv (lambertSol C) x =
          Real.exp ((x - 1) * deriv (lambertSol C) x - lambertSol C x) + 1 := by
  have hne : (lambertSolDomain C).Nonempty := by
    refine ⟨1 - C⁻¹, ?_⟩
    rw [mem_lambertSolDomain, show 1 - (1 - C⁻¹) = C⁻¹ by ring, mul_inv_cancel₀ hC]
    exact zero_lt_one
  have hI_open : IsOpen (lambertSolDomain C) := by
    rw [lambertSolDomain_def]
    exact isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub continuous_id))
  have hI_ord : (lambertSolDomain C).OrdConnected := ⟨fun a ha b hb x hx ↦ by
    rw [mem_lambertSolDomain] at ha hb ⊢
    rcases le_total 0 C with hC0 | hC0 <;> nlinarith [hx.1, hx.2]⟩
  have hf_sm : ContDiffOn ℝ ∞ (lambertSol C) (lambertSolDomain C) := fun x hx ↦ by
    have hxC : 0 < C * (1 - x) := (mem_lambertSolDomain C x).mp hx
    have hw_sm : ContDiffAt ℝ ∞ (fun t : ℝ ↦ C * (1 - t)) x :=
      contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)
    have hlog0 : ContDiffAt ℝ ∞ Real.log (C * (1 - x)) := Real.contDiffAt_log.mpr hxC.ne'
    have hlog_sm : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (C * (1 - t))) x :=
      ContDiffAt.comp (g := Real.log) x hlog0 hw_sm
    exact (((hlog_sm.neg.sub hw_sm).sub contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (lambertSol_apply C t).symm)).contDiffWithinAt
  have hmaps : ∀ x ∈ lambertSolDomain C, mkPlane x (lambertSol C x) ∈ lambertODEDomain :=
    fun x hx ↦ by
      rw [mem_lambertODEDomain, coordX_mkPlane]
      exact (lambertFirstIntegral_eq_const_iff ((mem_lambertSolDomain C x).mp hx) 0).1
  have himp : ∀ x ∈ lambertSolDomain C,
      (1 - x) * deriv (lambertSol C) x =
        Real.exp ((x - 1) * deriv (lambertSol C) x - lambertSol C x) + 1 := fun x hx ↦ by
    have hxC : 0 < C * (1 - x) := (mem_lambertSolDomain C x).mp hx
    have h1x : 1 - x ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hxC; exact lt_irrefl 0 hxC
    have hw_d : HasDerivAt (fun t : ℝ ↦ C * (1 - t)) (-C) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul C
    have hsol_d : HasDerivAt (lambertSol C) (1 / (1 - x) + C) x := by
      refine (((hw_d.log hxC.ne').neg.sub hw_d).sub
        (hasDerivAt_const x (1 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (lambertSol_apply C t).symm) |>.congr_deriv ?_
      field_simp [hC, h1x]; ring
    rw [hsol_d.deriv, lambertSol_apply]
    have hexp_arg : (x - 1) * (1 / (1 - x) + C) -
        (-Real.log (C * (1 - x)) - C * (1 - x) - 1) = Real.log (C * (1 - x)) := by
      field_simp [h1x]; ring
    rw [hexp_arg, Real.exp_log hxC]; field_simp [h1x]; ring
  refine ⟨hne, ⟨hI_open, hI_ord, hf_sm, hmaps, fun x hx hxU ↦ ?_⟩, himp⟩
  have hnorm := (lambertODE_normalForm_iff ((mem_lambertODEDomain _).mp hxU)
    (lambertSol C x) (deriv (lambertSol C) x)).mp (himp x hx)
  simpa [lambertODEPhi_apply] using hnorm

end LambertWExample

end Papers.arxiv_2312_04489

end
