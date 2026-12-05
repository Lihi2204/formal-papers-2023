module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2305_03579.DarbouxMetric
public import Papers.arxiv_2305_03579.RicciFlatPDE
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Levi-Civita Ricci Tensor and Scalar Curvature for Lychagin-Rubtsov Metrics

Formalizes the Levi-Civita curvature calculations in Section 2.1 of
`main.tex` (`arXiv:2305.03579`) under standard Lean axioms: the
open-domain pseudo-Riemannian Lychagin-Rubtsov metric $g_\alpha$ on open subsets
$U \subseteq T^* \mathbb{R}^2$, its signature $(2, 2)$ and agreement with global restrictions, the
explicit Levi-Civita Ricci tensor components and equivalence with the ten-component Ricci-flat PDE
system for $A = B = C = 0$, the Ricci scalar curvature formula, and a genuine global-metric
counterexample to the sign in the source formula.

## Main declarations

- `Papers.arxiv_2305_03579.darbouxOpenBasis`,
  `Papers.arxiv_2305_03579.lychaginRubtsovOpenBilin`,
  `Papers.arxiv_2305_03579.lychaginRubtsovOpenMetric`,
  `Papers.arxiv_2305_03579.lychaginRubtsovOpenMetric_restrict_eq`,
  `Papers.arxiv_2305_03579.signature_lychaginRubtsovOpenMetric`: open-domain Lychagin-Rubtsov
  metric on $U \subseteq T^* \mathbb{R}^2$, agreement with restricted global metrics, and
  signature $(2, 2)$.
- `Papers.arxiv_2305_03579.openCoordExt`,
  `Papers.arxiv_2305_03579.ricciTensor_lychaginRubtsovOpenMetric_zeroABC`,
  `Papers.arxiv_2305_03579.ricciTensor_lychaginRubtsovMetric_zeroABC`,
  `Papers.arxiv_2305_03579.ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem`,
  `Papers.arxiv_2305_03579.ricciTensor_lychaginRubtsovMetric_zero_iff_ricciFlatPDESystem`:
  explicit coordinate Levi-Civita Ricci tensor components and equivalence with
  `RicciFlatPDESystem` for $A = B = C = 0$.
- `Papers.arxiv_2305_03579.scalarCurvature_lychaginRubtsovOpenMetric_zeroABC`,
  `Papers.arxiv_2305_03579.scalarCurvature_lychaginRubtsovMetric_zeroABC`: Lemma 2.2 giving the
  exact Levi-Civita scalar curvature of $g_\alpha$ for $A = B = C = 0$.
- `Papers.arxiv_2305_03579.erratum1_scalarCurvature_sign_counterexample`: genuine global-metric
  counterexample `D(x, y, p, q) = exp(x + p)` on $T^* \mathbb{R}^2$ exhibiting actual scalar
  curvature $-3$ versus $+3$ from the source formula.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 2:
    `lychaginRubtsovOpenMetric`, `signature_lychaginRubtsovOpenMetric`.
  - Section 2.1:
    `scalarCurvature_lychaginRubtsovOpenMetric_zeroABC`,
    `scalarCurvature_lychaginRubtsovMetric_zeroABC`.
  - Section 2.1:
    `ricciTensor_lychaginRubtsovOpenMetric_zeroABC`,
    `ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem`.

## Formalization Notes

In Section 2.1 (`\label{lemma: Ricci scalar for A,B,C = 0}`, eq.
`\eqref{eq: Ricci scalar for  A,B,C = 0}`), the source writes
$R = \frac{3}{D^3}(-D_q D_y + 2 D D_{yq} - D_p D_x + 2 D D_{xp})$, which has the opposite overall
sign to the Levi-Civita scalar curvature $R = \mathrm{tr}_g(\mathrm{Ric})$ under the paper's
stated sign conventions `Ric_{jk} = \sum_i R^i{}_{ijk}` and
`R(X,Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X,Y]} Z`:
the actual scalar curvature is $-R_{\mathrm{src}} = \frac{3}{D^3}(D_q D_y - 2 D D_{yq} + D_p D_x -
2 D D_{xp})$, matching the paper's own Corollary 2.3.1 expression
$-24(c_2 c_4 + c_3 c_5 - c_1 c_6)$. Verified on the global nowhere-zero metric
$D(x, y, p, q) = \exp(x + p)$ (`erratum1_scalarCurvature_sign_counterexample`,
giving $-3 \neq 3$).
-/

public section

open Bundle FiberBundle Filter Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 1. Bundle Instances and Coordinate-Jet Bridge for `A = B = C = 0` -/

/-- Hausdorff topology on `CotangentE2` induced by the global Darboux coordinate map. -/
scoped instance instT2SpaceCotangentE2 : T2Space CotangentE2 :=
  T2Space.of_injective_continuous (Function.LeftInverse.injective cotangentFromFin4_toFin4)
    contMDiff_cotangentToFin4.continuous

/-- Finite dimensionality of the dual base space `E2 →L[ℝ] ℝ`. -/
scoped instance instFiniteDimensionalDualE2 : FiniteDimensional ℝ (E2 →L[ℝ] ℝ) :=
  (LinearMap.toContinuousLinearMap : (E2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E2 →L[ℝ] ℝ).finiteDimensional

/-- Total-space topology on the cotangent-modelled tangent endomorphism bundle. -/
scoped instance instTopTangentEndCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    TopologicalSpace (TotalSpace ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)))
      fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x) :=
  ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))

/-- Fiber-bundle structure on the cotangent-modelled tangent endomorphism bundle. -/
scoped instance instFiberBundleTangentEndCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    FiberBundle ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)))
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x) :=
  ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))

/-- Vector-bundle structure on the cotangent-modelled tangent endomorphism bundle. -/
scoped instance instVectorBundleTangentEndCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 1 M'] :
    VectorBundle ℝ ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)))
      (fun x : M' ↦ TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x →L[ℝ]
        TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x) :=
  ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))
    (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)))

/-- Smoothness of the Levi-Civita connection of any smooth nondegenerate metric on a manifold
modelled on `CotangentE2`. -/
scoped instance instContMDiffLeviCivitaCotangent {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M']
    [IsManifold (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := M')) :
    CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Darboux tangent basis `(∂_x, ∂_y, ∂_p, ∂_q)` transported to `z : U` via
`tangentSpaceOpenEquiv`. -/
def darbouxOpenBasis (U : Opens CotangentE2) (z : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :=
  (darbouxBasis z.1).map
    (TauCeti.Manifold.tangentSpaceOpenEquiv
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z).symm.toLinearEquiv

theorem darbouxOpenBasis_def (U : Opens CotangentE2) (z : U) :
    darbouxOpenBasis U z = (darbouxBasis z.1).map
      (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z).symm.toLinearEquiv := by rfl

theorem darbouxOpenBasis_apply (U : Opens CotangentE2) (z : U) (i : Fin 4) :
    darbouxOpenBasis U z i =
      (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z).symm (darbouxBasis z.1 i) := by
  rw [darbouxOpenBasis_def, Module.Basis.map_apply]; rfl

private def partnerIdx : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private theorem partnerIdx_involutive (i : Fin 4) : partnerIdx (partnerIdx i) = i := by
  fin_cases i <;> rfl
private def lrBaseMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = partnerIdx i then 1 else 0
private theorem lrBaseMatrix_apply (i j : Fin 4) :
    lrBaseMatrix i j = if j = partnerIdx i then 1 else 0 := rfl

private theorem inv_smul_lrBaseMatrix {val : ℝ} (hval : val ≠ 0) :
    (val • lrBaseMatrix)⁻¹ = val⁻¹ • lrBaseMatrix := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : lrBaseMatrix * lrBaseMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, lrBaseMatrix_apply, partnerIdx]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hval, one_smul, hmul]

private theorem christoffelOfJet_lrBase {val : ℝ} (hval : val ≠ 0) (d1 : Fin 4 → ℝ)
    (i j k : Fin 4) : TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix)
      (fun a b c ↦ d1 a * lrBaseMatrix b c) i j k = ((if j = k then d1 i else 0) +
      (if i = k then d1 j else 0) - (if j = partnerIdx i then d1 (partnerIdx k) else 0)) /
      (2 * val) := by
  rw [TauCeti.Manifold.christoffelOfJet_def, inv_smul_lrBaseMatrix hval]
  have hsum : (∑ l : Fin 4, (val⁻¹ • lrBaseMatrix) k l *
      (d1 i * lrBaseMatrix j l + d1 j * lrBaseMatrix i l - d1 l * lrBaseMatrix i j)) =
      val⁻¹ * (d1 i * lrBaseMatrix j (partnerIdx k) + d1 j * lrBaseMatrix i (partnerIdx k) -
        d1 (partnerIdx k) * lrBaseMatrix i j) := by
    rw [Finset.sum_eq_single (partnerIdx k)]
    · simp [lrBaseMatrix_apply]
    · intro l _ hl; simp [lrBaseMatrix_apply, hl]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hjk : lrBaseMatrix j (partnerIdx k) = if j = k then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> rfl
  have hik : lrBaseMatrix i (partnerIdx k) = if i = k then 1 else 0 := by
    fin_cases i <;> fin_cases k <;> rfl
  rw [hsum, hjk, hik, lrBaseMatrix_apply]; field_simp [hval]; split_ifs <;> ring

private theorem christoffelDerivOfJet_lrBase {val : ℝ} (hval : val ≠ 0) (d1 : Fin 4 → ℝ)
    (d2 : Fin 4 → Fin 4 → ℝ) (m i j k : Fin 4) :
    TauCeti.Manifold.christoffelDerivOfJet (val • lrBaseMatrix)
        (fun a b c ↦ d1 a * lrBaseMatrix b c) (fun a b c d ↦ d2 a b * lrBaseMatrix c d) m i j k =
      (val * ((if j = k then d2 m i else 0) + (if i = k then d2 m j else 0) -
          (if j = partnerIdx i then d2 m (partnerIdx k) else 0)) - d1 m *
        ((if j = k then d1 i else 0) + (if i = k then d1 j else 0) -
          (if j = partnerIdx i then d1 (partnerIdx k) else 0))) / (2 * val ^ 2) := by
  rw [TauCeti.Manifold.christoffelDerivOfJet_def, inv_smul_lrBaseMatrix hval]
  let G₁ := fun a b c ↦ d1 a * lrBaseMatrix b c
  have houter : ∑ l : Fin 4, (val⁻¹ • lrBaseMatrix) k l *
      (2⁻¹ * (d2 m i * lrBaseMatrix j l + d2 m j * lrBaseMatrix i l -
          d2 m l * lrBaseMatrix i j) -
        ∑ q : Fin 4, G₁ m q l * TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix) G₁ i j q) =
      val⁻¹ * (2⁻¹ * (d2 m i * lrBaseMatrix j (partnerIdx k) +
          d2 m j * lrBaseMatrix i (partnerIdx k) - d2 m (partnerIdx k) * lrBaseMatrix i j) -
        ∑ q : Fin 4, G₁ m q (partnerIdx k) *
          TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix) G₁ i j q) := by
    rw [Finset.sum_eq_single (partnerIdx k)]
    · simp [lrBaseMatrix_apply]
    · intro l _ hl; simp [lrBaseMatrix_apply, hl]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hinner : ∑ q : Fin 4, G₁ m q (partnerIdx k) *
      TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix) G₁ i j q =
      d1 m * TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix) G₁ i j k := by
    rw [Finset.sum_eq_single k]
    · have hkk : lrBaseMatrix k (partnerIdx k) = 1 := by fin_cases k <;> rfl
      simp [G₁, hkk]
    · intro q _ hq
      have hqk : lrBaseMatrix q (partnerIdx k) = 0 := by
        rw [lrBaseMatrix_apply, ite_eq_right_iff]
        exact fun hEq ↦ False.elim (hq ((Function.Involutive.injective partnerIdx_involutive)
          hEq.symm))
      simp [G₁, hqk]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hjk : lrBaseMatrix j (partnerIdx k) = if j = k then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> rfl
  have hik : lrBaseMatrix i (partnerIdx k) = if i = k then 1 else 0 := by
    fin_cases i <;> fin_cases k <;> rfl
  rw [houter, hinner, christoffelOfJet_lrBase hval, hjk, hik, lrBaseMatrix_apply]
  field_simp [hval]; split_ifs <;> ring

private theorem ricciOfJet_lrBase {val : ℝ} (hval : val ≠ 0) (d1 : Fin 4 → ℝ)
    (d2 : Fin 4 → Fin 4 → ℝ) (hd2 : ∀ a b, d2 a b = d2 b a) (j k : Fin 4) :
    (∑ i : Fin 4, TauCeti.Manifold.riemannOfJet (val • lrBaseMatrix)
        (fun a b c ↦ d1 a * lrBaseMatrix b c) (fun a b c d ↦ d2 a b * lrBaseMatrix c d) i j k i) =
      (3 * d1 j * d1 k - 2 * val * d2 k j -
        lrBaseMatrix j k * (2 * val * (d2 2 0 + d2 3 1))) / (2 * val ^ 2) := by
  have hderiv : (∑ i : Fin 4, (TauCeti.Manifold.christoffelDerivOfJet (val • lrBaseMatrix)
        (fun a b c ↦ d1 a * lrBaseMatrix b c) (fun a b c d ↦ d2 a b * lrBaseMatrix c d) i j k i -
      TauCeti.Manifold.christoffelDerivOfJet (val • lrBaseMatrix)
        (fun a b c ↦ d1 a * lrBaseMatrix b c) (fun a b c d ↦ d2 a b * lrBaseMatrix c d)
        j i k i)) =
      (2 * d1 j * d1 k - 2 * val * d2 k j - lrBaseMatrix j k *
        (2 * val * (d2 2 0 + d2 3 1) - 2 * (d1 0 * d1 2 + d1 1 * d1 3))) / (2 * val ^ 2) := by
    simp_rw [christoffelDerivOfJet_lrBase hval, ← sub_div, ← Finset.sum_div]; congr 1
    have h10 := hd2 0 1; have h20 := hd2 0 2; have h30 := hd2 0 3
    have h21 := hd2 1 2; have h31 := hd2 1 3; have h32 := hd2 2 3
    fin_cases j <;> fin_cases k <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lrBaseMatrix_apply] <;>
      simp only [Fin.sum_univ_four, Fin.isValue, partnerIdx, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq,
        h10, h20, h30, h21, h31, h32] <;> ring
  have hquad : (∑ i : Fin 4, ∑ m : Fin 4,
      (TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix)
          (fun a b c ↦ d1 a * lrBaseMatrix b c) j k m *
        TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix)
          (fun a b c ↦ d1 a * lrBaseMatrix b c) i m i -
      TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix)
          (fun a b c ↦ d1 a * lrBaseMatrix b c) i k m *
        TauCeti.Manifold.christoffelOfJet (val • lrBaseMatrix)
          (fun a b c ↦ d1 a * lrBaseMatrix b c) j m i)) =
      (d1 j * d1 k - lrBaseMatrix j k * (2 * (d1 0 * d1 2 + d1 1 * d1 3))) / (2 * val ^ 2) := by
    have hmd (a b : ℝ) : (a / (2 * val)) * (b / (2 * val)) = (a * b) / (2 * (2 * val ^ 2)) := by
      ring
    simp_rw [christoffelOfJet_lrBase hval, hmd, ← sub_div, ← Finset.sum_div]
    rw [div_mul_eq_div_div, div_left_inj₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hval))]
    fin_cases j <;> fin_cases k <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lrBaseMatrix_apply] <;>
      simp only [Fin.sum_univ_four, Fin.isValue, partnerIdx, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq] <;> ring
  simp_rw [TauCeti.Manifold.riemannOfJet_def, Finset.sum_add_distrib, hderiv, hquad, ← add_div]
  congr 1; ring

private theorem scalarCurvatureOfJet_lrBase {val : ℝ} (hval : val ≠ 0) (d1 : Fin 4 → ℝ)
    (d2 : Fin 4 → Fin 4 → ℝ) (hd2 : ∀ a b, d2 a b = d2 b a) :
    TauCeti.Manifold.scalarCurvatureOfJet (val • lrBaseMatrix)
        (fun a b c ↦ d1 a * lrBaseMatrix b c) (fun a b c d ↦ d2 a b * lrBaseMatrix c d) =
      (3 / val ^ 3) * (d1 3 * d1 1 - 2 * val * d2 3 1 + d1 2 * d1 0 - 2 * val * d2 2 0) := by
  rw [TauCeti.Manifold.scalarCurvatureOfJet_def, inv_smul_lrBaseMatrix hval]
  simp_rw [ricciOfJet_lrBase hval d1 d2 hd2]
  have h13 := hd2 1 3; have h02 := hd2 0 2
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.smul_apply, smul_eq_mul, lrBaseMatrix_apply,
    partnerIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq,
    ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, h13, h02]
  field_simp [hval]; ring

private theorem extChartAt_cotangentE2_symm_eq (z₀ : CotangentE2) (w : E2 × (E2 →L[ℝ] ℝ)) :
    (extChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z₀).symm w =
      cotangentFromFin4 (darbouxModelEquiv w) := by
  rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]
  refine TauCeti.CotangentBundle.ext (PiLp.ext fun i ↦ ?_) fun v ↦ ?_
  · fin_cases i <;> simp
  · rw [cotangentFromFin4_snd, darbouxModelEquiv_apply]
    simp only [TangentBundle.continuousLinearMapAt_model_space]
    let u : E2 := v
    change w.2 u = w.2 (e2Basis 0) * coordXBase u + w.2 (e2Basis 1) * coordYBase u
    rw [clm_e2_apply w.2 u, coordXBase_apply, coordYBase_apply]; ring

private theorem darbouxModelEquiv_extChartAt_self (U : Opens CotangentE2) (z : U) :
    darbouxModelEquiv (extChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z z) =
      cotangentToFin4 z.1 := by
  let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hz_src : z ∈ (extChartAt I_cot z).source := mem_extChartAt_source z
  have hcoe := TopologicalSpace.Opens.coe_extChartAt_symm_apply U z
    ((extChartAt I_cot z).map_source hz_src)
  rw [(extChartAt I_cot z).left_inv hz_src, extChartAt_cotangentE2_symm_eq] at hcoe
  rw [hcoe, cotangentToFin4_fromFin4]

private theorem eventually_trivializationAt_symm_darbouxModelBasis (U : Opens CotangentE2)
    (z : U) : ∀ᶠ y in 𝓝 z, ∀ i : Fin 4,
      (trivializationAt (E2 × (E2 →L[ℝ] ℝ))
        (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) : U → Type _) z).symm y
        (darbouxModelBasis i) = darbouxOpenBasis U y i := by
  let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  set e := trivializationAt (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace I_cot : U → Type _) z
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ z),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I_cot) z] with y hyU hsymm i
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_cot) y).injective
  rw [darbouxOpenBasis_apply, ContinuousLinearEquiv.apply_symm_apply, ← e.symmL_apply (R := ℝ) hyU,
    hsymm, Trivialization.symmL_apply _ (mem_baseSet_trivializationAt_cotangentE2 z.1 y.1),
    trivializationAt_cotangentE2_symm]
  fin_cases i <;> simp <;> rfl

private theorem eventuallyEq_chartMetric_abstract
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    {ι : Type*} (b : Module.Basis ι ℝ E') (frame : ∀ y : M', ι → TangentSpace I' y) (z : M')
    (hint : extChartAt I' z z ∈ interior (Set.range I'))
    (hframe : ∀ᶠ y in 𝓝 z, ∀ a : ι,
      (trivializationAt E' (TangentSpace I') z).symm y (b a) = frame y a)
    (f : M' → ι → ι → ℝ)
    (hf : ∀ y : M', ∀ i j : ι, g y (frame y i) (frame y j) = f y i j) (i j : ι) :
    (fun w ↦ g.chartMetric z w (b i) (b j)) =ᶠ[𝓝 (extChartAt I' z z)]
      fun w ↦ f ((extChartAt I' z).symm w) i j := by
  have hz_src : z ∈ (extChartAt I' z).source := mem_extChartAt_source z
  have htarget : (extChartAt I' z).target ∈ 𝓝 (extChartAt I' z z) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hz_src
  have hcont := continuousAt_extChartAt_symm'' (I := I') (x := z)
    ((extChartAt I' z).map_source hz_src)
  have hpull : ∀ᶠ w in 𝓝 (extChartAt I' z z), ∀ a : ι,
      (trivializationAt E' (TangentSpace I') z).symm ((extChartAt I' z).symm w) (b a) =
        frame ((extChartAt I' z).symm w) a := by
    have ht := hcont.tendsto; rw [(extChartAt I' z).left_inv hz_src] at ht
    exact ht.eventually hframe
  filter_upwards [htarget, hpull] with w hw hBw
  rw [g.chartMetric_apply hw, hBw i, hBw j, hf]

private theorem eventuallyEq_chartMetric_of_darbouxOpenBasis {U : Opens CotangentE2}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U)) {dF : (Fin 4 → ℝ) → ℝ}
    (hg : ∀ y : U, ∀ i j : Fin 4,
      g y (darbouxOpenBasis U y i) (darbouxOpenBasis U y j) =
        dF (cotangentToFin4 y.1) * lrBaseMatrix i j) (z : U) (i j : Fin 4) :
    (fun w ↦ g.chartMetric z w (darbouxModelBasis i) (darbouxModelBasis j)) =ᶠ[
      𝓝 (extChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z z)]
      fun w ↦ dF (darbouxModelEquiv w) * lrBaseMatrix i j := by
  let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hint : extChartAt I_cot z z ∈ interior (Set.range I_cot) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have habs := eventuallyEq_chartMetric_abstract g darbouxModelBasis
    (fun y a ↦ darbouxOpenBasis U y a) z hint
    (eventually_trivializationAt_symm_darbouxModelBasis U z)
    (fun y i j ↦ dF (cotangentToFin4 y.1) * lrBaseMatrix i j) hg i j
  have htarget : (extChartAt I_cot z).target ∈ 𝓝 (extChartAt I_cot z z) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' (mem_extChartAt_source z)
  filter_upwards [habs, htarget] with w hw hwt
  have hcoe := TopologicalSpace.Opens.coe_extChartAt_symm_apply U z hwt
  rw [extChartAt_cotangentE2_symm_eq] at hcoe
  rw [hw, hcoe, cotangentToFin4_fromFin4]

/-- Openness of the coordinate image `cotangentToFin4 '' U` for `U : Opens CotangentE2`. -/
theorem isOpen_image_cotangentToFin4 (U : Opens CotangentE2) :
    IsOpen (cotangentToFin4 '' (U : Set CotangentE2)) := by
  have heq : cotangentToFin4 '' (U : Set CotangentE2) =
      cotangentFromFin4 ⁻¹' (U : Set CotangentE2) := by
    ext c
    refine ⟨fun ⟨z, hz, hzc⟩ ↦ ?_, fun hc ↦ ⟨cotangentFromFin4 c, hc, cotangentToFin4_fromFin4 c⟩⟩
    rw [Set.mem_preimage, ← hzc, cotangentFromFin4_toFin4]; exact hz
  rw [heq]; exact U.isOpen.preimage contMDiff_cotangentFromFin4.continuous

private theorem hasDerivAt_update_fin4 (u : Fin 4 → ℝ) (k : Fin 4) :
    HasDerivAt (Function.update u k) (Pi.single k 1) (u k) := by
  rw [hasDerivAt_pi]; intro l; by_cases hl : l = k
  · subst hl; simpa using hasDerivAt_id' (u l)
  · simpa [Function.update_of_ne hl, Pi.single_eq_of_ne hl] using hasDerivAt_const (u k) (u l)

private theorem coordDeriv_eq_fderiv_single {f : (Fin 4 → ℝ) → ℝ} {u : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f u) (k : Fin 4) :
    coordDeriv k f u = fderiv ℝ f u (Pi.single k 1) := by
  rw [coordDeriv_def]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (u k) (hasDerivAt_update_fin4 u k) (by simp)).deriv

private theorem fderiv_comp_darbouxModelEquiv_mul {f : (Fin 4 → ℝ) → ℝ}
    {w : E2 × (E2 →L[ℝ] ℝ)} (hf : DifferentiableAt ℝ f (darbouxModelEquiv w))
    (a : ℝ) (k : Fin 4) :
    fderiv ℝ (fun w' ↦ f (darbouxModelEquiv w') * a) w (darbouxModelBasis k) =
      coordDeriv k f (darbouxModelEquiv w) * a := by
  have hcomp := hf.hasFDerivAt.comp w darbouxModelEquiv.toContinuousLinearMap.hasFDerivAt
  have hmul : HasFDerivAt (fun w' ↦ f (darbouxModelEquiv w') * a) (a • ((fderiv ℝ f
      (darbouxModelEquiv w)).comp darbouxModelEquiv.toContinuousLinearMap)) w := by
    simpa [mul_comm] using hcomp.mul_const a
  have hbasis : darbouxModelEquiv (darbouxModelBasis k) = Pi.single k 1 := by
    ext i; rw [← darbouxModelBasis_repr, Module.Basis.repr_self, Finsupp.single_apply,
      Pi.single_apply]; simp [eq_comm]
  rw [hmul.fderiv]; simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul, hbasis, ← coordDeriv_eq_fderiv_single hf k]; ring

private theorem coordDeriv_comm_of_contDiffOn {f : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f V) {c : Fin 4 → ℝ} (hc : c ∈ V) (i j : Fin 4) :
    coordDeriv j (coordDeriv i f) c = coordDeriv i (coordDeriv j f) c := by
  have heq_snd (a b : Fin 4) : coordDeriv b (coordDeriv a f) c =
      fderiv ℝ (fderiv ℝ f) c (Pi.single b 1) (Pi.single a 1) := by
    have hmem : ∀ᶠ t in 𝓝 (c b), Function.update c b t ∈ V :=
      (hasDerivAt_update_fin4 c b).continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hc)
    have h1 : deriv (fun t ↦ coordDeriv a f (Function.update c b t)) (c b) =
        deriv (fun t ↦ fderiv ℝ f (Function.update c b t) (Pi.single a 1)) (c b) :=
      Filter.EventuallyEq.deriv_eq (hmem.mono fun t ht ↦ coordDeriv_eq_fderiv_single
        (((hf _ ht).contDiffAt (hV.mem_nhds ht)).differentiableAt two_ne_zero) a)
    rw [coordDeriv_def, h1]
    have hdf' : DifferentiableAt ℝ (fderiv ℝ f) c := (((hf.fderiv_of_isOpen hV le_rfl) c
      hc).contDiffAt (hV.mem_nhds hc)).differentiableAt one_ne_zero
    let ev : ((Fin 4 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)
    exact ((ev.hasFDerivAt.comp c hdf'.hasFDerivAt).comp_hasDerivAt_of_eq (c b)
      (hasDerivAt_update_fin4 c b) (by simp)).deriv
  rw [heq_snd i j, heq_snd j i]
  exact (((hf c hc).contDiffAt (hV.mem_nhds hc)).isSymmSndFDerivAt (by simp))
    (Pi.single j 1) (Pi.single i 1)

private theorem chartMetric_jets_of_darbouxOpenBasis {U : Opens CotangentE2}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U)) {dF : (Fin 4 → ℝ) → ℝ}
    (hdF : ContDiffOn ℝ 2 dF (cotangentToFin4 '' (U : Set CotangentE2)))
    (hg : ∀ y : U, ∀ i j : Fin 4, g y (darbouxOpenBasis U y i) (darbouxOpenBasis U y j) =
      dF (cotangentToFin4 y.1) * lrBaseMatrix i j) (z : U) :
    let w₀ := extChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z z
    let c := cotangentToFin4 z.1
    LinearMap.toMatrix₂ darbouxModelBasis darbouxModelBasis (g.chartMetric z w₀).toBilinForm =
        dF c • lrBaseMatrix ∧
      (fun a b d ↦ fderiv ℝ (fun w' ↦ g.chartMetric z w' (darbouxModelBasis b)
        (darbouxModelBasis d)) w₀ (darbouxModelBasis a)) =
        (fun a b d ↦ coordDeriv a dF c * lrBaseMatrix b d) ∧
      (fun m a b d ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ g.chartMetric z w'
        (darbouxModelBasis b) (darbouxModelBasis d)) w (darbouxModelBasis a)) w₀
        (darbouxModelBasis m)) =
        (fun m a b d ↦ coordDeriv m (coordDeriv a dF) c * lrBaseMatrix b d) := by
  intro w₀ c; have hw₀_eq : darbouxModelEquiv w₀ = c := darbouxModelEquiv_extChartAt_self U z
  have hV_open := isOpen_image_cotangentToFin4 U
  have hc_mem : c ∈ cotangentToFin4 '' (U : Set CotangentE2) := ⟨z.1, z.2, rfl⟩
  have h1jet_ev (a b d : Fin 4) : (fun w ↦ fderiv ℝ (fun w' ↦ g.chartMetric z w'
        (darbouxModelBasis b) (darbouxModelBasis d)) w (darbouxModelBasis a)) =ᶠ[𝓝 w₀]
      fun w ↦ coordDeriv a dF (darbouxModelEquiv w) * lrBaseMatrix b d := by
    have hpre : darbouxModelEquiv ⁻¹' (cotangentToFin4 '' (U : Set CotangentE2)) ∈ 𝓝 w₀ :=
      darbouxModelEquiv.continuous.continuousAt.preimage_mem_nhds
        (by simpa [hw₀_eq] using hV_open.mem_nhds hc_mem)
    filter_upwards [(eventuallyEq_chartMetric_of_darbouxOpenBasis g hg z b d).eventuallyEq_nhds,
      hpre] with w hw hw_mem
    have hdiff_w := ((hdF _ hw_mem).contDiffAt (hV_open.mem_nhds hw_mem)).differentiableAt
      two_ne_zero
    rw [hw.fderiv_eq, fderiv_comp_darbouxModelEquiv_mul hdiff_w]
  refine ⟨?_, ?_, ?_⟩
  · ext a b; simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hev := (eventuallyEq_chartMetric_of_darbouxOpenBasis g hg z a b).self_of_nhds
    dsimp only at hev; rwa [hw₀_eq] at hev
  · ext a b d; have hev := (h1jet_ev a b d).self_of_nhds; dsimp only at hev; rwa [hw₀_eq] at hev
  · ext m a b d
    have hcd1 : ContDiffOn ℝ 1 (coordDeriv a dF) (cotangentToFin4 '' (U : Set CotangentE2)) :=
      ((hdF.fderiv_of_isOpen hV_open le_rfl).clm_apply
        (contDiffOn_const (c := Pi.single a 1))).congr fun u hu ↦ coordDeriv_eq_fderiv_single
        (((hdF u hu).contDiffAt (hV_open.mem_nhds hu)).differentiableAt two_ne_zero) a
    have hdiff_c : DifferentiableAt ℝ (coordDeriv a dF) (darbouxModelEquiv w₀) := by
      rw [hw₀_eq]
      exact ((hcd1 c hc_mem).contDiffAt (hV_open.mem_nhds hc_mem)).differentiableAt one_ne_zero
    rw [(h1jet_ev a b d).fderiv_eq, fderiv_comp_darbouxModelEquiv_mul hdiff_c, hw₀_eq]

private theorem ricciTensor_eq_sum_riemannOfJet_abstract
    {E' H' M' ι : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    [CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E') {x₀ y : M'}
    (hy : y ∈ (extChartAt I' x₀).source) (hint : extChartAt I' x₀ y ∈ interior (Set.range I'))
    (hbase : y ∈ (trivializationAt E' (TangentSpace I') x₀).baseSet) (j k : ι) :
    let B := (trivializationAt E' (TangentSpace I') x₀).basisAt b hbase
    g.leviCivitaConnection.ricciTensor y (B j) (B k) =
      ∑ i : ι, TauCeti.Manifold.riemannOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I' x₀ y)).toBilinForm)
        (fun a c d ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b c) (b d)) (extChartAt I' x₀ y) (b a))
        (fun m a c d ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (b c) (b d)) z
          (b a)) (extChartAt I' x₀ y) (b m)) i j k i := by
  intro B; set e := trivializationAt E' (TangentSpace I') x₀
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have : IsManifold I' (1 + 1) M' := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  have : CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection (1 : ℕ∞) :=
    hlc.contMDiffCovariantDerivative (by simp)
  have : ContMDiffCovariantDerivativeOn E' 1 g.leviCivitaConnection.toFun e.baseSet :=
    g.leviCivitaConnection.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [g.leviCivitaConnection.ricciTensor_eq_sum y B]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [hB i, hB j, hB k, g.leviCivitaConnection.curvatureTensor_apply_of_contMDiffOn y
    e.open_baseSet hbase (hf i) (hf j) (hf k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I') b hbase]
  exact hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint i j k i

private theorem scalarCurvature_eq_scalarCurvatureOfJet_abstract
    {E' H' M' ι : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I') (M := M'))
    [CovariantDerivative.ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E') {x₀ y : M'}
    (hy : y ∈ (extChartAt I' x₀).source) (hint : extChartAt I' x₀ y ∈ interior (Set.range I')) :
    g.scalarCurvature g.leviCivitaConnection y =
      TauCeti.Manifold.scalarCurvatureOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I' x₀ y)).toBilinForm)
        (fun a c d ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b c) (b d)) (extChartAt I' x₀ y) (b a))
        (fun m a c d ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (b c) (b d)) z
          (b a)) (extChartAt I' x₀ y) (b m)) := by
  set e := trivializationAt E' (TangentSpace I') x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  set B := e.basisAt b hbase
  have hB (i : ι) : B i = e.localFrame b i y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  have hmat : LinearMap.toMatrix₂ B B (g y).toBilinForm =
      LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I' x₀ y)).toBilinForm := by
    ext i j; simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      g.chartMetric_extChartAt_apply_basis b hy, hB, e]
  let G := (g y).toBilinForm; let hnd := g.nondegenerate y
  let R := g.leviCivitaConnection.ricciTensor y
  rw [g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis G hnd R B,
    TauCeti.Manifold.scalarCurvatureOfJet_def, ← hmat]
  have hrepr (k j : ι) : B.repr (G.dualBasis hnd B k) j = (LinearMap.toMatrix₂ B B G)⁻¹ j k := by
    rw [hnd.repr_eq_sum_inv_toMatrix₂_mul_apply B (G.dualBasis hnd B k) j, Finset.sum_eq_single k]
    · have hk1 : G (B k) (G.dualBasis hnd B k) = 1 := by
        rw [(g.symm y).eq (B k), LinearMap.BilinForm.apply_dualBasis_left]; simp
      change ((LinearMap.toMatrix₂ B B G)⁻¹ j k) * G (B k) (G.dualBasis hnd B k) = _
      rw [hk1, mul_one]
    · intro l _ hl
      have hl0 : G (B l) (G.dualBasis hnd B k) = 0 := by
        rw [(g.symm y).eq (B l), LinearMap.BilinForm.apply_dualBasis_left]; simp [hl]
      change ((LinearMap.toMatrix₂ B B G)⁻¹ j l) * G (B l) (G.dualBasis hnd B k) = 0
      rw [hl0, mul_zero]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ k))
  have hstep : ∑ k : ι, R (G.dualBasis hnd B k) (B k) =
      ∑ j : ι, ∑ k : ι, (LinearMap.toMatrix₂ B B G)⁻¹ j k * R (B j) (B k) := by
    have hexp (k : ι) : R (G.dualBasis hnd B k) (B k) =
        ∑ j : ι, (LinearMap.toMatrix₂ B B G)⁻¹ j k * R (B j) (B k) := by
      conv_lhs => rw [← B.sum_repr (G.dualBasis hnd B k)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hrepr]
    simp_rw [hexp]; exact Finset.sum_comm
  rw [hstep]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hr := ricciTensor_eq_sum_riemannOfJet_abstract g b hy hint hbase j k
  change (LinearMap.toMatrix₂ B B G)⁻¹ j k * R (B j) (B k) = _; rw [hr, hmat]

private theorem ricciTensor_eq_of_darbouxOpenBasis {U : Opens CotangentE2}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U)) {dF : (Fin 4 → ℝ) → ℝ}
    (hdF : ContDiffOn ℝ 2 dF (cotangentToFin4 '' (U : Set CotangentE2)))
    (hdF_ne : ∀ y : U, dF (cotangentToFin4 y.1) ≠ 0) (hg : ∀ y : U, ∀ i j : Fin 4,
      g y (darbouxOpenBasis U y i) (darbouxOpenBasis U y j) =
        dF (cotangentToFin4 y.1) * lrBaseMatrix i j) (z : U) (j k : Fin 4) :
    let c := cotangentToFin4 z.1
    g.leviCivitaConnection.ricciTensor z (darbouxOpenBasis U z j) (darbouxOpenBasis U z k) =
      (3 * coordDeriv j dF c * coordDeriv k dF c -
        2 * dF c * coordDeriv k (coordDeriv j dF) c - lrBaseMatrix j k *
          (2 * dF c * (coordDeriv 2 (coordDeriv 0 dF) c + coordDeriv 3 (coordDeriv 1 dF) c))) /
        (2 * (dF c) ^ 2) := by
  intro c; let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hz_src : z ∈ (extChartAt I_cot z).source := mem_extChartAt_source z
  have hbase : z ∈ (trivializationAt (E2 × (E2 →L[ℝ] ℝ))
      (TangentSpace I_cot : U → Type _) z).baseSet := mem_baseSet_trivializationAt _ _ z
  have hint : extChartAt I_cot z z ∈ interior (Set.range I_cot) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have hB_eq (a : Fin 4) :
      (trivializationAt (E2 × (E2 →L[ℝ] ℝ)) (TangentSpace I_cot : U → Type _) z).basisAt
        darbouxModelBasis hbase a = darbouxOpenBasis U z a := by
    rw [TauCeti.Manifold.basisAt_apply darbouxModelBasis hbase a,
      Trivialization.symmL_apply _ hbase]
    exact (eventually_trivializationAt_symm_darbouxModelBasis U z).self_of_nhds a
  obtain ⟨h0, h1, h2⟩ := chartMetric_jets_of_darbouxOpenBasis g hdF hg z
  rw [← hB_eq j, ← hB_eq k,
    ricciTensor_eq_sum_riemannOfJet_abstract g darbouxModelBasis hz_src hint hbase j k,
    h0, h1, h2]
  exact ricciOfJet_lrBase (hdF_ne z) (fun a ↦ coordDeriv a dF c)
    (fun m a ↦ coordDeriv m (coordDeriv a dF) c)
    (fun a b ↦ coordDeriv_comm_of_contDiffOn (isOpen_image_cotangentToFin4 U) hdF
      ⟨z.1, z.2, rfl⟩ b a) j k

/-! ### 2. Open-Domain Lychagin-Rubtsov Metric on `U : Opens CotangentE2` -/

private local instance : NormedAddCommGroup ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance :
    NormedAddCommGroup ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance :
    NormedSpace ℝ ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def darbouxModelProjCLM (i : Fin 4) : (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp darbouxModelEquiv.toContinuousLinearMap

private def lrModelMatrix (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2 * c, -2 * b, d, 0], ![-2 * b, 2 * a, 0, d], ![d, 0, 0, 0], ![0, d, 0, 0]]

private def lrModelBilin (a b c d : ℝ) :
    (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (lrModelMatrix a b c d i j) • ((darbouxModelProjCLM i).smulRight (darbouxModelProjCLM j))

private theorem lrModelBilin_apply (a b c d : ℝ) (u v : E2 × (E2 →L[ℝ] ℝ)) :
    lrModelBilin a b c d u v = 2 * c * (u.1.ofLp 0 * v.1.ofLp 0) -
      2 * b * (u.1.ofLp 0 * v.1.ofLp 1 + u.1.ofLp 1 * v.1.ofLp 0) +
      2 * a * (u.1.ofLp 1 * v.1.ofLp 1) + d * (u.1.ofLp 0 * v.2 (e2Basis 0) +
      u.2 (e2Basis 0) * v.1.ofLp 0 + u.1.ofLp 1 * v.2 (e2Basis 1) +
      u.2 (e2Basis 1) * v.1.ofLp 1) := by
  have h1 : ∀ x, darbouxModelProjCLM x u = darbouxModelEquiv u x := fun _ ↦ rfl
  have h2 : ∀ x, darbouxModelProjCLM x v = darbouxModelEquiv v x := fun _ ↦ rfl
  rw [lrModelBilin]
  simp only [Fin.sum_univ_four, Fin.isValue, lrModelMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, h1, h2, darbouxModelEquiv_apply]; ring

private theorem lrModelBilin_basis (a b c d : ℝ) (i j : Fin 4) :
    lrModelBilin a b c d (darbouxModelBasis i) (darbouxModelBasis j) =
      lrModelMatrix a b c d i j := by
  rw [lrModelBilin_apply, lrModelMatrix]; fin_cases i <;> fin_cases j <;> simp

private theorem tangentSpaceOpenEquiv_darbouxOpenBasis {U : Opens CotangentE2} (z : U)
    (i : Fin 4) : (TauCeti.Manifold.tangentSpaceOpenEquiv
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z (darbouxOpenBasis U z i) :
      E2 × (E2 →L[ℝ] ℝ)) = darbouxModelBasis i := by
  rw [darbouxOpenBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i
  · exact darbouxBasis_zero z.1 ▸ darbouxModelBasis_zero ▸ rfl
  · exact darbouxBasis_one z.1 ▸ darbouxModelBasis_one ▸ rfl
  · exact darbouxBasis_two z.1 ▸ darbouxModelBasis_two ▸ rfl
  · exact darbouxBasis_three z.1 ▸ darbouxModelBasis_three ▸ rfl

/-- Coordinate bilinear form field on `U : Opens CotangentE2` determined by smooth functions
`A, B, C, D : C^∞⟮..., U; ℝ⟯`, independent of `E`. -/
def lychaginRubtsovOpenBilin (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z →L[ℝ]
      TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z →L[ℝ] ℝ :=
  let e := (TauCeti.Manifold.tangentSpaceOpenEquiv
    (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (lrModelBilin (A z) (B z) (C z) (D z))

private theorem lychaginRubtsovOpenBilin_lrModelBilin (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) (u v) :
    lychaginRubtsovOpenBilin U A B C D z u v = lrModelBilin (A z) (B z) (C z) (D z)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z u)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z v) :=
  rfl

private theorem lrModelBilin_tangentSpace {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M'] {z : M'}
    (a b c d : ℝ) (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    lrModelBilin a b c d u v = 2 * c * (u.1.ofLp 0 * v.1.ofLp 0) -
      2 * b * (u.1.ofLp 0 * v.1.ofLp 1 + u.1.ofLp 1 * v.1.ofLp 0) +
      2 * a * (u.1.ofLp 1 * v.1.ofLp 1) + d * (u.1.ofLp 0 * v.2 (e2Basis 0) +
      u.2 (e2Basis 0) * v.1.ofLp 0 + u.1.ofLp 1 * v.2 (e2Basis 1) +
      u.2 (e2Basis 1) * v.1.ofLp 1) :=
  lrModelBilin_apply a b c d u v

@[simp, grind =]
theorem lychaginRubtsovOpenBilin_apply (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    lychaginRubtsovOpenBilin U A B C D z u v =
      2 * C z * (u.1.ofLp 0 * v.1.ofLp 0) -
        2 * B z * (u.1.ofLp 0 * v.1.ofLp 1 + u.1.ofLp 1 * v.1.ofLp 0) +
        2 * A z * (u.1.ofLp 1 * v.1.ofLp 1) +
        D z * (u.1.ofLp 0 * v.2 (e2Basis 0) + u.2 (e2Basis 0) * v.1.ofLp 0 +
          u.1.ofLp 1 * v.2 (e2Basis 1) + u.2 (e2Basis 1) * v.1.ofLp 1) := by
  rw [lychaginRubtsovOpenBilin_lrModelBilin, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact lrModelBilin_tangentSpace (A z) (B z) (C z) (D z) u v

theorem lychaginRubtsovOpenBilin_darbouxOpenBasis (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) (i j : Fin 4) :
    lychaginRubtsovOpenBilin U A B C D z (darbouxOpenBasis U z i) (darbouxOpenBasis U z j) =
      (Matrix.of ![
        ![2 * C z, -2 * B z, D z, 0], ![-2 * B z, 2 * A z, 0, D z],
        ![D z, 0, 0, 0], ![0, D z, 0, 0]] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [lychaginRubtsovOpenBilin_lrModelBilin, tangentSpaceOpenEquiv_darbouxOpenBasis z i,
    tangentSpaceOpenEquiv_darbouxOpenBasis z j, lrModelBilin_basis]; rfl

private theorem contMDiff_lrModelMatrix_entry (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (i j : Fin 4) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : U ↦ lrModelMatrix (A z) (B z) (C z) (D z) i j) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.isValue, lrModelMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail] <;>
    first
    | exact contMDiff_const.mul C.contMDiff | exact contMDiff_const.mul B.contMDiff
    | exact contMDiff_const.mul A.contMDiff | exact D.contMDiff | exact contMDiff_const

private theorem contMDiffAt_section_openBilin_abstract
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (U : Opens M')
    (base : U → E' →L[ℝ] E' →L[ℝ] ℝ)
    (hbase : ContMDiff I' 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ base)
    (S : (z : U) → TangentSpace I' z →L[ℝ] TangentSpace I' z →L[ℝ] ℝ)
    (hS : ∀ z : U, ∀ u v : TangentSpace I' z, S z u v = base z
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I') z u)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I') z v))
    (z₀ : U)
    (hcov : ∀ z : M', z ∈ (trivializationAt E' (TangentSpace I') z₀.1).baseSet)
    (hsymm_eq : ∀ z : M', ∀ w : E',
      (trivializationAt E' (TangentSpace I') z₀.1).symm z w = w) :
    ContMDiffAt I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun z : U ↦ TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ) z (S z)) z₀ := by
  let _ : TopologicalSpace (TotalSpace (E' →L[ℝ] ℝ) fun x : U ↦ TangentSpace I' x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      E' (TangentSpace I') ℝ (fun _ ↦ ℝ)
  let _ : FiberBundle (E' →L[ℝ] ℝ) fun x : U ↦ TangentSpace I' x →L[ℝ] ℝ :=
    ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
      E' (TangentSpace I') ℝ (fun _ ↦ ℝ)
  let _ : VectorBundle ℝ (E' →L[ℝ] ℝ) fun x : U ↦ TangentSpace I' x →L[ℝ] ℝ :=
    ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
      E' (TangentSpace I') ℝ (fun _ ↦ ℝ)
  let _ : TopologicalSpace (TotalSpace (E' →L[ℝ] E' →L[ℝ] ℝ)
      fun x : U ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      E' (TangentSpace I') (E' →L[ℝ] ℝ) (fun x ↦ TangentSpace I' x →L[ℝ] ℝ)
  let _ : FiberBundle (E' →L[ℝ] E' →L[ℝ] ℝ)
      fun x : U ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ :=
    ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
      E' (TangentSpace I') (E' →L[ℝ] ℝ) (fun x ↦ TangentSpace I' x →L[ℝ] ℝ)
  let _ : VectorBundle ℝ (E' →L[ℝ] E' →L[ℝ] ℝ)
      fun x : U ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ :=
    ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
      E' (TangentSpace I') (E' →L[ℝ] ℝ) (fun x ↦ TangentSpace I' x →L[ℝ] ℝ)
  rw [Bundle.contMDiffAt_section_iff]
  refine (hbase z₀).congr_of_eventuallyEq ?_
  set e := trivializationAt E' (TangentSpace I' : U → Type _) z₀
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ z₀),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I') z₀] with z hz hsymm
  rw [hom_trivializationAt_apply, ← TauCeti.Manifold.tangentBilinFormInCoordinates_def]
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [TauCeti.Manifold.tangentBilinFormInCoordinates_apply z₀ hz, hS]
  have hside (w : E') : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I') z (e.symm z w) = w := by
    rw [← Trivialization.symmL_apply (R := ℝ) e hz, hsymm,
      Trivialization.symmL_apply (R := ℝ) _ (hcov z.1), hsymm_eq z.1 w]
  rw [hside u, hside v]

private theorem contMDiff_lychaginRubtsovOpenBilin (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
      ((𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)).prod
        𝓘(ℝ, (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)) ∞
      (fun z : U ↦ TotalSpace.mk' ((E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ) z
        (lychaginRubtsovOpenBilin U A B C D z)) := by
  let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  let G := (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ
  let base : U → G := fun z ↦ ∑ i : Fin 4, ∑ j : Fin 4,
    (lrModelMatrix (A z) (B z) (C z) (D z) i j) •
      ((darbouxModelProjCLM i).smulRight (darbouxModelProjCLM j))
  have hbase : ContMDiff I_cot 𝓘(ℝ, G) ∞ base := fun z₀ ↦
    ContMDiffAt.sum (M := U) (G := G) fun i _ ↦ ContMDiffAt.sum (M := U) (G := G) fun j _ ↦
      (contMDiff_lrModelMatrix_entry U A B C D i j z₀).smul contMDiffAt_const
  exact fun z₀ ↦ contMDiffAt_section_openBilin_abstract U base hbase
    (lychaginRubtsovOpenBilin U A B C D) (fun z u v ↦ by rfl) z₀
    (mem_baseSet_trivializationAt_cotangentE2 z₀.1)
    (trivializationAt_cotangentE2_symm z₀.1)

private theorem lychaginRubtsovOpenBilin_isSymm (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    (lychaginRubtsovOpenBilin U A B C D z).toBilinForm.IsSymm := ⟨fun u v ↦ by
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    lychaginRubtsovOpenBilin_apply, lychaginRubtsovOpenBilin_apply]; ring⟩

private theorem det_lrModelMatrix (a b c d : ℝ) : (lrModelMatrix a b c d).det = d ^ 4 := by
  rw [Matrix.det_succ_row _ 2, Fin.sum_univ_four]
  simp [lrModelMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring

private theorem lychaginRubtsovOpenBilin_nondegenerate (U : Opens CotangentE2)
    (A B C D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) (hDz : D z ≠ 0) :
    (lychaginRubtsovOpenBilin U A B C D z).toBilinForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (darbouxOpenBasis U z)]
  have hmat : (lychaginRubtsovOpenBilin U A B C D z).toBilinForm.toMatrix
      (darbouxOpenBasis U z) = lrModelMatrix (A z) (B z) (C z) (D z) := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
      lychaginRubtsovOpenBilin_darbouxOpenBasis, lrModelMatrix]
  rw [hmat, det_lrModelMatrix]; exact pow_ne_zero 4 hDz

/-- The open-domain Lychagin-Rubtsov pseudo-Riemannian metric `g_α` packaged as a
`TauCeti.Manifold.ContMDiffNondegenerateMetric` on `U : Opens CotangentE2` for smooth coefficients
`A, B, C, D, E : C^∞⟮..., U; ℝ⟯` with `D z ≠ 0` everywhere on `U`. -/
def lychaginRubtsovOpenMetric (U : Opens CotangentE2)
    (A B C D _E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (hD : ∀ z : U, D z ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨lychaginRubtsovOpenBilin U A B C D, contMDiff_lychaginRubtsovOpenBilin U A B C D⟩
  symm z := lychaginRubtsovOpenBilin_isSymm U A B C D z
  nondegenerate z := lychaginRubtsovOpenBilin_nondegenerate U A B C D z (hD z)

@[simp, grind =]
theorem lychaginRubtsovOpenMetric_apply (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) (z : U)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    lychaginRubtsovOpenMetric U A B C D E hD z u v =
      2 * C z * (u.1.ofLp 0 * v.1.ofLp 0) -
        2 * B z * (u.1.ofLp 0 * v.1.ofLp 1 + u.1.ofLp 1 * v.1.ofLp 0) +
        2 * A z * (u.1.ofLp 1 * v.1.ofLp 1) +
        D z * (u.1.ofLp 0 * v.2 (e2Basis 0) + u.2 (e2Basis 0) * v.1.ofLp 0 +
          u.1.ofLp 1 * v.2 (e2Basis 1) + u.2 (e2Basis 1) * v.1.ofLp 1) :=
  lychaginRubtsovOpenBilin_apply U A B C D z u v

/-- Evaluation of `lychaginRubtsovOpenMetric` on `darbouxOpenBasis U z`. -/
theorem lychaginRubtsovOpenMetric_darbouxOpenBasis (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) (z : U) (i j : Fin 4) :
    lychaginRubtsovOpenMetric U A B C D E hD z (darbouxOpenBasis U z i)
        (darbouxOpenBasis U z j) =
      (Matrix.of ![
        ![2 * C z, -2 * B z, D z, 0], ![-2 * B z, 2 * A z, 0, D z],
        ![D z, 0, 0, 0], ![0, D z, 0, 0]] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
  lychaginRubtsovOpenBilin_darbouxOpenBasis U A B C D z i j

/-- `lychaginRubtsovOpenMetric` is independent of the coefficient `E`. -/
theorem lychaginRubtsovOpenMetric_indep_E (U : Opens CotangentE2)
    (A B C D E₁ E₂ : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (hD : ∀ z : U, D z ≠ 0) :
    lychaginRubtsovOpenMetric U A B C D E₁ hD = lychaginRubtsovOpenMetric U A B C D E₂ hD := by
  ext z u v; simp only [lychaginRubtsovOpenMetric_apply]

/-- Restriction of a smooth map on `CotangentE2` to an open subset `U : Opens CotangentE2`. -/
def restrictCotangentMap (U : Opens CotangentE2)
    (F : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯ :=
  F.comp ⟨Subtype.val, contMDiff_subtype_val⟩

theorem restrictCotangentMap_def (U : Opens CotangentE2)
    (F : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    restrictCotangentMap U F = F.comp ⟨Subtype.val, contMDiff_subtype_val⟩ := by rfl

@[simp, grind =]
theorem restrictCotangentMap_apply (U : Opens CotangentE2)
    (F : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (z : U) :
    restrictCotangentMap U F z = F z.1 := by rfl

/-- Agreement between `lychaginRubtsovOpenMetric` on restricted global smooth coefficients and
`lychaginRubtsovMetric`. -/
theorem lychaginRubtsovOpenMetric_restrict_eq (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) :
    lychaginRubtsovOpenMetric U (restrictCotangentMap U A) (restrictCotangentMap U B)
        (restrictCotangentMap U C) (restrictCotangentMap U D) (restrictCotangentMap U E)
        (fun z ↦ by simpa only [restrictCotangentMap_apply] using hD z) =
      lychaginRubtsovMetric U A B C D E hD := by
  ext z u v; simp only [lychaginRubtsovOpenMetric_apply, restrictCotangentMap_apply,
    lychaginRubtsovMetric_apply]
  have hlr := (lychaginRubtsovBilin_maTwoForm_apply A B C D E z.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z u)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z v)).symm
  simpa only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] using hlr

private theorem signature_two_isotropic_four
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB_sym : B.IsSymm) (hB_nd : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V)
    (h22 : B (b 2) (b 2) = 0) (h23 : B (b 2) (b 3) = 0)
    (h32 : B (b 3) (b 2) = 0) (h33 : B (b 3) (b 3) = 0) :
    let Q := B.toQuadraticMap
    Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := by
  intro Q
  have hdim : Module.finrank ℝ V = 4 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hndQ : Q.Nondegenerate := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx; refine hB_nd.1 x fun y ↦ ?_
    have hp := LinearMap.congr_fun hx y
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply] at hp
    have hpol : QuadraticMap.polar Q x y = 2 * B x y := by
      change Q (x + y) - Q x - Q y = 2 * B x y
      simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
      rw [hB_sym.eq y x]; ring
    rw [hpol] at hp; exact (mul_eq_zero.mp hp).resolve_left two_ne_zero
  let W : Submodule ℝ V := Submodule.span ℝ {b 2, b 3}
  have hli : LinearIndependent ℝ ![b 2, b 3] := by
    rw [show ![b 2, b 3] = b ∘ ![2, 3] from by ext i; fin_cases i <;> rfl]
    exact b.linearIndependent.comp _ (by decide)
  have hWdim : Module.finrank ℝ W = 2 := by
    have hs : ({b 2, b 3} : Set V) = Set.range ![b 2, b 3] := by
      ext w
      exact ⟨fun hw ↦ hw.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm]⟩
    rw [show W = Submodule.span ℝ (Set.range ![b 2, b 3]) from congrArg (Submodule.span ℝ) hs,
      finrank_span_eq_card hli, Fintype.card_fin]
  have hWiso : ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := by
    intro u hu v hv
    rw [Submodule.mem_span_pair] at hu hv
    obtain ⟨a₂, a₃, rfl⟩ := hu; obtain ⟨b₂, b₃, rfl⟩ := hv
    simp [h22, h23, h32, h33]
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hndQ.radical_eq_bot, finrank_bot, add_zero, hdim] at hsum
  have hle_pos := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) fun v hv ↦ by
    change Q v ≤ 0; rw [LinearMap.BilinMap.toQuadraticMap_apply, hWiso v hv v hv]
  have hle_neg := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) fun v hv ↦ by
    change -(Q v) ≤ 0; rw [LinearMap.BilinMap.toQuadraticMap_apply, hWiso v hv v hv, neg_zero]
  rw [sigPos_neg] at hle_neg; rw [hWdim, hdim] at hle_pos hle_neg
  exact ⟨hndQ, by omega, by omega⟩

private theorem signature_two_isotropic_four_model {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd E2 (E2 →L[ℝ] ℝ)) M'] {z : M'}
    (B : LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z))
    (hB_sym : B.IsSymm) (hB_nd : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z))
    (h22 : B (b 2) (b 2) = 0) (h23 : B (b 2) (b 3) = 0)
    (h32 : B (b 3) (b 2) = 0) (h33 : B (b 3) (b 3) = 0) :
    let Q := B.toQuadraticMap
    Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :=
    inferInstanceAs (FiniteDimensional ℝ (E2 × (E2 →L[ℝ] ℝ)))
  exact signature_two_isotropic_four B hB_sym hB_nd b h22 h23 h32 h33

/-- At every `z : U`, `lychaginRubtsovOpenMetric` is nondegenerate with signature `(2, 2)`. -/
theorem signature_lychaginRubtsovOpenMetric (U : Opens CotangentE2)
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) (z : U) :
    let Q := (lychaginRubtsovOpenMetric U A B C D E hD z).toBilinForm.toQuadraticMap
    Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := by
  let g := lychaginRubtsovOpenMetric U A B C D E hD
  exact signature_two_isotropic_four_model (g z).toBilinForm (g.symm z) (g.nondegenerate z)
    (darbouxOpenBasis U z)
    (by
      rw [ContinuousLinearMap.toBilinForm_apply, lychaginRubtsovOpenMetric_darbouxOpenBasis]; rfl)
    (by
      rw [ContinuousLinearMap.toBilinForm_apply, lychaginRubtsovOpenMetric_darbouxOpenBasis]; rfl)
    (by
      rw [ContinuousLinearMap.toBilinForm_apply, lychaginRubtsovOpenMetric_darbouxOpenBasis]; rfl)
    (by
      rw [ContinuousLinearMap.toBilinForm_apply, lychaginRubtsovOpenMetric_darbouxOpenBasis]; rfl)

/-! ### 3. Coordinate Extension, Ricci Tensor, and Lemma 2.2 -/

/-- Extension by zero of an open-domain function `D : U → ℝ` to `Fin 4 → ℝ` via
`cotangentFromFin4`. -/
def openCoordExt (U : Opens CotangentE2) (D : U → ℝ) (w : Fin 4 → ℝ) : ℝ :=
  @dite ℝ (cotangentFromFin4 w ∈ (U : Set CotangentE2)) (Classical.propDecidable _)
    (fun h ↦ D ⟨cotangentFromFin4 w, h⟩) (fun _ ↦ 0)

theorem openCoordExt_def (U : Opens CotangentE2) (D : U → ℝ) (w : Fin 4 → ℝ) :
    openCoordExt U D w =
      @dite ℝ (cotangentFromFin4 w ∈ (U : Set CotangentE2)) (Classical.propDecidable _)
        (fun h ↦ D ⟨cotangentFromFin4 w, h⟩) (fun _ ↦ 0) := by rfl

@[simp]
theorem openCoordExt_cotangentToFin4 (U : Opens CotangentE2) (D : U → ℝ) (z : U) :
    openCoordExt U D (cotangentToFin4 z.1) = D z := by
  have hmem : cotangentFromFin4 (cotangentToFin4 z.1) ∈ (U : Set CotangentE2) := by
    rw [cotangentFromFin4_toFin4]; exact z.2
  rw [openCoordExt_def, dite_eq_left hmem]
  exact congrArg D (Subtype.ext (cotangentFromFin4_toFin4 z.1))

theorem openCoordExt_eq_on_image (U : Opens CotangentE2) (D : U → ℝ) {w : Fin 4 → ℝ}
    (hw : w ∈ cotangentToFin4 '' (U : Set CotangentE2)) :
    ∃ h : cotangentFromFin4 w ∈ (U : Set CotangentE2),
      openCoordExt U D w = D ⟨cotangentFromFin4 w, h⟩ := by
  rcases hw with ⟨z, hz, rfl⟩
  have hmem : cotangentFromFin4 (cotangentToFin4 z) ∈ (U : Set CotangentE2) := by
    rw [cotangentFromFin4_toFin4]; exact hz
  exact ⟨hmem, by rw [openCoordExt_def, dite_eq_left hmem]⟩

/-- Smoothness of `openCoordExt U D` on the open image `cotangentToFin4 '' U`. -/
theorem contDiffOn_openCoordExt (U : Opens CotangentE2)
    (D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) :
    ContDiffOn ℝ ∞ (openCoordExt U D) (cotangentToFin4 '' (U : Set CotangentE2)) := by
  classical
  intro w hw
  have hz_mem : cotangentFromFin4 w ∈ (U : Set CotangentE2) := by
    rcases hw with ⟨z, hz, rfl⟩; simpa using hz
  let z₀ : U := ⟨cotangentFromFin4 w, hz_mem⟩
  have hD_ext : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (Subtype.val.extend D (fun _ ↦ (0 : ℝ))) z₀.1 :=
    (TauCeti.contMDiffAt_extend_subtypeVal_iff (e := fun _ ↦ (0 : ℝ))).mpr D.contMDiff.contMDiffAt
  have h_sub : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (openCoordExt U D) w := by
    refine (hD_ext.comp w contMDiff_cotangentFromFin4.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]; rw [openCoordExt_def]
    by_cases hu : cotangentFromFin4 u ∈ (U : Set CotangentE2)
    · rw [dite_eq_left hu]
      exact (Subtype.val_injective.extend_apply D (fun _ ↦ 0) ⟨cotangentFromFin4 u, hu⟩).symm
    · rw [dite_eq_right hu]
      exact (Function.extend_apply' D (fun _ ↦ 0) (cotangentFromFin4 u)
        fun ⟨y, hy⟩ ↦ hu (hy ▸ y.2)).symm
  exact (contMDiffAt_iff_contDiffAt.mp h_sub).contDiffWithinAt

private theorem lychaginRubtsovOpenMetric_zeroABC_darbouxOpenBasis (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) (y : U) (i j : Fin 4) :
    lychaginRubtsovOpenMetric U 0 0 0 D E hD y (darbouxOpenBasis U y i)
        (darbouxOpenBasis U y j) = openCoordExt U D (cotangentToFin4 y.1) * lrBaseMatrix i j := by
  rw [lychaginRubtsovOpenMetric_darbouxOpenBasis, openCoordExt_cotangentToFin4, lrBaseMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [partnerIdx]

private theorem lychaginRubtsovMetric_zeroABC_eq_open (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (hD : ∀ z : U, D z.1 ≠ 0) :
    lychaginRubtsovMetric U 0 0 0 D E hD =
      lychaginRubtsovOpenMetric U 0 0 0 (restrictCotangentMap U D) (restrictCotangentMap U E)
        (fun z ↦ by simpa only [restrictCotangentMap_apply] using hD z) := by
  rw [show (0 : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) = restrictCotangentMap U 0 from rfl,
    ← lychaginRubtsovOpenMetric_restrict_eq U 0 0 0 D E hD]

/-- Explicit Levi-Civita Ricci tensor components in `darbouxOpenBasis` for
`lychaginRubtsovOpenMetric U 0 0 0 D E hD`. -/
theorem ricciTensor_lychaginRubtsovOpenMetric_zeroABC (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) (z : U) (j k : Fin 4) :
    let dF := openCoordExt U D
    let w := cotangentToFin4 z.1
    (lychaginRubtsovOpenMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z
        (darbouxOpenBasis U z j) (darbouxOpenBasis U z k) =
      (3 * coordDeriv j dF w * coordDeriv k dF w -
        2 * dF w * coordDeriv k (coordDeriv j dF) w -
        (if j = ![2, 3, 0, 1] k then 1 else 0) *
          (2 * dF w * (coordDeriv 2 (coordDeriv 0 dF) w + coordDeriv 3 (coordDeriv 1 dF) w))) /
        (2 * (dF w) ^ 2) := by
  intro dF w
  have hdF := (contDiffOn_openCoordExt U D).of_le (show (2 : ℕ∞ω) ≤ ∞ from by simp)
  have hdF_ne : ∀ y : U, dF (cotangentToFin4 y.1) ≠ 0 := fun y ↦ by simpa [dF] using hD y
  have hlr : lrBaseMatrix j k = if j = ![2, 3, 0, 1] k then 1 else 0 := by
    rw [lrBaseMatrix_apply]; fin_cases j <;> fin_cases k <;> rfl
  rw [← hlr]; exact ricciTensor_eq_of_darbouxOpenBasis (lychaginRubtsovOpenMetric U 0 0 0 D E hD)
    hdF hdF_ne (lychaginRubtsovOpenMetric_zeroABC_darbouxOpenBasis U D E hD) z j k

/-- Explicit Levi-Civita Ricci tensor components in `darbouxOpenBasis` for global
`lychaginRubtsovMetric U 0 0 0 D E hD`. -/
theorem ricciTensor_lychaginRubtsovMetric_zeroABC (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) (z : U) (j k : Fin 4) :
    let dF := openCoordExt U (restrictCotangentMap U D)
    let w := cotangentToFin4 z.1
    (lychaginRubtsovMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z
        (darbouxOpenBasis U z j) (darbouxOpenBasis U z k) =
      (3 * coordDeriv j dF w * coordDeriv k dF w -
        2 * dF w * coordDeriv k (coordDeriv j dF) w -
        (if j = ![2, 3, 0, 1] k then 1 else 0) *
          (2 * dF w * (coordDeriv 2 (coordDeriv 0 dF) w + coordDeriv 3 (coordDeriv 1 dF) w))) /
        (2 * (dF w) ^ 2) := by
  rw [lychaginRubtsovMetric_zeroABC_eq_open]
  exact ricciTensor_lychaginRubtsovOpenMetric_zeroABC U _ _ _ z j k

private theorem ricciTensor_zero_iff_basis {U : Opens CotangentE2}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U)) (z : U) :
    g.leviCivitaConnection.ricciTensor z = 0 ↔
      ∀ j k : Fin 4, g.leviCivitaConnection.ricciTensor z
        (darbouxOpenBasis U z j) (darbouxOpenBasis U z k) = 0 := by
  refine ⟨fun h j k ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  ext u v; rw [← (darbouxOpenBasis U z).sum_repr u, ← (darbouxOpenBasis U z).sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h,
    mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- **Equivalence between Ricci-flatness and the PDE system (eqs. (181)–(197))**:
`lychaginRubtsovOpenMetric U 0 0 0 D E hD` is Ricci-flat on `U` if and only if
`RicciFlatPDESystem (openCoordExt U D) (cotangentToFin4 '' U)`. -/
theorem ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (hD : ∀ z : U, D z ≠ 0) :
    (∀ z : U, (lychaginRubtsovOpenMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z = 0) ↔
      RicciFlatPDESystem (openCoordExt U D) (cotangentToFin4 '' (U : Set CotangentE2)) := by
  have hV := isOpen_image_cotangentToFin4 U
  have hdF := (contDiffOn_openCoordExt U D).of_le (show (2 : ℕ∞ω) ≤ ∞ from by simp)
  rw [ricciFlatPDESystem_iff]; constructor
  · intro hR w hw; rcases hw with ⟨z₀, hz₀, rfl⟩; let z : U := ⟨z₀, hz₀⟩
    have hnum (j k : Fin 4) : 3 * coordDeriv j (openCoordExt U D) (cotangentToFin4 z₀) *
          coordDeriv k (openCoordExt U D) (cotangentToFin4 z₀) -
        2 * openCoordExt U D (cotangentToFin4 z₀) *
          coordDeriv k (coordDeriv j (openCoordExt U D)) (cotangentToFin4 z₀) -
        (if j = ![2, 3, 0, 1] k then 1 else 0) * (2 * openCoordExt U D (cotangentToFin4 z₀) *
          (coordDeriv 2 (coordDeriv 0 (openCoordExt U D)) (cotangentToFin4 z₀) +
            coordDeriv 3 (coordDeriv 1 (openCoordExt U D)) (cotangentToFin4 z₀))) = 0 := by
      have hz := (ricciTensor_zero_iff_basis
        (lychaginRubtsovOpenMetric U 0 0 0 D E hD) z).mp (hR z) j k
      rw [ricciTensor_lychaginRubtsovOpenMetric_zeroABC U D E hD z j k] at hz
      have hden : 2 * (openCoordExt U D (cotangentToFin4 z.1)) ^ 2 ≠ 0 := by
        rw [openCoordExt_cotangentToFin4]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hD z))
      exact (div_eq_zero_iff.mp hz).resolve_right hden
    refine ⟨fun i ↦ ?_, by simpa using hnum 0 1, by simpa using hnum 0 3,
      by simpa using hnum 2 1, by simpa using hnum 2 3, ?_, ?_⟩
    · have hi := hnum i i
      have hite : (if i = ![2, 3, 0, 1] i then (1 : ℝ) else 0) = 0 := by fin_cases i <;> simp
      rw [hite, zero_mul, sub_zero] at hi
      linarith [sq (coordDeriv i (openCoordExt U D) (cotangentToFin4 z₀))]
    · have h02 := hnum 0 2; simp only [Fin.isValue, Matrix.cons_val, ite_true, one_mul] at h02
      linarith
    · have h13 := hnum 1 3; simp only [Fin.isValue, Matrix.cons_val, ite_true, one_mul] at h13
      linarith
  · intro hPDE z; rw [ricciTensor_zero_iff_basis]; intro j k
    rw [ricciTensor_lychaginRubtsovOpenMetric_zeroABC U D E hD z j k]
    rcases hPDE (cotangentToFin4 z.1) ⟨z.1, z.2, rfl⟩ with ⟨hdiag, h01, h03, h21, h23, h195, h196⟩
    have hcomm := coordDeriv_comm_of_contDiffOn hV hdF ⟨z.1, z.2, rfl⟩
    let c := cotangentToFin4 z.1; let dF := openCoordExt U D
    have hdiag_mul (i : Fin 4) : 3 * coordDeriv i dF c * coordDeriv i dF c -
        2 * dF c * coordDeriv i (coordDeriv i dF) c = 0 := by
      linarith [hdiag i, sq (coordDeriv i dF c)]
    have h10 : 3 * coordDeriv 1 dF c * coordDeriv 0 dF c -
        2 * dF c * coordDeriv 0 (coordDeriv 1 dF) c = 0 := by rw [hcomm 1 0]; linarith [h01]
    have h30 : 3 * coordDeriv 3 dF c * coordDeriv 0 dF c -
        2 * dF c * coordDeriv 0 (coordDeriv 3 dF) c = 0 := by rw [hcomm 3 0]; linarith [h03]
    have h12 : 3 * coordDeriv 1 dF c * coordDeriv 2 dF c -
        2 * dF c * coordDeriv 2 (coordDeriv 1 dF) c = 0 := by rw [hcomm 1 2]; linarith [h21]
    have h32 : 3 * coordDeriv 3 dF c * coordDeriv 2 dF c -
        2 * dF c * coordDeriv 2 (coordDeriv 3 dF) c = 0 := by rw [hcomm 3 2]; linarith [h23]
    have h20 : 3 * coordDeriv 2 dF c * coordDeriv 0 dF c - 2 * dF c *
        coordDeriv 0 (coordDeriv 2 dF) c - 2 * dF c * (coordDeriv 2 (coordDeriv 0 dF) c +
        coordDeriv 3 (coordDeriv 1 dF) c) = 0 := by rw [hcomm 2 0]; linarith [h195]
    have h31 : 3 * coordDeriv 3 dF c * coordDeriv 1 dF c - 2 * dF c *
        coordDeriv 1 (coordDeriv 3 dF) c - 2 * dF c * (coordDeriv 2 (coordDeriv 0 dF) c +
        coordDeriv 3 (coordDeriv 1 dF) c) = 0 := by rw [hcomm 3 1]; linarith [h196]
    have hnum_zero : 3 * coordDeriv j dF c * coordDeriv k dF c -
        2 * dF c * coordDeriv k (coordDeriv j dF) c -
        (if j = ![2, 3, 0, 1] k then 1 else 0) * (2 * dF c *
          (coordDeriv 2 (coordDeriv 0 dF) c + coordDeriv 3 (coordDeriv 1 dF) c)) = 0 := by
      fin_cases j <;> fin_cases k <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero, one_mul] <;>
        first
        | exact hdiag_mul _ | exact h01 | exact h03 | exact h21 | exact h23
        | exact h10 | exact h30 | exact h12 | exact h32 | exact h20 | exact h31 | linarith
    rw [hnum_zero, zero_div]

/-- Global-coefficient specialization of
`ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem`. -/
theorem ricciTensor_lychaginRubtsovMetric_zero_iff_ricciFlatPDESystem (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (hD : ∀ z : U, D z.1 ≠ 0) :
    (∀ z : U, (lychaginRubtsovMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z = 0) ↔
      RicciFlatPDESystem (openCoordExt U (restrictCotangentMap U D))
        (cotangentToFin4 '' (U : Set CotangentE2)) := by
  rw [lychaginRubtsovMetric_zeroABC_eq_open]
  exact ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem U _ _ _

/-- **Lemma 2.2 (scalar curvature for `A = B = C = 0`)**: the actual Levi-Civita scalar
curvature of `lychaginRubtsovOpenMetric U 0 0 0 D E hD` at `z : U` equals
`(3 / (D z)^3) * (D_q D_y - 2 D D_{yq} + D_p D_x - 2 D D_{xp}) = -ricciScalarExpr dF (toFin4 z)`.
-/
theorem scalarCurvature_lychaginRubtsovOpenMetric_zeroABC (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (hD : ∀ z : U, D z ≠ 0) (z : U) :
    let g := lychaginRubtsovOpenMetric U 0 0 0 D E hD
    let dF := openCoordExt U D
    let w := cotangentToFin4 z.1
    g.scalarCurvature g.leviCivitaConnection z =
      (3 / (D z) ^ 3) *
        (coordDeriv 3 dF w * coordDeriv 1 dF w - 2 * D z * coordDeriv 3 (coordDeriv 1 dF) w +
          coordDeriv 2 dF w * coordDeriv 0 dF w - 2 * D z * coordDeriv 2 (coordDeriv 0 dF) w) ∧
      g.scalarCurvature g.leviCivitaConnection z = -ricciScalarExpr dF w := by
  intro g dF w; let I_cot := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)
  have hz_src : z ∈ (extChartAt I_cot z).source := mem_extChartAt_source z
  have hint : extChartAt I_cot z z ∈ interior (Set.range I_cot) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have hdF := (contDiffOn_openCoordExt U D).of_le (show (2 : ℕ∞ω) ≤ ∞ from by simp)
  have hdF_z : dF w = D z := openCoordExt_cotangentToFin4 U D z
  obtain ⟨h0, h1, h2⟩ := chartMetric_jets_of_darbouxOpenBasis g hdF
    (lychaginRubtsovOpenMetric_zeroABC_darbouxOpenBasis U D E hD) z
  have hscal : g.scalarCurvature g.leviCivitaConnection z =
      (3 / (D z) ^ 3) *
        (coordDeriv 3 dF w * coordDeriv 1 dF w - 2 * D z * coordDeriv 3 (coordDeriv 1 dF) w +
          coordDeriv 2 dF w * coordDeriv 0 dF w - 2 * D z * coordDeriv 2 (coordDeriv 0 dF) w) := by
    rw [scalarCurvature_eq_scalarCurvatureOfJet_abstract g darbouxModelBasis hz_src hint, h0, h1,
      h2]
    have hjet := scalarCurvatureOfJet_lrBase (by simpa [hdF_z] using hD z)
      (fun a ↦ coordDeriv a dF w) (fun m a ↦ coordDeriv m (coordDeriv a dF) w)
      (fun a b ↦ coordDeriv_comm_of_contDiffOn (isOpen_image_cotangentToFin4 U) hdF
        ⟨z.1, z.2, rfl⟩ b a)
    exact (congrArg (fun x ↦ TauCeti.Manifold.scalarCurvatureOfJet (x • lrBaseMatrix)
      (fun a b c ↦ coordDeriv a dF w * lrBaseMatrix b c)
      (fun a b c d ↦ coordDeriv a (coordDeriv b dF) w * lrBaseMatrix c d)) hdF_z).trans hjet
  refine ⟨hscal, ?_⟩; rw [hscal, ricciScalarExpr_def, hdF_z]; ring

/-- **Lemma 2.2 on global smooth coefficients**: scalar curvature of
`lychaginRubtsovMetric U 0 0 0 D E hD`. -/
theorem scalarCurvature_lychaginRubtsovMetric_zeroABC (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) (z : U) :
    let g := lychaginRubtsovMetric U 0 0 0 D E hD
    let dF := openCoordExt U (restrictCotangentMap U D)
    let w := cotangentToFin4 z.1
    g.scalarCurvature g.leviCivitaConnection z =
      (3 / (D z.1) ^ 3) *
        (coordDeriv 3 dF w * coordDeriv 1 dF w - 2 * D z.1 * coordDeriv 3 (coordDeriv 1 dF) w +
          coordDeriv 2 dF w * coordDeriv 0 dF w - 2 * D z.1 * coordDeriv 2 (coordDeriv 0 dF) w) ∧
      g.scalarCurvature g.leviCivitaConnection z = -ricciScalarExpr dF w := by
  rw [lychaginRubtsovMetric_zeroABC_eq_open]
  exact scalarCurvature_lychaginRubtsovOpenMetric_zeroABC U _ _ _ z

/-! ### 4. Erratum 1 Counterexample: Sign of the Ricci Scalar Formula -/

private def expXP : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ Real.exp (coordX z + coordP z),
    Real.contDiff_exp.contMDiff.comp (contMDiff_coordX.add contMDiff_coordP)⟩

private theorem coordDeriv_expXP_zero (i : Fin 4) :
    coordDeriv i (fun w : Fin 4 → ℝ ↦ Real.exp (w 0 + w 2)) 0 =
      if i = 0 ∨ i = 2 then 1 else 0 := by
  rw [coordDeriv_def]; fin_cases i
  · change deriv (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 0 t 0 +
      Function.update (0 : Fin 4 → ℝ) 0 t 2)) 0 = _
    rw [show (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 0 t 0 +
      Function.update (0 : Fin 4 → ℝ) 0 t 2)) = Real.exp from funext fun t ↦ by simp]; simp
  · change deriv (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 1 t 0 +
      Function.update (0 : Fin 4 → ℝ) 1 t 2)) 0 = _
    rw [show (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 1 t 0 +
      Function.update (0 : Fin 4 → ℝ) 1 t 2)) = fun _ ↦ 1 from funext fun t ↦ by simp]; simp
  · change deriv (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 2 t 0 +
      Function.update (0 : Fin 4 → ℝ) 2 t 2)) 0 = _
    rw [show (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 2 t 0 +
      Function.update (0 : Fin 4 → ℝ) 2 t 2)) = Real.exp from funext fun t ↦ by simp]; simp
  · change deriv (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 3 t 0 +
      Function.update (0 : Fin 4 → ℝ) 3 t 2)) 0 = _
    rw [show (fun t ↦ Real.exp (Function.update (0 : Fin 4 → ℝ) 3 t 0 +
      Function.update (0 : Fin 4 → ℝ) 3 t 2)) = fun _ ↦ 1 from funext fun t ↦ by simp]; simp

/-- **Erratum 1 genuine-metric counterexample**: for the globally smooth nowhere-zero metric
`lychaginRubtsovMetric ⊤ 0 0 0 expXP 0` on `CotangentE2` (`D(x,y,p,q) = exp(x + p)`), at the
origin `z₀` the actual Levi-Civita scalar curvature is `-3`, whereas the source Lemma 2.2
expression `ricciScalarExpr` evaluates to `+3`. -/
theorem erratum1_scalarCurvature_sign_counterexample :
    ∃ (D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
      (hD : ∀ z : (⊤ : Opens CotangentE2), D z.1 ≠ 0) (z₀ : (⊤ : Opens CotangentE2)),
      let g := lychaginRubtsovMetric ⊤ 0 0 0 D 0 hD
      let dF := openCoordExt ⊤ (restrictCotangentMap ⊤ D)
      g.scalarCurvature g.leviCivitaConnection z₀ = -3 ∧
        ricciScalarExpr dF (cotangentToFin4 z₀.1) = 3 ∧
        g.scalarCurvature g.leviCivitaConnection z₀ ≠
          ricciScalarExpr dF (cotangentToFin4 z₀.1) := by
  classical
  let hD : ∀ z : (⊤ : Opens CotangentE2), expXP z.1 ≠ 0 := fun z ↦ (Real.exp_pos _).ne'
  let z₀ : (⊤ : Opens CotangentE2) := ⟨cotangentFromFin4 0, trivial⟩
  refine ⟨expXP, hD, z₀, ?_⟩
  let g := lychaginRubtsovMetric ⊤ 0 0 0 expXP 0 hD
  let dF := openCoordExt ⊤ (restrictCotangentMap ⊤ expXP)
  have hdF_fun : dF = fun w : Fin 4 → ℝ ↦ Real.exp (w 0 + w 2) := by
    funext w
    have hw_top : cotangentFromFin4 w ∈ ((⊤ : Opens CotangentE2) : Set CotangentE2) := trivial
    rw [show dF w = openCoordExt ⊤ (restrictCotangentMap ⊤ expXP) w from rfl, openCoordExt_def,
      dite_eq_left hw_top, restrictCotangentMap_apply]
    have hxp : coordX (cotangentFromFin4 w) = w 0 := by
      have hx := congrFun (cotangentToFin4_fromFin4 w) 0; rw [cotangentToFin4_apply] at hx
      simp [coordX_apply]
    have hpp : coordP (cotangentFromFin4 w) = w 2 := by
      have hp := congrFun (cotangentToFin4_fromFin4 w) 2; rw [cotangentToFin4_apply] at hp
      simpa [coordP_apply] using hp
    change Real.exp (coordX (cotangentFromFin4 w) + coordP (cotangentFromFin4 w)) = _
    rw [hxp, hpp]
  have hderiv20 : coordDeriv 2 (coordDeriv 0 dF) 0 = 1 := by
    have h0fn : coordDeriv 0 dF = fun w ↦ Real.exp (w 0 + w 2) := funext fun w ↦ by
      rw [coordDeriv_def, hdF_fun, show (fun t ↦ Real.exp (Function.update w 0 t 0 +
          Function.update w 0 t 2)) = fun t ↦ Real.exp (t + w 2) from funext fun t ↦ by simp]
      have hid : HasDerivAt (fun t ↦ t + w 2) 1 (w 0) := by
        simpa using (hasDerivAt_id (w 0)).add_const (w 2)
      rw [hid.exp.deriv, mul_one]
    rw [h0fn]; simpa using coordDeriv_expXP_zero 2
  have hderiv31 : coordDeriv 3 (coordDeriv 1 dF) 0 = 0 := by
    have h1fn : coordDeriv 1 dF = fun _ ↦ 0 := funext fun w ↦ by
      rw [coordDeriv_def, hdF_fun, show (fun t ↦ Real.exp (Function.update w 1 t 0 +
          Function.update w 1 t 2)) = fun _ ↦ Real.exp (w 0 + w 2) from funext fun t ↦ by simp,
        deriv_const]
    rw [h1fn, coordDeriv_def, deriv_const]
  have hricci_expr : ricciScalarExpr dF (cotangentToFin4 z₀.1) = 3 := by
    have hz0_fin : cotangentToFin4 z₀.1 = 0 := cotangentToFin4_fromFin4 0
    rw [ricciScalarExpr_def, hz0_fin, hdF_fun]
    have h0 := coordDeriv_expXP_zero 0; have h1 := coordDeriv_expXP_zero 1
    have h2 := coordDeriv_expXP_zero 2; have h3 := coordDeriv_expXP_zero 3
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or] at h0 h1 h2 h3
    rw [hdF_fun] at hderiv20 hderiv31
    simp only [Pi.zero_apply, add_zero, Real.exp_zero, h0, h1, h2, h3, hderiv20, hderiv31]
    norm_num
  have hscal_val : g.scalarCurvature g.leviCivitaConnection z₀ = -3 := by
    change (lychaginRubtsovMetric ⊤ 0 0 0 expXP 0 hD).scalarCurvature
      (lychaginRubtsovMetric ⊤ 0 0 0 expXP 0 hD).leviCivitaConnection z₀ = -3
    rw [(scalarCurvature_lychaginRubtsovMetric_zeroABC ⊤ expXP 0 hD z₀).2]
    change -ricciScalarExpr dF (cotangentToFin4 z₀.1) = -3; rw [hricci_expr]
  exact ⟨hscal_val, hricci_expr, by rw [hscal_val, hricci_expr]; norm_num⟩

end

end Papers.arxiv_2305_03579
