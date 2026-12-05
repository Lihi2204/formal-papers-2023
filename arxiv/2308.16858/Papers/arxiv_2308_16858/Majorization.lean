module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MajorizeMinimize
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2308_16858.CurvatureInversion
public import Papers.arxiv_2308_16858.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Majorization Properties for Sparse SVMs

This module formalizes Section 3 ("Majorization Properties") of Benfenati et al.,
*Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`), verified under standard Lean
axioms.

## Main declarations

- **Definition 1 & abstract MM descent**: `isTangentMajorant_svmObjective_iff`, `IsMMTrajectory`,
  `IsMMTrajectory.descent`, `IsMMTrajectory.antitone`.
- **Proposition 1 (descent lemma majorant)**: `svmGradLipConst`, `norm_extRegGrad_sub_le_thetaW`,
  `lipschitz_extRegGrad`, `lipschitz_svmGrad`, `isTangentMajorant_isoMajorant_svmObjective`, and
  specializations `_hyperbolic`, `_welsh`, and `_zero`.
- **Curvature matrices & spectral bounds**: `hyperbolicPsi`, `welshPsi`, `curvDiag`, `curvMatrix`,
  `isoCurvMatrix`, `isSymm_curvMatrix`, `posDef_curvMatrix`, `posDef_isoCurvMatrix`,
  `curvMatrix_le_isoCurvMatrix`, pointwise and ball-uniform quadratic-form lower bounds
  (`le_inner_toEuclideanLin_curvMatrix*`, `le_inner_toEuclideanLin_isoCurvMatrix`), and
  operator-norm upper bounds (`norm_toEuclideanLin_curvMatrix*_le`,
  `norm_toEuclideanLin_isoCurvMatrix*_le`).
- **Proposition 2 (half-quadratic majorant, sharp repair)**: `potential_halfQuad_majorant_ne_zero`,
  `potential_halfQuad_majorant`, `isTangentMajorant_curvMatrix`, `isTangentMajorant_isoCurvMatrix`,
  and specializations `_hyperbolic`, `_welsh`, and `_zero`.
- **Proposition 2 errata counterexamples**: `prop2_literal_quotient_false_at_zero`,
  `absRpowThreeHalves`, `isPotential_absRpowThreeHalves`, `prop2_no_extension_for_abs_rpow`.

## Source correspondence

- Section 3, Definition 1 & Eq. (16): `isTangentMajorant_svmObjective_iff`, `IsMMTrajectory`,
  `IsMMTrajectory.descent`, `IsMMTrajectory.antitone`.
- Section 3.1, Proposition 1: `svmGradLipConst`, `lipschitz_extRegGrad`, `lipschitz_svmGrad`,
  `isTangentMajorant_isoMajorant_svmObjective`, and hyperbolic/Welsh/quadratic specializations.
- Section 3.2, Proposition 2 & Eqs. (17)–(20): `hyperbolicPsi`, `welshPsi`, `curvDiag`,
  `curvMatrix`, `isoCurvMatrix`, `potential_halfQuad_majorant`, `isTangentMajorant_curvMatrix`,
  `isTangentMajorant_isoCurvMatrix`.

## Mathematical notes

- Section 3.2, Proposition 2: Defining `ψ w := deriv φ w / w` literally fails at `w = 0` (`0 / 0`),
  so `quadMajorant` with `curvMatrix` fails `IsTangentMajorant` at `θ' = 0` even for
  `hyperbolicPotential 1 1` (`prop2_literal_quotient_false_at_zero`). Moreover, for the admissible
  potential `absRpowThreeHalves (w) = |w| ^ (3 / 2)` (`isPotential_absRpowThreeHalves`), *no*
  finite extension `ψ 0 = c` yields a valid quadratic tangent majorant at `θ' = 0`
  (`prop2_no_extension_for_abs_rpow`). Adding the condition `∀ w, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2`
  repairs Proposition 2 (`isTangentMajorant_curvMatrix`, `isTangentMajorant_isoCurvMatrix`).
-/

public section

open Matrix Optimization Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2308_16858

/-! ### 1. Definition 1 and Abstract MM Descent -/

section MajorizationDescent

/-- Re-exposure of `Optimization.IsTangentMajorant` specialized to `svmObjective x y φ η`. -/
theorem isTangentMajorant_svmObjective_iff {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    (h : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y φ η) h θ' ↔
      (∀ θ : EuclideanSpace ℝ (Fin (N + 1)), svmObjective x y φ η θ ≤ h θ θ') ∧
        h θ' θ' = svmObjective x y φ η θ' :=
  isTangentMajorant_iff

/-- An abstract MM trajectory `(θ n)` for objective `Φ` and surrogate `h`: at each step `n`,
`h` is a tangent majorant of `Φ` at `θ n` and `θ (n + 1)` minimizes `ϑ ↦ h ϑ (θ n)` globally. -/
def IsMMTrajectory {X : Type*} (Φ : X → ℝ) (h : X → X → ℝ) (θ : ℕ → X) : Prop :=
  (∀ n : ℕ, IsTangentMajorant Φ h (θ n)) ∧
    ∀ n : ℕ, IsMinOn (fun ϑ ↦ h ϑ (θ n)) Set.univ (θ (n + 1))

/-- Definitional unfolding of `IsMMTrajectory`. -/
theorem isMMTrajectory_def {X : Type*} (Φ : X → ℝ) (h : X → X → ℝ) (θ : ℕ → X) :
    IsMMTrajectory Φ h θ =
      ((∀ n : ℕ, IsTangentMajorant Φ h (θ n)) ∧
        ∀ n : ℕ, IsMinOn (fun ϑ ↦ h ϑ (θ n)) Set.univ (θ (n + 1))) := by rfl

/-- Characterization of `IsMMTrajectory`. -/
@[simp, grind =]
theorem isMMTrajectory_iff {X : Type*} {Φ : X → ℝ} {h : X → X → ℝ} {θ : ℕ → X} :
    IsMMTrajectory Φ h θ ↔
      (∀ n : ℕ, IsTangentMajorant Φ h (θ n)) ∧
        ∀ n : ℕ, IsMinOn (fun ϑ ↦ h ϑ (θ n)) Set.univ (θ (n + 1)) := Iff.rfl

/-- Tangent-majorant condition extracted from `IsMMTrajectory`. -/
theorem IsMMTrajectory.isTangentMajorant {X : Type*} {Φ : X → ℝ} {h : X → X → ℝ} {θ : ℕ → X}
    (hm : IsMMTrajectory Φ h θ) (n : ℕ) : IsTangentMajorant Φ h (θ n) :=
  hm.1 n

/-- Surrogate-minimization condition extracted from `IsMMTrajectory`. -/
theorem IsMMTrajectory.isMinOn {X : Type*} {Φ : X → ℝ} {h : X → X → ℝ} {θ : ℕ → X}
    (hm : IsMMTrajectory Φ h θ) (n : ℕ) : IsMinOn (fun ϑ ↦ h ϑ (θ n)) Set.univ (θ (n + 1)) :=
  hm.2 n

/-- One-step objective descent along an MM trajectory: `Φ (θ (n + 1)) ≤ Φ (θ n)`. -/
theorem IsMMTrajectory.descent {X : Type*} {Φ : X → ℝ} {h : X → X → ℝ} {θ : ℕ → X}
    (hm : IsMMTrajectory Φ h θ) (n : ℕ) : Φ (θ (n + 1)) ≤ Φ (θ n) :=
  (hm.isTangentMajorant n).descent ((hm.isMinOn n) (Set.mem_univ (θ n)))

/-- Monotone nonincreasing objective values along an MM trajectory. -/
theorem IsMMTrajectory.antitone {X : Type*} {Φ : X → ℝ} {h : X → X → ℝ} {θ : ℕ → X}
    (hm : IsMMTrajectory Φ h θ) : Antitone (fun n ↦ Φ (θ n)) :=
  Optimization.IsTangentMajorant.antitone hm.1 fun n ↦ (hm.2 n) (Set.mem_univ (θ n))

end MajorizationDescent

/-! ### 2. Descent Lemma Majorant (Proposition 1) -/

section DescentLemmaMajorant

/-- Lipschitz constant `μ = 2 * ‖L‖ ^ 2 + a + η` of `svmGrad x y φ η` when `deriv φ` is
`a`-Lipschitz. -/
noncomputable def svmGradLipConst {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (a η : ℝ) : ℝ :=
  2 * ‖designMatrixCLM x y‖ ^ 2 + a + η

/-- Definitional unfolding of `svmGradLipConst`. -/
theorem svmGradLipConst_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (a η : ℝ) :
    svmGradLipConst x y a η = 2 * ‖designMatrixCLM x y‖ ^ 2 + a + η := by rfl

/-- Nonnegativity of `svmGradLipConst` when `0 ≤ a` and `0 ≤ η`. -/
theorem svmGradLipConst_nonneg {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) :
    0 ≤ svmGradLipConst x y a η := by
  rw [svmGradLipConst_def]
  positivity

private lemma norm_thetaW_le {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖thetaW θ‖ ≤ ‖θ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_thetaW_add_thetaBeta]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Feature-weight Lipschitz bound on `extRegGrad φ η`: when `0 ≤ a`, `0 ≤ η`, and `deriv φ` is
`a`-Lipschitz, `‖extRegGrad φ η θ₁ - extRegGrad φ η θ₂‖ ≤ (a + η) * ‖thetaW (θ₁ - θ₂)‖`. -/
theorem norm_extRegGrad_sub_le_thetaW {N : ℕ} {φ : ℝ → ℝ} {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖extRegGrad φ η θ₁ - extRegGrad φ η θ₂‖ ≤ (a + η) * ‖thetaW (θ₁ - θ₂)‖ := by
  have haη : 0 ≤ a + η := add_nonneg ha hη
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg haη (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, extRegGrad_apply_castSucc, extRegGrad_apply_last, sub_self,
    Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord :
      |(deriv φ (thetaW θ₁ i) + η * thetaW θ₁ i) - (deriv φ (thetaW θ₂ i) + η * thetaW θ₂ i)| ≤
        (a + η) * |thetaW (θ₁ - θ₂) i| := by
    have hsplit : (deriv φ (thetaW θ₁ i) + η * thetaW θ₁ i) -
        (deriv φ (thetaW θ₂ i) + η * thetaW θ₂ i) =
        (deriv φ (thetaW θ₁ i) - deriv φ (thetaW θ₂ i)) + η * (thetaW θ₁ i - thetaW θ₂ i) := by
      ring
    have htri := abs_add_le (deriv φ (thetaW θ₁ i) - deriv φ (thetaW θ₂ i))
      (η * (thetaW θ₁ i - thetaW θ₂ i))
    have hφi := hlip (thetaW θ₁ i) (thetaW θ₂ i)
    have hw : thetaW θ₁ i - thetaW θ₂ i = thetaW (θ₁ - θ₂) i := by
      simp [thetaW_apply]
    rw [hsplit]
    calc
      |(deriv φ (thetaW θ₁ i) - deriv φ (thetaW θ₂ i)) + η * (thetaW θ₁ i - thetaW θ₂ i)|
        ≤ |deriv φ (thetaW θ₁ i) - deriv φ (thetaW θ₂ i)| +
            |η * (thetaW θ₁ i - thetaW θ₂ i)| := htri
      _ ≤ a * |thetaW θ₁ i - thetaW θ₂ i| + η * |thetaW θ₁ i - thetaW θ₂ i| := by
          rw [abs_mul, abs_of_nonneg hη]
          exact add_le_add_left hφi _
      _ = (a + η) * |thetaW (θ₁ - θ₂) i| := by rw [hw]; ring
  have hsq :
      ((deriv φ (thetaW θ₁ i) + η * thetaW θ₁ i) -
        (deriv φ (thetaW θ₂ i) + η * thetaW θ₂ i)) ^ 2 ≤
        ((a + η) * |thetaW (θ₁ - θ₂) i|) ^ 2 := by
    rw [← sq_abs ((deriv φ (thetaW θ₁ i) + η * thetaW θ₁ i) -
      (deriv φ (thetaW θ₂ i) + η * thetaW θ₂ i))]
    exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg haη (abs_nonneg _)) |>.mpr hcoord
  calc
    ((deriv φ (thetaW θ₁ i) + η * thetaW θ₁ i) -
        (deriv φ (thetaW θ₂ i) + η * thetaW θ₂ i)) ^ 2
      ≤ ((a + η) * |thetaW (θ₁ - θ₂) i|) ^ 2 := hsq
    _ = (a + η) ^ 2 * (thetaW (θ₁ - θ₂) i) ^ 2 := by rw [mul_pow, sq_abs]

/-- Global `(a + η)`-Lipschitz bound on `extRegGrad φ η`. -/
theorem lipschitz_extRegGrad {N : ℕ} {φ : ℝ → ℝ} {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖extRegGrad φ η θ₁ - extRegGrad φ η θ₂‖ ≤ (a + η) * ‖θ₁ - θ₂‖ :=
  (norm_extRegGrad_sub_le_thetaW ha hη hlip θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_left (norm_thetaW_le (θ₁ - θ₂)) (add_nonneg ha hη))

/-- Proposition 1 (Lipschitz gradient): when `0 ≤ a`, `0 ≤ η`, and `deriv φ` is `a`-Lipschitz,
`svmGrad x y φ η` is `(2 * ‖designMatrixCLM x y‖ ^ 2 + a + η)`-Lipschitz. -/
theorem lipschitz_svmGrad {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖svmGrad x y φ η θ₁ - svmGrad x y φ η θ₂‖ ≤ svmGradLipConst x y a η * ‖θ₁ - θ₂‖ := by
  let L := designMatrixCLM x y
  have hdiff : svmGrad x y φ η θ₁ - svmGrad x y φ η θ₂ =
      L.adjoint (dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂)) +
        (extRegGrad φ η θ₁ - extRegGrad φ η θ₂) := by
    rw [svmGrad_def, svmGrad_def, ← adjoint_designMatrixCLM, map_sub]
    abel
  have hdata_lip : ‖dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂)‖ ≤ 2 * ‖L θ₁ - L θ₂‖ := by
    have h := lipschitzWith_dataFidelityGrad.dist_le_mul (L θ₁) (L θ₂)
    simpa [dist_eq_norm] using h
  have hLθ : ‖L θ₁ - L θ₂‖ ≤ ‖L‖ * ‖θ₁ - θ₂‖ := by
    simpa [map_sub] using L.le_opNorm (θ₁ - θ₂)
  have hadj : ‖L.adjoint (dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂))‖ ≤
      (2 * ‖L‖ ^ 2) * ‖θ₁ - θ₂‖ := by
    calc
      ‖L.adjoint (dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂))‖
        ≤ ‖L.adjoint‖ * ‖dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂)‖ :=
          L.adjoint.le_opNorm _
      _ = ‖L‖ * ‖dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖L‖ * (2 * ‖L θ₁ - L θ₂‖) :=
          mul_le_mul_of_nonneg_left hdata_lip (norm_nonneg _)
      _ ≤ ‖L‖ * (2 * (‖L‖ * ‖θ₁ - θ₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLθ zero_le_two) (norm_nonneg _)
      _ = (2 * ‖L‖ ^ 2) * ‖θ₁ - θ₂‖ := by ring
  have hreg := lipschitz_extRegGrad ha hη hlip θ₁ θ₂
  rw [hdiff, svmGradLipConst_def]
  calc
    ‖L.adjoint (dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂)) +
        (extRegGrad φ η θ₁ - extRegGrad φ η θ₂)‖
      ≤ ‖L.adjoint (dataFidelityGrad (L θ₁) - dataFidelityGrad (L θ₂))‖ +
          ‖extRegGrad φ η θ₁ - extRegGrad φ η θ₂‖ := norm_add_le _ _
    _ ≤ (2 * ‖L‖ ^ 2) * ‖θ₁ - θ₂‖ + (a + η) * ‖θ₁ - θ₂‖ := add_le_add hadj hreg
    _ = (2 * ‖designMatrixCLM x y‖ ^ 2 + a + η) * ‖θ₁ - θ₂‖ := by ring

/-- Proposition 1 (tangent majorant): for differentiable `φ` with `a`-Lipschitz `deriv φ`, `0 ≤ a`,
`0 ≤ η`, and `svmGradLipConst x y a η ≤ μ`, `isoMajorant (svmObjective x y φ η) (svmGrad ...) μ` is
a tangent majorant at every `θ'`. -/
theorem isTangentMajorant_isoMajorant_svmObjective {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {a η μ : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y φ η)
      (isoMajorant (svmObjective x y φ η) (svmGrad x y φ η) μ) θ' :=
  isTangentMajorant_isoMajorant (hasGradientAt_svmObjective x y hφ η)
    (lipschitz_svmGrad x y ha hη hlip) hμ θ'

private lemma lipschitz_deriv_of_lipschitzWith {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hlip : LipschitzWith ⟨a, ha⟩ f) (u v : ℝ) :
    |f u - f v| ≤ a * |u - v| := by
  have h := hlip.dist_le_mul u v
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

/-- Specialization of `lipschitz_svmGrad` to `hyperbolicPotential lam δ` (`a = lam / δ`). -/
theorem lipschitz_svmGrad_hyperbolic {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {lam δ η : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖svmGrad x y (hyperbolicPotential lam δ) η θ₁ -
        svmGrad x y (hyperbolicPotential lam δ) η θ₂‖ ≤
      svmGradLipConst x y (lam / δ) η * ‖θ₁ - θ₂‖ :=
  lipschitz_svmGrad x y (div_nonneg hlam hδ.le) hη
    (lipschitz_deriv_of_lipschitzWith (div_nonneg hlam hδ.le)
      (lipschitzWith_deriv_hyperbolicPotential hlam hδ)) θ₁ θ₂

/-- Specialization of `isTangentMajorant_isoMajorant_svmObjective` to `hyperbolicPotential`. -/
theorem isTangentMajorant_isoMajorant_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η μ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hμ : svmGradLipConst x y (lam / δ) η ≤ μ) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
      (isoMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
        (svmGrad x y (hyperbolicPotential lam δ) η) μ) θ' :=
  isTangentMajorant_isoMajorant_svmObjective x y
    (fun w ↦ (hasDerivAt_hyperbolicPotential lam hδ.ne' w).differentiableAt)
    (div_nonneg hlam hδ.le) hη
    (lipschitz_deriv_of_lipschitzWith (div_nonneg hlam hδ.le)
      (lipschitzWith_deriv_hyperbolicPotential hlam hδ)) hμ θ'

/-- Specialization of `lipschitz_svmGrad` to `welshPotential lam δ` (`a = lam / δ ^ 2`). -/
theorem lipschitz_svmGrad_welsh {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖svmGrad x y (welshPotential lam δ) η θ₁ - svmGrad x y (welshPotential lam δ) η θ₂‖ ≤
      svmGradLipConst x y (lam / δ ^ 2) η * ‖θ₁ - θ₂‖ :=
  lipschitz_svmGrad x y (div_nonneg hlam (sq_nonneg δ)) hη
    (lipschitz_deriv_of_lipschitzWith (div_nonneg hlam (sq_nonneg δ))
      (lipschitzWith_deriv_welshPotential hlam hδ)) θ₁ θ₂

/-- Specialization of `isTangentMajorant_isoMajorant_svmObjective` to `welshPotential`. -/
theorem isTangentMajorant_isoMajorant_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η μ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hμ : svmGradLipConst x y (lam / δ ^ 2) η ≤ μ) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (welshPotential lam δ) η)
      (isoMajorant (svmObjective x y (welshPotential lam δ) η)
        (svmGrad x y (welshPotential lam δ) η) μ) θ' :=
  isTangentMajorant_isoMajorant_svmObjective x y
    (fun w ↦ (hasDerivAt_welshPotential lam hδ.ne' w).differentiableAt)
    (div_nonneg hlam (sq_nonneg δ)) hη
    (lipschitz_deriv_of_lipschitzWith (div_nonneg hlam (sq_nonneg δ))
      (lipschitzWith_deriv_welshPotential hlam hδ)) hμ θ'

/-- Specialization of `lipschitz_svmGrad` to the pure quadratic penalty `φ = 0` (`a = 0`). -/
theorem lipschitz_svmGrad_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖svmGrad x y (0 : ℝ → ℝ) η θ₁ - svmGrad x y (0 : ℝ → ℝ) η θ₂‖ ≤
      svmGradLipConst x y 0 η * ‖θ₁ - θ₂‖ :=
  lipschitz_svmGrad x y le_rfl hη (fun u v ↦ by simp) θ₁ θ₂

/-- Specialization of `isTangentMajorant_isoMajorant_svmObjective` to `φ = 0` (`a = 0`). -/
theorem isTangentMajorant_isoMajorant_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {η μ : ℝ} (hη : 0 ≤ η) (hμ : svmGradLipConst x y 0 η ≤ μ)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (0 : ℝ → ℝ) η)
      (isoMajorant (svmObjective x y (0 : ℝ → ℝ) η) (svmGrad x y (0 : ℝ → ℝ) η) μ) θ' :=
  isTangentMajorant_isoMajorant_svmObjective x y (differentiable_const (0 : ℝ)) le_rfl hη
    (fun u v ↦ by simp) hμ θ'

end DescentLemmaMajorant

/-! ### 3. Half-Quadratic Curvature Matrices and Spectral Bounds -/

section CurvatureMatricesAndBounds

/-- Half-quadratic curvature weight `ψ w = lam / √(w ^ 2 + δ ^ 2)` for `hyperbolicPotential`. -/
noncomputable def hyperbolicPsi (lam δ w : ℝ) : ℝ :=
  lam / Real.sqrt (w ^ 2 + δ ^ 2)

/-- Definitional unfolding of `hyperbolicPsi`. -/
theorem hyperbolicPsi_def (lam δ w : ℝ) :
    hyperbolicPsi lam δ w = lam / Real.sqrt (w ^ 2 + δ ^ 2) := by rfl

/-- Nonnegativity of `hyperbolicPsi` when `0 ≤ lam`. -/
theorem hyperbolicPsi_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (δ w : ℝ) :
    0 ≤ hyperbolicPsi lam δ w := by
  rw [hyperbolicPsi_def]
  exact div_nonneg hlam (Real.sqrt_nonneg _)

/-- Strict positivity of `hyperbolicPsi` when `0 < lam` and `δ ≠ 0`. -/
theorem hyperbolicPsi_pos {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ≠ 0) (w : ℝ) :
    0 < hyperbolicPsi lam δ w := by
  rw [hyperbolicPsi_def]
  exact div_pos hlam
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_iff.mpr hδ)))

/-- Global upper bound `hyperbolicPsi lam δ w ≤ lam / δ` for `0 ≤ lam` and `0 < δ`. -/
theorem hyperbolicPsi_le {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (w : ℝ) :
    hyperbolicPsi lam δ w ≤ lam / δ := by
  rw [hyperbolicPsi_def]
  have hsqrt : δ ≤ Real.sqrt (w ^ 2 + δ ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg w))
  exact div_le_div_of_nonneg_left hlam hδ hsqrt

/-- Lower bound on `hyperbolicPsi` for `|w| ≤ R`. -/
theorem hyperbolicPsi_ge_of_abs_le {lam δ R w : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hw : |w| ≤ R) :
    lam / Real.sqrt (R ^ 2 + δ ^ 2) ≤ hyperbolicPsi lam δ w := by
  rw [hyperbolicPsi_def]
  have hw2 : w ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg w) (le_trans (abs_nonneg w) hw) |>.mpr hw
  have hpos : 0 < Real.sqrt (w ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_iff.mpr hδ.ne'))
  exact div_le_div_of_nonneg_left hlam hpos (Real.sqrt_le_sqrt (add_le_add_left hw2 _))

/-- Half-quadratic curvature weight `ψ w = (lam / δ ^ 2) * exp (-w ^ 2 / (2 * δ ^ 2))` for
`welshPotential`. -/
noncomputable def welshPsi (lam δ w : ℝ) : ℝ :=
  (lam / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2))

/-- Definitional unfolding of `welshPsi`. -/
theorem welshPsi_def (lam δ w : ℝ) :
    welshPsi lam δ w = (lam / δ ^ 2) * Real.exp (-(w ^ 2) / (2 * δ ^ 2)) := by rfl

/-- Nonnegativity of `welshPsi` when `0 ≤ lam`. -/
theorem welshPsi_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (δ w : ℝ) :
    0 ≤ welshPsi lam δ w := by
  rw [welshPsi_def]
  exact mul_nonneg (div_nonneg hlam (sq_nonneg δ)) (Real.exp_pos _).le

/-- Strict positivity of `welshPsi` when `0 < lam` and `δ ≠ 0`. -/
theorem welshPsi_pos {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ≠ 0) (w : ℝ) :
    0 < welshPsi lam δ w := by
  rw [welshPsi_def]
  exact mul_pos (div_pos hlam (sq_pos_iff.mpr hδ)) (Real.exp_pos _)

/-- Global upper bound `welshPsi lam δ w ≤ lam / δ ^ 2` for `0 ≤ lam`. -/
theorem welshPsi_le {lam : ℝ} (hlam : 0 ≤ lam) (δ w : ℝ) :
    welshPsi lam δ w ≤ lam / δ ^ 2 := by
  rw [welshPsi_def]
  have hexp : Real.exp (-(w ^ 2) / (2 * δ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (div_nonneg hlam (sq_nonneg δ))

/-- Lower bound on `welshPsi` for `|w| ≤ R`. -/
theorem welshPsi_ge_of_abs_le {lam δ R w : ℝ} (hlam : 0 ≤ lam) (hw : |w| ≤ R) :
    (lam / δ ^ 2) * Real.exp (-(R ^ 2) / (2 * δ ^ 2)) ≤ welshPsi lam δ w := by
  rw [welshPsi_def]
  have hw2 : w ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg w) (le_trans (abs_nonneg w) hw) |>.mpr hw
  have harg : -(R ^ 2) / (2 * δ ^ 2) ≤ -(w ^ 2) / (2 * δ ^ 2) :=
    div_le_div_of_nonneg_right (neg_le_neg hw2) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (div_nonneg hlam (sq_nonneg δ))

/-- Augmented diagonal vector `[ψ (w 0) + η, ..., ψ (w (N - 1)) + η, ε]` for the half-quadratic
curvature matrix. -/
noncomputable def curvDiag {N : ℕ} (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N ↦ ψ (thetaW θ i) + η) ε

/-- Definitional unfolding of `curvDiag`. -/
theorem curvDiag_def {N : ℕ} (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    curvDiag ψ η ε θ = Fin.snoc (fun i : Fin N ↦ ψ (thetaW θ i) + η) ε := by rfl

@[simp, grind =]
theorem curvDiag_apply_castSucc {N : ℕ} (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    curvDiag ψ η ε θ i.castSucc = ψ (thetaW θ i) + η := by
  simp [curvDiag_def]

@[simp, grind =]
theorem curvDiag_apply_last {N : ℕ} (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    curvDiag ψ η ε θ (Fin.last N) = ε := by
  simp [curvDiag_def]

/-- Half-quadratic curvature matrix `A(θ) = 2 Lᵀ L + Diag(curvDiag ψ η ε θ)` (Eq. 18). -/
noncomputable def curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  diagGramMatrix (designMatrix x y) (curvDiag ψ η ε θ)

/-- Definitional unfolding of `curvMatrix`. -/
theorem curvMatrix_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    curvMatrix x y ψ η ε θ = diagGramMatrix (designMatrix x y) (curvDiag ψ η ε θ) := by rfl

/-- Isotropically regularized curvature matrix `Ā(θ) = 2 Lᵀ L + σ_max(curvDiag ψ η ε θ) I`. -/
noncomputable def isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  isoGramMatrix (designMatrix x y) (sigmaMaxDiag (curvDiag ψ η ε θ))

/-- Definitional unfolding of `isoCurvMatrix`. -/
theorem isoCurvMatrix_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    isoCurvMatrix x y ψ η ε θ =
      isoGramMatrix (designMatrix x y) (sigmaMaxDiag (curvDiag ψ η ε θ)) := by rfl

/-- Symmetry of `curvMatrix`. -/
theorem isSymm_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (curvMatrix x y ψ η ε θ).IsSymm :=
  isSymm_diagGramMatrix _ _

/-- Hermiticity of `curvMatrix` over `ℝ`. -/
theorem isHermitian_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (curvMatrix x y ψ η ε θ).IsHermitian :=
  isHermitian_diagGramMatrix _ _

/-- Positive semidefiniteness of `curvMatrix` when diagonal weights are nonnegative. -/
theorem posSemidef_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1)))
    (hw : ∀ i : Fin N, 0 ≤ ψ (thetaW θ i) + η) (hε : 0 ≤ ε) :
    (curvMatrix x y ψ η ε θ).PosSemidef := by
  refine posSemidef_diagGramMatrix_of_nonneg _ fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simpa using hε
  | cast i => simpa using hw i

/-- Positive definiteness of `curvMatrix` when diagonal weights are strictly positive. -/
theorem posDef_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1)))
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    (curvMatrix x y ψ η ε θ).PosDef := by
  refine posDef_diagGramMatrix _ fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simpa using hε
  | cast i => simpa using hw i

/-- Invertibility of `curvMatrix` when diagonal weights are strictly positive. -/
theorem isUnit_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1)))
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    IsUnit (curvMatrix x y ψ η ε θ) :=
  (posDef_curvMatrix x y ψ η ε θ hw hε).isUnit

/-- Symmetry of `isoCurvMatrix`. -/
theorem isSymm_isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (isoCurvMatrix x y ψ η ε θ).IsSymm :=
  isSymm_isoGramMatrix _ _

/-- Positive definiteness of `isoCurvMatrix` for any `ψ`, `η`, and `0 < ε`. -/
theorem posDef_isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η : ℝ) {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (isoCurvMatrix x y ψ η ε θ).PosDef :=
  posDef_isoGramMatrix _ (pos_sigmaMaxDiag_snoc _ hε)

/-- Invertibility of `isoCurvMatrix` for any `ψ`, `η`, and `0 < ε`. -/
theorem isUnit_isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (ψ : ℝ → ℝ) (η : ℝ) {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    IsUnit (isoCurvMatrix x y ψ η ε θ) :=
  (posDef_isoCurvMatrix x y ψ η hε θ).isUnit

/-- Loewner majorization `curvMatrix ≤ isoCurvMatrix`. -/
theorem curvMatrix_le_isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (ψ : ℝ → ℝ) (η ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    curvMatrix x y ψ η ε θ ≤ isoCurvMatrix x y ψ η ε θ :=
  diagGramMatrix_le_isoGramMatrix _ _

private lemma toEuclideanLin_transpose_mul_self_apply {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    ((designMatrix x y)ᵀ * designMatrix x y).toEuclideanLin v =
      (designMatrixCLM x y).adjoint (designMatrixCLM x y v) := by
  rw [adjoint_designMatrixCLM, designMatrixCLM_def]
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_diagGramMatrix {K M : ℕ}
    (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (d : Fin (M + 1) → ℝ)
    (v : EuclideanSpace ℝ (Fin (M + 1))) :
    ⟪v, (diagGramMatrix L d).toEuclideanLin v⟫_ℝ =
      2 * (v.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ v.ofLp) + ∑ j : Fin (M + 1), d j * (v j) ^ 2 := by
  rw [diagGramMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, real_inner_smul_right]
  have h1 : ⟪v, (Lᵀ * L).toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ⟪v, (Matrix.diagonal d).toEuclideanLin v⟫_ℝ = ∑ j : Fin (M + 1), d j * (v j) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2]

private lemma le_inner_toEuclideanLin_diagGramMatrix {K M : ℕ}
    (L : Matrix (Fin K) (Fin (M + 1)) ℝ) {d : Fin (M + 1) → ℝ} {c : ℝ}
    (hc : ∀ j : Fin (M + 1), c ≤ d j) (v : EuclideanSpace ℝ (Fin (M + 1))) :
    c * ‖v‖ ^ 2 ≤ ⟪v, (diagGramMatrix L d).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_diagGramMatrix]
  have hpsd : (Lᵀ * L).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self L
  have hgram : 0 ≤ v.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ v.ofLp := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v.ofLp
  have hdiag : c * ‖v‖ ^ 2 ≤ ∑ j : Fin (M + 1), d j * (v j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  linarith

private lemma norm_toEuclideanLin_diagGramMatrix_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {d : Fin (N + 1) → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hd : ∀ j : Fin (N + 1), |d j| ≤ c)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(diagGramMatrix (designMatrix x y) d).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + c) * ‖v‖ := by
  rw [diagGramMatrix_def, map_add, map_smul]
  let L := designMatrixCLM x y
  have h1 : ‖(2 : ℝ) • ((designMatrix x y)ᵀ * designMatrix x y).toEuclideanLin v‖ ≤
      (2 * ‖L‖ ^ 2) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, toEuclideanLin_transpose_mul_self_apply]
    have hnorm : ‖L.adjoint (L v)‖ ≤ ‖L‖ ^ 2 * ‖v‖ := by
      calc
        ‖L.adjoint (L v)‖ ≤ ‖L.adjoint‖ * ‖L v‖ := L.adjoint.le_opNorm _
        _ = ‖L‖ * ‖L v‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖L‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)
        _ = ‖L‖ ^ 2 * ‖v‖ := by ring
    linarith
  have h2 : ‖(Matrix.diagonal d).toEuclideanLin v‖ ≤ c * ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, abs_mul, mul_pow]
    have hsq : |d j| ^ 2 ≤ c ^ 2 := sq_le_sq₀ (abs_nonneg _) hc0 |>.mpr (hd j)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc
    ‖(2 : ℝ) • ((designMatrix x y)ᵀ * designMatrix x y).toEuclideanLin v +
        (Matrix.diagonal d).toEuclideanLin v‖
      ≤ ‖(2 : ℝ) • ((designMatrix x y)ᵀ * designMatrix x y).toEuclideanLin v‖ +
          ‖(Matrix.diagonal d).toEuclideanLin v‖ := norm_add_le _ _
    _ ≤ (2 * ‖L‖ ^ 2) * ‖v‖ + c * ‖v‖ := add_le_add h1 h2
    _ = (2 * ‖designMatrixCLM x y‖ ^ 2 + c) * ‖v‖ := by ring

/-- Pointwise quadratic-form lower bound on `curvMatrix`. -/
theorem le_inner_toEuclideanLin_curvMatrix {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) {c : ℝ}
    (hw : ∀ i : Fin N, c ≤ ψ (thetaW θ i) + η) (hε : c ≤ ε)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    c * ‖v‖ ^ 2 ≤ ⟪v, (curvMatrix x y ψ η ε θ).toEuclideanLin v⟫_ℝ := by
  rw [curvMatrix_def]
  refine le_inner_toEuclideanLin_diagGramMatrix _ (fun j ↦ ?_) v
  induction j using Fin.lastCases with
  | last => simpa using hε
  | cast i => simpa using hw i

/-- Pointwise operator-norm upper bound on `curvMatrix`. -/
theorem norm_toEuclideanLin_curvMatrix_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) {c : ℝ} (hc0 : 0 ≤ c)
    (hw : ∀ i : Fin N, |ψ (thetaW θ i) + η| ≤ c) (hε : |ε| ≤ c)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(curvMatrix x y ψ η ε θ).toEuclideanLin v‖ ≤ (2 * ‖designMatrixCLM x y‖ ^ 2 + c) * ‖v‖ := by
  rw [curvMatrix_def]
  refine norm_toEuclideanLin_diagGramMatrix_le x y hc0 (fun j ↦ ?_) v
  induction j using Fin.lastCases with
  | last => simpa using hε
  | cast i => simpa using hw i

/-- Unconditional quadratic-form lower bound `ε * ‖v‖ ^ 2 ≤ ⟪v, isoCurvMatrix ... v⟫_ℝ`. -/
theorem le_inner_toEuclideanLin_isoCurvMatrix {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ε * ‖v‖ ^ 2 ≤ ⟪v, (isoCurvMatrix x y ψ η ε θ).toEuclideanLin v⟫_ℝ := by
  rw [isoCurvMatrix_def, isoGramMatrix_eq_diagGramMatrix]
  exact le_inner_toEuclideanLin_diagGramMatrix _
    (fun _ ↦ le_sigmaMaxDiag_snoc_last _ ε) v

/-- Pointwise operator-norm upper bound on `isoCurvMatrix`. -/
theorem norm_toEuclideanLin_isoCurvMatrix_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (ψ : ℝ → ℝ) (η ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) {c : ℝ} (hε0 : 0 ≤ ε)
    (hw : ∀ i : Fin N, ψ (thetaW θ i) + η ≤ c) (hεc : ε ≤ c)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(isoCurvMatrix x y ψ η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + c) * ‖v‖ := by
  rw [isoCurvMatrix_def, isoGramMatrix_eq_diagGramMatrix]
  have hsig_nn : 0 ≤ sigmaMaxDiag (curvDiag ψ η ε θ) :=
    hε0.trans (le_sigmaMaxDiag_snoc_last _ ε)
  have hsig_le : sigmaMaxDiag (curvDiag ψ η ε θ) ≤ c := by
    rw [sigmaMaxDiag_le_iff]
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hεc
    | cast i => simpa using hw i
  exact norm_toEuclideanLin_diagGramMatrix_le x y (hsig_nn.trans hsig_le)
    (fun _ ↦ by rwa [abs_of_nonneg hsig_nn]) v

private lemma abs_thetaW_le_norm {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    |thetaW θ i| ≤ ‖θ‖ := by
  have h1 : |thetaW θ i| ≤ ‖thetaW θ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (thetaW θ) i
  exact h1.trans (norm_thetaW_le θ)

/-- Positive definiteness of `curvMatrix` for `hyperbolicPsi` when `0 < lam ∨ 0 < η` and `0 < ε`. -/
theorem posDef_curvMatrix_hyperbolic {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (curvMatrix x y (hyperbolicPsi lam δ) η ε θ).PosDef := by
  refine posDef_curvMatrix x y _ η ε θ (fun i ↦ ?_) hε
  rcases hpos with hlam_pos | hη_pos
  · exact add_pos_of_pos_of_nonneg (hyperbolicPsi_pos hlam_pos hδ.ne' _) hη
  · exact add_pos_of_nonneg_of_pos (hyperbolicPsi_nonneg hlam _ _) hη_pos

/-- Uniform quadratic-form lower bound on `curvMatrix` with `hyperbolicPsi` over `‖θ‖ ≤ R`. -/
theorem le_inner_toEuclideanLin_curvMatrix_hyperbolic_ball {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε R : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    {θ : EuclideanSpace ℝ (Fin (N + 1))} (hθ : ‖θ‖ ≤ R)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    min (lam / Real.sqrt (R ^ 2 + δ ^ 2) + η) ε * ‖v‖ ^ 2 ≤
      ⟪v, (curvMatrix x y (hyperbolicPsi lam δ) η ε θ).toEuclideanLin v⟫_ℝ := by
  refine le_inner_toEuclideanLin_curvMatrix x y _ η ε θ (fun i ↦ ?_) (min_le_right _ _) v
  have hw := hyperbolicPsi_ge_of_abs_le hlam hδ ((abs_thetaW_le_norm θ i).trans hθ)
  exact le_trans (min_le_left _ _) (add_le_add_left hw η)

/-- Global operator-norm upper bound on `curvMatrix` with `hyperbolicPsi`. -/
theorem norm_toEuclideanLin_curvMatrix_hyperbolic_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(curvMatrix x y (hyperbolicPsi lam δ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max (lam / δ + η) ε) * ‖v‖ := by
  have hub : 0 ≤ max (lam / δ + η) ε := hε.trans (le_max_right _ _)
  refine norm_toEuclideanLin_curvMatrix_le x y _ η ε θ hub (fun i ↦ ?_) ?_ v
  · have hnn : 0 ≤ hyperbolicPsi lam δ (thetaW θ i) + η :=
      add_nonneg (hyperbolicPsi_nonneg hlam _ _) hη
    rw [abs_of_nonneg hnn]
    exact (add_le_add_left (hyperbolicPsi_le hlam hδ _) η).trans (le_max_left _ _)
  · rw [abs_of_nonneg hε]
    exact le_max_right _ _

/-- Global operator-norm upper bound on `isoCurvMatrix` with `hyperbolicPsi`. -/
theorem norm_toEuclideanLin_isoCurvMatrix_hyperbolic_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(isoCurvMatrix x y (hyperbolicPsi lam δ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max (lam / δ + η) ε) * ‖v‖ :=
  norm_toEuclideanLin_isoCurvMatrix_le x y _ η ε θ hε
    (fun _ ↦ (add_le_add_left (hyperbolicPsi_le hlam hδ _) η).trans (le_max_left _ _))
    (le_max_right _ _) v

/-- Positive definiteness of `curvMatrix` for `welshPsi` when `0 < lam ∨ 0 < η` and `0 < ε`. -/
theorem posDef_curvMatrix_welsh {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hpos : 0 < lam ∨ 0 < η) (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (curvMatrix x y (welshPsi lam δ) η ε θ).PosDef := by
  refine posDef_curvMatrix x y _ η ε θ (fun i ↦ ?_) hε
  rcases hpos with hlam_pos | hη_pos
  · exact add_pos_of_pos_of_nonneg (welshPsi_pos hlam_pos hδ.ne' _) hη
  · exact add_pos_of_nonneg_of_pos (welshPsi_nonneg hlam _ _) hη_pos

/-- Uniform quadratic-form lower bound on `curvMatrix` with `welshPsi` over `‖θ‖ ≤ R`. -/
theorem le_inner_toEuclideanLin_curvMatrix_welsh_ball {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε R : ℝ} (hlam : 0 ≤ lam)
    {θ : EuclideanSpace ℝ (Fin (N + 1))} (hθ : ‖θ‖ ≤ R)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    min ((lam / δ ^ 2) * Real.exp (-(R ^ 2) / (2 * δ ^ 2)) + η) ε * ‖v‖ ^ 2 ≤
      ⟪v, (curvMatrix x y (welshPsi lam δ) η ε θ).toEuclideanLin v⟫_ℝ := by
  refine le_inner_toEuclideanLin_curvMatrix x y _ η ε θ (fun i ↦ ?_) (min_le_right _ _) v
  have hw := welshPsi_ge_of_abs_le (δ := δ) hlam ((abs_thetaW_le_norm θ i).trans hθ)
  exact le_trans (min_le_left _ _) (add_le_add_left hw η)

/-- Global operator-norm upper bound on `curvMatrix` with `welshPsi`. -/
theorem norm_toEuclideanLin_curvMatrix_welsh_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(curvMatrix x y (welshPsi lam δ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max (lam / δ ^ 2 + η) ε) * ‖v‖ := by
  have hub : 0 ≤ max (lam / δ ^ 2 + η) ε := hε.trans (le_max_right _ _)
  refine norm_toEuclideanLin_curvMatrix_le x y _ η ε θ hub (fun i ↦ ?_) ?_ v
  · have hnn : 0 ≤ welshPsi lam δ (thetaW θ i) + η := add_nonneg (welshPsi_nonneg hlam _ _) hη
    rw [abs_of_nonneg hnn]
    exact (add_le_add_left (welshPsi_le hlam _ _) η).trans (le_max_left _ _)
  · rw [abs_of_nonneg hε]
    exact le_max_right _ _

/-- Global operator-norm upper bound on `isoCurvMatrix` with `welshPsi`. -/
theorem norm_toEuclideanLin_isoCurvMatrix_welsh_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {lam δ η ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(isoCurvMatrix x y (welshPsi lam δ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max (lam / δ ^ 2 + η) ε) * ‖v‖ :=
  norm_toEuclideanLin_isoCurvMatrix_le x y _ η ε θ hε
    (fun _ ↦ (add_le_add_left (welshPsi_le hlam _ _) η).trans (le_max_left _ _))
    (le_max_right _ _) v

/-- Positive definiteness of `curvMatrix` for `ψ = 0` when `0 < η` and `0 < ε`. -/
theorem posDef_curvMatrix_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (curvMatrix x y (0 : ℝ → ℝ) η ε θ).PosDef :=
  posDef_curvMatrix x y _ η ε θ (fun _ ↦ by simpa using hη) hε

/-- Global quadratic-form lower bound on `curvMatrix` with `ψ = 0`. -/
theorem le_inner_toEuclideanLin_curvMatrix_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (η ε : ℝ)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    min η ε * ‖v‖ ^ 2 ≤ ⟪v, (curvMatrix x y (0 : ℝ → ℝ) η ε θ).toEuclideanLin v⟫_ℝ :=
  le_inner_toEuclideanLin_curvMatrix x y _ η ε θ (fun _ ↦ by simp) (min_le_right η ε) v

/-- Global operator-norm upper bound on `curvMatrix` with `ψ = 0`. -/
theorem norm_toEuclideanLin_curvMatrix_zero_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(curvMatrix x y (0 : ℝ → ℝ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max η ε) * ‖v‖ :=
  norm_toEuclideanLin_curvMatrix_le x y _ η ε θ (hε.trans (le_max_right _ _))
    (fun _ ↦ by simp [abs_of_nonneg hη])
    (by simp [abs_of_nonneg hε]) v

/-- Global operator-norm upper bound on `isoCurvMatrix` with `ψ = 0`. -/
theorem norm_toEuclideanLin_isoCurvMatrix_zero_le {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {η ε : ℝ} (hε : 0 ≤ ε)
    (θ v : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖(isoCurvMatrix x y (0 : ℝ → ℝ) η ε θ).toEuclideanLin v‖ ≤
      (2 * ‖designMatrixCLM x y‖ ^ 2 + max η ε) * ‖v‖ :=
  norm_toEuclideanLin_isoCurvMatrix_le x y _ η ε θ hε
    (fun _ ↦ by simp) (le_max_right η ε) v

end CurvatureMatricesAndBounds

/-! ### 4. Half-Quadratic Scalar Majorization and Repaired Proposition 2 -/

section HalfQuadraticMajorant

/-- Scalar half-quadratic majorization away from zero: for `IsPotential φ` and `w' ≠ 0`,
`φ w ≤ φ w' + deriv φ w' * (w - w') + (1 / 2) * (deriv φ w' / w') * (w - w') ^ 2`. -/
theorem potential_halfQuad_majorant_ne_zero {φ : ℝ → ℝ} (hφ : IsPotential φ) {w' : ℝ}
    (hw' : w' ≠ 0) (w : ℝ) :
    φ w ≤ φ w' + deriv φ w' * (w - w') + (1 / 2 : ℝ) * (deriv φ w' / w') * (w - w') ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (Real.sqrt t)
  have ht'_pos : 0 < w' ^ 2 := sq_pos_iff.mpr hw'
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (w' ^ 2))) (w' ^ 2) := by
    simpa [div_eq_mul_inv] using Real.hasDerivAt_sqrt ht'_pos.ne'
  have hcomp : HasDerivAt g (deriv φ (Real.sqrt (w' ^ 2)) * (1 / (2 * Real.sqrt (w' ^ 2))))
      (w' ^ 2) :=
    ((hφ.differentiable _).hasDerivAt).comp (w' ^ 2) hsqrt_deriv
  have hderiv_val :
      deriv φ (Real.sqrt (w' ^ 2)) * (1 / (2 * Real.sqrt (w' ^ 2))) = deriv φ w' / (2 * w') := by
    rw [Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hw' with hlt | hgt
    · rw [abs_of_neg hlt, hφ.deriv_neg]
      field_simp [hw']
    · rw [abs_of_pos hgt]
      field_simp [hw']
  have hg_deriv : HasDerivAt g (deriv φ w' / (2 * w')) (w' ^ 2) := hderiv_val ▸ hcomp
  have hconc : g (w ^ 2) ≤ g (w' ^ 2) + (deriv φ w' / (2 * w')) * (w ^ 2 - w' ^ 2) := by
    rcases lt_trichotomy (w ^ 2) (w' ^ 2) with hlt | heq | hgt
    · have hsl : deriv φ w' / (2 * w') ≤ slope g (w ^ 2) (w' ^ 2) :=
        hφ.concaveOn_sqrt.le_slope_of_hasDerivAt (sq_nonneg w) ht'_pos.le hlt hg_deriv
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · rw [heq, sub_self, mul_zero, add_zero]
    · have hsl : slope g (w' ^ 2) (w ^ 2) ≤ deriv φ w' / (2 * w') :=
        hφ.concaveOn_sqrt.slope_le_of_hasDerivAt ht'_pos.le (sq_nonneg w) hgt hg_deriv
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  have hgw : g (w ^ 2) = φ w := by
    dsimp only [g]
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
    · rw [abs_of_nonpos hw0, hφ.even]
  have hgw' : g (w' ^ 2) = φ w' := by
    dsimp only [g]
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 w' with hw0 | hw0
    · rw [abs_of_nonneg hw0]
    · rw [abs_of_nonpos hw0, hφ.even]
  have hid : (deriv φ w' / (2 * w')) * (w ^ 2 - w' ^ 2) =
      deriv φ w' * (w - w') + (1 / 2 : ℝ) * (deriv φ w' / w') * (w - w') ^ 2 := by
    field_simp [hw']
    ring
  rw [hgw, hgw', hid, ← add_assoc] at hconc
  exact hconc

/-- Global scalar half-quadratic majorization under the sharp zero-point extension condition
`∀ w, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2`. -/
theorem potential_halfQuad_majorant {φ ψ : ℝ → ℝ} (hφ : IsPotential φ)
    (hψ : ∀ w ≠ 0, ψ w = deriv φ w / w) (hψ0 : ∀ w : ℝ, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2)
    (w' w : ℝ) :
    φ w ≤ φ w' + deriv φ w' * (w - w') + (1 / 2 : ℝ) * ψ w' * (w - w') ^ 2 := by
  by_cases hw' : w' = 0
  · subst hw'
    rw [hφ.deriv_zero, zero_mul, add_zero, sub_zero,
      show (1 / 2 : ℝ) * ψ 0 * w ^ 2 = (ψ 0 / 2) * w ^ 2 by ring]
    exact hψ0 w
  · rw [hψ w' hw']
    exact potential_halfQuad_majorant_ne_zero hφ hw' w

/-- `hyperbolicPsi` matches `deriv (hyperbolicPotential lam δ) w / w` for `w ≠ 0`. -/
theorem hyperbolicPsi_eq_deriv_div {lam δ : ℝ} (hδ : δ ≠ 0) {w : ℝ} (hw : w ≠ 0) :
    hyperbolicPsi lam δ w = deriv (hyperbolicPotential lam δ) w / w := by
  rw [hyperbolicPsi_def, deriv_hyperbolicPotential lam hδ w]
  field_simp [hw]

/-- Zero-point quadratic majorization for `hyperbolicPotential` and `hyperbolicPsi`. -/
theorem hyperbolicPotential_le_zero_add_quad {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (w : ℝ) :
    hyperbolicPotential lam δ w ≤
      hyperbolicPotential lam δ 0 + (hyperbolicPsi lam δ 0 / 2) * w ^ 2 := by
  rw [hyperbolicPotential_def, hyperbolicPotential_zero lam hδ.le, hyperbolicPsi_def,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
  have hsqrt : Real.sqrt (w ^ 2 + δ ^ 2) ≤ δ + w ^ 2 / (2 * δ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : 0 ≤ (w ^ 2 / (2 * δ)) ^ 2 := sq_nonneg _
    nlinarith [show (δ + w ^ 2 / (2 * δ)) ^ 2 = w ^ 2 + δ ^ 2 + (w ^ 2 / (2 * δ)) ^ 2 by
      field_simp [hδ.ne']; ring]
  have hmul := mul_le_mul_of_nonneg_left hsqrt hlam
  linarith [show lam * (δ + w ^ 2 / (2 * δ)) = lam * δ + (lam / δ / 2) * w ^ 2 by
    field_simp [hδ.ne']]

/-- `welshPsi` matches `deriv (welshPotential lam δ) w / w` for `w ≠ 0`. -/
theorem welshPsi_eq_deriv_div {lam δ : ℝ} (hδ : δ ≠ 0) {w : ℝ} (hw : w ≠ 0) :
    welshPsi lam δ w = deriv (welshPotential lam δ) w / w := by
  rw [welshPsi_def, deriv_welshPotential lam hδ w]
  field_simp [hw]

/-- Zero-point quadratic majorization for `welshPotential` and `welshPsi`. -/
theorem welshPotential_le_zero_add_quad {lam δ : ℝ} (hlam : 0 ≤ lam) (w : ℝ) :
    welshPotential lam δ w ≤ welshPotential lam δ 0 + (welshPsi lam δ 0 / 2) * w ^ 2 := by
  rw [welshPotential_def, welshPotential_zero, welshPsi_def, zero_pow two_ne_zero, neg_zero,
    zero_div, Real.exp_zero, mul_one, zero_add]
  have hexp : 1 - Real.exp (-(w ^ 2) / (2 * δ ^ 2)) ≤ w ^ 2 / (2 * δ ^ 2) := by
    linarith [Real.add_one_le_exp (-(w ^ 2) / (2 * δ ^ 2)),
      show -(w ^ 2) / (2 * δ ^ 2) = -(w ^ 2 / (2 * δ ^ 2)) by ring]
  have hmul := mul_le_mul_of_nonneg_left hexp hlam
  linarith [show lam * (w ^ 2 / (2 * δ ^ 2)) = (lam / δ ^ 2 / 2) * w ^ 2 by ring]

/-- **Repaired Proposition 2 (anisotropic half-quadratic majorant)**: if `IsPotential φ`,
`∀ w ≠ 0, ψ w = deriv φ w / w`, `∀ w, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2`, `0 ≤ η`, and `0 ≤ ε`, then
`quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε)` is a tangent
majorant of `svmObjective x y φ η` at every `θ'`. -/
theorem isTangentMajorant_curvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ ψ : ℝ → ℝ} (hφ : IsPotential φ)
    (hψ : ∀ w ≠ 0, ψ w = deriv φ w / w) (hψ0 : ∀ w : ℝ, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε)) θ' := by
  rw [isTangentMajorant_iff]
  refine ⟨fun θ ↦ ?_, quadMajorant_self _ _ _ _⟩
  let L := designMatrixCLM x y
  have hdata_maj : IsTangentMajorant dataFidelity (isoMajorant dataFidelity dataFidelityGrad 2)
      (L θ') :=
    isTangentMajorant_isoMajorant hasGradientAt_dataFidelity
      (fun u v ↦ by
        have h := lipschitzWith_dataFidelityGrad.dist_le_mul u v
        simpa [dist_eq_norm] using h) le_rfl (L θ')
  have hdata := hdata_maj.le (L θ)
  rw [isoMajorant_def] at hdata
  have hdata_lin : ⟪dataFidelityGrad (L θ'), L θ - L θ'⟫_ℝ =
      ⟪((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap (dataFidelityGrad (L θ')),
        θ - θ'⟫_ℝ := by
    rw [← adjoint_designMatrixCLM, ← map_sub L θ θ', ContinuousLinearMap.adjoint_inner_left]
  have hdata_quad : (2 / 2 : ℝ) * ‖L θ - L θ'‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪θ - θ', ((2 : ℝ) • ((designMatrix x y)ᵀ * designMatrix x y)).toEuclideanLin
        (θ - θ')⟫_ℝ := by
    rw [← map_sub L θ θ', map_smul, LinearMap.smul_apply, real_inner_smul_right,
      toEuclideanLin_transpose_mul_self_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    ring
  have hreg : extRegFunctional φ η θ ≤
      extRegFunctional φ η θ' + ⟪extRegGrad φ η θ', θ - θ'⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪θ - θ', (Matrix.diagonal (curvDiag ψ η ε θ')).toEuclideanLin (θ - θ')⟫_ℝ := by
    rw [extRegFunctional_def, extRegFunctional_def, regFunctional_eq_sum, regFunctional_eq_sum]
    have hinner_reg : ⟪extRegGrad φ η θ', θ - θ'⟫_ℝ =
        ∑ i : Fin N, (deriv φ (thetaW θ' i) + η * thetaW θ' i) * (thetaW θ i - thetaW θ' i) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp [RCLike.inner_apply, mul_comm, thetaW_apply]
    have hdiag_reg :
        ⟪θ - θ', (Matrix.diagonal (curvDiag ψ η ε θ')).toEuclideanLin (θ - θ')⟫_ℝ =
          (∑ i : Fin N, (ψ (thetaW θ' i) + η) * (thetaW θ i - thetaW θ' i) ^ 2) +
            ε * (θ (Fin.last N) - θ' (Fin.last N)) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal, curvDiag_apply_castSucc,
        curvDiag_apply_last, thetaW_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · ring
    rw [hinner_reg, hdiag_reg, mul_add, Finset.mul_sum]
    have hcoord : ∀ i : Fin N,
        φ (thetaW θ i) + (η / 2) * (thetaW θ i) ^ 2 ≤
          (φ (thetaW θ' i) + (η / 2) * (thetaW θ' i) ^ 2) +
            (deriv φ (thetaW θ' i) + η * thetaW θ' i) * (thetaW θ i - thetaW θ' i) +
            (1 / 2 : ℝ) * ((ψ (thetaW θ' i) + η) * (thetaW θ i - thetaW θ' i) ^ 2) := by
      intro i
      have hp := potential_halfQuad_majorant hφ hψ hψ0 (thetaW θ' i) (thetaW θ i)
      have hquad_η : (η / 2) * (thetaW θ i) ^ 2 =
          (η / 2) * (thetaW θ' i) ^ 2 + (η * thetaW θ' i) * (thetaW θ i - thetaW θ' i) +
            (1 / 2 : ℝ) * (η * (thetaW θ i - thetaW θ' i) ^ 2) := by ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
    simp only [Finset.sum_add_distrib] at hsum ⊢
    have hε_nonneg : 0 ≤ (1 / 2 : ℝ) * (ε * (θ (Fin.last N) - θ' (Fin.last N)) ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg hε (sq_nonneg _))
    have _ := hη
    linarith
  have hquad_mat :
      (curvMatrix x y ψ η ε θ').toEuclideanLin (θ - θ') =
        ((2 : ℝ) • ((designMatrix x y)ᵀ * designMatrix x y)).toEuclideanLin (θ - θ') +
          (Matrix.diagonal (curvDiag ψ η ε θ')).toEuclideanLin (θ - θ') := by
    rw [curvMatrix_def, diagGramMatrix_def, map_add, LinearMap.add_apply]
  rw [quadMajorant_def, svmObjective_def, svmObjective_def, svmGrad_def, hquad_mat,
    inner_add_right, inner_add_left, mul_add]
  linarith [hdata, hdata_lin, hdata_quad, hreg]

/-- **Isotropically regularized Proposition 2**: `quadMajorant` with `isoCurvMatrix` is a
tangent majorant of `svmObjective` under the repaired hypotheses. -/
theorem isTangentMajorant_isoCurvMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ ψ : ℝ → ℝ} (hφ : IsPotential φ)
    (hψ : ∀ w ≠ 0, ψ w = deriv φ w / w) (hψ0 : ∀ w : ℝ, φ w ≤ φ 0 + (ψ 0 / 2) * w ^ 2)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (isoCurvMatrix x y ψ η ε)) θ' :=
  isTangentMajorant_quadMajorant_mono
    (isTangentMajorant_curvMatrix x y hφ hψ hψ0 hη hε θ')
    (curvMatrix_le_isoCurvMatrix x y ψ η ε θ')

/-- Specialization of `isTangentMajorant_curvMatrix` to `hyperbolicPotential` and
`hyperbolicPsi`. -/
theorem isTangentMajorant_curvMatrix_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
      (quadMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
        (svmGrad x y (hyperbolicPotential lam δ) η)
        (curvMatrix x y (hyperbolicPsi lam δ) η ε)) θ' :=
  isTangentMajorant_curvMatrix x y (isPotential_hyperbolic hlam hδ)
    (fun _ hw ↦ hyperbolicPsi_eq_deriv_div hδ.ne' hw)
    (hyperbolicPotential_le_zero_add_quad hlam hδ) hη hε θ'

/-- Specialization of `isTangentMajorant_isoCurvMatrix` to `hyperbolicPotential` and
`hyperbolicPsi`. -/
theorem isTangentMajorant_isoCurvMatrix_hyperbolic {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
      (quadMajorant (svmObjective x y (hyperbolicPotential lam δ) η)
        (svmGrad x y (hyperbolicPotential lam δ) η)
        (isoCurvMatrix x y (hyperbolicPsi lam δ) η ε)) θ' :=
  isTangentMajorant_isoCurvMatrix x y (isPotential_hyperbolic hlam hδ)
    (fun _ hw ↦ hyperbolicPsi_eq_deriv_div hδ.ne' hw)
    (hyperbolicPotential_le_zero_add_quad hlam hδ) hη hε θ'

/-- Specialization of `isTangentMajorant_curvMatrix` to `welshPotential` and `welshPsi`. -/
theorem isTangentMajorant_curvMatrix_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (welshPotential lam δ) η)
      (quadMajorant (svmObjective x y (welshPotential lam δ) η)
        (svmGrad x y (welshPotential lam δ) η)
        (curvMatrix x y (welshPsi lam δ) η ε)) θ' :=
  isTangentMajorant_curvMatrix x y (isPotential_welsh hlam hδ)
    (fun _ hw ↦ welshPsi_eq_deriv_div hδ.ne' hw)
    (welshPotential_le_zero_add_quad hlam) hη hε θ'

/-- Specialization of `isTangentMajorant_isoCurvMatrix` to `welshPotential` and `welshPsi`. -/
theorem isTangentMajorant_isoCurvMatrix_welsh {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {lam δ η ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (welshPotential lam δ) η)
      (quadMajorant (svmObjective x y (welshPotential lam δ) η)
        (svmGrad x y (welshPotential lam δ) η)
        (isoCurvMatrix x y (welshPsi lam δ) η ε)) θ' :=
  isTangentMajorant_isoCurvMatrix x y (isPotential_welsh hlam hδ)
    (fun _ hw ↦ welshPsi_eq_deriv_div hδ.ne' hw)
    (welshPotential_le_zero_add_quad hlam) hη hε θ'

/-- Specialization of `isTangentMajorant_curvMatrix` to `φ = 0` and `ψ = 0`. -/
theorem isTangentMajorant_curvMatrix_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {η ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (0 : ℝ → ℝ) η)
      (quadMajorant (svmObjective x y (0 : ℝ → ℝ) η)
        (svmGrad x y (0 : ℝ → ℝ) η)
        (curvMatrix x y (0 : ℝ → ℝ) η ε)) θ' :=
  isTangentMajorant_curvMatrix x y isPotential_zero (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) hη hε θ'

/-- Specialization of `isTangentMajorant_isoCurvMatrix` to `φ = 0` and `ψ = 0`. -/
theorem isTangentMajorant_isoCurvMatrix_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {η ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (θ' : EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMajorant (svmObjective x y (0 : ℝ → ℝ) η)
      (quadMajorant (svmObjective x y (0 : ℝ → ℝ) η)
        (svmGrad x y (0 : ℝ → ℝ) η)
        (isoCurvMatrix x y (0 : ℝ → ℝ) η ε)) θ' :=
  isTangentMajorant_isoCurvMatrix x y isPotential_zero (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) hη hε θ'

end HalfQuadraticMajorant

/-! ### 5. Counterexamples for Proposition 2 -/

section Prop2Counterexamples

/-- Counterexample 1 for Proposition 2 (`ψ w := deriv φ w / w`): for `φ = hyperbolicPotential 1 1`
and `η = 0`, `ε = 1`, the literal quotient gives `ψ 0 = 0 / 0 = 0`, so `quadMajorant` with
`curvMatrix` fails `IsTangentMajorant` at `θ' = 0` (`K = 1, N = 1, x = 0, y = 1`). -/
theorem prop2_literal_quotient_false_at_zero :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := hyperbolicPotential 1 1
    let ψ : ℝ → ℝ := fun w ↦ deriv φ w / w
    ¬ IsTangentMajorant (svmObjective x y φ 0)
        (quadMajorant (svmObjective x y φ 0) (svmGrad x y φ 0) (curvMatrix x y ψ 0 1)) 0 := by
  intro x y φ ψ hmaj
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hle := hmaj.le θ
  have hL0 : designMatrixCLM x y 0 = 0 := map_zero _
  have hLθ : designMatrixCLM x y θ = 0 := by
    ext k
    simp [x, y, θ, designMatrixCLM_apply, thetaBeta_def]
  have hobj0 : svmObjective x y φ 0 0 = 2 := by
    rw [svmObjective_def, hL0, dataFidelity_zero, extRegFunctional_zero]
    simp [φ, hyperbolicPotential_zero 1 zero_le_one]
    norm_num
  have hobjθ : svmObjective x y φ 0 θ = 1 + Real.sqrt 2 := by
    rw [svmObjective_def, hLθ, dataFidelity_zero, extRegFunctional_def, regFunctional_eq_sum]
    simp [φ, θ, thetaW_apply, hyperbolicPotential_def]
    norm_num
  have hgrad0 : ⟪svmGrad x y φ 0 0, θ - 0⟫_ℝ = 0 := by
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have hg0 : svmGrad x y φ 0 0 (0 : Fin 1).castSucc = 0 := by
      rw [svmGrad_apply_castSucc]
      simp [x, φ, (isPotential_hyperbolic zero_le_one one_pos).deriv_zero]
    have hθ1 : θ (Fin.last 1) = 0 := by simp [θ]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, hg0,
      show (1 : Fin 2) = Fin.last 1 from rfl, hθ1]
    ring
  have hquad0 : ⟪θ - 0, (curvMatrix x y ψ 0 1 0).toEuclideanLin (θ - 0)⟫_ℝ = 0 := by
    rw [sub_zero, curvMatrix_def, inner_toEuclideanLin_diagGramMatrix]
    have hgram : θ.ofLp ⬝ᵥ ((designMatrix x y)ᵀ * designMatrix x y) *ᵥ θ.ofLp = 0 := by
      have hx0 : designMatrix x y *ᵥ θ.ofLp = 0 := by
        ext k
        have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v k) hLθ
        rw [designMatrixCLM_def] at hk
        exact hk
      rw [← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero, dotProduct_zero]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hgram, mul_zero, zero_add, Fin.sum_univ_two]
    simp [curvDiag_def, hψ0, θ, thetaW_apply]
  rw [quadMajorant_def, hobj0, hobjθ, hgrad0, hquad0] at hle
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Admissible smooth `|w| ^ (3 / 2)` potential failing quadratic half-quadratic majorization
at `w' = 0`. -/
noncomputable def absRpowThreeHalves (w : ℝ) : ℝ :=
  |w| ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `absRpowThreeHalves`. -/
theorem absRpowThreeHalves_def (w : ℝ) : absRpowThreeHalves w = |w| ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem absRpowThreeHalves_zero : absRpowThreeHalves 0 = 0 := by
  simp [absRpowThreeHalves_def]

/-- `absRpowThreeHalves` satisfies `IsPotential` (even, globally differentiable, and `φ ∘ √·`
concave on `[0, +∞)`). -/
theorem isPotential_absRpowThreeHalves : IsPotential absRpowThreeHalves := by
  rw [isPotential_iff]
  refine ⟨fun w ↦ by simp [absRpowThreeHalves_def], fun w ↦ ?_, ?_⟩
  · rcases lt_trichotomy w 0 with hw | rfl | hw
    · have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * (-w) ^ ((3 / 2 : ℝ) - 1) * (-1)) w :=
        (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hw).ne')).comp w (hasDerivAt_neg w)
      refine (hd.congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Iio_mem_nhds hw] with u hu
      rw [absRpowThreeHalves_def, abs_of_neg hu]
    · have h0 : HasDerivAt absRpowThreeHalves 0 0 := by
        rw [hasDerivAt_iff_tendsto]
        have hbound : ∀ u : ℝ,
            ‖u - 0‖⁻¹ * ‖absRpowThreeHalves u - absRpowThreeHalves 0 - (u - 0) • (0 : ℝ)‖ ≤
              Real.sqrt |u| := by
          intro u
          by_cases hu : u = 0
          · simp [hu]
          · simp only [sub_zero, smul_zero, absRpowThreeHalves_zero, Real.norm_eq_abs]
            have h32 : |u| ^ (3 / 2 : ℝ) = |u| * Real.sqrt |u| := by
              have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
              rw [hsplit, Real.rpow_add (abs_pos.mpr hu), Real.rpow_one, Real.sqrt_eq_rpow]
            rw [absRpowThreeHalves_def, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _), h32,
              ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hu).ne', one_mul]
        have hlim : Filter.Tendsto (fun u : ℝ ↦ Real.sqrt |u|) (𝓝 0) (𝓝 0) := by
          have h := continuous_abs.sqrt.tendsto 0
          rwa [abs_zero, Real.sqrt_zero] at h
        refine squeeze_zero (fun u ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
          hbound hlim
      exact h0.differentiableAt
    · have hd : HasDerivAt (fun u : ℝ ↦ u ^ (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * w ^ ((3 / 2 : ℝ) - 1)) w :=
        Real.hasDerivAt_rpow_const (Or.inl hw.ne')
      refine (hd.congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Ioi_mem_nhds hw] with u hu
      rw [absRpowThreeHalves_def, abs_of_pos hu]
  · have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (3 / 4 : ℝ)) :=
      Real.concaveOn_rpow (by norm_num) (by norm_num)
    refine hconc.congr fun t ht ↦ ?_
    rw [absRpowThreeHalves_def, abs_of_nonneg (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht]
    norm_num

/-- Counterexample 2 for Proposition 2: for `φ = absRpowThreeHalves` (which satisfies
`IsPotential`), *no* choice of `c : ℝ` for `ψ 0 = c` makes `quadMajorant` with `curvMatrix` a
tangent majorant of `svmObjective` at `θ' = 0` (`K = 1, N = 1, x = 0, y = 1`). -/
theorem prop2_no_extension_for_abs_rpow :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    ∀ c : ℝ,
      ¬ IsTangentMajorant (svmObjective x y absRpowThreeHalves 0)
          (quadMajorant (svmObjective x y absRpowThreeHalves 0)
            (svmGrad x y absRpowThreeHalves 0) (curvMatrix x y (fun _ ↦ c) 0 1)) 0 := by
  intro x y c hmaj
  let t : ℝ := 1 / (max c 0 + 1)
  have ht_pos : 0 < t := by positivity
  let w : ℝ := t ^ 2
  have hw_pos : 0 < w := sq_pos_of_pos ht_pos
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w, 0]
  have hle := hmaj.le θ
  have hL0 : designMatrixCLM x y 0 = 0 := map_zero _
  have hLθ : designMatrixCLM x y θ = 0 := by
    ext k
    simp [x, y, θ, designMatrixCLM_apply, thetaBeta_def]
  have hobj0 : svmObjective x y absRpowThreeHalves 0 0 = 1 := by
    rw [svmObjective_def, hL0, dataFidelity_zero, extRegFunctional_zero]
    simp
  have hw32 : absRpowThreeHalves w = t ^ 3 := by
    rw [absRpowThreeHalves_def, abs_of_pos hw_pos]
    dsimp only [w]
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hobjθ : svmObjective x y absRpowThreeHalves 0 θ = 1 + t ^ 3 := by
    rw [svmObjective_def, hLθ, dataFidelity_zero, extRegFunctional_def, regFunctional_eq_sum]
    simp [θ, thetaW_apply, hw32]
  have hgrad0 : ⟪svmGrad x y absRpowThreeHalves 0 0, θ - 0⟫_ℝ = 0 := by
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have hg0 : svmGrad x y absRpowThreeHalves 0 0 (0 : Fin 1).castSucc = 0 := by
      rw [svmGrad_apply_castSucc]
      simp [x, isPotential_absRpowThreeHalves.deriv_zero]
    have hθ1 : θ (Fin.last 1) = 0 := by simp [θ]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, hg0,
      show (1 : Fin 2) = Fin.last 1 from rfl, hθ1]
    ring
  have hquad0 : ⟪θ - 0, (curvMatrix x y (fun _ ↦ c) 0 1 0).toEuclideanLin (θ - 0)⟫_ℝ =
      c * t ^ 4 := by
    rw [sub_zero, curvMatrix_def, inner_toEuclideanLin_diagGramMatrix]
    have hgram : θ.ofLp ⬝ᵥ ((designMatrix x y)ᵀ * designMatrix x y) *ᵥ θ.ofLp = 0 := by
      have hx0 : designMatrix x y *ᵥ θ.ofLp = 0 := by
        ext k
        have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v k) hLθ
        rw [designMatrixCLM_def] at hk
        exact hk
      rw [← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero, dotProduct_zero]
    rw [hgram, mul_zero, zero_add, Fin.sum_univ_two]
    conv_lhs => simp [curvDiag_def, θ, w]
    ring
  rw [quadMajorant_def, hobj0, hobjθ, hgrad0, hquad0] at hle
  have hlt : (c / 2) * t ^ 4 < t ^ 3 := by
    have hct : c * t < 1 := by
      have hc1 : c < max c 0 + 1 := lt_of_le_of_lt (le_max_left c 0) (lt_add_one _)
      have hden : 0 < max c 0 + 1 := by positivity
      calc
        c * t = c / (max c 0 + 1) := by dsimp [t]; ring
        _ < (max c 0 + 1) / (max c 0 + 1) := div_lt_div_of_pos_right hc1 hden
        _ = 1 := div_self hden.ne'
    have hpow : t ^ 3 > 0 := pow_pos ht_pos 3
    nlinarith [show (c / 2) * t ^ 4 = ((c * t) / 2) * t ^ 3 by ring]
  linarith

end Prop2Counterexamples

end Papers.arxiv_2308_16858
