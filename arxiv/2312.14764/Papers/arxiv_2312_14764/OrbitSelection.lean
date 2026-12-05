module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_14764.Defs
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orbit Selection, Keplerian Element Equality, Jacobian Blocks, and Covariance Propagation

Orbit selection, Keplerian element equality across epochs, the 5-component equivalence map
`\boldsymbol{\Phi}`, all 12 Fréchet derivative blocks of `\partial \boldsymbol{\Psi} /
\partial \mathbf{E}_{car}`, covariance propagation via the implicit function theorem, and the
`\chi_3^2` attribution penalty for Section 6 of E. Scantamburlo, G. F. Gronchi, and G. Baù,
*Orbit determination from one position vector and a very short arc of optical observations*
(`arXiv:2312.14764v1`).

## Main declarations

- Section 6.1: `eccentricity`, `semiLatusRectum`, `semiMajorAxis`, `inclination`, `nodeVector`,
  `ascendingNode`, `argOfPericenter`, `semiMajorAxis_mul_one_sub_eccentricity_sq`,
  `real_pos_solution_z2_eq`, `real_pos_solution_integrals_eq`, `real_pos_solution_elements_eq`.
- Section 6.2: `phi4`, `phi5`, `phi4_eq_rho2_mul_q5`, `phi5_eq_rho2_mul_q6`,
  `phi_eq_zero_iff_c_q5_q6`, `hatMatrix`, `dotCLM`, `hasFDerivAt_angmom_diff_{r1,v1,r2,v2}`,
  `gradPhi4{R1,V1,R2,V2}`, `gradPhi5{R1,V1,R2,V2}`, `hasFDerivAt_phi4_{r1,v1,r2,v2}`,
  `hasFDerivAt_phi5_{r1,v1,r2,v2}`, `gradPhi5R1_printed_ne_actual`, `gradPhi5V1_printed_ne_actual`,
  `permMatM`, `dVtilde1_dV1`, `vtilde1OfV1`, `v1OfVtilde1`,
  `implicitFunction_exists_hasStrictFDerivAt`, `chi3Weight`, `chi3Sq`, `chi3Weight_mul_add`,
  `chi3Weight_eq_inv_add`, `chi3Sq_eq_inv_add`.

## Source correspondence

- `OD_mixed.tex:796-837` (Sec. 6.1, `s:orbselect`): Keplerian orbital elements and equality across
  epochs for real positive solutions (`real_pos_solution_z2_eq`, `real_pos_solution_integrals_eq`,
  `real_pos_solution_elements_eq`, `semiMajorAxis_mul_one_sub_eccentricity_sq`).
- `OD_mixed.tex:911-954` (Sec. 6.2, eq. `sistema`): 5-component map `\boldsymbol{\Phi}` and
  equivalence with `\mathbf{c}_1 = \mathbf{c}_2, \mathfrak{q}_5 = \mathfrak{q}_6 = 0`.
- `OD_mixed.tex:956-1081` (Sec. 6.2): permutation matrix `M`, velocity Jacobian
  `\partial\widetilde{\mathcal{V}}_1 / \partial\mathcal{V}_1`, and IFT covariance propagation.
- `OD_mixed.tex:1083-1148` (Sec. 6.2): hat map `\widehat{\mathbf{u}}` and all 12 Jacobian blocks
  of `\partial\boldsymbol{\Psi}/\partial\mathbf{E}_{car}`.
- `OD_mixed.tex:1165-1185` (Sec. 6.2): `\chi_3^2` attribution penalty and Woodbury identity.

## Formalization notes

Two sign errors in the printed gradients of `\Phi_5` in `arXiv:2312.14764v1` are repaired in
`gradPhi5R1` (`OD_mixed.tex:1135-1136`) and `gradPhi5V1` (`OD_mixed.tex:1139`), witnessed on a
circular Keplerian orbit solving `\boldsymbol{\Phi} = \mathbf{0}` by
`gradPhi5R1_printed_ne_actual` and `gradPhi5V1_printed_ne_actual`.
-/

namespace Papers.arxiv_2312_14764

open MvPolynomial
open scoped Matrix Topology

public section

/-! ### Keplerian Orbital Elements and Equality Across Epochs -/

/-- Orbital eccentricity `e = |\mathbf{L}|`. -/
noncomputable def eccentricity (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ := euclidNorm (laplaceLenz μ r v)
/-- Semi-latus rectum `p = |\mathbf{c}|^2 / \mu`. -/
noncomputable def semiLatusRectum (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  euclidNorm (angularMomentum r v) ^ 2 / μ
/-- Semi-major axis `a = -\mu / (2 \mathcal{E})`. -/
noncomputable def semiMajorAxis (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ := -μ / (2 * keplerEnergy μ r v)
/-- Orbital inclination `i = \arccos(c_z / |\mathbf{c}|)`. -/
noncomputable def inclination (r v : Fin 3 → ℝ) : ℝ :=
  Real.arccos (angularMomentum r v 2 / euclidNorm (angularMomentum r v))
/-- Ascending node vector `\mathbf{n} = \hat{\mathbf{e}}_z \times \mathbf{c}`. -/
def nodeVector (r v : Fin 3 → ℝ) : Fin 3 → ℝ := (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ angularMomentum r v
/-- Longitude of ascending node `\Omega = \mathrm{arg}(n_x + i n_y)`. -/
noncomputable def ascendingNode (r v : Fin 3 → ℝ) : ℝ :=
  Complex.arg ⟨nodeVector r v 0, nodeVector r v 1⟩
/-- Argument of pericenter `\omega`, the oriented angle from `\mathbf{n}` to `\mathbf{L}`
about `\mathbf{c}`. -/
noncomputable def argOfPericenter (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  Complex.arg ⟨nodeVector r v ⬝ᵥ laplaceLenz μ r v,
    ((nodeVector r v ⨯₃ laplaceLenz μ r v) ⬝ᵥ angularMomentum r v) /
      euclidNorm (angularMomentum r v)⟩

lemma eccentricity_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    eccentricity μ r v = euclidNorm (laplaceLenz μ r v) := by rfl
lemma semiLatusRectum_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    semiLatusRectum μ r v = euclidNorm (angularMomentum r v) ^ 2 / μ := by rfl
lemma semiMajorAxis_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    semiMajorAxis μ r v = -μ / (2 * keplerEnergy μ r v) := by rfl
lemma inclination_def (r v : Fin 3 → ℝ) :
    inclination r v = Real.arccos (angularMomentum r v 2 / euclidNorm (angularMomentum r v)) := by
  rfl
lemma nodeVector_def (r v : Fin 3 → ℝ) :
    nodeVector r v = (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ angularMomentum r v := by rfl
lemma ascendingNode_def (r v : Fin 3 → ℝ) :
    ascendingNode r v = Complex.arg ⟨nodeVector r v 0, nodeVector r v 1⟩ := by rfl
lemma argOfPericenter_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    argOfPericenter μ r v = Complex.arg ⟨nodeVector r v ⬝ᵥ laplaceLenz μ r v,
      ((nodeVector r v ⨯₃ laplaceLenz μ r v) ⬝ᵥ angularMomentum r v) /
        euclidNorm (angularMomentum r v)⟩ := by rfl

/-- Conic-section relation `a (1 - e^2) = p = |\mathbf{c}|^2 / \mu`. -/
theorem semiMajorAxis_mul_one_sub_eccentricity_sq {μ : ℝ} (hμ : μ ≠ 0) {r v : Fin 3 → ℝ}
    (hr : r ≠ 0) (hE : keplerEnergy μ r v ≠ 0) :
    semiMajorAxis μ r v * (1 - eccentricity μ r v ^ 2) = semiLatusRectum μ r v := by
  rw [semiMajorAxis_def, eccentricity_def, semiLatusRectum_def]
  have hL := sq_mul_norm_laplaceLenz_sq hμ hr (v := v)
  have h2E : (2 : ℝ) * keplerEnergy μ r v ≠ 0 := mul_ne_zero two_ne_zero hE
  field_simp [hμ, h2E]; linarith

/-- Real solutions of the reduced 7-equation system with `\mu > 0`, `\mathbf{r}_1 \neq \mathbf{0}`,
and `z_2 > 0` satisfy `\mathbf{r}_2 \neq \mathbf{0}` and `z_2 = \mu / |\mathbf{r}_2|`. -/
theorem real_pos_solution_z2_eq (obs : MixedObservation) (hμ : 0 < obs.μ) (hr₁ : obs.r₁ ≠ 0)
    {x : Fin 6 → ℝ} (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2) :
    r₂Val obs x ≠ 0 ∧ x varZ2 = obs.μ / euclidNorm (r₂Val obs x) := by
  have hfull := (satisfiesFullSystem_iff_satisfiesReducedSystem obs hr₁ x).mpr hsol
  have heq : x varZ2 ^ 2 * euclidNorm (r₂Val obs x) ^ 2 = obs.μ ^ 2 := by
    simpa only [euclidNorm_sq, Algebra.algebraMap_self, RingHom.id_apply] using
      ((satisfiesFullSystem_iff obs x).mp hfull).2
  have hprod_sq : (x varZ2 * euclidNorm (r₂Val obs x)) ^ 2 = obs.μ ^ 2 := by
    linarith [mul_pow (x varZ2) (euclidNorm (r₂Val obs x)) 2]
  have hprod_nonneg : 0 ≤ x varZ2 * euclidNorm (r₂Val obs x) :=
    mul_nonneg hz₂.le (euclidNorm_nonneg _)
  have hprod_eq : x varZ2 * euclidNorm (r₂Val obs x) = obs.μ := by nlinarith
  have hr₂ : r₂Val obs x ≠ 0 := by
    intro h0; rw [(euclidNorm_eq_zero_iff _).mpr h0, mul_zero] at hprod_eq; linarith
  exact ⟨hr₂, eq_div_of_mul_eq ((euclidNorm_ne_zero_iff _).mpr hr₂) hprod_eq⟩

/-- Equality of auxiliary and true second-epoch integrals and of `\mathbf{c}`, `\mathbf{L}`, and
`\mathcal{E}` across epochs 1 and 2. -/
theorem real_pos_solution_integrals_eq (obs : MixedObservation) (hμ : 0 < obs.μ)
    (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ} (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2) :
    muL₂TildeVal obs x = obs.μ • laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    E₂TildeVal obs x = keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    angularMomentum (r₁Val obs) (v₁Val obs x) = angularMomentum (r₂Val obs x) (v₂Val obs x) ∧
    laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) = laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) =
      keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) := by
  have ⟨_, hz2_eq⟩ := real_pos_solution_z2_eq obs hμ hr₁ hsol hz₂
  rcases (satisfiesReducedSystem_iff obs x).mp hsol with ⟨hc, hL, hE⟩
  have hmuL2 : muL₂TildeVal obs x = obs.μ • laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) := by
    rw [muL₂TildeVal_def, hz2_eq, ← smul_laplaceLenz_eq_scaledLaplaceLenz hμ.ne']
  have hE2 : E₂TildeVal obs x = keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) := by
    rw [E₂TildeVal_def, hz2_eq, auxEnergy_real_eq_keplerEnergy]
  have hc_eq : angularMomentum (r₁Val obs) (v₁Val obs x) =
      angularMomentum (r₂Val obs x) (v₂Val obs x) := by simpa only [c₁Val_def, c₂Val_def] using hc
  have hL_eq : laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) =
      laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) := by
    rw [muL₁Val_real_eq obs hμ.ne' x, hmuL2] at hL
    exact smul_right_injective (Fin 3 → ℝ) hμ.ne' hL
  have hE1 : E₁Val obs x = keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [E₁Val_def, obs.muDivNormR₁_def, r₁Val_def, liftVec_real, Algebra.algebraMap_self,
      RingHom.id_apply, auxEnergy_real_eq_keplerEnergy]
  exact ⟨hmuL2, hE2, hc_eq, hL_eq, by rw [← hE1, ← hE2, hE]⟩

/-- Equality of all Keplerian trajectory elements (`i`, `\mathbf{n}`, `\Omega`, `p`, `e`,
`\omega`, `a`) at epochs 1 and 2. -/
theorem real_pos_solution_elements_eq (obs : MixedObservation) (hμ : 0 < obs.μ)
    (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ} (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2) :
    inclination (r₁Val obs) (v₁Val obs x) = inclination (r₂Val obs x) (v₂Val obs x) ∧
    nodeVector (r₁Val obs) (v₁Val obs x) = nodeVector (r₂Val obs x) (v₂Val obs x) ∧
    ascendingNode (r₁Val obs) (v₁Val obs x) = ascendingNode (r₂Val obs x) (v₂Val obs x) ∧
    semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) =
      semiLatusRectum obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    eccentricity obs.μ (r₁Val obs) (v₁Val obs x) =
      eccentricity obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    argOfPericenter obs.μ (r₁Val obs) (v₁Val obs x) =
      argOfPericenter obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) =
      semiMajorAxis obs.μ (r₂Val obs x) (v₂Val obs x) := by
  have ⟨_, _, hc, hL, hE⟩ := real_pos_solution_integrals_eq obs hμ hr₁ hsol hz₂
  have hnode : nodeVector (r₁Val obs) (v₁Val obs x) = nodeVector (r₂Val obs x) (v₂Val obs x) := by
    rw [nodeVector_def, nodeVector_def, hc]
  exact ⟨by rw [inclination_def, inclination_def, hc], hnode,
    by rw [ascendingNode_def, ascendingNode_def, hnode],
    by rw [semiLatusRectum_def, semiLatusRectum_def, hc],
    by rw [eccentricity_def, eccentricity_def, hL],
    by rw [argOfPericenter_def, argOfPericenter_def, hnode, hL, hc],
    by rw [semiMajorAxis_def, semiMajorAxis_def, hE]⟩

/-! ### The 5-Component Map `\boldsymbol{\Phi}` and Equivalence with `q5`, `q6` -/

/-- Fourth scalar component `\Phi_4` of `\boldsymbol{\Psi}`. -/
noncomputable def phi4 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : ℝ :=
  (scaledLaplaceLenz (μ / euclidNorm r₁) r₁ v₁ + (v₂ ⬝ᵥ r₂) • v₂) ⬝ᵥ (q₂ ⨯₃ r₂)
/-- Fifth scalar component `\Phi_5` of `\boldsymbol{\Psi}`. -/
noncomputable def phi5 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : ℝ :=
  (-(v₁ ⬝ᵥ r₁) • v₁ - ((1 / 2) * (v₂ ⬝ᵥ v₂) + keplerEnergy μ r₁ v₁) • r₂ +
    (v₂ ⬝ᵥ r₂) • v₂) ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))

lemma phi4_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    phi4 μ q₂ r₁ v₁ r₂ v₂ =
      (scaledLaplaceLenz (μ / euclidNorm r₁) r₁ v₁ + (v₂ ⬝ᵥ r₂) • v₂) ⬝ᵥ (q₂ ⨯₃ r₂) := by rfl
lemma phi5_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    phi5 μ q₂ r₁ v₁ r₂ v₂ =
      (-(v₁ ⬝ᵥ r₁) • v₁ - ((1 / 2) * (v₂ ⬝ᵥ v₂) + keplerEnergy μ r₁ v₁) • r₂ +
        (v₂ ⬝ᵥ r₂) • v₂) ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)) := by rfl

private lemma aeval_dotProduct_liftVec (x : Fin 6 → ℝ) (p : Fin 3 → MvPolynomial (Fin 6) ℝ)
    (w : Fin 3 → ℝ) : aeval x (p ⬝ᵥ liftVec w) = (fun i ↦ aeval x (p i)) ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Exact algebraic equivalence `\Phi_4 = \rho_2 \mathfrak{q}_5`. -/
theorem phi4_eq_rho2_mul_q5 (obs : MixedObservation) (x : Fin 6 → ℝ) :
    phi4 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) =
      x varRho2 * aeval x (q5Poly obs) := by
  have hcross : obs.q₂ ⨯₃ r₂Val obs x = x varRho2 • obs.D₂ := by
    rw [r₂Val_def, liftVec_real, liftVec_real, map_add, map_smul, cross_self, zero_add, obs.D₂_def]
  have hq5 : aeval x (q5Poly obs) = (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ obs.D₂ := by
    rw [q5Poly_def, aeval_dotProduct_liftVec]; congr 1; ext i
    simp only [Pi.sub_apply, map_sub, aeval_muL₁Poly, aeval_muL₂TildePoly]
  have hmuL1 : scaledLaplaceLenz (obs.μ / euclidNorm (r₁Val obs)) (r₁Val obs) (v₁Val obs x) =
      muL₁Val obs x := by
    rw [muL₁Val_def, obs.muDivNormR₁_def, r₁Val_def, liftVec_real, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hr2_dot : r₂Val obs x ⬝ᵥ (obs.q₂ ⨯₃ r₂Val obs x) = 0 := dot_cross_self _ _
  rw [phi4_def, hmuL1, hq5, ← smul_eq_mul, ← dotProduct_smul, ← hcross, muL₂TildeVal_def,
    scaledLaplaceLenz_def]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hr2_dot]; ring

/-- Exact algebraic equivalence `\Phi_5 = \rho_2 \mathfrak{q}_6` whenever
`\mathcal{E}_1 = \widetilde{\mathcal{E}}_2`. -/
theorem phi5_eq_rho2_mul_q6 (obs : MixedObservation) (x : Fin 6 → ℝ)
    (hE : E₁Val obs x = E₂TildeVal obs x) :
    phi5 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) =
      x varRho2 * aeval x (q6Poly obs) := by
  have hcross : r₁Val obs ⨯₃ (r₂Val obs x - obs.q₂) = x varRho2 • (obs.r₁ ⨯₃ obs.erho₂) := by
    rw [r₂Val_def, r₁Val_def, liftVec_real, liftVec_real, liftVec_real, add_sub_cancel_left,
      map_smul]
  have hq6 : aeval x (q6Poly obs) =
      (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ (obs.r₁ ⨯₃ obs.erho₂) := by
    rw [q6Poly_def, aeval_dotProduct_liftVec]; congr 1; ext i
    simp only [Pi.sub_apply, map_sub, aeval_muL₁Poly, aeval_muL₂TildePoly]
  have hz2 : x varZ2 = (1 / 2) * (v₂Val obs x ⬝ᵥ v₂Val obs x) -
      keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [E₁Val_def, E₂TildeVal_def, obs.muDivNormR₁_def, Algebra.algebraMap_self, RingHom.id_apply,
      auxEnergy_real_eq_keplerEnergy, auxEnergy_def, Algebra.algebraMap_self,
      RingHom.id_apply] at hE
    rw [r₁Val_def, liftVec_real]; linarith
  have hr1_dot : r₁Val obs ⬝ᵥ (r₁Val obs ⨯₃ (r₂Val obs x - obs.q₂)) = 0 := dot_self_cross _ _
  have hrhs : x varRho2 * ((muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ (obs.r₁ ⨯₃ obs.erho₂)) =
      (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ (r₁Val obs ⨯₃ (r₂Val obs x - obs.q₂)) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hcross]
  rw [phi5_def, hq6, hrhs, muL₁Val_def, muL₂TildeVal_def, scaledLaplaceLenz_def,
    scaledLaplaceLenz_def, hz2]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hr1_dot]; ring

/-- Equivalence `\boldsymbol{\Phi} = \mathbf{0} \iff \mathbf{c}_1 = \mathbf{c}_2 \land
\mathfrak{q}_5 = \mathfrak{q}_6 = 0` when `\rho_2 \neq 0` and
`\mathcal{E}_1 = \widetilde{\mathcal{E}}_2`. -/
theorem phi_eq_zero_iff_c_q5_q6 (obs : MixedObservation) (x : Fin 6 → ℝ) (hρ₂ : x varRho2 ≠ 0)
    (hE : E₁Val obs x = E₂TildeVal obs x) :
    (c₁Val obs x - c₂Val obs x = 0 ∧
      phi4 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0 ∧
      phi5 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0) ↔
    (c₁Val obs x = c₂Val obs x ∧ aeval x (q5Poly obs) = 0 ∧ aeval x (q6Poly obs) = 0) := by
  rw [sub_eq_zero, phi4_eq_rho2_mul_q5, phi5_eq_rho2_mul_q6 obs x hE,
    mul_eq_zero, mul_eq_zero, or_iff_right hρ₂, or_iff_right hρ₂]

/-! ### Hat Map and All 12 Jacobian Blocks -/

/-- Hat map `\mathbf{u} \mapsto \widehat{\mathbf{u}} \in \mathfrak{so}(3)` via
`TauCeti.crossProductMatrix`. -/
def hatMatrix (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ u
lemma hatMatrix_def (u : Fin 3 → ℝ) : hatMatrix u = TauCeti.crossProductMatrix ℝ u := by rfl
@[simp] lemma hatMatrix_mulVec (u v : Fin 3 → ℝ) : hatMatrix u *ᵥ v = u ⨯₃ v := by
  rw [hatMatrix_def, TauCeti.crossProductMatrix_mulVec]
@[simp] lemma hatMatrix_transpose (u : Fin 3 → ℝ) : (hatMatrix u)ᵀ = -hatMatrix u := by
  rw [hatMatrix_def, TauCeti.transpose_crossProductMatrix]

/-- Continuous linear functional `w ↦ g ⬝ᵥ w` on `Fin 3 → ℝ`. -/
noncomputable def dotCLM (g : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ g ⬝ᵥ w
      map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun c u ↦ by simp [dotProduct_smul] }
@[simp] lemma dotCLM_apply (g w : Fin 3 → ℝ) : dotCLM g w = g ⬝ᵥ w := by rfl

private lemma dot_cross_right (a b c : Fin 3 → ℝ) : a ⬝ᵥ (b ⨯₃ c) = (a ⨯₃ b) ⬝ᵥ c := by
  rw [triple_product_permutation, triple_product_permutation, dotProduct_comm]

private lemma dot_cross_mid (a b c : Fin 3 → ℝ) : a ⬝ᵥ (b ⨯₃ c) = (c ⨯₃ a) ⬝ᵥ b := by
  rw [triple_product_permutation, dotProduct_comm]

private lemma hasFDerivAt_dot_const (a x : Fin 3 → ℝ) :
    HasFDerivAt (fun u : Fin 3 → ℝ ↦ a ⬝ᵥ u) (dotCLM a) x := (dotCLM a).hasFDerivAt

private lemma hasFDerivAt_const_dot (a x : Fin 3 → ℝ) :
    HasFDerivAt (fun u : Fin 3 → ℝ ↦ u ⬝ᵥ a) (dotCLM a) x := by
  convert hasFDerivAt_dot_const a x using 1; ext u; exact dotProduct_comm u a

private lemma hasFDerivAt_dot_self (x : Fin 3 → ℝ) :
    HasFDerivAt (fun u : Fin 3 → ℝ ↦ u ⬝ᵥ u) (dotCLM ((2 : ℝ) • x)) x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun u : Fin 3 → ℝ ↦ u i * u i)
      ((x i) • ContinuousLinearMap.proj (R := ℝ) i +
        (x i) • ContinuousLinearMap.proj (R := ℝ) i) x := fun i ↦ by
    have hi := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)
    convert hi.mul hi using 1
    · ext u; rfl
    · rfl
  convert ((hp 0).add (hp 1)).add (hp 2) using 1
  · ext u; simp [dotProduct, Fin.sum_univ_three]
  · ext h; simp [dotCLM_apply, dotProduct, Fin.sum_univ_three]; ring

private lemma hasFDerivAt_div_euclidNorm (μ : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (fun u : Fin 3 → ℝ ↦ μ / euclidNorm u)
      (dotCLM (-(μ / euclidNorm x ^ 3) • x)) x := by
  have hne : x ⬝ᵥ x ≠ 0 := (dotProduct_self_eq_zero_iff x).not.mpr hx
  have hnx : euclidNorm x ≠ 0 := (euclidNorm_ne_zero_iff x).mpr hx
  have hsq : Real.sqrt (x ⬝ᵥ x) ≠ 0 := by rw [← euclidNorm_eq_sqrt]; exact hnx
  have hs : HasDerivAt (fun t : ℝ ↦ μ * (Real.sqrt t)⁻¹)
      (μ * (-(1 / (2 * Real.sqrt (x ⬝ᵥ x))) / Real.sqrt (x ⬝ᵥ x) ^ 2)) (x ⬝ᵥ x) :=
    (((hasDerivAt_id (x ⬝ᵥ x)).sqrt hne).inv hsq).const_mul μ
  convert hs.comp_hasFDerivAt (f := fun u : Fin 3 → ℝ ↦ u ⬝ᵥ u) x (hasFDerivAt_dot_self x) using 1
  · ext u; simp [Function.comp_apply, euclidNorm_eq_sqrt, div_eq_mul_inv]
  · ext h
    simp only [dotCLM_apply, smul_apply, smul_eq_mul, smul_dotProduct, ← euclidNorm_eq_sqrt]
    field_simp [hnx]

/-! #### Blocks 1–4: Fréchet Derivatives of `\mathbf{c}_1 - \mathbf{c}_2` -/

/-- Partial Fréchet derivative
`\partial(\mathbf{c}_1 - \mathbf{c}_2)/\partial\mathbf{r}_1 = -\widehat{\dot{\mathbf{r}}_1}`. -/
theorem hasFDerivAt_angmom_diff_r1 (r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun r ↦ angularMomentum r v₁ - angularMomentum r₂ v₂)
      (-hatMatrix v₁).mulVecLin.toContinuousLinearMap r₁ := by
  convert (-hatMatrix v₁).mulVecLin.toContinuousLinearMap.hasFDerivAt.sub_const
    (angularMomentum r₂ v₂) using 1
  ext r i; simp [angularMomentum_def, hatMatrix_mulVec, cross_anticomm]

/-- Partial Fréchet derivative
`\partial(\mathbf{c}_1 - \mathbf{c}_2)/\partial\dot{\mathbf{r}}_1 = \widehat{\mathbf{r}_1}`. -/
theorem hasFDerivAt_angmom_diff_v1 (r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ angularMomentum r₁ v - angularMomentum r₂ v₂)
      (hatMatrix r₁).mulVecLin.toContinuousLinearMap v₁ := by
  convert (hatMatrix r₁).mulVecLin.toContinuousLinearMap.hasFDerivAt.sub_const
    (angularMomentum r₂ v₂) using 1
  ext v i; simp [angularMomentum_def, hatMatrix_mulVec]

/-- Partial Fréchet derivative
`\partial(\mathbf{c}_1 - \mathbf{c}_2)/\partial\mathbf{r}_2 = \widehat{\dot{\mathbf{r}}_2}`. -/
theorem hasFDerivAt_angmom_diff_r2 (r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun r ↦ angularMomentum r₁ v₁ - angularMomentum r v₂)
      (hatMatrix v₂).mulVecLin.toContinuousLinearMap r₂ := by
  convert (hasFDerivAt_const (angularMomentum r₁ v₁) r₂).add
    (hatMatrix v₂).mulVecLin.toContinuousLinearMap.hasFDerivAt using 1
  · ext r i
    simp only [Pi.add_apply, angularMomentum_def, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, hatMatrix_mulVec]
    rw [← cross_anticomm r v₂, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]
  · simp

/-- Partial Fréchet derivative
`\partial(\mathbf{c}_1 - \mathbf{c}_2)/\partial\dot{\mathbf{r}}_2 = -\widehat{\mathbf{r}_2}`. -/
theorem hasFDerivAt_angmom_diff_v2 (r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ angularMomentum r₁ v₁ - angularMomentum r₂ v)
      (-hatMatrix r₂).mulVecLin.toContinuousLinearMap v₂ := by
  convert (hasFDerivAt_const (angularMomentum r₁ v₁) v₂).add
    (-hatMatrix r₂).mulVecLin.toContinuousLinearMap.hasFDerivAt using 1
  · ext v i
    simp only [Pi.add_apply, Pi.sub_apply, angularMomentum_def,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.neg_mulVec,
      hatMatrix_mulVec, Pi.neg_apply, sub_eq_add_neg]
  · simp

/-! #### Blocks 5–8: Gradients of `\Phi_4` -/

/-- Gradient `\partial\Phi_4/\partial\mathbf{r}_1`. -/
noncomputable def gradPhi4R1 (μ : ℝ) (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) • (q₂ ⨯₃ r₂) - (v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) • v₁ +
    (μ / euclidNorm r₁ ^ 3 * (r₁ ⬝ᵥ (q₂ ⨯₃ r₂))) • r₁
/-- Gradient `\partial\Phi_4/\partial\dot{\mathbf{r}}_1`. -/
def gradPhi4V1 (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 * (r₁ ⬝ᵥ (q₂ ⨯₃ r₂))) • v₁ - (v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) • r₁ - (v₁ ⬝ᵥ r₁) • (q₂ ⨯₃ r₂)
/-- Gradient `\partial\Phi_4/\partial\mathbf{r}_2`. -/
noncomputable def gradPhi4R2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (v₂ ⬝ᵥ (q₂ ⨯₃ r₂)) • v₂ +
    ((v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) • r₁ - (v₁ ⬝ᵥ r₁) • v₁ + (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ q₂
/-- Gradient `\partial\Phi_4/\partial\dot{\mathbf{r}}_2`. -/
def gradPhi4V2 (q₂ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (v₂ ⬝ᵥ (q₂ ⨯₃ r₂)) • r₂ + (v₂ ⬝ᵥ r₂) • (q₂ ⨯₃ r₂)

lemma gradPhi4R1_def (μ : ℝ) (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) :
    gradPhi4R1 μ q₂ r₁ v₁ r₂ = (v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) • (q₂ ⨯₃ r₂) -
      (v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) • v₁ + (μ / euclidNorm r₁ ^ 3 * (r₁ ⬝ᵥ (q₂ ⨯₃ r₂))) • r₁ := by rfl
lemma gradPhi4V1_def (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) :
    gradPhi4V1 q₂ r₁ v₁ r₂ = (2 * (r₁ ⬝ᵥ (q₂ ⨯₃ r₂))) • v₁ -
      (v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) • r₁ - (v₁ ⬝ᵥ r₁) • (q₂ ⨯₃ r₂) := by rfl
lemma gradPhi4R2_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    gradPhi4R2 μ q₂ r₁ v₁ r₂ v₂ = (v₂ ⬝ᵥ (q₂ ⨯₃ r₂)) • v₂ +
      ((v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) • r₁ - (v₁ ⬝ᵥ r₁) • v₁ + (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ q₂ := by rfl
lemma gradPhi4V2_def (q₂ r₂ v₂ : Fin 3 → ℝ) :
    gradPhi4V2 q₂ r₂ v₂ = (v₂ ⬝ᵥ (q₂ ⨯₃ r₂)) • r₂ + (v₂ ⬝ᵥ r₂) • (q₂ ⨯₃ r₂) := by rfl

private lemma phi4_expand (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    phi4 μ q₂ r₁ v₁ r₂ v₂ =
      (v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) * (r₁ ⬝ᵥ (q₂ ⨯₃ r₂)) -
        (v₁ ⬝ᵥ r₁) * (v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) + (v₂ ⬝ᵥ r₂) * (v₂ ⬝ᵥ (q₂ ⨯₃ r₂)) := by
  rw [phi4_def, scaledLaplaceLenz_def]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Partial Fréchet derivative `\partial\Phi_4/\partial\mathbf{r}_1`. -/
theorem hasFDerivAt_phi4_r1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) (hr₁ : r₁ ≠ 0) :
    HasFDerivAt (fun r ↦ phi4 μ q₂ r v₁ r₂ v₂) (dotCLM (gradPhi4R1 μ q₂ r₁ v₁ r₂)) r₁ := by
  have h1 := ((hasFDerivAt_const (v₁ ⬝ᵥ v₁) r₁).sub (hasFDerivAt_div_euclidNorm μ hr₁)).mul
    (hasFDerivAt_const_dot (q₂ ⨯₃ r₂) r₁)
  have h2 := (hasFDerivAt_dot_const v₁ r₁).mul_const (v₁ ⬝ᵥ (q₂ ⨯₃ r₂))
  convert (h1.sub h2).add_const ((v₂ ⬝ᵥ r₂) * (v₂ ⬝ᵥ (q₂ ⨯₃ r₂))) using 1
  · ext r; simp only [phi4_expand, Pi.sub_apply, Pi.mul_apply]
  · ext h; simp only [gradPhi4R1_def, dotCLM_apply, Pi.sub_apply, sub_apply, add_apply,
      smul_apply, zero_apply, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- Partial Fréchet derivative `\partial\Phi_4/\partial\dot{\mathbf{r}}_1`. -/
theorem hasFDerivAt_phi4_v1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ phi4 μ q₂ r₁ v r₂ v₂) (dotCLM (gradPhi4V1 q₂ r₁ v₁ r₂)) v₁ := by
  have h1 := ((hasFDerivAt_dot_self v₁).sub_const (μ / euclidNorm r₁)).mul_const (r₁ ⬝ᵥ (q₂ ⨯₃ r₂))
  have h2 := (hasFDerivAt_const_dot r₁ v₁).mul (hasFDerivAt_const_dot (q₂ ⨯₃ r₂) v₁)
  convert (h1.sub h2).add_const ((v₂ ⬝ᵥ r₂) * (v₂ ⬝ᵥ (q₂ ⨯₃ r₂))) using 1
  · ext v; simp only [phi4_expand, Pi.sub_apply, Pi.mul_apply]
  · ext h; simp only [gradPhi4V1_def, dotCLM_apply, sub_apply, add_apply, smul_apply,
      sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- Partial Fréchet derivative `\partial\Phi_4/\partial\mathbf{r}_2`. -/
theorem hasFDerivAt_phi4_r2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun r ↦ phi4 μ q₂ r₁ v₁ r v₂) (dotCLM (gradPhi4R2 μ q₂ r₁ v₁ r₂ v₂)) r₂ := by
  have h1 := hasFDerivAt_dot_const
    (((v₁ ⬝ᵥ v₁ - μ / euclidNorm r₁) • r₁ - (v₁ ⬝ᵥ r₁) • v₁) ⨯₃ q₂) r₂
  have h2 := (hasFDerivAt_dot_const v₂ r₂).mul (hasFDerivAt_dot_const (v₂ ⨯₃ q₂) r₂)
  convert h1.add h2 using 1
  · ext r
    rw [phi4_def, scaledLaplaceLenz_def, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dot_cross_right, dot_cross_right]
    simp only [Pi.add_apply, Pi.mul_apply]
  · ext h
    simp only [gradPhi4R2_def, dotCLM_apply, add_apply, smul_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← dot_cross_right v₂ q₂ r₂]; ring

/-- Partial Fréchet derivative `\partial\Phi_4/\partial\dot{\mathbf{r}}_2`. -/
theorem hasFDerivAt_phi4_v2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ phi4 μ q₂ r₁ v₁ r₂ v) (dotCLM (gradPhi4V2 q₂ r₂ v₂)) v₂ := by
  have h1 := (hasFDerivAt_const_dot r₂ v₂).mul (hasFDerivAt_const_dot (q₂ ⨯₃ r₂) v₂)
  convert (hasFDerivAt_const
    (scaledLaplaceLenz (μ / euclidNorm r₁) r₁ v₁ ⬝ᵥ (q₂ ⨯₃ r₂)) v₂).add h1 using 1
  · ext v; simp only [phi4_def, Pi.add_apply, Pi.mul_apply, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  · ext h; simp only [gradPhi4V2_def, dotCLM_apply, add_apply, smul_apply, zero_add,
      add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-! #### Blocks 9–12: Gradients of `\Phi_5` -/

/-- Gradient `\partial\Phi_5/\partial\mathbf{r}_1` (with corrected sign of `\mathcal{E}_1`). -/
noncomputable def gradPhi5R1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ - (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)))) • r₁ +
    (r₂ - q₂) ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
      ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
      (v₂ ⬝ᵥ r₂) • v₂)
/-- Gradient `\partial\Phi_5/\partial\dot{\mathbf{r}}_1` (with corrected third-term sign). -/
def gradPhi5V1 (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₁ - (v₁ ⬝ᵥ r₁) • (r₁ ⨯₃ (r₂ - q₂)) -
    (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁
/-- Gradient `\partial\Phi_5/\partial\mathbf{r}_2`. -/
noncomputable def gradPhi5R2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • (r₁ ⨯₃ (r₂ - q₂)) +
    (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₂ +
    (-(v₁ ⬝ᵥ r₁) • v₁ -
      ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
      (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ r₁
/-- Gradient `\partial\Phi_5/\partial\dot{\mathbf{r}}_2`. -/
def gradPhi5V2 (q₂ r₁ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₂ + (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₂ +
    (v₂ ⬝ᵥ r₂) • (r₁ ⨯₃ (r₂ - q₂))

lemma gradPhi5R1_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    gradPhi5R1 μ q₂ r₁ v₁ r₂ v₂ = -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ -
      (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)))) • r₁ +
      (r₂ - q₂) ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
        (v₂ ⬝ᵥ r₂) • v₂) := by rfl
lemma gradPhi5V1_def (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) :
    gradPhi5V1 q₂ r₁ v₁ r₂ = -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₁ -
      (v₁ ⬝ᵥ r₁) • (r₁ ⨯₃ (r₂ - q₂)) - (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ := by rfl
lemma gradPhi5R2_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    gradPhi5R2 μ q₂ r₁ v₁ r₂ v₂ =
      -((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • (r₁ ⨯₃ (r₂ - q₂)) +
        (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₂ +
        (-(v₁ ⬝ᵥ r₁) • v₁ -
          ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
          (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ r₁ := by rfl
lemma gradPhi5V2_def (q₂ r₁ r₂ v₂ : Fin 3 → ℝ) :
    gradPhi5V2 q₂ r₁ r₂ v₂ = -(r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₂ +
      (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₂ + (v₂ ⬝ᵥ r₂) • (r₁ ⨯₃ (r₂ - q₂)) := by rfl

private lemma phi5_expand (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    phi5 μ q₂ r₁ v₁ r₂ v₂ =
      -(v₁ ⬝ᵥ r₁) * (v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) *
          (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) + (v₂ ⬝ᵥ r₂) * (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) := by
  rw [phi5_def, keplerEnergy_def]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- Partial Fréchet derivative `\partial\Phi_5/\partial\mathbf{r}_1` (with corrected sign of
`\mathcal{E}_1`). -/
theorem hasFDerivAt_phi5_r1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) (hr₁ : r₁ ≠ 0) :
    HasFDerivAt (fun r ↦ phi5 μ q₂ r v₁ r₂ v₂) (dotCLM (gradPhi5R1 μ q₂ r₁ v₁ r₂ v₂)) r₁ := by
  let d : Fin 3 → ℝ := r₂ - q₂
  have h1 := ((hasFDerivAt_dot_const v₁ r₁).neg).mul (hasFDerivAt_dot_const (d ⨯₃ v₁) r₁)
  have h2 := ((hasFDerivAt_const ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁)) r₁).sub
    (hasFDerivAt_div_euclidNorm μ hr₁)).mul (hasFDerivAt_dot_const (d ⨯₃ r₂) r₁)
  have h3 := (hasFDerivAt_dot_const (d ⨯₃ v₂) r₁).const_mul (v₂ ⬝ᵥ r₂)
  convert (h1.sub h2).add h3 using 1
  · ext r; simp only [phi5_expand, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, d,
      dot_cross_mid]
  · ext h
    have hcr : d ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
        (v₂ ⬝ᵥ r₂) • v₂) = (-(v₁ ⬝ᵥ r₁)) • (d ⨯₃ v₁) -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • (d ⨯₃ r₂) +
        (v₂ ⬝ᵥ r₂) • (d ⨯₃ v₂) := by rw [map_add, map_sub, map_smul, map_smul, map_smul]
    rw [gradPhi5R1_def, dotCLM_apply]
    change (-(v₁ ⬝ᵥ (r₁ ⨯₃ d)) • v₁ - (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ d))) • r₁ +
      d ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁) • r₂ +
        (v₂ ⬝ᵥ r₂) • v₂)) ⬝ᵥ h = _
    rw [hcr]
    simp only [add_apply, sub_apply, smul_apply, neg_apply, zero_apply, Pi.sub_apply,
      Pi.neg_apply, dotCLM_apply, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      ← dot_cross_mid _ r₁ d]; ring

/-- Partial Fréchet derivative `\partial\Phi_5/\partial\dot{\mathbf{r}}_1` (with corrected sign
on the third term). -/
theorem hasFDerivAt_phi5_v1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ phi5 μ q₂ r₁ v r₂ v₂) (dotCLM (gradPhi5V1 q₂ r₁ v₁ r₂)) v₁ := by
  let w₅ : Fin 3 → ℝ := r₁ ⨯₃ (r₂ - q₂)
  have h1 := ((hasFDerivAt_const_dot r₁ v₁).neg).mul (hasFDerivAt_const_dot w₅ v₁)
  have h2 := (((hasFDerivAt_const ((1 / 2) * (v₂ ⬝ᵥ v₂)) v₁).add
    ((hasFDerivAt_dot_self v₁).const_mul (1 / 2 : ℝ))).sub_const (μ / euclidNorm r₁)).mul_const
    (r₂ ⬝ᵥ w₅)
  convert (h1.sub h2).add_const ((v₂ ⬝ᵥ r₂) * (v₂ ⬝ᵥ w₅)) using 1
  · ext v; simp only [phi5_expand, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, w₅]
  · ext h; simp only [gradPhi5V1_def, dotCLM_apply, add_apply, sub_apply, smul_apply, neg_apply,
      zero_apply, Pi.neg_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul, w₅]; ring

/-- Partial Fréchet derivative `\partial\Phi_5/\partial\mathbf{r}_2`. -/
theorem hasFDerivAt_phi5_r2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun r ↦ phi5 μ q₂ r₁ v₁ r v₂) (dotCLM (gradPhi5R2 μ q₂ r₁ v₁ r₂ v₂)) r₂ := by
  let c : ℝ := (1 / 2) * (v₂ ⬝ᵥ v₂) + (1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁
  have h1 := ((hasFDerivAt_dot_const (v₁ ⨯₃ r₁) r₂).sub_const
    (v₁ ⬝ᵥ (r₁ ⨯₃ q₂))).const_mul (-(v₁ ⬝ᵥ r₁))
  have h2 := (hasFDerivAt_dot_const (-(r₁ ⨯₃ q₂)) r₂).const_mul c
  have h3 := (hasFDerivAt_dot_const v₂ r₂).mul
    ((hasFDerivAt_dot_const (v₂ ⨯₃ r₁) r₂).sub_const (v₂ ⬝ᵥ (r₁ ⨯₃ q₂)))
  convert (h1.sub h2).add h3 using 1
  · ext r
    have ht : ∀ a : Fin 3 → ℝ, a ⬝ᵥ (r₁ ⨯₃ (r - q₂)) = (a ⨯₃ r₁) ⬝ᵥ r - a ⬝ᵥ (r₁ ⨯₃ q₂) :=
      fun a ↦ by rw [map_sub, dotProduct_sub, dot_cross_right]
    have htr : r ⬝ᵥ (r₁ ⨯₃ (r - q₂)) = (-(r₁ ⨯₃ q₂)) ⬝ᵥ r := by
      rw [map_sub, dotProduct_sub, dot_cross_self, zero_sub, neg_dotProduct, dotProduct_comm]
    rw [phi5_expand, ht v₁, ht v₂, htr]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, c]
  · ext h
    have ht2 : (v₂ ⨯₃ r₁) ⬝ᵥ r₂ - v₂ ⬝ᵥ (r₁ ⨯₃ q₂) = v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)) := by
      rw [map_sub, dotProduct_sub, dot_cross_right v₂ r₁ r₂]
    have hcr_lin : (-(v₁ ⬝ᵥ r₁) • v₁ - c • r₂ + (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ r₁ =
        (-(v₁ ⬝ᵥ r₁)) • (v₁ ⨯₃ r₁) - c • (r₂ ⨯₃ r₁) + (v₂ ⬝ᵥ r₂) • (v₂ ⨯₃ r₁) := by
      rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    have hcr_sum : (r₂ ⨯₃ r₁) ⬝ᵥ h + (r₁ ⨯₃ (r₂ - q₂)) ⬝ᵥ h = (-(r₁ ⨯₃ q₂)) ⬝ᵥ h := by
      rw [← add_dotProduct, map_sub, ← cross_anticomm r₁ r₂]; congr 1; abel
    rw [gradPhi5R2_def, dotCLM_apply]
    change (-c • (r₁ ⨯₃ (r₂ - q₂)) + (v₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₂ +
      (-(v₁ ⬝ᵥ r₁) • v₁ - c • r₂ + (v₂ ⬝ᵥ r₂) • v₂) ⨯₃ r₁) ⬝ᵥ h = _
    rw [hcr_lin]
    simp only [add_apply, sub_apply, smul_apply, dotCLM_apply, add_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_eq_mul, ht2]
    linear_combination -c * hcr_sum

/-- Partial Fréchet derivative `\partial\Phi_5/\partial\dot{\mathbf{r}}_2`. -/
theorem hasFDerivAt_phi5_v2 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    HasFDerivAt (fun v ↦ phi5 μ q₂ r₁ v₁ r₂ v) (dotCLM (gradPhi5V2 q₂ r₁ r₂ v₂)) v₂ := by
  let w₅ : Fin 3 → ℝ := r₁ ⨯₃ (r₂ - q₂)
  have h1 := (((hasFDerivAt_dot_self v₂).const_mul (1 / 2 : ℝ)).add_const
    ((1 / 2) * (v₁ ⬝ᵥ v₁) - μ / euclidNorm r₁)).mul_const (r₂ ⬝ᵥ w₅)
  have h2 := (hasFDerivAt_const_dot r₂ v₂).mul (hasFDerivAt_const_dot w₅ v₂)
  convert ((hasFDerivAt_const (-(v₁ ⬝ᵥ r₁) * (v₁ ⬝ᵥ w₅)) v₂).sub h1).add h2 using 1
  · ext v; simp only [phi5_expand, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, w₅]; ring
  · ext h; simp only [gradPhi5V2_def, dotCLM_apply, add_apply, sub_apply, smul_apply, zero_apply,
      add_dotProduct, smul_dotProduct, smul_eq_mul, w₅]; ring

/-! #### Counterexamples to the Two Printed `\Phi_5` Gradient Signs -/

/-- Counterexample on a unit circular Keplerian orbit solving `\boldsymbol{\Phi} = \mathbf{0}`
showing that the negated-`\mathcal{E}_1` candidate expression disagrees with `gradPhi5R1`. -/
theorem gradPhi5R1_printed_ne_actual :
    let μ : ℝ := 1; let q₂ : Fin 3 → ℝ := ![0, 0, 1]
    let r₁ : Fin 3 → ℝ := ![1, 0, 0]; let v₁ : Fin 3 → ℝ := ![0, 1, 0]
    let r₂ : Fin 3 → ℝ := ![0, 1, 0]; let v₂ : Fin 3 → ℝ := ![-1, 0, 0]
    let printed : Fin 3 → ℝ :=
      -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ -
        (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)))) • r₁ +
        (r₂ - q₂) ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
          ((1 / 2) * (v₂ ⬝ᵥ v₂) - (1 / 2) * (v₁ ⬝ᵥ v₁) + μ / euclidNorm r₁) • r₂ +
          (v₂ ⬝ᵥ r₂) • v₂)
    angularMomentum r₁ v₁ = angularMomentum r₂ v₂ ∧ keplerEnergy μ r₁ v₁ = keplerEnergy μ r₂ v₂ ∧
    laplaceLenz μ r₁ v₁ = laplaceLenz μ r₂ v₂ ∧ phi4 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧
    phi5 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧ printed ≠ gradPhi5R1 μ q₂ r₁ v₁ r₂ v₂ := by
  have hn1 : euclidNorm (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
    rw [euclidNorm_eq_sqrt]; norm_num [dotProduct, Fin.sum_univ_three]
  have hn2 : euclidNorm (![0, 1, 0] : Fin 3 → ℝ) = 1 := by
    rw [euclidNorm_eq_sqrt]; norm_num [dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [angularMomentum_def, cross_apply]
  · simp [keplerEnergy_def, hn1, hn2, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> norm_num [laplaceLenz_def, angularMomentum_def, hn1, hn2, cross_apply]
  · norm_num [phi4_def, scaledLaplaceLenz_def, hn1, dotProduct, Fin.sum_univ_three, cross_apply]
  · norm_num [phi5_def, keplerEnergy_def, hn1, dotProduct, Fin.sum_univ_three, cross_apply]
  · intro heq; have h0 := congr_fun heq 0
    norm_num [gradPhi5R1_def, hn1, dotProduct, Fin.sum_univ_three, cross_apply] at h0

/-- Counterexample on the same unit circular Keplerian orbit showing that the positive-third-term
candidate expression disagrees with `gradPhi5V1`. -/
theorem gradPhi5V1_printed_ne_actual :
    let q₂ : Fin 3 → ℝ := ![0, 0, 1]; let r₁ : Fin 3 → ℝ := ![1, 0, 0]
    let v₁ : Fin 3 → ℝ := ![0, 1, 0]; let r₂ : Fin 3 → ℝ := ![0, 1, 0]
    let printed : Fin 3 → ℝ :=
      -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₁ - (v₁ ⬝ᵥ r₁) • (r₁ ⨯₃ (r₂ - q₂)) +
        (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁
    printed ≠ gradPhi5V1 q₂ r₁ v₁ r₂ := by
  dsimp only; intro heq; have h1 := congr_fun heq 1
  norm_num [gradPhi5V1_def, dotProduct, Fin.sum_univ_three, cross_apply] at h1

/-! ### Covariance Matrices, Implicit Function Theorem, and `\chi_3^2` Penalty -/

/-- The 3-cycle `(2 3 4)` on `Fin 6` defining the coordinate reordering `M`. -/
def permM : Equiv.Perm (Fin 6) := Equiv.swap (2 : Fin 6) 3 * Equiv.swap 3 4
/-- Permutation matrix `M \in \mathrm{SO}(6)` reordering `(\alpha_1, \delta_1, \rho_1,
\dot{\alpha}_1, \dot{\delta}_1, \dot{\rho}_1)`. -/
def permMatM : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦ if permM i = j then 1 else 0
lemma permM_def : permM = Equiv.swap (2 : Fin 6) 3 * Equiv.swap 3 4 := by rfl
lemma permMatM_def : permMatM = Matrix.of fun i j ↦ if permM i = j then 1 else 0 := by rfl

private lemma permM_val :
    permM 0 = 0 ∧ permM 1 = 1 ∧ permM 2 = 3 ∧ permM 3 = 4 ∧ permM 4 = 2 ∧ permM 5 = 5 := by decide

/-- Action of `M` on `(\alpha_1, \delta_1, \rho_1, \dot{\alpha}_1, \dot{\delta}_1,
\dot{\rho}_1)`. -/
theorem permMatM_mulVec (α δ ρ αdot δdot ρdot : ℝ) :
    permMatM *ᵥ ![α, δ, ρ, αdot, δdot, ρdot] = ![α, δ, αdot, δdot, ρ, ρdot] := by
  ext i; fin_cases i <;> simp [permMatM_def, permM_val, Matrix.mulVec, dotProduct]

/-- Orthogonality `M M^T = I_6` of the permutation matrix `M`. -/
theorem permMatM_mul_transpose : permMatM * permMatMᵀ = 1 := by
  ext i j; rw [permMatM_def, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, permM.injective.eq_iff]

/-- Determinant `\det(M) = 1` (even 3-cycle permutation on coordinates 2, 3, 4). -/
theorem permMatM_det : permMatM.det = 1 := by
  have hsub : permMatM = (1 : Matrix (Fin 6) (Fin 6) ℝ).submatrix permM id := by
    ext i j; simp [permMatM_def, Matrix.one_apply]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
  have hsign : Equiv.Perm.sign permM = 1 := by
    simp [permM_def, Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4)]
  simp [hsign]

/-- Orthogonality `M^T M = I_6` of the permutation matrix `M`. -/
theorem permMatM_transpose_mul : permMatMᵀ * permMatM = 1 := by
  rw [← Matrix.inv_eq_right_inv permMatM_mul_transpose]
  exact Matrix.nonsing_inv_mul permMatM (by rw [permMatM_det]; exact isUnit_one)

/-- Velocity transformation `\mathcal{V}_1 \mapsto \widetilde{\mathcal{V}}_1`. -/
noncomputable def vtilde1OfV1 (ρ₁ δ₁ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 / (ρ₁ * Real.cos δ₁), v 1 / ρ₁, v 2]
/-- Inverse velocity transformation `\widetilde{\mathcal{V}}_1 \mapsto \mathcal{V}_1`. -/
noncomputable def v1OfVtilde1 (ρ₁ δ₁ : ℝ) (vt : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ρ₁ * Real.cos δ₁ * vt 0, ρ₁ * vt 1, vt 2]
/-- Jacobian matrix `\partial\widetilde{\mathcal{V}}_1 / \partial\mathcal{V}_1 =
\mathrm{diag}(1/(\rho_1\cos\delta_1), 1/\rho_1, 1)`. -/
noncomputable def dVtilde1_dV1 (ρ₁ δ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / (ρ₁ * Real.cos δ₁), 1 / ρ₁, 1]

lemma vtilde1OfV1_def (ρ₁ δ₁ : ℝ) (v : Fin 3 → ℝ) :
    vtilde1OfV1 ρ₁ δ₁ v = ![v 0 / (ρ₁ * Real.cos δ₁), v 1 / ρ₁, v 2] := by rfl
lemma v1OfVtilde1_def (ρ₁ δ₁ : ℝ) (vt : Fin 3 → ℝ) :
    v1OfVtilde1 ρ₁ δ₁ vt = ![ρ₁ * Real.cos δ₁ * vt 0, ρ₁ * vt 1, vt 2] := by rfl
lemma dVtilde1_dV1_def (ρ₁ δ₁ : ℝ) :
    dVtilde1_dV1 ρ₁ δ₁ = Matrix.diagonal ![1 / (ρ₁ * Real.cos δ₁), 1 / ρ₁, 1] := by rfl

/-- Exact Fréchet derivative of `vtilde1OfV1`. -/
theorem hasFDerivAt_vtilde1OfV1 (ρ₁ δ₁ : ℝ) (v : Fin 3 → ℝ) :
    HasFDerivAt (vtilde1OfV1 ρ₁ δ₁) (dVtilde1_dV1 ρ₁ δ₁).mulVecLin.toContinuousLinearMap v := by
  convert (dVtilde1_dV1 ρ₁ δ₁).mulVecLin.toContinuousLinearMap.hasFDerivAt (x := v) using 1
  ext u i; fin_cases i <;>
    simp [vtilde1OfV1_def, dVtilde1_dV1_def, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- Determinant of `\partial\widetilde{\mathcal{V}}_1 / \partial\mathcal{V}_1`. -/
theorem det_dVtilde1_dV1 (ρ₁ δ₁ : ℝ) : (dVtilde1_dV1 ρ₁ δ₁).det = 1 / (ρ₁ ^ 2 * Real.cos δ₁) := by
  rw [dVtilde1_dV1_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one]; ring

/-- Invertibility of `\partial\widetilde{\mathcal{V}}_1 / \partial\mathcal{V}_1` when
`\rho_1 \neq 0` and `\cos\delta_1 \neq 0`. -/
theorem isUnit_det_dVtilde1_dV1 {ρ₁ δ₁ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hcos : Real.cos δ₁ ≠ 0) :
    IsUnit (dVtilde1_dV1 ρ₁ δ₁).det := by
  rw [det_dVtilde1_dV1]
  exact isUnit_iff_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hρ₁) hcos))

/-- Left-inverse identity `vtilde1OfV1 ∘ v1OfVtilde1 = id` when `\rho_1, \cos\delta_1 \neq 0`. -/
theorem vtilde1OfV1_v1OfVtilde1 {ρ₁ δ₁ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hcos : Real.cos δ₁ ≠ 0)
    (vt : Fin 3 → ℝ) : vtilde1OfV1 ρ₁ δ₁ (v1OfVtilde1 ρ₁ δ₁ vt) = vt := by
  ext i; fin_cases i <;>
    simp [vtilde1OfV1_def, v1OfVtilde1_def, mul_div_cancel_left₀, mul_ne_zero hρ₁ hcos, hρ₁]

/-- Right-inverse identity `v1OfVtilde1 ∘ vtilde1OfV1 = id` when `\rho_1, \cos\delta_1 \neq 0`. -/
theorem v1OfVtilde1_vtilde1OfV1 {ρ₁ δ₁ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hcos : Real.cos δ₁ ≠ 0)
    (v : Fin 3 → ℝ) : v1OfVtilde1 ρ₁ δ₁ (vtilde1OfV1 ρ₁ δ₁ v) = v := by
  ext i; fin_cases i <;>
    simp [vtilde1OfV1_def, v1OfVtilde1_def, mul_div_cancel₀, mul_ne_zero hρ₁ hcos, hρ₁]

/-- Implicit Function Theorem derivative formula `-L_S^{-1} \circ L_D` on Banach spaces. -/
theorem implicitFunction_exists_hasStrictFDerivAt
    {E_S E_D E_F : Type*}
    [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [CompleteSpace E_S]
    [NormedAddCommGroup E_D] [NormedSpace ℝ E_D] [CompleteSpace E_D]
    [NormedAddCommGroup E_F] [NormedSpace ℝ E_F] [CompleteSpace E_F]
    {Φ : E_S × E_D → E_F} {L_S : E_S ≃L[ℝ] E_F} {L_D : E_D →L[ℝ] E_F} {s₀ : E_S} {d₀ : E_D}
    (hΦ : HasStrictFDerivAt Φ (L_S.toContinuousLinearMap.coprod L_D) (s₀, d₀)) :
    ∃ S : E_D → E_S,
      S d₀ = s₀ ∧
      (∀ᶠ d in 𝓝 d₀, Φ (S d, d) = Φ (s₀, d₀)) ∧
      (∀ᶠ p : E_S × E_D in 𝓝 (s₀, d₀), Φ p = Φ (s₀, d₀) ↔ p.1 = S p.2) ∧
      HasStrictFDerivAt S (-L_S.symm.toContinuousLinearMap.comp L_D) d₀ := by
  have hcompl : IsCompl (L_S.toContinuousLinearMap.coprod L_D).ker
      (ContinuousLinearMap.snd ℝ E_S E_D).ker := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro ⟨s, d⟩ ⟨h1, h2⟩; have hd : d = 0 := h2
      simp [L_S.injective (by simpa [hd] using h1), hd]
    · rintro ⟨s, d⟩ _
      rw [show (s, d) = (-L_S.symm (L_D d), d) + (s + L_S.symm (L_D d), 0) by ext <;> simp]
      exact Submodule.add_mem_sup (by change L_S (-L_S.symm (L_D d)) + L_D d = 0; simp) rfl
  let φ : ImplicitFunctionData ℝ (E_S × E_D) E_F E_D :=
    { leftFun := Φ, leftDeriv := L_S.toContinuousLinearMap.coprod L_D
      rightFun := Prod.snd, rightDeriv := ContinuousLinearMap.snd ℝ E_S E_D
      pt := (s₀, d₀), hasStrictFDerivAt_leftFun := hΦ
      hasStrictFDerivAt_rightFun := hasStrictFDerivAt_snd
      range_leftDeriv := eq_top_iff.mpr fun y _ ↦ ⟨(L_S.symm y, 0), by simp⟩
      range_rightDeriv := eq_top_iff.mpr fun d _ ↦ ⟨(0, d), rfl⟩, isCompl_ker := hcompl }
  refine ⟨fun d ↦ (φ.implicitFunction (Φ (s₀, d₀)) d).1, ?_, ?_, ?_, ?_⟩
  · have hleft := φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
    rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply] at hleft
    dsimp only; rw [ImplicitFunctionData.implicitFunction_apply]
    exact congr_arg Prod.fst hleft
  · have hev := φ.prodFun_implicitFunction; rw [ImplicitFunctionData.prodFun_apply] at hev
    exact (hev.curry_nhds.self_of_nhds).mono fun d hd ↦ by
      rw [ImplicitFunctionData.prodFun_apply] at hd
      have hpair : ((φ.implicitFunction (Φ (s₀, d₀)) d).1, d) =
          φ.implicitFunction (Φ (s₀, d₀)) d := Prod.ext rfl (congr_arg Prod.snd hd).symm
      rw [hpair]; exact congr_arg Prod.fst hd
  · filter_upwards [φ.leftFun_eq_iff_implicitFunction,
        φ.rightFun_implicitFunction_eq_rightFun] with p hiff hright
    rw [hiff]; exact ⟨fun h ↦ congr_arg Prod.fst h.symm, fun h ↦ Prod.ext h.symm hright⟩
  · let g'inv : E_D →L[ℝ] E_S × E_D :=
      (-L_S.symm.toContinuousLinearMap.comp L_D).prod (ContinuousLinearMap.id ℝ E_D)
    simpa [g'inv] using hasStrictFDerivAt_fst.comp d₀
      (φ.hasStrictFDerivAt_implicitFunction g'inv (by ext d; rfl) (by ext d; simp [φ, g'inv]))

/-- Attribution weight matrix `W = C_{\mathcal{P}_{1,p}} - C_{\mathcal{P}_{1,p}} \Gamma_0
C_{\mathcal{P}_{1,p}}`. -/
noncomputable def chi3Weight (Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Γ₁p⁻¹ - Γ₁p⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * Γ₁p⁻¹
/-- Three-dimensional attribution penalty
`\chi_3^2 = \Delta\mathcal{P} \cdot W \Delta\mathcal{P}`. -/
noncomputable def chi3Sq (ΔP : Fin 3 → ℝ) (Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ΔP ⬝ᵥ (chi3Weight Γ₁ Γ₁p *ᵥ ΔP)
lemma chi3Weight_def (Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ) :
    chi3Weight Γ₁ Γ₁p = Γ₁p⁻¹ - Γ₁p⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * Γ₁p⁻¹ := by rfl
lemma chi3Sq_def (ΔP : Fin 3 → ℝ) (Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ) :
    chi3Sq ΔP Γ₁ Γ₁p = ΔP ⬝ᵥ (chi3Weight Γ₁ Γ₁p *ᵥ ΔP) := by rfl

/-- Left-inverse identity `W (\Gamma_{\mathcal{P}_{1,p}} + \Gamma_{\mathcal{P}_1}) = I_3`. -/
theorem chi3Weight_mul_add {Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : IsUnit Γ₁.det)
    (h₁p : IsUnit Γ₁p.det) (h₀ : IsUnit (Γ₁p⁻¹ + Γ₁⁻¹).det) :
    chi3Weight Γ₁ Γ₁p * (Γ₁p + Γ₁) = 1 := by
  have hC1 : Γ₁⁻¹ * Γ₁ = 1 := Matrix.nonsing_inv_mul Γ₁ h₁
  have hC1p : Γ₁p⁻¹ * Γ₁p = 1 := Matrix.nonsing_inv_mul Γ₁p h₁p
  have hG0 : (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹) = 1 := Matrix.nonsing_inv_mul _ h₀
  have hmid : (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (1 + Γ₁p⁻¹ * Γ₁) = Γ₁ := by
    calc (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (1 + Γ₁p⁻¹ * Γ₁)
        = (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (Γ₁⁻¹ * Γ₁ + Γ₁p⁻¹ * Γ₁) := by rw [hC1]
      _ = ((Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)) * Γ₁ := by
            rw [add_comm (Γ₁⁻¹ * Γ₁), ← add_mul, Matrix.mul_assoc]
      _ = Γ₁ := by rw [hG0, Matrix.one_mul]
  rw [chi3Weight_def]
  calc (Γ₁p⁻¹ - Γ₁p⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * Γ₁p⁻¹) * (Γ₁p + Γ₁)
      = Γ₁p⁻¹ * Γ₁p - Γ₁p⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (Γ₁p⁻¹ * Γ₁p) +
          (Γ₁p⁻¹ * Γ₁ - Γ₁p⁻¹ * (Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (Γ₁p⁻¹ * Γ₁)) := by
            simp only [mul_add, sub_mul, Matrix.mul_assoc]
    _ = 1 - Γ₁p⁻¹ * ((Γ₁p⁻¹ + Γ₁⁻¹)⁻¹ * (1 + Γ₁p⁻¹ * Γ₁)) + Γ₁p⁻¹ * Γ₁ := by
            rw [hC1p, Matrix.mul_one, mul_add, mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
    _ = 1 := by rw [hmid, sub_add_cancel]

/-- Woodbury matrix identity `W = (\Gamma_{\mathcal{P}_{1,p}} + \Gamma_{\mathcal{P}_1})^{-1}`. -/
theorem chi3Weight_eq_inv_add {Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : IsUnit Γ₁.det)
    (h₁p : IsUnit Γ₁p.det) (h₀ : IsUnit (Γ₁p⁻¹ + Γ₁⁻¹).det) :
    chi3Weight Γ₁ Γ₁p = (Γ₁p + Γ₁)⁻¹ :=
  (Matrix.inv_eq_left_inv (chi3Weight_mul_add h₁ h₁p h₀)).symm

/-- Equivalent quadratic form `\chi_3^2 = \Delta\mathcal{P} \cdot
(\Gamma_{\mathcal{P}_{1,p}} + \Gamma_{\mathcal{P}_1})^{-1} \Delta\mathcal{P}`. -/
theorem chi3Sq_eq_inv_add {Γ₁ Γ₁p : Matrix (Fin 3) (Fin 3) ℝ} (h₁ : IsUnit Γ₁.det)
    (h₁p : IsUnit Γ₁p.det) (h₀ : IsUnit (Γ₁p⁻¹ + Γ₁⁻¹).det) (ΔP : Fin 3 → ℝ) :
    chi3Sq ΔP Γ₁ Γ₁p = ΔP ⬝ᵥ ((Γ₁p + Γ₁)⁻¹ *ᵥ ΔP) := by
  rw [chi3Sq_def, chi3Weight_eq_inv_add h₁ h₁p h₀]

end

end Papers.arxiv_2312_14764
