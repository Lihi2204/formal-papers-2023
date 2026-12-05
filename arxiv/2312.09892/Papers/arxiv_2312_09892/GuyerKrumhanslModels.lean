module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.WeaklyNonlocalBasic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Linear and Nonlinear Guyer--Krumhansl Heat Conductors

Formalization of Sections 6.2.1--6.2.2 and Remark 6.1 (`main.tex:1537-1640`) of Claudio Giorgi
and Federico Zullo's *Nonlinear and nonlocal models of heat conduction in continuum
thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 6.2.2: Nonlinear & Linear Guyer--Krumhansl Conductors (`main.tex:1537-1627`) -/

/-- **Cubic flux divergence identity** (`main.tex:1609`):
$\nabla_{\mathrm{R}} \cdot \big(|\mathbf{q}_{\mathrm{R}}|^2 \mathbf{q}_{\mathrm{R}}\big) =
2(\mathbf{q}_{\mathrm{R}}\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}}) \cdot \mathbf{q}_{\mathrm{R}}
+ |\mathbf{q}_{\mathrm{R}}|^2 (\nabla_{\mathrm{R}} \cdot \mathbf{q}_{\mathrm{R}})$. -/
theorem div_cubic_flux_identity {qR : Vec3 → Vec3} {X : Vec3}
    (hqR : DifferentiableAt ℝ qR X) :
    divVec3 (fun Y ↦ ⟪qR Y, qR Y⟫_ℝ • qR Y) X =
      2 * ⟪vecConvectiveGrad3 qR X, qR X⟫_ℝ + ⟪qR X, qR X⟫_ℝ * divVec3 qR X := by
  have hqi := vec_coord_diff hqR
  have hnormsq_diff := differentiableAt_inner_self_vec3 hqR
  rw [divVec3_apply]
  have hterm : ∀ j : Fin 3,
      partialScalar3 j (fun Y ↦ (⟪qR Y, qR Y⟫_ℝ • qR Y) j) X =
        2 * (vecConvectiveGrad3 qR X j * qR X j) +
          ⟪qR X, qR X⟫_ℝ * partialScalar3 j (fun Y ↦ qR Y j) X := by
    intro j
    have hfn : (fun Y ↦ (⟪qR Y, qR Y⟫_ℝ • qR Y) j) = fun Y ↦ ⟪qR Y, qR Y⟫_ℝ * qR Y j := by
      ext Y; simp
    rw [hfn, partialScalar3_mul j hnormsq_diff (hqi j), partialScalar3_inner_self_vec3 hqR j]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← divVec3_apply]; congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Extra entropy flux $\mathbf{k}_{\mathrm{R}} = -\ell^2[\mathbf{q}_{\mathrm{R}}
\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}} + 2(\nabla_{\mathrm{R}}\cdot\mathbf{q}_{\mathrm{R}})
\mathbf{q}_{\mathrm{R}}] - \delta|\mathbf{q}_{\mathrm{R}}|^2\mathbf{q}_{\mathrm{R}}$
(`main.tex:1605`). -/
noncomputable def nonlinearGKExtraFlux (ℓ δ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) : Vec3 :=
  guyerKrumhanslExtraFlux ℓ qR X - (δ * ⟪qR X, qR X⟫_ℝ) • qR X

lemma nonlinearGKExtraFlux_def (ℓ δ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) :
    nonlinearGKExtraFlux ℓ δ qR X =
      guyerKrumhanslExtraFlux ℓ qR X - (δ * ⟪qR X, qR X⟫_ℝ) • qR X := by rfl

@[simp, grind =]
lemma nonlinearGKExtraFlux_apply (ℓ δ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) (j : Fin 3) :
    nonlinearGKExtraFlux ℓ δ qR X j =
      guyerKrumhanslExtraFlux ℓ qR X j - δ * ⟪qR X, qR X⟫_ℝ * qR X j := by
  simp [nonlinearGKExtraFlux_def]

/-- Divergence of the nonlinear Guyer--Krumhansl extra entropy flux (`main.tex:1605-1610`). -/
theorem div_nonlinearGKExtraFlux (ℓ δ : ℝ) {qR : Vec3 → Vec3} {X : Vec3}
    (hqR : ContDiffAt ℝ 2 qR X) :
    divVec3 (nonlinearGKExtraFlux ℓ δ qR) X =
      -(ℓ ^ 2) * (frobeniusInner (vecGrad3 qR X) (vecGrad3 qR X) +
        2 * (divVec3 qR X) ^ 2 +
        ⟪laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X, qR X⟫_ℝ) -
      δ * (2 * ⟪vecConvectiveGrad3 qR X, qR X⟫_ℝ + ⟪qR X, qR X⟫_ℝ * divVec3 qR X) := by
  have hq1 : DifferentiableAt ℝ qR X := hqR.differentiableAt (by simp)
  have hqi := vec_coord_diff hq1
  have hdiv_diff := differentiableAt_divVec3 hqR
  have hnormsq_diff := differentiableAt_inner_self_vec3 hq1
  have hgk_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ guyerKrumhanslExtraFlux ℓ qR Y j) X := by
    intro j
    have hfn : (fun Y ↦ guyerKrumhanslExtraFlux ℓ qR Y j) =
        fun Y ↦ -(ℓ ^ 2) * (vecConvectiveGrad3 qR Y j + 2 * divVec3 qR Y * qR Y j) := by
      ext Y; simp [guyerKrumhanslExtraFlux_apply]
    rw [hfn]
    exact (differentiableAt_const (-(ℓ ^ 2))).mul
      ((differentiableAt_vecConvectiveGrad3 hqR j).add
        (((differentiableAt_const (2 : ℝ)).mul hdiv_diff).mul (hqi j)))
  have hcub_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ (⟪qR Y, qR Y⟫_ℝ • qR Y) j) X := by
    intro j
    have hfn : (fun Y ↦ (⟪qR Y, qR Y⟫_ℝ • qR Y) j) = fun Y ↦ ⟪qR Y, qR Y⟫_ℝ * qR Y j := by
      ext Y; simp
    rw [hfn]; exact hnormsq_diff.mul (hqi j)
  have hsub : divVec3 (nonlinearGKExtraFlux ℓ δ qR) X =
      divVec3 (guyerKrumhanslExtraFlux ℓ qR) X -
        δ * divVec3 (fun Y ↦ ⟪qR Y, qR Y⟫_ℝ • qR Y) X := by
    rw [divVec3_apply, divVec3_apply, divVec3_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let f1 : Vec3 → ℝ := fun Y ↦ guyerKrumhanslExtraFlux ℓ qR Y j
    let f2 : Vec3 → ℝ := fun Y ↦ δ * (⟪qR Y, qR Y⟫_ℝ • qR Y) j
    have hfn : (fun Y ↦ nonlinearGKExtraFlux ℓ δ qR Y j) = fun Y ↦ f1 Y - f2 Y := by
      ext Y; simp [f1, f2, nonlinearGKExtraFlux_apply]; ring
    have h1 := partialScalar3_sub j (f := f1) (g := f2)
      (hgk_diff j) ((differentiableAt_const δ).mul (hcub_diff j))
    have h2 := partialScalar3_smul j δ (f := fun Y ↦ (⟪qR Y, qR Y⟫_ℝ • qR Y) j) (hcub_diff j)
    dsimp only [f1, f2] at h1
    rw [hfn]; linarith
  rw [hsub, div_guyerk_extra_flux ℓ hqR, div_cubic_flux_identity hq1]

/-- **Derivation of the nonlinear Guyer--Krumhansl equation from the Representation Lemma**
(`main.tex:1600-1613`, `\eqref{eq:GrK_nl}`, `\eqref{eq:consist}`). -/
theorem nonlinear_gk_representation_derivation
    {ψ₀ ϰ κ lamSq μ ν : ℝ → ℝ} {ρR τ ℓ δ : ℝ}
    {θ : Vec3 → ℝ} {qR : Vec3 → Vec3} {qR_dot : Vec3} {X : Vec3}
    (hρR : 0 < ρR) (hτ : 0 < τ) (hθ : 0 < θ X) (hϰ : 0 < ϰ (θ X))
    (hθ_diff : DifferentiableAt ℝ θ X) (hqR_C2 : ContDiffAt ℝ 2 qR X)
    (hqR0 : qR X ≠ 0)
    (hlam : lamSq (θ X) = ℓ ^ 2 * ϰ (θ X))
    (hkap : κ (θ X) = ϰ (θ X) / θ X ^ 2)
    (hmu : μ (θ X) = 2 * δ * ϰ (θ X))
    (hnu : ν (θ X) = δ * ϰ (θ X)) :
    let ψ_q := gradScalar3 (guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ (θ X)) (qR X)
    let N := ‖ψ_q‖⁻¹ • ψ_q
    let ζ := guyerKrumhanslEntropySupply ρR ℓ ϰ (θ X) (qR X) (vecGrad3 qR X) (divVec3 qR X)
    let kR := nonlinearGKExtraFlux ℓ δ qR
    let L_GK := laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X
    let NL_GK := (2 * δ) • vecConvectiveGrad3 qR X + (δ * divVec3 qR X) • qR X
    let G := (τ⁻¹ * ϰ (θ X)) •
      (gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X + (ℓ ^ 2) • L_GK + NL_GK)
    let rhs_rep :=
      ((⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X⟫_ℝ - ρR * ζ - divVec3 kR X) *
        (θ X / (ρR * ‖ψ_q‖))) • N + matAct (1 - vecOuter N N) G
    N = ‖qR X‖⁻¹ • qR X ∧
      (qR_dot = rhs_rep ↔
        τ • qR_dot + qR X + κ (θ X) • gradScalar3 θ X =
          lamSq (θ X) • L_GK + μ (θ X) • vecConvectiveGrad3 qR X +
            (ν (θ X) * divVec3 qR X) • qR X) := by
  intro ψ_q N ζ kR L_GK NL_GK G rhs_rep
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hθne : θ X ≠ 0 := ne_of_gt hθ
  have hθsq_ne : θ X ^ 2 ≠ 0 := pow_ne_zero 2 hθne
  have hϰne : ϰ (θ X) ≠ 0 := ne_of_gt hϰ
  have hq_norm_ne : ‖qR X‖ ≠ 0 := norm_ne_zero_iff.mpr hqR0
  have hcoeff_pos : 0 < τ * θ X / (ρR * ϰ (θ X)) := div_pos (mul_pos hτ hθ) (mul_pos hρR hϰ)
  have hψ_q_eq : ψ_q = (τ * θ X / (ρR * ϰ (θ X))) • qR X := by
    have h1 := gradScalar3_guyerKrumhanslFreeEnergy ψ₀ (τ := τ) ϰ (θ := θ X) hρne (qR X)
    calc ψ_q = (ρR⁻¹ * ρR) • ψ_q := by rw [inv_mul_cancel₀ hρne, one_smul]
      _ = ρR⁻¹ • (ρR • ψ_q) := (smul_smul _ _ _).symm
      _ = ρR⁻¹ • ((τ * θ X / ϰ (θ X)) • qR X) := by rw [h1]
      _ = (τ * θ X / (ρR * ϰ (θ X))) • qR X := by
          rw [smul_smul]; congr 1; field_simp [hρne, hϰne]
  have hψ_norm : ‖ψ_q‖ = (τ * θ X / (ρR * ϰ (θ X))) * ‖qR X‖ := by
    rw [hψ_q_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hcoeff_pos)]
  have hN_eq : N = ‖qR X‖⁻¹ • qR X := by
    dsimp only [N]
    rw [hψ_norm, hψ_q_eq, smul_smul]
    congr 1; field_simp [ne_of_gt hcoeff_pos]
  have hdiv_sum : ρR * ζ + divVec3 kR X =
      ⟪qR X, (ϰ (θ X))⁻¹ • qR X⟫_ℝ - ℓ ^ 2 * ⟪L_GK, qR X⟫_ℝ - ⟪qR X, NL_GK⟫_ℝ := by
    dsimp only [ζ, kR, L_GK, NL_GK]
    rw [guyerKrumhanslEntropySupply_def, div_nonlinearGKExtraFlux ℓ δ hqR_C2,
      ← mul_assoc, mul_inv_cancel₀ hρne, one_mul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (qR X) (vecConvectiveGrad3 qR X)]
    ring
  have hrhs_eq : rhs_rep =
      τ⁻¹ • (ϰ (θ X) •
        (gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X + (ℓ ^ 2) • L_GK + NL_GK)) := by
    dsimp only [rhs_rep]
    rw [hN_eq, hψ_norm, sub_sub, hdiv_sum, matAct_sub_left, matAct_one, matAct_vecOuter]
    have hscalar_part :
        ((⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X⟫_ℝ -
            (⟪qR X, (ϰ (θ X))⁻¹ • qR X⟫_ℝ - ℓ ^ 2 * ⟪L_GK, qR X⟫_ℝ - ⟪qR X, NL_GK⟫_ℝ)) *
          (θ X / (ρR * ((τ * θ X / (ρR * ϰ (θ X))) * ‖qR X‖)))) •
        (‖qR X‖⁻¹ • qR X) =
        (τ⁻¹ * ϰ (θ X) * ‖qR X‖⁻¹ ^ 2 *
          ⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X +
            (ℓ ^ 2) • L_GK + NL_GK⟫_ℝ) • qR X := by
      have hinner_eq :
          ⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X⟫_ℝ -
            (⟪qR X, (ϰ (θ X))⁻¹ • qR X⟫_ℝ - ℓ ^ 2 * ⟪L_GK, qR X⟫_ℝ - ⟪qR X, NL_GK⟫_ℝ) =
          ⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X +
            (ℓ ^ 2) • L_GK + NL_GK⟫_ℝ := by
        rw [inner_add_right (qR X) _ NL_GK, inner_add_right (qR X) _ ((ℓ ^ 2) • L_GK),
          inner_sub_right (qR X) (gradScalar3 (fun Y ↦ (θ Y)⁻¹) X) ((ϰ (θ X))⁻¹ • qR X)]
        simp only [real_inner_smul_right, real_inner_comm (qR X) L_GK]
        ring
      rw [hinner_eq, smul_smul]; congr 1
      field_simp [hρne, hτne, hθne, hϰne, hq_norm_ne]
    have hG_proj :
        G - ⟪‖qR X‖⁻¹ • qR X, G⟫_ℝ • (‖qR X‖⁻¹ • qR X) =
        (τ⁻¹ * ϰ (θ X)) •
            (gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X + (ℓ ^ 2) • L_GK + NL_GK) -
          (τ⁻¹ * ϰ (θ X) * ‖qR X‖⁻¹ ^ 2 *
            ⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X +
              (ℓ ^ 2) • L_GK + NL_GK⟫_ℝ) • qR X := by
      dsimp only [G]
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul]
      congr 1; ring
    rw [hscalar_part, hG_proj, smul_smul]; abel
  refine ⟨hN_eq, ?_⟩
  rw [hrhs_eq, gradScalar3_inv_scalar hθ_diff hθ]
  have hclear : ∀ i : Fin 3,
      θ X ^ 2 * (ϰ (θ X) * (-((θ X ^ 2)⁻¹ * gradScalar3 θ X i) -
        (ϰ (θ X))⁻¹ * qR X i + ℓ ^ 2 * L_GK i + NL_GK i)) =
      -(ϰ (θ X) * gradScalar3 θ X i) - θ X ^ 2 * qR X i +
        θ X ^ 2 * ϰ (θ X) * (ℓ ^ 2 * L_GK i + NL_GK i) := by
    intro i
    calc _ = -(ϰ (θ X) * (θ X ^ 2 * (θ X ^ 2)⁻¹) * gradScalar3 θ X i) -
          θ X ^ 2 * (ϰ (θ X) * (ϰ (θ X))⁻¹) * qR X i +
          θ X ^ 2 * ϰ (θ X) * (ℓ ^ 2 * L_GK i + NL_GK i) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hθsq_ne, mul_inv_cancel₀ hϰne, mul_one, mul_one]
  constructor
  · intro h
    have hm := congrArg (fun v : Vec3 ↦ τ • v) h
    rw [smul_smul, mul_inv_cancel₀ hτne, one_smul] at hm
    rw [hlam, hkap, hmu, hnu]
    ext i
    have hmi := congrArg (fun z ↦ θ X ^ 2 * z) (congrArg (fun v : Vec3 ↦ v i) hm)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
      at hmi ⊢
    rw [hclear i] at hmi
    apply mul_left_cancel₀ hθsq_ne
    have hc : θ X ^ 2 * (ϰ (θ X) / θ X ^ 2) = ϰ (θ X) := mul_div_cancel₀ _ hθsq_ne
    calc θ X ^ 2 * (τ * qR_dot i + qR X i + (ϰ (θ X) / θ X ^ 2) * gradScalar3 θ X i)
        = θ X ^ 2 * (τ * qR_dot i) + θ X ^ 2 * qR X i +
            θ X ^ 2 * (ϰ (θ X) / θ X ^ 2) * gradScalar3 θ X i := by ring
      _ = (-(ϰ (θ X) * gradScalar3 θ X i) - θ X ^ 2 * qR X i +
            θ X ^ 2 * ϰ (θ X) * (ℓ ^ 2 * L_GK i + NL_GK i)) + θ X ^ 2 * qR X i +
            ϰ (θ X) * gradScalar3 θ X i := by rw [hmi, hc]
      _ = θ X ^ 2 * (ℓ ^ 2 * ϰ (θ X) * L_GK i + 2 * δ * ϰ (θ X) * vecConvectiveGrad3 qR X i +
            δ * ϰ (θ X) * divVec3 qR X * qR X i) := by
          dsimp only [NL_GK]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · intro h
    rw [hlam, hkap, hmu, hnu] at h
    ext i
    have hi := congrArg (fun z ↦ θ X ^ 2 * z) (congrArg (fun v : Vec3 ↦ v i) h)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
      at hi ⊢
    have hc : θ X ^ 2 * (ϰ (θ X) / θ X ^ 2) = ϰ (θ X) := mul_div_cancel₀ _ hθsq_ne
    have hτq : θ X ^ 2 * (τ * qR_dot i) =
        θ X ^ 2 * (ℓ ^ 2 * ϰ (θ X) * L_GK i + 2 * δ * ϰ (θ X) * vecConvectiveGrad3 qR X i +
          δ * ϰ (θ X) * divVec3 qR X * qR X i) -
        θ X ^ 2 * qR X i - ϰ (θ X) * gradScalar3 θ X i := by
      have h1 : θ X ^ 2 * (τ * qR_dot i + qR X i + (ϰ (θ X) / θ X ^ 2) * gradScalar3 θ X i) =
          θ X ^ 2 * (τ * qR_dot i) + θ X ^ 2 * qR X i +
            θ X ^ 2 * (ϰ (θ X) / θ X ^ 2) * gradScalar3 θ X i := by ring
      rw [h1, hc] at hi; linarith
    apply mul_left_cancel₀ (mul_ne_zero hτne hθsq_ne)
    calc τ * θ X ^ 2 * qR_dot i = θ X ^ 2 * (τ * qR_dot i) := by ring
      _ = θ X ^ 2 * (ℓ ^ 2 * ϰ (θ X) * L_GK i + 2 * δ * ϰ (θ X) * vecConvectiveGrad3 qR X i +
            δ * ϰ (θ X) * divVec3 qR X * qR X i) -
          θ X ^ 2 * qR X i - ϰ (θ X) * gradScalar3 θ X i := hτq
      _ = τ * τ⁻¹ * (-(ϰ (θ X) * gradScalar3 θ X i) - θ X ^ 2 * qR X i +
            θ X ^ 2 * ϰ (θ X) * (ℓ ^ 2 * L_GK i + NL_GK i)) := by
          rw [mul_inv_cancel₀ hτne, one_mul]
          dsimp only [NL_GK]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      _ = τ * θ X ^ 2 * (τ⁻¹ * (ϰ (θ X) * (-((θ X ^ 2)⁻¹ * gradScalar3 θ X i) -
            (ϰ (θ X))⁻¹ * qR X i + ℓ ^ 2 * L_GK i + NL_GK i))) := by
          have h2 := congrArg (fun z ↦ τ * τ⁻¹ * z) (hclear i).symm
          linarith [show τ * θ X ^ 2 * (τ⁻¹ * (ϰ (θ X) * (-((θ X ^ 2)⁻¹ * gradScalar3 θ X i) -
            (ϰ (θ X))⁻¹ * qR X i + ℓ ^ 2 * L_GK i + NL_GK i))) =
            τ * τ⁻¹ * (θ X ^ 2 * (ϰ (θ X) * (-((θ X ^ 2)⁻¹ * gradScalar3 θ X i) -
            (ϰ (θ X))⁻¹ * qR X i + ℓ ^ 2 * L_GK i + NL_GK i))) by ring]

/-- **Derivation of the linear Guyer--Krumhansl equation from the Representation Lemma**
(`main.tex:1570-1576`, `\eqref{eq:GrK}`, `\eqref{parameters_dep}`). -/
theorem guyer_krumhansl_representation_derivation
    {ψ₀ ϰ κ lamSq : ℝ → ℝ} {ρR τ ℓ : ℝ}
    {θ : Vec3 → ℝ} {qR : Vec3 → Vec3} {qR_dot : Vec3} {X : Vec3}
    (hρR : 0 < ρR) (hτ : 0 < τ) (hθ : 0 < θ X) (hϰ : 0 < ϰ (θ X))
    (hθ_diff : DifferentiableAt ℝ θ X) (hqR_C2 : ContDiffAt ℝ 2 qR X)
    (hqR0 : qR X ≠ 0)
    (hlam : lamSq (θ X) = ℓ ^ 2 * ϰ (θ X))
    (hkap : κ (θ X) = ϰ (θ X) / θ X ^ 2) :
    let ψ_q := gradScalar3 (guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ (θ X)) (qR X)
    let N := ‖ψ_q‖⁻¹ • ψ_q
    let ζ := guyerKrumhanslEntropySupply ρR ℓ ϰ (θ X) (qR X) (vecGrad3 qR X) (divVec3 qR X)
    let kR := guyerKrumhanslExtraFlux ℓ qR
    let L_GK := laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X
    let G := (τ⁻¹ * ϰ (θ X)) •
      (gradScalar3 (fun Y ↦ (θ Y)⁻¹) X - (ϰ (θ X))⁻¹ • qR X + (ℓ ^ 2) • L_GK)
    let rhs_rep :=
      ((⟪qR X, gradScalar3 (fun Y ↦ (θ Y)⁻¹) X⟫_ℝ - ρR * ζ - divVec3 kR X) *
        (θ X / (ρR * ‖ψ_q‖))) • N + matAct (1 - vecOuter N N) G
    N = ‖qR X‖⁻¹ • qR X ∧
      (qR_dot = rhs_rep ↔
        τ • qR_dot + qR X + κ (θ X) • gradScalar3 θ X = lamSq (θ X) • L_GK) := by
  have hk_eq : nonlinearGKExtraFlux ℓ 0 qR = guyerKrumhanslExtraFlux ℓ qR := by
    ext Y; simp [nonlinearGKExtraFlux_def]
  have h := nonlinear_gk_representation_derivation (ψ₀ := ψ₀) (ϰ := ϰ) (κ := κ) (lamSq := lamSq)
    (μ := fun _ ↦ 0) (ν := fun _ ↦ 0) (δ := 0) hρR hτ hθ hϰ hθ_diff hqR_C2 hqR0
    hlam hkap (by simp) (by simp) (qR_dot := qR_dot)
  dsimp only at h; rw [hk_eq] at h; simpa using h

/-- Boundary normal flux identity for `guyerKrumhanslExtraFlux` (`main.tex:1584`). -/
lemma guyerKrumhanslExtraFlux_inner_normal (ℓ : ℝ) (qR : Vec3 → Vec3) (X nR : Vec3) :
    ⟪guyerKrumhanslExtraFlux ℓ qR X, nR⟫_ℝ =
      -(ℓ ^ 2) * (⟪qR X, matAct (vecGrad3 qR X) nR⟫_ℝ +
        2 * divVec3 qR X * ⟪qR X, nR⟫_ℝ) := by
  rw [guyerKrumhanslExtraFlux_def, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, vecConvectiveGrad3_def, inner_matAct_left,
    Matrix.transpose_transpose]

/-- Boundary normal flux identity for `nonlinearGKExtraFlux` (`main.tex:1622-1623`). -/
lemma nonlinearGKExtraFlux_inner_normal (ℓ δ : ℝ) (qR : Vec3 → Vec3) (X nR : Vec3) :
    ⟪nonlinearGKExtraFlux ℓ δ qR X, nR⟫_ℝ =
      -(ℓ ^ 2) * (⟪qR X, matAct (vecGrad3 qR X) nR⟫_ℝ +
        2 * divVec3 qR X * ⟪qR X, nR⟫_ℝ) -
      δ * (⟪qR X, qR X⟫_ℝ * ⟪qR X, nR⟫_ℝ) := by
  rw [nonlinearGKExtraFlux_def, inner_sub_left, guyerKrumhanslExtraFlux_inner_normal,
    real_inner_smul_left]; ring

/-- Equivalence of $\mathbf{k}_{\mathrm{R}} \cdot \mathbf{n}_{\mathrm{R}} = 0$ for independent
$(\ell, \delta)$ with the two nonlinear boundary conditions `\eqref{eq:bc_GK_nl}`
(`main.tex:1622-1623`). -/
theorem nonlinearGKExtraFlux_bc_iff (qR : Vec3 → Vec3) (X nR : Vec3) :
    (∀ ℓ δ : ℝ, ⟪nonlinearGKExtraFlux ℓ δ qR X, nR⟫_ℝ = 0) ↔
      (⟪qR X, matAct (vecGrad3 qR X) nR⟫_ℝ + 2 * divVec3 qR X * ⟪qR X, nR⟫_ℝ = 0) ∧
        (⟪qR X, qR X⟫_ℝ * ⟪qR X, nR⟫_ℝ = 0) := by
  constructor
  · intro hall
    have h1 := hall 1 0; have h2 := hall 0 1
    rw [nonlinearGKExtraFlux_inner_normal] at h1 h2
    simp only [one_pow, neg_mul, one_mul, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_sub, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ ℓ δ; rw [nonlinearGKExtraFlux_inner_normal, h1, h2]; ring

/-- **Proposition 6.2** (`main.tex:1616-1625`, `\label{eq:bc_GK_nl}`): under `\eqref{eq:consist}`
with $\varkappa(\theta) > 0$, $\rho_{\mathrm{R}} > 0$, $\theta > 0$, and arbitrary $\delta \in
\mathbb{R}$, any solution of `\eqref{eq:GrK_nl}` satisfies `\eqref{eq:ine0_nl}` with
$\zeta \ge 0$. -/
theorem nonlinear_gk_thermodynamic_consistency
    {ψ₀ ϰ κ lamSq μ ν : ℝ → ℝ} {ρR τ ℓ δ : ℝ}
    {θ : Vec3 → ℝ} {qR : Vec3 → Vec3} {qR_dot : Vec3} {X : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ X) (hϰ : 0 < ϰ (θ X))
    (hqR_C2 : ContDiffAt ℝ 2 qR X)
    (hlam : lamSq (θ X) = ℓ ^ 2 * ϰ (θ X))
    (hkap : κ (θ X) = ϰ (θ X) / θ X ^ 2)
    (hmu : μ (θ X) = 2 * δ * ϰ (θ X))
    (hnu : ν (θ X) = δ * ϰ (θ X))
    (hGK_nl : τ • qR_dot + qR X + κ (θ X) • gradScalar3 θ X =
      lamSq (θ X) • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X) +
        μ (θ X) • vecConvectiveGrad3 qR X + (ν (θ X) * divVec3 qR X) • qR X) :
    let ψ_q := gradScalar3 (guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ (θ X)) (qR X)
    let ζ := guyerKrumhanslEntropySupply ρR ℓ ϰ (θ X) (qR X) (vecGrad3 qR X) (divVec3 qR X)
    let kR := nonlinearGKExtraFlux ℓ δ qR
    ρR * ⟪ψ_q, qR_dot⟫_ℝ + (θ X)⁻¹ * ⟪qR X, gradScalar3 θ X⟫_ℝ +
      θ X * divVec3 kR X = -ρR * θ X * ζ ∧
    0 ≤ ζ := by
  intro ψ_q ζ kR
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ X ≠ 0 := ne_of_gt hθ
  have hϰne : ϰ (θ X) ≠ 0 := ne_of_gt hϰ
  have hψ_grad : ρR • ψ_q = (τ * θ X / ϰ (θ X)) • qR X :=
    gradScalar3_guyerKrumhanslFreeEnergy ψ₀ ϰ (θ := θ X) hρne (qR X)
  have hτq_eq : τ • qR_dot =
      (lamSq (θ X) • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X) +
        μ (θ X) • vecConvectiveGrad3 qR X + (ν (θ X) * divVec3 qR X) • qR X) -
      qR X - κ (θ X) • gradScalar3 θ X := by rw [← hGK_nl]; abel
  have hterm1 : ρR * ⟪ψ_q, qR_dot⟫_ℝ = (θ X / ϰ (θ X)) * ⟪qR X, τ • qR_dot⟫_ℝ := by
    rw [← real_inner_smul_left, hψ_grad, real_inner_smul_left, real_inner_smul_right]; ring
  have hζ_nn := guyerKrumhanslEntropySupply_nonneg (ℓ :=
    ℓ) hρR hϰ (qR X) (vecGrad3 qR X) (divVec3 qR X)
  rw [hterm1, hτq_eq, hlam, hkap, hmu, hnu]
  dsimp only [ζ, kR]
  rw [div_nonlinearGKExtraFlux ℓ δ hqR_C2, guyerKrumhanslEntropySupply_def]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_comm (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X) (qR X),
    real_inner_comm (qR X) (vecConvectiveGrad3 qR X)]
  refine ⟨?_, by rw [← guyerKrumhanslEntropySupply_def]; exact hζ_nn⟩
  field_simp [hρne, hθne, hϰne]; ring

/-- **Proposition 6.1** (`main.tex:1582-1586`, `\label{GKcond}`): linear Guyer--Krumhansl
thermodynamic consistency as the $\delta = 0$ specialization of Proposition 6.2. -/
theorem guyer_krumhansl_thermodynamic_consistency
    {ψ₀ ϰ κ lamSq : ℝ → ℝ} {ρR τ ℓ : ℝ}
    {θ : Vec3 → ℝ} {qR : Vec3 → Vec3} {qR_dot : Vec3} {X : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ X) (hϰ : 0 < ϰ (θ X))
    (hqR_C2 : ContDiffAt ℝ 2 qR X)
    (hlam : lamSq (θ X) = ℓ ^ 2 * ϰ (θ X))
    (hkap : κ (θ X) = ϰ (θ X) / θ X ^ 2)
    (hGK : τ • qR_dot + qR X + κ (θ X) • gradScalar3 θ X =
      lamSq (θ X) • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X)) :
    let ψ_q := gradScalar3 (guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ (θ X)) (qR X)
    let ζ := guyerKrumhanslEntropySupply ρR ℓ ϰ (θ X) (qR X) (vecGrad3 qR X) (divVec3 qR X)
    let kR := guyerKrumhanslExtraFlux ℓ qR
    ρR * ⟪ψ_q, qR_dot⟫_ℝ + (θ X)⁻¹ * ⟪qR X, gradScalar3 θ X⟫_ℝ +
      θ X * divVec3 kR X = -ρR * θ X * ζ ∧
    0 ≤ ζ := by
  have hk_eq : nonlinearGKExtraFlux ℓ 0 qR = guyerKrumhanslExtraFlux ℓ qR := by
    ext Y; simp [nonlinearGKExtraFlux_def]
  have h := nonlinear_gk_thermodynamic_consistency (ψ₀ := ψ₀) (ϰ := ϰ) (κ := κ) (lamSq := lamSq)
    (μ := fun _ ↦ 0) (ν := fun _ ↦ 0) (δ := 0) hρR hθ hϰ hqR_C2 hlam hkap (by simp) (by simp)
    (by simpa using hGK)
  dsimp only at h; rwa [hk_eq] at h

/-- Weak Second Law on any 3D Gauss--Green domain $\Omega$ under Proposition 6.2's two nonlinear
boundary conditions `\eqref{eq:bc_GK_nl}` (`main.tex:1622-1623`). -/
theorem nonlinear_gk_weak_second_law
    {Ω : Set Vec3} {D : MeasureTheory.GaussGreenBundle 3}
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΩ_meas : MeasurableSet Ω)
    {ρR σ ζ : Vec3 → ℝ} {qR : Vec3 → Vec3} (ℓ δ : ℝ)
    (hkR_C1 : ContDiff ℝ 1 (nonlinearGKExtraFlux ℓ δ qR))
    (hρζ_int : IntegrableOn (fun x ↦ ρR x * ζ x) Ω volume)
    (hdecomp : ∀ x ∈ Ω, ρR x * σ x = ρR x * ζ x + divVec3 (nonlinearGKExtraFlux ℓ δ qR) x)
    (hbc_GK_nl : ∀ x ∈ D.boundarySet,
      (⟪qR x, matAct (vecGrad3 qR x) (D.outwardNormal x)⟫_ℝ +
        2 * divVec3 qR x * ⟪qR x, D.outwardNormal x⟫_ℝ = 0) ∧
      (⟪qR x, qR x⟫_ℝ * ⟪qR x, D.outwardNormal x⟫_ℝ = 0))
    (hρR : ∀ x ∈ Ω, 0 ≤ ρR x)
    (hζ : ∀ x ∈ Ω, 0 ≤ ζ x) :
    (∫ x in Ω, divVec3 (nonlinearGKExtraFlux ℓ δ qR) x ∂volume) = 0 ∧
      (∫ x in Ω, ρR x * σ x ∂volume) = (∫ x in Ω, ρR x * ζ x ∂volume) ∧
      0 ≤ ∫ x in Ω, ρR x * σ x ∂volume := by
  have hbc : ∀ x ∈ D.boundarySet,
      ⟪nonlinearGKExtraFlux ℓ δ qR x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx
    exact (nonlinearGKExtraFlux_bc_iff qR x (D.outwardNormal x)).mpr (hbc_GK_nl x hx) ℓ δ
  exact nonlocal_material_weak_second_law hD hΩ_meas hkR_C1 hρζ_int hdecomp hbc hρR hζ

/-- Weak Second Law on any 3D Gauss--Green domain $\Omega$ under Proposition 6.1's nonlinear
boundary condition `\eqref{eq:bc_GK}` (`main.tex:1584`). -/
theorem guyer_krumhansl_weak_second_law
    {Ω : Set Vec3} {D : MeasureTheory.GaussGreenBundle 3}
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΩ_meas : MeasurableSet Ω)
    {ρR σ ζ : Vec3 → ℝ} {qR : Vec3 → Vec3} (ℓ : ℝ)
    (hkR_C1 : ContDiff ℝ 1 (guyerKrumhanslExtraFlux ℓ qR))
    (hρζ_int : IntegrableOn (fun x ↦ ρR x * ζ x) Ω volume)
    (hdecomp : ∀ x ∈ Ω, ρR x * σ x = ρR x * ζ x + divVec3 (guyerKrumhanslExtraFlux ℓ qR) x)
    (hbc_GK : ∀ x ∈ D.boundarySet,
      ⟪qR x, matAct (vecGrad3 qR x) (D.outwardNormal x)⟫_ℝ +
        2 * divVec3 qR x * ⟪qR x, D.outwardNormal x⟫_ℝ = 0)
    (hρR : ∀ x ∈ Ω, 0 ≤ ρR x)
    (hζ : ∀ x ∈ Ω, 0 ≤ ζ x) :
    (∫ x in Ω, divVec3 (guyerKrumhanslExtraFlux ℓ qR) x ∂volume) = 0 ∧
      (∫ x in Ω, ρR x * σ x ∂volume) = (∫ x in Ω, ρR x * ζ x ∂volume) ∧
      0 ≤ ∫ x in Ω, ρR x * σ x ∂volume := by
  have hbc : ∀ x ∈ D.boundarySet,
      ⟪guyerKrumhanslExtraFlux ℓ qR x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx; rw [guyerKrumhanslExtraFlux_inner_normal, hbc_GK x hx, mul_zero]
  exact nonlocal_material_weak_second_law hD hΩ_meas hkR_C1 hρζ_int hdecomp hbc hρR hζ

/-- **Sufficient boundary conditions** (`main.tex:1589-1592, 1626`, `\eqref{suff_bc_GK}`):
$\mathbf{q}_{\mathrm{R}} \cdot \frac{\partial\mathbf{q}_{\mathrm{R}}}{\partial n_{\mathrm{R}}} = 0$
and $\mathbf{q}_{\mathrm{R}} \cdot \mathbf{n}_{\mathrm{R}} = 0$ imply `\eqref{eq:bc_GK}` and
`\eqref{eq:bc_GK_nl}`. -/
theorem guyer_krumhansl_sufficient_bc {qR : Vec3 → Vec3} {X nR : Vec3}
    (h_normal_deriv : ⟪qR X, matAct (vecGrad3 qR X) nR⟫_ℝ = 0)
    (h_normal_flux : ⟪qR X, nR⟫_ℝ = 0) :
    (⟪qR X, matAct (vecGrad3 qR X) nR⟫_ℝ + 2 * divVec3 qR X * ⟪qR X, nR⟫_ℝ = 0) ∧
      (⟪qR X, qR X⟫_ℝ * ⟪qR X, nR⟫_ℝ = 0) := by
  rw [h_normal_deriv, h_normal_flux]; simp

/-! ### Remark 6.1: Extended Irreversible Thermodynamics Flux Tensor (`main.tex:1628-1639`) -/

/-- Extended irreversible thermodynamics heat-flux tensor (`Remark 6.1`, `main.tex:1630`). -/
noncomputable def extendedIrrevFluxTensor (lamSq μ ν : ℝ) (q : Vec3) (G : Mat3) : Mat3 :=
  lamSq • (G + (2 * G.trace) • (1 : Mat3)) +
    ((μ / 2) * ⟪q, q⟫_ℝ) • (1 : Mat3) + ν • vecOuter q q

lemma extendedIrrevFluxTensor_def (lamSq μ ν : ℝ) (q : Vec3) (G : Mat3) :
    extendedIrrevFluxTensor lamSq μ ν q G =
      lamSq • (G + (2 * G.trace) • (1 : Mat3)) +
        ((μ / 2) * ⟪q, q⟫_ℝ) • (1 : Mat3) + ν • vecOuter q q := by rfl

@[simp, grind =]
lemma extendedIrrevFluxTensor_apply (lamSq μ ν : ℝ) (q : Vec3) (G : Mat3) (i j : Fin 3) :
    extendedIrrevFluxTensor lamSq μ ν q G i j =
      lamSq * (G i j + 2 * G.trace * (if i = j then 1 else 0)) +
        (μ / 2) * ⟪q, q⟫_ℝ * (if i = j then 1 else 0) + ν * (q i * q j) := by
  simp only [extendedIrrevFluxTensor_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    vecOuter_apply, smul_eq_mul]

/-- Spatial evaluation $\mathbf{Q}_{\mathrm{R}}(\mathbf{X}) =
\mathbf{Q}_{\mathrm{R}}(\mathbf{q}_{\mathrm{R}}(\mathbf{X}),
\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}}(\mathbf{X}))$ (`Remark 6.1`, `main.tex:1630`). -/
noncomputable def extendedIrrevFluxTensorField (lamSq μ ν : ℝ) (qR : Vec3 → Vec3)
    (X : Vec3) : Mat3 :=
  extendedIrrevFluxTensor lamSq μ ν (qR X) (vecGrad3 qR X)

lemma extendedIrrevFluxTensorField_def (lamSq μ ν : ℝ) (qR : Vec3 → Vec3) (X : Vec3) :
    extendedIrrevFluxTensorField lamSq μ ν qR X =
      extendedIrrevFluxTensor lamSq μ ν (qR X) (vecGrad3 qR X) := by rfl

/-- **Exact row-wise divergence of $\mathbf{Q}_{\mathrm{R}}$ in three dimensions**
(`Remark 6.1`, `main.tex:1630-1634`). -/
theorem divMat3_extendedIrrevFluxTensor (lamSq μ ν : ℝ) {qR : Vec3 → Vec3} {X : Vec3}
    (hqR : ContDiffAt ℝ 2 qR X) :
    divMat3 (extendedIrrevFluxTensorField lamSq μ ν qR) X =
      lamSq • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X) +
        μ • vecConvectiveGrad3 qR X +
        ν • matAct (vecGrad3 qR X) (qR X) +
        (ν * divVec3 qR X) • qR X := by
  have hq1 : DifferentiableAt ℝ qR X := hqR.differentiableAt (by simp)
  have hqi := vec_coord_diff hq1
  have hp := vec_partial_diff hqR
  have hdiv_diff := differentiableAt_divVec3 hqR
  have hnormsq_diff := differentiableAt_inner_self_vec3 hq1
  ext i
  rw [divMat3_apply]
  have hentry : ∀ j : Fin 3,
      partialScalar3 j (fun Y ↦ extendedIrrevFluxTensorField lamSq μ ν qR Y i j) X =
        lamSq * (partialScalar3 j (partialScalar3 j (fun Y ↦ qR Y i)) X +
          2 * partialScalar3 j (divVec3 qR) X * (if i = j then 1 else 0)) +
        (μ / 2) * (2 * vecConvectiveGrad3 qR X j) * (if i = j then 1 else 0) +
        ν * (partialScalar3 j (fun Y ↦ qR Y i) X * qR X j +
          qR X i * partialScalar3 j (fun Y ↦ qR Y j) X) := by
    intro j
    let f_tr : Vec3 → ℝ := fun Y ↦ 2 * divVec3 qR Y * (if i = j then 1 else 0)
    let f_lam : Vec3 → ℝ := fun Y ↦ lamSq * (partialScalar3 j (fun Z ↦ qR Z i) Y + f_tr Y)
    let f_mu : Vec3 → ℝ := fun Y ↦ (μ / 2) * ⟪qR Y, qR Y⟫_ℝ * (if i = j then 1 else 0)
    let f_lm : Vec3 → ℝ := fun Y ↦ f_lam Y + f_mu Y
    let f_nu : Vec3 → ℝ := fun Y ↦ ν * (qR Y i * qR Y j)
    have hd_tr : DifferentiableAt ℝ f_tr X :=
      ((differentiableAt_const (2 : ℝ)).mul hdiv_diff).mul (differentiableAt_const _)
    have hd_lam : DifferentiableAt ℝ f_lam X :=
      (differentiableAt_const lamSq).mul ((hp i j).add hd_tr)
    have hd_mu : DifferentiableAt ℝ f_mu X :=
      ((differentiableAt_const (μ / 2)).mul hnormsq_diff).mul (differentiableAt_const _)
    have hd_nu : DifferentiableAt ℝ f_nu X :=
      (differentiableAt_const ν).mul ((hqi i).mul (hqi j))
    have hfn : (fun Y ↦ extendedIrrevFluxTensorField lamSq μ ν qR Y i j) =
        fun Y ↦ f_lm Y + f_nu Y := by
      ext Y; simp [f_lm, f_lam, f_mu, f_nu, f_tr, extendedIrrevFluxTensorField_def,
        extendedIrrevFluxTensor_apply, trace_vecGrad3_eq_divVec3]
    have hd_tr_val : partialScalar3 j f_tr X =
        2 * partialScalar3 j (divVec3 qR) X * (if i = j then 1 else 0) := by
      have hfn2 : f_tr = fun Y ↦ (2 * (if i = j then (1 : ℝ) else 0)) * divVec3 qR Y := by
        ext Y; dsimp only [f_tr]; ring
      rw [hfn2, partialScalar3_smul j _ hdiv_diff]; ring
    have hd_mu_val : partialScalar3 j f_mu X =
        (μ / 2) * (2 * vecConvectiveGrad3 qR X j) * (if i = j then 1 else 0) := by
      have hfn3 : f_mu = fun Y ↦ ((μ / 2) * (if i = j then (1 : ℝ) else 0)) * ⟪qR Y, qR Y⟫_ℝ := by
        ext Y; dsimp only [f_mu]; ring
      rw [hfn3, partialScalar3_smul j _ hnormsq_diff, partialScalar3_inner_self_vec3 hq1 j]; ring
    have ha1 := partialScalar3_add j (f := f_lm) (g := f_nu) (hd_lam.add hd_mu) hd_nu
    have ha2 := partialScalar3_add j (f := f_lam) (g := f_mu) hd_lam hd_mu
    have hs_lam := partialScalar3_smul j lamSq
      (f := fun Z ↦ partialScalar3 j (fun W ↦ qR W i) Z + f_tr Z) ((hp i j).add hd_tr)
    have ha3 := partialScalar3_add j (f := partialScalar3 j (fun W ↦ qR W i)) (g := f_tr)
      (hp i j) hd_tr
    have hs_nu := partialScalar3_smul j ν (f := fun Y ↦ qR Y i * qR Y j) ((hqi i).mul (hqi j))
    have hm_nu := partialScalar3_mul j (f := fun Y ↦ qR Y i) (g := fun Y ↦ qR Y j) (hqi i) (hqi j)
    dsimp only [f_lm, f_lam, f_nu] at ha1 ha2 hs_lam hs_nu
    rw [hfn, ha1, ha2, hs_lam, ha3, hd_tr_val, hd_mu_val, hs_nu, hm_nu]
  simp_rw [hentry, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin 3, lamSq * (partialScalar3 j (partialScalar3 j (fun Y ↦ qR Y i)) X +
      2 * partialScalar3 j (divVec3 qR) X * (if i = j then 1 else 0))) =
      lamSq * (laplacianVec3 qR X i + 2 * gradScalar3 (divVec3 qR) X i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1
    have hkron : (∑ j : Fin 3, 2 * partialScalar3 j (divVec3 qR) X * (if i = j then 1 else 0)) =
        2 * gradScalar3 (divVec3 qR) X i := by fin_cases i <;> simp [gradScalar3_apply]
    rw [hkron]; simp [laplacianVec3_apply, laplacianScalar3_apply]
  have hs2 : (∑ j : Fin 3, (μ / 2) * (2 * vecConvectiveGrad3 qR X j) *
      (if i = j then 1 else 0)) = μ * vecConvectiveGrad3 qR X i := by
    fin_cases i <;> simp <;> ring
  have hs3 : (∑ j : Fin 3, ν * (partialScalar3 j (fun Y ↦ qR Y i) X * qR X j +
      qR X i * partialScalar3 j (fun Y ↦ qR Y j) X)) =
      ν * matAct (vecGrad3 qR X) (qR X) i + (ν * divVec3 qR X) * qR X i := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hnu_1 : (∑ j : Fin 3, partialScalar3 j (fun Y ↦ qR Y i) X * qR X j) =
        matAct (vecGrad3 qR X) (qR X) i := by simp [matAct_apply, vecGrad3_apply]
    have hnu_2 : (∑ j : Fin 3, qR X i * partialScalar3 j (fun Y ↦ qR Y j) X) =
        divVec3 qR X * qR X i := by rw [← Finset.mul_sum, ← divVec3_apply, mul_comm]
    rw [hnu_1, hnu_2]; ring
  rw [hs1, hs2, hs3]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Pointwise state-variable form $\mathbf{k}_{\mathrm{R}}(\mathbf{q}, \mathbf{G}) =
-\ell^2[\mathbf{G}^T\mathbf{q} + 2(\mathrm{tr}\,\mathbf{G})\mathbf{q}] -
\delta|\mathbf{q}|^2\mathbf{q}$ (`Remark 6.1`, `main.tex:1605, 1638`). -/
noncomputable def nonlinearGKExtraFluxPoint (ℓ δ : ℝ) (q : Vec3) (G : Mat3) : Vec3 :=
  -(ℓ ^ 2) • (matAct Gᵀ q + (2 * G.trace) • q) - (δ * ⟪q, q⟫_ℝ) • q

lemma nonlinearGKExtraFluxPoint_def (ℓ δ : ℝ) (q : Vec3) (G : Mat3) :
    nonlinearGKExtraFluxPoint ℓ δ q G =
      -(ℓ ^ 2) • (matAct Gᵀ q + (2 * G.trace) • q) - (δ * ⟪q, q⟫_ℝ) • q := by rfl

@[simp, grind =]
lemma nonlinearGKExtraFluxPoint_apply (ℓ δ : ℝ) (q : Vec3) (G : Mat3) (i : Fin 3) :
    nonlinearGKExtraFluxPoint ℓ δ q G i =
      -(ℓ ^ 2) * (∑ m : Fin 3, G m i * q m + 2 * G.trace * q i) -
        δ * ⟪q, q⟫_ℝ * q i := by
  simp [nonlinearGKExtraFluxPoint_def, matAct_apply, Matrix.transpose_apply]; ring

/-- **Exact Jacobian $-\varkappa_0 \partial_{\mathbf{q}_{\mathrm{R}}}\mathbf{k}_{\mathrm{R}}$**
(`Remark 6.1`, `main.tex:1638`). -/
theorem grad_q_nonlinearGKExtraFluxPoint (varkappa0 ℓ δ : ℝ) (q : Vec3) (G : Mat3) :
    (-varkappa0) • vecGrad3 (fun x ↦ nonlinearGKExtraFluxPoint ℓ δ x G) q =
      varkappa0 • (ℓ ^ 2 • (Gᵀ + (2 * G.trace) • (1 : Mat3)) +
        δ • (⟪q, q⟫_ℝ • (1 : Mat3) + (2 : ℝ) • vecOuter q q)) := by
  have hid : DifferentiableAt ℝ (fun x : Vec3 ↦ x) q := differentiableAt_id
  have hqi : ∀ m : Fin 3, DifferentiableAt ℝ (fun x : Vec3 ↦ x m) q :=
    fun m ↦ differentiableAt_coord3 m q
  have hnormsq_diff : DifferentiableAt ℝ (fun x : Vec3 ↦ ⟪x, x⟫_ℝ) q :=
    differentiableAt_inner_self_vec3 hid
  have hnormsq_deriv : ∀ j : Fin 3,
      partialScalar3 j (fun x : Vec3 ↦ ⟪x, x⟫_ℝ) q = 2 * q j := by
    intro j
    rw [partialScalar3_inner_self_vec3 hid j, vecConvectiveGrad3_apply]
    fin_cases j <;> simp [partialScalar3_coord]
  ext i j
  rw [Matrix.smul_apply, vecGrad3_apply, smul_eq_mul]
  let f_sum : Vec3 → ℝ := fun x ↦ ∑ m ∈ (Finset.univ : Finset (Fin 3)), G m i * x m
  let f_tr : Vec3 → ℝ := fun x ↦ 2 * G.trace * x i
  let f_lin : Vec3 → ℝ := fun x ↦ -(ℓ ^ 2) * (f_sum x + f_tr x)
  let f_cub : Vec3 → ℝ := fun x ↦ δ * (⟪x, x⟫_ℝ * x i)
  have hd_sum : DifferentiableAt ℝ f_sum q :=
    DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_const _).mul (hqi m)
  have hd_tr : DifferentiableAt ℝ f_tr q := (differentiableAt_const _).mul (hqi i)
  have hd_lin : DifferentiableAt ℝ f_lin q :=
    (differentiableAt_const _).mul (hd_sum.add hd_tr)
  have hd_cub : DifferentiableAt ℝ f_cub q :=
    (differentiableAt_const δ).mul (hnormsq_diff.mul (hqi i))
  have hfn : (fun x : Vec3 ↦ nonlinearGKExtraFluxPoint ℓ δ x G i) =
      fun x ↦ f_lin x - f_cub x := by
    ext x; simp [f_lin, f_cub, f_sum, f_tr, nonlinearGKExtraFluxPoint_apply]; ring
  have hsum_deriv : partialScalar3 j f_sum q =
      ∑ m ∈ (Finset.univ : Finset (Fin 3)), partialScalar3 j (fun x : Vec3 ↦ G m i * x m) q :=
    partialScalar3_sum Finset.univ (f := fun m (x : Vec3) ↦ G m i * x m) j
      (fun m _ ↦ (differentiableAt_const _).mul (hqi m))
  have hsub1 := partialScalar3_sub j (f := f_lin) (g := f_cub) hd_lin hd_cub
  have hsm1 := partialScalar3_smul j (-(ℓ ^ 2)) (f := fun x ↦ f_sum x + f_tr x) (hd_sum.add hd_tr)
  have had1 := partialScalar3_add j (f := f_sum) (g := f_tr) hd_sum hd_tr
  have hsm2 := partialScalar3_smul j (2 * G.trace) (f := fun x : Vec3 ↦ x i) (hqi i)
  have hsm3 := partialScalar3_smul j δ (f := fun x : Vec3 ↦ ⟪x, x⟫_ℝ * x i)
    (hnormsq_diff.mul (hqi i))
  have hmu1 := partialScalar3_mul j (f := fun x : Vec3 ↦ ⟪x, x⟫_ℝ) (g := fun x : Vec3 ↦ x i)
    hnormsq_diff (hqi i)
  dsimp only [f_lin, f_tr, f_cub] at hsub1 hsm1 hsm2 hsm3
  have hsum_coord : (∑ m : Fin 3, partialScalar3 j (fun x : Vec3 ↦ G m i * x m) q) = G j i := by
    have h1 : ∀ m : Fin 3, partialScalar3 j (fun x : Vec3 ↦ G m i * x m) q =
        G m i * (if m = j then 1 else 0) := by
      intro m; rw [partialScalar3_smul j (G m i) (hqi m), partialScalar3_coord m j q]
    simp_rw [h1]; fin_cases j <;> simp
  rw [hfn, hsub1, hsm1, had1, hsum_deriv, hsum_coord, hsm2, hsm3, hmu1,
    hnormsq_deriv j, partialScalar3_coord i j q]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply,
    vecOuter_apply, smul_eq_mul]; ring

/-- **Curl-free and linear special cases of Remark 6.1** (`main.tex:1630-1638`). -/
theorem remark_6_1_curlfree_and_linear_identities
    {lamSq μ ν varkappa0 ℓ : ℝ} {qR : Vec3 → Vec3} {X : Vec3}
    (hqR : ContDiffAt ℝ 2 qR X)
    (hsymm : (vecGrad3 qR X).IsSymm) :
    divMat3 (extendedIrrevFluxTensorField lamSq μ ν qR) X =
      lamSq • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X) +
        (μ + ν) • vecConvectiveGrad3 qR X +
        (ν * divVec3 qR X) • qR X ∧
    (-varkappa0) • vecGrad3 (fun x ↦ nonlinearGKExtraFluxPoint ℓ 0 x (vecGrad3 qR X)) (qR X) =
      extendedIrrevFluxTensor (ℓ ^ 2 * varkappa0) 0 0 (qR X) (vecGrad3 qR X) := by
  refine ⟨?_, ?_⟩
  · rw [divMat3_extendedIrrevFluxTensor lamSq μ ν hqR, add_smul]
    have hconv : matAct (vecGrad3 qR X) (qR X) = vecConvectiveGrad3 qR X := by
      rw [vecConvectiveGrad3_def, hsymm.eq]
    rw [hconv]; abel
  · rw [grad_q_nonlinearGKExtraFluxPoint, zero_smul, add_zero, hsymm.eq,
      extendedIrrevFluxTensor_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply,
      zero_div, zero_mul, zero_smul, add_zero, smul_eq_mul]; ring

/-- **Genuine 3D counterexample to Remark 6.1's divergence formula when $\nabla_{\mathrm{R}}
\times \mathbf{q}_{\mathrm{R}} \neq \mathbf{0}$ and $\nu \neq 0$** (`main.tex:1633`). -/
theorem counterexample_remark_6_1_div_non_curlfree {lamSq μ ν : ℝ} (hν : ν ≠ 0) :
    let qR : Vec3 → Vec3 := fun X ↦ WithLp.toLp 2 ![X 1, 1, 0]
    let X₀ : Vec3 := WithLp.toLp 2 ![0, 0, 0]
    divMat3 (extendedIrrevFluxTensorField lamSq μ ν qR) X₀ ≠
      lamSq • (laplacianVec3 qR X₀ + (2 : ℝ) • gradScalar3 (divVec3 qR) X₀) +
        μ • vecConvectiveGrad3 qR X₀ + (ν * divVec3 qR X₀) • qR X₀ := by
  intro qR X₀
  have hqR_smooth : ContDiff ℝ 2 qR := by
    have h1 : ContDiff ℝ 2 (fun X : Vec3 ↦ (fun i : Fin 3 ↦ (![X 1, 1, 0] i))) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      · exact contDiff_const
      · exact contDiff_const
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff.comp h1
  rw [divMat3_extendedIrrevFluxTensor lamSq μ ν (hqR_smooth.contDiffAt)]
  intro h_eq
  have h0 : (lamSq • (laplacianVec3 qR X₀ + (2 : ℝ) • gradScalar3 (divVec3 qR) X₀) +
        μ • vecConvectiveGrad3 qR X₀ +
        ν • matAct (vecGrad3 qR X₀) (qR X₀) +
        (ν * divVec3 qR X₀) • qR X₀).ofLp 0 =
      (lamSq • (laplacianVec3 qR X₀ + (2 : ℝ) • gradScalar3 (divVec3 qR) X₀) +
        μ • vecConvectiveGrad3 qR X₀ + (ν * divVec3 qR X₀) • qR X₀).ofLp 0 :=
    congrArg (fun v : Vec3 ↦ v.ofLp 0) h_eq
  have hqX₀ : qR X₀ = WithLp.toLp 2 ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [qR, X₀]
  have hgrad : vecGrad3 qR X₀ = Matrix.single 0 1 1 := by
    ext i j
    have hfn0 : (fun Y : Vec3 ↦ qR Y 0) = fun Y : Vec3 ↦ Y 1 := by ext Y; simp [qR]
    have hfn1 : (fun Y : Vec3 ↦ qR Y 1) = fun _ : Vec3 ↦ (1 : ℝ) := by ext Y; simp [qR]
    have hfn2 : (fun Y : Vec3 ↦ qR Y 2) = fun _ : Vec3 ↦ (0 : ℝ) := by ext Y; simp [qR]
    fin_cases i <;> fin_cases j <;>
      simp [vecGrad3_apply, hfn0, hfn1, hfn2, partialScalar3_coord, partialScalar3_const]
  have hact0 : (matAct (vecGrad3 qR X₀) (qR X₀)).ofLp 0 = 1 := by
    rw [hgrad, hqX₀, matAct_apply]; simp [Matrix.single_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hact0, mul_one] at h0
  have hν0 : ν = 0 := by linear_combination h0
  exact hν hν0

/-- **Genuine 3D counterexample to Remark 6.1's identity $\mathbf{Q}_{\mathrm{R}} =
-\varkappa_0 \partial_{\mathbf{q}_{\mathrm{R}}}\mathbf{k}_{\mathrm{R}}$** (`main.tex:1636-1638`). -/
theorem counterexample_remark_6_1_deriv_qR :
    let q₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let G₀ : Mat3 := 0
    ((-1 : ℝ) • vecGrad3 (fun x ↦ nonlinearGKExtraFluxPoint 1 1 x G₀) q₀) ≠
      extendedIrrevFluxTensor 1 2 1 q₀ G₀ := by
  intro q₀ G₀ h_eq
  rw [grad_q_nonlinearGKExtraFluxPoint] at h_eq
  have h00 := congrArg (fun M : Mat3 ↦ M 0 0) h_eq
  have hqnorm : ⟪q₀, q₀⟫_ℝ = 1 := by
    rw [inner_self_vec3_eq_sum]; simp [q₀, Fin.sum_univ_three]
  simp only [G₀, q₀, hqnorm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_zero,
    Matrix.zero_apply, Matrix.trace_zero, mul_zero, zero_smul, add_zero, zero_add,
    Matrix.one_apply, ↓reduceIte, mul_one, vecOuter_apply, Matrix.cons_val_zero,
    extendedIrrevFluxTensor_apply, smul_eq_mul] at h00
  norm_num at h00

/-- **Non-degenerate 3D witness** for `MeasureTheory.IsGaussGreenBoundaryDomain`,
`guyer_krumhansl_weak_second_law`, and `nonlinear_gk_weak_second_law`: on the unit ball
$\Omega = B(0, 1) \subset \mathbb{R}^3$, the nontrivial Poiseuille-type flux field
$\mathbf{q}_{\mathrm{R}}(\mathbf{X}) = (1 - \|\mathbf{X}\|^2) \mathbf{e}_0$ is nonzero at the
origin and vanishes pointwise on $\partial \Omega$, satisfying both `\eqref{eq:bc_GK}` and
`\eqref{eq:bc_GK_nl}`. -/
theorem nonvacuity_guyer_krumhansl_weak_second_law :
    let Ω : Set Vec3 := Metric.ball (0 : Vec3) 1
    let D : MeasureTheory.GaussGreenBundle 3 := MeasureTheory.ballGaussGreenBundle3 0 1
    let qR : Vec3 → Vec3 := fun X ↦ (1 - ⟪X, X⟫_ℝ) • EuclideanSpace.single 0 1
    MeasureTheory.IsGaussGreenBoundaryDomain Ω D ∧
      qR 0 ≠ 0 ∧
      ∀ x ∈ D.boundarySet,
        (⟪qR x, matAct (vecGrad3 qR x) (D.outwardNormal x)⟫_ℝ +
          2 * divVec3 qR x * ⟪qR x, D.outwardNormal x⟫_ℝ = 0) ∧
        (⟪qR x, qR x⟫_ℝ * ⟪qR x, D.outwardNormal x⟫_ℝ = 0) := by
  intro Ω D qR
  have hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D :=
    MeasureTheory.isGaussGreenBoundaryDomain_ball3 0 one_pos
  have hq0 : qR 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : Vec3 ↦ v 0) h0
    simp [qR] at h1
  refine ⟨hD, hq0, fun x hx ↦ ?_⟩
  have hx_fr : x ∈ frontier (Metric.ball (0 : Vec3) 1) := by
    simpa [D, MeasureTheory.ballGaussGreenBundle3_boundarySet] using hx
  have hx_sph : x ∈ Metric.sphere (0 : Vec3) 1 := Metric.frontier_ball_subset_sphere hx_fr
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx_sph
  have hqx : qR x = 0 := by
    dsimp only [qR]
    rw [real_inner_self_eq_norm_sq, hx_norm, one_pow, sub_self, zero_smul]
  rw [hqx]
  simp

end Papers.arxiv_2312_09892
