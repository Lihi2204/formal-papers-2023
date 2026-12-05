module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911,
   https://arxiv.org/abs/2304.00911. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import Papers.arxiv_2304_00911.Solitons

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Sol.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Section 5.1 (Example 1) on `TauCeti.Sol` for `arXiv:2304.00911`

Formalizes Section 5.1 (Example 1) on Thurston's 3-dimensional Lie group `TauCeti.Sol` equipped
with its para-Sasaki-like structure `solParaSasakianStructure`.

## Main declarations

- `ex1Frame`, `ex1Basis`, `contMDiff_ex1Frame`, `ex1Frame_leftInvariant`: smooth left-invariant
  global orthonormal frame `{e₀, e₁, e₂}` on `TauCeti.Sol`.
- `ex1_lieBracket_01`, `ex1_lieBracket_02`, `ex1_lieBracket_12`, `ex1_lieBrackets`: Lie bracket
  relations (`main.tex`, eq. `\label{eq33}`).
- `ex1_phi_zero`, `ex1_phi_one`, `ex1_phi_two`, `ex1_eta_zero`, `ex1_eta_one`, `ex1_eta_two`,
  `ex1_inner_eq`: paracontact metric structure on `{e₀, e₁, e₂}` (`main.tex`, eq. `\label{eq34}`).
- `ex1_covDeriv_eq`, `ex1_curvature_relations`, `ex1_ricci_eq`, `ex1_lieDerivMetric_ξ_eq`:
  Levi-Civita connection, curvature, Ricci tensor, and `(ℒ_ξ g)` (`main.tex`, eq. `\label{eq35}`).
- `ex1_genSymConn_covDeriv_eq`, `ex1_genSymConnConst_curvature_relations`,
  `ex1_genSymConnConst_ricci_eq`, `ex1_genSymConnConst_scalarCurvature`: generalized connection
  components, curvature, Ricci tensor, and scalar curvature (`main.tex`, eqs. `\label{eq36}`).
- `ex1_isParaEinsteinLike`, `ex1_thm1_consistency`, `ex1_genLieDerivMetric_ξ_eq`: para-Einstein
  parameters (`main.tex`, eq. `\label{eq39}`) and generalized `(ℒ̅_ξ g)`.
- `ex1_isParaRicciLikeSoliton_repaired`, `ex1_thm2_consistency`, `ex1_standing_hypotheses_witness`,
  `ex1_eq41_literal_counterexample`: repaired para-Ricci-like soliton constants,
  consistency with Theorems `\label{thm1}` and `\label{thm2}`, and disproof of the literal
  `\label{eq41}` formula `ν = (β - 1)(β + 3) - α²` for all `β ≠ 1`.

## Source correspondence

- Section 5.1, Example 1 (`main.tex`, `L469–546`): eqs.
  `\label{eq33}`–`\label{eq39}`, and Theorems `\label{thm1}`,
  `\label{thm2}`.

## Formalization Notes

- `main.tex:542` (eq. `\label{eq41}`): prints `ν = (β - 1)(β + 3) - α²` instead of the true
  `ν = (β - 1)(β - 3) - α²` matching Theorem `\label{thm2}` (`n = 1`, `(a, b, c) = (0, -1, 3)`).
  Repaired in `ex1_isParaRicciLikeSoliton_repaired` and disproved for all `β ≠ 1` in
  `ex1_eq41_literal_counterexample`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Real TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

section FrameAndStructure

private theorem sol_xi_coords (p : TauCeti.Sol) :
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).1 = 0 ∧
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.1 = 0 ∧
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.2) ^ 2 = 1 := by
  let S := solParaSasakianStructure
  have hric := isParaSasakian_solParaSasakianStructure.ricciTensor_ξ_right p (S.ξ p)
  rw [TauCeti.Sol.ricciTensor_eq, S.η_ξ] at hric
  have hdim : (Module.finrank ℝ (ℝ × ℝ × ℝ) : ℝ) - 1 = 2 := by
    norm_num [Module.finrank_prod]
  rw [hdim] at hric
  set v := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (S.ξ p)
  have hv3 : v.2.2 ^ 2 = 1 := by linarith
  have hinn := S.inner_ξ_ξ p
  rw [TauCeti.Sol.inner_def] at hinn
  have hexp : exp (2 * p.z) * v.1 ^ 2 + exp (-2 * p.z) * v.2.1 ^ 2 = 0 := by
    change exp (2 * p.z) * v.1 * v.1 + exp (-2 * p.z) * v.2.1 * v.2.1 + v.2.2 * v.2.2 = 1
      at hinn
    linarith
  have hpos1 : 0 < exp (2 * p.z) := exp_pos _
  have hpos2 : 0 < exp (-2 * p.z) := exp_pos _
  have hv1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  have hv2 : v.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  exact ⟨sq_eq_zero_iff.mp hv1, sq_eq_zero_iff.mp hv2, hv3⟩

private theorem sol_eta_eq (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    solParaSasakianStructure.η p u =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.2 *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2 := by
  obtain ⟨h1, h2, _⟩ := sol_xi_coords p
  rw [← solParaSasakianStructure.inner_ξ_right p u, TauCeti.Sol.inner_def, h1, h2]
  ring

private def solXiCoeff (p : TauCeti.Sol) : ℝ :=
  solParaSasakianStructure.η p (TauCeti.Sol.constantField (0, 0, 1) p)

private theorem solXiCoeff_eq (p : TauCeti.Sol) :
    solXiCoeff p =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.ξ p)).2.2 := by
  dsimp only [solXiCoeff]
  rw [sol_eta_eq, TauCeti.Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp

private theorem solXiCoeff_sq (p : TauCeti.Sol) : solXiCoeff p ^ 2 = 1 := by
  rw [solXiCoeff_eq]
  exact (sol_xi_coords p).2.2

private theorem contMDiff_solXiCoeff :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ solXiCoeff :=
  solParaSasakianStructure.contMDiff_η_apply (TauCeti.Sol.contMDiff_constantField (0, 0, 1))

private theorem mvfderiv_solXiCoeff (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) solXiCoeff p u = 0 := by
  have hcd := (contMDiff_solXiCoeff p).mdifferentiableAt (by simp)
  have hsq : (fun q ↦ solXiCoeff q * solXiCoeff q) = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    rw [← sq]
    exact solXiCoeff_sq q
  have hmul : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q ↦ solXiCoeff q * solXiCoeff q) p u =
      solXiCoeff p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) solXiCoeff p u +
        solXiCoeff p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) solXiCoeff p u := by
    rw [mvfderiv_fun_mul hcd hcd]
    rfl
  have hconst : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun _ : TauCeti.Sol ↦ (1 : ℝ)) p u = 0 := by
    rw [mvfderiv, mfderiv_const]
    simp
  rw [hsq, hconst] at hmul
  have hne : solXiCoeff p ≠ 0 := by
    intro h0
    have h1 := solXiCoeff_sq p
    rw [h0] at h1
    norm_num at h1
  have hz : (2 * solXiCoeff p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) solXiCoeff p u = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero hne)

private theorem solXiCoeff_eq_const (p : TauCeti.Sol) : solXiCoeff p = solXiCoeff 1 := by
  let f : (ℝ × ℝ × ℝ) → ℝ := solXiCoeff ∘ TauCeti.Sol.toProd.symm
  have hf_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ f := by
    refine contMDiff_solXiCoeff.comp ?_
    simpa only [TauCeti.Sol.coe_toProdDiffeomorph_symm] using
      TauCeti.Sol.toProdDiffeomorph.symm.contMDiff (n := ∞)
  have hf_diff : Differentiable ℝ f :=
    (hf_cmd.contDiff).differentiable (by simp)
  have hf_deriv : ∀ r : ℝ × ℝ × ℝ, fderiv ℝ f r = 0 := fun r ↦ by
    apply ContinuousLinearMap.ext
    intro w
    have hm : fderiv ℝ f r w =
        mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f r ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) r).symm w) := by
      rw [mvfderiv_eq_fderiv]
      rfl
    have hcomp : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f r
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) r).symm w) =
        mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) solXiCoeff (TauCeti.Sol.toProd.symm r)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol.toProd.symm r
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) r).symm w)) := by
      have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol.toProd.symm r := by
        simpa only [TauCeti.Sol.coe_toProdDiffeomorph_symm] using
          (TauCeti.Sol.toProdDiffeomorph.symm.mdifferentiable (by simp) r)
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) solXiCoeff (TauCeti.Sol.toProd.symm r) :=
        (contMDiff_solXiCoeff _).mdifferentiableAt (by simp)
      dsimp only [f]
      rw [mvfderiv, mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        mfderiv_comp_apply r hc hg]
      rfl
    rw [hm, hcomp, mvfderiv_solXiCoeff]
    simp
  have hconst := is_const_of_fderiv_eq_zero hf_diff hf_deriv
    (TauCeti.Sol.toProd p) (TauCeti.Sol.toProd 1)
  simpa [f] using hconst

private theorem sol_xi_eq_smul (p : TauCeti.Sol) :
    solParaSasakianStructure.ξ p = solXiCoeff 1 • TauCeti.Sol.constantField (0, 0, 1) p := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
  obtain ⟨h1, h2, _⟩ := sol_xi_coords p
  have h3 := (solXiCoeff_eq p).symm.trans (solXiCoeff_eq_const p)
  simp only [map_smul, TauCeti.Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem sol_phi_coord (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (solParaSasakianStructure.φ p u) =
      (solXiCoeff 1 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1,
       -(solXiCoeff 1 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1), 0) := by
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm.surjective u
  have hξu := isParaSasakian_solParaSasakianStructure.covDeriv_ξ p
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u)
  have hξ_fun : solParaSasakianStructure.ξ =
      (fun _ : TauCeti.Sol ↦ solXiCoeff 1) • TauCeti.Sol.constantField (0, 0, 1) :=
    funext sol_xi_eq_smul
  rw [← hξu, hξ_fun]
  rw [(leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).covariantDerivative_smul_section_apply
      (mdifferentiableAt_const (c := solXiCoeff 1))
      (TauCeti.Sol.mdifferentiableAt_constantField (0, 0, 1) p)
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm u),
    mvfderiv_const, zero_apply, zero_smul, add_zero, map_smul,
    TauCeti.Sol.leviCivitaConnection_const_apply]
  ext <;> simp

private theorem contMDiff_sol_z :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : TauCeti.Sol ↦ p.z) := by
  let zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have heq : (fun p : TauCeti.Sol ↦ p.z) = zL ∘ TauCeti.Sol.toProdDiffeomorph := by
    funext p
    simp [zL, TauCeti.Sol.coe_toProdDiffeomorph]
  rw [heq]
  exact zL.contDiff.contMDiff.comp (TauCeti.Sol.toProdDiffeomorph.contMDiff (n := ∞))

private theorem contMDiff_sol_exp (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : TauCeti.Sol ↦ Real.exp (a * p.z)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_sol_z)

/-- The paper's 3-dimensional left-invariant orthonormal frame `{e₀, e₁, e₂}` on `TauCeti.Sol`
for Section 5.1 (Example 1):
- `e₀ = ξ`
- `e₁ = (1 / √2) (e^{-z} ∂_x + e^{z} ∂_y)`
- `e₂ = φ(e₁)` -/
def ex1Frame (i : Fin 3) (p : TauCeti.Sol) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
  match i with
  | 0 => solParaSasakianStructure.ξ p
  | 1 =>
    (1 / Real.sqrt 2) •
      (Real.exp (-p.z) • TauCeti.Sol.constantField (1, 0, 0) p +
        Real.exp p.z • TauCeti.Sol.constantField (0, 1, 0) p)
  | 2 =>
    solParaSasakianStructure.φ p
      ((1 / Real.sqrt 2) •
        (Real.exp (-p.z) • TauCeti.Sol.constantField (1, 0, 0) p +
          Real.exp p.z • TauCeti.Sol.constantField (0, 1, 0) p))

/-- Unfolding lemma for `ex1Frame 0`. -/
theorem ex1Frame_zero (p : TauCeti.Sol) :
    ex1Frame 0 p = solParaSasakianStructure.ξ p := by
  rw [ex1Frame]

/-- Unfolding lemma for `ex1Frame 1`. -/
theorem ex1Frame_one (p : TauCeti.Sol) :
    ex1Frame 1 p =
      (1 / Real.sqrt 2) •
        (Real.exp (-p.z) • TauCeti.Sol.constantField (1, 0, 0) p +
          Real.exp p.z • TauCeti.Sol.constantField (0, 1, 0) p) := by
  rw [ex1Frame]

/-- Unfolding lemma for `ex1Frame 2`. -/
theorem ex1Frame_two (p : TauCeti.Sol) :
    ex1Frame 2 p = solParaSasakianStructure.φ p (ex1Frame 1 p) := by
  rw [ex1Frame_one, ex1Frame]

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem ex1Frame_cast_zero (p : TauCeti.Sol) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (ex1Frame 0 p) = (0, 0, solXiCoeff 1) := by
  rw [ex1Frame_zero, sol_xi_eq_smul, map_smul, TauCeti.Sol.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp

private theorem ex1Frame_cast_one (p : TauCeti.Sol) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (ex1Frame 1 p) =
      (1 / Real.sqrt 2 * Real.exp (-p.z), 1 / Real.sqrt 2 * Real.exp p.z, 0) := by
  rw [ex1Frame_one, map_smul, map_add, map_smul, map_smul, TauCeti.Sol.constantField_apply,
    TauCeti.Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp

private theorem ex1Frame_cast_two (p : TauCeti.Sol) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (ex1Frame 2 p) =
      (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z),
       -(solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z), 0) := by
  rw [ex1Frame_two, sol_phi_coord, ex1Frame_cast_one]
  ext <;> simp [div_eq_mul_inv, mul_assoc]

/-- Each vector field `ex1Frame i` (`i : Fin 3`) is smooth on `TauCeti.Sol`. -/
theorem contMDiff_ex1Frame (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% (ex1Frame i)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% (ex1Frame 1)) := by
    have hfun : (fun p : TauCeti.Sol ↦ ex1Frame 1 p) =
        (fun _ : TauCeti.Sol ↦ (1 / Real.sqrt 2 : ℝ)) •
          ((fun p : TauCeti.Sol ↦ Real.exp (-1 * p.z)) •
            TauCeti.Sol.constantField (1, 0, 0) +
          (fun p : TauCeti.Sol ↦ Real.exp (1 * p.z)) •
            TauCeti.Sol.constantField (0, 1, 0)) := by
      funext p
      change ex1Frame 1 p = (1 / Real.sqrt 2) • _
      simp [ex1Frame_one]
    have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
        (T% ((fun _ : TauCeti.Sol ↦ (1 / Real.sqrt 2 : ℝ)) •
          ((fun p : TauCeti.Sol ↦ Real.exp (-1 * p.z)) •
            TauCeti.Sol.constantField (1, 0, 0) +
          (fun p : TauCeti.Sol ↦ Real.exp (1 * p.z)) •
            TauCeti.Sol.constantField (0, 1, 0)))) :=
      contMDiff_const.smul_section
        (((contMDiff_sol_exp (-1)).smul_section
          (TauCeti.Sol.contMDiff_constantField (1, 0, 0))).add_section
          ((contMDiff_sol_exp 1).smul_section
            (TauCeti.Sol.contMDiff_constantField (0, 1, 0))))
    exact hsec.congr fun p ↦ congrArg (TotalSpace.mk' (ℝ × ℝ × ℝ) p) (congrFun hfun p)
  induction i using fin3_cases
  · exact solParaSasakianStructure.contMDiff_ξ.congr fun p ↦
      congrArg (TotalSpace.mk' (ℝ × ℝ × ℝ) p) (ex1Frame_zero p)
  · exact h1
  · exact (solParaSasakianStructure.contMDiff_φ_apply h1).congr fun p ↦
      congrArg (TotalSpace.mk' (ℝ × ℝ × ℝ) p) (ex1Frame_two p)

private theorem mdifferentiableAt_ex1Frame (i : Fin 3) (p : TauCeti.Sol) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% (ex1Frame i)) p :=
  (contMDiff_ex1Frame i p).mdifferentiableAt (by simp)

/-- Left-invariance of the frame `{e₀, e₁, e₂}` under left multiplication `q * ·` on
`TauCeti.Sol`. -/
theorem ex1Frame_leftInvariant (i : Fin 3) (q p : TauCeti.Sol) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Sol.toIsom q) p (ex1Frame i p) =
      ex1Frame i (q * p) := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let Φ := TauCeti.Sol.toIsom q
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (Real.exp (-q.z) • ContinuousLinearMap.id ℝ ℝ).prodMap
      ((Real.exp q.z • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hfun : (TauCeti.Sol.toProd ∘ Φ) ∘ TauCeti.Sol.toProd.symm =
      fun r : ℝ × ℝ × ℝ ↦ L r + (q.x, q.y, q.z) := funext fun r ↦ by
    obtain ⟨s, rfl⟩ := TauCeti.Sol.toProd.surjective r
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Φ, TauCeti.Sol.toIsom_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [L, add_comm]
  have hfd : fderiv ℝ ((TauCeti.Sol.toProd ∘ Φ) ∘ TauCeti.Sol.toProd.symm)
      (TauCeti.Sol.toProd p) = L := by
    rw [hfun]
    exact (L.hasFDerivAt.add_const (q.x, q.y, q.z)).fderiv
  have hcast := (TauCeti.Sol.fderiv_toProd_isometry_apply Φ p (ex1Frame i p)).symm
  rw [hfd] at hcast
  change tangentSpaceCastModel J (q * p) (mfderiv J J Φ p (ex1Frame i p)) = _ at hcast
  apply (tangentSpaceCastModel J (q * p)).injective
  rw [hcast]
  dsimp only [J]
  induction i using fin3_cases
  · simp [ex1Frame_cast_zero, L]
  · rw [ex1Frame_cast_one, ex1Frame_cast_one]
    ext <;> simp [L, TauCeti.Sol.z_mul, neg_add_rev, exp_add] <;> ring
  · rw [ex1Frame_cast_two, ex1Frame_cast_two]
    ext <;> simp [L, TauCeti.Sol.z_mul, neg_add_rev, exp_add] <;> ring

/-- **Section 5.1, eq. `(eq34)` (part 1)**: `φ e₀ = 0`. -/
theorem ex1_phi_zero (p : TauCeti.Sol) :
    solParaSasakianStructure.φ p (ex1Frame 0 p) = 0 := by
  rw [ex1Frame_zero, solParaSasakianStructure.φ_ξ]

/-- **Section 5.1, eq. `(eq34)` (part 2)**: `φ e₁ = e₂`. -/
theorem ex1_phi_one (p : TauCeti.Sol) :
    solParaSasakianStructure.φ p (ex1Frame 1 p) = ex1Frame 2 p :=
  (ex1Frame_two p).symm

/-- **Section 5.1, eq. `(eq34)` (part 3)**: `η e₀ = 1`. -/
theorem ex1_eta_zero (p : TauCeti.Sol) :
    solParaSasakianStructure.η p (ex1Frame 0 p) = 1 := by
  rw [ex1Frame_zero, solParaSasakianStructure.η_ξ]

/-- **Section 5.1, eq. `(eq34)` (part 4)**: `η e₁ = 0`. -/
theorem ex1_eta_one (p : TauCeti.Sol) :
    solParaSasakianStructure.η p (ex1Frame 1 p) = 0 := by
  rw [sol_eta_eq, ex1Frame_cast_one]
  simp

/-- **Section 5.1, eq. `(eq34)` (part 5)**: `η e₂ = 0`. -/
theorem ex1_eta_two (p : TauCeti.Sol) :
    solParaSasakianStructure.η p (ex1Frame 2 p) = 0 := by
  rw [ex1Frame_two, solParaSasakianStructure.η_φ]

/-- **Section 5.1, eq. `(eq34)` (part 6)**: `φ e₂ = e₁`. -/
theorem ex1_phi_two (p : TauCeti.Sol) :
    solParaSasakianStructure.φ p (ex1Frame 2 p) = ex1Frame 1 p := by
  rw [ex1Frame_two, solParaSasakianStructure.φ_apply_φ, ex1_eta_one, zero_smul, sub_zero]

/-- **Section 5.1, eq. `(eq34)` (part 7)**: orthonormality `g(e_i, e_j) = δ_{ij}`. -/
theorem ex1_inner_eq (p : TauCeti.Sol) (i j : Fin 3) :
    inner ℝ (ex1Frame i p) (ex1Frame j p) = if i = j then 1 else 0 := by
  have h11 : inner ℝ (ex1Frame 1 p) (ex1Frame 1 p) = 1 := by
    rw [TauCeti.Sol.inner_def, ex1Frame_cast_one]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : exp (2 * p.z) * (exp (-p.z) * exp (-p.z)) = 1 := by
      rw [← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    have hneg : exp (-2 * p.z) * (exp p.z * exp p.z) = 1 := by
      rw [← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    calc exp (2 * p.z) * (1 / Real.sqrt 2 * exp (-p.z)) *
            (1 / Real.sqrt 2 * exp (-p.z)) +
          exp (-2 * p.z) * (1 / Real.sqrt 2 * exp p.z) *
            (1 / Real.sqrt 2 * exp p.z) + 0 * 0
        = (1 / (Real.sqrt 2 * Real.sqrt 2)) *
            (exp (2 * p.z) * (exp (-p.z) * exp (-p.z)) +
              exp (-2 * p.z) * (exp p.z * exp p.z)) := by ring
      _ = 1 := by rw [hsq, hpos, hneg]; norm_num
  have h12 : inner ℝ (ex1Frame 1 p) (ex1Frame 2 p) = 0 := by
    rw [TauCeti.Sol.inner_def, ex1Frame_cast_one, ex1Frame_cast_two]
    have hpos : exp (2 * p.z) * exp (-p.z) * exp (-p.z) = 1 := by
      rw [← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    have hneg : exp (-2 * p.z) * exp p.z * exp p.z = 1 := by
      rw [← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    calc exp (2 * p.z) * (1 / Real.sqrt 2 * exp (-p.z)) *
            (solXiCoeff 1 / Real.sqrt 2 * exp (-p.z)) +
          exp (-2 * p.z) * (1 / Real.sqrt 2 * exp p.z) *
            (-(solXiCoeff 1 / Real.sqrt 2 * exp p.z)) + 0 * 0
        = (solXiCoeff 1 / (Real.sqrt 2 * Real.sqrt 2)) *
            (exp (2 * p.z) * exp (-p.z) * exp (-p.z) -
              exp (-2 * p.z) * exp p.z * exp p.z) := by ring
      _ = 0 := by rw [hpos, hneg]; ring
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [Fin.reduceEq, ite_true, ite_false]
  · rw [ex1Frame_zero, solParaSasakianStructure.inner_ξ_ξ]
  · rw [ex1Frame_zero, solParaSasakianStructure.inner_ξ_left, ex1_eta_one]
  · rw [ex1Frame_zero, solParaSasakianStructure.inner_ξ_left, ex1_eta_two]
  · rw [ex1Frame_zero, solParaSasakianStructure.inner_ξ_right, ex1_eta_one]
  · exact h11
  · exact h12
  · rw [ex1Frame_zero, solParaSasakianStructure.inner_ξ_right, ex1_eta_two]
  · rw [real_inner_comm, h12]
  · rw [ex1Frame_two, solParaSasakianStructure.inner_φ_φ', h11, ex1_eta_one]
    ring

/-- The frame `{ex1Frame 0 p, ex1Frame 1 p, ex1Frame 2 p}` is orthonormal at every `p`. -/
theorem orthonormal_ex1Frame (p : TauCeti.Sol) :
    Orthonormal ℝ (fun i : Fin 3 ↦ ex1Frame i p) :=
  orthonormal_iff_ite.mpr (ex1_inner_eq p)

/-- Orthonormal basis `ex1Basis p` of `T_p Sol` given by `ex1Frame · p`. -/
def ex1Basis (p : TauCeti.Sol) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  OrthonormalBasis.mk (orthonormal_ex1Frame p) <| le_of_eq <|
    ((orthonormal_ex1Frame p).linearIndependent.span_eq_top_of_card_eq_finrank <| by
      change Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℝ × ℝ)
      simp [Module.finrank_prod]).symm

/-- Coercion of `ex1Basis p` to `Fin 3 → T_p Sol`. -/
theorem ex1Basis_coe (p : TauCeti.Sol) : ⇑(ex1Basis p) = fun i ↦ ex1Frame i p :=
  OrthonormalBasis.coe_mk (orthonormal_ex1Frame p) _

/-- Pointwise basis vector evaluation `ex1Basis p i = ex1Frame i p`. -/
@[simp] theorem ex1Basis_apply (p : TauCeti.Sol) (i : Fin 3) :
    ex1Basis p i = ex1Frame i p :=
  congrFun (ex1Basis_coe p) i

end FrameAndStructure

section LeviCivitaAndLieBrackets

private theorem sol_covDeriv_exp_smul_const (c a : ℝ) (v : ℝ × ℝ × ℝ) (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol
          (fun q ↦ (c * Real.exp (a * q.z)) • TauCeti.Sol.constantField v q) p u) =
      (c * Real.exp (a * p.z) * a *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2) • v +
        (c * Real.exp (a * p.z)) •
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2 * v.1 +
              v.2.2 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1,
           -((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.2 * v.2.1 +
              v.2.2 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1),
           -Real.exp (2 * p.z) *
              (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1 * v.1 +
            Real.exp (-2 * p.z) *
              (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1 * v.2.1) := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let cov := leviCivitaConnection J TauCeti.Sol
  let f : TauCeti.Sol → ℝ := fun q ↦ c * Real.exp (a * q.z)
  have hf : MDifferentiableAt J 𝓘(ℝ) f p :=
    (mdifferentiableAt_const (c := c)).mul (TauCeti.Sol.mdifferentiableAt_exp_height a p)
  have hmvf : mvfderiv J f p u =
      c * Real.exp (a * p.z) * a * (tangentSpaceCastModel J p u).2.2 := by
    change mvfderiv J (c • fun q ↦ Real.exp (a * q.z)) p u = _
    rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    have hu : u = TauCeti.Sol.constantField (tangentSpaceCastModel J p u) p := by
      dsimp only [J]
      simp [TauCeti.Sol.constantField_apply]
    conv_lhs => rw [hu]
    rw [TauCeti.Sol.mvfderiv_exp_height]
    ring
  change tangentSpaceCastModel J p (cov (f • TauCeti.Sol.constantField v) p u) = _
  rw [cov.covariantDerivative_smul_section_apply hf
      (TauCeti.Sol.mdifferentiableAt_constantField v p) u,
    hmvf, map_add, map_smul, map_smul, TauCeti.Sol.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hlc := TauCeti.Sol.leviCivitaConnection_const_apply p
    (tangentSpaceCastModel J p u) v
  dsimp only [J] at hlc ⊢
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hlc
  rw [hlc]
  exact add_comm _ _

private theorem sol_covDeriv_ex1Frame_one (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol (ex1Frame 1) p u) =
      (0, 0, (1 / Real.sqrt 2) *
        (Real.exp (-p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1 -
          Real.exp p.z * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1)) := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let cov := leviCivitaConnection J TauCeti.Sol
  let t1 : Π q : TauCeti.Sol, TangentSpace J q :=
    fun q ↦ (1 / Real.sqrt 2 * Real.exp (-1 * q.z)) • TauCeti.Sol.constantField (1, 0, 0) q
  let t2 : Π q : TauCeti.Sol, TangentSpace J q :=
    fun q ↦ (1 / Real.sqrt 2 * Real.exp (1 * q.z)) • TauCeti.Sol.constantField (0, 1, 0) q
  have hfun : ex1Frame 1 = t1 + t2 := funext fun q ↦ by
    change ex1Frame 1 q = t1 q + t2 q
    simp only [ex1Frame_one, t1, t2, smul_add, smul_smul, neg_one_mul, one_mul]
  have ht1 : MDifferentiableAt J J.tangent (T% t1) p :=
    ((mdifferentiableAt_const (c := 1 / Real.sqrt 2)).mul
      (TauCeti.Sol.mdifferentiableAt_exp_height (-1) p)).smul_section
      (TauCeti.Sol.mdifferentiableAt_constantField (1, 0, 0) p)
  have ht2 : MDifferentiableAt J J.tangent (T% t2) p :=
    ((mdifferentiableAt_const (c := 1 / Real.sqrt 2)).mul
      (TauCeti.Sol.mdifferentiableAt_exp_height 1 p)).smul_section
      (TauCeti.Sol.mdifferentiableAt_constantField (0, 1, 0) p)
  rw [hfun, cov.isCovariantDerivativeOnUniv.add ht1 ht2, add_apply, map_add]
  dsimp only [t1, t2]
  rw [sol_covDeriv_exp_smul_const (1 / Real.sqrt 2) (-1) (1, 0, 0) p u,
    sol_covDeriv_exp_smul_const (1 / Real.sqrt 2) 1 (0, 1, 0) p u]
  have h1 : Real.exp (2 * p.z) * Real.exp (-1 * p.z) = Real.exp p.z := by
    rw [← exp_add]; ring_nf
  have h2 : Real.exp (-2 * p.z) * Real.exp (1 * p.z) = Real.exp (-p.z) := by
    rw [← exp_add]; ring_nf
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  · ring
  · ring
  · linear_combination
      -(1 / Real.sqrt 2 * (tangentSpaceCastModel J p u).1) * h1 +
      (1 / Real.sqrt 2 * (tangentSpaceCastModel J p u).2.1) * h2

private theorem sol_covDeriv_ex1Frame_two (p : TauCeti.Sol)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p
        (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol (ex1Frame 2) p u) =
      (0, 0, -(solXiCoeff 1 / Real.sqrt 2) *
        (Real.exp p.z * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).1 +
          Real.exp (-p.z) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u).2.1)) := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let cov := leviCivitaConnection J TauCeti.Sol
  let t1 : Π q : TauCeti.Sol, TangentSpace J q :=
    fun q ↦ (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-1 * q.z)) •
      TauCeti.Sol.constantField (1, 0, 0) q
  let t2 : Π q : TauCeti.Sol, TangentSpace J q :=
    fun q ↦ (-(solXiCoeff 1 / Real.sqrt 2) * Real.exp (1 * q.z)) •
      TauCeti.Sol.constantField (0, 1, 0) q
  have hfun : ex1Frame 2 = t1 + t2 := funext fun q ↦ by
    apply (tangentSpaceCastModel J q).injective
    rw [ex1Frame_cast_two]
    change _ = tangentSpaceCastModel J q (t1 q + t2 q)
    simp only [J, t1, t2, map_add, map_smul, TauCeti.Sol.constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, one_mul, neg_mul]
  have ht1 : MDifferentiableAt J J.tangent (T% t1) p :=
    ((mdifferentiableAt_const (c := solXiCoeff 1 / Real.sqrt 2)).mul
      (TauCeti.Sol.mdifferentiableAt_exp_height (-1) p)).smul_section
      (TauCeti.Sol.mdifferentiableAt_constantField (1, 0, 0) p)
  have ht2 : MDifferentiableAt J J.tangent (T% t2) p :=
    ((mdifferentiableAt_const (c := -(solXiCoeff 1 / Real.sqrt 2))).mul
      (TauCeti.Sol.mdifferentiableAt_exp_height 1 p)).smul_section
      (TauCeti.Sol.mdifferentiableAt_constantField (0, 1, 0) p)
  rw [hfun, cov.isCovariantDerivativeOnUniv.add ht1 ht2, add_apply, map_add]
  dsimp only [t1, t2]
  rw [sol_covDeriv_exp_smul_const (solXiCoeff 1 / Real.sqrt 2) (-1) (1, 0, 0) p u,
    sol_covDeriv_exp_smul_const (-(solXiCoeff 1 / Real.sqrt 2)) 1 (0, 1, 0) p u]
  have h1 : Real.exp (2 * p.z) * Real.exp (-1 * p.z) = Real.exp p.z := by
    rw [← exp_add]; ring_nf
  have h2 : Real.exp (-2 * p.z) * Real.exp (1 * p.z) = Real.exp (-p.z) := by
    rw [← exp_add]; ring_nf
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  · ring
  · ring
  · linear_combination
      -(solXiCoeff 1 / Real.sqrt 2 * (tangentSpaceCastModel J p u).1) * h1 -
      (solXiCoeff 1 / Real.sqrt 2 * (tangentSpaceCastModel J p u).2.1) * h2

/-- **Section 5.1, eq. `(eq35)` (Levi-Civita covariant derivatives)**: all 9 components
`∇_{e_i} e_j` on `TauCeti.Sol`. -/
theorem ex1_covDeriv_eq (p : TauCeti.Sol) (i j : Fin 3) :
    leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol (ex1Frame j) p (ex1Frame i p) =
      match i, j with
      | 1, 0 => ex1Frame 2 p
      | 2, 0 => ex1Frame 1 p
      | 1, 2 => -ex1Frame 0 p
      | 2, 1 => -ex1Frame 0 p
      | _, _ => 0 := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hexp1 : Real.exp (-p.z) * Real.exp p.z = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  induction j using fin3_cases
  · have hξ : ex1Frame 0 = solParaSasakianStructure.ξ := funext ex1Frame_zero
    rw [hξ, isParaSasakian_solParaSasakianStructure.covDeriv_ξ]
    induction i using fin3_cases
    · exact ex1_phi_zero p
    · exact ex1_phi_one p
    · exact ex1_phi_two p
  · apply (tangentSpaceCastModel J p).injective
    dsimp only [J]
    rw [sol_covDeriv_ex1Frame_one]
    induction i using fin3_cases
    · rw [ex1Frame_cast_zero]; simp
    · rw [ex1Frame_cast_one]; ext <;> simp; ring
    · change _ = tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (-ex1Frame 0 p)
      rw [ex1Frame_cast_two, map_neg, ex1Frame_cast_zero]
      ext <;> simp only [Prod.neg_mk, neg_zero]
      have hz : -(1 / Real.sqrt 2) *
          (Real.exp (-p.z) * (solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z) +
            Real.exp p.z * (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z))) = -solXiCoeff 1 := by
        calc -(1 / Real.sqrt 2) *
              (Real.exp (-p.z) * (solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z) +
                Real.exp p.z * (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z)))
            = -(solXiCoeff 1 / (Real.sqrt 2 * Real.sqrt 2)) *
                (2 * (Real.exp (-p.z) * Real.exp p.z)) := by ring
          _ = -solXiCoeff 1 := by rw [hsq, hexp1]; ring
      linear_combination hz
  · apply (tangentSpaceCastModel J p).injective
    dsimp only [J]
    rw [sol_covDeriv_ex1Frame_two]
    induction i using fin3_cases
    · rw [ex1Frame_cast_zero]; simp
    · change _ = tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p (-ex1Frame 0 p)
      rw [ex1Frame_cast_one, map_neg, ex1Frame_cast_zero]
      ext <;> simp only [Prod.neg_mk, neg_zero]
      calc -(solXiCoeff 1 / Real.sqrt 2) *
              (Real.exp p.z * (1 / Real.sqrt 2 * Real.exp (-p.z)) +
                Real.exp (-p.z) * (1 / Real.sqrt 2 * Real.exp p.z))
          = -(solXiCoeff 1 / (Real.sqrt 2 * Real.sqrt 2)) *
              (2 * (Real.exp (-p.z) * Real.exp p.z)) := by ring
        _ = -solXiCoeff 1 := by rw [hsq, hexp1]; ring
    · change _ = tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p 0
      rw [ex1Frame_cast_two, map_zero]
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero]; ring

/-- **Section 5.1, eq. `(eq33)` (part 1)**: `[e₀, e₁] = -e₂`. -/
theorem ex1_lieBracket_01 (p : TauCeti.Sol) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 0) (ex1Frame 1) p = -ex1Frame 2 p := by
  have ht := ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero _))
    (mdifferentiableAt_ex1Frame 0 p) (mdifferentiableAt_ex1Frame 1 p)
  rw [← ht, ex1_covDeriv_eq p 0 1, ex1_covDeriv_eq p 1 0]
  simp

/-- **Section 5.1, eq. `(eq33)` (part 2)**: `[e₀, e₂] = -e₁`. -/
theorem ex1_lieBracket_02 (p : TauCeti.Sol) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 0) (ex1Frame 2) p = -ex1Frame 1 p := by
  have ht := ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero _))
    (mdifferentiableAt_ex1Frame 0 p) (mdifferentiableAt_ex1Frame 2 p)
  rw [← ht, ex1_covDeriv_eq p 0 2, ex1_covDeriv_eq p 2 0]
  simp

/-- **Section 5.1, eq. `(eq33)` (part 3)**: `[e₁, e₂] = 0`. -/
theorem ex1_lieBracket_12 (p : TauCeti.Sol) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 1) (ex1Frame 2) p = 0 := by
  have ht := ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero _))
    (mdifferentiableAt_ex1Frame 1 p) (mdifferentiableAt_ex1Frame 2 p)
  rw [← ht, ex1_covDeriv_eq p 1 2, ex1_covDeriv_eq p 2 1]
  simp

/-- **Section 5.1, eq. `(eq33)`**: combined commutator table for `{e₀, e₁, e₂}`. -/
theorem ex1_lieBrackets (p : TauCeti.Sol) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 0) (ex1Frame 1) p = -ex1Frame 2 p ∧
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 0) (ex1Frame 2) p = -ex1Frame 1 p ∧
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (ex1Frame 1) (ex1Frame 2) p = 0 :=
  ⟨ex1_lieBracket_01 p, ex1_lieBracket_02 p, ex1_lieBracket_12 p⟩

/-- **Section 5.1, eq. `(eq35)` (curvature)**: `R_{1221} = -R_{1001} = -R_{2002} = 1`. -/
theorem ex1_curvature_relations (p : TauCeti.Sol) :
    let cov := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol
    let R (i j k l : Fin 3) : ℝ :=
      inner ℝ (cov.curvatureTensor p (ex1Frame i p) (ex1Frame j p) (ex1Frame k p))
        (ex1Frame l p)
    R 1 2 2 1 = -R 1 0 0 1 ∧ -R 1 0 0 1 = -R 2 0 0 2 ∧ -R 2 0 0 2 = 1 := by
  let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let cov := leviCivitaConnection J TauCeti.Sol
  have h1001 : inner ℝ (cov.curvatureTensor p (ex1Frame 1 p) (ex1Frame 0 p) (ex1Frame 0 p))
      (ex1Frame 1 p) = -1 := by
    rw [ex1Frame_zero, isParaSasakian_solParaSasakianStructure.curvatureTensor_ξ_right,
      ex1_eta_one, solParaSasakianStructure.η_ξ, zero_smul, one_smul, zero_sub, inner_neg_left,
      ex1_inner_eq p 1 1]
    norm_num
  have h2002 : inner ℝ (cov.curvatureTensor p (ex1Frame 2 p) (ex1Frame 0 p) (ex1Frame 0 p))
      (ex1Frame 2 p) = -1 := by
    rw [ex1Frame_zero, isParaSasakian_solParaSasakianStructure.curvatureTensor_ξ_right,
      ex1_eta_two, solParaSasakianStructure.η_ξ, zero_smul, one_smul, zero_sub, inner_neg_left,
      ex1_inner_eq p 2 2]
    norm_num
  have h1221 : inner ℝ (cov.curvatureTensor p (ex1Frame 1 p) (ex1Frame 2 p) (ex1Frame 2 p))
      (ex1Frame 1 p) = 1 := by
    have hcurv : cov.curvatureTensor p (ex1Frame 1 p) (ex1Frame 2 p) (ex1Frame 2 p) =
        ex1Frame 1 p := by
      apply (tangentSpaceCastModel J p).injective
      rw [TauCeti.Sol.curvatureTensor_eq, ex1Frame_cast_one, ex1Frame_cast_two]
      have hc0 : solXiCoeff 1 ^ 2 = 1 := solXiCoeff_sq 1
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hexp1 : Real.exp (-p.z) * Real.exp p.z = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      have hpos : Real.exp (2 * p.z) * Real.exp (-p.z) = Real.exp p.z := by
        rw [← exp_add]; ring_nf
      have hneg : Real.exp (-2 * p.z) * Real.exp p.z = Real.exp (-p.z) := by
        rw [← exp_add]; ring_nf
      ext <;> dsimp only
      · have he1 : -(solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
            (Real.exp p.z * Real.exp (-p.z)) -
            (1 / Real.sqrt 2) * (solXiCoeff 1 / Real.sqrt 2) *
              (Real.exp p.z * Real.exp (-p.z)) = -solXiCoeff 1 := by
          calc -(solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
                (Real.exp p.z * Real.exp (-p.z)) -
                (1 / Real.sqrt 2) * (solXiCoeff 1 / Real.sqrt 2) *
                  (Real.exp p.z * Real.exp (-p.z))
              = -(solXiCoeff 1 / (Real.sqrt 2 * Real.sqrt 2)) *
                  (2 * (Real.exp (-p.z) * Real.exp p.z)) := by ring
            _ = -solXiCoeff 1 := by rw [hsq, hexp1]; ring
        calc 0 * (0 * (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z)) -
                0 * (1 / Real.sqrt 2 * Real.exp (-p.z))) +
              Real.exp (-2 * p.z) * -(solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z) *
                (-(solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z) *
                    (1 / Real.sqrt 2 * Real.exp (-p.z)) -
                  1 / Real.sqrt 2 * Real.exp p.z * (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z)))
            = (Real.exp (-2 * p.z) * Real.exp p.z) * (-(solXiCoeff 1 / Real.sqrt 2)) *
                (-(solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
                  (Real.exp p.z * Real.exp (-p.z)) -
                  (1 / Real.sqrt 2) * (solXiCoeff 1 / Real.sqrt 2) *
                    (Real.exp p.z * Real.exp (-p.z))) := by ring
          _ = 1 / Real.sqrt 2 * Real.exp (-p.z) := by
              rw [hneg, he1]
              linear_combination (1 / Real.sqrt 2 * Real.exp (-p.z)) * hc0
      · have he2 : (solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
            (Real.exp (-p.z) * Real.exp p.z) -
            (1 / Real.sqrt 2) * -(solXiCoeff 1 / Real.sqrt 2) *
              (Real.exp (-p.z) * Real.exp p.z) = solXiCoeff 1 := by
          calc (solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
                (Real.exp (-p.z) * Real.exp p.z) -
                (1 / Real.sqrt 2) * -(solXiCoeff 1 / Real.sqrt 2) *
                  (Real.exp (-p.z) * Real.exp p.z)
              = (solXiCoeff 1 / (Real.sqrt 2 * Real.sqrt 2)) *
                  (2 * (Real.exp (-p.z) * Real.exp p.z)) := by ring
            _ = solXiCoeff 1 := by rw [hsq, hexp1]; ring
        calc 0 * (0 * -(solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z) -
                0 * (1 / Real.sqrt 2 * Real.exp p.z)) +
              Real.exp (2 * p.z) * (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z)) *
                (solXiCoeff 1 / Real.sqrt 2 * Real.exp (-p.z) * (1 / Real.sqrt 2 * Real.exp p.z) -
                  1 / Real.sqrt 2 * Real.exp (-p.z) * -(solXiCoeff 1 / Real.sqrt 2 * Real.exp p.z))
            = (Real.exp (2 * p.z) * Real.exp (-p.z)) * (solXiCoeff 1 / Real.sqrt 2) *
                ((solXiCoeff 1 / Real.sqrt 2) * (1 / Real.sqrt 2) *
                  (Real.exp (-p.z) * Real.exp p.z) -
                  (1 / Real.sqrt 2) * -(solXiCoeff 1 / Real.sqrt 2) *
                    (Real.exp (-p.z) * Real.exp p.z)) := by ring
          _ = 1 / Real.sqrt 2 * Real.exp p.z := by
              rw [hpos, he2]
              linear_combination (1 / Real.sqrt 2 * Real.exp p.z) * hc0
      · simp
    rw [hcurv, ex1_inner_eq p 1 1]
    simp
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Section 5.1, eq. `(eq35)` (Ricci tensor)**: all 9 components of `Ric` in `{e₀, e₁, e₂}`
(`Ric_{00} = -2` and `0` elsewhere). -/
theorem ex1_ricci_eq (p : TauCeti.Sol) (i j : Fin 3) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).ricciTensor p
        (ex1Frame i p) (ex1Frame j p) =
      if i = 0 ∧ j = 0 then -2 else 0 := by
  have hpe := (isParaEinsteinLike_iff _ _ 0 0 (-2)).mp solParaSasakian_isParaEinsteinLike p
    (ex1Frame i p) (ex1Frame j p)
  rw [hpe]
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [ex1_eta_zero, ex1_eta_one, ex1_eta_two]

/-- **Section 5.1, eq. `(eq35)` (scalar curvature)**: `scal = -2`. -/
theorem ex1_scalarCurvature_leviCivita (p : TauCeti.Sol) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).scalarCurvature p = -2 := by
  rw [(leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).scalarCurvature_eq_sum p (ex1Basis p),
    Fin.sum_univ_three]
  simp only [ex1Basis_apply, ex1_ricci_eq]
  norm_num

/-- **Section 5.1 (`main.tex:493`)**: all components of `ℒ_ξ g` in `{e₀, e₁, e₂}`
(`(ℒ_ξ g)_{12} = (ℒ_ξ g)_{21} = 2`, `0` elsewhere). -/
theorem ex1_lieDerivMetric_ξ_eq (p : TauCeti.Sol) (i j : Fin 3) :
    riemannianLieDerivMetric 𝓘(ℝ, ℝ × ℝ × ℝ) solParaSasakianStructure.ξ p
        (ex1Frame i p) (ex1Frame j p) =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0 := by
  rw [lieDerivMetric_ξ_eq isParaSasakian_solParaSasakianStructure]
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [ex1_phi_zero, ex1_phi_one, ex1_phi_two, ex1_inner_eq, inner_zero_right] <;>
    norm_num

end LeviCivitaAndLieBrackets

section GeneralizedConnection

/-- **Section 5.1, eq. `(eq36)`**: all 9 components `∇̅_{e_i} e_j` of the generalized
symmetric metric connection `genSymConn solParaSasakianStructure α β` on `TauCeti.Sol`. -/
theorem ex1_genSymConn_covDeriv_eq (α β : TauCeti.Sol → ℝ) (p : TauCeti.Sol) (i j : Fin 3) :
    genSymConn solParaSasakianStructure α β (ex1Frame j) p (ex1Frame i p) =
      match i, j with
      | 1, 0 => (1 - β p) • ex1Frame 2 p - α p • ex1Frame 1 p
      | 2, 0 => (1 - β p) • ex1Frame 1 p - α p • ex1Frame 2 p
      | 1, 2 => (β p - 1) • ex1Frame 0 p
      | 2, 1 => (β p - 1) • ex1Frame 0 p
      | 1, 1 => α p • ex1Frame 0 p
      | 2, 2 => α p • ex1Frame 0 p
      | _, _ => 0 := by
  rw [genSymConn_apply, ex1_covDeriv_eq p i j]
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [ex1_phi_zero, ex1_phi_one, ex1_phi_two, ex1_eta_zero, ex1_eta_one, ex1_eta_two,
      ex1_inner_eq, inner_zero_left, ← ex1Frame_zero] <;>
    norm_num <;>
    module

/-- Specialization of `ex1_genSymConn_covDeriv_eq` to constant parameters `α, β : ℝ`. -/
theorem ex1_genSymConnConst_covDeriv_eq (α β : ℝ) (p : TauCeti.Sol) (i j : Fin 3) :
    genSymConnConst solParaSasakianStructure α β (ex1Frame j) p (ex1Frame i p) =
      match i, j with
      | 1, 0 => (1 - β) • ex1Frame 2 p - α • ex1Frame 1 p
      | 2, 0 => (1 - β) • ex1Frame 1 p - α • ex1Frame 2 p
      | 1, 2 => (β - 1) • ex1Frame 0 p
      | 2, 1 => (β - 1) • ex1Frame 0 p
      | 1, 1 => α • ex1Frame 0 p
      | 2, 2 => α • ex1Frame 0 p
      | _, _ => 0 := by
  rw [genSymConnConst_def]
  exact ex1_genSymConn_covDeriv_eq (fun _ ↦ α) (fun _ ↦ β) p i j

/-- **Section 5.1, eq. `(eq37)`**: curvature components of `genSymConnConst S α β`:
`R̅_{0110} = -R̅_{0202} = β - 1`, `R̅_{0102} = -α`, `R̅_{1212} = α² - (β - 1)²`. -/
theorem ex1_genSymConnConst_curvature_relations (α β : ℝ) (p : TauCeti.Sol) :
    let cov := genSymConnConst solParaSasakianStructure α β
    let Rbar (i j k l : Fin 3) : ℝ :=
      inner ℝ (cov.curvatureTensor p (ex1Frame i p) (ex1Frame j p) (ex1Frame k p))
        (ex1Frame l p)
    Rbar 0 1 1 0 = -Rbar 0 2 0 2 ∧ -Rbar 0 2 0 2 = β - 1 ∧
      Rbar 0 1 0 2 = -α ∧ Rbar 1 2 1 2 = α ^ 2 - (β - 1) ^ 2 := by
  let S := solParaSasakianStructure
  let cov := genSymConnConst S α β
  have hmc : cov.IsMetricCompatible := by
    change (genSymConnConst S α β).IsMetricCompatible
    rw [genSymConnConst_def]
    exact genSymConn_isMetricCompatible S (fun _ ↦ α) (fun _ ↦ β)
  have h010 : cov.curvatureTensor p (ex1Frame 0 p) (ex1Frame 1 p) (ex1Frame 0 p) =
      (1 - β) • ex1Frame 1 p - α • ex1Frame 2 p := by
    rw [ex1Frame_zero, curvatureTensor_genSymConnConst_ξ_left_right
        isParaSasakian_solParaSasakianStructure,
      ex1_phi_one, ex1_phi_two]
  have h020 : cov.curvatureTensor p (ex1Frame 0 p) (ex1Frame 2 p) (ex1Frame 0 p) =
      (1 - β) • ex1Frame 2 p - α • ex1Frame 1 p := by
    rw [ex1Frame_zero, curvatureTensor_genSymConnConst_ξ_left_right
        isParaSasakian_solParaSasakianStructure,
      ex1_phi_two, ex1_phi_one]
  have h0110 : inner ℝ (cov.curvatureTensor p (ex1Frame 0 p) (ex1Frame 1 p) (ex1Frame 1 p))
      (ex1Frame 0 p) = β - 1 := by
    rw [hmc.inner_curvatureTensor_eq_neg p, h010, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ex1_inner_eq p 1 1, ex1_inner_eq p 1 2]
    norm_num
  have h0202 : inner ℝ (cov.curvatureTensor p (ex1Frame 0 p) (ex1Frame 2 p) (ex1Frame 0 p))
      (ex1Frame 2 p) = 1 - β := by
    rw [h020, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      ex1_inner_eq p 2 2, ex1_inner_eq p 1 2]
    norm_num
  have h0102 : inner ℝ (cov.curvatureTensor p (ex1Frame 0 p) (ex1Frame 1 p) (ex1Frame 0 p))
      (ex1Frame 2 p) = -α := by
    rw [h010, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      ex1_inner_eq p 1 2, ex1_inner_eq p 2 2]
    norm_num
  have h1212 : inner ℝ (cov.curvatureTensor p (ex1Frame 1 p) (ex1Frame 2 p) (ex1Frame 1 p))
      (ex1Frame 2 p) = α ^ 2 - (β - 1) ^ 2 := by
    have hlc1212 : inner ℝ ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol).curvatureTensor p
        (ex1Frame 1 p) (ex1Frame 2 p) (ex1Frame 1 p)) (ex1Frame 2 p) = -1 := by
      rw [(isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)).inner_curvatureTensor_eq_neg,
        real_inner_comm]
      have hrel := ex1_curvature_relations p
      dsimp only at hrel
      linarith
    rw [curvatureTensor_genSymConnConst isParaSasakian_solParaSasakianStructure α β p
        (ex1Frame 1 p) (ex1Frame 2 p) (ex1Frame 1 p),
      ex1_phi_one, ex1_phi_two, ex1_eta_one, ex1_eta_two]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hlc1212,
      ex1_inner_eq p 1 2, ex1_inner_eq p 2 1, ex1_inner_eq p 2 2, ex1_inner_eq p 1 1]
    norm_num
    ring
  exact ⟨by linarith, by linarith, h0102, h1212⟩

/-- **Section 5.1, eq. `(eq38)`**: all 9 components `Ric̅(e_i, e_j)` of `genSymConnConst S α β`
on `TauCeti.Sol`:
`Ric̅_{00} = 2(β - 1)`, `Ric̅_{11} = Ric̅_{22} = β(β - 1) - α²`, `Ric̅_{12} = Ric̅_{21} = α`,
and `0` elsewhere. -/
theorem ex1_genSymConnConst_ricci_eq (α β : ℝ) (p : TauCeti.Sol) (i j : Fin 3) :
    (genSymConnConst solParaSasakianStructure α β).ricciTensor p (ex1Frame i p) (ex1Frame j p) =
      match i, j with
      | 0, 0 => 2 * (β - 1)
      | 1, 1 => β * (β - 1) - α ^ 2
      | 2, 2 => β * (β - 1) - α ^ 2
      | 1, 2 => α
      | 2, 1 => α
      | _, _ => 0 := by
  have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
    norm_num [halfDim_def, Module.finrank_prod]
  rw [ricciTensor_genSymConnConst isApapR_solParaSasakianStructure
      isParaSasakian_solParaSasakianStructure α β p, hhd, ex1_ricci_eq p i j]
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [ex1_phi_zero, ex1_phi_one, ex1_phi_two, ex1_eta_zero, ex1_eta_one, ex1_eta_two,
      ex1_inner_eq, inner_zero_right] <;>
    norm_num <;>
    ring

/-- **Section 5.1 (`main.tex:520`)**: generalized scalar curvature
`scal̅ = 2(β² - α² - 1)`. -/
theorem ex1_genSymConnConst_scalarCurvature (α β : ℝ) (p : TauCeti.Sol) :
    (genSymConnConst solParaSasakianStructure α β).scalarCurvature p =
      2 * (β ^ 2 - α ^ 2 - 1) := by
  rw [(genSymConnConst solParaSasakianStructure α β).scalarCurvature_eq_sum p (ex1Basis p),
    Fin.sum_univ_three]
  simp only [ex1Basis_apply, ex1_genSymConnConst_ricci_eq]
  ring

end GeneralizedConnection

section ParaEinsteinAndSolitons

/-- **Section 5.1, eq. `(eq39)`**: `TauCeti.Sol` with `genSymConnConst S α β` is
para-Einstein-like with constants `(β(β - 1) - α², α, α(α - 1) - (β - 1)(β - 2))`. -/
theorem ex1_isParaEinsteinLike (α β : ℝ) :
    IsParaEinsteinLike (genSymConnConst solParaSasakianStructure α β)
      solParaSasakianStructure
      (β * (β - 1) - α ^ 2) α (α * (α - 1) - (β - 1) * (β - 2)) := by
  have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
    norm_num [halfDim_def, Module.finrank_prod]
  have h1 := thm1_paraEinsteinLike_genSymConnConst isApapR_solParaSasakianStructure
    isParaSasakian_solParaSasakianStructure solParaSasakian_isParaEinsteinLike α β
  rw [hhd] at h1
  convert h1 using 1 <;> ring

/-- **Theorem 1 confirmation (`main.tex:545`)**: specializing
`thm1_paraEinsteinLike_genSymConnConst` to `TauCeti.Sol` (`n = 1`, `(a, b, c) = (0, 0, -2)`)
yields the exact `(eq39)` parameters. -/
theorem ex1_thm1_consistency (α β : ℝ) :
    let n : ℝ := (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ)
    let a : ℝ := 0
    let b : ℝ := 0
    let c : ℝ := -2
    (β ^ 2 - β + (1 - 2 * n) * α ^ 2 + a = β * (β - 1) - α ^ 2) ∧
    ((2 - 2 * n) * (α * β - α) + α + b = α) ∧
    ((2 * n - 1) * α ^ 2 + (2 * n - 2) * α * β + (1 - 2 * n) * α +
      (2 * n + 1) * β - β ^ 2 + c = α * (α - 1) - (β - 1) * (β - 2)) := by
  have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
    norm_num [halfDim_def, Module.finrank_prod]
  dsimp only
  rw [hhd]
  refine ⟨by ring, by ring, by ring⟩

/-- **Section 5.1, eq. `(eq55)`**: all 9 components `(ℒ̅_ξ g)_{ij}` for `genSymConnConst S α β`:
`(ℒ̅_ξ g)_{11} = (ℒ̅_ξ g)_{22} = -2α`, `(ℒ̅_ξ g)_{12} = (ℒ̅_ξ g)_{21} = 2(1 - β)`,
and `0` elsewhere. -/
theorem ex1_genLieDerivMetric_ξ_eq (α β : ℝ) (p : TauCeti.Sol) (i j : Fin 3) :
    covLieDerivMetric (genSymConnConst solParaSasakianStructure α β)
        solParaSasakianStructure.ξ p (ex1Frame i p) (ex1Frame j p) =
      match i, j with
      | 1, 1 => -2 * α
      | 2, 2 => -2 * α
      | 1, 2 => 2 * (1 - β)
      | 2, 1 => 2 * (1 - β)
      | _, _ => 0 := by
  rw [covLieDerivMetric_genSymConnConst, genLieDerivMetric_ξ_eq,
    lieDerivMetric_ξ_eq isParaSasakian_solParaSasakianStructure,
    solParaSasakianStructure.inner_φ_φ']
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [ex1_phi_zero, ex1_phi_one, ex1_phi_two, ex1_eta_zero, ex1_eta_one, ex1_eta_two,
      ex1_inner_eq, inner_zero_right, inner_zero_left] <;>
    norm_num <;>
    ring

/-- Joint non-vacuity witness for the standing hypotheses of Example 1 on `TauCeti.Sol`:
`apapR`, para-Sasaki-like, para-Einstein-like with `(0, 0, -2)`, and para-Ricci-like soliton
with potential `ξ` and constants `(0, -1, 3)`. -/
theorem ex1_standing_hypotheses_witness :
    let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
    let S := solParaSasakianStructure
    IsApapR S ∧ S.IsParaSasakian ∧
      IsParaEinsteinLike (leviCivitaConnection J TauCeti.Sol) S 0 0 (-2) ∧
      IsParaRicciLikeSoliton (leviCivitaConnection J TauCeti.Sol) S S.ξ 0 (-1) 3 :=
  ⟨isApapR_solParaSasakianStructure, isParaSasakian_solParaSasakianStructure,
    solParaSasakian_isParaEinsteinLike, solParaSasakian_isParaRicciLikeSoliton_ξ⟩

/-- **Section 5.1, eq. `(eq41)` (repaired)**: `TauCeti.Sol` with `genSymConnConst S α β`
admits a para-Ricci-like soliton with potential `ξ` and constants
`(α² + α + β - β², β - α - 1, (β - 1)(β - 3) - α²)`. (Repairs `main.tex:542`, which prints
`ν = (β - 1)(β + 3) - α²`.) -/
theorem ex1_isParaRicciLikeSoliton_repaired (α β : ℝ) :
    IsParaRicciLikeSoliton (genSymConnConst solParaSasakianStructure α β)
      solParaSasakianStructure solParaSasakianStructure.ξ
      (α ^ 2 + α + β - β ^ 2) (β - α - 1) ((β - 1) * (β - 3) - α ^ 2) := by
  have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
    norm_num [halfDim_def, Module.finrank_prod]
  have h2 := thm2_paraRicciLikeSoliton_ξ_genSymConnConst isApapR_solParaSasakianStructure
    isParaSasakian_solParaSasakianStructure solParaSasakian_isParaRicciLikeSoliton_ξ α β
  rw [hhd] at h2
  convert h2 using 1 <;> ring

/-- **Theorem 2 confirmation (`main.tex:545`)**: specializing
`thm2_paraRicciLikeSoliton_ξ_genSymConnConst` to `TauCeti.Sol` (`n = 1`, `(a, b, c) = (0, -1, 3)`)
yields the exact repaired `(eq41)` constants. -/
theorem ex1_thm2_consistency (α β : ℝ) :
    let n : ℝ := (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ)
    let a : ℝ := 0
    let b : ℝ := -1
    let c : ℝ := 3
    ((2 * n - 1) * α ^ 2 - β ^ 2 + α + β + a = α ^ 2 + α + β - β ^ 2) ∧
    (2 * (n - 1) * α * β + (1 - 2 * n) * α + β + b = β - α - 1) ∧
    (β ^ 2 + (1 - 2 * n) * α ^ 2 + (α - α * β) * (2 * n - 2) - (2 * n + 2) * β + c =
      (β - 1) * (β - 3) - α ^ 2) := by
  have hhd : (halfDim 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol : ℝ) = 1 := by
    norm_num [halfDim_def, Module.finrank_prod]
  dsimp only
  rw [hhd]
  refine ⟨by ring, by ring, by ring⟩

/-- **Erratum 3 counterexample (`main.tex:542`, eq. `\label{eq41}`)**: on `TauCeti.Sol`, the
standing hypotheses hold (`apapR`, para-Sasaki-like, Levi-Civita `(0, -1, 3)` soliton), yet for
every `(α, β)` with `β ≠ 1`, the literal printed constants
`(α² + α + β - β², β - α - 1, (β - 1)(β + 3) - α²)` fail the generalized para-Ricci-like
soliton equation along `(ξ, ξ)`. -/
theorem ex1_eq41_literal_counterexample {α β : ℝ} (hβ : β ≠ 1) :
    let J := 𝓘(ℝ, ℝ × ℝ × ℝ)
    let S := solParaSasakianStructure
    IsApapR S ∧ S.IsParaSasakian ∧
      IsParaRicciLikeSoliton (leviCivitaConnection J TauCeti.Sol) S S.ξ 0 (-1) 3 ∧
      ¬ IsParaRicciLikeSoliton (genSymConnConst S α β) S S.ξ
          (α ^ 2 + α + β - β ^ 2) (β - α - 1) ((β - 1) * (β + 3) - α ^ 2) := by
  dsimp only
  refine ⟨isApapR_solParaSasakianStructure, isParaSasakian_solParaSasakianStructure,
    solParaSasakian_isParaRicciLikeSoliton_ξ, fun hlit ↦ ?_⟩
  have hev := (isParaRicciLikeSoliton_iff _ _ _ _ _ _).mp hlit (1 : TauCeti.Sol)
    (ex1Frame 0 1) (ex1Frame 0 1)
  have hrep := (isParaRicciLikeSoliton_iff _ _ _ _ _ _).mp
    (ex1_isParaRicciLikeSoliton_repaired α β) (1 : TauCeti.Sol) (ex1Frame 0 1) (ex1Frame 0 1)
  rw [ex1_eta_zero, ex1_inner_eq 1 0 0] at hev hrep
  have hdiff : 6 * (β - 1) = 0 := by linarith
  exact hβ (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num)))

end ParaEinsteinAndSolitons

end Papers.arxiv_2304_00911

end
