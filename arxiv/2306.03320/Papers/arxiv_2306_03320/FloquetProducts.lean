module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2306_03320.ObliqueProjection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Stuart–Landau Example and Floquet Product Reducibility

Formalization of Section 5 (`exstuartlandau` and `productreduciblelemma`) of `arXiv:2306.03320v1`,
together with the finite $m$-oscillator product reducibility theorem and its specialization to $m$
uncoupled Stuart–Landau oscillators and their explicit oblique projections for Section 6, verified
under standard Lean axioms.

## Main declarations

* `stuartLandauField`, `stuartLandauRadius`, `stuartLandauFreq`, `stuartLandauOrbit`,
  `stuartLandauEmbedding`, `stuartLandauNormalFrame`, `stuartLandauFloquetOp`, `stuartLandauProj`,
  `stuartLandau_isNormallyHyperbolicWith`, `stuartLandauProj_eq_torusObliqueProj`: single
  Stuart–Landau oscillator limit cycle, Floquet decomposition, and oblique projection.
* `productVectorField`, `productTorusEmbedding`, `productNormalFrame`, `productFloquetOp`,
  `productreduciblelemma`: binary product reducibility and normal hyperbolicity.
* `mProductEmbedding`, `mProductNormalFrame`, `mProductFloquetOp`,
  `mProduct_isNormallyHyperbolicWith`, `stuartLandauProduct_isNormallyHyperbolicWith`,
  `stuartLandauProduct_torusObliqueProj`: finite $m$-fold oscillator products.

## Source correspondence

* Example `\ref{exstuartlandau}` (`\eqref{stuartlandau}`): `stuartLandauField`–`stuartLandauProj`,
  `stuartLandau_isNormallyHyperbolicWith`, `stuartLandauProj_eq_torusObliqueProj`.
* Lemma `\ref{productreduciblelemma}` and finite uncoupled oscillator products:
  `productreduciblelemma`, `mProduct_isNormallyHyperbolicWith`,
  `stuartLandauProduct_isNormallyHyperbolicWith`, `stuartLandauProduct_torusObliqueProj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real Matrix

namespace Papers.arxiv_2306_03320

open ContinuousLinearMap (comp_apply id_apply proj proj_apply pi_apply smulRight_apply)
open Matrix (cons_val_zero cons_val_one)

private theorem vec2_eq {a b : Vec 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b :=
  funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

private theorem vec1_eq {a b : Vec 1} (h0 : a 0 = b 0) : a = b :=
  funext fun i ↦ by fin_cases i; exact h0

/-! ### 1. Example `\ref{exstuartlandau}`: Single Stuart–Landau oscillator -/

/-- Multiplication by $e^{i\theta}$ on $\mathbb{C} \cong \mathbb{R}^2$. -/
@[expose] noncomputable def rot2CLM (θ : ℝ) : Vec 2 →L[ℝ] Vec 2 :=
  matrixToCLM !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
@[simp, grind =] theorem rot2CLM_apply (θ : ℝ) (v : Vec 2) : rot2CLM θ v =
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := by
  rw [rot2CLM, matrixToCLM_mulVec]; refine vec2_eq ?_ ?_ <;> simp only [Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one]; ring

@[simp] theorem rot2CLM_zero : rot2CLM 0 = ContinuousLinearMap.id ℝ (Vec 2) := by
  refine ContinuousLinearMap.ext fun _ ↦ vec2_eq ?_ ?_ <;> simp only [rot2CLM_apply,
    Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add, cons_val_zero,
    cons_val_one, id_apply]

theorem rot2CLM_comp (θ₁ θ₂ : ℝ) : (rot2CLM θ₁).comp (rot2CLM θ₂) = rot2CLM (θ₁ + θ₂) := by
  refine ContinuousLinearMap.ext fun _ ↦ ?_
  rw [comp_apply, rot2CLM_apply, rot2CLM_apply, rot2CLM_apply, Real.cos_add, Real.sin_add]
  refine vec2_eq ?_ ?_ <;> simp only [cons_val_zero, cons_val_one] <;> ring

theorem rot2CLM_periodic : Function.Periodic rot2CLM (2 * π) := fun _ ↦ ContinuousLinearMap.ext
  fun _ ↦ funext fun _ ↦ by simp only [rot2CLM_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem rot2CLM_contDiff : ContDiff ℝ (⊤ : ℕ∞) rot2CLM := by
  refine contDiff_matrixToCLM (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> first
    | exact Real.contDiff_cos.of_le le_top | exact (Real.contDiff_sin.of_le le_top).neg
    | exact Real.contDiff_sin.of_le le_top

private theorem rot2CLM_apply_hasDerivAt (θ : ℝ) (v : Vec 2) : HasDerivAt (fun s : ℝ ↦ rot2CLM s v)
    ![-(Real.sin θ * v 0 + Real.cos θ * v 1), Real.cos θ * v 0 - Real.sin θ * v 1] θ := by
  simp only [rot2CLM_apply]; exact hasDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨(((Real.hasDerivAt_cos θ).mul_const _).sub ((Real.hasDerivAt_sin θ).mul_const _)).congr_deriv
        (by simp only [cons_val_zero]; ring),
     (((Real.hasDerivAt_sin θ).mul_const _).add ((Real.hasDerivAt_cos θ).mul_const _)).congr_deriv
        (by simp only [cons_val_one, cons_val_zero]; ring)⟩)

/-- Multiplication by $e^{i\phi_0}$ on $\mathbb{C} \cong \mathbb{R}^2$. -/
@[expose] noncomputable def rotTorus (φ : Torus2Pi 1) : Vec 2 →L[ℝ] Vec 2 :=
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩; AddCircle.liftIco (2 * π) 0 rot2CLM (φ 0)
@[simp, grind =] theorem rotTorus_torusCoe (x : Vec 1) : rotTorus (torusCoe x) = rot2CLM (x 0) :=
  liftIco_twoPi_coe_of_periodic rot2CLM_periodic (x 0)

@[simp] theorem rotTorus_comp_neg (φ : Torus2Pi 1) :
    (rotTorus φ).comp (rotTorus (-φ)) = ContinuousLinearMap.id ℝ (Vec 2) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ; rw [← torusCoe_neg, rotTorus_torusCoe,
    rotTorus_torusCoe, rot2CLM_comp, Pi.neg_apply, add_neg_cancel, rot2CLM_zero]

@[simp] theorem rotTorus_neg_comp (φ : Torus2Pi 1) :
    (rotTorus (-φ)).comp (rotTorus φ) = ContinuousLinearMap.id ℝ (Vec 2) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ; rw [← torusCoe_neg, rotTorus_torusCoe,
    rotTorus_torusCoe, rot2CLM_comp, Pi.neg_apply, neg_add_cancel, rot2CLM_zero]

private theorem rotTorus_neg_apply (φ : Torus2Pi 1) (v : Vec 2) :
    rotTorus (-φ) (rotTorus φ v) = v := by
  simpa only [comp_apply, id_apply] using DFunLike.congr_fun (rotTorus_neg_comp φ) v

/-- Vector field of $\dot z = (\alpha + i\beta)z + (\gamma + i\delta)|z|^2 z$ on $\mathbb{R}^2$. -/
@[expose] def stuartLandauField (α β γ δ : ℝ) (x : Vec 2) : Vec 2 :=
  let r2 := x 0 ^ 2 + x 1 ^ 2
  ![α * x 0 - β * x 1 + r2 * (γ * x 0 - δ * x 1), β * x 0 + α * x 1 + r2 * (δ * x 0 + γ * x 1)]
@[simp, grind =] theorem stuartLandauField_apply (α β γ δ : ℝ) (x : Vec 2) :
    stuartLandauField α β γ δ x =
      ![α * x 0 - β * x 1 + (x 0 ^ 2 + x 1 ^ 2) * (γ * x 0 - δ * x 1),
        β * x 0 + α * x 1 + (x 0 ^ 2 + x 1 ^ 2) * (δ * x 0 + γ * x 1)] := rfl

theorem stuartLandauField_contDiff (α β γ δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stuartLandauField α β γ δ) := by
  let p (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 2 ↦ x i) :=
    (proj i : Vec 2 →L[ℝ] ℝ).contDiff
  exact contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨(((p 0).const_smul α).sub ((p 1).const_smul β)).add
        ((((p 0).pow 2).add ((p 1).pow 2)).mul (((p 0).const_smul γ).sub ((p 1).const_smul δ))),
     (((p 0).const_smul β).add ((p 1).const_smul α)).add
        ((((p 0).pow 2).add ((p 1).pow 2)).mul (((p 0).const_smul δ).add ((p 1).const_smul γ)))⟩)

theorem stuartLandauField_differentiable (α β γ δ : ℝ) :
    Differentiable ℝ (stuartLandauField α β γ δ) :=
  (stuartLandauField_contDiff α β γ δ).differentiable (by simp)

private theorem stuartLandauField_fderiv (α β γ δ : ℝ) (x v : Vec 2) :
    fderiv ℝ (stuartLandauField α β γ δ) x v =
      ![α * v 0 - β * v 1 + (x 0 ^ 2 + x 1 ^ 2) * (γ * v 0 - δ * v 1) +
          2 * (x 0 * v 0 + x 1 * v 1) * (γ * x 0 - δ * x 1),
        β * v 0 + α * v 1 + (x 0 ^ 2 + x 1 ^ 2) * (δ * v 0 + γ * v 1) +
          2 * (x 0 * v 0 + x 1 * v 1) * (δ * x 0 + γ * x 1)] := by
  let p0 : Vec 2 →L[ℝ] ℝ := proj 0; let p1 : Vec 2 →L[ℝ] ℝ := proj 1
  have h0 := p0.hasFDerivAt (x := x); have h1 := p1.hasFDerivAt (x := x)
  have hf0 : HasFDerivAt (fun y : Vec 2 ↦ stuartLandauField α β γ δ y 0) _ x :=
    ((h0.const_mul α).fun_sub (h1.const_mul β)).fun_add
      (((h0.pow 2).fun_add (h1.pow 2)).fun_mul ((h0.const_mul γ).fun_sub (h1.const_mul δ)))
  have hf1 : HasFDerivAt (fun y : Vec 2 ↦ stuartLandauField α β γ δ y 1) _ x :=
    ((h0.const_mul β).fun_add (h1.const_mul α)).fun_add
      (((h0.pow 2).fun_add (h1.pow 2)).fun_mul ((h0.const_mul δ).fun_add (h1.const_mul γ)))
  rw [fderiv_pi (Fin.forall_fin_two.2 ⟨hf0.differentiableAt, hf1.differentiableAt⟩)]
  refine vec2_eq ?_ ?_ <;> [rw [pi_apply, hf0.fderiv]; rw [pi_apply, hf1.fderiv]] <;>
    simp only [add_apply, sub_apply, smul_apply, p0, p1, proj_apply, smul_eq_mul, cons_val_zero,
      cons_val_one] <;> ring

/-- Limit-cycle radius $R = \sqrt{-\alpha / \gamma}$ of the Stuart–Landau oscillator. -/
@[expose] noncomputable def stuartLandauRadius (α γ : ℝ) : ℝ := Real.sqrt (-α / γ)
theorem stuartLandauRadius_def (α γ : ℝ) : stuartLandauRadius α γ = Real.sqrt (-α / γ) := rfl

/-- Angular frequency $\omega = \beta - \alpha \delta / \gamma$ on the limit cycle. -/
@[expose] def stuartLandauFreq (α β γ δ : ℝ) : ℝ := β - α * δ / γ
theorem stuartLandauFreq_def (α β γ δ : ℝ) : stuartLandauFreq α β γ δ = β - α * δ / γ := rfl

private theorem neg_div_pos_of_mul_neg {α γ : ℝ} (hαγ : α * γ < 0) : 0 < -α / γ :=
  let hγ := right_ne_zero_of_mul hαγ.ne; (show -α / γ = -(α * γ) / γ ^ 2 by field_simp [hγ]) ▸
    div_pos (neg_pos.mpr hαγ) (sq_pos_of_ne_zero hγ)

theorem stuartLandauRadius_pos {α γ : ℝ} (hαγ : α * γ < 0) : 0 < stuartLandauRadius α γ :=
  Real.sqrt_pos.2 (neg_div_pos_of_mul_neg hαγ)

theorem stuartLandauRadius_sq {α γ : ℝ} (hαγ : α * γ < 0) :
    stuartLandauRadius α γ ^ 2 = -α / γ := Real.sq_sqrt (neg_div_pos_of_mul_neg hαγ).le

/-- Nonvanishing of `stuartLandauFreq` under $\alpha\gamma < 0$ and
$\alpha\delta - \beta\gamma \neq 0$. -/
theorem stuartLandauFreq_ne_zero {α β γ δ : ℝ} (hαγ : α * γ < 0) (hω : α * δ - β * γ ≠ 0) :
    stuartLandauFreq α β γ δ ≠ 0 := by
  have hγ := right_ne_zero_of_mul hαγ.ne
  rw [stuartLandauFreq_def, show β - α * δ / γ = -(α * δ - β * γ) / γ by field_simp [hγ]; ring]
  exact div_ne_zero (neg_ne_zero.2 hω) hγ

/-- Circular periodic orbit $X(t) = R (\cos(\omega t), \sin(\omega t))$ of `stuartLandauField`. -/
@[expose] noncomputable def stuartLandauOrbit (α β γ δ : ℝ) (t : ℝ) : Vec 2 :=
  ![stuartLandauRadius α γ * Real.cos (stuartLandauFreq α β γ δ * t),
    stuartLandauRadius α γ * Real.sin (stuartLandauFreq α β γ δ * t)]

private theorem stuartLandauField_circle (α β γ δ : ℝ) (hαγ : α * γ < 0) (θ : ℝ) :
    let R := stuartLandauRadius α γ; let ω := stuartLandauFreq α β γ δ
    stuartLandauField α β γ δ ![R * Real.cos θ, R * Real.sin θ] =
      ![-(ω * R * Real.sin θ), ω * R * Real.cos θ] := by
  intro R ω; have hγ := right_ne_zero_of_mul hαγ.ne
  have hr2 : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = -α / γ := by
    linear_combination stuartLandauRadius_sq hαγ + R ^ 2 * Real.cos_sq_add_sin_sq θ
  refine vec2_eq ?_ ?_ <;> simp only [stuartLandauField_apply, cons_val_zero, cons_val_one] <;>
    rw [hr2, show ω = β - α * δ / γ from rfl] <;> field_simp [hγ] <;> ring

/-- `stuartLandauOrbit` solves the ODE $\dot X = {\bf F}(X)$ when $\alpha\gamma < 0$. -/
theorem stuartLandauOrbit_hasDerivAt (α β γ δ : ℝ) (hαγ : α * γ < 0) (t : ℝ) :
    HasDerivAt (stuartLandauOrbit α β γ δ)
      (stuartLandauField α β γ δ (stuartLandauOrbit α β γ δ t)) t := by
  let R := stuartLandauRadius α γ; let ω := stuartLandauFreq α β γ δ
  have hlin := ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
  exact (stuartLandauField_circle α β γ δ hαγ (ω * t)).symm ▸ hasDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨(((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul R).congr_deriv
        (by simp only [cons_val_zero]; ring),
     (((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul R).congr_deriv
        (by simp only [cons_val_one, cons_val_zero]; ring)⟩)

/-- Invariant-circle embedding $e_0(\phi) = R (\cos \phi_0, \sin \phi_0)$. -/
@[expose] noncomputable def stuartLandauEmbedding (α γ : ℝ) (φ : Torus2Pi 1) : Vec 2 :=
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩; let R := stuartLandauRadius α γ
  AddCircle.liftIco (2 * π) 0 (fun θ : ℝ ↦ ![R * Real.cos θ, R * Real.sin θ]) (φ 0)
theorem stuartLandauEmbedding_def (α γ : ℝ) (φ : Torus2Pi 1) : stuartLandauEmbedding α γ φ =
    let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩; let R := stuartLandauRadius α γ
    AddCircle.liftIco (2 * π) 0 (fun θ : ℝ ↦ ![R * Real.cos θ, R * Real.sin θ]) (φ 0) := rfl
@[simp, grind =] theorem stuartLandauEmbedding_torusCoe (α γ : ℝ) (x : Vec 1) :
    stuartLandauEmbedding α γ (torusCoe x) =
      ![stuartLandauRadius α γ * Real.cos (x 0), stuartLandauRadius α γ * Real.sin (x 0)] :=
  liftIco_twoPi_coe_of_periodic (fun θ ↦ vec2_eq
    (by simp only [cons_val_zero, Real.cos_add_two_pi])
    (by simp only [cons_val_one, cons_val_zero, Real.sin_add_two_pi])) (x 0)

theorem stuartLandauEmbedding_torusDeriv (α γ : ℝ) (φ : Torus2Pi 1) (u : Vec 1) :
    torusDeriv (stuartLandauEmbedding α γ) φ u =
      (u 0 * stuartLandauRadius α γ) • rotTorus φ ![0, 1] := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  let R := stuartLandauRadius α γ; let p0 : Vec 1 →L[ℝ] ℝ := proj 0
  have hvec : HasDerivAt (fun θ : ℝ ↦ ![R * Real.cos θ, R * Real.sin θ])
      ![-(R * Real.sin (x 0)), R * Real.cos (x 0)] (x 0) := hasDerivAt_pi.2 (Fin.forall_fin_two.2
    ⟨((Real.hasDerivAt_cos (x 0)).const_mul R).congr_deriv (by simp only [cons_val_zero]; ring),
     ((Real.hasDerivAt_sin (x 0)).const_mul R).congr_deriv (by rw [cons_val_one, cons_val_zero])⟩)
  rw [torusDeriv_torusCoe, show torusLift (stuartLandauEmbedding α γ) =
    (fun θ ↦ ![R * Real.cos θ, R * Real.sin θ]) ∘ p0 from funext (stuartLandauEmbedding_torusCoe α
      γ), (hvec.hasFDerivAt.comp x p0.hasFDerivAt).fderiv, rotTorus_torusCoe]
  refine vec2_eq ?_ ?_ <;> simp only [comp_apply, ContinuousLinearMap.toSpanSingleton_apply, p0,
    proj_apply, Pi.smul_apply, smul_eq_mul, rot2CLM_apply, cons_val_zero, cons_val_one] <;> ring

theorem stuartLandau_isSmoothOnTorus_embedding (α γ : ℝ) :
    IsSmoothOnTorus (stuartLandauEmbedding α γ) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec 1 ↦ y 0) := (proj 0 : Vec 1 →L[ℝ] ℝ).contDiff
  rw [isSmoothOnTorus_def, show torusLift (stuartLandauEmbedding α γ) = fun y : Vec 1 ↦
    ![stuartLandauRadius α γ * Real.cos (y 0), stuartLandauRadius α γ * Real.sin (y 0)] from
      funext (stuartLandauEmbedding_torusCoe α γ)]
  exact contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_const.mul
    ((Real.contDiff_cos.of_le le_top).comp hp),
    contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp hp)⟩)

/-- Normal-bundle framing $N(\phi)(u) = u_0 e^{i\phi} (\gamma + i\delta)$. -/
@[expose] noncomputable def stuartLandauNormalFrame (γ δ : ℝ) (φ : Torus2Pi 1) :
    Vec 1 →L[ℝ] Vec 2 := (proj 0).smulRight (rotTorus φ ![γ, δ])
@[simp, grind =] theorem stuartLandauNormalFrame_torusCoe (γ δ : ℝ) (x u : Vec 1) :
    stuartLandauNormalFrame γ δ (torusCoe x) u = u 0 • rot2CLM (x 0) ![γ, δ] := by
  rw [stuartLandauNormalFrame, smulRight_apply, proj_apply, rotTorus_torusCoe]

theorem stuartLandau_isSmoothOnTorus_normalFrame (γ δ : ℝ) :
    IsSmoothOnTorus (stuartLandauNormalFrame γ δ) := by
  let p0 : Vec 1 →L[ℝ] ℝ := proj 0
  rw [isSmoothOnTorus_def, show torusLift (stuartLandauNormalFrame γ δ) =
    fun y : Vec 1 ↦ p0.smulRight (rot2CLM (y 0) ![γ, δ]) from funext fun y ↦ by
      ext u i; rw [torusLift_apply, stuartLandauNormalFrame_torusCoe]; rfl]
  exact (ContinuousLinearMap.smulRightL ℝ (Vec 1) (Vec 2) p0).contDiff.comp
    ((rot2CLM_contDiff.comp (p0.contDiff.of_le le_top)).clm_apply contDiff_const)

/-- Normal Floquet operator $L = -2\alpha \cdot \mathrm{id}$ on $\mathbb{R}^1$. -/
@[expose] noncomputable def stuartLandauFloquetOp (α : ℝ) : Vec 1 →L[ℝ] Vec 1 :=
  (-2 * α) • ContinuousLinearMap.id ℝ (Vec 1)
@[simp, grind =] theorem stuartLandauFloquetOp_apply (α : ℝ) (u : Vec 1) :
    stuartLandauFloquetOp α u = (-2 * α) • u := rfl

theorem stuartLandau_isTransverseSplitting (α γ δ : ℝ) (hαγ : α * γ < 0) :
    IsTransverseSplitting (stuartLandauEmbedding α γ) (stuartLandauNormalFrame γ δ) := by
  rw [isTransverseSplitting_iff_existsUnique (by decide : 1 ≤ 2)]
  intro φ v; obtain ⟨x, rfl⟩ := surjective_torusCoe φ; let R := stuartLandauRadius α γ
  have hR := (stuartLandauRadius_pos hαγ).ne'; have hγ := right_ne_zero_of_mul hαγ.ne
  let w : Vec 2 := rot2CLM (-x 0) v; have hv : v = rot2CLM (x 0) w := by
    dsimp only [w]; rw [← comp_apply, rot2CLM_comp, add_neg_cancel, rot2CLM_zero, id_apply]
  have hrot_mul (u₁ w₁ : ℝ) : torusDeriv (stuartLandauEmbedding α γ) (torusCoe x) (fun _ ↦ u₁) +
      stuartLandauNormalFrame γ δ (torusCoe x) (fun _ ↦ w₁) =
      rot2CLM (x 0) ![w₁ * γ, u₁ * R + w₁ * δ] := by
    rw [stuartLandauEmbedding_torusDeriv, stuartLandauNormalFrame_torusCoe, rotTorus_torusCoe]
    refine vec2_eq ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rot2CLM_apply,
      cons_val_zero, cons_val_one] <;> ring
  refine ⟨(fun _ ↦ (w 1 - (δ / γ) * w 0) / R, fun _ ↦ w 0 / γ), ?_, ?_⟩
  · dsimp only; rw [hrot_mul, div_mul_cancel₀ _ hγ,
      show (w 1 - δ / γ * w 0) / R * R + w 0 / γ * δ = w 1 by rw [div_mul_cancel₀ _ hR]; ring,
      show ![w 0, w 1] = w from vec2_eq rfl rfl, ← hv]
  · rintro ⟨u, z⟩ huz; dsimp only at huz
    rw [show u = fun _ ↦ u 0 from vec1_eq rfl, show z = fun _ ↦ z 0 from vec1_eq rfl,
      hrot_mul] at huz
    have hback := congrArg (rot2CLM (-x 0)) huz
    rw [← comp_apply, rot2CLM_comp, neg_add_cancel, rot2CLM_zero, id_apply] at hback
    have hz0 : z 0 = w 0 / γ := eq_div_of_mul_eq hγ (congrFun hback 0)
    have hw1 : u 0 * R + z 0 * δ = w 1 := congrFun hback 1
    exact Prod.ext (vec1_eq (eq_div_of_mul_eq hR (by rw [← hw1, hz0]; ring))) (vec1_eq hz0)

private theorem complexifyCLM_eq_re_add_im {k : ℕ} (T : Vec k →L[ℝ] Vec k) (u : Fin k → ℂ) :
    complexifyCLM T u = (fun r ↦ (T (fun s ↦ (u s).re) r : ℂ)) +
      Complex.I • (fun r ↦ (T (fun s ↦ (u s).im) r : ℂ)) := by
  have hu : u = (fun s ↦ ((u s).re : ℂ)) + Complex.I • (fun s ↦ ((u s).im : ℂ)) := funext fun s ↦
    by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  conv_lhs => rw [hu, map_add, map_smul, complexifyCLM_ofReal, complexifyCLM_ofReal]

private theorem isHyperbolicLinearMap_smul_id_fin_one {c : ℝ} (hc : c ≠ 0) :
    IsHyperbolicLinearMap (c • ContinuousLinearMap.id ℝ (Vec 1)) := by
  rw [isHyperbolicLinearMap_iff_bijective]; intro y
  have hT (u : Fin 1 → ℂ) :
      complexifyCLM (c • ContinuousLinearMap.id ℝ (Vec 1)) u = (c : ℂ) • u := by
    rw [complexifyCLM_eq_re_add_im]; ext i; apply Complex.ext <;> simp
  have hsc : Complex.I * (y : ℂ) - c ≠ 0 :=
    fun h ↦ hc (neg_eq_zero.1 <| by simpa using congrArg Complex.re h)
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ ⟨(Complex.I * (y : ℂ) - c)⁻¹ • w, ?_⟩⟩
  · dsimp only at hu; rw [hT, hT, ← sub_smul, ← sub_smul] at hu
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using
      congrArg ((Complex.I * (y : ℂ) - c)⁻¹ • ·) hu
  · dsimp only; rw [hT, ← sub_smul, smul_smul, mul_inv_cancel₀ hsc, one_smul]

/-- Under $\alpha\gamma < 0$ and $\alpha\delta - \beta\gamma \neq 0$, the circular periodic
orbit of the Stuart–Landau oscillator is an embedded normally hyperbolic reducible torus with
frequency $\omega = \beta - \alpha\delta/\gamma$, normal framing
$N(\phi)(u) = u_0 e^{i\phi}(\gamma + i\delta)$, and Floquet operator $L = -2\alpha$. -/
theorem stuartLandau_isNormallyHyperbolicWith (α β γ δ : ℝ) (hαγ : α * γ < 0)
    (hω : α * δ - β * γ ≠ 0) :
    IsNormallyHyperbolicWith (stuartLandauField α β γ δ) (stuartLandauEmbedding α γ)
      (fun _ ↦ stuartLandauFreq α β γ δ) (stuartLandauNormalFrame γ δ)
      (stuartLandauFloquetOp α) := by
  let e₀ := stuartLandauEmbedding α γ; let ω₀ := stuartLandauFreq α β γ δ
  let ω : Vec 1 := fun _ ↦ ω₀; let N := stuartLandauNormalFrame γ δ
  let L := stuartLandauFloquetOp α; let F := stuartLandauField α β γ δ
  have hR_pos := stuartLandauRadius_pos hαγ; have hR2 := stuartLandauRadius_sq hαγ
  have hγ := right_ne_zero_of_mul hαγ.ne; have hω_ne := stuartLandauFreq_ne_zero hαγ hω
  have he₀_cd := stuartLandau_isSmoothOnTorus_embedding α γ
  have hN_cd := stuartLandau_isSmoothOnTorus_normalFrame γ δ
  have htrans := stuartLandau_isTransverseSplitting α γ δ hαγ
  have hconj : IsSemiConjugate e₀ ω F := fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hcurve : (fun s : ℝ ↦ e₀ (torusCoe x + torusCoe (s • ω))) =
        fun s : ℝ ↦ stuartLandauOrbit α β γ δ (ω₀⁻¹ * x 0 + s) := funext fun s ↦ by
      have harg : x 0 + s * ω₀ = ω₀ * (ω₀⁻¹ * x 0 + s) := by
        rw [mul_add, mul_inv_cancel_left₀ hω_ne, mul_comm s]
      dsimp only [e₀]; rw [← torusCoe_add, stuartLandauEmbedding_torusCoe]
      simp only [stuartLandauOrbit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ω, harg]; rfl
    have he0 := congrFun hcurve 0
    have hflow := hasDerivAt_torusFlow_of_smooth he₀_cd ω (torusCoe x) 0
    rw [← torusCoe_add, zero_smul, add_zero] at he0 hflow
    refine hflow.unique ?_; rw [hcurve, he0]; simpa only [Function.comp_def, one_smul] using
      (stuartLandauOrbit_hasDerivAt α β γ δ hαγ (ω₀⁻¹ * x 0 + 0)).scomp 0
        ((hasDerivAt_id' 0).const_add (ω₀⁻¹ * x 0))
  have hemb : IsEmbeddingOnTorus e₀ := by
    refine ⟨he₀_cd, fun φ₁ φ₂ h ↦ ?_, htrans.injective_tangent (by decide : 1 ≤ 2)⟩
    obtain ⟨x₁, rfl⟩ := surjective_torusCoe φ₁; obtain ⟨x₂, rfl⟩ := surjective_torusCoe φ₂
    dsimp only [e₀] at h; rw [stuartLandauEmbedding_torusCoe, stuartLandauEmbedding_torusCoe] at h
    have hcos : Real.cos (x₁ 0) = Real.cos (x₂ 0) := mul_left_cancel₀ hR_pos.ne' (congrFun h 0)
    have hsin : Real.sin (x₁ 0) = Real.sin (x₂ 0) := mul_left_cancel₀ hR_pos.ne' (congrFun h 1)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((x₁ 0 : ℂ) * Complex.I) = Complex.exp ((x₂ 0 : ℂ) * Complex.I) by
        simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin])
    have him : x₁ 0 = x₂ 0 + (k : ℝ) * (2 * π) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
    ext i; fin_cases i; change (x₁ 0 : AddCircle (2 * π)) = x₂ 0
    rw [QuotientAddGroup.eq_iff_sub_mem, show x₁ 0 - x₂ 0 = (k : ℝ) * (2 * π) by linarith]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, zsmul_eq_mul _ _⟩
  have hpde : ∀ φ : Torus2Pi 1,
      torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F (e₀ φ)).comp (N φ) := by
    intro φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ; refine ContinuousLinearMap.ext fun u ↦ ?_
    let p0 : Vec 1 →L[ℝ] ℝ := proj 0; let S := ContinuousLinearMap.smulRightL ℝ (Vec 1) (Vec 2) p0
    have hdirN : torusDirDeriv ω N (torusCoe x) u = (ω₀ * u 0) •
        ![-(Real.sin (x 0) * γ + Real.cos (x 0) * δ),
          Real.cos (x 0) * γ - Real.sin (x 0) * δ] := by
      rw [torusDirDeriv_torusCoe ω (hN_cd.differentiable (by simp) _), show torusLift N = ⇑S ∘
        (fun θ : ℝ ↦ rot2CLM θ ![γ, δ]) ∘ ⇑p0 from funext fun y ↦ by
          ext w i; rw [torusLift_apply, stuartLandauNormalFrame_torusCoe]; rfl,
        (S.hasFDerivAt.comp x ((rot2CLM_apply_hasDerivAt (x 0) ![γ, δ]).hasFDerivAt.comp x
          p0.hasFDerivAt)).fderiv]
      change u 0 • (ω₀ • ![-(Real.sin (x 0) * ![γ, δ] 0 + Real.cos (x 0) * ![γ, δ] 1),
        Real.cos (x 0) * ![γ, δ] 0 - Real.sin (x 0) * ![γ, δ] 1]) = _
      simp only [cons_val_zero, cons_val_one, smul_smul, mul_comm]
    rw [add_apply, comp_apply, comp_apply, hdirN]; simp only [N, L, e₀, F,
      stuartLandauNormalFrame_torusCoe, stuartLandauFloquetOp_apply, stuartLandauEmbedding_torusCoe,
      stuartLandauField_fderiv, rot2CLM_apply, cons_val_zero, cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq (x 0); generalize stuartLandauRadius α γ = R at hR2 ⊢
    have hr2 : (R * Real.cos (x 0)) ^ 2 + (R * Real.sin (x 0)) ^ 2 = -α / γ := by
      rw [← hR2]; linear_combination R ^ 2 * hcs
    have hdot : (R * Real.cos (x 0)) * (u 0 * (Real.cos (x 0) * γ - Real.sin (x 0) * δ)) +
        (R * Real.sin (x 0)) * (u 0 * (Real.sin (x 0) * γ + Real.cos (x 0) * δ)) =
        u 0 * R * γ := by linear_combination u 0 * R * γ * hcs
    have hαR : α = -γ * R ^ 2 := by rw [hR2]; field_simp [hγ]
    refine vec2_eq ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero,
      cons_val_one]
    all_goals rw [show ω₀ = β - α * δ / γ from rfl, hr2, hdot, hαR]; field_simp [hγ]; ring
  exact ⟨⟨by decide, hemb, hconj, hN_cd, htrans,
      (variationalparametrisation he₀_cd hconj hN_cd).2 hpde⟩,
    isHyperbolicLinearMap_smul_id_fin_one (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hαγ.ne))⟩

/-- Base oblique projection $\pi(0)(x, y) = (0, y - (\delta/\gamma)x)$ at $\phi = 0$. -/
@[expose] noncomputable def stuartLandauProj0 (γ δ : ℝ) : Vec 2 →L[ℝ] Vec 2 :=
  matrixToCLM !![0, 0; -(δ / γ), 1]
@[simp, grind =] theorem stuartLandauProj0_apply (γ δ : ℝ) (v : Vec 2) :
    stuartLandauProj0 γ δ v = ![0, v 1 - (δ / γ) * v 0] := by
  rw [stuartLandauProj0, matrixToCLM_mulVec]; refine vec2_eq ?_ ?_ <;> simp only [Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one] <;> ring

/-- Oblique projection $\pi(\phi) = e^{i\phi} \circ \pi(0) \circ e^{-i\phi}$. -/
@[expose] noncomputable def stuartLandauProj (γ δ : ℝ) (φ : Torus2Pi 1) : Vec 2 →L[ℝ] Vec 2 :=
  (rotTorus φ).comp ((stuartLandauProj0 γ δ).comp (rotTorus (-φ)))
theorem stuartLandauProj_def (γ δ : ℝ) (φ : Torus2Pi 1) : stuartLandauProj γ δ φ =
    (rotTorus φ).comp ((stuartLandauProj0 γ δ).comp (rotTorus (-φ))) := rfl
@[simp, grind =] theorem stuartLandauProj_torusCoe (γ δ : ℝ) (x : Vec 1) :
    stuartLandauProj γ δ (torusCoe x) =
      (rot2CLM (x 0)).comp ((stuartLandauProj0 γ δ).comp (rot2CLM (-x 0))) := by
  rw [stuartLandauProj_def, ← torusCoe_neg, rotTorus_torusCoe, rotTorus_torusCoe]; rfl

/-- The oblique projection $\pi(\phi)$ fixes the tangent vector $i e^{i\phi}$. -/
@[simp] theorem stuartLandauProj_tangent (γ δ : ℝ) (φ : Torus2Pi 1) :
    stuartLandauProj γ δ φ (rotTorus φ ![0, 1]) = rotTorus φ ![0, 1] := by
  rw [stuartLandauProj_def, comp_apply, comp_apply, rotTorus_neg_apply, stuartLandauProj0_apply]
  simp only [cons_val_zero, cons_val_one, mul_zero, sub_zero]

/-- The oblique projection $\pi(\phi)$ annihilates $e^{i\phi}(\gamma + i\delta)$ when
$\gamma \neq 0$. -/
@[simp] theorem stuartLandauProj_normal (γ δ : ℝ) (hγ : γ ≠ 0) (φ : Torus2Pi 1) :
    stuartLandauProj γ δ φ (rotTorus φ ![γ, δ]) = 0 := by
  rw [stuartLandauProj_def, comp_apply, comp_apply, rotTorus_neg_apply, stuartLandauProj0_apply,
    show ![0, ![γ, δ] 1 - (δ / γ) * ![γ, δ] 0] = (0 : Vec 2) from
      vec2_eq rfl (by change δ - (δ / γ) * γ = 0; field_simp [hγ]; ring), map_zero]

/-- Identification of `stuartLandauProj` with `torusObliqueProj` from `ObliqueProjection.lean`. -/
theorem stuartLandauProj_eq_torusObliqueProj (α γ δ : ℝ) (hαγ : α * γ < 0) (φ : Torus2Pi 1) :
    stuartLandauProj γ δ φ =
      torusObliqueProj (stuartLandauEmbedding α γ) (stuartLandauNormalFrame γ δ) φ := by
  obtain ⟨_, _, hleft, hright, ⟨_, _, huniq⟩, _⟩ :=
    projectionprop (by decide : 1 ≤ 2) (stuartLandau_isTransverseSplitting α γ δ hαγ φ)
  refine (huniq _ ⟨by ext u i; rw [comp_apply, stuartLandauEmbedding_torusDeriv, map_smul,
    stuartLandauProj_tangent], by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ; ext u i
    rw [comp_apply, stuartLandauNormalFrame_torusCoe, map_smul, ← rotTorus_torusCoe,
      stuartLandauProj_normal γ δ (right_ne_zero_of_mul hαγ.ne), smul_zero, zero_apply]⟩).trans
    (huniq _ ⟨hleft, hright⟩).symm

/-! ### 2. Product combinators and Lemma `\ref{productreduciblelemma}` -/

/-- Canonical continuous linear equivalence `(Vec M₁ × Vec M₂) ≃L[ℝ] Vec (M₁ + M₂)`. -/
@[expose] def sumVecEquiv (M₁ M₂ : ℕ) : (Vec M₁ × Vec M₂) ≃L[ℝ] Vec (M₁ + M₂) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  invFun y := (fun i ↦ y (finSumFinEquiv (Sum.inl i)), fun j ↦ y (finSumFinEquiv (Sum.inr j)))
  map_add' _ _ := funext fun k ↦ by rcases h : finSumFinEquiv.symm k with i | j <;>
    simp only [h, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  map_smul' _ _ := funext fun k ↦ by rcases h : finSumFinEquiv.symm k with i | j <;>
    simp only [h, Sum.elim_inl, Sum.elim_inr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply]
  left_inv _ := Prod.ext (funext fun _ ↦ by simp only [Equiv.symm_apply_apply, Sum.elim_inl])
    (funext fun _ ↦ by simp only [Equiv.symm_apply_apply, Sum.elim_inr])
  right_inv y := funext fun k ↦ by rcases h : finSumFinEquiv.symm k with i | j <;> simp only
    [h, Sum.elim_inl, Sum.elim_inr] <;> rw [← h, finSumFinEquiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun k ↦ by
    rcases finSumFinEquiv.symm k with i | j <;>
      [exact (continuous_apply i).comp continuous_fst;
       exact (continuous_apply j).comp continuous_snd]
  continuous_invFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
@[simp, grind =] theorem sumVecEquiv_apply (M₁ M₂ : ℕ) (p : Vec M₁ × Vec M₂)
    (k : Fin (M₁ + M₂)) : sumVecEquiv M₁ M₂ p k = Sum.elim p.1 p.2 (finSumFinEquiv.symm k) := rfl
@[simp, grind =] theorem sumVecEquiv_symm_fst (M₁ M₂ : ℕ) (y : Vec (M₁ + M₂)) (i : Fin M₁) :
    ((sumVecEquiv M₁ M₂).symm y).1 i = y (finSumFinEquiv (Sum.inl i)) := rfl
@[simp, grind =] theorem sumVecEquiv_symm_snd (M₁ M₂ : ℕ) (y : Vec (M₁ + M₂)) (j : Fin M₂) :
    ((sumVecEquiv M₁ M₂).symm y).2 j = y (finSumFinEquiv (Sum.inr j)) := rfl

/-- Canonical bijection `(Torus2Pi m₁ × Torus2Pi m₂) ≃ Torus2Pi (m₁ + m₂)`. -/
@[expose] def sumTorusEquiv (m₁ m₂ : ℕ) : (Torus2Pi m₁ × Torus2Pi m₂) ≃ Torus2Pi (m₁ + m₂) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  invFun φ := (fun i ↦ φ (finSumFinEquiv (Sum.inl i)), fun j ↦ φ (finSumFinEquiv (Sum.inr j)))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp only [Equiv.symm_apply_apply, Sum.elim_inl])
    (funext fun _ ↦ by simp only [Equiv.symm_apply_apply, Sum.elim_inr])
  right_inv φ := funext fun k ↦ by rcases h : finSumFinEquiv.symm k with i | j <;> simp only
    [h, Sum.elim_inl, Sum.elim_inr] <;> rw [← h, finSumFinEquiv.apply_symm_apply]
@[simp, grind =] theorem sumTorusEquiv_torusCoe {m₁ m₂ : ℕ} (x₁ : Vec m₁) (x₂ : Vec m₂) :
    sumTorusEquiv m₁ m₂ (torusCoe x₁, torusCoe x₂) = torusCoe (sumVecEquiv m₁ m₂ (x₁, x₂)) := by
  ext k; rcases h : finSumFinEquiv.symm k with i | j <;> simp only [sumTorusEquiv, Equiv.coe_fn_mk,
    torusCoe_apply, sumVecEquiv_apply, h, Sum.elim_inl, Sum.elim_inr]
@[simp, grind =] theorem sumTorusEquiv_symm_torusCoe {m₁ m₂ : ℕ} (x : Vec (m₁ + m₂)) :
    (sumTorusEquiv m₁ m₂).symm (torusCoe x) =
      (torusCoe ((sumVecEquiv m₁ m₂).symm x).1, torusCoe ((sumVecEquiv m₁ m₂).symm x).2) := rfl

/-- Canonical continuous linear equivalence `Vec p ≃L[ℝ] Vec q` induced by `h : p = q`. -/
@[expose] def vecCastEquiv {p q : ℕ} (h : p = q) : Vec p ≃L[ℝ] Vec q where
  toFun x i := x (Fin.cast h.symm i); invFun y j := y (Fin.cast h j)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _
@[simp, grind =] theorem vecCastEquiv_apply {p q : ℕ} (h : p = q) (x : Vec p) (i : Fin q) :
    vecCastEquiv h x i = x (Fin.cast h.symm i) := rfl
@[simp, grind =] theorem vecCastEquiv_symm_apply {p q : ℕ} (h : p = q) (y : Vec q) (j : Fin p) :
    (vecCastEquiv h).symm y j = y (Fin.cast h j) := rfl

/-- Normal equivalence `Vec (M₁ - m₁) × Vec (M₂ - m₂) ≃L[ℝ] Vec (M₁ + M₂ - (m₁ + m₂))`. -/
@[expose] noncomputable def productNormalEquiv {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂) :
    (Vec (M₁ - m₁) × Vec (M₂ - m₂)) ≃L[ℝ] Vec ((M₁ + M₂) - (m₁ + m₂)) :=
  (sumVecEquiv (M₁ - m₁) (M₂ - m₂)).trans
    (vecCastEquiv (by omega : (M₁ - m₁) + (M₂ - m₂) = (M₁ + M₂) - (m₁ + m₂)))

/-- The product vector field ${\bf F}_0(x_1, x_2) = ({\bf F}_1(x_1), {\bf F}_2(x_2))$. -/
@[expose] noncomputable def productVectorField {M₁ M₂ : ℕ} (F₁ : Vec M₁ → Vec M₁)
    (F₂ : Vec M₂ → Vec M₂) (x : Vec (M₁ + M₂)) : Vec (M₁ + M₂) :=
  let p := (sumVecEquiv M₁ M₂).symm x; sumVecEquiv M₁ M₂ (F₁ p.1, F₂ p.2)
@[simp, grind =] theorem productVectorField_apply {M₁ M₂ : ℕ} (F₁ : Vec M₁ → Vec M₁)
    (F₂ : Vec M₂ → Vec M₂) (x : Vec (M₁ + M₂)) : productVectorField F₁ F₂ x = sumVecEquiv M₁ M₂
      (F₁ ((sumVecEquiv M₁ M₂).symm x).1, F₂ ((sumVecEquiv M₁ M₂).symm x).2) := rfl

theorem fderiv_productVectorField {M₁ M₂ : ℕ} {F₁ : Vec M₁ → Vec M₁} {F₂ : Vec M₂ → Vec M₂}
    {x : Vec (M₁ + M₂)} (hF₁ : DifferentiableAt ℝ F₁ ((sumVecEquiv M₁ M₂).symm x).1)
    (hF₂ : DifferentiableAt ℝ F₂ ((sumVecEquiv M₁ M₂).symm x).2) (v : Vec (M₁ + M₂)) :
    fderiv ℝ (productVectorField F₁ F₂) x v = sumVecEquiv M₁ M₂
      (fderiv ℝ F₁ ((sumVecEquiv M₁ M₂).symm x).1 ((sumVecEquiv M₁ M₂).symm v).1,
       fderiv ℝ F₂ ((sumVecEquiv M₁ M₂).symm x).2 ((sumVecEquiv M₁ M₂).symm v).2) := by
  let S := (sumVecEquiv M₁ M₂).symm.toContinuousLinearMap
  have hfull : HasFDerivAt (productVectorField F₁ F₂) _ x := (sumVecEquiv M₁ M₂).hasFDerivAt.comp x
    ((hF₁.hasFDerivAt.comp x ((ContinuousLinearMap.fst ℝ _ _).comp S).hasFDerivAt).prodMk
      (hF₂.hasFDerivAt.comp x ((ContinuousLinearMap.snd ℝ _ _).comp S).hasFDerivAt))
  rw [hfull.fderiv]; rfl

/-- The product torus map $e_0(\phi_1, \phi_2) = (e_1(\phi_1), e_2(\phi_2))$. -/
@[expose] noncomputable def productTorusEmbedding {m₁ m₂ M₁ M₂ : ℕ} (e₁ : Torus2Pi m₁ → Vec M₁)
    (e₂ : Torus2Pi m₂ → Vec M₂) (φ : Torus2Pi (m₁ + m₂)) : Vec (M₁ + M₂) :=
  let ψ := (sumTorusEquiv m₁ m₂).symm φ; sumVecEquiv M₁ M₂ (e₁ ψ.1, e₂ ψ.2)
@[simp, grind =] theorem productTorusEmbedding_apply {m₁ m₂ M₁ M₂ : ℕ} (e₁ : Torus2Pi m₁ → Vec M₁)
    (e₂ : Torus2Pi m₂ → Vec M₂) (φ : Torus2Pi (m₁ + m₂)) : productTorusEmbedding e₁ e₂ φ =
      sumVecEquiv M₁ M₂
        (e₁ ((sumTorusEquiv m₁ m₂).symm φ).1, e₂ ((sumTorusEquiv m₁ m₂).symm φ).2) := rfl

private theorem torusDeriv_productTorusEmbedding {m₁ m₂ M₁ M₂ : ℕ} {e₁ : Torus2Pi m₁ → Vec M₁}
    {e₂ : Torus2Pi m₂ → Vec M₂} (he₁ : Differentiable ℝ (torusLift e₁))
    (he₂ : Differentiable ℝ (torusLift e₂)) (φ : Torus2Pi (m₁ + m₂)) (u : Vec (m₁ + m₂)) :
    torusDeriv (productTorusEmbedding e₁ e₂) φ u = sumVecEquiv M₁ M₂
      (torusDeriv e₁ ((sumTorusEquiv m₁ m₂).symm φ).1 ((sumVecEquiv m₁ m₂).symm u).1,
       torusDeriv e₂ ((sumTorusEquiv m₁ m₂).symm φ).2 ((sumVecEquiv m₁ m₂).symm u).2) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ; let S := (sumVecEquiv m₁ m₂).symm.toContinuousLinearMap
  let p₁ := (ContinuousLinearMap.fst ℝ (Vec m₁) (Vec m₂)).comp S
  let p₂ := (ContinuousLinearMap.snd ℝ (Vec m₁) (Vec m₂)).comp S
  have hfull : HasFDerivAt (⇑(sumVecEquiv M₁ M₂) ∘
      fun y : Vec (m₁ + m₂) ↦ (torusLift e₁ (p₁ y), torusLift e₂ (p₂ y))) _ x :=
    (sumVecEquiv M₁ M₂).hasFDerivAt.comp x (((he₁ (p₁ x)).hasFDerivAt.comp x
      p₁.hasFDerivAt).prodMk ((he₂ (p₂ x)).hasFDerivAt.comp x p₂.hasFDerivAt))
  rw [torusDeriv_torusCoe, show torusLift (productTorusEmbedding e₁ e₂) = ⇑(sumVecEquiv M₁ M₂) ∘
    fun y : Vec (m₁ + m₂) ↦ (torusLift e₁ (p₁ y), torusLift e₂ (p₂ y)) from rfl, hfull.fderiv,
    sumTorusEquiv_symm_torusCoe]; simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.prod_apply, p₁, p₂, torusDeriv_torusCoe]; rfl

/-- Normal-bundle framing $N(\phi_1, \phi_2)(u_1, u_2) = (N_1(\phi_1) u_1, N_2(\phi_2) u_2)$. -/
@[expose] noncomputable def productNormalFrame {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂)
    (N₁ : Torus2Pi m₁ → (Vec (M₁ - m₁) →L[ℝ] Vec M₁))
    (N₂ : Torus2Pi m₂ → (Vec (M₂ - m₂) →L[ℝ] Vec M₂))
    (φ : Torus2Pi (m₁ + m₂)) : Vec ((M₁ + M₂) - (m₁ + m₂)) →L[ℝ] Vec (M₁ + M₂) :=
  let ψ := (sumTorusEquiv m₁ m₂).symm φ
  (sumVecEquiv M₁ M₂).toContinuousLinearMap.comp
    (((N₁ ψ.1).prodMap (N₂ ψ.2)).comp (productNormalEquiv hm₁ hm₂).symm.toContinuousLinearMap)
@[simp, grind =] theorem productNormalFrame_apply {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂)
    (N₁ : Torus2Pi m₁ → (Vec (M₁ - m₁) →L[ℝ] Vec M₁))
    (N₂ : Torus2Pi m₂ → (Vec (M₂ - m₂) →L[ℝ] Vec M₂)) (φ : Torus2Pi (m₁ + m₂))
    (u : Vec ((M₁ + M₂) - (m₁ + m₂))) : productNormalFrame hm₁ hm₂ N₁ N₂ φ u = sumVecEquiv M₁ M₂
      (N₁ ((sumTorusEquiv m₁ m₂).symm φ).1 ((productNormalEquiv hm₁ hm₂).symm u).1,
       N₂ ((sumTorusEquiv m₁ m₂).symm φ).2 ((productNormalEquiv hm₁ hm₂).symm u).2) := rfl

/-- Block-diagonal Floquet operator $L(u_1, u_2) = (L_1 u_1, L_2 u_2)$. -/
@[expose] noncomputable def productFloquetOp {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂)
    (L₁ : Vec (M₁ - m₁) →L[ℝ] Vec (M₁ - m₁)) (L₂ : Vec (M₂ - m₂) →L[ℝ] Vec (M₂ - m₂)) :
    Vec ((M₁ + M₂) - (m₁ + m₂)) →L[ℝ] Vec ((M₁ + M₂) - (m₁ + m₂)) :=
  (productNormalEquiv hm₁ hm₂).toContinuousLinearMap.comp
    ((L₁.prodMap L₂).comp (productNormalEquiv hm₁ hm₂).symm.toContinuousLinearMap)
@[simp, grind =] theorem productFloquetOp_apply {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂)
    (L₁ : Vec (M₁ - m₁) →L[ℝ] Vec (M₁ - m₁)) (L₂ : Vec (M₂ - m₂) →L[ℝ] Vec (M₂ - m₂))
    (u : Vec ((M₁ + M₂) - (m₁ + m₂))) : productFloquetOp hm₁ hm₂ L₁ L₂ u =
      productNormalEquiv hm₁ hm₂ (L₁ ((productNormalEquiv hm₁ hm₂).symm u).1,
        L₂ ((productNormalEquiv hm₁ hm₂).symm u).2) := rfl

private theorem isHyperbolicLinearMap_sigma_iff {ι : Type*} {k : ι → ℕ} {K : ℕ}
    (σ : (Σ j : ι, Fin (k j)) ≃ Fin K) (e : ((j : ι) → Vec (k j)) ≃L[ℝ] Vec K)
    (he : ∀ x i, e x i = x (σ.symm i).1 (σ.symm i).2)
    (L : (j : ι) → (Vec (k j) →L[ℝ] Vec (k j))) :
    IsHyperbolicLinearMap (e.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun j ↦
      (L j).comp (proj j)).comp e.symm.toContinuousLinearMap)) ↔
      ∀ j, IsHyperbolicLinearMap (L j) := by
  let L_tot := e.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j ↦ (L j).comp (proj j)).comp e.symm.toContinuousLinearMap)
  let eC : ((j : ι) → (Fin (k j) → ℂ)) ≃ (Fin K → ℂ) :=
    { toFun := fun w i ↦ w (σ.symm i).1 (σ.symm i).2, invFun := fun v j r ↦ v (σ ⟨j, r⟩)
      left_inv := fun w ↦ funext fun j ↦ funext fun r ↦
        congrArg (fun p : Σ j : ι, Fin (k j) ↦ w p.1 p.2) (σ.symm_apply_apply ⟨j, r⟩)
      right_inv := fun v ↦ funext fun i ↦ congrArg v (σ.apply_symm_apply i) }
  have hLin x : L_tot (e x) = e (fun j ↦ L j (x j)) := by
    ext i; simp only [L_tot, comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]; rfl
  have hL_tot w : complexifyCLM L_tot (eC w) = eC (fun j ↦ complexifyCLM (L j) (w j)) := by
    rw [complexifyCLM_eq_re_add_im L_tot (eC w), show (fun s ↦ (eC w s).re) =
      e (fun j r ↦ (w j r).re) from funext fun i ↦ (he (fun j r ↦ (w j r).re) i).symm,
      show (fun s ↦ (eC w s).im) = e (fun j r ↦ (w j r).im) from
        funext fun i ↦ (he (fun j r ↦ (w j r).im) i).symm, hLin, hLin]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, eC, Equiv.coe_fn_mk,
      complexifyCLM_eq_re_add_im]
  rw [isHyperbolicLinearMap_iff_bijective]; simp only [isHyperbolicLinearMap_iff_bijective]
  have hcomm (y : ℝ) : (fun v : Fin K → ℂ ↦ (Complex.I * (y : ℂ)) • v - complexifyCLM L_tot v) ∘
      eC = eC ∘ fun w ↦ fun j ↦ (Complex.I * (y : ℂ)) • w j - complexifyCLM (L j) (w j) := by
    ext w i; simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hL_tot]; rfl
  refine ⟨fun h j y ↦ ?_, fun h y ↦ (eC.bijective.of_comp_iff _).1 (hcomm y ▸ eC.bijective.comp
    ⟨fun w₁ w₂ hw ↦ funext fun j ↦ (h j y).1 (congrFun hw j),
     fun f ↦ by choose w hw using fun j ↦ (h j y).2 (f j); exact ⟨w, funext hw⟩⟩)⟩
  have hbij := (eC.bijective.of_comp_iff' _).1 (hcomm y ▸ (h y).comp eC.bijective); classical
  let f (u : Fin (k j) → ℂ) : (i : ι) → Fin (k i) → ℂ := Function.update 0 j u
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ ?_⟩
  · simpa only [f, Function.update_self] using congrFun (@hbij.1 (f u₁) (f u₂) (funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simpa only [f, Function.update_self] using hu
      · simp only [f, Function.update_of_ne hi, Pi.zero_apply, smul_zero, map_zero, sub_self])) j
  · obtain ⟨g, hg⟩ := hbij.2 (f w)
    exact ⟨g j, by simpa only [f, Function.update_self] using congrFun hg j⟩

/-- Hyperbolicity of `productFloquetOp` is equivalent to hyperbolicity of `L₁` and `L₂`. -/
theorem isHyperbolicLinearMap_productFloquetOp {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂)
    (L₁ : Vec (M₁ - m₁) →L[ℝ] Vec (M₁ - m₁)) (L₂ : Vec (M₂ - m₂) →L[ℝ] Vec (M₂ - m₂)) :
    IsHyperbolicLinearMap (productFloquetOp hm₁ hm₂ L₁ L₂) ↔
      IsHyperbolicLinearMap L₁ ∧ IsHyperbolicLinearMap L₂ := by
  let k : Bool → ℕ := Bool.rec (M₂ - m₂) (M₁ - m₁); let K : ℕ := (M₁ + M₂) - (m₁ + m₂)
  have hK : (M₁ - m₁) + (M₂ - m₂) = K := by omega
  let sumBool : (Σ b : Bool, Fin (k b)) ≃ Fin (M₁ - m₁) ⊕ Fin (M₂ - m₂) :=
    ⟨fun | ⟨true, r⟩ => Sum.inl r | ⟨false, r⟩ => Sum.inr r, Sum.elim (⟨true, ·⟩) (⟨false, ·⟩),
     fun | ⟨true, _⟩ => rfl | ⟨false, _⟩ => rfl, fun | Sum.inl _ => rfl | Sum.inr _ => rfl⟩
  let σ : (Σ b : Bool, Fin (k b)) ≃ Fin K := sumBool.trans (finSumFinEquiv.trans (finCongr hK))
  let e : ((b : Bool) → Vec (k b)) ≃L[ℝ] Vec K :=
    { toFun := fun x i ↦ x (σ.symm i).1 (σ.symm i).2, invFun := fun y b r ↦ y (σ ⟨b, r⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun b ↦ funext fun r ↦
        congrArg (fun p : Σ b : Bool, Fin (k b) ↦ x p.1 p.2) (σ.symm_apply_apply ⟨b, r⟩)
      right_inv := fun y ↦ funext fun i ↦ congrArg y (σ.apply_symm_apply i)
      continuous_toFun := continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _)
      continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _ }
  let L_bool : (b : Bool) → (Vec (k b) →L[ℝ] Vec (k b)) := Bool.rec L₂ L₁
  have hL : productFloquetOp hm₁ hm₂ L₁ L₂ = e.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun b ↦ (L_bool b).comp (proj b)).comp
        e.symm.toContinuousLinearMap) := by
    ext x i; have hs : finSumFinEquiv.symm (Fin.cast hK.symm i) = sumBool (σ.symm i) := by
      simp only [σ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Equiv.apply_symm_apply]
    change Sum.elim (L₁ _) (L₂ _) (finSumFinEquiv.symm (Fin.cast hK.symm i)) =
      L_bool (σ.symm i).1 (fun j ↦ x (σ ⟨(σ.symm i).1, j⟩)) (σ.symm i).2
    rw [hs]; rcases σ.symm i with ⟨b, r⟩; cases b <;> rfl
  rw [hL]; exact (isHyperbolicLinearMap_sigma_iff σ e (fun _ _ ↦ rfl) L_bool).trans
    ⟨fun h ↦ ⟨h true, h false⟩, fun ⟨h1, h2⟩ b ↦ match b with | true => h1 | false => h2⟩

private noncomputable def productNormalBlock {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : m₁ ≤ M₁) (hm₂ : m₂ ≤ M₂) :
    ((Vec (M₁ - m₁) →L[ℝ] Vec M₁) × (Vec (M₂ - m₂) →L[ℝ] Vec M₂)) →L[ℝ]
      (Vec ((M₁ + M₂) - (m₁ + m₂)) →L[ℝ] Vec (M₁ + M₂)) := LinearMap.toContinuousLinearMap
  { toFun := fun p ↦ (sumVecEquiv M₁ M₂).toContinuousLinearMap.comp
      ((p.1.prodMap p.2).comp (productNormalEquiv hm₁ hm₂).symm.toContinuousLinearMap)
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
        ContinuousLinearMap.prodMap, Prod.fst_add, Prod.snd_add, ← (sumVecEquiv M₁ M₂).map_add]; rfl
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply, ContinuousLinearMap.prodMap,
        Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← (sumVecEquiv M₁ M₂).map_smul]; rfl }

section ProductTheorems

variable {m₁ m₂ M₁ M₂ : ℕ} {F₁ : Vec M₁ → Vec M₁} {F₂ : Vec M₂ → Vec M₂}
  {e₁ : Torus2Pi m₁ → Vec M₁} {e₂ : Torus2Pi m₂ → Vec M₂} {ω₁ : Vec m₁} {ω₂ : Vec m₂}
  {N₁ : Torus2Pi m₁ → (Vec (M₁ - m₁) →L[ℝ] Vec M₁)}
  {N₂ : Torus2Pi m₂ → (Vec (M₂ - m₂) →L[ℝ] Vec M₂)} {L₁ : Vec (M₁ - m₁) →L[ℝ] Vec (M₁ - m₁)}
  {L₂ : Vec (M₂ - m₂) →L[ℝ] Vec (M₂ - m₂)}

/-- Product reducibility for immersed invariant tori. -/
theorem product_isReducibleImmersionWith (hF₁ : Differentiable ℝ F₁) (hF₂ : Differentiable ℝ F₂)
    (h₁ : IsReducibleImmersionWith F₁ e₁ ω₁ N₁ L₁)
    (h₂ : IsReducibleImmersionWith F₂ e₂ ω₂ N₂ L₂) :
    IsReducibleImmersionWith (productVectorField F₁ F₂) (productTorusEmbedding e₁ e₂)
      (sumVecEquiv m₁ m₂ (ω₁, ω₂)) (productNormalFrame h₁.1 h₂.1 N₁ N₂)
      (productFloquetOp h₁.1 h₂.1 L₁ L₂) := by
  obtain ⟨hm₁, ⟨he₁_sm, he₁_inj⟩, hconj₁, hN₁_sm, htrans₁, hflow₁⟩ := h₁
  obtain ⟨hm₂, ⟨he₂_sm, he₂_inj⟩, hconj₂, hN₂_sm, htrans₂, hflow₂⟩ := h₂
  have he₁_cd := (isSmoothOnTorus_def _).1 he₁_sm; have he₂_cd := (isSmoothOnTorus_def _).1 he₂_sm
  have hN₁_cd := (isSmoothOnTorus_def _).1 hN₁_sm; have hN₂_cd := (isSmoothOnTorus_def _).1 hN₂_sm
  have he₁_diff := he₁_cd.differentiable (by simp); have he₂_diff := he₂_cd.differentiable (by simp)
  let F₀ := productVectorField F₁ F₂; let e₀ := productTorusEmbedding e₁ e₂
  let ω₀ := sumVecEquiv m₁ m₂ (ω₁, ω₂); let N₀ := productNormalFrame hm₁ hm₂ N₁ N₂
  let L₀ := productFloquetOp hm₁ hm₂ L₁ L₂; let eNorm := productNormalEquiv hm₁ hm₂
  let S := (sumVecEquiv m₁ m₂).symm.toContinuousLinearMap; let blockL := productNormalBlock hm₁ hm₂
  let p₁ : Vec (m₁ + m₂) →L[ℝ] Vec m₁ := (ContinuousLinearMap.fst ℝ _ _).comp S
  let p₂ : Vec (m₁ + m₂) →L[ℝ] Vec m₂ := (ContinuousLinearMap.snd ℝ _ _).comp S
  have he0_sm : IsSmoothOnTorus e₀ := by
    rw [isSmoothOnTorus_def]; exact (sumVecEquiv M₁ M₂).contDiff.comp
      ((he₁_cd.comp (p₁.contDiff.of_le le_top)).prodMk (he₂_cd.comp (p₂.contDiff.of_le le_top)))
  have himm : IsImmersionOnTorus e₀ := ⟨he0_sm, fun φ u₁ u₂ hu ↦ by
    rw [show e₀ = productTorusEmbedding e₁ e₂ from rfl, torusDeriv_productTorusEmbedding he₁_diff
      he₂_diff, torusDeriv_productTorusEmbedding he₁_diff he₂_diff] at hu
    have hp := (sumVecEquiv M₁ M₂).injective hu
    exact (sumVecEquiv m₁ m₂).symm.injective
      (Prod.ext (he₁_inj _ (congrArg Prod.fst hp)) (he₂_inj _ (congrArg Prod.snd hp)))⟩
  have hconj : IsSemiConjugate e₀ ω₀ F₀ := fun φ ↦ by
    dsimp only [F₀, e₀, ω₀]
    rw [torusDirDeriv_eq_torusDeriv_apply _ (he0_sm.differentiable (by simp)),
      torusDeriv_productTorusEmbedding he₁_diff he₂_diff, (sumVecEquiv m₁ m₂).symm_apply_apply,
      ← torusDirDeriv_eq_torusDeriv_apply ω₁ he₁_diff,
      ← torusDirDeriv_eq_torusDeriv_apply ω₂ he₂_diff, hconj₁, hconj₂,
      productVectorField_apply, productTorusEmbedding_apply, (sumVecEquiv M₁ M₂).symm_apply_apply]
  have hN_lift : torusLift N₀ = ⇑blockL ∘ fun x ↦ (torusLift N₁ (p₁ x), torusLift N₂ (p₂ x)) := rfl
  have hN_sm : IsSmoothOnTorus N₀ := by
    rw [isSmoothOnTorus_def, hN_lift]; exact (blockL.contDiff.of_le le_top).comp
      ((hN₁_cd.comp (p₁.contDiff.of_le le_top)).prodMk (hN₂_cd.comp (p₂.contDiff.of_le le_top)))
  have htrans : IsTransverseSplitting e₀ N₀ := by
    rw [isTransverseSplitting_iff_existsUnique (Nat.add_le_add hm₁ hm₂)]
    intro φ x; let ψ := (sumTorusEquiv m₁ m₂).symm φ; let y := (sumVecEquiv M₁ M₂).symm x
    obtain ⟨⟨u₁, v₁⟩, huv₁, huniq₁⟩ :=
      (isTransverseSplitting_iff_existsUnique hm₁ _ _).1 htrans₁ ψ.1 y.1
    obtain ⟨⟨u₂, v₂⟩, huv₂, huniq₂⟩ :=
      (isTransverseSplitting_iff_existsUnique hm₂ _ _).1 htrans₂ ψ.2 y.2
    have hcomp u v : torusDeriv e₀ φ u + N₀ φ v = sumVecEquiv M₁ M₂
        (torusDeriv e₁ ψ.1 ((sumVecEquiv m₁ m₂).symm u).1 + N₁ ψ.1 (eNorm.symm v).1,
         torusDeriv e₂ ψ.2 ((sumVecEquiv m₁ m₂).symm u).2 + N₂ ψ.2 (eNorm.symm v).2) := by
      dsimp only [e₀, N₀]; rw [torusDeriv_productTorusEmbedding he₁_diff he₂_diff,
        productNormalFrame_apply, ← map_add]; rfl
    refine ⟨(sumVecEquiv m₁ m₂ (u₁, u₂), eNorm (v₁, v₂)), ?_, ?_⟩
    · dsimp only; rw [hcomp, (sumVecEquiv m₁ m₂).symm_apply_apply, eNorm.symm_apply_apply,
        huv₁, huv₂, (sumVecEquiv M₁ M₂).apply_symm_apply]
    · rintro ⟨u, v⟩ huv; dsimp only at huv; rw [hcomp] at huv
      have heq := (sumVecEquiv M₁ M₂).injective
        (huv.trans ((sumVecEquiv M₁ M₂).apply_symm_apply x).symm)
      obtain ⟨hu₁, hv₁⟩ := Prod.mk.inj (huniq₁ _ (congrArg Prod.fst heq))
      obtain ⟨hu₂, hv₂⟩ := Prod.mk.inj (huniq₂ _ (congrArg Prod.snd heq))
      exact Prod.ext ((sumVecEquiv m₁ m₂).symm.injective <|
          ((sumVecEquiv m₁ m₂).symm_apply_apply (u₁, u₂)).symm ▸ Prod.ext hu₁ hu₂)
        (eNorm.symm.injective <| (eNorm.symm_apply_apply (v₁, v₂)).symm ▸ Prod.ext hv₁ hv₂)
  have hpde : ∀ φ : Torus2Pi (m₁ + m₂),
      torusDirDeriv ω₀ N₀ φ + (N₀ φ).comp L₀ = (fderiv ℝ F₀ (e₀ φ)).comp (N₀ φ) := by
    intro φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    let ψ := (sumTorusEquiv m₁ m₂).symm (torusCoe x)
    have hN₁_diff := hN₁_cd.differentiable (by simp)
    have hN₂_diff := hN₂_cd.differentiable (by simp)
    have hdir : torusDirDeriv ω₀ N₀ (torusCoe x) =
        blockL (torusDirDeriv ω₁ N₁ ψ.1, torusDirDeriv ω₂ N₂ ψ.2) := by
      have hfull : HasFDerivAt (⇑blockL ∘ fun y : Vec (m₁ + m₂) ↦
          (torusLift N₁ (p₁ y), torusLift N₂ (p₂ y))) _ x := blockL.hasFDerivAt.comp x
        (((hN₁_diff (p₁ x)).hasFDerivAt.comp x p₁.hasFDerivAt).prodMk
          ((hN₂_diff (p₂ x)).hasFDerivAt.comp x p₂.hasFDerivAt))
      rw [torusDirDeriv_torusCoe _ (hN_sm.differentiable (by simp) x), hN_lift, hfull.fderiv]
      simp only [comp_apply, ContinuousLinearMap.prod_apply, p₁, p₂, S, ω₀,
        ContinuousLinearEquiv.coe_coe, (sumVecEquiv m₁ m₂).symm_apply_apply]
      change blockL (fderiv ℝ (torusLift N₁) ((sumVecEquiv m₁ m₂).symm x).1 ω₁,
        fderiv ℝ (torusLift N₂) ((sumVecEquiv m₁ m₂).symm x).2 ω₂) = _
      rw [← torusDirDeriv_torusCoe ω₁ (hN₁_diff _), ← torusDirDeriv_torusCoe ω₂ (hN₂_diff _)]; rfl
    rw [hdir, show (N₀ (torusCoe x)).comp L₀ = blockL ((N₁ ψ.1).comp L₁, (N₂ ψ.2).comp L₂) from
      ContinuousLinearMap.ext fun _ ↦ by simp only [N₀, L₀, comp_apply, productNormalFrame_apply,
        productFloquetOp_apply, (productNormalEquiv hm₁ hm₂).symm_apply_apply]; rfl, ← map_add,
      Prod.mk_add_mk, (variationalparametrisation he₁_sm hconj₁ hN₁_sm).1 hflow₁ ψ.1,
      (variationalparametrisation he₂_sm hconj₂ hN₂_sm).1 hflow₂ ψ.2]
    exact ContinuousLinearMap.ext fun _ ↦ by simp only [F₀, e₀, N₀, comp_apply,
      productNormalFrame_apply, productTorusEmbedding_apply,
      fderiv_productVectorField (hF₁ _) (hF₂ _), (sumVecEquiv M₁ M₂).symm_apply_apply]; rfl
  exact ⟨Nat.add_le_add hm₁ hm₂, himm, hconj, hN_sm, htrans,
    (variationalparametrisation he0_sm hconj hN_sm).2 hpde⟩

/-- Product reducibility for embedded invariant tori. -/
theorem product_isReducibleWith (hF₁ : Differentiable ℝ F₁) (hF₂ : Differentiable ℝ F₂)
    (h₁ : IsReducibleWith F₁ e₁ ω₁ N₁ L₁) (h₂ : IsReducibleWith F₂ e₂ ω₂ N₂ L₂) :
    IsReducibleWith (productVectorField F₁ F₂) (productTorusEmbedding e₁ e₂)
      (sumVecEquiv m₁ m₂ (ω₁, ω₂)) (productNormalFrame h₁.1 h₂.1 N₁ N₂)
      (productFloquetOp h₁.1 h₂.1 L₁ L₂) := by
  have himm := product_isReducibleImmersionWith hF₁ hF₂
    h₁.isReducibleImmersionWith h₂.isReducibleImmersionWith
  refine ⟨himm.1, ⟨himm.2.1.1, fun φ₁ φ₂ h ↦ (sumTorusEquiv m₁ m₂).symm.injective
    (Prod.ext (h₁.2.1.2.1 (congrArg Prod.fst ((sumVecEquiv M₁ M₂).injective h)))
      (h₂.2.1.2.1 (congrArg Prod.snd ((sumVecEquiv M₁ M₂).injective h)))), himm.2.1.2⟩, himm.2.2⟩

/-- Product normal hyperbolicity for immersed invariant tori. -/
theorem product_isNormallyHyperbolicImmersionWith (hF₁ : Differentiable ℝ F₁)
    (hF₂ : Differentiable ℝ F₂) (h₁ : IsNormallyHyperbolicImmersionWith F₁ e₁ ω₁ N₁ L₁)
    (h₂ : IsNormallyHyperbolicImmersionWith F₂ e₂ ω₂ N₂ L₂) :
    IsNormallyHyperbolicImmersionWith (productVectorField F₁ F₂) (productTorusEmbedding e₁ e₂)
      (sumVecEquiv m₁ m₂ (ω₁, ω₂)) (productNormalFrame h₁.1.1 h₂.1.1 N₁ N₂)
      (productFloquetOp h₁.1.1 h₂.1.1 L₁ L₂) :=
  ⟨product_isReducibleImmersionWith hF₁ hF₂ h₁.1 h₂.1,
    (isHyperbolicLinearMap_productFloquetOp h₁.1.1 h₂.1.1 L₁ L₂).2 ⟨h₁.2, h₂.2⟩⟩

/-- The product of two embedded reducible normally hyperbolic invariant tori is an embedded
reducible normally hyperbolic invariant torus for the product vector field. -/
theorem productreduciblelemma (hF₁ : Differentiable ℝ F₁) (hF₂ : Differentiable ℝ F₂)
    (h₁ : IsNormallyHyperbolicWith F₁ e₁ ω₁ N₁ L₁)
    (h₂ : IsNormallyHyperbolicWith F₂ e₂ ω₂ N₂ L₂) :
    IsNormallyHyperbolicWith (productVectorField F₁ F₂) (productTorusEmbedding e₁ e₂)
      (sumVecEquiv m₁ m₂ (ω₁, ω₂)) (productNormalFrame h₁.1.1 h₂.1.1 N₁ N₂)
      (productFloquetOp h₁.1.1 h₂.1.1 L₁ L₂) :=
  ⟨product_isReducibleWith hF₁ hF₂ h₁.1 h₂.1,
    (isHyperbolicLinearMap_productFloquetOp h₁.1.1 h₂.1.1 L₁ L₂).2 ⟨h₁.2, h₂.2⟩⟩

end ProductTheorems

/-! ### 3. Finite $m$-oscillator products and $m$-Stuart–Landau network specialization -/

private theorem le_sum_of_one_le {m : ℕ} {d : Fin m → ℕ} (hd : ∀ j, 1 ≤ d j) :
    m ≤ ∑ j : Fin m, d j := by simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul,
  mul_one] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hd j

/-- Sum of normal dimensions `∑ j, (d j - 1)` equals `(∑ j, d j) - m` when `∀ j, 1 ≤ d j`. -/
theorem sum_sub_one_eq {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ∑ j, (d j - 1) = (∑ j, d j) - m := by
  have h : ∑ j : Fin m, (d j - 1 + 1) = ∑ j : Fin m, d j :=
    Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hd j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h; omega

/-- Normal-coordinate equivalence `((j : Fin m) → Vec (d j - 1)) ≃L[ℝ] Vec ((∑ j, d j) - m)`. -/
@[expose] noncomputable def mProductNormalEquiv {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ((j : Fin m) → Vec (d j - 1)) ≃L[ℝ] Vec ((∑ j, d j) - m) :=
  (flattenEquiv (fun j ↦ d j - 1)).trans (vecCastEquiv (sum_sub_one_eq d hd))

/-- Product torus embedding `φ ↦ flattenEquiv d (fun j ↦ e j (fun _ ↦ φ j))`. -/
@[expose] noncomputable def mProductEmbedding {m : ℕ} (d : Fin m → ℕ)
    (e : (j : Fin m) → Torus2Pi 1 → Vec (d j)) (φ : Torus2Pi m) : Vec (∑ j, d j) :=
  flattenEquiv d (fun j ↦ e j (fun _ ↦ φ j))
@[simp, grind =] theorem mProductEmbedding_apply {m : ℕ} (d : Fin m → ℕ)
    (e : (j : Fin m) → Torus2Pi 1 → Vec (d j)) (φ : Torus2Pi m) :
    mProductEmbedding d e φ = flattenEquiv d (fun j ↦ e j (fun _ ↦ φ j)) := rfl

theorem mProductEmbedding_torusDeriv {m : ℕ} (d : Fin m → ℕ)
    {e : (j : Fin m) → Torus2Pi 1 → Vec (d j)} (he : ∀ j, Differentiable ℝ (torusLift (e j)))
    (φ : Torus2Pi m) (u : Vec m) : torusDeriv (mProductEmbedding d e) φ u =
      flattenEquiv d (fun j ↦ torusDeriv (e j) (fun _ ↦ φ j) (fun _ ↦ u j)) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  let proj1 (j : Fin m) : Vec m →L[ℝ] Vec 1 := ContinuousLinearMap.pi fun _ ↦ proj j
  have hpi : HasFDerivAt (fun y : Vec m ↦ fun j ↦ torusLift (e j) (proj1 j y))
      (ContinuousLinearMap.pi fun j ↦ (fderiv ℝ (torusLift (e j)) (proj1 j x)).comp (proj1 j)) x :=
    hasFDerivAt_pi.2 fun j ↦ (he j (proj1 j x)).hasFDerivAt.comp x (proj1 j).hasFDerivAt
  rw [torusDeriv_torusCoe, show torusLift (mProductEmbedding d e) = ⇑(flattenEquiv d) ∘
    fun y : Vec m ↦ fun j ↦ torusLift (e j) (proj1 j y) from rfl,
    ((flattenEquiv d).hasFDerivAt.comp x hpi).fderiv]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, torusCoe_apply]
  exact congrArg (flattenEquiv d) (funext fun j ↦ by
    rw [show (fun _ : Fin 1 ↦ (x j : AddCircle (2 * π))) = torusCoe (proj1 j x) by rfl,
      torusDeriv_torusCoe]; rfl)

/-- Block-diagonal normal-bundle framing for an $m$-oscillator product torus. -/
@[expose] noncomputable def mProductNormalFrame {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j)))
    (φ : Torus2Pi m) : Vec ((∑ j, d j) - m) →L[ℝ] Vec (∑ j, d j) :=
  (flattenEquiv d).toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun j ↦
    (N j (fun _ ↦ φ j)).comp (proj j)).comp (mProductNormalEquiv d hd).symm.toContinuousLinearMap)
@[simp, grind =] theorem mProductNormalFrame_apply {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j))) (φ : Torus2Pi m)
    (u : Vec ((∑ j, d j) - m)) : mProductNormalFrame d hd N φ u =
      flattenEquiv d (fun j ↦ N j (fun _ ↦ φ j) ((mProductNormalEquiv d hd).symm u j)) := rfl

/-- Block-diagonal Floquet operator for an $m$-oscillator product torus. -/
@[expose] noncomputable def mProductFloquetOp {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (L : (j : Fin m) → Vec (d j - 1) →L[ℝ] Vec (d j - 1)) :
    Vec ((∑ j, d j) - m) →L[ℝ] Vec ((∑ j, d j) - m) :=
  (mProductNormalEquiv d hd).toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun j ↦
    (L j).comp (proj j)).comp (mProductNormalEquiv d hd).symm.toContinuousLinearMap)
@[simp, grind =] theorem mProductFloquetOp_apply {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (L : (j : Fin m) → Vec (d j - 1) →L[ℝ] Vec (d j - 1)) (u : Vec ((∑ j, d j) - m)) :
    mProductFloquetOp d hd L u =
      mProductNormalEquiv d hd (fun j ↦ L j ((mProductNormalEquiv d hd).symm u j)) := rfl

/-- Block-diagonal continuous linear operator $\mathrm{diag}(P_1, \dots, P_m)$. -/
@[expose] noncomputable def mProductDiagCLM {m : ℕ} (d : Fin m → ℕ)
    (P : (j : Fin m) → Vec (d j) →L[ℝ] Vec (d j)) : Vec (∑ j, d j) →L[ℝ] Vec (∑ j, d j) :=
  (flattenEquiv d).toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun j ↦
    (P j).comp (proj j)).comp (flattenEquiv d).symm.toContinuousLinearMap)
@[simp, grind =] theorem mProductDiagCLM_apply {m : ℕ} (d : Fin m → ℕ)
    (P : (j : Fin m) → Vec (d j) →L[ℝ] Vec (d j)) (x : Vec (∑ j, d j)) :
    mProductDiagCLM d P x = flattenEquiv d (fun j ↦ P j ((flattenEquiv d).symm x j)) := rfl

/-- Hyperbolicity of `mProductFloquetOp d hd L` holds iff each `L j` is hyperbolic. -/
theorem isHyperbolicLinearMap_mProductFloquetOp {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    (L : (j : Fin m) → Vec (d j - 1) →L[ℝ] Vec (d j - 1)) :
    IsHyperbolicLinearMap (mProductFloquetOp d hd L) ↔ ∀ j, IsHyperbolicLinearMap (L j) :=
  isHyperbolicLinearMap_sigma_iff (finSigmaFinEquiv.trans (finCongr (sum_sub_one_eq d hd)))
    (mProductNormalEquiv d hd) (fun _ _ ↦ by
      rw [mProductNormalEquiv, ContinuousLinearEquiv.trans_apply, vecCastEquiv_apply,
        flattenEquiv_apply]; rfl) L

private noncomputable def mProductNormalBlock {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) :
    ((j : Fin m) → (Vec (d j - 1) →L[ℝ] Vec (d j))) →L[ℝ]
      (Vec ((∑ j, d j) - m) →L[ℝ] Vec (∑ j, d j)) := LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ (flattenEquiv d).toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun j ↦ (A j).comp (proj j)).comp
        (mProductNormalEquiv d hd).symm.toContinuousLinearMap)
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp only [comp_apply,
      ContinuousLinearEquiv.coe_coe, add_apply, Pi.add_apply, ← (flattenEquiv d).map_add]; rfl
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply, Pi.smul_apply,
        RingHom.id_apply, ← (flattenEquiv d).map_smul]; rfl }

private theorem mProduct_isTransverseSplitting {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    {e : (j : Fin m) → Torus2Pi 1 → Vec (d j)}
    {N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j))}
    (he : ∀ j, Differentiable ℝ (torusLift (e j)))
    (htrans : ∀ j, IsTransverseSplitting (e j) (N j)) :
    IsTransverseSplitting (mProductEmbedding d e) (mProductNormalFrame d hd N) := by
  rw [isTransverseSplitting_iff_existsUnique (le_sum_of_one_le hd)]
  intro φ x; let eNorm := mProductNormalEquiv d hd; let y := (flattenEquiv d).symm x
  choose uv huv huv_uniq using fun j : Fin m ↦
    (isTransverseSplitting_iff_existsUnique (hd j) (e j) (N j)).1 (htrans j) (fun _ ↦ φ j) (y j)
  have hsum_eq (u : Vec m) (v : Vec ((∑ j, d j) - m)) :
      torusDeriv (mProductEmbedding d e) φ u + mProductNormalFrame d hd N φ v = flattenEquiv d
        (fun j ↦ torusDeriv (e j) (fun _ ↦ φ j) (fun _ ↦ u j) +
          N j (fun _ ↦ φ j) (eNorm.symm v j)) := by
    rw [mProductEmbedding_torusDeriv d he, mProductNormalFrame_apply, ← map_add]; rfl
  refine ⟨(fun j ↦ (uv j).1 0, eNorm (fun j ↦ (uv j).2)), ?_, ?_⟩
  · dsimp only; rw [hsum_eq, eNorm.symm_apply_apply, show (fun j ↦ torusDeriv (e j) (fun _ ↦ φ j)
        (fun _ ↦ (uv j).1 0) + N j (fun _ ↦ φ j) (uv j).2) = y from funext fun j ↦ by
      rw [← show (uv j).1 = fun _ ↦ (uv j).1 0 from vec1_eq rfl, huv j],
      (flattenEquiv d).apply_symm_apply]
  · rintro ⟨u, v⟩ huv'; dsimp only at huv'; rw [hsum_eq] at huv'
    have hcomp := (flattenEquiv d).injective (huv'.trans ((flattenEquiv d).apply_symm_apply x).symm)
    have hp (j : Fin m) := huv_uniq j (fun _ ↦ u j, eNorm.symm v j) (congrFun hcomp j)
    exact Prod.ext (funext fun j ↦ congrArg (fun p : Vec 1 × Vec (d j - 1) ↦ p.1 0) (hp j))
      (eNorm.symm.injective <| (eNorm.symm_apply_apply _).symm ▸
        funext fun j ↦ congrArg Prod.snd (hp j))

/-- Reducibility for an arbitrary finite product of $m$ uncoupled oscillators on `Torus2Pi m`. -/
theorem mProduct_isReducibleWith {m : ℕ} (d : Fin m → ℕ)
    {F : (j : Fin m) → Vec (d j) → Vec (d j)} {e : (j : Fin m) → Torus2Pi 1 → Vec (d j)}
    {ω : Vec m} {N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j))}
    {L : (j : Fin m) → Vec (d j - 1) →L[ℝ] Vec (d j - 1)} (hF : ∀ j, Differentiable ℝ (F j))
    (hred : ∀ j, IsReducibleWith (F j) (e j) (fun _ ↦ ω j) (N j) (L j)) :
    IsReducibleWith (uncoupledProductVectorField d F) (mProductEmbedding d e) ω
      (mProductNormalFrame d (fun j ↦ (hred j).1) N)
      (mProductFloquetOp d (fun j ↦ (hred j).1) L) := by
  have hd (j : Fin m) : 1 ≤ d j := (hred j).1
  have he_sm (j : Fin m) := (isSmoothOnTorus_def _).1 (hred j).2.1.1
  have he_diff (j : Fin m) := (he_sm j).differentiable (by simp)
  have hN_sm (j : Fin m) := (isSmoothOnTorus_def _).1 (hred j).2.2.2.1
  let F₀ := uncoupledProductVectorField d F; let e₀ := mProductEmbedding d e
  let N₀ := mProductNormalFrame d hd N; let L₀ := mProductFloquetOp d hd L
  let proj1 (j : Fin m) : Vec m →L[ℝ] Vec 1 := ContinuousLinearMap.pi fun _ ↦ proj j
  let blockL := mProductNormalBlock d hd
  have he0_sm : IsSmoothOnTorus e₀ := by
    rw [isSmoothOnTorus_def]; exact (flattenEquiv d).contDiff.comp
      (contDiff_pi.2 fun j ↦ (he_sm j).comp ((proj1 j).contDiff.of_le le_top))
  have hemb : IsEmbeddingOnTorus e₀ := ⟨he0_sm, fun φ₁ φ₂ h ↦ by
    ext j; exact congrFun ((hred j).2.1.2.1 (congrFun ((flattenEquiv d).injective h) j)) 0,
    fun φ u₁ u₂ hu ↦ by
      rw [show e₀ = mProductEmbedding d e from rfl, mProductEmbedding_torusDeriv d he_diff,
        mProductEmbedding_torusDeriv d he_diff] at hu
      ext j; exact congrFun ((hred j).2.1.2.2 _ (congrFun ((flattenEquiv d).injective hu) j)) 0⟩
  have hconj : IsSemiConjugate e₀ ω F₀ := fun φ ↦ by
    rw [torusDirDeriv_eq_torusDeriv_apply _ (he0_sm.differentiable (by simp))]
    simp only [e₀, F₀, mProductEmbedding_torusDeriv d he_diff, uncoupledProductVectorField_apply,
      mProductEmbedding_apply, (flattenEquiv d).symm_apply_apply]
    refine congrArg (flattenEquiv d) (funext fun j ↦ ?_)
    rw [← torusDirDeriv_eq_torusDeriv_apply (fun _ ↦ ω j) (he_diff j)]; exact (hred j).2.2.1 _
  have hN0_lift : torusLift N₀ =
      ⇑blockL ∘ fun x : Vec m ↦ fun j ↦ torusLift (N j) (proj1 j x) := rfl
  have hN0_sm : IsSmoothOnTorus N₀ := by
    rw [isSmoothOnTorus_def, hN0_lift]; exact (blockL.contDiff.of_le le_top).comp
      (contDiff_pi.2 fun j ↦ (hN_sm j).comp ((proj1 j).contDiff.of_le le_top))
  have hpde : ∀ φ : Torus2Pi m,
      torusDirDeriv ω N₀ φ + (N₀ φ).comp L₀ = (fderiv ℝ F₀ (e₀ φ)).comp (N₀ φ) := by
    intro φ; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hNj_diff (j : Fin m) := (hN_sm j).differentiable (by simp)
    have hpi : HasFDerivAt (fun y : Vec m ↦ fun j ↦ torusLift (N j) (proj1 j y))
        (ContinuousLinearMap.pi fun j ↦
          (fderiv ℝ (torusLift (N j)) (proj1 j x)).comp (proj1 j)) x :=
      hasFDerivAt_pi.2 fun j ↦ (hNj_diff j (proj1 j x)).hasFDerivAt.comp x (proj1 j).hasFDerivAt
    have hdir : torusDirDeriv ω N₀ (torusCoe x) =
        blockL (fun j ↦ torusDirDeriv (fun _ ↦ ω j) (N j) (fun _ ↦ torusCoe x j)) := by
      rw [torusDirDeriv_torusCoe _ (hN0_sm.differentiable (by simp) x), hN0_lift,
        (blockL.hasFDerivAt.comp x hpi).fderiv]; exact congrArg blockL (funext fun j ↦ by
          change fderiv ℝ (torusLift (N j)) (fun _ ↦ x j) (fun _ ↦ ω j) = _
          rw [← torusDirDeriv_torusCoe (fun _ ↦ ω j) (hNj_diff j _)]; rfl)
    rw [hdir, show (N₀ (torusCoe x)).comp L₀ =
        blockL (fun j ↦ (N j (fun _ ↦ torusCoe x j)).comp (L j)) from
      ContinuousLinearMap.ext fun _ ↦ by simp only [N₀, L₀, comp_apply, mProductNormalFrame_apply,
        mProductFloquetOp_apply, (mProductNormalEquiv d hd).symm_apply_apply]; rfl, ← map_add]
    refine (congrArg blockL (funext fun j ↦ (variationalparametrisation (hred j).2.1.1
      (hred j).2.2.1 (hred j).2.2.2.1).1 (hred j).2.2.2.2.2 (fun _ ↦ torusCoe x j))).trans ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp only [F₀, e₀, N₀, comp_apply,
      mProductNormalFrame_apply, mProductEmbedding_apply,
      fderiv_uncoupledProductVectorField d (fun j ↦ hF j _), (flattenEquiv d).symm_apply_apply]; rfl
  exact ⟨le_sum_of_one_le hd, hemb, hconj, hN0_sm,
    mProduct_isTransverseSplitting d hd he_diff (fun j ↦ (hred j).2.2.2.2.1),
    (variationalparametrisation he0_sm hconj hN0_sm).2 hpde⟩

/-- Reducibility and normal hyperbolicity for a finite product of $m$ uncoupled oscillators. -/
theorem mProduct_isNormallyHyperbolicWith {m : ℕ} (d : Fin m → ℕ)
    {F : (j : Fin m) → Vec (d j) → Vec (d j)} {e : (j : Fin m) → Torus2Pi 1 → Vec (d j)}
    {ω : Vec m} {N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j))}
    {L : (j : Fin m) → Vec (d j - 1) →L[ℝ] Vec (d j - 1)} (hF : ∀ j, Differentiable ℝ (F j))
    (hnh : ∀ j, IsNormallyHyperbolicWith (F j) (e j) (fun _ ↦ ω j) (N j) (L j)) :
    IsNormallyHyperbolicWith (uncoupledProductVectorField d F) (mProductEmbedding d e) ω
      (mProductNormalFrame d (fun j ↦ (hnh j).1.1) N)
      (mProductFloquetOp d (fun j ↦ (hnh j).1.1) L) :=
  ⟨mProduct_isReducibleWith d hF (fun j ↦ (hnh j).1),
    (isHyperbolicLinearMap_mProductFloquetOp d (fun j ↦ (hnh j).1.1) L).2 (fun j ↦ (hnh j).2)⟩

/-- Explicit block-diagonal formula for `torusObliqueProj` on a finite $m$-oscillator product. -/
theorem torusObliqueProj_mProduct {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    {e : (j : Fin m) → Torus2Pi 1 → Vec (d j)}
    {N : (j : Fin m) → Torus2Pi 1 → (Vec (d j - 1) →L[ℝ] Vec (d j))}
    (he : ∀ j, Differentiable ℝ (torusLift (e j)))
    (htrans : ∀ j, IsTransverseSplitting (e j) (N j)) (φ : Torus2Pi m) :
    torusObliqueProj (mProductEmbedding d e) (mProductNormalFrame d hd N) φ =
      mProductDiagCLM d (fun j ↦ torusObliqueProj (e j) (N j) (fun _ ↦ φ j)) := by
  obtain ⟨_, _, hleft, hright, ⟨_, _, huniq⟩, _⟩ :=
    projectionprop (le_sum_of_one_le hd) (mProduct_isTransverseSplitting d hd he htrans φ)
  refine (huniq _ ⟨hleft, hright⟩).trans (huniq _ ⟨?_, ?_⟩).symm
  · ext u k; rw [comp_apply, mProductEmbedding_torusDeriv d he, mProductDiagCLM_apply,
      (flattenEquiv d).symm_apply_apply]
    exact congrArg (fun f ↦ flattenEquiv d f k) (funext fun j ↦
      DFunLike.congr_fun (projectionprop (hd j) (htrans j (fun _ ↦ φ j))).2.2.1 (fun _ ↦ u j))
  · ext v k; rw [comp_apply, mProductNormalFrame_apply, mProductDiagCLM_apply,
      (flattenEquiv d).symm_apply_apply, zero_apply, show (fun j ↦ torusObliqueProj (e j) (N j)
        (fun _ ↦ φ j) (N j (fun _ ↦ φ j) ((mProductNormalEquiv d hd).symm v j))) = 0 from funext
        fun j ↦ DFunLike.congr_fun (projectionprop (hd j) (htrans j (fun _ ↦ φ j))).2.2.2.1 _,
      map_zero, Pi.zero_apply]

/-- Uncoupled product vector field of $m$ Stuart–Landau oscillators. -/
@[expose] def stuartLandauProductField {m : ℕ} (α β γ δ : Fin m → ℝ) :
    Vec (∑ _ : Fin m, 2) → Vec (∑ _ : Fin m, 2) :=
  uncoupledProductVectorField (fun _ ↦ 2) (fun j ↦ stuartLandauField (α j) (β j) (γ j) (δ j))
theorem stuartLandauProductField_def {m : ℕ} (α β γ δ : Fin m → ℝ) :
    stuartLandauProductField α β γ δ = uncoupledProductVectorField (fun _ ↦ 2)
      (fun j ↦ stuartLandauField (α j) (β j) (γ j) (δ j)) := rfl
@[simp, grind =] theorem stuartLandauProductField_apply {m : ℕ} (α β γ δ : Fin m → ℝ)
    (x : Vec (∑ _ : Fin m, 2)) : stuartLandauProductField α β γ δ x = flattenEquiv (fun _ ↦ 2)
      (fun j ↦ stuartLandauField (α j) (β j) (γ j) (δ j)
        ((flattenEquiv (fun _ ↦ 2)).symm x j)) := rfl

theorem stuartLandauProductField_contDiff {m : ℕ} (α β γ δ : Fin m → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stuartLandauProductField α β γ δ) := contDiff_uncoupledProductVectorField
  (fun _ ↦ 2) (fun j ↦ stuartLandauField_contDiff (α j) (β j) (γ j) (δ j))

/-- Product invariant-torus embedding of $m$ uncoupled Stuart–Landau oscillators. -/
@[expose] noncomputable def stuartLandauProductEmbedding {m : ℕ} (α γ : Fin m → ℝ) :
    Torus2Pi m → Vec (∑ _ : Fin m, 2) :=
  mProductEmbedding (fun _ ↦ 2) (fun j ↦ stuartLandauEmbedding (α j) (γ j))
theorem stuartLandauProductEmbedding_def {m : ℕ} (α γ : Fin m → ℝ) :
    stuartLandauProductEmbedding α γ =
      mProductEmbedding (fun _ ↦ 2) (fun j ↦ stuartLandauEmbedding (α j) (γ j)) := rfl
@[simp, grind =] theorem stuartLandauProductEmbedding_torusCoe {m : ℕ} (α γ : Fin m → ℝ)
    (x : Vec m) : stuartLandauProductEmbedding α γ (torusCoe x) = flattenEquiv (fun _ ↦ 2)
      (fun j ↦ ![stuartLandauRadius (α j) (γ j) * Real.cos (x j),
        stuartLandauRadius (α j) (γ j) * Real.sin (x j)]) := congrArg (flattenEquiv (fun _ ↦ 2))
  (funext fun j ↦ stuartLandauEmbedding_torusCoe (α j) (γ j) (fun _ ↦ x j))

/-- Frequency vector $(\omega_1, \dots, \omega_m)$ of $m$ uncoupled Stuart–Landau oscillators. -/
@[expose] def stuartLandauProductFreq {m : ℕ} (α β γ δ : Fin m → ℝ) : Vec m :=
  fun j ↦ stuartLandauFreq (α j) (β j) (γ j) (δ j)
@[simp, grind =] theorem stuartLandauProductFreq_apply {m : ℕ} (α β γ δ : Fin m → ℝ) (j : Fin m) :
    stuartLandauProductFreq α β γ δ j = stuartLandauFreq (α j) (β j) (γ j) (δ j) := rfl

/-- Product normal-bundle framing of $m$ uncoupled Stuart–Landau oscillators. -/
@[expose] noncomputable def stuartLandauProductNormalFrame {m : ℕ} (γ δ : Fin m → ℝ) :
    Torus2Pi m → Vec ((∑ _ : Fin m, 2) - m) →L[ℝ] Vec (∑ _ : Fin m, 2) :=
  mProductNormalFrame (fun _ ↦ 2) (fun _ ↦ by decide) (fun j ↦ stuartLandauNormalFrame (γ j) (δ j))
@[simp, grind =] theorem stuartLandauProductNormalFrame_apply {m : ℕ} (γ δ : Fin m → ℝ)
    (φ : Torus2Pi m) (u : Vec ((∑ _ : Fin m, 2) - m)) : stuartLandauProductNormalFrame γ δ φ u =
      flattenEquiv (fun _ ↦ 2) (fun j ↦ stuartLandauNormalFrame (γ j) (δ j) (fun _ ↦ φ j)
        ((mProductNormalEquiv (fun _ ↦ 2) (fun _ ↦ by decide)).symm u j)) := rfl

/-- Diagonal Floquet operator $\mathrm{diag}(-2\alpha_1, \dots, -2\alpha_m)$ of SL oscillators. -/
@[expose] noncomputable def stuartLandauProductFloquetOp {m : ℕ} (α : Fin m → ℝ) :
    Vec ((∑ _ : Fin m, 2) - m) →L[ℝ] Vec ((∑ _ : Fin m, 2) - m) :=
  mProductFloquetOp (fun _ ↦ 2) (fun _ ↦ by decide) (fun j ↦ stuartLandauFloquetOp (α j))
@[simp, grind =] theorem stuartLandauProductFloquetOp_apply {m : ℕ} (α : Fin m → ℝ)
    (u : Vec ((∑ _ : Fin m, 2) - m)) : stuartLandauProductFloquetOp α u =
      mProductNormalEquiv (fun _ ↦ 2) (fun _ ↦ by decide) (fun j ↦ stuartLandauFloquetOp (α j)
        ((mProductNormalEquiv (fun _ ↦ 2) (fun _ ↦ by decide)).symm u j)) := rfl

/-- Block-diagonal oblique projection $\mathrm{diag}(\pi_1(\phi_1), \dots, \pi_m(\phi_m))$. -/
@[expose] noncomputable def stuartLandauProductProj {m : ℕ} (γ δ : Fin m → ℝ) (φ : Torus2Pi m) :
    Vec (∑ _ : Fin m, 2) →L[ℝ] Vec (∑ _ : Fin m, 2) :=
  mProductDiagCLM (fun _ ↦ 2) (fun j ↦ stuartLandauProj (γ j) (δ j) (fun _ ↦ φ j))
@[simp, grind =] theorem stuartLandauProductProj_apply {m : ℕ} (γ δ : Fin m → ℝ) (φ : Torus2Pi m)
    (x : Vec (∑ _ : Fin m, 2)) : stuartLandauProductProj γ δ φ x = flattenEquiv (fun _ ↦ 2)
      (fun j ↦ stuartLandauProj (γ j) (δ j) (fun _ ↦ φ j)
        ((flattenEquiv (fun _ ↦ 2)).symm x j)) := rfl

/-- Normal hyperbolicity and reducibility of the $m$-torus for $m$ uncoupled Stuart–Landau
oscillators. -/
theorem stuartLandauProduct_isNormallyHyperbolicWith {m : ℕ} (α β γ δ : Fin m → ℝ)
    (hαγ : ∀ j, α j * γ j < 0) (hω : ∀ j, α j * δ j - β j * γ j ≠ 0) :
    IsNormallyHyperbolicWith (stuartLandauProductField α β γ δ) (stuartLandauProductEmbedding α γ)
      (stuartLandauProductFreq α β γ δ) (stuartLandauProductNormalFrame γ δ)
      (stuartLandauProductFloquetOp α) := mProduct_isNormallyHyperbolicWith (fun _ ↦ 2)
  (fun j ↦ stuartLandauField_differentiable (α j) (β j) (γ j) (δ j))
  (fun j ↦ stuartLandau_isNormallyHyperbolicWith (α j) (β j) (γ j) (δ j) (hαγ j) (hω j))

/-- Explicit block-diagonal formula $\pi(\phi) = \mathrm{diag}(\pi_1(\phi_1), \dots, \pi_m(\phi_m))$
for `torusObliqueProj` on $m$ uncoupled Stuart–Landau oscillators. -/
theorem stuartLandauProduct_torusObliqueProj {m : ℕ} (α γ δ : Fin m → ℝ)
    (hαγ : ∀ j, α j * γ j < 0) (φ : Torus2Pi m) : torusObliqueProj
      (stuartLandauProductEmbedding α γ) (stuartLandauProductNormalFrame γ δ) φ =
      stuartLandauProductProj γ δ φ := by
  rw [stuartLandauProductEmbedding, stuartLandauProductNormalFrame, stuartLandauProductProj,
    torusObliqueProj_mProduct (fun _ ↦ 2) (fun _ ↦ by decide)
      (fun j ↦ (stuartLandau_isSmoothOnTorus_embedding (α j) (γ j)).differentiable (by simp))
      (fun j ↦ stuartLandau_isTransverseSplitting (α j) (γ j) (δ j) (hαγ j)) φ]
  exact congrArg (mProductDiagCLM (fun _ ↦ 2)) (funext fun j ↦
    (stuartLandauProj_eq_torusObliqueProj (α j) (γ j) (δ j) (hαγ j) (fun _ ↦ φ j)).symm)

end Papers.arxiv_2306_03320

end
