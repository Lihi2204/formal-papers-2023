module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.BirmanSchwingerDirichletDet
public import Papers.arxiv_2301_11388.HalfLineJostLowEnergy

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Trace Formula and Explicit Perturbation Determinant (Theorem 1.1)

This module proves Theorem 1.1 (`\label{t1}`, `\eqref{traceformula}`, `\eqref{PDEx}`) of
`arXiv:2301.11388v2` (`main.tex`) directly on the unbounded
`LinearPMap` Schrödinger operators `schrodingerOpA` / `freeSchrodingerOpA`, their resolvents
`resolventA` / `freeResolventA`, the genuine operator trace `opTrace`, and the Fredholm
perturbation determinant `opFredholmDet` of the genuine Birman–Schwinger operator
`birmanSchwingerOpA`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2301_11388.blockDiagOp`,
  `Papers.arxiv_2301_11388.birmanSchwingerDirichletTwoEdgeOp`,
  `Papers.arxiv_2301_11388.birmanSchwingerKreinOp`,
  `Papers.arxiv_2301_11388.birmanSchwingerOpA`,
  `Papers.arxiv_2301_11388.perturbationDetOpA`: block-diagonal operators, the genuine two-edge
  Birman–Schwinger operator `u R_0^{\mathcal{A}}(\zeta^2) v`, and the Fredholm perturbation
  determinant `D(\zeta^2) = \det(I + u R_0^{\mathcal{A}}(\zeta^2) v)`.
* `Papers.arxiv_2301_11388.uJostLp`: weighted `L^2` Jost vector `x \mapsto u(x)\theta(x,\zeta)`.

## Main results

* `Papers.arxiv_2301_11388.birmanSchwingerOpA_ae_eq`,
  `Papers.arxiv_2301_11388.nuclearENorm_birmanSchwingerOpA_lt_top`,
  `Papers.arxiv_2301_11388.opFredholmDet_birmanSchwingerDirichletTwoEdgeOp`.
* `Papers.arxiv_2301_11388.perturbationDet_formula`,
  `Papers.arxiv_2301_11388.perturbationDet_formula_of_jost_ne_zero`,
  `Papers.arxiv_2301_11388.perturbationDetOpA_eq_faddeevPerturbationDet`,
  `Papers.arxiv_2301_11388.perturbationDetOpA_eq_zero_iff_eigenvalue`,
  `Papers.arxiv_2301_11388.perturbationDetOpA_free_eq_one`: Theorem 1.1 Part 2 (`\eqref{PDEx}`).

Theorem 1.1 Part 1 (`\eqref{traceformula}`) and the joint non-vacuity witness for Theorem 1.1
are formalized in `Papers.arxiv_2301_11388.TraceFormula`.
-/

public section

open Complex Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2301_11388

local notation "μH" => halfLineMeasure
local notation "uF" => potFactorU
local notation "vF" => potFactorV
local notation "fK" => freeDirichletKernel

private lemma isL1Potential_zero' : IsL1Potential (0 : ℝ → ℝ) :=
  isL1Potential_iff.mpr integrableOn_zero
private lemma isOpen_uhp' : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im
private lemma zeta_ne_zero'' {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 := by rintro rfl; simp at hζ
private lemma ae_pos_μH' : ∀ᵐ x : ℝ ∂μH, 0 < x := by
  rw [halfLineMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
private lemma two_mul_I_mul_re_neg' {ζ : ℂ} (hζ : 0 < ζ.im) : (2 * I * ζ).re < 0 := by
  have hre : (2 * I * ζ).re = -2 * ζ.im := by simp [mul_assoc]
  linarith

private lemma charNumN_free_eq_freeDenom (a b c d : ℝ) (ζ : ℂ) :
    charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) = freeDenom a b c d ζ := by
  rw [halfLineJost_zero_pot, halfLineJostDeriv_zero_pot, freeJost_zero, freeJostDeriv_zero,
    charNumN_def, freeDenom_def]
  linear_combination (b : ℂ) * ζ ^ 2 * I_sq

private lemma freeDenom_ne_zero_of_mem_resolventSet {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    freeDenom a b c d ζ ≠ 0 := by
  rw [freeSchrodingerOpA_def,
    mem_resolventSet_schrodingerOpA_iff isL1Potential_zero' isL1Potential_zero' hdet hζ,
    charNumN_free_eq_freeDenom] at hres0
  exact hres0

private lemma nuc_add_lt' {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)

private lemma nuc_sub_lt' {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) :
    (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuc_add_lt' hA (by rwa [nuclearENorm_neg])

private lemma nuc_smul_lt' {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (c : ℂ) {A : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) : (c • A).nuclearENorm < ∞ := by
  rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA

private lemma edge_opNorm_le :
    ‖edge0Lift‖ ≤ 1 ∧ ‖edge1Lift‖ ≤ 1 ∧ ‖edge0Proj‖ ≤ 1 ∧ ‖edge1Proj‖ ≤ 1 := by
  refine ⟨opNorm_le_bound _ zero_le_one fun u ↦ ?_, opNorm_le_bound _ zero_le_one fun u ↦ ?_,
    opNorm_le_bound _ zero_le_one fun x ↦ ?_, opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  · rw [edge0Lift_apply, one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
  · rw [edge1Lift_apply, one_mul, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)]
  · rw [edge0Proj_apply, one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [edge1Proj_apply, one_mul, WithLp.prod_norm_eq_of_L2]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private noncomputable def rankTwoOp (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u₁ u₂ v₁ v₂ : HalfLineL2) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  M 0 0 • rankOne ℂ (edge0Lift u₁) (edge0Lift v₁) +
  M 0 1 • rankOne ℂ (edge0Lift u₁) (edge1Lift v₂) +
  M 1 0 • rankOne ℂ (edge1Lift u₂) (edge0Lift v₁) +
  M 1 1 • rankOne ℂ (edge1Lift u₂) (edge1Lift v₂)

private lemma rankTwoOp_fst_snd (M : Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ v₁ v₂ : HalfLineL2)
    (f : TwoEdgeL2) :
    (WithLp.ofLp (rankTwoOp M u₁ u₂ v₁ v₂ f)).1 =
      (M 0 0 * ⟪v₁, (WithLp.ofLp f).1⟫_ℂ + M 0 1 * ⟪v₂, (WithLp.ofLp f).2⟫_ℂ) • u₁ ∧
    (WithLp.ofLp (rankTwoOp M u₁ u₂ v₁ v₂ f)).2 =
      (M 1 0 * ⟪v₁, (WithLp.ofLp f).1⟫_ℂ + M 1 1 * ⟪v₂, (WithLp.ofLp f).2⟫_ℂ) • u₂ := by
  constructor <;>
  · simp only [rankTwoOp, add_apply, smul_apply, rankOne_apply, edge0Lift_apply, edge1Lift_apply,
      WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add, WithLp.ofLp_add,
      WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
      smul_smul]
    rw [add_smul]

private lemma nuclearENorm_rankTwoOp_lt_top (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u₁ u₂ v₁ v₂ : HalfLineL2) : (rankTwoOp M u₁ u₂ v₁ v₂).nuclearENorm < ∞ :=
  nuc_add_lt' (nuc_add_lt' (nuc_add_lt'
    (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _))
    (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _)))
    (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _)))
    (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _))

private lemma opTrace_rankTwoOp (M : Matrix (Fin 2) (Fin 2) ℂ) (u₁ u₂ v₁ v₂ : HalfLineL2) :
    opTrace (rankTwoOp M u₁ u₂ v₁ v₂) = M 0 0 * ⟪v₁, u₁⟫_ℂ + M 1 1 * ⟪v₂, u₂⟫_ℂ := by
  have hlt (c : ℂ) (x y : TwoEdgeL2) : (c • rankOne ℂ x y).nuclearENorm < ∞ :=
    nuc_smul_lt' c (nuclearENorm_rankOne_lt_top x y)
  rw [rankTwoOp, opTrace_add (nuc_add_lt' (nuc_add_lt' (hlt ..) (hlt ..)) (hlt ..)) (hlt ..),
    opTrace_add (nuc_add_lt' (hlt ..) (hlt ..)) (hlt ..), opTrace_add (hlt ..) (hlt ..),
    opTrace_smul, opTrace_smul, opTrace_smul, opTrace_smul,
    opTrace_rankOne, opTrace_rankOne, opTrace_rankOne, opTrace_rankOne]
  simp [WithLp.prod_inner_apply]

/-! ### Section 1: Block-Diagonal Operators and Genuine Birman–Schwinger Operator -/

/-- Block-diagonal continuous linear operator on `TwoEdgeL2` built from two half-line operators. -/
noncomputable def blockDiagOp (T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  edge0Lift ∘L T₁ ∘L edge0Proj + edge1Lift ∘L T₂ ∘L edge1Proj

/-- Definitional unfolding of `blockDiagOp`. -/
theorem blockDiagOp_def (T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2) :
    blockDiagOp T₁ T₂ = edge0Lift ∘L T₁ ∘L edge0Proj + edge1Lift ∘L T₂ ∘L edge1Proj := by
  rw [blockDiagOp]

/-- Pointwise evaluation of `blockDiagOp`. -/
@[simp]
theorem blockDiagOp_apply (T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2) (f : TwoEdgeL2) :
    blockDiagOp T₁ T₂ f = WithLp.toLp 2 (T₁ (WithLp.ofLp f).1, T₂ (WithLp.ofLp f).2) := by
  rw [blockDiagOp_def]; apply WithLp.ofLp_injective 2; simp

private lemma nuclearENorm_blockDiagOp_le (T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2) :
    (blockDiagOp T₁ T₂).nuclearENorm ≤ T₁.nuclearENorm + T₂.nuclearENorm := by
  obtain ⟨hL0, hL1, hP0, hP1⟩ := edge_opNorm_le
  have hcomp {L : HalfLineL2 →L[ℂ] TwoEdgeL2} {P : TwoEdgeL2 →L[ℂ] HalfLineL2}
      (hL : ‖L‖ ≤ 1) (hP : ‖P‖ ≤ 1) (T : HalfLineL2 →L[ℂ] HalfLineL2) :
      (L ∘L T ∘L P).nuclearENorm ≤ T.nuclearENorm := by
    have hLe : ‖L‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hL
    have hPe : ‖P‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hP
    refine (nuclearENorm_comp_left_le L _).trans
      ((mul_le_mul_of_nonneg_left (nuclearENorm_comp_right_le T P) zero_le).trans ?_)
    calc ‖L‖ₑ * (T.nuclearENorm * ‖P‖ₑ) ≤ 1 * (T.nuclearENorm * 1) := by gcongr
      _ = T.nuclearENorm := by simp
  rw [blockDiagOp_def]
  exact (nuclearENorm_add_le _ _).trans (add_le_add (hcomp hL0 hP0 T₁) (hcomp hL1 hP1 T₂))

/-- A block-diagonal operator with trace-class diagonal blocks is trace-class. -/
theorem nuclearENorm_blockDiagOp_lt_top {T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2}
    (h₁ : T₁.nuclearENorm < ∞) (h₂ : T₂.nuclearENorm < ∞) :
    (blockDiagOp T₁ T₂).nuclearENorm < ∞ :=
  (nuclearENorm_blockDiagOp_le T₁ T₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)

/-- Fredholm determinant of a trace-class block-diagonal operator factors as the product of block
determinants. -/
theorem opFredholmDet_blockDiagOp {T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2}
    (h₁ : T₁.nuclearENorm < ∞) (h₂ : T₂.nuclearENorm < ∞) :
    opFredholmDet (blockDiagOp T₁ T₂) = opFredholmDet T₁ * opFredholmDet T₂ := by
  set A := edge0Lift ∘L T₁ ∘L edge0Proj; set B := edge1Lift ∘L T₂ ∘L edge1Proj
  have hA : A.nuclearENorm < ∞ :=
    nuclearENorm_comp_left_lt_top edge0Lift (nuclearENorm_comp_right_lt_top h₁ edge0Proj)
  have hB : B.nuclearENorm < ∞ :=
    nuclearENorm_comp_left_lt_top edge1Lift (nuclearENorm_comp_right_lt_top h₂ edge1Proj)
  have hAB : A ∘L B = 0 := by ext f; apply WithLp.ofLp_injective 2; simp [A, B]
  rw [show blockDiagOp T₁ T₂ = A + B + A ∘L B by rw [hAB, add_zero, blockDiagOp_def],
    opFredholmDet_mul_formula hA hB]
  have hdetA : opFredholmDet A = opFredholmDet T₁ := by
    rw [show A = (edge0Lift ∘L T₁) ∘L edge0Proj by ext f; simp [A],
      opFredholmDet_comp_comm_of_left (nuclearENorm_comp_left_lt_top edge0Lift h₁) edge0Proj]
    congr 1; ext u; simp
  have hdetB : opFredholmDet B = opFredholmDet T₂ := by
    rw [show B = (edge1Lift ∘L T₂) ∘L edge1Proj by ext f; simp [B],
      opFredholmDet_comp_comm_of_left (nuclearENorm_comp_left_lt_top edge1Lift h₂) edge1Proj]
    congr 1; ext u; simp
  rw [hdetA, hdetB]

/-- Decoupled two-edge Dirichlet Birman–Schwinger operator
`u R_0^D(\zeta^2) v` on `TwoEdgeL2`. -/
noncomputable def birmanSchwingerDirichletTwoEdgeOp (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  blockDiagOp (birmanSchwingerDirichletOp V₁ ζ) (birmanSchwingerDirichletOp V₂ ζ)

/-- Definitional unfolding of `birmanSchwingerDirichletTwoEdgeOp`. -/
theorem birmanSchwingerDirichletTwoEdgeOp_def (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    birmanSchwingerDirichletTwoEdgeOp V₁ V₂ ζ =
      blockDiagOp (birmanSchwingerDirichletOp V₁ ζ) (birmanSchwingerDirichletOp V₂ ζ) := by
  rw [birmanSchwingerDirichletTwoEdgeOp]

/-- Rank-two Krein boundary correction `u K_0^{\mathcal{A}}(\zeta^2) v` to the two-edge
Birman–Schwinger operator. -/
noncomputable def birmanSchwingerKreinOp (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  rankTwoOp (kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ))
    (uExpLp V₁ ζ) (uExpLp V₂ ζ) (vExpStarLp V₁ ζ) (vExpStarLp V₂ ζ)

/-- Definitional unfolding of `birmanSchwingerKreinOp`. -/
theorem birmanSchwingerKreinOp_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ =
      let M := kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ)
      M 0 0 • rankOne ℂ (edge0Lift (uExpLp V₁ ζ)) (edge0Lift (vExpStarLp V₁ ζ)) +
      M 0 1 • rankOne ℂ (edge0Lift (uExpLp V₁ ζ)) (edge1Lift (vExpStarLp V₂ ζ)) +
      M 1 0 • rankOne ℂ (edge1Lift (uExpLp V₂ ζ)) (edge0Lift (vExpStarLp V₁ ζ)) +
      M 1 1 • rankOne ℂ (edge1Lift (uExpLp V₂ ζ)) (edge1Lift (vExpStarLp V₂ ζ)) := by
  rw [birmanSchwingerKreinOp, rankTwoOp]

/-- Genuine two-edge Birman–Schwinger operator `u R_0^{\mathcal{A}}(\zeta^2) v` on `TwoEdgeL2` for
the Schrödinger operator with generalized point interaction `\mathcal{A}`. -/
noncomputable def birmanSchwingerOpA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  birmanSchwingerDirichletTwoEdgeOp V₁ V₂ ζ + birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ

/-- Definitional unfolding of `birmanSchwingerOpA`. -/
theorem birmanSchwingerOpA_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ =
      birmanSchwingerDirichletTwoEdgeOp V₁ V₂ ζ + birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ := by
  rw [birmanSchwingerOpA]

/-- Genuine Fredholm perturbation determinant
`D(\zeta^2) = \det(I + u R_0^{\mathcal{A}}(\zeta^2) v)` of `(H_V^{\mathcal{A}}, H_0^{\mathcal{A}})`.
-/
noncomputable def perturbationDetOpA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  opFredholmDet (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ)

/-- Definitional unfolding of `perturbationDetOpA`. -/
theorem perturbationDetOpA_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ =
      opFredholmDet (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ) := by
  rw [perturbationDetOpA]

/-- Trace-class regularity of the genuine Birman–Schwinger operator `birmanSchwingerOpA`. -/
theorem nuclearENorm_birmanSchwingerOpA_lt_top (ϕ a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ).nuclearENorm < ⊤ := by
  rw [birmanSchwingerOpA_def, birmanSchwingerDirichletTwoEdgeOp_def, birmanSchwingerKreinOp]
  exact nuc_add_lt'
    (nuclearENorm_blockDiagOp_lt_top
      ((nuclearENorm_birmanSchwingerDirichletOp_le hV₁ hζ).trans_lt ENNReal.ofReal_lt_top)
      ((nuclearENorm_birmanSchwingerDirichletOp_le hV₂ hζ).trans_lt ENNReal.ofReal_lt_top))
    (nuclearENorm_rankTwoOp_lt_top _ _ _ _ _)

/-- Fredholm determinant of the decoupled two-edge Dirichlet Birman–Schwinger operator equals the
product `w_1(\zeta) w_2(\zeta)` of half-line Jost functions. -/
theorem opFredholmDet_birmanSchwingerDirichletTwoEdgeOp {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im) :
    opFredholmDet (birmanSchwingerDirichletTwoEdgeOp V₁ V₂ ζ) =
      halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0 := by
  rw [birmanSchwingerDirichletTwoEdgeOp_def,
    opFredholmDet_blockDiagOp
      ((nuclearENorm_birmanSchwingerDirichletOp_le hV₁ hζ).trans_lt ENNReal.ofReal_lt_top)
      ((nuclearENorm_birmanSchwingerDirichletOp_le hV₂ hζ).trans_lt ENNReal.ofReal_lt_top),
    opFredholmDet_birmanSchwingerDirichletOp_eq_halfLineJost hV₁ hζ,
    opFredholmDet_birmanSchwingerDirichletOp_eq_halfLineJost hV₂ hζ]

private lemma inner_vExpStarLp_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    (f : HalfLineL2) :
    ⟪vExpStarLp V ζ, f⟫_ℂ =
      ∫ y in Ioi (0 : ℝ), vF V y * exp (I * ζ * (y : ℂ)) * (f : ℝ → ℂ) y := by
  rw [MeasureTheory.L2.inner_def]; set g : ℝ → ℂ := (f : ℝ → ℂ)
  refine (integral_congr_ae (vExpStarLp_ae_eq hV hζ |>.mono fun y hy ↦ by
    dsimp only; rw [hy]
    simp only [RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]) :
    ∫ y, inner ℂ _ (g y) ∂μH = ∫ y, vF V y * exp (I * ζ * (y : ℂ)) * g y ∂μH).trans
    (by rw [halfLineMeasure_def])

private lemma halfLineL2_norm_sq_eq_integral (f : HalfLineL2) :
    ‖f‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  set g : ℝ → ℂ := (f : ℝ → ℂ)
  have hint : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) μH :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h : ⟪f, f⟫_ℂ = ((∫ x, ‖g x‖ ^ 2 ∂μH : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hc := Complex.ofRealCLM.integral_comp_comm hint
    exact (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [Complex.ofRealCLM_apply, g])).trans hc
  have h' : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x in Ioi (0 : ℝ), ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← halfLineMeasure_def, ← h, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
  exact Complex.ofReal_injective h'

private lemma integrableOn_vExp_mul {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    (f : HalfLineL2) :
    IntegrableOn (fun y : ℝ ↦ vF V y * exp (I * ζ * (y : ℂ)) * (f : ℝ → ℂ) y) (Ioi 0) volume := by
  change Integrable _ μH
  have hconj : MemLp (fun y : ℝ ↦ starRingEnd ℂ ((vExpStarLp V ζ : ℝ → ℂ) y)) 2 μH :=
    (Lp.memLp (vExpStarLp V ζ)).mono
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (vExpStarLp V ζ)))
      (ae_of_all _ fun _ ↦ by simp)
  exact (hconj.ae_eq (vExpStarLp_ae_eq hV hζ |>.mono fun _ hy ↦ by rw [hy]; simp)).integrable_mul
    (Lp.memLp f)

private lemma integrableOn_u_fK_v_mul {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    (f : HalfLineL2) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ uF V x * fK ζ x y * vF V y * (f : ℝ → ℂ) y) (Ioi 0) volume := by
  change Integrable _ μH
  refine (((memLp_potFactorV hV).integrable_mul (Lp.memLp f)).norm.const_mul
      (‖uF V x‖ / ‖ζ‖)).mono'
    (((aestronglyMeasurable_const.mul ((meas_fK ζ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      (asm_v hV)).mul (Lp.aestronglyMeasurable f))
    (ae_pos_μH'.mono fun y hy ↦ ?_)
  have hK : ‖fK ζ x y‖ ≤ 1 / ‖ζ‖ :=
    (norm_freeDirichletKernel_le hζ hx hy.le).trans
      (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)]))
        (norm_nonneg _))
  dsimp only [Pi.mul_apply]
  rw [show ‖uF V x * fK ζ x y * vF V y * (f : ℝ → ℂ) y‖ =
      ‖uF V x‖ * ‖fK ζ x y‖ * ‖vF V y * (f : ℝ → ℂ) y‖ by simp only [norm_mul]; ring,
    show ‖uF V x‖ / ‖ζ‖ * ‖vF V y * (f : ℝ → ℂ) y‖ =
      ‖uF V x‖ * (1 / ‖ζ‖) * ‖vF V y * (f : ℝ → ℂ) y‖ by ring]
  gcongr

private lemma freeKreinCoeff_eq (ϕ a b c d : ℝ) (ζ : ℂ) :
    let M := kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ)
    (∀ x y : ℝ, freeKreinKernel ϕ a b c d ζ 0 0 x y =
        fK ζ x y + M 0 0 * exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ))) ∧
    (∀ x y : ℝ, freeKreinKernel ϕ a b c d ζ 0 1 x y =
        M 0 1 * exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ))) ∧
    (∀ x y : ℝ, freeKreinKernel ϕ a b c d ζ 1 0 x y =
        M 1 0 * exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ))) ∧
    (∀ x y : ℝ, freeKreinKernel ϕ a b c d ζ 1 1 x y =
        fK ζ x y + M 1 1 * exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ))) := by
  dsimp only
  have hL : charFuncL a b c d 1 (I * ζ) 1 (I * ζ) = freeDenom a b c d ζ := by
    simpa only [freeJost_zero, freeJostDeriv_zero] using freeCharFuncL_eq a b c d ζ
  have hexp (x y : ℝ) : exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)) =
      exp (I * ζ * ((x : ℂ) + (y : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [freeKreinKernel_zero_zero, freeDirichletKernel_def, kreinCoeffMatrix_zero_zero, hL,
      mul_assoc (-_), hexp]; simp only [div_one, one_pow, mul_one]; ring
  · rw [freeKreinKernel_zero_one, kreinCoeffMatrix_zero_one, hL, mul_assoc,
    hexp]; simp only [mul_one]
    have h2 : exp (I * (ϕ : ℂ)) * exp (I * ζ * ((x : ℂ) + (y : ℂ))) =
        exp (I * (ζ * ((x : ℂ) + (y : ℂ)) + (ϕ : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination (((a : ℂ) * d - b * c) / freeDenom a b c d ζ) * h2.symm
  · rw [freeKreinKernel_one_zero, kreinCoeffMatrix_one_zero, hL, mul_assoc,
    hexp]; simp only [mul_one]
    have h2 : exp (-I * (ϕ : ℂ)) * exp (I * ζ * ((x : ℂ) + (y : ℂ))) =
        exp (I * (ζ * ((x : ℂ) + (y : ℂ)) - (ϕ : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((1 : ℂ) / freeDenom a b c d ζ) * h2.symm
  · rw [freeKreinKernel_one_one, freeDirichletKernel_def, kreinCoeffMatrix_one_one, hL,
      mul_assoc (-_), hexp]; simp only [div_one, one_pow, mul_one]; ring

/-- Integral kernel representation of `birmanSchwingerOpA`: both components agree a.e. on
`(0, \infty)` with the integral operator having kernel
`u_j(x) R_{0,(j,l)}^{\mathcal{A}}(x, y; \zeta^2) v_l(y)`. -/
theorem birmanSchwingerOpA_ae_eq (ϕ a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (_hD₀ : freeDenom a b c d ζ ≠ 0) (f : TwoEdgeL2) :
    (((WithLp.ofLp (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ f)).1 : HalfLineL2) : ℝ → ℂ) =ᵐ[μH]
      (fun x ↦ ∫ y in Ioi (0 : ℝ),
        (uF V₁ x * freeKreinKernel ϕ a b c d ζ 0 0 x y * vF V₁ y *
          ((WithLp.ofLp f).1 : ℝ → ℂ) y +
         uF V₁ x * freeKreinKernel ϕ a b c d ζ 0 1 x y * vF V₂ y *
          ((WithLp.ofLp f).2 : ℝ → ℂ) y)) ∧
    (((WithLp.ofLp (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ f)).2 : HalfLineL2) : ℝ → ℂ) =ᵐ[μH]
      (fun x ↦ ∫ y in Ioi (0 : ℝ),
        (uF V₂ x * freeKreinKernel ϕ a b c d ζ 1 0 x y * vF V₁ y *
          ((WithLp.ofLp f).1 : ℝ → ℂ) y +
         uF V₂ x * freeKreinKernel ϕ a b c d ζ 1 1 x y * vF V₂ y *
          ((WithLp.ofLp f).2 : ℝ → ℂ) y)) := by
  set f₁ := (WithLp.ofLp f).1; set f₂ := (WithLp.ofLp f).2
  set M := kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ)
  obtain ⟨hK00, hK01, hK10, hK11⟩ := freeKreinCoeff_eq ϕ a b c d ζ
  have hcomp := rankTwoOp_fst_snd M (uExpLp V₁ ζ) (uExpLp V₂ ζ) (vExpStarLp V₁ ζ)
    (vExpStarLp V₂ ζ) f
  have hstep : ∀ {W : ℝ → ℝ} (hW : IsL1Potential W) (g : HalfLineL2) (m₁ m₂ : ℂ),
      ((birmanSchwingerDirichletOp W ζ g +
        (m₁ * ⟪vExpStarLp V₁ ζ, f₁⟫_ℂ + m₂ * ⟪vExpStarLp V₂ ζ, f₂⟫_ℂ) • uExpLp W ζ :
          HalfLineL2) : ℝ → ℂ) =ᵐ[μH] fun x ↦
        ∫ y in Ioi (0 : ℝ), (uF W x * fK ζ x y * vF W y * (g : ℝ → ℂ) y +
          (m₁ * (uF W x * exp (I * ζ * (x : ℂ)))) *
            (vF V₁ y * exp (I * ζ * (y : ℂ)) * (f₁ : ℝ → ℂ) y) +
          (m₂ * (uF W x * exp (I * ζ * (x : ℂ)))) *
            (vF V₂ y * exp (I * ζ * (y : ℂ)) * (f₂ : ℝ → ℂ) y)) := by
    intro W hW g m₁ m₂
    set c := m₁ * ⟪vExpStarLp V₁ ζ, f₁⟫_ℂ + m₂ * ⟪vExpStarLp V₂ ζ, f₂⟫_ℂ
    filter_upwards [Lp.coeFn_add (birmanSchwingerDirichletOp W ζ g) (c • uExpLp W ζ),
      Lp.coeFn_smul c (uExpLp W ζ), birmanSchwingerDirichletOp_ae_eq hW hζ g,
      uExpLp_ae_eq hW hζ, ae_pos_μH'] with x hxadd hxsm hxD hxu hxpos
    rw [hxadd, Pi.add_apply, hxsm, Pi.smul_apply, smul_eq_mul, hxD, hxu]
    simp only [c, inner_vExpStarLp_eq hV₁ hζ f₁, inner_vExpStarLp_eq hV₂ hζ f₂]
    set a₁ := m₁ * (uF W x * exp (I * ζ * (x : ℂ)))
    set a₂ := m₂ * (uF W x * exp (I * ζ * (x : ℂ)))
    have hA := integrableOn_u_fK_v_mul hW hζ g hxpos.le
    have hB : IntegrableOn (fun y ↦ a₁ * (vF V₁ y * exp (I * ζ * (y : ℂ)) * (f₁ : ℝ → ℂ) y))
        (Ioi 0) volume := (integrableOn_vExp_mul hV₁ hζ f₁).const_mul a₁
    have hC : IntegrableOn (fun y ↦ a₂ * (vF V₂ y * exp (I * ζ * (y : ℂ)) * (f₂ : ℝ → ℂ) y))
        (Ioi 0) volume := (integrableOn_vExp_mul hV₂ hζ f₂).const_mul a₂
    have hAB : IntegrableOn (fun y ↦ uF W x * fK ζ x y * vF W y * (g : ℝ → ℂ) y +
        a₁ * (vF V₁ y * exp (I * ζ * (y : ℂ)) * (f₁ : ℝ → ℂ) y)) (Ioi 0) volume := hA.add hB
    rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul]
    simp only [a₁, a₂]; ring
  constructor
  · have h1 : (WithLp.ofLp (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ f)).1 =
        birmanSchwingerDirichletOp V₁ ζ f₁ +
          (M 0 0 * ⟪vExpStarLp V₁ ζ, f₁⟫_ℂ + M 0 1 * ⟪vExpStarLp V₂ ζ, f₂⟫_ℂ) • uExpLp V₁ ζ := by
      rw [birmanSchwingerOpA_def, birmanSchwingerDirichletTwoEdgeOp_def, birmanSchwingerKreinOp]
      simp only [add_apply, WithLp.ofLp_add, Prod.fst_add, blockDiagOp_apply, hcomp.1, f₁, f₂, M]
    rw [h1]; refine (hstep hV₁ f₁ (M 0 0) (M 0 1)).trans (ae_of_all _ fun x ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; rw [hK00 x y, hK01 x y]; ring
  · have h2 : (WithLp.ofLp (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ f)).2 =
        birmanSchwingerDirichletOp V₂ ζ f₂ +
          (M 1 0 * ⟪vExpStarLp V₁ ζ, f₁⟫_ℂ + M 1 1 * ⟪vExpStarLp V₂ ζ, f₂⟫_ℂ) • uExpLp V₂ ζ := by
      rw [birmanSchwingerOpA_def, birmanSchwingerDirichletTwoEdgeOp_def, birmanSchwingerKreinOp]
      simp only [add_apply, WithLp.ofLp_add, Prod.snd_add, blockDiagOp_apply, hcomp.2, f₁, f₂, M]
    rw [h2]; refine (hstep hV₂ f₂ (M 1 0) (M 1 1)).trans (ae_of_all _ fun x ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; rw [hK10 x y, hK11 x y]; ring

/-! ### Section 2: Volterra and Inner-Product Identities for `uJostLp` -/

private lemma norm_halfLineJost_le_exp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im)
    {x : ℝ} (hx : 0 ≤ x) : ‖halfLineJost V ζ x‖ ≤ Real.exp (tailL1 V 0 / ‖ζ‖) :=
  (norm_halfLineJost_le hV hζ hx).trans <| (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (tailL1_antitone hV le_rfl hx)
      (norm_nonneg _))) (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma memLp_uJost {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    MemLp (fun x : ℝ ↦ uF V x * halfLineJost V ζ x) 2 μH := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ uF V x * halfLineJost V ζ x) μH :=
    (asm_u hV).mul (((continuousOn_halfLineJost hV hζ).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((isL1Potential_iff.mp hV).abs.const_mul (Real.exp (tailL1 V 0 / ‖ζ‖) ^ 2)).mono'
    (hmeas.norm.pow 2) (ae_pos_μH'.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_potFactorU_sq]
  calc |V x| * ‖halfLineJost V ζ x‖ ^ 2 ≤ |V x| * Real.exp (tailL1 V 0 / ‖ζ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_halfLineJost_le_exp hV hζ hx.le) 2) (abs_nonneg _)
    _ = Real.exp (tailL1 V 0 / ‖ζ‖) ^ 2 * |V x| := mul_comm _ _

/-- Half-line `L^2` vector `x \mapsto u(x) \theta(x, \zeta)`. -/
noncomputable def uJostLp (V : ℝ → ℝ) (ζ : ℂ) : HalfLineL2 := by
  classical
  exact if h : IsL1Potential V ∧ 0 < ζ.im then
    (memLp_uJost h.1 h.2).toLp (fun x ↦ uF V x * halfLineJost V ζ x) else 0

/-- Almost-everywhere evaluation of `uJostLp`. -/
theorem uJostLp_ae_eq {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (uJostLp V ζ : ℝ → ℂ) =ᵐ[μH] fun x ↦ uF V x * halfLineJost V ζ x := by
  classical
  rw [uJostLp, dite_eq_left]; · exact (memLp_uJost hV hζ).coeFn_toLp
  · exact ⟨hV, hζ⟩

private lemma wronskian_int_Ioc {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {u u' v v' : ℝ → ℂ}
    (hu : CaratheodorySol 0 (ζ ^ 2) u u') (hv : CaratheodorySol V (ζ ^ 2) v v') :
    ∫ t in Ioc a b, (V t : ℂ) * u t * v t = wronskian u u' v v' b - wronskian u u' v v' a := by
  rw [← intervalIntegral.integral_of_le hab,
    wronskian_caratheodory_sub_pot isL1Potential_zero' hV ha hab hu hv]
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp

private lemma wronskian_int_Ioi_jost {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi x, (V t : ℂ) * freeJost ζ t * halfLineJost V ζ t =
      -wronskian (freeJost ζ) (freeJostDeriv ζ) (halfLineJost V ζ) (halfLineJostDeriv V ζ) x := by
  have hint : IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * freeJost ζ t * halfLineJost V ζ t)
      (Ioi x) volume := by
    have hfc : Continuous (freeJost ζ) := by
      rw [show freeJost ζ = fun t : ℝ ↦ exp (I * ζ * (t : ℂ)) from funext (freeJost_def ζ)]
      fun_prop
    refine (((isL1Potential_iff.mp hV).mono_set (Ioi_subset_Ioi hx)).abs.const_mul
        (Real.exp (tailL1 V 0 / ‖ζ‖))).mono'
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((isL1Potential_iff.mp hV).mono_set (Ioi_subset_Ioi hx)).aestronglyMeasurable).mul
        hfc.aestronglyMeasurable).mul
        (((continuousOn_halfLineJost hV hζ).mono
          ((Ioi_subset_Ioi hx).trans Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi))
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := le_trans hx ht.le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, freeJost_def, norm_exp_I_ofReal]
    have h1 : Real.exp (-ζ.im * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc |V t| * Real.exp (-ζ.im * t) * ‖halfLineJost V ζ t‖
        ≤ |V t| * 1 * Real.exp (tailL1 V 0 / ‖ζ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (norm_halfLineJost_le_exp hV hζ ht0) (norm_nonneg _) (by positivity)
      _ = Real.exp (tailL1 V 0 / ‖ζ‖) * |V t| := by ring
  have htend : Tendsto (fun R : ℝ ↦ wronskian (freeJost ζ) (freeJostDeriv ζ)
      (halfLineJost V ζ) (halfLineJostDeriv V ζ) R) atTop (𝓝 0) := by
    set C := tailL1 V 0 * Real.exp (tailL1 V 0 / ‖ζ‖)
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ C * Real.exp (-(2 * ζ.im) * R))
      (Eventually.mono (Ici_mem_atTop (0 : ℝ)) fun R hR ↦ ?_) ?_
    · rw [wronskian_apply, freeJost_def, freeJostDeriv_def,
        show exp (I * ζ * (R : ℂ)) * halfLineJostDeriv V ζ R -
            I * ζ * exp (I * ζ * (R : ℂ)) * halfLineJost V ζ R =
          exp (I * ζ * (R : ℂ)) * (halfLineJostDeriv V ζ R - I * ζ * halfLineJost V ζ R) by ring,
        norm_mul, norm_exp_I_ofReal]
      have hbd := (norm_halfLineJostDeriv_sub_free_le hV hζ hR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (tailL1_antitone hV le_rfl hR)
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (tailL1_antitone hV le_rfl hR)
            (norm_nonneg _))) (Real.exp_nonneg _) (tailL1_nonneg V 0)) (Real.exp_nonneg _))
      refine (mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)).trans_eq ?_
      rw [show Real.exp (-(2 * ζ.im) * R) = Real.exp (-ζ.im * R) * Real.exp (-ζ.im * R) by
        rw [← Real.exp_add]; congr 1; ring]; simp only [C]; ring
    · have hlin : Tendsto (fun R : ℝ ↦ -(2 * ζ.im) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hlim := intervalIntegral_tendsto_integral_Ioi x hint tendsto_id
  have heq : (fun R : ℝ ↦ ∫ t in x..R, (V t : ℂ) * freeJost ζ t * halfLineJost V ζ t) =ᶠ[atTop]
      fun R : ℝ ↦ wronskian (freeJost ζ) (freeJostDeriv ζ)
        (halfLineJost V ζ) (halfLineJostDeriv V ζ) R -
        wronskian (freeJost ζ) (freeJostDeriv ζ)
        (halfLineJost V ζ) (halfLineJostDeriv V ζ) x :=
    Eventually.mono (Ici_mem_atTop x) fun R hR ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le hR]
      exact wronskian_int_Ioc hV hx hR (caratheodorySol_freeJost hζ)
        (caratheodorySol_halfLineJost hV hζ)
  simpa only [zero_sub] using tendsto_nhds_unique (hlim.congr' heq)
    (htend.sub_const (wronskian (freeJost ζ) (freeJostDeriv ζ)
      (halfLineJost V ζ) (halfLineJostDeriv V ζ) x))

private lemma integral_freeDirichletKernel_mul_V_jost {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Ioi (0 : ℝ), fK ζ x y * (V y : ℂ) * halfLineJost V ζ y =
      halfLineJost V ζ 0 * exp (I * ζ * (x : ℂ)) - halfLineJost V ζ x := by
  have hint : IntegrableOn (fun y : ℝ ↦ fK ζ x y * (V y : ℂ) * halfLineJost V ζ y)
      (Ioi 0) volume := by
    refine ((isL1Potential_iff.mp hV).abs.const_mul
      ((1 / ‖ζ‖) * Real.exp (tailL1 V 0 / ‖ζ‖))).mono'
      ((((meas_fK ζ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (isL1Potential_iff.mp hV).aestronglyMeasurable)).mul
        (((continuousOn_halfLineJost hV hζ).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi)) (ae_pos_μH'.mono fun y hy ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hK : ‖fK ζ x y‖ ≤ 1 / ‖ζ‖ := (norm_freeDirichletKernel_le hζ hx hy.le).trans
      (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x - y)]))
        (norm_nonneg _))
    calc ‖fK ζ x y‖ * |V y| * ‖halfLineJost V ζ y‖
        ≤ (1 / ‖ζ‖) * |V y| * Real.exp (tailL1 V 0 / ‖ζ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
            (norm_halfLineJost_le_exp hV hζ hy.le) (norm_nonneg _) (by positivity)
      _ = (1 / ‖ζ‖) * Real.exp (tailL1 V 0 / ‖ζ‖) * |V y| := by ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))]
  have h1 : ∫ y in Ioc (0 : ℝ) x, fK ζ x y * (V y : ℂ) * halfLineJost V ζ y =
      freeJost ζ x * (wronskian (freeRegular ζ) (freeRegularDeriv ζ)
        (halfLineJost V ζ) (halfLineJostDeriv V ζ) x + halfLineJost V ζ 0) := by
    have hcongr : ∫ y in Ioc (0 : ℝ) x, fK ζ x y * (V y : ℂ) * halfLineJost V ζ y =
        freeJost ζ x * ∫ y in Ioc (0 : ℝ) x, (V y : ℂ) * freeRegular ζ y * halfLineJost V ζ y := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [freeDirichletKernel_symm, freeDirichletKernel_def, dirichletKernel_of_le _ _ _ hy.2,
        div_one]; ring
    have h0 : wronskian (freeRegular ζ) (freeRegularDeriv ζ)
        (halfLineJost V ζ) (halfLineJostDeriv V ζ) 0 = -halfLineJost V ζ 0 := by
      rw [wronskian_apply, freeRegular_zero, freeRegularDeriv_zero]; ring
    rw [hcongr, wronskian_int_Ioc hV le_rfl hx (caratheodorySol_freeRegular hζ)
      (caratheodorySol_halfLineJost hV hζ), h0]; ring
  have h2 : ∫ y in Ioi x, fK ζ x y * (V y : ℂ) * halfLineJost V ζ y =
      freeRegular ζ x * (-wronskian (freeJost ζ) (freeJostDeriv ζ)
        (halfLineJost V ζ) (halfLineJostDeriv V ζ) x) := by
    have hcongr : ∫ y in Ioi x, fK ζ x y * (V y : ℂ) * halfLineJost V ζ y =
        freeRegular ζ x * ∫ y in Ioi x, (V y : ℂ) * freeJost ζ y * halfLineJost V ζ y := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [freeDirichletKernel_def, dirichletKernel_of_le _ _ _ hy.le, div_one]; ring
    rw [hcongr, wronskian_int_Ioi_jost hV hζ hx]
  rw [h1, h2]
  have hW := wronskian_freeJost_freeRegular ζ x
  simp only [wronskian_apply] at hW ⊢
  rw [← freeJost_def]
  linear_combination -halfLineJost V ζ x * hW

/-- Volterra identity for `birmanSchwingerDirichletOp`:
`(1 + u R_0^D(\zeta^2) v)(u \theta) = w(\zeta) (u e^{i\zeta \cdot})`. -/
theorem one_add_birmanSchwingerDirichletOp_uJostLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    (1 + birmanSchwingerDirichletOp V ζ) (uJostLp V ζ) = halfLineJost V ζ 0 • uExpLp V ζ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (uJostLp V ζ) (birmanSchwingerDirichletOp V ζ (uJostLp V ζ)),
    Lp.coeFn_smul (halfLineJost V ζ 0) (uExpLp V ζ), uJostLp_ae_eq hV hζ,
    birmanSchwingerDirichletOp_ae_eq hV hζ (uJostLp V ζ), uExpLp_ae_eq hV hζ, ae_pos_μH']
    with x hxadd hxsm hxuJ hxBS hxuE hxpos
  change (uJostLp V ζ + birmanSchwingerDirichletOp V ζ (uJostLp V ζ)) x =
    (halfLineJost V ζ 0 • uExpLp V ζ) x
  rw [hxadd, Pi.add_apply, hxsm, Pi.smul_apply, smul_eq_mul, hxuJ, hxBS, hxuE]
  have hint : ∫ y in Ioi (0 : ℝ), uF V x * fK ζ x y * vF V y * (uJostLp V ζ : ℝ → ℂ) y =
      uF V x * ∫ y in Ioi (0 : ℝ), fK ζ x y * (V y : ℂ) * halfLineJost V ζ y := by
    rw [← integral_const_mul]; refine integral_congr_ae (uJostLp_ae_eq hV hζ |>.mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
    linear_combination uF V x * fK ζ x y * halfLineJost V ζ y * potFactorU_mul_potFactorV V y
  rw [hint, integral_freeDirichletKernel_mul_V_jost hV hζ hxpos.le]; ring

/-- Inverse Volterra identity: when `w(\zeta) \neq 0`,
`(1 - W_V(\zeta))(u e^{i\zeta \cdot}) = w(\zeta)^{-1} (u \theta)`. -/
theorem one_sub_birmanSchwingerDirichletInvOp_uExpLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ}
    (hζ : 0 < ζ.im) (hw : halfLineJost V ζ 0 ≠ 0) :
    (1 - birmanSchwingerDirichletInvOp V ζ) (uExpLp V ζ) =
      (halfLineJost V ζ 0)⁻¹ • uJostLp V ζ := by
  have h1 := congrArg (1 - birmanSchwingerDirichletInvOp V ζ : HalfLineL2 →L[ℂ] HalfLineL2)
    (one_add_birmanSchwingerDirichletOp_uJostLp hV hζ)
  have hinv := congrArg (· (uJostLp V ζ))
    (one_sub_inv_comp_one_add_birmanSchwingerDirichletOp hV hζ hw)
  simp only [comp_apply] at hinv; rw [hinv, map_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hw] using congrArg ((halfLineJost V ζ 0)⁻¹ • ·) h1.symm

/-- Inner-product identity relating `vExpStarLp` and `uJostLp` to the Jost boundary values:
`\langle vExpStarLp, uJostLp \rangle = i\zeta w(\zeta) - w'(\zeta)`. -/
theorem inner_vExpStarLp_uJostLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ⟪vExpStarLp V ζ, uJostLp V ζ⟫_ℂ =
      I * ζ * halfLineJost V ζ 0 - halfLineJostDeriv V ζ 0 := by
  rw [inner_vExpStarLp_eq hV hζ (uJostLp V ζ), halfLineJostDeriv_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero, sub_sub_cancel]
  refine integral_congr_ae (uJostLp_ae_eq hV hζ |>.mono fun y hy ↦ ?_)
  dsimp only; rw [hy]; dsimp only; rw [halfLineJost_def]
  have hexp : exp (I * ζ * (y : ℂ)) * exp (I * ζ * (y : ℂ)) = exp (2 * I * ζ * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination exp (2 * I * ζ * (y : ℂ)) * jostReduced V ζ y * potFactorU_mul_potFactorV V y +
    vF V y * uF V y * jostReduced V ζ y * hexp

/-! ### Section 3: Theorem 1.1 Part 2 — Perturbation Determinant Formula (`\eqref{PDEx}`) -/

private lemma kreinCoeffMatrix_det_formula (ϕ a b c d : ℝ) {ζ : ℂ}
    (hD₀ : freeDenom a b c d ζ ≠ 0) (w₁ w₁' w₂ w₂' : ℂ) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    let M := kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ)
    let s₁ := I * ζ - w₁' / w₁
    let s₂ := I * ζ - w₂' / w₂
    (1 + M 0 0 * s₁) * (1 + M 1 1 * s₂) - (M 0 1 * s₂) * (M 1 0 * s₁) =
      charFuncL a b c d w₁ w₁' w₂ w₂' / freeDenom a b c d ζ := by
  dsimp only; set D₀ := freeDenom a b c d ζ
  have hL : charFuncL a b c d 1 (I * ζ) 1 (I * ζ) = D₀ := by
    simpa only [freeJost_zero, freeJostDeriv_zero] using freeCharFuncL_eq a b c d ζ
  have hexp : exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  simp only [kreinCoeffMatrix_zero_zero, kreinCoeffMatrix_zero_one, kreinCoeffMatrix_one_zero,
    kreinCoeffMatrix_one_one, hL, div_one, one_pow, mul_one]
  rw [charFuncL_def]
  have hmul : (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ)) / D₀ * (I * ζ - w₂' / w₂)) *
      (-(exp (-I * (ϕ : ℂ)) / D₀) * (I * ζ - w₁' / w₁)) =
      -(((a : ℂ) * d - b * c) * (I * ζ - w₂' / w₂) * (I * ζ - w₁' / w₁)) / D₀ ^ 2 := by
    calc _ = -(((a : ℂ) * d - b * c) * (exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ))) *
          (I * ζ - w₂' / w₂) * (I * ζ - w₁' / w₁)) / D₀ ^ 2 := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [hmul]; field_simp [hD₀, hw₁, hw₂]
  have hD0_eq : D₀ = ((a : ℂ) - d) * I * ζ - ((b : ℂ) * ζ ^ 2 + c) := freeDenom_def a b c d ζ
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, I_sq]; norm_num
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, I_sq]; ring
  rw [hD0_eq]; ring_nf; simp only [I_sq, hI3, hI4]; ring

private lemma opFredholmDet_fin2_block (ϕ a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hD₀ : freeDenom a b c d ζ ≠ 0) (hw₁ : halfLineJost V₁ ζ 0 ≠ 0)
    (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    let B_V := blockDiagOp (birmanSchwingerDirichletInvOp V₁ ζ) (birmanSchwingerDirichletInvOp V₂ ζ)
    opFredholmDet ((1 - B_V) ∘L birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ) =
      charFuncL a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / freeDenom a b c d ζ := by
  dsimp only
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  set M := kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ)
  set x₀ := edge0Lift (w₁⁻¹ • uJostLp V₁ ζ); set x₁ := edge1Lift (w₂⁻¹ • uJostLp V₂ ζ)
  set y₀ := edge0Lift (vExpStarLp V₁ ζ); set y₁ := edge1Lift (vExpStarLp V₂ ζ)
  set s₁ := I * ζ - w₁' / w₁; set s₂ := I * ζ - w₂' / w₂
  let U : EuclideanSpace ℂ (Fin 2) →L[ℂ] TwoEdgeL2 :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight x₀ + (EuclideanSpace.proj (1 : Fin 2)).smulRight x₁
  let V : TwoEdgeL2 →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (M 0 0 • innerSL ℂ y₀ + M 0 1 • innerSL ℂ y₁).smulRight (EuclideanSpace.single 0 1) +
    (M 1 0 • innerSL ℂ y₀ + M 1 1 • innerSL ℂ y₁).smulRight (EuclideanSpace.single 1 1)
  have hproj (i j : Fin 2) :
      EuclideanSpace.proj i (EuclideanSpace.single j (1 : ℂ)) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.proj, EuclideanSpace.single]
  have hUV : (1 - blockDiagOp (birmanSchwingerDirichletInvOp V₁ ζ)
      (birmanSchwingerDirichletInvOp V₂ ζ)) ∘L birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ =
      U ∘L V := by
    have hx0 : (1 - blockDiagOp (birmanSchwingerDirichletInvOp V₁ ζ)
        (birmanSchwingerDirichletInvOp V₂ ζ)) (edge0Lift (uExpLp V₁ ζ)) = x₀ := by
      apply WithLp.ofLp_injective 2
      simp only [sub_apply, blockDiagOp_apply, edge0Lift_apply, WithLp.ofLp_sub, map_zero, x₀]
      exact Prod.ext (by simpa [sub_apply] using
        one_sub_birmanSchwingerDirichletInvOp_uExpLp hV₁ hζ hw₁) (by simp)
    have hx1 : (1 - blockDiagOp (birmanSchwingerDirichletInvOp V₁ ζ)
        (birmanSchwingerDirichletInvOp V₂ ζ)) (edge1Lift (uExpLp V₂ ζ)) = x₁ := by
      apply WithLp.ofLp_injective 2
      simp only [sub_apply, blockDiagOp_apply, edge1Lift_apply, WithLp.ofLp_sub, map_zero, x₁]
      exact Prod.ext (by simp) (by simpa [sub_apply] using
        one_sub_birmanSchwingerDirichletInvOp_uExpLp hV₂ hζ hw₂)
    ext f
    simp only [comp_apply, birmanSchwingerKreinOp_def, add_apply, smul_apply, rankOne_apply,
      map_add, map_smul, hx0, hx1, U, V, smulRight_apply, innerSL_apply_apply, smul_eq_mul,
      hproj, ite_true, ite_false, show ((1 : Fin 2) = 0) ↔ False by decide,
      show ((0 : Fin 2) = 1) ↔ False by decide, one_smul, zero_smul, add_zero, zero_add, M, y₀, y₁]
    simp only [add_smul, mul_smul]; abel
  rw [hUV, opFredholmDet_comp_comm_of_left
      (nuclearENorm_lt_top_of_finiteDimensional (Module.Finite.range U.toLinearMap)) V,
    opFredholmDet_eq_det_restrict (W := ⊤) le_top]
  let bs := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
    (Submodule.topEquiv (R := ℂ) (M := EuclideanSpace ℂ (Fin 2))).symm
  rw [← LinearMap.det_toMatrix bs, Matrix.det_fin_two]
  have hy0x0 : ⟪y₀, x₀⟫_ℂ = s₁ := by
    simp only [y₀, x₀, edge0Lift_apply, WithLp.prod_inner_apply, inner_zero_left, add_zero,
      inner_smul_right, inner_vExpStarLp_uJostLp hV₁ hζ, s₁]
    have hne : w₁ ≠ 0 := hw₁; field_simp [hne]; ring
  have hy1x1 : ⟪y₁, x₁⟫_ℂ = s₂ := by
    simp only [y₁, x₁, edge1Lift_apply, WithLp.prod_inner_apply, inner_zero_left, zero_add,
      inner_smul_right, inner_vExpStarLp_uJostLp hV₂ hζ, s₂]
    have hne : w₂ ≠ 0 := hw₂; field_simp [hne]; ring
  have hy0x1 : ⟪y₀, x₁⟫_ℂ = 0 := by simp [y₀, x₁, WithLp.prod_inner_apply]
  have hy1x0 : ⟪y₁, x₀⟫_ℂ = 0 := by simp [y₁, x₀, WithLp.prod_inner_apply]
  have hmat (i j : Fin 2) :
      LinearMap.toMatrix bs bs ((1 + V ∘L U).toLinearMap.restrict (p := ⊤) fun _ _ ↦ trivial) i j =
        ((1 + V ∘L U) (EuclideanSpace.single j 1)) i := by
    rw [LinearMap.toMatrix_apply]
    simp only [bs, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Submodule.topEquiv_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  simp only [hmat]
  have h0 : ((1 + V ∘L U) (EuclideanSpace.single 0 1)) =
      (1 + M 0 0 * s₁) • EuclideanSpace.single 0 1 + (M 1 0 * s₁) • EuclideanSpace.single 1 1 := by
    ext k
    simp only [add_apply, comp_apply, U, V, smulRight_apply, hproj, ite_true, ite_false,
      show ((1 : Fin 2) = 0) ↔ False by decide, one_smul, zero_smul, add_zero, smul_apply,
      innerSL_apply_apply, hy0x0, hy1x0, mul_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> simp [EuclideanSpace.single]
  have h1 : ((1 + V ∘L U) (EuclideanSpace.single 1 1)) =
      (M 0 1 * s₂) • EuclideanSpace.single 0 1 + (1 + M 1 1 * s₂) • EuclideanSpace.single 1 1 := by
    ext k
    simp only [add_apply, comp_apply, U, V, smulRight_apply, hproj, ite_true, ite_false,
      show ((0 : Fin 2) = 1) ↔ False by decide, one_smul, zero_smul, zero_add, smul_apply,
      innerSL_apply_apply, hy0x1, hy1x1, mul_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> simp [EuclideanSpace.single]
  rw [h0, h1]
  have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 = 1 := by simp [EuclideanSpace.single]
  have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = 0 := by simp [EuclideanSpace.single]
  have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0 = 0 := by simp [EuclideanSpace.single]
  have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1 = 1 := by simp [EuclideanSpace.single]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h01, h10, h11, mul_one, mul_zero,
    add_zero, zero_add]
  exact kreinCoeffMatrix_det_formula ϕ a b c d hD₀ w₁ w₁' w₂ w₂' hw₁ hw₂

private lemma perturbationDet_formula_of_jost_ne_zero_aux {ϕ a b c d : ℝ}
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hD₀ : freeDenom a b c d ζ ≠ 0) (hw₁ : halfLineJost V₁ ζ 0 ≠ 0)
    (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ =
      charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / freeDenom a b c d ζ := by
  set B_D := birmanSchwingerDirichletTwoEdgeOp V₁ V₂ ζ
  set B_V := blockDiagOp (birmanSchwingerDirichletInvOp V₁ ζ) (birmanSchwingerDirichletInvOp V₂ ζ)
  set F_0 := birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ
  have hBD : B_D.nuclearENorm < ∞ := nuclearENorm_blockDiagOp_lt_top
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₁ hζ).trans_lt ENNReal.ofReal_lt_top)
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₂ hζ).trans_lt ENNReal.ofReal_lt_top)
  have hC : ((1 - B_V) ∘L F_0).nuclearENorm < ∞ :=
    nuclearENorm_comp_left_lt_top (1 - B_V) (nuclearENorm_rankTwoOp_lt_top _ _ _ _ _)
  have hinv : (1 + B_D) ∘L (1 - B_V) = 1 := by
    ext f; apply WithLp.ofLp_injective 2
    have h1 := congrArg (· (WithLp.ofLp f).1)
      (one_add_birmanSchwingerDirichletOp_comp_one_sub_inv hV₁ hζ hw₁)
    have h2 := congrArg (· (WithLp.ofLp f).2)
      (one_add_birmanSchwingerDirichletOp_comp_one_sub_inv hV₂ hζ hw₂)
    simp only [comp_apply, add_apply, sub_apply, blockDiagOp_apply,
      birmanSchwingerDirichletTwoEdgeOp_def, WithLp.ofLp_add, WithLp.ofLp_sub,
      Prod.fst_sub, Prod.snd_sub, B_D, B_V] at h1 h2 ⊢
    exact Prod.ext h1 h2
  have hfac : birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ =
      B_D + (1 - B_V) ∘L F_0 + B_D ∘L ((1 - B_V) ∘L F_0) := by
    have hmul : (1 + B_D) ∘L ((1 - B_V) ∘L F_0) = F_0 := by
      rw [← comp_assoc, hinv]; ext f; simp
    have hA : birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ = B_D + F_0 := birmanSchwingerOpA_def ..
    conv_lhs => rw [hA, ← hmul]
    ext f; simp [add_apply, comp_apply]; abel
  rw [perturbationDetOpA_def, hfac, opFredholmDet_mul_formula hBD hC,
    opFredholmDet_birmanSchwingerDirichletTwoEdgeOp hV₁ hV₂ hζ,
    opFredholmDet_fin2_block ϕ a b c d hV₁ hV₂ hζ hD₀ hw₁ hw₂,
    ← mul_div_assoc, mul_comm (halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0), ← mul_assoc,
    charFuncL_mul_eq_charNumN hw₁ hw₂]

private lemma tendsto_potMulExpLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im)
    {g : ℂ → HalfLineL2} {w : ℝ → ℂ} (hw_asm : AEStronglyMeasurable w μH)
    (hw_sq : ∀ x, ‖w x‖ ^ 2 = |V x|)
    (hconj_eq : ∀ {ζ : ℂ}, 0 < ζ.im →
      ∀ᵐ x ∂μH, ‖((g ζ - g ζ₀ : HalfLineL2) : ℝ → ℂ) x‖ =
        ‖w x * exp (I * ζ * (x : ℂ)) - w x * exp (I * ζ₀ * (x : ℂ))‖) :
    Tendsto g (𝓝 ζ₀) (𝓝 (g ζ₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun ζ : ℂ ↦ ∫ x in Ioi (0 : ℝ),
      ‖w x * exp (I * ζ * (x : ℂ)) - w x * exp (I * ζ₀ * (x : ℂ))‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
    have hlim : Tendsto (fun ζ : ℂ ↦ ∫ x in Ioi (0 : ℝ),
        ‖w x * exp (I * ζ * (x : ℂ)) - w x * exp (I * ζ₀ * (x : ℂ))‖ ^ 2)
        (𝓝 ζ₀) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ 4 * |V x|)
        (Filter.Eventually.of_forall fun ζ ↦
          ((hw_asm.mul (by fun_prop : Continuous fun x : ℝ ↦
            exp (I * ζ * (x : ℂ))).aestronglyMeasurable).sub
            (hw_asm.mul (by fun_prop : Continuous fun x : ℝ ↦
              exp (I * ζ₀ * (x : ℂ))).aestronglyMeasurable)).norm.pow 2)
        (Filter.Eventually.mono (isOpen_uhp'.mem_nhds hζ₀) fun ζ hζ ↦
          ae_pos_μH'.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_sub, norm_mul, mul_pow, hw_sq]
            have h1 : ‖exp (I * ζ * (x : ℂ))‖ ≤ 1 := by
              rw [norm_exp_I_ofReal]; exact Real.exp_le_one_iff.mpr (by nlinarith)
            have h2 : ‖exp (I * ζ₀ * (x : ℂ))‖ ≤ 1 := by
              rw [norm_exp_I_ofReal]; exact Real.exp_le_one_iff.mpr (by nlinarith)
            have h3 : ‖exp (I * ζ * (x : ℂ)) - exp (I * ζ₀ * (x : ℂ))‖ ≤ 2 := by
              linarith [norm_sub_le (exp (I * ζ * (x : ℂ))) (exp (I * ζ₀ * (x : ℂ)))]
            calc |V x| * ‖exp (I * ζ * (x : ℂ)) - exp (I * ζ₀ * (x : ℂ))‖ ^ 2
                ≤ |V x| * 2 ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) h3 2) (abs_nonneg _)
              _ = 4 * |V x| := by ring)
        ((isL1Potential_iff.mp hV).abs.const_mul 4)
        (ae_of_all _ fun x ↦ by
          have hc : ContinuousAt (fun ζ : ℂ ↦
              ‖w x * exp (I * ζ * (x : ℂ)) - w x * exp (I * ζ₀ * (x : ℂ))‖ ^ 2) ζ₀ := by fun_prop
          simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using hc.tendsto)
    simpa only [integral_zero] using hlim
  rw [← Real.sqrt_zero]
  refine ((Real.continuous_sqrt.tendsto 0).comp hsq).congr'
    (Filter.Eventually.mono (isOpen_uhp'.mem_nhds hζ₀) fun ζ hζ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← Real.sqrt_sq (norm_nonneg _), halfLineL2_norm_sq_eq_integral]
  congr 1; exact integral_congr_ae ((hconj_eq hζ).mono fun _ h ↦ by dsimp only; rw [h])

private lemma tendsto_uExpLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) :
    Tendsto (fun ζ ↦ uExpLp V ζ) (𝓝 ζ₀) (𝓝 (uExpLp V ζ₀)) :=
  tendsto_potMulExpLp hV hζ₀ (asm_u hV) (norm_potFactorU_sq V) fun hζ ↦ by
    filter_upwards [Lp.coeFn_sub (uExpLp V _) (uExpLp V ζ₀), uExpLp_ae_eq hV hζ,
      uExpLp_ae_eq hV hζ₀] with x hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]

private lemma tendsto_vExpStarLp {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) :
    Tendsto (fun ζ ↦ vExpStarLp V ζ) (𝓝 ζ₀) (𝓝 (vExpStarLp V ζ₀)) :=
  tendsto_potMulExpLp hV hζ₀ (asm_v hV) (norm_potFactorV_sq V) fun hζ ↦ by
    filter_upwards [Lp.coeFn_sub (vExpStarLp V _) (vExpStarLp V ζ₀), vExpStarLp_ae_eq hV hζ,
      vExpStarLp_ae_eq hV hζ₀] with x hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, ← map_sub, Complex.norm_conj]

private lemma tendsto_nuclearENorm_smul_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {α : Type*} {l : Filter α}
    {c : α → ℂ} {c₀ : ℂ} {u v : α → H} {u₀ v₀ : H}
    (hc : Tendsto c l (𝓝 c₀)) (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (c a • rankOne ℂ (u a) (v a) - c₀ • rankOne ℂ u₀ v₀).nuclearENorm.toReal)
      l (𝓝 0) := by
  have hlim : Tendsto (fun a ↦ ‖c a - c₀‖ * (‖u a‖ * ‖v a‖) +
      ‖c₀‖ * (‖u a - u₀‖ * ‖v a‖) + ‖c₀‖ * (‖u₀‖ * ‖v a - v₀‖)) l (𝓝 0) := by
    have h1 := ((hc.sub_const c₀).norm.mul (hu.norm.mul hv.norm))
    have h2 := ((hu.sub_const u₀).norm.mul hv.norm).const_mul ‖c₀‖
    have h3 := ((hv.sub_const v₀).norm.const_mul ‖u₀‖).const_mul ‖c₀‖
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using (h1.add h2).add h3
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun a ↦ ?_) hlim
  have hsp : c a • rankOne ℂ (u a) (v a) - c₀ • rankOne ℂ u₀ v₀ =
      (c a - c₀) • rankOne ℂ (u a) (v a) + c₀ • rankOne ℂ (u a - u₀) (v a) +
      c₀ • rankOne ℂ u₀ (v a - v₀) := by
    ext x
    simp only [sub_apply, add_apply, smul_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsp]
  have hle : ((c a - c₀) • rankOne ℂ (u a) (v a) + c₀ • rankOne ℂ (u a - u₀) (v a) +
      c₀ • rankOne ℂ u₀ (v a - v₀)).nuclearENorm ≤
      ENNReal.ofReal (‖c a - c₀‖ * (‖u a‖ * ‖v a‖) +
        ‖c₀‖ * (‖u a - u₀‖ * ‖v a‖) + ‖c₀‖ * (‖u₀‖ * ‖v a - v₀‖)) := by
    refine ((nuclearENorm_add_le _ _).trans (add_le_add (nuclearENorm_add_le _ _) le_rfl)).trans ?_
    simp only [nuclearENorm_smul, nuclearENorm_rankOne_eq, ← ofReal_norm]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul (norm_nonneg _)]; exact le_rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma tendsto_nuclearENorm_rankTwoOp {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin 2) (Fin 2) ℂ} {M₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {u₁ u₂ v₁ v₂ : α → HalfLineL2} {u₁₀ u₂₀ v₁₀ v₂₀ : HalfLineL2}
    (hM : ∀ i j, Tendsto (fun a ↦ M a i j) l (𝓝 (M₀ i j)))
    (hu₁ : Tendsto u₁ l (𝓝 u₁₀)) (hu₂ : Tendsto u₂ l (𝓝 u₂₀))
    (hv₁ : Tendsto v₁ l (𝓝 v₁₀)) (hv₂ : Tendsto v₂ l (𝓝 v₂₀)) :
    Tendsto (fun a ↦ (rankTwoOp (M a) (u₁ a) (u₂ a) (v₁ a) (v₂ a) -
      rankTwoOp M₀ u₁₀ u₂₀ v₁₀ v₂₀).nuclearENorm.toReal) l (𝓝 0) := by
  have hU1 : Tendsto (fun a ↦ edge0Lift (u₁ a)) l (𝓝 (edge0Lift u₁₀)) :=
    edge0Lift.continuous.continuousAt.tendsto.comp hu₁
  have hU2 : Tendsto (fun a ↦ edge1Lift (u₂ a)) l (𝓝 (edge1Lift u₂₀)) :=
    edge1Lift.continuous.continuousAt.tendsto.comp hu₂
  have hV1 : Tendsto (fun a ↦ edge0Lift (v₁ a)) l (𝓝 (edge0Lift v₁₀)) :=
    edge0Lift.continuous.continuousAt.tendsto.comp hv₁
  have hV2 : Tendsto (fun a ↦ edge1Lift (v₂ a)) l (𝓝 (edge1Lift v₂₀)) :=
    edge1Lift.continuous.continuousAt.tendsto.comp hv₂
  have h00 := tendsto_nuclearENorm_smul_rankOne (hM 0 0) hU1 hV1
  have h01 := tendsto_nuclearENorm_smul_rankOne (hM 0 1) hU1 hV2
  have h10 := tendsto_nuclearENorm_smul_rankOne (hM 1 0) hU2 hV1
  have h11 := tendsto_nuclearENorm_smul_rankOne (hM 1 1) hU2 hV2
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun a ↦ ?_)
    (by simpa only [add_zero] using ((h00.add h01).add h10).add h11)
  set R00 := M a 0 0 • rankOne ℂ (edge0Lift (u₁ a)) (edge0Lift (v₁ a)) -
    M₀ 0 0 • rankOne ℂ (edge0Lift u₁₀) (edge0Lift v₁₀)
  set R01 := M a 0 1 • rankOne ℂ (edge0Lift (u₁ a)) (edge1Lift (v₂ a)) -
    M₀ 0 1 • rankOne ℂ (edge0Lift u₁₀) (edge1Lift v₂₀)
  set R10 := M a 1 0 • rankOne ℂ (edge1Lift (u₂ a)) (edge0Lift (v₁ a)) -
    M₀ 1 0 • rankOne ℂ (edge1Lift u₂₀) (edge0Lift v₁₀)
  set R11 := M a 1 1 • rankOne ℂ (edge1Lift (u₂ a)) (edge1Lift (v₂ a)) -
    M₀ 1 1 • rankOne ℂ (edge1Lift u₂₀) (edge1Lift v₂₀)
  have hsp : rankTwoOp (M a) (u₁ a) (u₂ a) (v₁ a) (v₂ a) - rankTwoOp M₀ u₁₀ u₂₀ v₁₀ v₂₀ =
      ((R00 + R01) + R10) + R11 := by ext f; simp [rankTwoOp, R00, R01, R10, R11]; abel
  have hlt : ∀ {c₁ c₂ : ℂ} {x₁ y₁ x₂ y₂ : TwoEdgeL2},
      (c₁ • rankOne ℂ x₁ y₁ - c₂ • rankOne ℂ x₂ y₂).nuclearENorm < ∞ := fun {_ _ _ _ _ _} ↦
    nuc_sub_lt' (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _))
      (nuc_smul_lt' _ (nuclearENorm_rankOne_lt_top _ _))
  have hle : (((R00 + R01) + R10) + R11).nuclearENorm ≤
      ((R00.nuclearENorm + R01.nuclearENorm) + R10.nuclearENorm) + R11.nuclearENorm :=
    (nuclearENorm_add_le _ _).trans (add_le_add ((nuclearENorm_add_le _ _).trans
      (add_le_add (nuclearENorm_add_le _ _) le_rfl)) le_rfl)
  rw [hsp]
  refine (ENNReal.toReal_mono (by simp [hlt.ne, R00, R01, R10, R11]) hle).trans_eq ?_
  simp only [ENNReal.toReal_add hlt.ne hlt.ne,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hlt.ne, hlt.ne⟩) hlt.ne,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hlt.ne, hlt.ne⟩, hlt.ne⟩) hlt.ne, R00, R01, R10, R11]

private lemma tendsto_nuclearENorm_birmanSchwingerDirichlet_sub {V : ℝ → ℝ} (hV : IsL1Potential V)
    {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im) :
    Tendsto (fun ζ ↦ (birmanSchwingerDirichletOp V ζ -
      birmanSchwingerDirichletOp V ζ₀).nuclearENorm.toReal) (𝓝 ζ₀) (𝓝 0) := by
  have hsq_cont : Tendsto (fun z : ℂ ↦ z ^ 2 - ζ₀ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
    have h := ((continuous_pow 2).continuousAt (x := ζ₀)).tendsto.sub_const (ζ₀ ^ 2)
    rwa [sub_self] at h
  set C := 2 * (Real.sqrt ((∫ x in Ioi (0 : ℝ), |V x|) / ((ζ₀.im / 2) * (ζ₀.im / 2) ^ 2)) *
    (freeResMulRightOp V ζ₀).hilbertSchmidtNorm)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simpa only [norm_zero, zero_mul] using hsq_cont.norm.mul_const C)
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (show ζ₀.im / 2 < ζ₀.im by linarith)] with z hz
  have hzim : 0 < z.im := by linarith
  rw [birmanSchwingerDirichletOp_sub_eq_comp hV hzim hζ₀, nuclearENorm_smul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), freeResMulLeftOp_def,
    freeResMulRightOp_def]
  refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (nuclearENorm_hs_comp_le _ _)).trans ?_) (norm_nonneg _)
  rw [ENNReal.toReal_ofReal (by positivity), ← hilbertSchmidtNorm_hsIntegralCLM,
    ← hilbertSchmidtNorm_hsIntegralCLM, ← freeResMulLeftOp_def, ← freeResMulRightOp_def]
  have hzn : ζ₀.im / 2 ≤ ‖z‖ := hz.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have hLle := (hilbertSchmidtNorm_freeResMulLeftOp_le hV hzim).trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      (mul_le_mul hz.le (pow_le_pow_left₀ (by positivity) hzn 2) (by positivity) hzim.le)))
  have hRnn := (freeResMulRightOp V ζ₀).hilbertSchmidtNorm_nonneg
  dsimp only [C]; gcongr

private lemma continuousAt_freeKreinCoeff (ϕ a b c d : ℝ) {ζ₀ : ℂ}
    (hD₀ : freeDenom a b c d ζ₀ ≠ 0) (j l : Fin 2) :
    ContinuousAt (fun ζ : ℂ ↦ kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ) j l) ζ₀ := by
  have hL (ζ : ℂ) : charFuncL a b c d 1 (I * ζ) 1 (I * ζ) = freeDenom a b c d ζ := by
    simpa only [freeJost_zero, freeJostDeriv_zero] using freeCharFuncL_eq a b c d ζ
  have hD_cont : Continuous (freeDenom a b c d) := by
    rw [show freeDenom a b c d = fun z ↦ ((a : ℂ) - d) * I * z - ((b : ℂ) * z ^ 2 + c) from
      funext (freeDenom_def a b c d)]; fun_prop
  fin_cases j <;> fin_cases l
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (fun ζ : ℂ ↦ kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ) 0 0) =
        fun ζ ↦ -(((a : ℂ) + (b : ℂ) * (I * ζ)) / freeDenom a b c d ζ) from
        funext fun ζ ↦ by simp [kreinCoeffMatrix_zero_zero, hL]]
    exact ((continuousAt_const.add (continuousAt_const.mul
      (continuousAt_const.mul continuousAt_id))).div hD_cont.continuousAt hD₀).neg
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      show (fun ζ : ℂ ↦ kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ) 0 1) =
        fun ζ ↦ (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) / freeDenom a b c d ζ from
        funext fun ζ ↦ by simp [kreinCoeffMatrix_zero_one, hL]]
    exact continuousAt_const.div hD_cont.continuousAt hD₀
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (fun ζ : ℂ ↦ kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ) 1 0) =
        fun ζ ↦ -(exp (-I * (ϕ : ℂ)) / freeDenom a b c d ζ) from
        funext fun ζ ↦ by simp [kreinCoeffMatrix_one_zero, hL]]
    exact (continuousAt_const.div hD_cont.continuousAt hD₀).neg
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      show (fun ζ : ℂ ↦ kreinCoeffMatrix ϕ a b c d 1 (I * ζ) 1 (I * ζ) 1 1) =
        fun ζ ↦ -(((b : ℂ) * (I * ζ) - d) / freeDenom a b c d ζ) from
        funext fun ζ ↦ by simp [kreinCoeffMatrix_one_one, hL]]
    exact (((continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).sub
      continuousAt_const).div hD_cont.continuousAt hD₀).neg

private lemma tendsto_nuclearENorm_birmanSchwingerOpA_sub (ϕ a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.im)
    (hD₀ : freeDenom a b c d ζ₀ ≠ 0) :
    Tendsto (fun ζ ↦ (birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ -
      birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ₀).nuclearENorm.toReal) (𝓝 ζ₀) (𝓝 0) := by
  have hD1 := tendsto_nuclearENorm_birmanSchwingerDirichlet_sub hV₁ hζ₀
  have hD2 := tendsto_nuclearENorm_birmanSchwingerDirichlet_sub hV₂ hζ₀
  have hK := tendsto_nuclearENorm_rankTwoOp (fun i j ↦
      (continuousAt_freeKreinCoeff ϕ a b c d hD₀ i j).tendsto)
    (tendsto_uExpLp hV₁ hζ₀) (tendsto_uExpLp hV₂ hζ₀)
    (tendsto_vExpStarLp hV₁ hζ₀) (tendsto_vExpStarLp hV₂ hζ₀)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simpa only [add_zero] using (hD1.add hD2).add hK)
  filter_upwards [isOpen_uhp'.mem_nhds hζ₀] with ζ hζ
  set T₁ := birmanSchwingerDirichletOp V₁ ζ - birmanSchwingerDirichletOp V₁ ζ₀
  set T₂ := birmanSchwingerDirichletOp V₂ ζ - birmanSchwingerDirichletOp V₂ ζ₀
  set RK := birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ - birmanSchwingerKreinOp ϕ a b c d V₁ V₂ ζ₀
  have hsp : birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ - birmanSchwingerOpA ϕ a b c d V₁ V₂ ζ₀ =
      blockDiagOp T₁ T₂ + RK := by
    ext f; simp only [birmanSchwingerOpA_def, birmanSchwingerDirichletTwoEdgeOp_def,
      blockDiagOp_def, sub_apply, add_apply, comp_apply, map_sub, T₁, T₂, RK]; abel
  have hT1 : T₁.nuclearENorm < ∞ := nuc_sub_lt'
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₁ hζ).trans_lt ENNReal.ofReal_lt_top)
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₁ hζ₀).trans_lt ENNReal.ofReal_lt_top)
  have hT2 : T₂.nuclearENorm < ∞ := nuc_sub_lt'
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₂ hζ).trans_lt ENNReal.ofReal_lt_top)
    ((nuclearENorm_birmanSchwingerDirichletOp_le hV₂ hζ₀).trans_lt ENNReal.ofReal_lt_top)
  have hRK : RK.nuclearENorm < ∞ := nuc_sub_lt'
    (nuclearENorm_rankTwoOp_lt_top _ _ _ _ _) (nuclearENorm_rankTwoOp_lt_top _ _ _ _ _)
  have htot : (blockDiagOp T₁ T₂ + RK).nuclearENorm ≤
      T₁.nuclearENorm + T₂.nuclearENorm + RK.nuclearENorm :=
    (nuclearENorm_add_le _ _).trans (add_le_add (nuclearENorm_blockDiagOp_le T₁ T₂) le_rfl)
  rw [hsp]
  exact (ENNReal.toReal_mono (by simp [hT1.ne, hT2.ne, hRK.ne]) htot).trans_eq (by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hT1.ne, hT2.ne⟩) hRK.ne,
      ENNReal.toReal_add hT1.ne hT2.ne]; rfl)

private lemma convex_uhp' : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy a b ha hb hab ↦ by
  change 0 < (a • x + b • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have hxc : 0 < x.im := hx; have hyc : 0 < y.im := hy
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma eventually_jost_ne_zero_nhdsWithin {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ₀ : ℂ}
    (hζ₀ : 0 < ζ₀.im) : ∀ᶠ ζ in 𝓝[≠] ζ₀, halfLineJost V ζ 0 ≠ 0 := by
  have han : AnalyticOnNhd ℂ (fun z ↦ halfLineJost V z 0) {z : ℂ | 0 < z.im} :=
    (differentiableOn_halfLineJost hV le_rfl).analyticOnNhd isOpen_uhp'
  refine ((han ζ₀ hζ₀).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hzero ↦ ?_
  set M : ℝ := max 1 (2 * tailL1 V 0 * Real.exp (tailL1 V 0) + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set z₁ : ℂ := I * (M : ℂ)
  have hz₁ : 0 < z₁.im := by change 0 < (I * (M : ℂ)).im; simp [hM]
  have hnz : ‖z₁‖ = M := by simp [z₁, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hge := halfLineJost_zero_ge_half_of_im_large hV hz₁ (hnz.symm ▸ le_max_left _ _)
    (by rw [hnz]; linarith [le_max_right (1 : ℝ) (2 * tailL1 V 0 * Real.exp (tailL1 V 0) + 1)])
  have heq0 : halfLineJost V z₁ 0 = 0 :=
    han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      convex_uhp'.isPreconnected hζ₀ hzero hz₁
  rw [heq0, norm_zero] at hge; linarith

/-- **Theorem 1.1 Part 2 (`\eqref{PDEx}`, cleared-denominator form):**
for all `L^1` potentials `V₁, V₂`, point-interaction parameters with `a d - b c = -1`, and all
`\zeta` with `\mathrm{Im}\,\zeta > 0` and `\zeta^2 \in \rho(H_0^{\mathcal{A}})` (including
Dirichlet eigenvalues where `w_1(\zeta) = 0` or `w_2(\zeta) = 0`), the genuine Fredholm
perturbation determinant `D(\zeta^2) = \det(I + u R_0^{\mathcal{A}}(\zeta^2) v)` equals
`N(\zeta) / ((a - d) i \zeta - (b \zeta^2 + c))`. -/
theorem perturbationDet_formula {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ =
      charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / freeDenom a b c d ζ := by
  have hD₀ : freeDenom a b c d ζ ≠ 0 := freeDenom_ne_zero_of_mem_resolventSet hdet hζ hres0
  have hD_cont : Continuous (freeDenom a b c d) := by
    rw [show freeDenom a b c d = fun z ↦ ((a : ℂ) - d) * I * z - ((b : ℂ) * z ^ 2 + c) from
      funext (freeDenom_def a b c d)]; fun_prop
  have hlhs_cont : ContinuousAt (perturbationDetOpA ϕ a b c d V₁ V₂) ζ :=
    tendsto_opFredholmDet_of_tendsto_nuclearENorm
      (nuclearENorm_birmanSchwingerOpA_lt_top ϕ a b c d hV₁ hV₂ hζ)
      (Filter.Eventually.mono (isOpen_uhp'.mem_nhds hζ) fun z hz ↦
        nuclearENorm_birmanSchwingerOpA_lt_top ϕ a b c d hV₁ hV₂ hz)
      (tendsto_nuclearENorm_birmanSchwingerOpA_sub ϕ a b c d hV₁ hV₂ hζ hD₀)
  have hrhs_cont : ContinuousAt (fun z ↦
      charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / freeDenom a b c d z) ζ := by
    have hw1 := ((differentiableOn_halfLineJost hV₁ le_rfl).differentiableAt
      (isOpen_uhp'.mem_nhds hζ)).continuousAt
    have hw1' := ((differentiableOn_halfLineJostDeriv hV₁ le_rfl).differentiableAt
      (isOpen_uhp'.mem_nhds hζ)).continuousAt
    have hw2 := ((differentiableOn_halfLineJost hV₂ le_rfl).differentiableAt
      (isOpen_uhp'.mem_nhds hζ)).continuousAt
    have hw2' := ((differentiableOn_halfLineJostDeriv hV₂ le_rfl).differentiableAt
      (isOpen_uhp'.mem_nhds hζ)).continuousAt
    have hN_cont : ContinuousAt (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0)
        (halfLineJostDeriv V₁ z 0) (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0)) ζ := by
      simp_rw [charNumN_def]
      exact ((((continuousAt_const.mul hw1').mul hw2).sub
        ((continuousAt_const.mul hw1).mul hw2')).add
        ((continuousAt_const.mul hw1').mul hw2')).sub
        ((continuousAt_const.mul hw1).mul hw2)
    exact hN_cont.div hD_cont.continuousAt hD₀
  have hev : (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
      (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / freeDenom a b c d z) =ᶠ[𝓝[≠] ζ]
      perturbationDetOpA ϕ a b c d V₁ V₂ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_uhp'.mem_nhds hζ),
      nhdsWithin_le_nhds (hD_cont.continuousAt.eventually_ne hD₀),
      eventually_jost_ne_zero_nhdsWithin hV₁ hζ,
      eventually_jost_ne_zero_nhdsWithin hV₂ hζ] with z hz hDz hw1 hw2
    exact (perturbationDet_formula_of_jost_ne_zero_aux hV₁ hV₂ hz hDz hw1 hw2).symm
  exact tendsto_nhds_unique (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

/-- **Theorem 1.1 Part 2 (`\eqref{PDEx}`, literal `L(\zeta) w_1(\zeta) w_2(\zeta)` form):**
when `w_1(\zeta) \neq 0` and `w_2(\zeta) \neq 0`, `perturbationDetOpA` coincides with the explicit
expression `perturbationDet`. -/
theorem perturbationDet_formula_of_jost_ne_zero {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ =
      perturbationDet a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ζ := by
  rw [perturbationDet_formula hdet hV₁ hV₂ hζ hres0, perturbationDet_eq_charNumN_div hw₁ hw₂]

/-- For Faddeev potentials, the genuine Fredholm perturbation determinant `perturbationDetOpA`
equals `faddeevPerturbationDet` on the open upper half-plane. -/
theorem perturbationDetOpA_eq_faddeevPerturbationDet {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ = faddeevPerturbationDet a b c d V₁ V₂ ζ := by
  have hζ0 : ζ ≠ 0 := zeta_ne_zero'' hζ
  rw [perturbationDet_formula hdet hV₁.isL1Potential hV₂.isL1Potential hζ hres0,
    faddeevPerturbationDet_def, halfLineJost_eq_faddeevJost V₁ hζ0,
    halfLineJostDeriv_eq_faddeevJostDeriv V₁ hζ0, halfLineJost_eq_faddeevJost V₂ hζ0,
    halfLineJostDeriv_eq_faddeevJostDeriv V₂ hζ0]

/-- **Bound-state zero criterion:** for `\zeta` in the open upper half-plane with
`\zeta^2 \in \rho(H_0^{\mathcal{A}})`, `D(\zeta^2) = 0` if and only if `\zeta^2` is an eigenvalue
of the unbounded Schrödinger operator `H_V^{\mathcal{A}}`. -/
theorem perturbationDetOpA_eq_zero_iff_eigenvalue {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    perturbationDetOpA ϕ a b c d V₁ V₂ ζ = 0 ↔
      ∃ u : TwoEdgeL2, u ≠ 0 ∧ (u, ζ ^ 2 • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := by
  have hD₀ : freeDenom a b c d ζ ≠ 0 := freeDenom_ne_zero_of_mem_resolventSet hdet hζ hres0
  rw [perturbationDet_formula hdet hV₁ hV₂ hζ hres0, div_eq_zero_iff,
    or_iff_left hD₀, isEigenvalue_schrodingerOpA_iff hV₁ hV₂ hdet hζ]

/-- **Free-potential normalization:** `perturbationDetOpA ϕ a b c d 0 0 ζ = 1`. -/
theorem perturbationDetOpA_free_eq_one {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    perturbationDetOpA ϕ a b c d 0 0 ζ = 1 := by
  have hD₀ : freeDenom a b c d ζ ≠ 0 := freeDenom_ne_zero_of_mem_resolventSet hdet hζ hres0
  rw [perturbationDet_formula hdet isL1Potential_zero' isL1Potential_zero' hζ hres0,
    charNumN_free_eq_freeDenom, div_self hD₀]

end Papers.arxiv_2301_11388
