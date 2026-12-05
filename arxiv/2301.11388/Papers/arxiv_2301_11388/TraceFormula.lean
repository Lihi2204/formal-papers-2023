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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2301_11388.TraceAndDeterminant

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2301_11388.ResolventSplitting
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Operator Resolvent Trace Formula (Theorem 1.1 Part 1)

This module proves Theorem 1.1 Part 1 (`\label{t1}`, `\eqref{traceformula}`) of
`arXiv:2301.11388v2` (`main.tex`) directly on the genuine unbounded
`LinearPMap` Schrödinger operators `schrodingerOpA` and `freeSchrodingerOpA`, their resolvents
`resolventA` and `freeResolventA`, the Hilbert-space trace `opTrace`, and the Fredholm perturbation
determinant `perturbationDetOpA`, under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_11388.nuclearENorm_resolventA_sub_freeResolventA_lt_top`: the resolvent
  difference `R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)` is trace-class everywhere in
  `\rho(H_V^{\mathcal{A}}) \cap \rho(H_0^{\mathcal{A}})` on the open upper half-plane (including
  Dirichlet eigenvalues where `w_1(\zeta) = 0` or `w_2(\zeta) = 0`).
* `Papers.arxiv_2301_11388.trace_resolvent_diff_formula`: Theorem 1.1 Part 1
  (`\eqref{traceformula}`) in cleared-denominator logarithmic-derivative form without Jost
  nonvanishing restrictions.
* `Papers.arxiv_2301_11388.trace_resolvent_diff_formula_of_jost_ne_zero`: literal
  `w_1(\zeta) w_2(\zeta) L(\zeta) / ((a - d)\zeta + (b\zeta^2 + c)i)` form when
  `w_1(\zeta) \neq 0` and `w_2(\zeta) \neq 0`.
* `Papers.arxiv_2301_11388.trace_resolvent_diff_eq_logDeriv_perturbationDetOpA`: operator-level
  identity `\mathrm{Tr}(R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)) =
  -(2\zeta)^{-1} D'(\zeta) / D(\zeta)` linking the resolvent trace to `perturbationDetOpA`.
* `Papers.arxiv_2301_11388.trace_resolvent_diff_log_formula`: principal complex logarithm form
  when the ratio lies in `Complex.slitPlane`.
* `Papers.arxiv_2301_11388.delta_interaction_trace_resolvent_diff`,
  `Papers.arxiv_2301_11388.deltaPrime_interaction_trace_resolvent_diff`: operator-level trace
  formula specializations for Examples 4.1 (`\delta`) and 4.2 (`\delta'`).
* `Papers.arxiv_2301_11388.exists_nondegenerate_thm11`: joint non-vacuity witness for Theorem 1.1
  on explicit nonzero `L^1` potentials.
-/

public section

open Complex Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2301_11388

/-! ### Private Helpers: Rank-Two Krein Representation and Nuclear-Norm Continuity -/

private lemma isL1Potential_zero_tf : IsL1Potential (0 : ℝ → ℝ) :=
  isL1Potential_iff.mpr integrableOn_zero

private lemma isOpen_uhp_tf : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma zeta_ne_zero_tf {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 := by
  rintro rfl; simp at hζ

private lemma convex_uhp_tf : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy a b ha hb hab ↦ by
  change 0 < (a • x + b • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have hxc : 0 < x.im := hx; have hyc : 0 < y.im := hy
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma charNumN_free_eq_freeDenom_tf (a b c d : ℝ) (ζ : ℂ) :
    charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) = freeDenom a b c d ζ := by
  rw [halfLineJost_zero_pot, halfLineJostDeriv_zero_pot, freeJost_zero, freeJostDeriv_zero,
    charNumN_def, freeDenom_def]
  linear_combination (b : ℂ) * ζ ^ 2 * I_sq

private lemma traceDenom_ne_zero_of_res0 {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    traceDenom a b c d ζ ≠ 0 := by
  rw [freeSchrodingerOpA_def,
    mem_resolventSet_schrodingerOpA_iff isL1Potential_zero_tf isL1Potential_zero_tf hdet hζ,
    charNumN_free_eq_freeDenom_tf, freeDenom_eq_I_mul_traceDenom] at hres0
  exact right_ne_zero_of_mul hres0

private lemma nuc_add_lt_tf {A B : TwoEdgeL2 →L[ℂ] TwoEdgeL2}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)

private lemma nuc_sub_lt_tf {A B : TwoEdgeL2 →L[ℂ] TwoEdgeL2}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]; exact nuc_add_lt_tf hA (by rwa [nuclearENorm_neg])

private lemma nuc_smul_lt_tf (c : ℂ) {A : TwoEdgeL2 →L[ℂ] TwoEdgeL2}
    (hA : A.nuclearENorm < ∞) : (c • A).nuclearENorm < ∞ := by
  rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA

private lemma memLp_jost_conj_tf {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    MemLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x)) 2 halfLineMeasure :=
  (memLp_halfLineJost hV hζ).mono (Complex.continuous_conj.comp_aestronglyMeasurable
    (memLp_halfLineJost hV hζ).aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp)

private noncomputable def jostVecLp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    HalfLineL2 :=
  (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ)

private noncomputable def jostConjVecLp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : HalfLineL2 :=
  (memLp_jost_conj_tf hV hζ).toLp (fun x ↦ starRingEnd ℂ (halfLineJost V ζ x))

private lemma inner_jostConjVecLp_eq {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im)
    (f : HalfLineL2) :
    ⟪jostConjVecLp hV hζ, f⟫_ℂ = ∫ y in Ioi (0 : ℝ), halfLineJost V ζ y * (f : ℝ → ℂ) y := by
  rw [jostConjVecLp, MeasureTheory.L2.inner_def]
  set g : ℝ → ℂ := (f : ℝ → ℂ)
  refine (integral_congr_ae ((memLp_jost_conj_tf hV hζ).coeFn_toLp.mono fun y hy ↦ by
    dsimp only; rw [hy]
    simp only [RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]) :
    ∫ y, ⟪_, g y⟫_ℂ ∂halfLineMeasure = ∫ y, halfLineJost V ζ y * g y ∂halfLineMeasure).trans
    (by rw [halfLineMeasure_def])

private lemma inner_jostConjVecLp_jostVecLp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) :
    ⟪jostConjVecLp hV hζ, jostVecLp hV hζ⟫_ℂ =
      ∫ y in Ioi (0 : ℝ), halfLineJost V ζ y ^ 2 := by
  rw [inner_jostConjVecLp_eq hV hζ, jostVecLp]
  refine integral_congr_ae ?_
  rw [← halfLineMeasure_def]
  exact (memLp_halfLineJost hV hζ).coeFn_toLp.mono fun y hy ↦ by simp only [hy, sq]

private noncomputable def kreinRankTwoExplicit (M : Matrix (Fin 2) (Fin 2) ℂ)
    {V₁ V₂ : ℝ → ℝ} {ζ : ℂ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  M 0 0 • rankOne ℂ (edge0Lift (jostVecLp hV₁ hζ)) (edge0Lift (jostConjVecLp hV₁ hζ)) +
  M 0 1 • rankOne ℂ (edge0Lift (jostVecLp hV₁ hζ)) (edge1Lift (jostConjVecLp hV₂ hζ)) +
  M 1 0 • rankOne ℂ (edge1Lift (jostVecLp hV₂ hζ)) (edge0Lift (jostConjVecLp hV₁ hζ)) +
  M 1 1 • rankOne ℂ (edge1Lift (jostVecLp hV₂ hζ)) (edge1Lift (jostConjVecLp hV₂ hζ))

private lemma nuclearENorm_kreinRankTwoExplicit_lt_top (M : Matrix (Fin 2) (Fin 2) ℂ)
    {V₁ V₂ : ℝ → ℝ} {ζ : ℂ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im) :
    (kreinRankTwoExplicit M hV₁ hV₂ hζ).nuclearENorm < ∞ :=
  nuc_add_lt_tf (nuc_add_lt_tf (nuc_add_lt_tf
    (nuc_smul_lt_tf _ (nuclearENorm_rankOne_lt_top _ _))
    (nuc_smul_lt_tf _ (nuclearENorm_rankOne_lt_top _ _)))
    (nuc_smul_lt_tf _ (nuclearENorm_rankOne_lt_top _ _)))
    (nuc_smul_lt_tf _ (nuclearENorm_rankOne_lt_top _ _))

private lemma opTrace_kreinRankTwoExplicit (M : Matrix (Fin 2) (Fin 2) ℂ)
    {V₁ V₂ : ℝ → ℝ} {ζ : ℂ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im) :
    opTrace (kreinRankTwoExplicit M hV₁ hV₂ hζ) =
      M 0 0 * (∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y ^ 2) +
      M 1 1 * (∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y ^ 2) := by
  have hlt (c : ℂ) (x y : TwoEdgeL2) : (c • rankOne ℂ x y).nuclearENorm < ∞ :=
    nuc_smul_lt_tf c (nuclearENorm_rankOne_lt_top x y)
  rw [kreinRankTwoExplicit,
    opTrace_add (nuc_add_lt_tf (nuc_add_lt_tf (hlt ..) (hlt ..)) (hlt ..)) (hlt ..),
    opTrace_add (nuc_add_lt_tf (hlt ..) (hlt ..)) (hlt ..), opTrace_add (hlt ..) (hlt ..),
    opTrace_smul, opTrace_smul, opTrace_smul, opTrace_smul,
    opTrace_rankOne, opTrace_rankOne, opTrace_rankOne, opTrace_rankOne]
  simp [WithLp.prod_inner_apply, inner_jostConjVecLp_jostVecLp]

private lemma resolventA_eq_blockDiag_add_explicit {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0)
    (hres : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet) :
    resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) =
      blockDiagOp (dirichletResOp V₁ ζ) (dirichletResOp V₂ ζ) +
        kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
          (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
          (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) hV₁ hV₂ hζ := by
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  set M := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
  set S := blockDiagOp (dirichletResOp V₁ ζ) (dirichletResOp V₂ ζ) +
    kreinRankTwoExplicit M hV₁ hV₂ hζ
  have hN : charNumN a b c d w₁ w₁' w₂ w₂' ≠ 0 :=
    (mem_resolventSet_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp hres
  have hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0 := fun h0 ↦ hN (by
    rw [← charFuncL_mul_eq_charNumN hw₁ hw₂, h0, zero_mul, zero_mul])
  have hmem : ∀ f : TwoEdgeL2, (S f, ζ ^ 2 • S f + f) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := by
    intro f; rw [mem_schrodingerOpA_graph_iff hV₁ hV₂]
    set f₁ := (WithLp.ofLp f).1; set f₂ := (WithLp.ofLp f).2
    set I₁ := ∫ y in Ioi (0 : ℝ), halfLineJost V₁ ζ y * (f₁ : ℝ → ℂ) y
    set I₂ := ∫ y in Ioi (0 : ℝ), halfLineJost V₂ ζ y * (f₂ : ℝ → ℂ) y
    set k₁ : ℂ := M 0 0 * I₁ + M 0 1 * I₂; set k₂ : ℂ := M 1 0 * I₁ + M 1 1 * I₂
    have hSf1 : (WithLp.ofLp (S f)).1 = dirichletResOp V₁ ζ f₁ + k₁ • jostVecLp hV₁ hζ := by
      simp only [S, kreinRankTwoExplicit, add_apply, smul_apply, blockDiagOp_apply,
        rankOne_apply, edge0Lift_apply, edge1Lift_apply, WithLp.prod_inner_apply,
        inner_zero_left, add_zero, zero_add, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.fst_add, Prod.smul_fst, smul_zero,
        inner_jostConjVecLp_eq hV₁ hζ, inner_jostConjVecLp_eq hV₂ hζ, smul_smul,
        k₁, f₁, f₂, I₁, I₂]
      rw [add_smul]
    have hSf2 : (WithLp.ofLp (S f)).2 = dirichletResOp V₂ ζ f₂ + k₂ • jostVecLp hV₂ hζ := by
      simp only [S, kreinRankTwoExplicit, add_apply, smul_apply, blockDiagOp_apply,
        rankOne_apply, edge0Lift_apply, edge1Lift_apply, WithLp.prod_inner_apply,
        inner_zero_left, add_zero, zero_add, WithLp.ofLp_add, WithLp.ofLp_smul,
        Prod.snd_add, Prod.smul_snd, smul_zero,
        inner_jostConjVecLp_eq hV₁ hζ, inner_jostConjVecLp_eq hV₂ hζ, smul_smul,
        k₂, f₁, f₂, I₁, I₂]
      rw [add_smul]
    have hdAdd : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V) (hw : halfLineJost V ζ 0 ≠ 0)
        (g : HalfLineL2) (k : ℂ), HalfLineDomProp V (dirichletResOp V ζ g + k • jostVecLp hV hζ)
          (ζ ^ 2 • (dirichletResOp V ζ g + k • jostVecLp hV hζ) + g)
          (dirichletIntegral (halfLineJost V ζ) (halfLineReg V ζ) (halfLineJost V ζ 0) (g : ℝ → ℂ) +
            k • halfLineJost V ζ)
          (dirichletIntegralDeriv (halfLineJost V ζ) (halfLineJostDeriv V ζ) (halfLineReg V ζ)
            (halfLineRegDeriv V ζ) (halfLineJost V ζ 0) (g : ℝ → ℂ) +
            k • halfLineJostDeriv V ζ) :=
      fun hV hw g k ↦ by
        simpa only [jostVecLp, smul_add, smul_comm (ζ ^ 2) k, add_right_comm] using
          (dirichletResOp_maps_to_dom hV hζ hw g).1.add ((halfLineJost_domProp hV hζ).smul k)
            (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
              (halfLineDomProp_iff.mp (dirichletResOp_maps_to_dom hV hζ hw g).1).1 ha hb)
            (fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV
              ((continuousOn_halfLineJost hV hζ).const_smul k) ha hb)
    exact ⟨_, _, _, _,
      by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, hSf1, f₁] using
        hdAdd hV₁ hw₁ f₁ k₁,
      by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, hSf2, f₂] using
        hdAdd hV₂ hw₂ f₂ k₂,
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kreinIntegral_def,
        kreinIntegralDeriv_def, dirichletIntegral_def, dirichletIntegralDeriv_def,
        intervalIntegral.integral_same, mul_zero, zero_add, ite_true, ite_false,
        show ((1 : Fin 2) = 0) ↔ False by decide, halfLineReg_zero, halfLineRegDeriv_zero,
        one_mul, mul_comm (halfLineJost _ _ 0), mul_comm (halfLineJostDeriv _ _ 0),
        M, k₁, k₂, I₁, I₂, w₁, w₁', w₂, w₂'] using
        kreinIntegral_satisfies_pointInteractionBC (ϕ := ϕ) (a := a) (b := b) (c := c) (d := d)
          (halfLineReg_zero V₁ ζ) (halfLineRegDeriv_zero V₁ ζ) rfl rfl (halfLineReg_zero V₂ ζ)
          (halfLineRegDeriv_zero V₂ ζ) rfl rfl hw₁ hw₂ hL (f₁ : ℝ → ℂ) (f₂ : ℝ → ℂ)⟩
  have hresS : LinearPMap.IsResolventAt (schrodingerOpA ϕ a b c d V₁ V₂) (ζ ^ 2) (-S) := by
    have hmem' : ∀ y : TwoEdgeL2,
        ((-S) y, ζ ^ 2 • (-S) y - y) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := fun y ↦ by
      simpa only [neg_apply, map_neg, smul_neg, sub_eq_add_neg] using hmem (-y)
    refine LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨hmem', fun p hp ↦ ?_⟩
    by_contra hne
    exact hN ((isEigenvalue_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp
      ⟨(-S) (ζ ^ 2 • p.1 - p.2) - p.1, sub_ne_zero.mpr hne, by
        convert (schrodingerOpA ϕ a b c d V₁ V₂).graph.sub_mem (hmem' (ζ ^ 2 • p.1 - p.2)) hp
          using 1
        ext1; · rfl
        · simp only [Prod.snd_sub, smul_sub]; abel⟩)
  rw [resolventA_def, LinearPMap.resolvent_eq_of_isResolventAt hresS, neg_neg]

private lemma resolventA_sub_resolventA {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {z z₀ : ℂ}
    (hz : z ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hz₀ : z₀ ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet) :
    resolventA ϕ a b c d V₁ V₂ z - resolventA ϕ a b c d V₁ V₂ z₀ =
      (z - z₀) • (resolventA ϕ a b c d V₁ V₂ z ∘L resolventA ϕ a b c d V₁ V₂ z₀) := by
  have hid := LinearPMap.resolvent_sub_resolvent hz hz₀
  rw [resolventA_def, resolventA_def]
  ext f
  have h := congrArg (fun T : TwoEdgeL2 →L[ℂ] TwoEdgeL2 ↦ -(T f)) hid
  simp only [sub_apply, neg_apply, smul_apply, comp_apply, map_neg, neg_sub, neg_neg,
    ← neg_smul] at h ⊢
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact h

private lemma resolventA_comm {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {z z₀ : ℂ}
    (hz : z ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hz₀ : z₀ ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet) :
    resolventA ϕ a b c d V₁ V₂ z ∘L resolventA ϕ a b c d V₁ V₂ z₀ =
      resolventA ϕ a b c d V₁ V₂ z₀ ∘L resolventA ϕ a b c d V₁ V₂ z := by
  rw [resolventA_def, resolventA_def]
  ext f
  simpa only [comp_apply, neg_apply, map_neg, neg_neg] using
    congrArg (fun T : TwoEdgeL2 →L[ℂ] TwoEdgeL2 ↦ T f) (LinearPMap.resolvent_comm hz hz₀)

private lemma resolventA_sub_freeResolventA_transport {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {z z₀ : ℂ}
    (hzV : z ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hz₀V : z₀ ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hz0 : z ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hz₀0 : z₀ ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    resolventA ϕ a b c d V₁ V₂ z - freeResolventA ϕ a b c d z =
      (1 + (z - z₀) • resolventA ϕ a b c d V₁ V₂ z) ∘L
        (resolventA ϕ a b c d V₁ V₂ z₀ - freeResolventA ϕ a b c d z₀) ∘L
        (1 + (z - z₀) • freeResolventA ϕ a b c d z) := by
  rw [freeSchrodingerOpA_def] at hz0 hz₀0
  set R := resolventA ϕ a b c d V₁ V₂
  set R0 := freeResolventA ϕ a b c d
  have h1 : (1 + (z - z₀) • R z) ∘L R z₀ = R z := by
    have hsub := resolventA_sub_resolventA hzV hz₀V
    ext f
    have hf := congrArg (fun T : TwoEdgeL2 →L[ℂ] TwoEdgeL2 ↦ T f) hsub
    simp only [sub_apply, add_apply, smul_apply, comp_apply, one_apply_eq_self, R] at hf ⊢
    rw [← hf]; abel
  have h2 : R0 z₀ ∘L (1 + (z - z₀) • R0 z) = R0 z := by
    have hsub := resolventA_sub_resolventA (V₁ := 0) (V₂ := 0) hz0 hz₀0
    have hcomm := resolventA_comm (V₁ := 0) (V₂ := 0) hz0 hz₀0
    ext f
    have hf := congrArg (fun T : TwoEdgeL2 →L[ℂ] TwoEdgeL2 ↦ T f) hsub
    have hc := congrArg (fun T : TwoEdgeL2 →L[ℂ] TwoEdgeL2 ↦ T f) hcomm
    simp only [R0, freeResolventA_def, sub_apply, add_apply, smul_apply, comp_apply,
      one_apply_eq_self, map_add, map_smul] at hf hc ⊢
    rw [← hc, ← hf]; abel
  have hsplit : (1 + (z - z₀) • R z) ∘L (R z₀ - R0 z₀) ∘L (1 + (z - z₀) • R0 z) =
      ((1 + (z - z₀) • R z) ∘L R z₀) ∘L (1 + (z - z₀) • R0 z) -
        (1 + (z - z₀) • R z) ∘L (R0 z₀ ∘L (1 + (z - z₀) • R0 z)) := by
    ext f; simp only [sub_apply, comp_apply, map_sub]
  rw [hsplit, h1, h2]
  ext f
  simp only [sub_apply, add_apply, smul_apply, comp_apply, one_apply_eq_self, map_add, map_smul]
  abel

private lemma eventually_jost_ne_zero_tf {V : ℝ → ℝ} (hV : IsL1Potential V) {ζ₀ : ℂ}
    (hζ₀ : 0 < ζ₀.im) : ∀ᶠ ζ in 𝓝[≠] ζ₀, halfLineJost V ζ 0 ≠ 0 := by
  have han : AnalyticOnNhd ℂ (fun z ↦ halfLineJost V z 0) {z : ℂ | 0 < z.im} :=
    (differentiableOn_halfLineJost hV le_rfl).analyticOnNhd isOpen_uhp_tf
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
      convex_uhp_tf.isPreconnected hζ₀ hzero hz₁
  rw [heq0, norm_zero] at hge; linarith

private lemma differentiableOn_charNumN (a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    DifferentiableOn ℂ (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
      (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0)) {z : ℂ | 0 < z.im} := by
  simp_rw [charNumN_def]
  have hw1 := differentiableOn_halfLineJost hV₁ le_rfl
  have hw1' := differentiableOn_halfLineJostDeriv hV₁ le_rfl
  have hw2 := differentiableOn_halfLineJost hV₂ le_rfl
  have hw2' := differentiableOn_halfLineJostDeriv hV₂ le_rfl
  exact ((((differentiableOn_const _).mul hw1').mul hw2).sub
    (((differentiableOn_const _).mul hw1).mul hw2')).add
    (((differentiableOn_const _).mul hw1').mul hw2') |>.sub
    (((differentiableOn_const _).mul hw1).mul hw2)

private lemma hasDerivAt_charNumN (a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im) :
    let w₁ := halfLineJost V₁ ζ 0; let w₁' := halfLineJostDeriv V₁ ζ 0
    let w₂ := halfLineJost V₂ ζ 0; let w₂' := halfLineJostDeriv V₂ ζ 0
    let dw₁ := deriv (fun z ↦ halfLineJost V₁ z 0) ζ
    let dw₁' := deriv (fun z ↦ halfLineJostDeriv V₁ z 0) ζ
    let dw₂ := deriv (fun z ↦ halfLineJost V₂ z 0) ζ
    let dw₂' := deriv (fun z ↦ halfLineJostDeriv V₂ z 0) ζ
    HasDerivAt (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0))
      ((a : ℂ) * (dw₁' * w₂ + w₁' * dw₂) - (d : ℂ) * (dw₁ * w₂' + w₁ * dw₂') +
        (b : ℂ) * (dw₁' * w₂' + w₁' * dw₂') - (c : ℂ) * (dw₁ * w₂ + w₁ * dw₂)) ζ := by
  have hd1 := ((differentiableOn_halfLineJost hV₁ le_rfl).differentiableAt
    (isOpen_uhp_tf.mem_nhds hζ)).hasDerivAt
  have hd1' := ((differentiableOn_halfLineJostDeriv hV₁ le_rfl).differentiableAt
    (isOpen_uhp_tf.mem_nhds hζ)).hasDerivAt
  have hd2 := ((differentiableOn_halfLineJost hV₂ le_rfl).differentiableAt
    (isOpen_uhp_tf.mem_nhds hζ)).hasDerivAt
  have hd2' := ((differentiableOn_halfLineJostDeriv hV₂ le_rfl).differentiableAt
    (isOpen_uhp_tf.mem_nhds hζ)).hasDerivAt
  simp_rw [charNumN_def]
  refine (((((hd1'.const_mul (a : ℂ)).mul hd2).sub
    ((hd1.const_mul (d : ℂ)).mul hd2')).add
    ((hd1'.const_mul (b : ℂ)).mul hd2')).sub
    ((hd1.const_mul (c : ℂ)).mul hd2)).congr_deriv ?_
  ring

private lemma hasDerivAt_traceDenom (a b c d : ℝ) (ζ : ℂ) :
    HasDerivAt (traceDenom a b c d) (((a : ℂ) - d) + 2 * (b : ℂ) * ζ * I) ζ := by
  have heq : traceDenom a b c d = fun z ↦ ((a : ℂ) - d) * z + ((b : ℂ) * z ^ 2 + c) * I :=
    funext (traceDenom_def a b c d)
  rw [heq]
  have h1 := (hasDerivAt_id ζ).const_mul ((a : ℂ) - d)
  have h2 := (((hasDerivAt_pow 2 ζ).const_mul (b : ℂ)).add_const (c : ℂ)).mul_const I
  refine (h1.add h2).congr_deriv ?_
  push_cast; ring

private lemma eventually_mem_resolventSets_nhds {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    ∀ᶠ z in 𝓝 ζ, 0 < z.im ∧
      z ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      z ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet := by
  have hN_ne : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0 :=
    (mem_resolventSet_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp hresV
  have hD_ne : traceDenom a b c d ζ ≠ 0 := traceDenom_ne_zero_of_res0 hdet hζ hres0
  have hN_cont : ContinuousAt (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0)
      (halfLineJostDeriv V₁ z 0) (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0)) ζ :=
    ((differentiableOn_charNumN a b c d hV₁ hV₂).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).continuousAt
  have hD_cont : ContinuousAt (traceDenom a b c d) ζ :=
    (hasDerivAt_traceDenom a b c d ζ).continuousAt
  filter_upwards [isOpen_uhp_tf.mem_nhds hζ, hN_cont.eventually_ne hN_ne,
    hD_cont.eventually_ne hD_ne] with z hz hNz hDz
  refine ⟨hz, (mem_resolventSet_schrodingerOpA_iff hV₁ hV₂ hdet hz).mpr hNz, ?_⟩
  rw [freeSchrodingerOpA_def,
    mem_resolventSet_schrodingerOpA_iff isL1Potential_zero_tf isL1Potential_zero_tf hdet hz,
    charNumN_free_eq_freeDenom_tf, freeDenom_eq_I_mul_traceDenom]
  exact mul_ne_zero I_ne_zero hDz

private lemma nuclearENorm_resolventA_sub_free_of_jost_ne_zero {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)).nuclearENorm < ∞ := by
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  rw [freeSchrodingerOpA_def] at hres0
  set KV := kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
    (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
    (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) hV₁ hV₂ hζ
  set K0 := kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)) isL1Potential_zero_tf isL1Potential_zero_tf hζ
  rw [freeResolventA_def,
    resolventA_eq_blockDiag_add_explicit hdet hV₁ hV₂ hζ hw₁ hw₂ hresV,
    resolventA_eq_blockDiag_add_explicit hdet isL1Potential_zero_tf isL1Potential_zero_tf
      hζ hw0 hw0 hres0,
    dirichletResOp_zero_pot_eq_free hζ]
  have hsplit : (blockDiagOp (dirichletResOp V₁ ζ) (dirichletResOp V₂ ζ) + KV) -
      (blockDiagOp (freeDirichletResOp ζ) (freeDirichletResOp ζ) + K0) =
      blockDiagOp (dirichletResOp V₁ ζ - freeDirichletResOp ζ)
        (dirichletResOp V₂ ζ - freeDirichletResOp ζ) + (KV - K0) := by
    ext f; apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;>
    · simp only [sub_apply, add_apply, blockDiagOp_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
      abel
  rw [hsplit]
  exact nuc_add_lt_tf
    (nuclearENorm_blockDiagOp_lt_top (nuclearENorm_dirichletResOp_sub_free_lt_top hV₁ hζ hw₁)
      (nuclearENorm_dirichletResOp_sub_free_lt_top hV₂ hζ hw₂))
    (nuc_sub_lt_tf (nuclearENorm_kreinRankTwoExplicit_lt_top _ hV₁ hV₂ hζ)
      (nuclearENorm_kreinRankTwoExplicit_lt_top _ isL1Potential_zero_tf isL1Potential_zero_tf hζ))

/-! ### Trace-Class Membership of the Resolvent Difference -/

/-- For every `\zeta` in the open upper half-plane with
`\zeta^2 \in \rho(H_V^{\mathcal{A}}) \cap \rho(H_0^{\mathcal{A}})` (including Dirichlet
eigenvalues where `w_1(\zeta) = 0` or `w_2(\zeta) = 0`), the resolvent difference
`R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)` is trace-class. -/
theorem nuclearENorm_resolventA_sub_freeResolventA_lt_top {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)).nuclearENorm < ∞ := by
  have hev : ∀ᶠ ζ₀ in 𝓝[≠] ζ, 0 < ζ₀.im ∧
      ζ₀ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      ζ₀ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
      halfLineJost V₁ ζ₀ 0 ≠ 0 ∧ halfLineJost V₂ ζ₀ 0 ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_mem_resolventSets_nhds hdet hV₁ hV₂ hζ hresV
      hres0), eventually_jost_ne_zero_tf hV₁ hζ, eventually_jost_ne_zero_tf hV₂ hζ]
      with ζ₀ ⟨h1, h2, h3⟩ hw1 hw2
    exact ⟨h1, h2, h3, hw1, hw2⟩
  obtain ⟨ζ₀, hζ₀, hresV₀, hres0₀, hw₁₀, hw₂₀⟩ := hev.exists
  rw [resolventA_sub_freeResolventA_transport hresV hresV₀ hres0 hres0₀]
  exact nuclearENorm_comp_left_lt_top _ (nuclearENorm_comp_right_lt_top
    (nuclearENorm_resolventA_sub_free_of_jost_ne_zero hdet hV₁ hV₂ hζ₀ hresV₀ hres0₀ hw₁₀ hw₂₀) _)

/-! ### Continuity of `opTrace (resolventA - freeResolventA)` and Theorem 1.1 Part 1 -/

private lemma opNorm_resolventA_le_two_mul {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {z z₀ : ℂ}
    (hz : z ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hz₀ : z₀ ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hsmall : ‖z - z₀‖ * ‖resolventA ϕ a b c d V₁ V₂ z₀‖ ≤ 1 / 2) :
    ‖resolventA ϕ a b c d V₁ V₂ z‖ ≤ 2 * ‖resolventA ϕ a b c d V₁ V₂ z₀‖ := by
  set Rz := resolventA ϕ a b c d V₁ V₂ z
  set Rz₀ := resolventA ϕ a b c d V₁ V₂ z₀
  have hsub := resolventA_sub_resolventA hz hz₀
  have h1 : ‖Rz‖ ≤ ‖Rz₀‖ + ‖z - z₀‖ * ‖Rz‖ * ‖Rz₀‖ := by
    calc ‖Rz‖ = ‖Rz₀ + (Rz - Rz₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Rz₀‖ + ‖Rz - Rz₀‖ := norm_add_le _ _
      _ = ‖Rz₀‖ + ‖(z - z₀) • (Rz ∘L Rz₀)‖ := by rw [hsub]
      _ = ‖Rz₀‖ + ‖z - z₀‖ * ‖Rz ∘L Rz₀‖ := by rw [norm_smul]
      _ ≤ ‖Rz₀‖ + ‖z - z₀‖ * (‖Rz‖ * ‖Rz₀‖) := by
          gcongr; exact opNorm_comp_le Rz Rz₀
      _ = ‖Rz₀‖ + ‖z - z₀‖ * ‖Rz‖ * ‖Rz₀‖ := by ring
  have h2 : ‖z - z₀‖ * ‖Rz‖ * ‖Rz₀‖ ≤ (1 / 2 : ℝ) * ‖Rz‖ := by
    rw [show ‖z - z₀‖ * ‖Rz‖ * ‖Rz₀‖ = (‖z - z₀‖ * ‖Rz₀‖) * ‖Rz‖ by ring]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg Rz)
  linarith

private lemma nuclearENorm_transport_sub_le (c : ℂ)
    (A B Δ₀ : TwoEdgeL2 →L[ℂ] TwoEdgeL2) (hΔ₀ : Δ₀.nuclearENorm < ∞)
    {MA MB : ℝ} (hA : ‖A‖ ≤ 2 * MA) (hB : ‖B‖ ≤ 2 * MB) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hc : ‖c‖ ≤ 1) :
    ((1 + c • A) ∘L Δ₀ ∘L (1 + c • B) - Δ₀).nuclearENorm.toReal ≤
      ‖c‖ * ((2 * MA + 2 * MB + 4 * MA * MB) * Δ₀.nuclearENorm.toReal) := by
  have hdecomp : (1 + c • A) ∘L Δ₀ ∘L (1 + c • B) - Δ₀ =
      c • (A ∘L Δ₀) + c • (Δ₀ ∘L B) + (c ^ 2) • (A ∘L Δ₀ ∘L B) := by
    ext f
    simp only [sub_apply, add_apply, smul_apply, comp_apply, one_apply_eq_self, map_add,
      map_smul, smul_add, smul_smul, sq]
    abel
  set d := Δ₀.nuclearENorm.toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_eq : Δ₀.nuclearENorm = ENNReal.ofReal d := (ENNReal.ofReal_toReal hΔ₀.ne).symm
  have hT1 : (c • (A ∘L Δ₀)).nuclearENorm ≤ ENNReal.ofReal (‖c‖ * (2 * MA * d)) := by
    rw [nuclearENorm_smul, ← ofReal_norm]
    refine (mul_le_mul_of_nonneg_left (nuclearENorm_comp_left_le _ _) zero_le).trans ?_
    rw [← ofReal_norm, hd_eq, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hT2 : (c • (Δ₀ ∘L B)).nuclearENorm ≤ ENNReal.ofReal (‖c‖ * (2 * MB * d)) := by
    rw [nuclearENorm_smul, ← ofReal_norm]
    refine (mul_le_mul_of_nonneg_left (nuclearENorm_comp_right_le _ _) zero_le).trans ?_
    rw [← ofReal_norm, hd_eq, ← ENNReal.ofReal_mul hd_nn, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hB hd_nn
    nlinarith [norm_nonneg c]
  have hT3 : ((c ^ 2) • (A ∘L Δ₀ ∘L B)).nuclearENorm ≤
      ENNReal.ofReal (‖c‖ * (4 * MA * MB * d)) := by
    rw [nuclearENorm_smul, ← ofReal_norm, norm_pow]
    have hcomp : (A ∘L Δ₀ ∘L B).nuclearENorm ≤ ‖A‖ₑ * (Δ₀.nuclearENorm * ‖B‖ₑ) :=
      (nuclearENorm_comp_left_le _ _).trans
        (mul_le_mul_of_nonneg_left (nuclearENorm_comp_right_le _ _) zero_le)
    refine (mul_le_mul_of_nonneg_left hcomp zero_le).trans ?_
    rw [← ofReal_norm, ← ofReal_norm, hd_eq, ← ENNReal.ofReal_mul hd_nn,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc2 : ‖c‖ ^ 2 ≤ ‖c‖ := by nlinarith [norm_nonneg c, hc]
    have hprod : ‖A‖ * (d * ‖B‖) ≤ 4 * MA * MB * d := by
      have h1 := mul_le_mul hA hB (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hd_nn
      linarith
    exact mul_le_mul hc2 hprod (by positivity) (norm_nonneg _)
  have htot : ((1 + c • A) ∘L Δ₀ ∘L (1 + c • B) - Δ₀).nuclearENorm ≤
      ENNReal.ofReal (‖c‖ * ((2 * MA + 2 * MB + 4 * MA * MB) * d)) := by
    rw [hdecomp]
    refine ((nuclearENorm_add_le _ _).trans (add_le_add (nuclearENorm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hT1 hT2) hT3).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma continuousAt_opTrace_resolventA_sub_free {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    ContinuousAt (fun z ↦ opTrace (resolventA ϕ a b c d V₁ V₂ (z ^ 2) -
      freeResolventA ϕ a b c d (z ^ 2))) ζ := by
  set RV := resolventA ϕ a b c d V₁ V₂
  set R0 := freeResolventA ϕ a b c d
  set Δ₀ := RV (ζ ^ 2) - R0 (ζ ^ 2)
  have hΔ₀ : Δ₀.nuclearENorm < ∞ :=
    nuclearENorm_resolventA_sub_freeResolventA_lt_top hdet hV₁ hV₂ hζ hresV hres0
  set MV : ℝ := ‖RV (ζ ^ 2)‖
  set M0 : ℝ := ‖R0 (ζ ^ 2)‖
  have hsq : Tendsto (fun z : ℂ ↦ z ^ 2 - ζ ^ 2) (𝓝 ζ) (𝓝 0) := by
    have h := ((continuous_pow 2).continuousAt (x := ζ)).tendsto.sub_const (ζ ^ 2)
    rwa [sub_self] at h
  have hsmallV : ∀ᶠ z in 𝓝 ζ, ‖z ^ 2 - ζ ^ 2‖ * MV ≤ 1 / 2 :=
    (hsq.norm.mul_const MV).eventually (by
      rw [norm_zero, zero_mul]; exact Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall0 : ∀ᶠ z in 𝓝 ζ, ‖z ^ 2 - ζ ^ 2‖ * M0 ≤ 1 / 2 :=
    (hsq.norm.mul_const M0).eventually (by
      rw [norm_zero, zero_mul]; exact Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall1 : ∀ᶠ z in 𝓝 ζ, ‖z ^ 2 - ζ ^ 2‖ ≤ 1 :=
    hsq.norm.eventually (by rw [norm_zero]; exact Iic_mem_nhds zero_lt_one)
  set C : ℝ := (2 * MV + 2 * M0 + 4 * MV * M0) * Δ₀.nuclearENorm.toReal
  have hlim_nuc : Tendsto (fun z : ℂ ↦ ((RV (z ^ 2) - R0 (z ^ 2)) - Δ₀).nuclearENorm.toReal)
      (𝓝 ζ) (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
      (by simpa only [norm_zero, zero_mul] using hsq.norm.mul_const C)
    filter_upwards [eventually_mem_resolventSets_nhds hdet hV₁ hV₂ hζ hresV hres0,
      hsmallV, hsmall0, hsmall1] with z ⟨_, hzV, hz0⟩ hsV hs0 hs1
    have hRV_le : ‖RV (z ^ 2)‖ ≤ 2 * MV := opNorm_resolventA_le_two_mul hzV hresV hsV
    have hR0_le : ‖R0 (z ^ 2)‖ ≤ 2 * M0 := by
      rw [freeSchrodingerOpA_def] at hz0 hres0
      simp only [R0, M0, freeResolventA_def] at hs0 ⊢
      exact opNorm_resolventA_le_two_mul hz0 hres0 hs0
    rw [show RV (z ^ 2) - R0 (z ^ 2) =
      (1 + (z ^ 2 - ζ ^ 2) • RV (z ^ 2)) ∘L Δ₀ ∘L (1 + (z ^ 2 - ζ ^ 2) • R0 (z ^ 2)) from
      resolventA_sub_freeResolventA_transport hzV hresV hz0 hres0]
    exact nuclearENorm_transport_sub_le (z ^ 2 - ζ ^ 2) (RV (z ^ 2)) (R0 (z ^ 2)) Δ₀ hΔ₀
      hRV_le hR0_le (norm_nonneg _) (norm_nonneg _) hs1
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim_nuc
  filter_upwards [eventually_mem_resolventSets_nhds hdet hV₁ hV₂ hζ hresV hres0] with z ⟨hz, hzV,
    hz0⟩
  have hΔz : (RV (z ^ 2) - R0 (z ^ 2)).nuclearENorm < ∞ :=
    nuclearENorm_resolventA_sub_freeResolventA_lt_top hdet hV₁ hV₂ hz hzV hz0
  rw [Real.norm_of_nonneg (norm_nonneg _), ← opTrace_sub hΔz hΔ₀]
  exact norm_opTrace_le_nuclearENorm (nuc_sub_lt_tf hΔz hΔ₀)

private lemma opTrace_blockDiagOp {T₁ T₂ : HalfLineL2 →L[ℂ] HalfLineL2}
    (h₁ : T₁.nuclearENorm < ∞) (h₂ : T₂.nuclearENorm < ∞) :
    opTrace (blockDiagOp T₁ T₂) = opTrace T₁ + opTrace T₂ := by
  rw [opTrace_twoEdge_eq_add (nuclearENorm_blockDiagOp_lt_top h₁ h₂)]
  have h0 : edge0Proj.comp ((blockDiagOp T₁ T₂).comp edge0Lift) = T₁ := by
    ext u; simp [blockDiagOp_apply]
  have h1 : edge1Proj.comp ((blockDiagOp T₁ T₂).comp edge1Lift) = T₂ := by
    ext u; simp [blockDiagOp_apply]
  rw [h0, h1]

private lemma opTrace_kreinRankTwo_eq_logDeriv {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0)
    (hN : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0) :
    -deriv (fun z ↦ halfLineJost V₁ z 0) ζ / (2 * ζ * halfLineJost V₁ ζ 0) +
      (-deriv (fun z ↦ halfLineJost V₂ z 0) ζ / (2 * ζ * halfLineJost V₂ ζ 0)) +
      opTrace (kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
        (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) hV₁ hV₂ hζ) =
    -deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0)) ζ /
      (2 * ζ * charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) := by
  rw [opTrace_kreinRankTwoExplicit, integral_Ioi_halfLineJost_sq hV₁ hζ,
    integral_Ioi_halfLineJost_sq hV₂ hζ, kreinCoeffMatrix_zero_zero, kreinCoeffMatrix_one_one,
    (hasDerivAt_charNumN a b c d hV₁ hV₂ hζ).deriv]
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  set dw₁ := deriv (fun z ↦ halfLineJost V₁ z 0) ζ
  set dw₁' := deriv (fun z ↦ halfLineJostDeriv V₁ z 0) ζ
  set dw₂ := deriv (fun z ↦ halfLineJost V₂ z 0) ζ
  set dw₂' := deriv (fun z ↦ halfLineJostDeriv V₂ z 0) ζ
  have hζ0 : ζ ≠ 0 := zeta_ne_zero_tf hζ
  have hL_eq : charFuncL a b c d w₁ w₁' w₂ w₂' =
      charNumN a b c d w₁ w₁' w₂ w₂' / (w₁ * w₂) := by
    rw [eq_div_iff (mul_ne_zero hw₁ hw₂)]
    linear_combination charFuncL_mul_eq_charNumN (a := a) (b := b) (c := c) (d := d)
      (w₁' := w₁') (w₂' := w₂') hw₁ hw₂
  rw [hL_eq]
  field_simp [hζ0, hw₁, hw₂, hN]
  rw [charNumN_def]
  ring

private lemma trace_resolvent_diff_of_jost_ne_zero_aux {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
            (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ /
          (charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
            (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / traceDenom a b c d ζ)) := by
  have hw0 : halfLineJost 0 ζ 0 ≠ 0 := by
    rw [halfLineJost_zero_pot, freeJost_zero]; exact one_ne_zero
  have hN : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0 :=
    (mem_resolventSet_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp hresV
  have hD : traceDenom a b c d ζ ≠ 0 := traceDenom_ne_zero_of_res0 hdet hζ hres0
  have hres0' : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d 0 0).resolventSet := by
    rwa [← freeSchrodingerOpA_def]
  have hN0 : charNumN a b c d (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
      (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0) ≠ 0 :=
    (mem_resolventSet_schrodingerOpA_iff isL1Potential_zero_tf isL1Potential_zero_tf
      hdet hζ).mp hres0'
  set KV := kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
    (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
    (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) hV₁ hV₂ hζ
  set K0 := kreinRankTwoExplicit (kreinCoeffMatrix ϕ a b c d
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)) isL1Potential_zero_tf isL1Potential_zero_tf hζ
  have hsplit : resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2) =
      blockDiagOp (dirichletResOp V₁ ζ - freeDirichletResOp ζ)
        (dirichletResOp V₂ ζ - freeDirichletResOp ζ) + (KV - K0) := by
    rw [freeResolventA_def,
      resolventA_eq_blockDiag_add_explicit hdet hV₁ hV₂ hζ hw₁ hw₂ hresV,
      resolventA_eq_blockDiag_add_explicit hdet isL1Potential_zero_tf isL1Potential_zero_tf
        hζ hw0 hw0 hres0',
      dirichletResOp_zero_pot_eq_free hζ]
    ext f; apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;>
    · simp only [sub_apply, add_apply, blockDiagOp_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, KV, K0]
      abel
  have hD1 := nuclearENorm_dirichletResOp_sub_free_lt_top hV₁ hζ hw₁
  have hD2 := nuclearENorm_dirichletResOp_sub_free_lt_top hV₂ hζ hw₂
  have hKV := nuclearENorm_kreinRankTwoExplicit_lt_top (kreinCoeffMatrix ϕ a b c d
    (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
    (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) hV₁ hV₂ hζ
  have hK0 := nuclearENorm_kreinRankTwoExplicit_lt_top (kreinCoeffMatrix ϕ a b c d
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)
    (halfLineJost 0 ζ 0) (halfLineJostDeriv 0 ζ 0)) isL1Potential_zero_tf isL1Potential_zero_tf hζ
  rw [hsplit, opTrace_add (nuclearENorm_blockDiagOp_lt_top hD1 hD2) (nuc_sub_lt_tf hKV hK0),
    opTrace_blockDiagOp hD1 hD2, opTrace_sub hKV hK0,
    opTrace_dirichletResOp_sub_free_eq hV₁ hζ hw₁,
    opTrace_dirichletResOp_sub_free_eq hV₂ hζ hw₂]
  have hpert := opTrace_kreinRankTwo_eq_logDeriv (ϕ := ϕ) (a := a) (b := b) (c := c) (d := d)
    hV₁ hV₂ hζ hw₁ hw₂ hN
  have hfree := opTrace_kreinRankTwo_eq_logDeriv (ϕ := ϕ) (a := a) (b := b) (c := c) (d := d)
    isL1Potential_zero_tf isL1Potential_zero_tf hζ hw0 hw0 hN0
  have hd0 : deriv (fun z ↦ halfLineJost 0 z 0) ζ = 0 := by
    have heq : (fun z ↦ halfLineJost 0 z 0) = fun _ ↦ (1 : ℂ) := by
      ext z; rw [halfLineJost_zero_pot, freeJost_zero]
    rw [heq]; exact deriv_const ζ (1 : ℂ)
  simp only [hd0, neg_zero, zero_div, add_zero, zero_add] at hfree
  have hN0_eq : (fun z ↦ charNumN a b c d (halfLineJost 0 z 0) (halfLineJostDeriv 0 z 0)
      (halfLineJost 0 z 0) (halfLineJostDeriv 0 z 0)) = fun z ↦ I * traceDenom a b c d z := by
    ext z; rw [charNumN_free_eq_freeDenom_tf, freeDenom_eq_I_mul_traceDenom]
  have hd_N0 : deriv (fun z ↦ charNumN a b c d (halfLineJost 0 z 0) (halfLineJostDeriv 0 z 0)
      (halfLineJost 0 z 0) (halfLineJostDeriv 0 z 0)) ζ =
      I * deriv (traceDenom a b c d) ζ := by
    rw [hN0_eq, deriv_const_mul I (hasDerivAt_traceDenom a b c d ζ).differentiableAt]
  have hK0_val : opTrace K0 = -deriv (traceDenom a b c d) ζ / (2 * ζ * traceDenom a b c d ζ) := by
    rw [hfree, hd_N0, charNumN_free_eq_freeDenom_tf, freeDenom_eq_I_mul_traceDenom]
    have hζ0 : ζ ≠ 0 := zeta_ne_zero_tf hζ
    field_simp [hζ0, hD, I_ne_zero]
  have hd_div : deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
      (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ =
      (deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
          (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0)) ζ * traceDenom a b c d ζ -
        charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
          (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) * deriv (traceDenom a b c d) ζ) /
        traceDenom a b c d ζ ^ 2 := by
    have h1 := ((differentiableOn_charNumN a b c d hV₁ hV₂).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).hasDerivAt
    have h2 := (hasDerivAt_traceDenom a b c d ζ).differentiableAt.hasDerivAt
    simpa only [Pi.div_def] using (h1.div h2 hD).deriv
  have hLHS : -deriv (fun z ↦ halfLineJost V₁ z 0) ζ / (2 * ζ * halfLineJost V₁ ζ 0) +
      -deriv (fun z ↦ halfLineJost V₂ z 0) ζ / (2 * ζ * halfLineJost V₂ ζ 0) +
      (opTrace KV - opTrace K0) =
      (-deriv (fun z ↦ halfLineJost V₁ z 0) ζ / (2 * ζ * halfLineJost V₁ ζ 0) +
        -deriv (fun z ↦ halfLineJost V₂ z 0) ζ / (2 * ζ * halfLineJost V₂ ζ 0) + opTrace KV) -
        opTrace K0 := by ring
  rw [hLHS, hpert, hK0_val, hd_div]
  have hζ0 : ζ ≠ 0 := zeta_ne_zero_tf hζ
  field_simp [hζ0, hN, hD]
  ring

/-- **Theorem 1.1 Part 1 (`\eqref{traceformula}`, cleared-denominator form):**
for all `L^1` potentials `V_1, V_2`, point-interaction parameters with `a d - b c = -1`, and all
`\zeta` with `\mathrm{Im}\,\zeta > 0` and
`\zeta^2 \in \rho(H_V^{\mathcal{A}}) \cap \rho(H_0^{\mathcal{A}})` (including Dirichlet
eigenvalues where `w_1(\zeta) = 0` or `w_2(\zeta) = 0`),
`\mathrm{Tr}(R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)) =
-(2\zeta)^{-1} (N / D_1)'(\zeta) / (N / D_1)(\zeta)` where
`D_1(\zeta) = (a - d)\zeta + (b\zeta^2 + c)i`. -/
theorem trace_resolvent_diff_formula {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
            (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ /
          (charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
            (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / traceDenom a b c d ζ)) := by
  set F : ℂ → ℂ := fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
    (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z
  set U : Set ℂ := {z : ℂ | 0 < z.im} ∩ {z : ℂ | traceDenom a b c d z ≠ 0}
  have hD_cont : Continuous (traceDenom a b c d) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_traceDenom a b c d z).continuousAt
  have hU_open : IsOpen U := isOpen_uhp_tf.inter (isOpen_ne.preimage hD_cont)
  have hζU : ζ ∈ U := ⟨hζ, traceDenom_ne_zero_of_res0 hdet hζ hres0⟩
  have hF_diff : DifferentiableOn ℂ F U :=
    ((differentiableOn_charNumN a b c d hV₁ hV₂).mono Set.inter_subset_left).div
      (fun z _ ↦ (hasDerivAt_traceDenom a b c d z).differentiableAt.differentiableWithinAt)
      fun _ hz ↦ hz.2
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hF_cont : ContinuousAt F ζ := (hF_an ζ hζU).continuousAt
  have hdF_cont : ContinuousAt (deriv F) ζ := (hF_an.deriv ζ hζU).continuousAt
  have hF_ne : F ζ ≠ 0 := div_ne_zero
    ((mem_resolventSet_schrodingerOpA_iff hV₁ hV₂ hdet hζ).mp hresV)
    (traceDenom_ne_zero_of_res0 hdet hζ hres0)
  have hrhs_cont : ContinuousAt (fun z ↦ -(1 / (2 * z)) * (deriv F z / F z)) ζ :=
    ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero (zeta_ne_zero_tf hζ))).neg).mul (hdF_cont.div hF_cont hF_ne)
  have hlhs_cont := continuousAt_opTrace_resolventA_sub_free hdet hV₁ hV₂ hζ hresV hres0
  have hev : (fun z ↦ -(1 / (2 * z)) * (deriv F z / F z)) =ᶠ[𝓝[≠] ζ]
      fun z ↦ opTrace (resolventA ϕ a b c d V₁ V₂ (z ^ 2) - freeResolventA ϕ a b c d (z ^ 2)) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_mem_resolventSets_nhds hdet hV₁ hV₂ hζ hresV
      hres0), eventually_jost_ne_zero_tf hV₁ hζ, eventually_jost_ne_zero_tf hV₂ hζ]
      with z ⟨hz, hzV, hz0⟩ hw1 hw2
    exact (trace_resolvent_diff_of_jost_ne_zero_aux hdet hV₁ hV₂ hz hzV hz0 hw1 hw2).symm
  exact tendsto_nhds_unique (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

/-- **Theorem 1.1 Part 1 (`\eqref{traceformula}`, literal `w_1 w_2 L / D_1` form):**
whenever `w_1(\zeta) \neq 0` and `w_2(\zeta) \neq 0`, the resolvent trace formula holds with the
literal `w_1(\zeta) w_2(\zeta) L(\zeta)` numerator. -/
theorem trace_resolvent_diff_formula_of_jost_ne_zero {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hw₁ : halfLineJost V₁ ζ 0 ≠ 0) (hw₂ : halfLineJost V₂ ζ 0 ≠ 0) :
    opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (fun z ↦ halfLineJost V₁ z 0 * halfLineJost V₂ z 0 *
            charFuncL a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
              (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ /
          (halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0 *
            charFuncL a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
              (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / traceDenom a b c d ζ)) := by
  have hev : (fun z ↦ halfLineJost V₁ z 0 * halfLineJost V₂ z 0 *
      charFuncL a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) =ᶠ[𝓝 ζ]
      fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z := by
    have hc1 := ((differentiableOn_halfLineJost hV₁ le_rfl).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).continuousAt.eventually_ne hw₁
    have hc2 := ((differentiableOn_halfLineJost hV₂ le_rfl).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).continuousAt.eventually_ne hw₂
    filter_upwards [hc1, hc2] with z hz1 hz2
    congr 1
    linear_combination charFuncL_mul_eq_charNumN (a := a) (b := b) (c := c) (d := d) hz1 hz2
  rw [hev.deriv_eq, hev.eq_of_nhds]
  exact trace_resolvent_diff_formula hdet hV₁ hV₂ hζ hresV hres0

/-- **Operator-level resolvent trace vs. Fredholm perturbation determinant:**
`\mathrm{Tr}(R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)) =
-(2\zeta)^{-1} D'(\zeta) / D(\zeta)` where `D(\zeta) = \mathrm{perturbationDetOpA}`. -/
theorem trace_resolvent_diff_eq_logDeriv_perturbationDetOpA {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet) :
    opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (perturbationDetOpA ϕ a b c d V₁ V₂) ζ /
          perturbationDetOpA ϕ a b c d V₁ V₂ ζ) := by
  set F : ℂ → ℂ := fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
    (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z
  have hev : perturbationDetOpA ϕ a b c d V₁ V₂ =ᶠ[𝓝 ζ] fun z ↦ I⁻¹ * F z := by
    filter_upwards [eventually_mem_resolventSets_nhds hdet hV₁ hV₂ hζ hresV hres0]
      with z ⟨hz, _, hz0⟩
    rw [perturbationDet_formula hdet hV₁ hV₂ hz hz0, freeDenom_eq_I_mul_traceDenom]
    simp only [F, div_eq_mul_inv]
    ring
  have hF_diff : DifferentiableAt ℂ F ζ :=
    ((differentiableOn_charNumN a b c d hV₁ hV₂).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).div (hasDerivAt_traceDenom a b c d ζ).differentiableAt
      (traceDenom_ne_zero_of_res0 hdet hζ hres0)
  rw [hev.deriv_eq, hev.eq_of_nhds, deriv_const_mul I⁻¹ hF_diff,
    mul_div_mul_left _ _ (inv_ne_zero I_ne_zero)]
  exact trace_resolvent_diff_formula hdet hV₁ hV₂ hζ hresV hres0

/-- **Theorem 1.1 Part 1 (`\eqref{traceformula}`, principal complex logarithm form):**
when the argument `N(\zeta) / ((a - d)\zeta + (b\zeta^2 + c)i)` lies in `Complex.slitPlane`, the
logarithmic derivative coincides with `deriv (fun z ↦ Complex.log (...)) ζ`. -/
theorem trace_resolvent_diff_log_formula {ϕ a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet)
    (hslit : charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / traceDenom a b c d ζ ∈
      Complex.slitPlane) :
    opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        deriv (fun z ↦ Complex.log
          (charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
            (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z)) ζ := by
  have hF_diff : DifferentiableAt ℂ (fun z ↦
      charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ :=
    ((differentiableOn_charNumN a b c d hV₁ hV₂).differentiableAt
      (isOpen_uhp_tf.mem_nhds hζ)).div (hasDerivAt_traceDenom a b c d ζ).differentiableAt
      (traceDenom_ne_zero_of_res0 hdet hζ hres0)
  rw [(hF_diff.hasDerivAt.clog hslit).deriv]
  exact trace_resolvent_diff_formula hdet hV₁ hV₂ hζ hresV hres0

/-! ### Operator-Level Trace Formula Specializations (Examples 4.1 and 4.2) -/

/-- **Example 4.1 (`\delta`-interaction operator trace formula):**
for `\phi = 0, a = 1, b = 0, c = \alpha, d = -1`,
`\mathrm{Tr}(R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)) =
-(2\zeta)^{-1} \frac{d}{d\zeta} \ln\left(
  \frac{\theta_1'(0,\zeta)\theta_2(0,\zeta) + \theta_1(0,\zeta)\theta_2'(0,\zeta) -
    \alpha \theta_1(0,\zeta)\theta_2(0,\zeta)}{2\zeta + i\alpha}\right)`
expressed via the exact logarithmic derivative. -/
theorem delta_interaction_trace_resolvent_diff (α : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA 0 1 0 α (-1) V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 1 0 α (-1)).resolventSet) :
    opTrace (resolventA 0 1 0 α (-1) V₁ V₂ (ζ ^ 2) -
        freeResolventA 0 1 0 α (-1) (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (fun z ↦ (halfLineJostDeriv V₁ z 0 * halfLineJost V₂ z 0 +
            halfLineJost V₁ z 0 * halfLineJostDeriv V₂ z 0 -
            (α : ℂ) * halfLineJost V₁ z 0 * halfLineJost V₂ z 0) /
          (2 * z + (α : ℂ) * I)) ζ /
          ((halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
            halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
            (α : ℂ) * halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0) /
          (2 * ζ + (α : ℂ) * I))) := by
  have heq : (fun z ↦ charNumN 1 0 α (-1) (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom 1 0 α (-1) z) =
      fun z ↦ (halfLineJostDeriv V₁ z 0 * halfLineJost V₂ z 0 +
        halfLineJost V₁ z 0 * halfLineJostDeriv V₂ z 0 -
        (α : ℂ) * halfLineJost V₁ z 0 * halfLineJost V₂ z 0) / (2 * z + (α : ℂ) * I) := by
    ext z
    rw [charNumN_def, traceDenom_def]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    ring
  rw [trace_resolvent_diff_formula (by ring) hV₁ hV₂ hζ hresV hres0, heq, congrFun heq ζ]

/-- **Example 4.2 (`\delta'`-interaction operator trace formula):**
for `\phi = 0, a = -1, b = \beta, c = 0, d = 1`,
`\mathrm{Tr}(R_V^{\mathcal{A}}(\zeta^2) - R_0^{\mathcal{A}}(\zeta^2)) =
-(2\zeta)^{-1} \frac{d}{d\zeta} \ln\left(
  \frac{\theta_1'(0,\zeta)\theta_2(0,\zeta) + \theta_1(0,\zeta)\theta_2'(0,\zeta) -
    \beta \theta_1'(0,\zeta)\theta_2'(0,\zeta)}{2\zeta - i\beta\zeta^2}\right)`
expressed via the exact logarithmic derivative. -/
theorem deltaPrime_interaction_trace_resolvent_diff (β : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hresV : ζ ^ 2 ∈ (schrodingerOpA 0 (-1) β 0 1 V₁ V₂).resolventSet)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 (-1) β 0 1).resolventSet) :
    opTrace (resolventA 0 (-1) β 0 1 V₁ V₂ (ζ ^ 2) -
        freeResolventA 0 (-1) β 0 1 (ζ ^ 2)) =
      -(1 / (2 * ζ)) *
        (deriv (fun z ↦ (halfLineJostDeriv V₁ z 0 * halfLineJost V₂ z 0 +
            halfLineJost V₁ z 0 * halfLineJostDeriv V₂ z 0 -
            (β : ℂ) * halfLineJostDeriv V₁ z 0 * halfLineJostDeriv V₂ z 0) /
          (2 * z - (β : ℂ) * z ^ 2 * I)) ζ /
          ((halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
            halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
            (β : ℂ) * halfLineJostDeriv V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0) /
          (2 * ζ - (β : ℂ) * ζ ^ 2 * I))) := by
  have heq : (fun z ↦ charNumN (-1) β 0 1 (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
        (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom (-1) β 0 1 z) =
      fun z ↦ (halfLineJostDeriv V₁ z 0 * halfLineJost V₂ z 0 +
        halfLineJost V₁ z 0 * halfLineJostDeriv V₂ z 0 -
        (β : ℂ) * halfLineJostDeriv V₁ z 0 * halfLineJostDeriv V₂ z 0) /
        (2 * z - (β : ℂ) * z ^ 2 * I) := by
    ext z
    rw [charNumN_def, traceDenom_def]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    set w₁ := halfLineJost V₁ z 0; set w₁' := halfLineJostDeriv V₁ z 0
    set w₂ := halfLineJost V₂ z 0; set w₂' := halfLineJostDeriv V₂ z 0
    have hnum : (-1 : ℂ) * w₁' * w₂ - 1 * w₁ * w₂' + (β : ℂ) * w₁' * w₂' - 0 * w₁ * w₂ =
        -(w₁' * w₂ + w₁ * w₂' - (β : ℂ) * w₁' * w₂') := by ring
    have hden : ((-1 : ℂ) - 1) * z + ((β : ℂ) * z ^ 2 + 0) * I =
        -(2 * z - (β : ℂ) * z ^ 2 * I) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  rw [trace_resolvent_diff_formula (by ring) hV₁ hV₂ hζ hresV hres0, heq, congrFun heq ζ]

/-! ### Joint Non-Vacuity Witness for Theorem 1.1 -/

/-- **Intended-Domain Joint Non-Vacuity Witness (Theorem 1.1):**
for `\phi = 0, a = 1, b = 0, c = 1, d = -1` (`a d - b c = -1`) and the explicit nonzero `L^1`
potentials `V_1 = V_2 = \mathbf{1}_{(0, 1]}`, there exists `\zeta` with `\mathrm{Im}\,\zeta > 0`
and `\zeta^2 \in \rho(H_V^{\mathcal{A}}) \cap \rho(H_0^{\mathcal{A}})` at which both
Theorem 1.1 Part 1 (`trace_resolvent_diff_formula`) and Part 2 (`perturbationDet_formula`) hold. -/
theorem exists_nondegenerate_thm11 :
    ∃ (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ),
      a * d - b * c = -1 ∧
      IsL1Potential V₁ ∧ IsL1Potential V₂ ∧
      V₁ ≠ 0 ∧ V₂ ≠ 0 ∧
      0 < ζ.im ∧
      ζ ^ 2 ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      ζ ^ 2 ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
      (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)).nuclearENorm < ∞ ∧
      opTrace (resolventA ϕ a b c d V₁ V₂ (ζ ^ 2) - freeResolventA ϕ a b c d (ζ ^ 2)) =
        -(1 / (2 * ζ)) *
          (deriv (fun z ↦ charNumN a b c d (halfLineJost V₁ z 0) (halfLineJostDeriv V₁ z 0)
              (halfLineJost V₂ z 0) (halfLineJostDeriv V₂ z 0) / traceDenom a b c d z) ζ /
            (charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
              (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / traceDenom a b c d ζ)) ∧
      perturbationDetOpA ϕ a b c d V₁ V₂ ζ =
        charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
          (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) / freeDenom a b c d ζ := by
  let V : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hV_L1 : IsL1Potential V := by
    rw [isL1Potential_iff]
    exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hV_ne : V ≠ 0 := by
    intro h0
    have h1 : V 1 = 0 := congrFun h0 1
    simp [V] at h1
  have hdet : (1 : ℝ) * (-1) - 0 * 1 = -1 := by norm_num
  have hev := (resolventA_sub_freeResolventA_eq_neg_axis 0 hdet hV_L1 hV_L1).and
    (Ioi_mem_atTop (0 : ℝ))
  obtain ⟨t, ⟨hresV_t, hres0_t, _⟩, ht_pos⟩ := hev.exists
  set ζ : ℂ := I * (Real.sqrt t : ℂ)
  have hζ : 0 < ζ.im := by simp [ζ, Real.sqrt_pos.mpr ht_pos]
  have hζ2 : ζ ^ 2 = -(t : ℂ) := by
    simp only [ζ, mul_pow, Complex.I_sq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le]
    ring
  have hresV : ζ ^ 2 ∈ (schrodingerOpA 0 1 0 1 (-1) V V).resolventSet := hζ2.symm ▸ hresV_t
  have hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 1 0 1 (-1)).resolventSet := hζ2.symm ▸ hres0_t
  exact ⟨0, 1, 0, 1, -1, V, V, ζ, hdet, hV_L1, hV_L1, hV_ne, hV_ne, hζ, hresV, hres0,
    nuclearENorm_resolventA_sub_freeResolventA_lt_top hdet hV_L1 hV_L1 hζ hresV hres0,
    trace_resolvent_diff_formula hdet hV_L1 hV_L1 hζ hresV hres0,
    perturbationDet_formula hdet hV_L1 hV_L1 hζ hres0⟩

end Papers.arxiv_2301_11388
