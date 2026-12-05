module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.OptimalControl

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Pontryagin Maximum Principle and Optimal Control Characterization

Pontryagin necessary optimality conditions, exact state gradient of the Hamiltonian,
box-projected control optimality equivalence, combined existence-and-PMP characterization, and
formal refutations of the printed control expression `\label{asser1-3}` (`\label{Prop-OCP-2}`,
Appendix A.8).

## Main declarations

* `hasFDerivAt_ocpHamiltonian_state`: exact Fréchet derivative of `ocpHamiltonian` with respect to
  the state vector `X`, establishing `-∇_X H = ocpAdjointRHS`.
* `ocpControlFormula_mem_ocpControlSet`, `isMinOn_ocpHamiltonian_iff`: box membership and complete
  minimization characterization of `ocpHamiltonian` by `ocpControlFormula`.
* `ocp_pontryagin_necessary_condition`: Pontryagin Maximum Principle for the eight-compartment
  optimal control problem (`\label{Prop-OCP-2}`, Appendix A.8) via an
  augmented `Fin 9` Ekeland needle-variation state system.
* `exists_optimalControl_pontryagin`: existence of an optimal control pair satisfying the
  Pontryagin necessary optimality system.
* `exists_ocpControlPrinted_not_mem_ocpControlSet`,
  and `exists_ocpControlPrinted_not_minimizes_hamiltonian`.
* `ocpControlFormula_zero_costate`, `ocp_pontryagin_terminal_control_zero`: free-terminal
  transversality `p T = 0` forces `ocpControlFormula ... (X T) (p T) = 0`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Section `\label{sec-optimal-control}` (`Template3.tex:849-930`):
  `\label{Prop-OCP-2}`, `\label{asser1-3}` (`Template3.tex:913-930`).
* Appendix `\label{appendix:A8}` (`Template3.tex:1481-1505`).

## Formalization Notes

* `\label{model_ocp}` (`Template3.tex:877`) prescribes fixed terminal state `X(T) = X_f`
  (refuted for generic `X_f ∈ coinfOmega` in `exists_ocp_terminal_state_unreachable`), whereas
  `\label{Prop-OCP-2}` and Appendix A.8 (`Template3.tex:919, 1498`) use the free-terminal
  transversality condition `p_i(T) = 0`, which forces `ocpControlFormula ... (X(T)) (p(T)) = 0`
  (`ocp_pontryagin_terminal_control_zero`), contrasting with `Figures/Controlscol.pdf` and
  `Figures/Controlsbr.pdf` (`η_i(300) > 0`).
* In `\label{Prop-OCP-2}` (`Template3.tex:920-926`) and Appendix A.8 (`Template3.tex:1500-1503`),
  the printed formula `ocpControlPrinted` omits clamping onto `[0, η_i^max]` and omits `ω₁` in the
  `(p₄ - p₃) * I_h * β_m * I_m` term of `η₁*`; both defects are formally refuted on positive
  parameters by `exists_ocpControlPrinted_not_mem_ocpControlSet` and
  `exists_ocpControlPrinted_not_minimizes_hamiltonian`.
* In Appendix A.8 (`Template3.tex:1486, 1488-1489, 1496`), the printed costate derivatives contain
  three algebraic slips: `dp₂/dt` writes `- p₃ (1 - η₃) β_z I_h` instead of
  `+ p₃ ω₁ (1 - η₃) β_z I_h - p₄ (ω₁ (1 - η₃) β_z I_h + ω₂ (1 - η₃) β_h I_h)`; `dp₃/dt` omits
  `(1 - η₃) β_h S -` and flips the sign on `ω₁[(1 - η₁) β_m I_m + (1 - η₃) β_z I_z]` in the
  `p₃` coefficient; and `dp₈/dt` omits `ω₁` in `+ p₃ (1 - η₁) β_m I_h`. The exact identity
  `-∇_X H = ocpAdjointRHS` is proved in `hasFDerivAt_ocpHamiltonian_state`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Exact State Gradient of `ocpHamiltonian` (Appendix A.8) -/

/-- Exact Fréchet derivative of `x ↦ ocpHamiltonian ... x p η`: the negative state gradient equals
`ocpAdjointRHS ... x p η` (`Template3.tex:915`, Appendix A.8 with exact partial derivatives). -/
theorem hasFDerivAt_ocpHamiltonian_state
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    HasFDerivAt
      (fun y ↦ ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y p η)
      (innerSL ℝ (-ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
        c₁ c₂ c₃ c₄ c₅ x p η)) x := by
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have hp : ∀ j : Fin 8,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 8) ↦ y j) (e j) x :=
    fun j ↦ (e j).hasFDerivAt
  let h0_712 := (((((hp 7).const_mul ((1 - η 0) * β_m)).fun_add
    ((((hp 1).const_mul β_z).fun_add ((hp 2).const_mul β_h)).const_mul (1 - η 2))).fun_mul
      (hp 0)))
  let h0_71 := ((((hp 7).const_mul ((1 - η 0) * β_m)).fun_add
    ((hp 1).const_mul ((1 - η 2) * β_z))).fun_mul (hp 0))
  let h12 := ((hp 1).const_mul (ω₂ * (1 - η 2) * β_h)).fun_mul (hp 2)
  let h21 := ((hp 2).const_mul (ω₂ * (1 - η 2) * β_h)).fun_mul (hp 1)
  let h20 := ((hp 2).const_mul ((1 - η 2) * β_h)).fun_mul (hp 0)
  let h71_2 := (((((hp 7).const_mul ((1 - η 0) * β_m)).fun_add
    ((hp 1).const_mul ((1 - η 2) * β_z))).const_mul ω₁).fun_mul (hp 2))
  let hmos := ((((hp 1).fun_add (hp 3)).const_mul ((1 - η 0) * α_m)).fun_mul (hp 6))
  let hf0 := (((hasFDerivAt_const Λ x).fun_sub h0_712).fun_sub ((hp 0).const_mul μ))
  let hf1 := ((h0_71.fun_sub h12).fun_sub ((hp 1).const_mul (μ_z + δ_z + μ)))
  let hf2 := ((h20.fun_sub h71_2).fun_sub ((hp 2).const_mul ((1 - η 1) * σ₁ + μ)))
  let hf3 := (((h71_2.fun_add h21).fun_sub ((hp 3).const_mul (ε * δ_z))).fun_sub
    ((hp 3).const_mul ((1 - η 1) * σ₂ + μ_hz + μ)))
  let hf4 := ((((hp 2).const_mul ((1 - η 1) * σ₁)).fun_add
    ((hp 3).const_mul ((1 - η 1) * σ₂))).fun_sub ((hp 4).const_mul (μ_h + μ)))
  let hf5 := ((((hp 1).const_mul δ_z).fun_add ((hp 3).const_mul (ε * δ_z))).fun_sub
    ((hp 5).const_mul μ))
  let hf6 := (((hasFDerivAt_const Λ_m x).fun_sub hmos).fun_sub ((hp 6).const_mul μ_m))
  let hf7 := (hmos.fun_sub ((hp 7).const_mul μ_m))
  let hL := (((((((hp 1).const_mul c₁).fun_add ((hp 2).const_mul c₂)).fun_add
    ((hp 3).const_mul c₃)).fun_add ((hp 7).const_mul c₄)).fun_add
      ((hp 4).const_mul c₅)).fun_add
        (hasFDerivAt_const (d₁ * (η 0) ^ 2 / 2 + d₂ * (η 1) ^ 2 / 2 + d₃ * (η 2) ^ 2 / 2) x))
  let hH := ((((((((hL.fun_add (hf0.const_mul (p 0))).fun_add
    (hf1.const_mul (p 1))).fun_add (hf2.const_mul (p 2))).fun_add
      (hf3.const_mul (p 3))).fun_add (hf4.const_mul (p 4))).fun_add
        (hf5.const_mul (p 5))).fun_add (hf6.const_mul (p 6))).fun_add (hf7.const_mul (p 7)))
  refine (hH.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · rw [ocpHamiltonian_def, ocpLagrangian_def, PiLp.inner_apply, Fin.sum_univ_eight]
    simp only [ocpField_apply_zero, ocpField_apply_one, ocpField_apply_two, ocpField_apply_three,
      ocpField_apply_four, ocpField_apply_five, ocpField_apply_six, ocpField_apply_seven,
      Fin.isValue, RCLike.inner_apply, conj_trivial]
    ring
  · ext v
    rw [innerSL_apply_apply, inner_neg_left, PiLp.inner_apply, Fin.sum_univ_eight]
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul,
      ocpAdjointRHS_def, WithLp.ofLp_toLp, e, EuclideanSpace.coe_proj,
      Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    ring

/-! ### 2. Box-Constrained Hamiltonian Minimization -/

private lemma ocpControlSet_eq_pi_Icc (η₁_max η₂_max η₃_max : ℝ) :
    ocpControlSet η₁_max η₂_max η₃_max =
      {w : Fin 3 → ℝ | ∀ i : Fin 3, w i ∈ Icc (![0, 0, 0] i) (![η₁_max, η₂_max, η₃_max] i)} := by
  ext w
  rw [mem_ocpControlSet_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

private lemma projIcc_zero_eq_min_max {u : ℝ} (hu : 0 ≤ u) (r : ℝ) :
    (Set.projIcc 0 u hu r : ℝ) = min u (max 0 r) := by
  rw [Set.coe_projIcc]
  rcases le_total r 0 with hr0 | hr0
  · simp [hr0, hr0.trans hu, hu]
  · rcases le_total r u with hru | hru <;> simp [hr0, hru, hu]

private lemma ocpHamiltonian_eq_separableQuadObjective
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ : ℝ) {d₁ d₂ d₃ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (x p : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) :
    ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p u =
      Dynamics.separableQuadObjective ![d₁ / 2, d₂ / 2, d₃ / 2]
        ![d₁ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0,
          d₂ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1,
          d₃ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2]
        (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p 0) u := by
  rw [ocpHamiltonian_def, ocpLagrangian_def, PiLp.inner_apply, Fin.sum_univ_eight,
    Dynamics.separableQuadObjective_apply, Fin.sum_univ_three]
  simp only [ocpField_apply_zero, ocpField_apply_one, ocpField_apply_two, ocpField_apply_three,
    ocpField_apply_four, ocpField_apply_five, ocpField_apply_six, ocpField_apply_seven,
    ocpControlUnclamped_apply_zero, ocpControlUnclamped_apply_one, ocpControlUnclamped_apply_two,
    ocpHamiltonian_def, ocpLagrangian_def, PiLp.inner_apply, Fin.sum_univ_eight,
    Pi.zero_apply, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  field_simp [hd₁, hd₂, hd₃]
  ring

private lemma ocpControlFormula_eq_separableQuadMinimizer
    {β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (hη₁ : 0 ≤ η₁_max) (hη₂ : 0 ≤ η₂_max) (hη₃ : 0 ≤ η₃_max)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p =
      Dynamics.separableQuadMinimizer (l := ![0, 0, 0]) (u := ![η₁_max, η₂_max, η₃_max])
        (fun i ↦ by fin_cases i <;> assumption) ![d₁ / 2, d₂ / 2, d₃ / 2]
        ![d₁ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0,
          d₂ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1,
          d₃ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2] := by
  have hlu : ∀ i : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) i ≤ ![η₁_max, η₂_max, η₃_max] i :=
    fun i ↦ by fin_cases i <;> assumption
  change _ = Dynamics.separableQuadMinimizer hlu _ _
  ext i
  fin_cases i
  · change ocpControlFormula _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 =
        Dynamics.separableQuadMinimizer hlu _ _ 0
    rw [ocpControlFormula_apply_zero, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply]
    change _ = (Set.projIcc 0 η₁_max hη₁
      ((d₁ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0) /
        (2 * (d₁ / 2))) : ℝ)
    rw [show (d₁ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0) /
        (2 * (d₁ / 2)) = ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0 by
          field_simp [hd₁],
      projIcc_zero_eq_min_max hη₁]
  · change ocpControlFormula _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 =
        Dynamics.separableQuadMinimizer hlu _ _ 1
    rw [ocpControlFormula_apply_one, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply]
    change _ = (Set.projIcc 0 η₂_max hη₂
      ((d₂ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1) /
        (2 * (d₂ / 2))) : ℝ)
    rw [show (d₂ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1) /
        (2 * (d₂ / 2)) = ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1 by
          field_simp [hd₂],
      projIcc_zero_eq_min_max hη₂]
  · change ocpControlFormula _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 =
        Dynamics.separableQuadMinimizer hlu _ _ 2
    rw [ocpControlFormula_apply_two, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply]
    change _ = (Set.projIcc 0 η₃_max hη₃
      ((d₃ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2) /
        (2 * (d₃ / 2))) : ℝ)
    rw [show (d₃ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2) /
        (2 * (d₃ / 2)) = ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2 by
          field_simp [hd₃],
      projIcc_zero_eq_min_max hη₃]

/-- For nonnegative upper bounds `η_i^max ≥ 0`, the box-projected optimal control law
`ocpControlFormula ... x p` belongs to `ocpControlSet η₁_max η₂_max η₃_max`. -/
theorem ocpControlFormula_mem_ocpControlSet
    {η₁_max η₂_max η₃_max : ℝ} (hη₁ : 0 ≤ η₁_max) (hη₂ : 0 ≤ η₂_max) (hη₃ : 0 ≤ η₃_max)
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p ∈
      ocpControlSet η₁_max η₂_max η₃_max := by
  rw [mem_ocpControlSet_iff]
  simp only [ocpControlFormula_apply_zero, ocpControlFormula_apply_one,
    ocpControlFormula_apply_two]
  refine ⟨⟨le_min hη₁ (le_max_left _ _), min_le_left _ _⟩,
    ⟨le_min hη₂ (le_max_left _ _), min_le_left _ _⟩,
    ⟨le_min hη₃ (le_max_left _ _), min_le_left _ _⟩⟩

/-- Complete pointwise characterization of Hamiltonian minimization on `ocpControlSet` when
`0 < d₁, d₂, d₃` and `0 ≤ η₁_max, η₂_max, η₃_max`. -/
theorem isMinOn_ocpHamiltonian_iff
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ : ℝ)
    {d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hη₁ : 0 ≤ η₁_max) (hη₂ : 0 ≤ η₂_max) (hη₃ : 0 ≤ η₃_max)
    (x p : EuclideanSpace ℝ (Fin 8))
    {u : Fin 3 → ℝ} (hu : u ∈ ocpControlSet η₁_max η₂_max η₃_max) :
    IsMinOn (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p)
      (ocpControlSet η₁_max η₂_max η₃_max) u ↔
      u = ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃
        η₁_max η₂_max η₃_max x p := by
  have hfun : ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p =
      Dynamics.separableQuadObjective ![d₁ / 2, d₂ / 2, d₃ / 2]
        ![d₁ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0,
          d₂ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1,
          d₃ * ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2]
        (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p 0) :=
    funext fun v ↦ ocpHamiltonian_eq_separableQuadObjective
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ hd₁.ne' hd₂.ne' hd₃.ne' x p v
  rw [hfun, ocpControlSet_eq_pi_Icc,
    ocpControlFormula_eq_separableQuadMinimizer hd₁.ne' hd₂.ne' hd₃.ne' hη₁ hη₂ hη₃]
  exact Dynamics.isMinOn_separableQuadObjective_iff
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
    _ ((ocpControlSet_eq_pi_Icc η₁_max η₂_max η₃_max).subset hu)

/-! ### 3. Compactly Supported `C¹` Saturation and Regular Augmented Field (`Fin 9`) -/

private noncomputable def taperC1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -t ^ 3 + t ^ 4 / 2 else 1 / 2 - t

private noncomputable def taperC1Deriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -3 * t ^ 2 + 2 * t ^ 3 else -1

private lemma taperC1Deriv_eq_clamp (t : ℝ) :
    taperC1Deriv t = -3 * (min 1 (max 0 t)) ^ 2 + 2 * (min 1 (max 0 t)) ^ 3 := by
  dsimp only [taperC1Deriv]
  split_ifs with h0 h1
  · rw [max_eq_left h0, min_eq_right zero_le_one]; ring
  · rw [max_eq_right (le_of_not_ge h0), min_eq_right h1]
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

private lemma continuous_taperC1Deriv : Continuous taperC1Deriv := by
  rw [show taperC1Deriv = fun t ↦ -3 * (min 1 (max 0 t)) ^ 2 + 2 * (min 1 (max 0 t)) ^ 3 from
    funext taperC1Deriv_eq_clamp]
  fun_prop

private lemma taperC1Deriv_mem_Icc (t : ℝ) : taperC1Deriv t ∈ Icc (-1) 0 := by
  dsimp only [taperC1Deriv]
  split_ifs with h0 h1
  · exact ⟨by norm_num, le_rfl⟩
  · have ht0 : 0 ≤ t := le_of_not_ge h0
    refine ⟨?_, ?_⟩
    · have h : -3 * t ^ 2 + 2 * t ^ 3 - (-1) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
      nlinarith [sq_nonneg (1 - t), ht0]
    · have h : -3 * t ^ 2 + 2 * t ^ 3 = t ^ 2 * (2 * t - 3) := by ring
      nlinarith [sq_nonneg t, h1]
  · exact ⟨le_rfl, by norm_num⟩

private lemma hasDerivAt_taperC1 (t : ℝ) : HasDerivAt taperC1 (taperC1Deriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : taperC1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦ by simp [taperC1, le_of_lt hs]
    rw [show taperC1Deriv t = 0 by simp [taperC1Deriv, ht0.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show taperC1Deriv 0 = 0 by simp [taperC1Deriv]]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 : ℝ) (c / 2) := lt_min zero_lt_one (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hsc : |s| < c / 2 := lt_of_lt_of_le hs (min_le_right _ _)
    simp only [taperC1, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    split_ifs with hle0 hle1
    · rw [abs_zero]; exact mul_nonneg hc.le (abs_nonneg s)
    · have hs_pos : 0 < s := lt_of_not_ge hle0
      have hs_lt : s < 1 := (abs_lt.mp hs1).2
      have hs2_lt : s ^ 2 ≤ 1 := by nlinarith
      calc |-s ^ 3 + s ^ 4 / 2|
        _ ≤ |-(s ^ 3)| + |s ^ 4 / 2| := abs_add_le _ _
        _ = s ^ 3 + s ^ 4 / 2 := by
            rw [abs_neg, abs_of_nonneg (pow_nonneg hs_pos.le 3),
              abs_of_nonneg (by positivity)]
        _ ≤ 2 * s * s := by
            nlinarith [sq_nonneg s, pow_nonneg hs_pos.le 2,
              show s ^ 3 ≤ s ^ 2 by nlinarith [sq_nonneg s],
              show s ^ 4 ≤ s ^ 2 by nlinarith [sq_nonneg s]]
        _ ≤ c * |s| := by rw [abs_of_pos hs_pos] at hsc ⊢; nlinarith
    · exact False.elim ((lt_of_lt_of_le (abs_lt.mp hs1).2 (le_of_not_ge hle1)).false)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : taperC1 =ᶠ[𝓝 t] fun s : ℝ ↦ -s ^ 3 + s ^ 4 / 2 :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1) fun s hs ↦ by
          simp [taperC1, not_le.mpr hs.1, hs.2.le]
      rw [show taperC1Deriv t = -3 * t ^ 2 + 2 * t ^ 3 by
        simp [taperC1Deriv, not_le.mpr ht0, ht1.le]]
      have hd := ((hasDerivAt_pow 3 t).neg).add ((hasDerivAt_pow 4 t).div_const 2)
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq hev
      norm_num; ring
    · rw [show taperC1Deriv 1 = -1 by simp [taperC1Deriv]; norm_num]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min (1 : ℝ) (c / 2) := lt_min zero_lt_one (half_pos hc)
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs1 : |s - 1| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
      have hsc : |s - 1| < c / 2 := lt_of_lt_of_le hs (min_le_right _ _)
      have hs_pos : 0 < s := by linarith [(abs_lt.mp hs1).1]
      simp only [taperC1, show ¬(1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, le_rfl,
        not_le.mpr hs_pos, smul_eq_mul, Real.norm_eq_abs]
      split_ifs with hle1
      · have hid : (-s ^ 3 + s ^ 4 / 2) - (-1 ^ 3 + 1 ^ 4 / 2) - (s - 1) * -1 =
            (s - 1) ^ 3 + (s - 1) ^ 4 / 2 := by ring
        rw [hid]
        calc |(s - 1) ^ 3 + (s - 1) ^ 4 / 2|
          _ ≤ |(s - 1) ^ 3| + |(s - 1) ^ 4 / 2| := abs_add_le _ _
          _ = |s - 1| ^ 3 + |s - 1| ^ 4 / 2 := by
              rw [abs_pow, abs_div, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
          _ ≤ 2 * |s - 1| * |s - 1| := by
              have ha := abs_nonneg (s - 1)
              have ha2 : |s - 1| ^ 2 ≤ |s - 1| := by nlinarith
              nlinarith [pow_nonneg ha 2]
          _ ≤ c * |s - 1| := by nlinarith [abs_nonneg (s - 1)]
      · have hz : (1 / 2 - s) - (-1 ^ 3 + 1 ^ 4 / 2) - (s - 1) * -1 = 0 := by ring
        rw [hz, abs_zero]
        exact mul_nonneg hc.le (abs_nonneg _)
    · have hev : taperC1 =ᶠ[𝓝 t] fun s : ℝ ↦ 1 / 2 - s :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs ↦ by
          have hs1 : 1 < s := hs
          have hs0 : 0 < s := zero_lt_one.trans hs1
          simp [taperC1, not_le.mpr hs0, not_le.mpr hs1]
      rw [show taperC1Deriv t = -1 by
        simp [taperC1Deriv, not_le.mpr (zero_lt_one.trans ht1), not_le.mpr ht1]]
      have hd := (hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id' t)
      refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma contDiff_taperC1 : ContDiff ℝ 1 taperC1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_taperC1 t).differentiableAt, ?_⟩
  have hderiv : deriv taperC1 = taperC1Deriv := funext fun t ↦ (hasDerivAt_taperC1 t).deriv
  rw [hderiv]
  exact continuous_taperC1Deriv

private noncomputable def satC1 (B s : ℝ) : ℝ :=
  s + taperC1 (s - B) - taperC1 (-B - s)

private noncomputable def satC1Deriv (B s : ℝ) : ℝ :=
  1 + taperC1Deriv (s - B) + taperC1Deriv (-B - s)

private lemma hasDerivAt_satC1 (B s : ℝ) :
    HasDerivAt (satC1 B) (satC1Deriv B s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ taperC1 (x - B)) (taperC1Deriv (s - B)) s := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_taperC1 (s - B)).comp s ((hasDerivAt_id' s).sub_const B)
  have h2 : HasDerivAt (fun x : ℝ ↦ taperC1 (-B - x)) (-taperC1Deriv (-B - s)) s := by
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
      (hasDerivAt_taperC1 (-B - s)).comp s ((hasDerivAt_const s (-B)).sub (hasDerivAt_id' s))
  exact (((hasDerivAt_id' s).add h1).sub h2).congr_deriv (by simp [satC1Deriv, sub_neg_eq_add])

private lemma contDiff_satC1 (B : ℝ) : ContDiff ℝ 1 (satC1 B) := by
  change ContDiff ℝ 1 fun s ↦ s + taperC1 (s - B) - taperC1 (-B - s)
  exact (contDiff_id.add (contDiff_taperC1.comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_taperC1.comp (contDiff_const.sub contDiff_id))

private lemma satC1_eq_self {B s : ℝ} (hs : |s| ≤ B) : satC1 B s = s := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  simp [satC1, taperC1, show s - B ≤ 0 by linarith, show -B - s ≤ 0 by linarith]

private lemma add_taperC1_mem_Icc {t : ℝ} (ht : 0 ≤ t) : t + taperC1 t ∈ Icc 0 (1 / 2) := by
  dsimp only [taperC1]
  split_ifs with h0 h1
  · have ht0 : t = 0 := le_antisymm h0 ht
    simp [ht0]
  · refine ⟨?_, ?_⟩
    · have hid : t + (-t ^ 3 + t ^ 4 / 2) = t * (1 - t ^ 2 + t ^ 3 / 2) := by ring
      rw [hid]
      refine mul_nonneg ht ?_
      nlinarith [sq_nonneg t, pow_nonneg ht 3]
    · have hid : 1 / 2 - (t + (-t ^ 3 + t ^ 4 / 2)) = (1 - t) ^ 3 * ((1 + t) / 2) := by ring
      linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) 3) (by linarith : 0 ≤ (1 + t) / 2)]
  · norm_num

private lemma abs_satC1_le {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : |satC1 B s| ≤ B + 1 := by
  rcases le_total s (-B) with hs1 | hs1
  · have hsb : s - B ≤ 0 := by linarith
    have hmem := add_taperC1_mem_Icc (show 0 ≤ -B - s by linarith)
    have hval : satC1 B s = -B - (-B - s + taperC1 (-B - s)) := by
      simp [satC1, taperC1, hsb]; ring
    rw [hval, abs_le]
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · rcases le_total s B with hs2 | hs2
    · rw [satC1_eq_self (abs_le.mpr ⟨hs1, hs2⟩)]
      exact (abs_le.mpr ⟨hs1, hs2⟩).trans (by linarith)
    · have hsb : -B - s ≤ 0 := by linarith
      have hmem := add_taperC1_mem_Icc (show 0 ≤ s - B by linarith)
      have hval : satC1 B s = B + (s - B + taperC1 (s - B)) := by
        simp [satC1, taperC1, hsb]; ring
      rw [hval, abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma abs_satC1Deriv_le_one {B : ℝ} (hB : 0 < B) (s : ℝ) : |satC1Deriv B s| ≤ 1 := by
  have hm1 := taperC1Deriv_mem_Icc (s - B)
  have hm2 := taperC1Deriv_mem_Icc (-B - s)
  have hzero : taperC1Deriv (s - B) = 0 ∨ taperC1Deriv (-B - s) = 0 := by
    by_cases h : s - B ≤ 0
    · exact Or.inl (by simp [taperC1Deriv, h])
    · exact Or.inr (by simp [taperC1Deriv, show -B - s ≤ 0 by linarith])
  dsimp only [satC1Deriv]
  rw [abs_le]
  rcases hzero with hz | hz <;> rw [hz] <;> constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]

private noncomputable def proj8L : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 8 ↦ x i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp] private lemma proj8L_apply (x : EuclideanSpace ℝ (Fin 9)) (i : Fin 8) :
    proj8L x i = x i.castSucc := rfl

private noncomputable def augVec (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, z]

private lemma proj8L_augVec (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    proj8L (augVec y z) = y := by
  ext i
  fin_cases i <;> rfl

@[simp] private lemma augVec_apply_castSucc (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) (i : Fin 8) :
    augVec y z i.castSucc = y i := by
  fin_cases i <;> rfl

@[simp] private lemma augVec_apply_last (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    augVec y z 8 = z := rfl

@[simp] private lemma augVec_apply_finLast (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    augVec y z (Fin.last 8) = z := rfl

private lemma inner_augVec (y₁ y₂ : EuclideanSpace ℝ (Fin 8)) (z₁ z₂ : ℝ) :
    inner ℝ (augVec y₁ z₁) (augVec y₂ z₂) = inner ℝ y₁ y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [augVec_apply_castSucc, augVec_apply_finLast, RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def augVecL :
    EuclideanSpace ℝ (Fin 8) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ augVec p.1 p.2
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp [augVec]
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp [augVec] }

@[simp] private lemma augVecL_apply (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    augVecL (y, z) = augVec y z := rfl

private noncomputable def augVecLeftL :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  augVecL.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 8)) ℝ)

private noncomputable def augVecRightL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  augVecL.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 8)) ℝ)

private lemma augVec_eq_add_L (y : EuclideanSpace ℝ (Fin 8)) (z : ℝ) :
    augVec y z = augVecLeftL y + augVecRightL z := by
  ext i; fin_cases i <;> simp [augVecLeftL, augVecRightL, augVecL, augVec]

private noncomputable def clampSat8 (B : ℝ) (x : EuclideanSpace ℝ (Fin 9)) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 ↦ satC1 B (x i.castSucc))

private lemma clampSat8_mem_boxCube {B : ℝ} (hB : 0 ≤ B) (x : EuclideanSpace ℝ (Fin 9)) :
    clampSat8 B x ∈ ODE.boxCube (Fin 8) (-(B + 1)) (B + 1) := fun i ↦
  abs_le.mp (abs_satC1_le hB (x i.castSucc))

private lemma contDiff_clampSat8 (B : ℝ) : ContDiff ℝ 1 (clampSat8 B) := by
  refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact (contDiff_satC1 B).comp (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff

private lemma norm_fderiv_clampSat8_le_one {B : ℝ} (hB : 0 < B)
    (x : EuclideanSpace ℝ (Fin 9)) : ‖fderiv ℝ (clampSat8 B) x‖ ≤ 1 := by
  let Lx : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          WithLp.toLp 2 (fun i : Fin 8 ↦ satC1Deriv B (x i.castSucc) * v i.castSucc)
        map_add' := fun _ _ ↦ by ext i; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext i; simp; ring }
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 9) ↦ fun i : Fin 8 ↦
      satC1 B (y i.castSucc)) (ContinuousLinearMap.pi fun i ↦
        (satC1Deriv B (x i.castSucc)) • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) x := by
    rw [hasFDerivAt_pi]
    intro i
    refine ((hasDerivAt_satC1 B (x i.castSucc)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hfd : HasFDerivAt (clampSat8 B) Lx x := by
    refine ((EuclideanSpace.equiv (Fin 8) ℝ).symm.hasFDerivAt.comp x hpi).congr_fderiv ?_
    ext v i
    simp [Lx, ContinuousLinearMap.comp_apply]
  rw [hfd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin 8, (Lx v i) ^ 2 ≤ (v i.castSucc) ^ 2 := fun i ↦ by
    change (satC1Deriv B (x i.castSucc) * v i.castSucc) ^ 2 ≤ (v i.castSucc) ^ 2
    have hbd := abs_satC1Deriv_le_one hB (x i.castSucc)
    have hbd2 : |satC1Deriv B (x i.castSucc)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (satC1Deriv B (x i.castSucc))]
    rw [mul_pow, ← sq_abs (satC1Deriv B (x i.castSucc))]
    nlinarith [sq_nonneg (v i.castSucc)]
  calc ∑ i : Fin 8, (Lx v i) ^ 2
    _ ≤ ∑ i : Fin 8, (v i.castSucc) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ ≤ (∑ i : Fin 8, (v i.castSucc) ^ 2) + (v 8) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ j : Fin 9, (v j) ^ 2 := (Fin.sum_univ_castSucc (fun j ↦ (v j) ^ 2)).symm

private lemma clampSat8_eqOn_ball {B : ℝ} (x : EuclideanSpace ℝ (Fin 9))
    (hx : ∀ i : Fin 8, |x i.castSucc| < B) :
    clampSat8 B =ᶠ[𝓝 x] proj8L := by
  let S : Set (EuclideanSpace ℝ (Fin 9)) := ⋂ i : Fin 8, {y | |y i.castSucc| < B}
  have hS_open : IsOpen S := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous.abs) continuous_const
  have hxS : x ∈ S := mem_iInter.mpr hx
  refine Filter.eventually_of_mem (hS_open.mem_nhds hxS) fun y hy ↦ ?_
  ext i
  exact satC1_eq_self ((mem_iInter.mp hy i).le)

private lemma isCompact_boxCube_fin8_pmp (l u : ℝ) : IsCompact (ODE.boxCube (Fin 8) l u) := by
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 8) l u) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨3 * max |l| |u|, fun x hx ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin 8, (x i) ^ 2 ≤ ∑ _i : Fin 8, (max |l| |u|) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2
      · linarith [(hx i).1, neg_abs_le l, le_max_left |l| |u|]
      · linarith [(hx i).2, le_abs_self u, le_max_right |l| |u|]
  have hsum : (∑ _i : Fin 8, (max |l| |u|) ^ 2) = 8 * (max |l| |u|) ^ 2 := by simp
  nlinarith [sq_nonneg (max |l| |u|)]

private lemma isRegularControlField_augOCP
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ η₁_max η₂_max η₃_max B : ℝ) (hB : 0 < B) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField
      (fun p : EuclideanSpace ℝ (Fin 9) ×
          {u : Fin 3 → ℝ // u ∈ ocpControlSet η₁_max η₂_max η₃_max} ↦
        augVec
          (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            (clampSat8 B p.1) p.2.1)
          (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (clampSat8 B p.1) p.2.1))
      M L := by
  let U_box := {u : Fin 3 → ℝ // u ∈ ocpControlSet η₁_max η₂_max η₃_max}
  let F_raw : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 9) := fun q ↦
    augVec
      (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m q.1 q.2)
      (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ q.1 q.2)
  let f_aug : EuclideanSpace ℝ (Fin 9) × U_box → EuclideanSpace ℝ (Fin 9) := fun p ↦
    F_raw (clampSat8 B p.1, p.2.1)
  have hF_raw_cd : ∀ n : WithTop ℕ∞, ContDiff ℝ n F_raw := fun n ↦
    augVecL.contDiff.comp
      ((contDiff_ocpField_uncurry Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε
        Λ_m α_m μ_m).prodMk
        (contDiff_ocpLagrangian_uncurry c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃))
  have hF_raw_cont : Continuous F_raw := (hF_raw_cd ⊤).continuous
  have hclamp_cont : Continuous (clampSat8 B) := (contDiff_clampSat8 B).continuous
  have hf_cont : Continuous f_aug :=
    hF_raw_cont.comp ((hclamp_cont.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hf_cd1 : ∀ u : U_box, ContDiff ℝ 1 (fun x ↦ f_aug (x, u)) := fun u ↦ by
    change ContDiff ℝ 1 fun x ↦ F_raw (clampSat8 B x, u.1)
    exact ((hF_raw_cd 1).comp (contDiff_id.prodMk (contDiff_const (c := u.1)))).comp
      (contDiff_clampSat8 B)
  have hF_diff : ∀ z w, DifferentiableAt ℝ (fun y ↦ F_raw (y, w)) z := fun z w ↦
    (((hF_raw_cd 1).comp (contDiff_id.prodMk (contDiff_const (c := w)))).differentiable
      one_ne_zero) z
  have hclamp_diff : Differentiable ℝ (clampSat8 B) :=
    (contDiff_clampSat8 B).differentiable one_ne_zero
  have hchain : ∀ x u,
      fderiv ℝ (fun y ↦ f_aug (y, u)) x =
        (fderiv ℝ (fun z ↦ F_raw (z, u.1)) (clampSat8 B x)).comp (fderiv ℝ (clampSat8 B) x) :=
    fun x u ↦ fderiv_comp x (hF_diff (clampSat8 B x) u.1) (hclamp_diff x)
  have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞)
      (Function.uncurry fun (p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ)) y ↦ F_raw (y, p.2)) :=
    (hF_raw_cd 2).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hcont_fd_raw : Continuous
      (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦ fderiv ℝ (fun y ↦ F_raw (y, p.2)) p.1) :=
    contDiff_zero.mp (ContDiff.fderiv hcd2 (contDiff_fst (n := 0)) (by decide))
  have hcont_fd_clamp : Continuous (fderiv ℝ (clampSat8 B)) :=
    (contDiff_clampSat8 B).continuous_fderiv one_ne_zero
  have hcont_fd : Continuous (fun p : EuclideanSpace ℝ (Fin 9) × U_box ↦
      fderiv ℝ (fun x ↦ f_aug (x, p.2)) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 9) × U_box ↦
        fderiv ℝ (fun x ↦ f_aug (x, p.2)) p.1) =
        fun p ↦ (fderiv ℝ (fun z ↦ F_raw (z, p.2.1)) (clampSat8 B p.1)).comp
          (fderiv ℝ (clampSat8 B) p.1) :=
      funext fun p ↦ hchain p.1 p.2
    rw [heq]
    exact (hcont_fd_raw.comp ((hclamp_cont.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).clm_comp
      (hcont_fd_clamp.comp continuous_fst)
  let K_prod : Set (EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ)) :=
    ODE.boxCube (Fin 8) (-(B + 1)) (B + 1) ×ˢ ocpControlSet η₁_max η₂_max η₃_max
  have hK_comp : IsCompact K_prod :=
    (isCompact_boxCube_fin8_pmp (-(B + 1)) (B + 1)).prod
      (isCompact_ocpControlSet η₁_max η₂_max η₃_max)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hF_raw_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn hcont_fd_raw.continuousOn
  refine ⟨max M₀ 0, max L₀ 0, (Dynamics.isRegularControlField_iff _ _ _).mpr
    ⟨le_max_right _ _, le_max_right _ _, hf_cont, hf_cd1, hcont_fd, ?_, ?_⟩⟩
  · intro x u
    have hmem : (clampSat8 B x, u.1) ∈ K_prod := ⟨clampSat8_mem_boxCube hB.le x, u.2⟩
    exact (hM₀ _ hmem).trans (le_max_left M₀ 0)
  · intro x u
    have hmem : (clampSat8 B x, u.1) ∈ K_prod := ⟨clampSat8_mem_boxCube hB.le x, u.2⟩
    rw [hchain x u]
    calc ‖(fderiv ℝ (fun z ↦ F_raw (z, u.1)) (clampSat8 B x)).comp (fderiv ℝ (clampSat8 B) x)‖
      _ ≤ ‖fderiv ℝ (fun z ↦ F_raw (z, u.1)) (clampSat8 B x)‖ * ‖fderiv ℝ (clampSat8 B) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max L₀ 0 * 1 := mul_le_mul ((hL₀ _ hmem).trans (le_max_left L₀ 0))
          (norm_fderiv_clampSat8_le_one hB x) (norm_nonneg _) (le_max_right L₀ 0)
      _ = max L₀ 0 := mul_one _

/-! ### 4. Pontryagin Maximum Principle -/

private lemma augVec_add_intervalIntegral
    (x₀ : EuclideanSpace ℝ (Fin 8)) {t : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 8)} (hF : IntervalIntegrable F volume 0 t)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t) :
    augVec (x₀ + ∫ s in (0 : ℝ)..t, F s) (∫ s in (0 : ℝ)..t, g s) =
      augVec x₀ 0 + ∫ s in (0 : ℝ)..t, augVec (F s) (g s) := by
  have haug_int : IntervalIntegrable (fun s ↦ augVec (F s) (g s)) volume 0 t := by
    simp_rw [augVec_eq_add_L]
    exact ⟨(augVecLeftL.integrable_comp hF.1).add (augVecRightL.integrable_comp hg.1),
      (augVecLeftL.integrable_comp hF.2).add (augVecRightL.integrable_comp hg.2)⟩
  ext j
  have hproj_aug := (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm haug_int
  simp only [EuclideanSpace.coe_proj, PiLp.add_apply] at hproj_aug ⊢
  rw [← hproj_aug]
  fin_cases j
  · have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h0
    simpa [augVec] using congrArg (x₀ 0 + ·) h0.symm
  · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h1
    simpa [augVec] using congrArg (x₀ 1 + ·) h1.symm
  · have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h2
    simpa [augVec] using congrArg (x₀ 2 + ·) h2.symm
  · have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h3
    simpa [augVec] using congrArg (x₀ 3 + ·) h3.symm
  · have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h4
    simpa [augVec] using congrArg (x₀ 4 + ·) h4.symm
  · have h5 := (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h5
    simpa [augVec] using congrArg (x₀ 5 + ·) h5.symm
  · have h6 := (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h6
    simpa [augVec] using congrArg (x₀ 6 + ·) h6.symm
  · have h7 := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).intervalIntegral_comp_comm hF
    simp only [EuclideanSpace.coe_proj] at h7
    simpa [augVec] using congrArg (x₀ 7 + ·) h7.symm
  · simp [augVec]

private lemma controlTraj_augOCP_eq
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T η₁_max η₂_max η₃_max B M L : ℝ}
    (hT : 0 ≤ T) (hΛμ : 0 ≤ Λ / μ) (hB : 3 * max (Λ / μ) (Λ_m / μ_m) < B)
    {f_aug : EuclideanSpace ℝ (Fin 9) ×
        {u : Fin 3 → ℝ // u ∈ ocpControlSet η₁_max η₂_max η₃_max} → EuclideanSpace ℝ (Fin 9)}
    (hf_eq : ∀ p, f_aug p = augVec
      (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        (clampSat8 B p.1) p.2.1)
      (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (clampSat8 B p.1) p.2.1))
    (hf_reg : Dynamics.IsRegularControlField f_aug M L)
    {X₀ : EuclideanSpace ℝ (Fin 8)}
    {η : ℝ → Fin 3 → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η)
    (hX : IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X)
    (hX_omega : ∀ t ∈ Icc 0 T, X t ∈ coinfOmega Λ μ Λ_m μ_m)
    {u : Dynamics.EkelandControl 0 T {u : Fin 3 → ℝ // u ∈ ocpControlSet η₁_max η₂_max η₃_max}}
    (hu_ae : (fun t ↦ (u.rep t).1) =ᵐ[volume.restrict (Icc 0 T)] η) :
    ∀ t ∈ Icc 0 T,
      Dynamics.controlTraj hf_reg hT (augVec X₀ 0) u t =
        augVec (X t) (∫ s in (0 : ℝ)..t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) := by
  obtain ⟨hX_ac, -, hX_int⟩ := isOCPSolution_iff.mp hX
  have hX_cont : ContinuousOn X (Icc 0 T) := uIcc_of_le hT ▸ hX_ac.continuousOn
  have hL_int : IntervalIntegrable
      (fun s ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) volume 0 T :=
    intervalIntegrable_ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ hT hX_cont hη
  have hF_int : IntervalIntegrable
      (fun s ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s))
      volume 0 T := by
    have hF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦
        ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m p.1 p.2) :=
      (contDiff_ocpField_uncurry (n := ⊤) ..).continuous
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    obtain ⟨hη_meas, hη_mem⟩ := isAdmissibleControl_iff.mp hη
    obtain ⟨R_X, hR_X⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
    have hK_comp := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 8)) (max R_X 0)).prod
      (isCompact_ocpControlSet η₁_max η₂_max η₃_max)
    obtain ⟨M_F, hM_F⟩ := hK_comp.exists_bound_of_continuousOn hF_cont.continuousOn
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M_F 0)).mono'
      (hF_cont.comp_aestronglyMeasurable
        ((hX_cont.aestronglyMeasurable measurableSet_Icc).prodMk hη_meas))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    have hxs : X s ∈ closedBall 0 (max R_X 0) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hR_X s hs).trans (le_max_left R_X 0)
    exact (hM_F (X s, η s) ⟨hxs, hη_mem s hs⟩).trans (le_max_left M_F 0)
  let X_aug : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦
    augVec (X t) (∫ s in (0 : ℝ)..t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s))
  have hX_aug_cont : ContinuousOn X_aug (Icc 0 T) := by
    have hI_cont : ContinuousOn
        (fun t ↦ ∫ s in (0 : ℝ)..t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s))
        (Icc 0 T) :=
      uIcc_of_le hT ▸ (intervalIntegral.continuousOn_primitive_interval' hL_int left_mem_uIcc)
    exact augVecL.continuous.comp_continuousOn (hX_cont.prodMk hI_cont)
  have hclamp_eq : ∀ s ∈ Icc 0 T, clampSat8 B (X_aug s) = X s := fun s hs ↦ by
    have hnorm : ‖X s‖ < B := (norm_le_of_mem_coinfOmega hΛμ (hX_omega s hs)).trans_lt hB
    ext i
    change satC1 B ((X_aug s) i.castSucc) = X s i
    have hcoord : (X_aug s) i.castSucc = X s i := by fin_cases i <;> rfl
    rw [hcoord]
    exact satC1_eq_self (((PiLp.norm_apply_le (X s) i).trans_lt hnorm).le)
  have hsol : ∀ t ∈ Icc 0 T,
      X_aug t = augVec X₀ 0 + ∫ s in (0 : ℝ)..t, f_aug (X_aug s, u.rep s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hF_t : IntervalIntegrable
        (fun s ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          (X s) (η s)) volume 0 t :=
      hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht))
    have hL_t : IntervalIntegrable
        (fun s ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) volume 0 t :=
      hL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht))
    have heq_on_t : (fun s ↦ f_aug (X_aug s, u.rep s)) =ᵐ[volume.restrict (Ioc 0 t)]
        fun s ↦ augVec
          (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s))
          (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) := by
      have hres := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hu_ae
      filter_upwards [hres, ae_restrict_mem measurableSet_Ioc] with s hsu hs
      rw [hf_eq, hclamp_eq s (hsub (Ioc_subset_Icc_self hs)), hsu]
    have hint_eq : (∫ s in (0 : ℝ)..t, f_aug (X_aug s, u.rep s)) =
        ∫ s in (0 : ℝ)..t, augVec
          (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s))
          (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      exact (ae_restrict_iff' measurableSet_Ioc).mp heq_on_t
    calc X_aug t
      _ = augVec (X₀ + ∫ s in (0 : ℝ)..t,
            ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s))
            (∫ s in (0 : ℝ)..t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) := by
          dsimp only [X_aug]; rw [hX_int t ht]
      _ = augVec X₀ 0 + ∫ s in (0 : ℝ)..t, augVec
            (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s))
            (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X s) (η s)) :=
          augVec_add_intervalIntegral X₀ hF_t hL_t
      _ = augVec X₀ 0 + ∫ s in (0 : ℝ)..t, f_aug (X_aug s, u.rep s) := by rw [hint_eq]
  exact fun t ht ↦
    (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg hT hX_aug_cont hsol ht).symm

/-- **Pontryagin Maximum Principle for the eight-compartment HIV/ZIKV optimal control problem**
(`\label{Prop-OCP-2}`, Appendix A.8): for any admissible optimal pair
`(η_star, X_star)` on `[0, T]` (`0 < T`), there exists an absolutely continuous costate trajectory
`p : ℝ → EuclideanSpace ℝ (Fin 8)` vanishing at `T` (`p T = 0`), satisfying the backward integral
and a.e. differential adjoint equations `dp/dt = ocpAdjointRHS ... (X_star t) (p t) (η_star t)`,
and characterizing `η_star` a.e. as the unique box-projected minimizer `ocpControlFormula` of
`ocpHamiltonian`. -/
theorem ocp_pontryagin_necessary_condition
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T η₁_max η₂_max η₃_max : ℝ}
    (hT : 0 < T) (hη₁_le : η₁_max ≤ 1) (hη₂_le : η₂_max ≤ 1) (hη₃_le : η₃_max ≤ 1)
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ)
    (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ coinfOmega Λ μ Λ_m μ_m)
    {η_star : ℝ → Fin 3 → ℝ} {X_star : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hη_star : IsAdmissibleControl T η₁_max η₂_max η₃_max η_star)
    (hX_star : IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      T X₀ η_star X_star)
    (hopt : ∀ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl T η₁_max η₂_max η₃_max η →
      IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X →
      ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X_star η_star ≤
        ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 8),
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = 0 ∧
      (∀ t ∈ Icc 0 T,
        p t = -∫ s in t..T,
          ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
            c₁ c₂ c₃ c₄ c₅ (X_star s) (p s) (η_star s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p
          (ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
            c₁ c₂ c₃ c₄ c₅ (X_star t) (p t) (η_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        η_star t = ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃
          η₁_max η₂_max η₃_max (X_star t) (p t) ∧
        IsMinOn
          (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star t) (p t))
          (ocpControlSet η₁_max η₂_max η₃_max) (η_star t)) := by
  classical
  obtain ⟨hη_meas, hη_mem⟩ := isAdmissibleControl_iff.mp hη_star
  have hη_mem0 := mem_ocpControlSet_iff.mp (hη_mem 0 ⟨le_rfl, hT.le⟩)
  have hη₁_nonneg : 0 ≤ η₁_max := hη_mem0.1.1.trans hη_mem0.1.2
  have hη₂_nonneg : 0 ≤ η₂_max := hη_mem0.2.1.1.trans hη_mem0.2.1.2
  have hη₃_nonneg : 0 ≤ η₃_max := hη_mem0.2.2.1.trans hη_mem0.2.2.2
  obtain ⟨X_inv, hX_inv, hX_inv_omega, -, hX_uniq⟩ := existsUnique_isOCPSolution hT.le
    hη₁_le hη₂_le hη₃_le hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε
    hΛ_m hα_m hμ_m hX₀ hη_star
  have hX_star_omega : ∀ t ∈ Icc 0 T, X_star t ∈ coinfOmega Λ μ Λ_m μ_m := fun t ht ↦
    (hX_uniq X_star hX_star ht).symm ▸ hX_inv_omega t ht
  let U_box := {u : Fin 3 → ℝ // u ∈ ocpControlSet η₁_max η₂_max η₃_max}
  let u₀ : U_box := ⟨η_star 0, hη_mem 0 ⟨le_rfl, hT.le⟩⟩
  let u_fun : ℝ → U_box := fun t ↦
    if h : η_star t ∈ ocpControlSet η₁_max η₂_max η₃_max then ⟨η_star t, h⟩ else u₀
  have hu_fun_val : (fun t ↦ (u_fun t).1) =ᵐ[volume.restrict (Icc 0 T)] η_star :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      dsimp only [u_fun]
      split_ifs with h
      · rfl
      · exact absurd (hη_mem t ht) h
  have hu_fun_aem : AEMeasurable u_fun (volume.restrict (Icc 0 T)) :=
    ((hη_meas.congr hu_fun_val.symm).aemeasurable).subtype_mk
  let u_star : Dynamics.EkelandControl 0 T U_box :=
    Dynamics.EkelandControl.mk u_fun hu_fun_aem.aestronglyMeasurable
  have hu_star_ae : (fun t ↦ (u_star.rep t).1) =ᵐ[volume.restrict (Icc 0 T)] η_star :=
    Filter.EventuallyEq.trans
      (by
        filter_upwards [Dynamics.EkelandControl.rep_mk_ae u_fun hu_fun_aem.aestronglyMeasurable]
          with t ht
        exact congrArg Subtype.val ht)
      hu_fun_val
  let B : ℝ := 3 * max (Λ / μ) (Λ_m / μ_m) + 1
  have hΛμ : 0 ≤ Λ / μ := div_nonneg hΛ.le hμ.le
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_lt : 3 * max (Λ / μ) (Λ_m / μ_m) < B := by dsimp only [B]; linarith
  let f_aug : EuclideanSpace ℝ (Fin 9) × U_box → EuclideanSpace ℝ (Fin 9) := fun p ↦
    augVec
      (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        (clampSat8 B p.1) p.2.1)
      (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (clampSat8 B p.1) p.2.1)
  obtain ⟨M, L, hf_reg⟩ := isRegularControlField_augOCP
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ η₁_max η₂_max η₃_max B hB_pos
  let x₀_aug : EuclideanSpace ℝ (Fin 9) := augVec X₀ 0
  let x_aug := Dynamics.controlTraj hf_reg hT.le x₀_aug u_star
  have hx_aug_eq : ∀ t ∈ Icc 0 T, x_aug t = augVec (X_star t)
      (∫ s in (0 : ℝ)..t, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star s) (η_star s)) :=
    controlTraj_augOCP_eq hT.le hΛμ hB_lt (fun _ ↦ rfl) hf_reg hη_star hX_star hX_star_omega
      hu_star_ae
  let e₈ : EuclideanSpace ℝ (Fin 9) := EuclideanSpace.single 8 1
  obtain ⟨q, hq_ac, hq_T, hq_int, hq_deriv, -⟩ :=
    Dynamics.existsUnique_controlAdjoint hf_reg hT.le x₀_aug u_star e₈
  have hq_cont : ContinuousOn q (Icc 0 T) := uIcc_of_le hT.le ▸ hq_ac.continuousOn
  have hint_adj_all : IntervalIntegrable
      (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s))
      volume 0 T := by
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint hT.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_reg hT.le x₀_aug u_star)
      (Dynamics.integrableOn_norm_controlJacobian hf_reg hT.le x₀_aug u_star)
      (integrableOn_zero (μ := volume))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((hcar.integrableOn_comp hq_cont).neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)
  have hA_on_traj : ∀ s ∈ Icc 0 T,
      let ηs := (u_star.rep s).1
      let dF := fderiv ℝ (fun y ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε
        Λ_m α_m μ_m y ηs) (X_star s)
      let dL := fderiv ℝ (fun y ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y ηs) (X_star s)
      ∀ (δx : EuclideanSpace ℝ (Fin 8)) (δz : ℝ),
        Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s (augVec δx δz) =
          augVec (dF δx) (dL δx) := fun s hs ↦ by
    intro ηs dF dL δx δz
    have hnorm : ‖X_star s‖ < B :=
      (norm_le_of_mem_coinfOmega hΛμ (hX_star_omega s hs)).trans_lt hB_lt
    have hball : ∀ i : Fin 8, |(x_aug s) i.castSucc| < B := fun i ↦ by
      rw [hx_aug_eq s hs]
      have hcoord : (augVec (X_star s)
          (∫ r in (0 : ℝ)..s, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star r) (η_star r)))
          i.castSucc = X_star s i := by fin_cases i <;> rfl
      rw [hcoord]
      exact (PiLp.norm_apply_le (X_star s) i).trans_lt hnorm
    have hev_eq : (fun y ↦ f_aug (y, u_star.rep s)) =ᶠ[𝓝 (x_aug s)]
        fun y ↦ augVec
          (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (proj8L y) ηs)
          (ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (proj8L y) ηs) := by
      filter_upwards [clampSat8_eqOn_ball (x_aug s) hball] with y hy
      dsimp only [f_aug, ηs]
      rw [hy]
    have hF_at : HasFDerivAt
        (fun y ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m y ηs)
        dF (X_star s) :=
      (((contDiff_ocpField_uncurry (n := 1) ..).comp
        (contDiff_id.prodMk (contDiff_const (c := ηs)))).differentiable
          one_ne_zero (X_star s)).hasFDerivAt
    have hL_at : HasFDerivAt
        (fun y ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y ηs) dL (X_star s) :=
      (((contDiff_ocpLagrangian_uncurry (n := 1) c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃).comp
        (contDiff_id.prodMk (contDiff_const (c := ηs)))).differentiable
          one_ne_zero (X_star s)).hasFDerivAt
    have hproj_eq : proj8L (x_aug s) = X_star s := by
      rw [hx_aug_eq s hs, proj8L_augVec]
    have haug_at : HasFDerivAt (fun y ↦ f_aug (y, u_star.rep s))
        (augVecL.comp ((dF.comp proj8L).prod (dL.comp proj8L))) (x_aug s) := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_eq
      exact augVecL.hasFDerivAt.comp (x_aug s)
        ((hproj_eq ▸ hF_at).comp (x_aug s) proj8L.hasFDerivAt |>.prodMk
          ((hproj_eq ▸ hL_at).comp (x_aug s) proj8L.hasFDerivAt))
    rw [Dynamics.controlJacobian_def, haug_at.fderiv]
    simp [proj8L_augVec, augVecL_apply]
  have hq8_eq : ∀ t ∈ Icc 0 T, q t 8 = 1 := fun t ht ↦ by
    have he₈_aug : e₈ = augVec 0 1 := by ext j; fin_cases j <;> simp [e₈, augVec]
    have hA8 : ∀ s ∈ Icc 0 T,
        ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) 8 = 0 :=
      fun s hs ↦ by
      have h1 : ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) 8 =
          inner ℝ ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) e₈ := by
        rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      rw [h1, ContinuousLinearMap.adjoint_inner_left, he₈_aug, hA_on_traj s hs 0 1,
        map_zero, map_zero]
      change inner ℝ (q s) (augVec 0 0) = 0
      rw [show (augVec 0 0 : EuclideanSpace ℝ (Fin 9)) = 0 by ext j; fin_cases j <;> rfl,
        inner_zero_right]
    have hint_adj := hint_adj_all.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ ht) right_mem_uIcc)
    have hproj8 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 9)) (hq_int t ht)
    simp only [map_add, EuclideanSpace.coe_proj,
      ← (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 9)).intervalIntegral_comp_comm hint_adj] at hproj8
    have he8_val : e₈ 8 = 1 := by simp [e₈]
    have hint0 : (∫ s in t..T,
        ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) 8) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht.2] at hs
      exact hA8 s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hproj8, he8_val, hint0, add_zero]
  let p : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ proj8L (q t)
  have hp_ac : AbsolutelyContinuousOnInterval p 0 T :=
    proj8L.lipschitzWith.comp_absolutelyContinuousOnInterval hq_ac
  have hp_T : p T = 0 := by
    dsimp only [p]; rw [hq_T]; ext i; fin_cases i <;> simp [e₈]
  have hq_aug : ∀ s ∈ Icc 0 T, q s = augVec (p s) 1 := fun s hs ↦ by
    ext j; fin_cases j <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; exact hq8_eq s hs]
  have hproj_adj : ∀ s ∈ Icc 0 T,
      proj8L ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) =
        -ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
          c₁ c₂ c₃ c₄ c₅ (X_star s) (p s) ((u_star.rep s).1) := fun s hs ↦ by
    refine ext_inner_right ℝ fun δx ↦ ?_
    set ηs := (u_star.rep s).1
    set A_s := Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s
    have hinner_proj : inner ℝ (proj8L (A_s.adjoint (q s))) δx =
        inner ℝ (A_s.adjoint (q s)) (augVec δx 0) := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [proj8L_apply, augVec_apply_castSucc, augVec_apply_finLast,
        RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
    have hF_at : HasFDerivAt
        (fun y ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m y ηs)
        (fderiv ℝ (fun y ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε
          Λ_m α_m μ_m y ηs) (X_star s)) (X_star s) :=
      (((contDiff_ocpField_uncurry (n := 1) ..).comp
        (contDiff_id.prodMk (contDiff_const (c := ηs)))).differentiable
          one_ne_zero (X_star s)).hasFDerivAt
    have hL_at : HasFDerivAt
        (fun y ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y ηs)
        (fderiv ℝ (fun y ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y ηs) (X_star s))
        (X_star s) :=
      (((contDiff_ocpLagrangian_uncurry (n := 1) c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃).comp
        (contDiff_id.prodMk (contDiff_const (c := ηs)))).differentiable
          one_ne_zero (X_star s)).hasFDerivAt
    have hH_at : HasFDerivAt
        (fun y ↦ ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y (p s) ηs)
        (fderiv ℝ (fun y ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y ηs) (X_star s) +
          (innerSL ℝ (p s)).comp
            (fderiv ℝ (fun y ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε
              Λ_m α_m μ_m y ηs) (X_star s))) (X_star s) := by
      refine (hL_at.add
          ((innerSL ℝ (p s)).hasFDerivAt.comp (X_star s) hF_at)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
      simp only [ocpHamiltonian_def, Pi.add_apply, Function.comp_apply, innerSL_apply_apply]
    have hH_fderiv := (hH_at.unique (hasFDerivAt_ocpHamiltonian_state
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star s) (p s) ηs))
    have hH_eval := DFunLike.congr_fun hH_fderiv δx
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hH_eval
    rw [hinner_proj, ContinuousLinearMap.adjoint_inner_left, hA_on_traj s hs δx 0,
      hq_aug s hs, inner_augVec, one_mul, add_comm]
    exact hH_eval
  have hp_int : ∀ t ∈ Icc 0 T, p t = -∫ s in t..T,
      ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
        c₁ c₂ c₃ c₄ c₅ (X_star s) (p s) (η_star s) := fun t ht ↦ by
    have hint_adj := hint_adj_all.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ ht) right_mem_uIcc)
    have hp_proj := congrArg proj8L (hq_int t ht)
    rw [map_add, ← proj8L.intervalIntegral_comp_comm hint_adj,
      show proj8L e₈ = 0 by ext i; fin_cases i <;> simp [e₈], zero_add] at hp_proj
    change p t = ∫ s in t..T,
      proj8L ((Dynamics.controlJacobian hf_reg hT.le x₀_aug u_star s).adjoint (q s)) at hp_proj
    rw [hp_proj, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.2]
    have hres := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hu_star_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hres] with s hsu hs
    rw [hproj_adj s ⟨ht.1.trans hs.1.le, hs.2⟩, hsu hs]
  have hp_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p
      (ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
        c₁ c₂ c₃ c₄ c₅ (X_star t) (p t) (η_star t)) t := by
    filter_upwards [hq_deriv, hu_star_ae, ae_restrict_mem measurableSet_Icc] with t hqt htu ht
    have hpt := (proj8L.hasFDerivAt.comp_hasDerivAt t hqt)
    rw [map_neg, hproj_adj t ht, neg_neg, htu] at hpt
    exact hpt
  have hneedle := Dynamics.ae_forall_tendsto_inner_needle_variation hf_reg hT.le x₀_aug e₈
    u_star hq_cont hq_int
  have hIoo_ae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), τ ∈ Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff, measure_singleton]
    have hT_ae : ∀ᵐ τ : ℝ, τ ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hT_ae] with τ hτ0 hτT hτ
    exact ⟨lt_of_le_of_ne hτ.1 hτ0.symm, lt_of_le_of_ne hτ.2 hτT⟩
  have hneedle_Icc : ∀ᵐ τ ∂volume.restrict (Icc 0 T), ∀ v : U_box,
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * inner ℝ e₈
        (Dynamics.controlTraj hf_reg hT.le x₀_aug (u_star.needle τ ε v) T - x_aug T))
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℝ (q τ) (f_aug (x_aug τ, v) - f_aug (x_aug τ, u_star.rep τ)))) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hneedle' := (ae_restrict_iff' measurableSet_Ioo).mp hneedle
    filter_upwards [hneedle', (ae_restrict_iff' measurableSet_Icc).mp hIoo_ae] with τ h1 h2 hτ
    exact h1 (h2 hτ)
  have hp_min : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      η_star t = ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃
        η₁_max η₂_max η₃_max (X_star t) (p t) ∧
      IsMinOn
        (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star t) (p t))
        (ocpControlSet η₁_max η₂_max η₃_max) (η_star t) := by
    filter_upwards [hneedle_Icc, hu_star_ae, ae_restrict_mem measurableSet_Icc] with
      τ hτ_tend hτu hτ
    have hclamp_τ : clampSat8 B (x_aug τ) = X_star τ := by
      have hnorm : ‖X_star τ‖ < B :=
        (norm_le_of_mem_coinfOmega hΛμ (hX_star_omega τ hτ)).trans_lt hB_lt
      ext i
      rw [hx_aug_eq τ hτ]
      change satC1 B ((augVec (X_star τ) _) i.castSucc) = X_star τ i
      have hcoord : (augVec (X_star τ)
          (∫ s in (0 : ℝ)..τ, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star s) (η_star s)))
          i.castSucc = X_star τ i := by fin_cases i <;> rfl
      rw [hcoord]
      exact satC1_eq_self (((PiLp.norm_apply_le (X_star τ) i).trans_lt hnorm).le)
    have hmin_H : IsMinOn
        (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star τ) (p τ))
        (ocpControlSet η₁_max η₂_max η₃_max) (η_star τ) := by
      rw [isMinOn_iff]
      intro v hv
      let v_box : U_box := ⟨v, hv⟩
      have hnonneg : ∀ δ > 0, 0 ≤ δ⁻¹ * inner ℝ e₈
          (Dynamics.controlTraj hf_reg hT.le x₀_aug (u_star.needle τ δ v_box) T - x_aug T) := by
        intro δ hδ
        let u_δ := u_star.needle τ δ v_box
        let η_δ : ℝ → Fin 3 → ℝ := fun t ↦ (u_δ.rep t).1
        have hη_δ : IsAdmissibleControl T η₁_max η₂_max η₃_max η_δ :=
          isAdmissibleControl_iff.mpr
            ⟨continuous_subtype_val.comp_aestronglyMeasurable u_δ.aestronglyMeasurable_rep,
              fun t _ ↦ (u_δ.rep t).2⟩
        obtain ⟨X_δ, hX_δ, hX_δ_omega, -, -⟩ := existsUnique_isOCPSolution hT.le
          hη₁_le hη₂_le hη₃_le hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε
          hΛ_m hα_m hμ_m hX₀ hη_δ
        have hx_δ_T := controlTraj_augOCP_eq hT.le hΛμ hB_lt (fun _ ↦ rfl) hf_reg hη_δ hX_δ
          hX_δ_omega EventuallyEq.rfl T ⟨hT.le, le_rfl⟩
        have hx_star_T := hx_aug_eq T ⟨hT.le, le_rfl⟩
        have hcost_le := hopt η_δ X_δ hη_δ hX_δ
        rw [ocpCost_def, ocpCost_def] at hcost_le
        have hinner_diff : inner ℝ e₈
            (Dynamics.controlTraj hf_reg hT.le x₀_aug u_δ T - x_aug T) =
            (∫ s in (0 : ℝ)..T, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_δ s) (η_δ s)) -
              ∫ s in (0 : ℝ)..T, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star s) (η_star s) := by
          rw [inner_sub_right, hx_δ_T, hx_star_T, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_left, conj_trivial, one_mul, one_mul,
            augVec_apply_last, augVec_apply_last]
        rw [hinner_diff]
        exact mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr hcost_le)
      have hlim_nonneg : 0 ≤ inner ℝ (q τ)
          (f_aug (x_aug τ, v_box) - f_aug (x_aug τ, u_star.rep τ)) :=
        ge_of_tendsto (hτ_tend v_box) (eventually_of_mem self_mem_nhdsWithin hnonneg)
      have hdiff_H : inner ℝ (q τ) (f_aug (x_aug τ, v_box) - f_aug (x_aug τ, u_star.rep τ)) =
          ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star τ) (p τ) v -
          ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star τ) (p τ) (η_star τ) := by
        dsimp only [f_aug, v_box]
        rw [hclamp_τ, hτu, hq_aug τ hτ, inner_sub_right, inner_augVec, inner_augVec,
          one_mul, one_mul, ocpHamiltonian_def, ocpHamiltonian_def]
        ring
      linarith
    exact ⟨(isMinOn_ocpHamiltonian_iff Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε
      Λ_m α_m μ_m c₁ c₂ c₃ c₄ c₅ hd₁ hd₂ hd₃ hη₁_nonneg hη₂_nonneg hη₃_nonneg
      (X_star τ) (p τ) (hη_mem τ hτ)).mp hmin_H, hmin_H⟩
  exact ⟨p, hp_ac, hp_T, hp_int, hp_deriv, hp_min⟩

/-- **Combined existence and Pontryagin characterization**: there exists an optimal control pair
`(η_star, X_star)` together with an
absolutely continuous costate `p` satisfying the full adjoint and Hamiltonian minimization
system. -/
theorem exists_optimalControl_pontryagin
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T η₁_max η₂_max η₃_max : ℝ}
    (hT : 0 < T)
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ)
    (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hη₁ : η₁_max ∈ Icc 0 1) (hη₂ : η₂_max ∈ Icc 0 1) (hη₃ : η₃_max ∈ Icc 0 1)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ coinfOmega Λ μ Λ_m μ_m) :
    ∃ (η_star : ℝ → Fin 3 → ℝ) (X_star p : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl T η₁_max η₂_max η₃_max η_star ∧
      IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        T X₀ η_star X_star ∧
      (∀ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl T η₁_max η₂_max η₃_max η →
        IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X →
        ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X_star η_star ≤
          ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η) ∧
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = 0 ∧
      (∀ t ∈ Icc 0 T,
        p t = -∫ s in t..T,
          ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
            c₁ c₂ c₃ c₄ c₅ (X_star s) (p s) (η_star s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p
          (ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
            c₁ c₂ c₃ c₄ c₅ (X_star t) (p t) (η_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        η_star t = ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃
          η₁_max η₂_max η₃_max (X_star t) (p t) ∧
        IsMinOn
          (ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
            c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X_star t) (p t))
          (ocpControlSet η₁_max η₂_max η₃_max) (η_star t)) := by
  obtain ⟨η_star, X_star, hη_star, hX_star, hopt⟩ := exists_optimalControl hT.le
    hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε hΛ_m hα_m hμ_m
    hc₁ hc₂ hc₃ hc₄ hc₅ hd₁ hd₂ hd₃ hη₁ hη₂ hη₃ hX₀
  obtain ⟨p, hp_ac, hp_T, hp_int, hp_deriv, hp_min⟩ := ocp_pontryagin_necessary_condition hT
    hη₁.2 hη₂.2 hη₃.2 hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hμ hμ_z hμ_h hμ_hz hδ_z hω₁ hω₂ hε
    hΛ_m hα_m hμ_m hd₁ hd₂ hd₃ hX₀ hη_star hX_star hopt
  exact ⟨η_star, X_star, p, hη_star, hX_star, hopt, hp_ac, hp_T, hp_int, hp_deriv, hp_min⟩

/-! ### 5. Formal Refutations of Printed Control Law `\label{asser1-3}` -/

/-- Strictly positive parameter counterexample showing that the unclamped printed expression
`ocpControlPrinted` (`Template3.tex:920-926`) need not lie in the admissible box
`ocpControlSet 1 1 1`. -/
theorem exists_ocpControlPrinted_not_mem_ocpControlSet :
    ∃ (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ Λ μ Λ_m μ_m : ℝ),
      0 < β_m ∧ 0 < β_z ∧ 0 < β_h ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < α_m ∧
      0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < Λ ∧ 0 < μ ∧ 0 < Λ_m ∧ 0 < μ_m ∧
      ∃ X ∈ coinfOmega Λ μ Λ_m μ_m, ∃ p : EuclideanSpace ℝ (Fin 8),
        ocpControlPrinted β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ X p ∉
          ocpControlSet 1 1 1 := by
  let X : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 1]
  let p : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![0, 2, 0, 0, 0, 0, 0, 0]
  have hX : X ∈ coinfOmega 2 1 2 1 := by
    rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [X], ?_, ?_⟩ <;> norm_num [X]
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, X, hX, p, ?_⟩
  rw [mem_ocpControlSet_iff]
  rintro ⟨h0, -, -⟩
  simp only [ocpControlPrinted_def, X, p, Matrix.cons_val_zero, Fin.isValue, mem_Icc] at h0
  norm_num at h0

/-- Strictly positive parameter counterexample (`ω₁ = 1/2`) where `ocpControlPrinted` lies in
`ocpControlSet 1 1 1` yet strictly fails to minimize `ocpHamiltonian` because `ω₁` is omitted
in the `(p₄ - p₃) I_h β_m I_m` term (`Template3.tex:922, 1500`). -/
theorem exists_ocpControlPrinted_not_minimizes_hamiltonian :
    ∃ (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ),
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < β_h ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < μ ∧
      0 < μ_z ∧ 0 < μ_h ∧ 0 < μ_hz ∧ 0 < δ_z ∧ 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ε ∧
      0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
      0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ∃ X ∈ coinfOmega Λ μ Λ_m μ_m, ∃ p : EuclideanSpace ℝ (Fin 8),
        ocpControlPrinted β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ X p ∈
          ocpControlSet 1 1 1 ∧
        ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ 1 1 1 X p ∈
          ocpControlSet 1 1 1 ∧
        ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ X p
          (ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ 1 1 1 X p) <
        ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ X p
          (ocpControlPrinted β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ X p) := by
  let X : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![0, 0, 1, 0, 0, 0, 0, 1]
  let p : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![0, 0, 0, 1, 0, 0, 0, 0]
  have hX : X ∈ coinfOmega 2 1 2 1 := by
    rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [X], ?_, ?_⟩ <;> norm_num [X]
  refine ⟨2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 / 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, X, hX, p, ?_, ?_, ?_⟩
  · rw [mem_ocpControlSet_iff]
    simp only [ocpControlPrinted_def, X, p, Matrix.cons_val_zero, Fin.isValue, mem_Icc]
    norm_num
  · exact ocpControlFormula_mem_ocpControlSet zero_le_one zero_le_one zero_le_one
      1 1 1 1 1 (1 / 2) 1 1 1 1 1 X p
  · simp only [ocpHamiltonian_def, ocpLagrangian_def, PiLp.inner_apply, Fin.sum_univ_eight,
      ocpField_apply_zero, ocpField_apply_one, ocpField_apply_two, ocpField_apply_three,
      ocpField_apply_four, ocpField_apply_five, ocpField_apply_six, ocpField_apply_seven,
      ocpControlFormula_apply_zero, ocpControlFormula_apply_one, ocpControlFormula_apply_two,
      ocpControlUnclamped_apply_zero, ocpControlUnclamped_apply_one,
      ocpControlUnclamped_apply_two, ocpControlPrinted_def, X, p, Matrix.cons_val_zero,
      Fin.isValue, RCLike.inner_apply, conj_trivial]
    norm_num

/-- Evaluating the box-clamped Pontryagin control law `ocpControlFormula` at zero costate `p = 0`
yields `0` identically whenever `0 ≤ η₁_max, η₂_max, η₃_max`. -/
theorem ocpControlFormula_zero_costate
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    {η₁_max η₂_max η₃_max : ℝ} (h₁ : 0 ≤ η₁_max) (h₂ : 0 ≤ η₂_max) (h₃ : 0 ≤ η₃_max)
    (x : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x 0 = 0 := by
  ext i
  fin_cases i <;>
    simp [ocpControlFormula_apply_zero, ocpControlFormula_apply_one, ocpControlFormula_apply_two,
      h₁, h₂, h₃]

/-- Along the continuous Pontryagin representative `u(t) = ocpControlFormula ... (X(t)) (p(t))`,
free-terminal transversality `p T = 0` (`Template3.tex:919, 1498`) forces `u(T) = 0`, contrasting
with `Figures/Controlscol.pdf` and `Figures/Controlsbr.pdf` (`η_i(300) > 0`). -/
theorem ocp_pontryagin_terminal_control_zero
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    {η₁_max η₂_max η₃_max T : ℝ} (h₁ : 0 ≤ η₁_max) (h₂ : 0 ≤ η₂_max) (h₃ : 0 ≤ η₃_max)
    {X p : ℝ → EuclideanSpace ℝ (Fin 8)} (hpT : p T = 0) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃
      η₁_max η₂_max η₃_max (X T) (p T) = 0 := by
  rw [hpT]
  exact ocpControlFormula_zero_costate β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ h₁ h₂ h₃ (X T)

end Papers.arxiv_2309_12385
