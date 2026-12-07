module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v4), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13093.Defs
public import Papers.arxiv_2303_13093.RankOneStability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Bilinear Saddle Dynamics, Proposition 1, and the Five Phases of Learning

This module formalizes Section 5.3 (lines 379–395) and
Appendix B.5 (`lines 830–859`) of Ziyin, Li, Galanti, and Ueda, *Type-II Saddles and Probabilistic
Stability of Stochastic Gradient Descent* (`arXiv:2303.13093v4`):

- **Coupled bilinear dynamics and mode decoupling (Eqs. (54)–(55), lines 836–846)**: around
  $(w, u) = (0, 0)$,
  $w_{t+1} = w_t + \lambda \chi_t u_t$, $u_{t+1} = u_t + \lambda \chi_t w_t$ decouples into
  $m_{t+1} = (1 - \lambda \chi_t) m_t$ ($m_t = w_t - u_t$) and
  $h_{t+1} = (1 + \lambda \chi_t) h_t$ ($h_t = w_t + u_t$).
- **Exact phase boundaries (Proposition 1, lines 391–393)**: for
  i.i.d. mini-batch signals $\chi_t = \frac{1}{S}\sum_{j=1}^S x_{t,j} y_{t,j}$ with non-vanishing
  integrable $\log|1 \mp \lambda \chi_0|$ of nonzero expectation and $w_0 \ne \pm u_0$,
  $w_t \mp u_t \to_p 0 \iff \mathbb{E}[\log|1 \mp \lambda \chi_0|] < 0$, and simultaneous
  convergence implies $(w_t, u_t) \to_p (0, 0)$.
- **Two-point model, closed-form exponents, and five learning phases (`IsPhaseIa`–`IsPhaseIV`,
  lines 379–389, Eqs. (56)–(57))**: closed-form Lyapunov expectations, exact second moment
  $\mathbb{E}[(w_t - u_t)^2] = (w_0 - u_0)^2 (\tfrac{1}{2}((1-\lambda)^2 + (1-\lambda a)^2))^t$,
  mutual exclusivity, rational witnesses, and `.dynamical_behavior` bridges.

## Main declarations

- `bilinearPairIterate`, `bilinearWIterate`, `bilinearUIterate`: coupled iterates $(w_t, u_t)$.
- `bilinear_sub_eq_scalarSGDIterate`, `bilinear_add_eq_scalarSGDIterate`: mode decoupling.
- `bilinear_sub_probabilisticStability_iff`, `bilinear_add_probabilisticStability_iff`,
  `bilinear_phaseDiagram_iff`, `bilinear_minibatch_phaseDiagram_iff`: Proposition 1.
- `bilinear_probabilisticStability_of_sub_and_add`: convergence to $(0, 0)$ in Phase III.
- `twoPointBoolMeasure`, `twoPointSignal`, `integral_twoPoint_log_abs_sub`,
  `integral_twoPoint_log_abs_add`: two-point model and closed-form Lyapunov integrals.
- `integral_sq_bilinear_sub_twoPoint`, `isLpStable_two_bilinear_sub_twoPoint_iff`: exact $L_2$
  moment and stability threshold.
- `IsPhaseIa`, `IsPhaseIb`, `IsPhaseII`, `IsPhaseIII`, `IsPhaseIV`: the five phases, mutual
  exclusivity lemmas, rational witnesses, and `.dynamical_behavior` phase-bridge theorems.
- `errata_phaseDiagram_diagonal_init_counterexample`: counterexample refuting Proposition 1's
  printed hypothesis $w_0, u_0 \in \mathbb{R} \setminus \{0\}$ without $w_0 \ne \pm u_0$.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v4`):
- Eqs. (54)–(55) (`lines 830–847`): `bilinearPairIterate`, `bilinearWIterate`,
  `bilinearUIterate`, `_zero`/`_succ`, `bilinear_sub_eq_scalarSGDIterate`,
  `bilinear_add_eq_scalarSGDIterate`.
- Proposition 1 (Section 5.3, `lines 391–393` & Appendix B.5, `lines 848–850`):
  `bilinear_sub_probabilisticStability_iff`, `bilinear_add_probabilisticStability_iff`,
  `bilinear_phaseDiagram_iff`, `bilinear_minibatch_phaseDiagram_iff`,
  `bilinear_probabilisticStability_of_sub_and_add`,
  `errata_phaseDiagram_diagonal_init_counterexample`.
- Two-point model & five phases (`lines 379–389` & `851–858`, Eqs. (56)–(57)):
  `twoPointBoolMeasure`, `twoPointSignal`, `integral_twoPoint_log_abs_add`,
  `integral_twoPoint_log_abs_sub`, `integral_sq_bilinear_sub_twoPoint`,
  `isLpStable_two_bilinear_sub_twoPoint_iff`, `IsPhaseIa`–`IsPhaseIV`, mutual exclusivity lemmas,
  `isPhaseIa_witness`–`isPhaseIV_witness`,
  `IsPhaseIa.dynamical_behavior`–`IsPhaseIV.dynamical_behavior`.
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### 1. Coupled Bilinear Saddle Dynamics and Exact Mode Decoupling (Eqs. (54)–(55)) -/

section BilinearDynamics

variable {Ω : Type*}

/-- Coupled bilinear saddle state `(w_t, u_t)` evolving under
`w_{t+1} = w_t + λ χ_t u_t`, `u_{t+1} = u_t + λ χ_t w_t` (Eq. (54), lines 836–839). -/
@[expose] def bilinearPairIterate (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) : ℕ → Ω → ℝ × ℝ
  | 0, _ => (w₀, u₀)
  | t + 1, ω =>
      let prev := bilinearPairIterate lam χ w₀ u₀ t ω
      (prev.1 + lam * χ t ω * prev.2, prev.2 + lam * χ t ω * prev.1)

/-- First coupled coordinate `w_t(ω)` of the bilinear saddle recursion. -/
@[expose] def bilinearWIterate (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (bilinearPairIterate lam χ w₀ u₀ t ω).1

/-- Definitional expansion of `bilinearWIterate`. -/
lemma bilinearWIterate_def (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) :
    bilinearWIterate lam χ w₀ u₀ t ω = (bilinearPairIterate lam χ w₀ u₀ t ω).1 := rfl

/-- Second coupled coordinate `u_t(ω)` of the bilinear saddle recursion. -/
@[expose] def bilinearUIterate (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (bilinearPairIterate lam χ w₀ u₀ t ω).2

/-- Definitional expansion of `bilinearUIterate`. -/
lemma bilinearUIterate_def (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) :
    bilinearUIterate lam χ w₀ u₀ t ω = (bilinearPairIterate lam χ w₀ u₀ t ω).2 := rfl

/-- At `t = 0`, `bilinearWIterate` equals `w₀`. -/
@[simp, grind =] lemma bilinearWIterate_zero (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (ω : Ω) :
    bilinearWIterate lam χ w₀ u₀ 0 ω = w₀ := rfl

/-- At `t = 0`, `bilinearUIterate` equals `u₀`. -/
@[simp, grind =] lemma bilinearUIterate_zero (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (ω : Ω) :
    bilinearUIterate lam χ w₀ u₀ 0 ω = u₀ := rfl

/-- One-step recursion for `bilinearWIterate` (Eq. (54), line 837). -/
@[simp, grind =] lemma bilinearWIterate_succ (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) :
    bilinearWIterate lam χ w₀ u₀ (t + 1) ω =
      bilinearWIterate lam χ w₀ u₀ t ω + lam * χ t ω * bilinearUIterate lam χ w₀ u₀ t ω := rfl

/-- One-step recursion for `bilinearUIterate` (Eq. (54), line 838). -/
@[simp, grind =] lemma bilinearUIterate_succ (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ) (t : ℕ) (ω : Ω) :
    bilinearUIterate lam χ w₀ u₀ (t + 1) ω =
      bilinearUIterate lam χ w₀ u₀ t ω + lam * χ t ω * bilinearWIterate lam χ w₀ u₀ t ω := rfl

/-- **Exact decoupling of the anti-diagonal mode `m_t = w_t - u_t` (Eq. (55), line 845)**:
`w_t(ω) - u_t(ω)` equals `scalarSGDIterate lam χ (w₀ - u₀) t ω`. -/
theorem bilinear_sub_eq_scalarSGDIterate (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ)
    (t : ℕ) (ω : Ω) :
    bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω =
      scalarSGDIterate lam χ (w₀ - u₀) t ω := by
  induction t with
  | zero => simp
  | succ k ih =>
      simp only [bilinearWIterate_succ, bilinearUIterate_succ, scalarSGDIterate_succ]
      rw [← ih]; ring

/-- **Exact decoupling of the diagonal mode `h_t = w_t + u_t` (Eq. (55), line 844)**:
`w_t(ω) + u_t(ω)` equals `scalarSGDIterate lam (fun k ω' ↦ -χ k ω') (w₀ + u₀) t ω`. -/
theorem bilinear_add_eq_scalarSGDIterate (lam : ℝ) (χ : ℕ → Ω → ℝ) (w₀ u₀ : ℝ)
    (t : ℕ) (ω : Ω) :
    bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω =
      scalarSGDIterate lam (fun k ω' ↦ -χ k ω') (w₀ + u₀) t ω := by
  induction t with
  | zero => simp
  | succ k ih =>
      simp only [bilinearWIterate_succ, bilinearUIterate_succ, scalarSGDIterate_succ]
      rw [← ih]; ring

private lemma scalarSGDIterate_eq_inner_rankOne (lam : ℝ) (h : ℕ → Ω → ℝ) (z₀ : ℝ) :
    scalarSGDIterate lam h z₀ =
      fun t ω ↦ ⟪(1 : ℝ), linearizedSGDIterate lam (fun k ω' ↦ rankOneOp (1 : ℝ) (h k ω'))
        (0 : ℝ) z₀ t ω - 0⟫ := by
  ext t ω
  rw [inner_linearizedSGDIterate_rankOne_eq_scalar lam h norm_one (fun _ _ ↦ rfl)]
  simp

private lemma scalarSGDIterate_probabilisticStability_of_zero_step_pos [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hzero : 0 < P {ω | 1 - lam * h 0 ω = 0}) (z₀ : ℝ) :
    IsProbabilisticallyStable P (scalarSGDIterate lam h z₀) 0 := by
  rw [scalarSGDIterate_eq_inner_rankOne]
  exact rankOne_probabilisticStability_of_zero_step_pos hindep hident norm_one (fun _ _ ↦ rfl)
    hzero 0 z₀

private lemma scalarSGDIterate_probabilisticStability_iff [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * h 0 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - lam * h 0 ω|) P)
    {z₀ : ℝ} (hz₀ : z₀ ≠ 0)
    (hmean_ne : ∫ ω, Real.log |1 - lam * h 0 ω| ∂P ≠ 0) :
    IsProbabilisticallyStable P (scalarSGDIterate lam h z₀) 0 ↔
      ∫ ω, Real.log |1 - lam * h 0 ω| ∂P < 0 := by
  rw [scalarSGDIterate_eq_inner_rankOne]
  exact rankOne_probabilisticStability_iff hindep hident hnonzero hint norm_one (fun _ _ ↦ rfl)
    (by simpa using hz₀) hmean_ne

/-- **Proposition 1 (anti-diagonal mode)**: for i.i.d. mini-batch
signals `χ` with non-vanishing integrable `log |1 - λ χ_0|` of nonzero expectation and `w₀ ≠ u₀`,
`w_t - u_t` converges to `0` in probability iff `∫ ω, Real.log |1 - lam * χ 0 ω| ∂P < 0`. -/
theorem bilinear_sub_probabilisticStability_iff [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 - lam * χ 0 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 - lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu : w₀ ≠ u₀)
    (hmean_ne : ∫ ω, Real.log |1 - lam * χ 0 ω| ∂P ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 - lam * χ 0 ω| ∂P < 0 := by
  have hfun :
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) =
        scalarSGDIterate lam χ (w₀ - u₀) := by
    ext t ω; exact bilinear_sub_eq_scalarSGDIterate lam χ w₀ u₀ t ω
  rw [hfun]
  exact scalarSGDIterate_probabilisticStability_iff hindep hident hnonzero hint
    (sub_ne_zero.mpr hwu) hmean_ne

/-- **Proposition 1 (diagonal mode)**: for i.i.d. mini-batch
signals `χ` with non-vanishing integrable `log |1 + λ χ_0|` of nonzero expectation and `w₀ ≠ -u₀`,
`w_t + u_t` converges to `0` in probability iff `∫ ω, Real.log |1 + lam * χ 0 ω| ∂P < 0`. -/
theorem bilinear_add_probabilisticStability_iff [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hnonzero : ∀ᵐ ω ∂P, 1 + lam * χ 0 ω ≠ 0)
    (hint : Integrable (fun ω ↦ Real.log |1 + lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu : w₀ ≠ -u₀)
    (hmean_ne : ∫ ω, Real.log |1 + lam * χ 0 ω| ∂P ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 + lam * χ 0 ω| ∂P < 0 := by
  have hfun :
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ -χ k ω') (w₀ + u₀) := by
    ext t ω; exact bilinear_add_eq_scalarSGDIterate lam χ w₀ u₀ t ω
  have halg : ∀ x : ℝ, 1 - lam * (-x) = 1 + lam * x := fun x ↦ by ring
  have hnonzero' : ∀ᵐ ω ∂P, 1 - lam * (-χ 0 ω) ≠ 0 := by
    filter_upwards [hnonzero] with ω hω; simpa only [halg] using hω
  rw [hfun]
  simpa only [Function.comp_def, halg] using scalarSGDIterate_probabilisticStability_iff
    (hindep.comp (fun _ ↦ (-·)) (fun _ ↦ measurable_neg))
    (fun t ↦ (hident t).comp measurable_neg)
    hnonzero' (by simpa only [Function.comp_apply, halg] using hint)
    (fun hsum ↦ hwu (eq_neg_of_add_eq_zero_left hsum))
    (by simpa only [Function.comp_apply, halg] using hmean_ne)

/-- **Proposition 1 (combined characterization)**: simultaneous
Lyapunov threshold criteria for both decoupled modes `w_t - u_t` and `w_t + u_t`. -/
theorem bilinear_phaseDiagram_iff [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hnonzero_sub : ∀ᵐ ω ∂P, 1 - lam * χ 0 ω ≠ 0)
    (hnonzero_add : ∀ᵐ ω ∂P, 1 + lam * χ 0 ω ≠ 0)
    (hint_sub : Integrable (fun ω ↦ Real.log |1 - lam * χ 0 ω|) P)
    (hint_add : Integrable (fun ω ↦ Real.log |1 + lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀)
    (hmean_sub : ∫ ω, Real.log |1 - lam * χ 0 ω| ∂P ≠ 0)
    (hmean_add : ∫ ω, Real.log |1 + lam * χ 0 ω| ∂P ≠ 0) :
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 - lam * χ 0 ω| ∂P < 0) ∧
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 + lam * χ 0 ω| ∂P < 0) :=
  ⟨bilinear_sub_probabilisticStability_iff hindep hident hnonzero_sub hint_sub hwu_sub hmean_sub,
   bilinear_add_probabilisticStability_iff hindep hident hnonzero_add hint_add hwu_add hmean_add⟩

/-- **Proposition 1 (mini-batch average instantiation,
lines 391–393)**: for mini-batch size `S : ℕ` and mini-batch samples `x, y : ℕ → Fin S → Ω → ℝ`
with i.i.d. mini-batch average signal $\chi_t(\omega) = \frac{1}{S}\sum_{j=0}^{S-1}
x_{t,j}(\omega) y_{t,j}(\omega)$, non-vanishing integrable log-moduli of nonzero expectation, and
`w₀ ≠ u₀`, `w₀ ≠ -u₀`, `w_t - u_t` and `w_t + u_t` satisfy the exact Lyapunov stability
equivalences. -/
theorem bilinear_minibatch_phaseDiagram_iff [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ} {x y : ℕ → Fin S → Ω → ℝ} {lam : ℝ}
    (hindep : iIndepFun (fun t ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω) P)
    (hident : ∀ t, IdentDistrib
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω)
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) P P)
    (hnonzero_sub : ∀ᵐ ω ∂P,
      1 - lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) ≠ 0)
    (hnonzero_add : ∀ᵐ ω ∂P,
      1 + lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) ≠ 0)
    (hint_sub : Integrable
      (fun ω ↦ Real.log |1 - lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)|) P)
    (hint_add : Integrable
      (fun ω ↦ Real.log |1 + lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)|) P)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀)
    (hmean_sub :
      ∫ ω, Real.log |1 - lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)| ∂P ≠ 0)
    (hmean_add :
      ∫ ω, Real.log |1 + lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)| ∂P ≠ 0) :
    let χ : ℕ → Ω → ℝ := fun t ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 - lam * χ 0 ω| ∂P < 0) ∧
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      ∫ ω, Real.log |1 + lam * χ 0 ω| ∂P < 0) :=
  bilinear_phaseDiagram_iff hindep hident hnonzero_sub hnonzero_add hint_sub hint_add
    hwu_sub hwu_add hmean_sub hmean_add

private lemma rankOneLogExpectation_neg [MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ) (h : Ω → ℝ) :
    rankOneLogExpectation P lam (fun ω ↦ -h ω) = rankOneLogExpectation P (-lam) h :=
  rankOneLogExpectation_congr fun ω ↦ by ring

private lemma scalarSGDIterate_probabilisticStability_iff_extended [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {h : ℕ → Ω → ℝ}
    (hindep : iIndepFun h P) (hident : ∀ t, IdentDistrib (h t) (h 0) P P)
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 - lam * h 0 ω|) P)
    {z₀ : ℝ} (hz₀ : z₀ ≠ 0)
    (hmean_ne : rankOneLogExpectation P lam (h 0) ≠ 0) :
    IsProbabilisticallyStable P (scalarSGDIterate lam h z₀) 0 ↔
      rankOneLogExpectation P lam (h 0) < 0 := by
  rw [scalarSGDIterate_eq_inner_rankOne]
  exact rankOne_probabilisticStability_iff_extended hindep hident hint_pos norm_one
    (fun _ _ ↦ rfl) (by simpa using hz₀) hmean_ne

/-- **Proposition 1 (anti-diagonal mode, extended)**: absorbing zero-step factors and $-\infty$
log-integrals via `rankOneLogExpectation`, assuming only `log_+ |1 - λ χ_0| ∈ L¹(P)`,
`w₀ ≠ u₀`, and `rankOneLogExpectation P lam (χ 0) ≠ 0`. -/
theorem bilinear_sub_probabilisticStability_iff_extended [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 - lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu : w₀ ≠ u₀)
    (hmean_ne : rankOneLogExpectation P lam (χ 0) ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P lam (χ 0) < 0 := by
  have hfun :
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) =
        scalarSGDIterate lam χ (w₀ - u₀) := by
    ext t ω; exact bilinear_sub_eq_scalarSGDIterate lam χ w₀ u₀ t ω
  rw [hfun]
  exact scalarSGDIterate_probabilisticStability_iff_extended hindep hident hint_pos
    (sub_ne_zero.mpr hwu) hmean_ne

/-- **Proposition 1 (diagonal mode, extended)**: absorbing zero-step factors and $-\infty$
log-integrals via `rankOneLogExpectation (-lam)`, assuming only `log_+ |1 + λ χ_0| ∈ L¹(P)`,
`w₀ ≠ -u₀`, and `rankOneLogExpectation P (-lam) (χ 0) ≠ 0`. -/
theorem bilinear_add_probabilisticStability_iff_extended [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hint_pos : Integrable (fun ω ↦ Real.posLog |1 + lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu : w₀ ≠ -u₀)
    (hmean_ne : rankOneLogExpectation P (-lam) (χ 0) ≠ 0) :
    IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P (-lam) (χ 0) < 0 := by
  have hfun :
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ -χ k ω') (w₀ + u₀) := by
    ext t ω; exact bilinear_add_eq_scalarSGDIterate lam χ w₀ u₀ t ω
  have halg : ∀ x : ℝ, 1 - lam * (-x) = 1 + lam * x := fun x ↦ by ring
  rw [hfun, ← rankOneLogExpectation_neg]
  exact scalarSGDIterate_probabilisticStability_iff_extended
    (hindep.comp (fun _ ↦ (-·)) (fun _ ↦ measurable_neg))
    (fun t ↦ (hident t).comp measurable_neg)
    (by simpa only [Function.comp_apply, halg] using hint_pos)
    (fun hsum ↦ hwu (eq_neg_of_add_eq_zero_left hsum))
    (by change rankOneLogExpectation P lam (fun ω ↦ -χ 0 ω) ≠ 0
        rw [rankOneLogExpectation_neg]; exact hmean_ne)

/-- **Proposition 1 (combined extended characterization)**: simultaneous extended Lyapunov
threshold criteria for both decoupled modes `w_t - u_t` and `w_t + u_t`. -/
theorem bilinear_phaseDiagram_iff_extended [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {χ : ℕ → Ω → ℝ}
    (hindep : iIndepFun χ P) (hident : ∀ t, IdentDistrib (χ t) (χ 0) P P)
    (hint_pos_sub : Integrable (fun ω ↦ Real.posLog |1 - lam * χ 0 ω|) P)
    (hint_pos_add : Integrable (fun ω ↦ Real.posLog |1 + lam * χ 0 ω|) P)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀)
    (hmean_sub : rankOneLogExpectation P lam (χ 0) ≠ 0)
    (hmean_add : rankOneLogExpectation P (-lam) (χ 0) ≠ 0) :
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P lam (χ 0) < 0) ∧
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P (-lam) (χ 0) < 0) :=
  ⟨bilinear_sub_probabilisticStability_iff_extended hindep hident hint_pos_sub hwu_sub hmean_sub,
   bilinear_add_probabilisticStability_iff_extended hindep hident hint_pos_add hwu_add hmean_add⟩

/-- **Proposition 1 (mini-batch average extended instantiation, lines 391–393)**: for mini-batch
average signal $\chi_t = \frac{1}{S}\sum_{j=0}^{S-1} x_{t,j} y_{t,j}$, `w_t - u_t` and
`w_t + u_t` satisfy the extended Lyapunov equivalences absorbing zero-step factors and $-\infty$
log-integrals. -/
theorem bilinear_minibatch_phaseDiagram_iff_extended [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ} {x y : ℕ → Fin S → Ω → ℝ} {lam : ℝ}
    (hindep : iIndepFun (fun t ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω) P)
    (hident : ∀ t, IdentDistrib
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω)
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) P P)
    (hint_pos_sub : Integrable
      (fun ω ↦ Real.posLog |1 - lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)|) P)
    (hint_pos_add : Integrable
      (fun ω ↦ Real.posLog |1 + lam * ((1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω)|) P)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀)
    (hmean_sub : rankOneLogExpectation P lam
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) ≠ 0)
    (hmean_add : rankOneLogExpectation P (-lam)
      (fun ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x 0 j ω * y 0 j ω) ≠ 0) :
    let χ : ℕ → Ω → ℝ := fun t ω ↦ (1 / (S : ℝ)) * ∑ j : Fin S, x t j ω * y t j ω
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P lam (χ 0) < 0) ∧
    (IsProbabilisticallyStable P
        (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ↔
      rankOneLogExpectation P (-lam) (χ 0) < 0) :=
  bilinear_phaseDiagram_iff_extended hindep hident hint_pos_sub hint_pos_add
    hwu_sub hwu_add hmean_sub hmean_add

private lemma tendstoInMeasure_of_sub_and_add [MeasurableSpace Ω]
    {P : Measure Ω} (f g : ℕ → Ω → ℝ)
    (hsub : IsProbabilisticallyStable P (fun t ω ↦ f t ω - g t ω) 0)
    (hadd : IsProbabilisticallyStable P (fun t ω ↦ f t ω + g t ω) 0) :
    IsProbabilisticallyStable P f 0 := by
  simp only [isProbabilisticallyStable_iff] at hsub hadd ⊢
  intro ε hε
  have hunion : Tendsto (fun t ↦
      P {ω | ε ≤ ‖f t ω - g t ω - 0‖} + P {ω | ε ≤ ‖f t ω + g t ω - 0‖}) atTop (𝓝 0) := by
    simpa using (hsub ε hε).add (hadd ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunion
    (fun _ ↦ zero_le) (fun t ↦ ?_)
  have hsub_set :
      {ω | ε ≤ ‖f t ω - 0‖} ⊆
        {ω | ε ≤ ‖f t ω - g t ω - 0‖} ∪ {ω | ε ≤ ‖f t ω + g t ω - 0‖} := by
    intro ω hω
    simp only [sub_zero, Real.norm_eq_abs, mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hneither
    push Not at hneither
    have htri : |2 * f t ω| ≤ |f t ω - g t ω| + |f t ω + g t ω| := by
      calc
        |2 * f t ω| = |(f t ω - g t ω) + (f t ω + g t ω)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_pos two_pos] at htri
    linarith [hneither.1, hneither.2]
  exact (measure_mono hsub_set).trans (measure_union_le _ _)

/-- **Convergence to the low-rank saddle `(0, 0)` (Phase III, `line 850`)**: when both `w_t - u_t`
and `w_t + u_t` are probabilistically stable at `0`, both `w_t` and `u_t` converge to `0` in
probability. -/
theorem bilinear_probabilisticStability_of_sub_and_add [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {χ : ℕ → Ω → ℝ} {w₀ u₀ : ℝ}
    (hsub : IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0)
    (hadd : IsProbabilisticallyStable P
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0) :
    IsProbabilisticallyStable P (bilinearWIterate lam χ w₀ u₀) 0 ∧
      IsProbabilisticallyStable P (bilinearUIterate lam χ w₀ u₀) 0 := by
  refine ⟨tendstoInMeasure_of_sub_and_add _ _ hsub hadd,
    tendstoInMeasure_of_sub_and_add (bilinearUIterate lam χ w₀ u₀)
      (bilinearWIterate lam χ w₀ u₀) ?_ ?_⟩
  · simpa only [isProbabilisticallyStable_iff, sub_zero, Real.norm_eq_abs, abs_sub_comm] using hsub
  · simpa only [add_comm] using hadd

private lemma isProbabilisticallyStable_zero [MeasurableSpace Ω] (P : Measure Ω) :
    IsProbabilisticallyStable P (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) 0 := by
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  have heq : (fun _ : ℕ ↦ P {ω : Ω | ε ≤ ‖(0 : ℝ) - 0‖}) = fun _ ↦ 0 := by
    ext t
    have hset : {ω : Ω | ε ≤ ‖(0 : ℝ) - 0‖} = ∅ := by ext ω; simp [not_le.mpr hε]
    rw [hset, measure_empty]
  rw [heq]; exact tendsto_const_nhds

/-- **Erratum counterexample (`version5_arxiv.tex`, Proposition 1, lines 391–393)**: the printed
proposition assumes only $w_0, u_0 \in \mathbb{R} \setminus \{0\}$, omitting $w_0 \ne u_0$ (for
$w_t - u_t$) and $w_0 \ne -u_0$ (for $w_t + u_t$).
- Taking $w_0 = 1 \ne 0$, $u_0 = 1 \ne 0$, $\lambda = 1$, and $\chi_t(\omega) = -1$ gives
  $\mathbb{E}[\log|1 - \lambda \chi_0|] = \log 2 > 0$, yet $w_t - u_t \equiv 0$ is probabilistically
  stable at $0$.
- Taking $w_0 = 1 \ne 0$, $u_0 = -1 \ne 0$, $\lambda = 1$, and $\chi_t(\omega) = 1$ gives
  $\mathbb{E}[\log|1 + \lambda \chi_0|] = \log 2 > 0$, yet $w_t + u_t \equiv 0$ is probabilistically
  stable at $0$. -/
theorem errata_phaseDiagram_diagonal_init_counterexample :
    (let χ : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ (-1 : ℝ)
     (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
       0 < ∫ ω, Real.log |1 - (1 : ℝ) * χ 0 ω| ∂bernoulliProductMeasure ∧
       IsProbabilisticallyStable bernoulliProductMeasure
         (fun t ω ↦ bilinearWIterate 1 χ 1 1 t ω - bilinearUIterate 1 χ 1 1 t ω) 0) ∧
    (let χ : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ (1 : ℝ)
     (1 : ℝ) ≠ 0 ∧ (-1 : ℝ) ≠ 0 ∧
       0 < ∫ ω, Real.log |1 + (1 : ℝ) * χ 0 ω| ∂bernoulliProductMeasure ∧
       IsProbabilisticallyStable bernoulliProductMeasure
         (fun t ω ↦ bilinearWIterate 1 χ 1 (-1) t ω + bilinearUIterate 1 χ 1 (-1) t ω) 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro χ
    have hint_eq :
        (∫ ω, Real.log |1 - (1 : ℝ) * χ 0 ω| ∂bernoulliProductMeasure) = Real.log 2 := by
      have hfun : (fun ω : ℕ → Bool ↦ Real.log |1 - (1 : ℝ) * χ 0 ω|) = fun _ ↦ Real.log 2 := by
        ext ω; simp only [χ]; norm_num
      rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hfun0 :
        (fun t (ω : ℕ → Bool) ↦ bilinearWIterate 1 χ 1 1 t ω - bilinearUIterate 1 χ 1 1 t ω) =
          fun _ _ ↦ 0 := by
      ext t ω; rw [bilinear_sub_eq_scalarSGDIterate, scalarSGDIterate_eq_prod]; simp
    exact ⟨one_ne_zero, one_ne_zero, hint_eq ▸ hlog2,
      hfun0 ▸ isProbabilisticallyStable_zero bernoulliProductMeasure⟩
  · intro χ
    have hint_eq :
        (∫ ω, Real.log |1 + (1 : ℝ) * χ 0 ω| ∂bernoulliProductMeasure) = Real.log 2 := by
      have hfun : (fun ω : ℕ → Bool ↦ Real.log |1 + (1 : ℝ) * χ 0 ω|) = fun _ ↦ Real.log 2 := by
        ext ω; simp only [χ]; norm_num
      rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hfun0 :
        (fun t (ω : ℕ → Bool) ↦
          bilinearWIterate 1 χ 1 (-1) t ω + bilinearUIterate 1 χ 1 (-1) t ω) = fun _ _ ↦ 0 := by
      ext t ω; rw [bilinear_add_eq_scalarSGDIterate, scalarSGDIterate_eq_prod]; simp
    exact ⟨one_ne_zero, by norm_num, hint_eq ▸ hlog2,
      hfun0 ▸ isProbabilisticallyStable_zero bernoulliProductMeasure⟩

end BilinearDynamics

/-! ### 2. Two-Point Signal Model, Closed-Form Exponents, and Five Phases of Learning -/

section TwoPointPhaseDiagram

/-- Equiprobable probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`
(reusing `uniformBoolMeasure` from `Defs.lean`). -/
noncomputable abbrev twoPointBoolMeasure : Measure Bool := uniformBoolMeasure

/-- Definitional expansion of `twoPointBoolMeasure`. -/
lemma twoPointBoolMeasure_def : twoPointBoolMeasure = uniformBoolMeasure := rfl

/-- Expectation under `twoPointBoolMeasure` equals `(1 / 2) * (f true + f false)`. -/
lemma integral_twoPointBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂twoPointBoolMeasure = (1 / 2) * (f true + f false) := integral_uniformBoolMeasure f

/-- Two-point signal taking value `1` on `true` and `a` on `false` (line 379). -/
@[expose] def twoPointSignal (a : ℝ) (b : Bool) : ℝ := if b then 1 else a

/-- Definitional expansion of `twoPointSignal`. -/
lemma twoPointSignal_def (a : ℝ) (b : Bool) : twoPointSignal a b = if b then 1 else a := rfl

/-- Evaluation of `twoPointSignal` on `true`. -/
@[simp, grind =] lemma twoPointSignal_true (a : ℝ) : twoPointSignal a true = 1 := rfl

/-- Evaluation of `twoPointSignal` on `false`. -/
@[simp, grind =] lemma twoPointSignal_false (a : ℝ) : twoPointSignal a false = a := rfl

/-- **Closed-form diagonal Lyapunov integral on the two-point model (Eq. (56))**:
when `(1 + lam) * (1 + lam * a) ≠ 0`,
`∫ b, Real.log |1 + lam * twoPointSignal a b| ∂twoPointBoolMeasure =
  (1 / 2) * Real.log |(1 + lam) * (1 + lam * a)|`. -/
theorem integral_twoPoint_log_abs_add {lam a : ℝ}
    (hne : (1 + lam) * (1 + lam * a) ≠ 0) :
    ∫ b, Real.log |1 + lam * twoPointSignal a b| ∂twoPointBoolMeasure =
      (1 / 2) * Real.log |(1 + lam) * (1 + lam * a)| := by
  have h1 : 1 + lam ≠ 0 := left_ne_zero_of_mul hne
  have h2 : 1 + lam * a ≠ 0 := right_ne_zero_of_mul hne
  rw [integral_twoPointBoolMeasure, twoPointSignal_true, twoPointSignal_false, mul_one,
    ← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2), abs_mul]

/-- **Closed-form anti-diagonal Lyapunov integral on the two-point model (Eq. (57))**:
when `(1 - lam) * (1 - lam * a) ≠ 0`,
`∫ b, Real.log |1 - lam * twoPointSignal a b| ∂twoPointBoolMeasure =
  (1 / 2) * Real.log |(1 - lam) * (1 - lam * a)|`. -/
theorem integral_twoPoint_log_abs_sub {lam a : ℝ}
    (hne : (1 - lam) * (1 - lam * a) ≠ 0) :
    ∫ b, Real.log |1 - lam * twoPointSignal a b| ∂twoPointBoolMeasure =
      (1 / 2) * Real.log |(1 - lam) * (1 - lam * a)| := by
  have h1 : 1 - lam ≠ 0 := left_ne_zero_of_mul hne
  have h2 : 1 - lam * a ≠ 0 := right_ne_zero_of_mul hne
  rw [integral_twoPointBoolMeasure, twoPointSignal_true, twoPointSignal_false, mul_one,
    ← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2), abs_mul]

private lemma iIndepFun_boolEval (g : Bool → ℝ) :
    iIndepFun (fun t (ω : ℕ → Bool) ↦ g (ω t)) bernoulliProductMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBoolMeasure) (X := fun _ ↦ g)
    fun _ ↦ Measurable.of_discrete

private lemma identDistrib_boolEval (g : Bool → ℝ) (t : ℕ) :
    IdentDistrib (fun ω : ℕ → Bool ↦ g (ω t)) (fun ω : ℕ → Bool ↦ g (ω 0))
      bernoulliProductMeasure bernoulliProductMeasure := by
  have hmeas : Measurable g := Measurable.of_discrete
  have hmp_t : MeasurePreserving (Function.eval t) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) t
  have hmp_0 : MeasurePreserving (Function.eval 0) bernoulliProductMeasure uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  refine ⟨(hmeas.comp (measurable_pi_apply t)).aemeasurable,
    (hmeas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  change Measure.map (g ∘ Function.eval t) bernoulliProductMeasure =
    Measure.map (g ∘ Function.eval 0) bernoulliProductMeasure
  rw [← Measure.map_map hmeas hmp_t.measurable, ← Measure.map_map hmeas hmp_0.measurable,
    hmp_t.map_eq, hmp_0.map_eq]

private lemma integrable_and_integral_bool_eval (φ : Bool → ℝ) :
    Integrable (fun ω : ℕ → Bool ↦ φ (ω 0)) bernoulliProductMeasure ∧
      (∫ ω : ℕ → Bool, φ (ω 0) ∂bernoulliProductMeasure) =
        ∫ b, φ b ∂twoPointBoolMeasure := by
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  refine ⟨Integrable.of_bound ((hφ_meas.comp (measurable_pi_apply (0 : ℕ))).aestronglyMeasurable)
    (|φ true| + |φ false|) (Eventually.of_forall fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    cases ω 0
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  · change (∫ ω : ℕ → Bool, φ (Function.eval 0 ω) ∂bernoulliProductMeasure) = _
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply (0 : ℕ))
      hφ_meas.stronglyMeasurable, bernoulliProductMeasure_def, hmp.map_eq, twoPointBoolMeasure_def]

private lemma bernoulliProductMeasure_eval_zero_eq_pos (b : Bool) :
    (0 : ℝ≥0∞) < bernoulliProductMeasure {ω : ℕ → Bool | ω 0 = b} := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hpre : {ω : ℕ → Bool | ω 0 = b} = Function.eval (0 : ℕ) ⁻¹' ({b} : Set Bool) := rfl
  rw [hpre, bernoulliProductMeasure_def,
    hmp.measure_preimage (measurableSet_singleton (b : Bool)).nullMeasurableSet]
  cases b <;> simp

private lemma measurable_twoPointSignal_coord (a : ℝ) (k : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ twoPointSignal a (ω k)) :=
  (Measurable.of_discrete : Measurable (twoPointSignal a)).comp (measurable_pi_apply k)

private lemma measurable_scalarSGDIterate_twoPoint (lam a z₀ : ℝ) (t : ℕ) :
    Measurable
      (scalarSGDIterate lam (fun k (ω : ℕ → Bool) ↦ twoPointSignal a (ω k)) z₀ t) := by
  have h_eq :
      scalarSGDIterate lam (fun k (ω : ℕ → Bool) ↦ twoPointSignal a (ω k)) z₀ t =
        fun ω ↦ (∏ k ∈ Finset.range t, (1 - lam * twoPointSignal a (ω k))) * z₀ := by
    ext ω; exact scalarSGDIterate_eq_prod lam _ z₀ t ω
  rw [h_eq]
  refine (Finset.measurable_prod (Finset.range t) fun k _ ↦ ?_).mul_const z₀
  exact measurable_const.sub (measurable_const.mul (measurable_twoPointSignal_coord a k))

private lemma integrable_sq_scalarSGDIterate_twoPoint (lam a z₀ : ℝ) (t : ℕ) :
    Integrable
      (fun ω : ℕ → Bool ↦
        (scalarSGDIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) z₀ t ω) ^ 2)
      bernoulliProductMeasure := by
  let M : ℝ := max |1 - lam| |1 - lam * a|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  refine Integrable.of_bound
    ((measurable_scalarSGDIterate_twoPoint lam a z₀ t).pow_const 2).aestronglyMeasurable
    ((M ^ t * |z₀|) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_le_sq, abs_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hM0 t) (abs_nonneg _)),
    scalarSGDIterate_eq_prod, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      cases hωk : ω k
      · exact mul_le_mul ih (by simp [M]) (abs_nonneg _) (pow_nonneg hM0 k)
      · exact mul_le_mul ih (by simp [M]) (abs_nonneg _) (pow_nonneg hM0 k)

private lemma integral_sq_scalarSGDIterate_twoPoint (lam a z₀ : ℝ) (t : ℕ) :
    (∫ ω : ℕ → Bool,
      (scalarSGDIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) z₀ t ω) ^ 2
        ∂bernoulliProductMeasure) =
      z₀ ^ 2 * ((1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2)) ^ t := by
  let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
  have hmeas_χ : ∀ k, Measurable (χ k) := measurable_twoPointSignal_coord a
  have hindep_χ : iIndepFun χ bernoulliProductMeasure := iIndepFun_boolEval (twoPointSignal a)
  have hstep_int : ∀ k : ℕ,
      (∫ ω : ℕ → Bool, (1 - lam * χ k ω) ^ 2 ∂bernoulliProductMeasure) =
        (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) := by
    intro k
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) k
    let g : Bool → ℝ := fun b ↦ (1 - lam * twoPointSignal a b) ^ 2
    have hg_meas : Measurable g := Measurable.of_discrete
    change (∫ ω : ℕ → Bool, g (Function.eval k ω) ∂bernoulliProductMeasure) = _
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply k) hg_meas.stronglyMeasurable,
      bernoulliProductMeasure_def, hmp.map_eq, integral_uniformBoolMeasure]
    simp [g]
  induction t with
  | zero => simp [integral_const, probReal_univ]
  | succ k ih =>
      have hdisj : Disjoint ({k} : Finset ℕ) (Finset.range k) :=
        Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
      have hfin := hindep_χ.indepFun_finset ({k} : Finset ℕ) (Finset.range k) hdisj hmeas_χ
      have hleft_meas :
          Measurable (fun x : ({k} : Finset ℕ) → ℝ ↦
            (1 - lam * x ⟨k, Finset.mem_singleton_self k⟩) ^ 2) :=
        (measurable_const.sub (measurable_const.mul (measurable_pi_apply _))).pow_const 2
      have hright_meas :
          Measurable (fun y : Finset.range k → ℝ ↦
            ((∏ j : Finset.range k, (1 - lam * y j)) * z₀) ^ 2) :=
        ((Finset.measurable_prod Finset.univ fun j _ ↦
          measurable_const.sub
            (measurable_const.mul (measurable_pi_apply j))).mul_const z₀).pow_const 2
      have hind_step :
          IndepFun (fun ω : ℕ → Bool ↦ (1 - lam * χ k ω) ^ 2)
            (fun ω : ℕ → Bool ↦ (scalarSGDIterate lam χ z₀ k ω) ^ 2)
            bernoulliProductMeasure := by
        have hcomp := hfin.comp hleft_meas hright_meas
        have hr_eq :
            ((fun y : Finset.range k → ℝ ↦
                ((∏ j : Finset.range k, (1 - lam * y j)) * z₀) ^ 2) ∘
              (fun ω (j : Finset.range k) ↦ χ j.1 ω)) =
              fun ω ↦ (scalarSGDIterate lam χ z₀ k ω) ^ 2 := by
          ext ω; simp only [Function.comp_apply, scalarSGDIterate_eq_prod]
          rw [Finset.prod_coe_sort (Finset.range k) (fun j ↦ 1 - lam * χ j ω)]
        rwa [hr_eq] at hcomp
      have hsq_eq :
          (fun ω : ℕ → Bool ↦ (scalarSGDIterate lam χ z₀ (k + 1) ω) ^ 2) =
            fun ω ↦ (1 - lam * χ k ω) ^ 2 * (scalarSGDIterate lam χ z₀ k ω) ^ 2 := by
        ext ω; simp only [scalarSGDIterate_succ]; ring
      rw [hsq_eq, hind_step.integral_fun_mul_eq_mul_integral
        (((measurable_const.sub
          (measurable_const.mul (hmeas_χ k))).pow_const 2).aestronglyMeasurable)
        (((measurable_scalarSGDIterate_twoPoint lam a z₀ k).pow_const 2).aestronglyMeasurable),
        hstep_int k, ih, pow_succ]
      ring

/-- **Exact second-moment formula for the anti-diagonal mode on the two-point model**:
for all `lam, a, w₀, u₀ : ℝ` and `t : ℕ`,
$$\mathbb{E}[(w_t - u_t)^2] = (w_0 - u_0)^2 \left(\frac{1}{2}\bigl((1 - \lambda)^2 +
(1 - \lambda a)^2\bigr)\right)^t.$$ -/
theorem integral_sq_bilinear_sub_twoPoint (lam a w₀ u₀ : ℝ) (t : ℕ) :
    (∫ ω, (bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
        bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) ^ 2
      ∂bernoulliProductMeasure) =
      (w₀ - u₀) ^ 2 * ((1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2)) ^ t := by
  have hfun :
      (fun ω : ℕ → Bool ↦
        (bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) ^ 2) =
        fun ω ↦
          (scalarSGDIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) (w₀ - u₀) t ω) ^ 2 := by
    ext ω; rw [bilinear_sub_eq_scalarSGDIterate]
  rw [hfun]
  exact integral_sq_scalarSGDIterate_twoPoint lam a (w₀ - u₀) t

/-- **Exact $L_2$-norm stability threshold for the anti-diagonal mode on the two-point model**:
when `w₀ ≠ u₀`, `w_t - u_t` is $L_2$-stable at `0` if and only if
`(1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) < 1`. -/
theorem isLpStable_two_bilinear_sub_twoPoint_iff {lam a w₀ u₀ : ℝ} (hwu : w₀ ≠ u₀) :
    IsLpStable bernoulliProductMeasure 2
      (fun t ω ↦ bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
        bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) 0 ↔
      (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) < 1 := by
  let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
  have hsub_eq :
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) =
        scalarSGDIterate lam χ (w₀ - u₀) := by
    ext t ω; exact bilinear_sub_eq_scalarSGDIterate lam χ w₀ u₀ t ω
  rw [hsub_eq, isLpStable_iff_bochner (by norm_num : (0 : ℝ) < 2)
    (fun t ↦ (measurable_scalarSGDIterate_twoPoint lam a (w₀ - u₀) t).aestronglyMeasurable)]
  have hnorm_sq : ∀ t (ω : ℕ → Bool),
      ‖scalarSGDIterate lam χ (w₀ - u₀) t ω - 0‖ ^ (2 : ℝ) =
        (scalarSGDIterate lam χ (w₀ - u₀) t ω) ^ 2 := by
    intro t ω; rw [sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hint_all : ∀ t : ℕ,
      Integrable (fun ω : ℕ → Bool ↦ ‖scalarSGDIterate lam χ (w₀ - u₀) t ω - 0‖ ^ (2 : ℝ))
        bernoulliProductMeasure := fun t ↦ by
    simpa only [hnorm_sq t] using integrable_sq_scalarSGDIterate_twoPoint lam a (w₀ - u₀) t
  have hboch_eq :
      (fun t : ℕ ↦
        ∫ ω : ℕ → Bool, ‖scalarSGDIterate lam χ (w₀ - u₀) t ω - 0‖ ^ (2 : ℝ)
          ∂bernoulliProductMeasure) =
        fun t : ℕ ↦ (w₀ - u₀) ^ 2 * ((1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2)) ^ t := by
    ext t; simp only [hnorm_sq t]; exact integral_sq_scalarSGDIterate_twoPoint lam a (w₀ - u₀) t
  rw [hboch_eq]
  refine ⟨fun ⟨_, htend⟩ ↦ ?_, fun hlt ↦ ⟨Eventually.of_forall hint_all, ?_⟩⟩
  · by_contra hnot_lt
    have hge : 1 ≤ (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) := not_lt.mp hnot_lt
    have hc_pos : 0 < (w₀ - u₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hwu)
    have hlower : ∀ t : ℕ,
        (w₀ - u₀) ^ 2 ≤ (w₀ - u₀) ^ 2 * ((1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2)) ^ t :=
      fun t ↦ le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hge)
    have hlim_ge : (w₀ - u₀) ^ 2 ≤ 0 := ge_of_tendsto' htend hlower
    linarith
  · have hr_nonneg : 0 ≤ (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) := by positivity
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hlt).const_mul ((w₀ - u₀) ^ 2)

private lemma scalarSGDIterate_boolEval_probabilisticStability_of_lt_one {lam : ℝ} {g : Bool → ℝ}
    (hlt : |(1 - lam * g true) * (1 - lam * g false)| < 1) (z₀ : ℝ) :
    IsProbabilisticallyStable bernoulliProductMeasure
      (scalarSGDIterate lam (fun k (ω : ℕ → Bool) ↦ g (ω k)) z₀) 0 := by
  by_cases hz₀ : z₀ = 0
  · have hfun0 : scalarSGDIterate lam (fun k (ω : ℕ → Bool) ↦ g (ω k)) z₀ = fun _ _ ↦ 0 := by
      ext t ω; simp [scalarSGDIterate_eq_prod, hz₀]
    exact hfun0 ▸ isProbabilisticallyStable_zero bernoulliProductMeasure
  · by_cases hzero_prod : (1 - lam * g true) * (1 - lam * g false) = 0
    · refine scalarSGDIterate_probabilisticStability_of_zero_step_pos
        (iIndepFun_boolEval g) (identDistrib_boolEval g) ?_ z₀
      rcases mul_eq_zero.mp hzero_prod with h1 | h2
      · have hsub : {ω : ℕ → Bool | ω 0 = true} ⊆ {ω | 1 - lam * g (ω 0) = 0} := by
          intro ω hω; change ω 0 = true at hω; simp [hω, h1]
        exact lt_of_lt_of_le (bernoulliProductMeasure_eval_zero_eq_pos true) (measure_mono hsub)
      · have hsub : {ω : ℕ → Bool | ω 0 = false} ⊆ {ω | 1 - lam * g (ω 0) = 0} := by
          intro ω hω; change ω 0 = false at hω; simp [hω, h2]
        exact lt_of_lt_of_le (bernoulliProductMeasure_eval_zero_eq_pos false) (measure_mono hsub)
    · have h1 : 1 - lam * g true ≠ 0 := left_ne_zero_of_mul hzero_prod
      have h2 : 1 - lam * g false ≠ 0 := right_ne_zero_of_mul hzero_prod
      have hnonzero : ∀ᵐ ω : ℕ → Bool ∂bernoulliProductMeasure, 1 - lam * g (ω 0) ≠ 0 :=
        Eventually.of_forall fun ω ↦ by cases hω : ω 0 <;> simp [h1, h2]
      obtain ⟨hint, hint_eq⟩ := integrable_and_integral_bool_eval (fun b ↦ Real.log |1 - lam * g b|)
      have hmean_neg :
          ∫ ω : ℕ → Bool, Real.log |1 - lam * g (ω 0)| ∂bernoulliProductMeasure < 0 := by
        rw [hint_eq, integral_twoPointBoolMeasure,
          ← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2), ← abs_mul]
        exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (abs_pos.mpr hzero_prod) hlt)
      exact (scalarSGDIterate_probabilisticStability_iff (iIndepFun_boolEval g)
        (identDistrib_boolEval g) hnonzero hint hz₀ hmean_neg.ne).mpr hmean_neg

private lemma not_scalarSGDIterate_boolEval_probabilisticStability_of_one_lt {lam : ℝ} {g : Bool →
    ℝ}
    (hgt : 1 < |(1 - lam * g true) * (1 - lam * g false)|) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
        (scalarSGDIterate lam (fun k (ω : ℕ → Bool) ↦ g (ω k)) z₀) 0 := by
  have hne : (1 - lam * g true) * (1 - lam * g false) ≠ 0 := by
    intro h0; simp [h0] at hgt; linarith
  have h1 : 1 - lam * g true ≠ 0 := left_ne_zero_of_mul hne
  have h2 : 1 - lam * g false ≠ 0 := right_ne_zero_of_mul hne
  have hnonzero : ∀ᵐ ω : ℕ → Bool ∂bernoulliProductMeasure, 1 - lam * g (ω 0) ≠ 0 :=
    Eventually.of_forall fun ω ↦ by cases hω : ω 0 <;> simp [h1, h2]
  obtain ⟨hint, hint_eq⟩ := integrable_and_integral_bool_eval (fun b ↦ Real.log |1 - lam * g b|)
  have hmean_pos :
      0 < ∫ ω : ℕ → Bool, Real.log |1 - lam * g (ω 0)| ∂bernoulliProductMeasure := by
    rw [hint_eq, integral_twoPointBoolMeasure,
      ← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2), ← abs_mul]
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  rw [scalarSGDIterate_probabilisticStability_iff (iIndepFun_boolEval g)
    (identDistrib_boolEval g) hnonzero hint hz₀ hmean_pos.ne']
  exact not_lt.mpr hmean_pos.le

/-- Anti-diagonal probabilistic stability on the two-point model whenever
`|(1 - lam) * (1 - lam * a)| < 1` (covering both the zero-step absorption case
`(1 - lam) * (1 - lam * a) = 0` and the negative-Lyapunov SLLN case). -/
theorem bilinear_sub_twoPoint_probabilisticStability_of_lt_one {lam a : ℝ}
    (hlt : |(1 - lam) * (1 - lam * a)| < 1) (w₀ u₀ : ℝ) :
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
        bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) 0 := by
  have hsub_eq :
      (fun t (ω : ℕ → Bool) ↦
        bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) (w₀ - u₀) := by
    ext t ω; exact bilinear_sub_eq_scalarSGDIterate lam _ w₀ u₀ t ω
  have hlt' : |(1 - lam * twoPointSignal a true) * (1 - lam * twoPointSignal a false)| < 1 := by
    simpa only [twoPointSignal_true, twoPointSignal_false, mul_one] using hlt
  rw [hsub_eq]
  exact scalarSGDIterate_boolEval_probabilisticStability_of_lt_one
    (g := twoPointSignal a) hlt' (w₀ - u₀)

/-- Anti-diagonal instability on the two-point model whenever `1 < |(1 - lam) * (1 - lam * a)|`
and `w₀ ≠ u₀`. -/
theorem not_bilinear_sub_twoPoint_probabilisticStability_of_one_lt {lam a : ℝ}
    (hgt : 1 < |(1 - lam) * (1 - lam * a)|) {w₀ u₀ : ℝ} (hwu : w₀ ≠ u₀) :
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
        (fun t ω ↦ bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) 0 := by
  have hsub_eq :
      (fun t (ω : ℕ → Bool) ↦
        bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω -
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) (w₀ - u₀) := by
    ext t ω; exact bilinear_sub_eq_scalarSGDIterate lam _ w₀ u₀ t ω
  have hgt' : 1 < |(1 - lam * twoPointSignal a true) * (1 - lam * twoPointSignal a false)| := by
    simpa only [twoPointSignal_true, twoPointSignal_false, mul_one] using hgt
  rw [hsub_eq]
  exact not_scalarSGDIterate_boolEval_probabilisticStability_of_one_lt
    (g := twoPointSignal a) hgt' (sub_ne_zero.mpr hwu)

/-- Diagonal probabilistic stability on the two-point model whenever
`|(1 + lam) * (1 + lam * a)| < 1` (covering both the zero-step absorption case
`(1 + lam) * (1 + lam * a) = 0` and the negative-Lyapunov SLLN case). -/
theorem bilinear_add_twoPoint_probabilisticStability_of_lt_one {lam a : ℝ}
    (hlt : |(1 + lam) * (1 + lam * a)| < 1) (w₀ u₀ : ℝ) :
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω +
        bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) 0 := by
  have hadd_eq :
      (fun t (ω : ℕ → Bool) ↦
        bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω +
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ -twoPointSignal a (ω' k)) (w₀ + u₀) := by
    ext t ω; exact bilinear_add_eq_scalarSGDIterate lam _ w₀ u₀ t ω
  have halg :
      (1 - lam * (-twoPointSignal a true)) * (1 - lam * (-twoPointSignal a false)) =
        (1 + lam) * (1 + lam * a) := by
    simp only [twoPointSignal_true, twoPointSignal_false]; ring
  rw [hadd_eq]
  exact scalarSGDIterate_boolEval_probabilisticStability_of_lt_one
    (g := fun b ↦ -twoPointSignal a b) (halg ▸ hlt) (w₀ + u₀)

/-- Diagonal instability on the two-point model whenever `1 < |(1 + lam) * (1 + lam * a)|`
and `w₀ ≠ -u₀`. -/
theorem not_bilinear_add_twoPoint_probabilisticStability_of_one_lt {lam a : ℝ}
    (hgt : 1 < |(1 + lam) * (1 + lam * a)|) {w₀ u₀ : ℝ} (hwu : w₀ ≠ -u₀) :
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
        (fun t ω ↦ bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω +
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) 0 := by
  have hadd_eq :
      (fun t (ω : ℕ → Bool) ↦
        bilinearWIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω +
          bilinearUIterate lam (fun k ω' ↦ twoPointSignal a (ω' k)) w₀ u₀ t ω) =
        scalarSGDIterate lam (fun k ω' ↦ -twoPointSignal a (ω' k)) (w₀ + u₀) := by
    ext t ω; exact bilinear_add_eq_scalarSGDIterate lam _ w₀ u₀ t ω
  have halg :
      (1 - lam * (-twoPointSignal a true)) * (1 - lam * (-twoPointSignal a false)) =
        (1 + lam) * (1 + lam * a) := by
    simp only [twoPointSignal_true, twoPointSignal_false]; ring
  rw [hadd_eq]
  exact not_scalarSGDIterate_boolEval_probabilisticStability_of_one_lt
    (g := fun b ↦ -twoPointSignal a b) (halg ▸ hgt)
    (fun hsum ↦ hwu (eq_neg_of_add_eq_zero_left hsum))

/-- **Phase Ia (line 382)**: correct learning with both probabilistic stability and $L_2$-norm
stability (`w_t - u_t →_{L_2} 0`), while `w_t + u_t` diverges. -/
@[expose] def IsPhaseIa (lam a : ℝ) : Prop :=
  |(1 - lam) * (1 - lam * a)| < 1 ∧
    (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) < 1 ∧
    1 < |(1 + lam) * (1 + lam * a)|

/-- Definitional expansion of `IsPhaseIa`. -/
lemma isPhaseIa_def (lam a : ℝ) :
    IsPhaseIa lam a = (|(1 - lam) * (1 - lam * a)| < 1 ∧
      (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) < 1 ∧ 1 < |(1 + lam) * (1 + lam * a)|) := rfl

/-- **Phase Ib (line 383)**: correct learning with probabilistic stability without $L_2$-norm
stability (`w_t - u_t →_p 0`, `w_t - u_t ↛_{L_2} 0`), while `w_t + u_t` diverges. -/
@[expose] def IsPhaseIb (lam a : ℝ) : Prop :=
  |(1 - lam) * (1 - lam * a)| < 1 ∧
    1 ≤ (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) ∧
    1 < |(1 + lam) * (1 + lam * a)|

/-- Definitional expansion of `IsPhaseIb`. -/
lemma isPhaseIb_def (lam a : ℝ) :
    IsPhaseIb lam a = (|(1 - lam) * (1 - lam * a)| < 1 ∧
      1 ≤ (1 / 2) * ((1 - lam) ^ 2 + (1 - lam * a) ^ 2) ∧ 1 < |(1 + lam) * (1 + lam * a)|) := rfl

/-- **Phase II (line 384)**: incorrect learning under probabilistic stability (`w_t - u_t` diverges,
while `w_t + u_t →_p 0`). -/
@[expose] def IsPhaseII (lam a : ℝ) : Prop :=
  1 < |(1 - lam) * (1 - lam * a)| ∧ |(1 + lam) * (1 + lam * a)| < 1

/-- Definitional expansion of `IsPhaseII`. -/
lemma isPhaseII_def (lam a : ℝ) :
    IsPhaseII lam a = (1 < |(1 - lam) * (1 - lam * a)| ∧ |(1 + lam) * (1 + lam * a)| < 1) := rfl

/-- **Phase III (line 385)**: convergence to the low-rank saddle point (`w_t - u_t →_p 0` and
`w_t + u_t →_p 0`). -/
@[expose] def IsPhaseIII (lam a : ℝ) : Prop :=
  |(1 - lam) * (1 - lam * a)| < 1 ∧ |(1 + lam) * (1 + lam * a)| < 1

/-- Definitional expansion of `IsPhaseIII`. -/
lemma isPhaseIII_def (lam a : ℝ) :
    IsPhaseIII lam a = (|(1 - lam) * (1 - lam * a)| < 1 ∧ |(1 + lam) * (1 + lam * a)| < 1) := rfl

/-- **Phase IV (line 386)**: completely unstable (`w_t - u_t` and `w_t + u_t` both diverge in
probability). -/
@[expose] def IsPhaseIV (lam a : ℝ) : Prop :=
  1 < |(1 - lam) * (1 - lam * a)| ∧ 1 < |(1 + lam) * (1 + lam * a)|

/-- Definitional expansion of `IsPhaseIV`. -/
lemma isPhaseIV_def (lam a : ℝ) :
    IsPhaseIV lam a = (1 < |(1 - lam) * (1 - lam * a)| ∧ 1 < |(1 + lam) * (1 + lam * a)|) := rfl

/-- **Mutual exclusivity of mean-square convergence (Phase Ia) and saddle convergence (Phase III)
(line 389)**. -/
theorem IsPhaseIa.not_isPhaseIII {lam a : ℝ} (h : IsPhaseIa lam a) : ¬ IsPhaseIII lam a := by
  intro h3; linarith [h.2.2, h3.2]

/-- Phases Ia and Ib are mutually exclusive. -/
theorem IsPhaseIa.not_isPhaseIb {lam a : ℝ} (h : IsPhaseIa lam a) : ¬ IsPhaseIb lam a := by
  intro hb; linarith [h.2.1, hb.2.1]

/-- Phases Ia and II are mutually exclusive. -/
theorem IsPhaseIa.not_isPhaseII {lam a : ℝ} (h : IsPhaseIa lam a) : ¬ IsPhaseII lam a := by
  intro h2; linarith [h.1, h2.1]

/-- Phases Ia and IV are mutually exclusive. -/
theorem IsPhaseIa.not_isPhaseIV {lam a : ℝ} (h : IsPhaseIa lam a) : ¬ IsPhaseIV lam a := by
  intro h4; linarith [h.1, h4.1]

/-- Phases III and IV are mutually exclusive. -/
theorem IsPhaseIII.not_isPhaseIV {lam a : ℝ} (h : IsPhaseIII lam a) : ¬ IsPhaseIV lam a := by
  intro h4; linarith [h.1, h4.1]

/-- Concrete witness `(lam, a) = (1 / 2, 1 / 2)` for Phase Ia (`-1 < a`). -/
theorem isPhaseIa_witness : IsPhaseIa (1 / 2) (1 / 2) := by unfold IsPhaseIa; norm_num

/-- Concrete witness `(lam, a) = (5 / 2, 1 / 5)` for Phase Ib (`-1 < a`). -/
theorem isPhaseIb_witness : IsPhaseIb (5 / 2) (1 / 5) := by unfold IsPhaseIb; norm_num

/-- Concrete witness `(lam, a) = (8 / 5, -3 / 4)` for Phase II (`-1 < a`). -/
theorem isPhaseII_witness : IsPhaseII (8 / 5) (-3 / 4) := by unfold IsPhaseII; norm_num

/-- Concrete witness `(lam, a) = (6 / 5, -3 / 4)` for Phase III (`-1 < a`). -/
theorem isPhaseIII_witness : IsPhaseIII (6 / 5) (-3 / 4) := by unfold IsPhaseIII; norm_num

/-- Concrete witness `(lam, a) = (3, 1)` for Phase IV (`-1 < a`). -/
theorem isPhaseIV_witness : IsPhaseIV 3 1 := by unfold IsPhaseIV; norm_num

/-- **Dynamical behavior in Phase Ia (line 382)**: for any off-diagonal initialization
`w₀ ≠ u₀`, `w₀ ≠ -u₀`, `w_t - u_t` is both $L_2$-stable and probabilistically stable at `0`,
while `w_t + u_t` is not probabilistically stable at `0`. -/
theorem IsPhaseIa.dynamical_behavior {lam a : ℝ} (h : IsPhaseIa lam a)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀) :
    let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
    IsLpStable bernoulliProductMeasure 2
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 :=
  ⟨(isLpStable_two_bilinear_sub_twoPoint_iff hwu_sub).mpr h.2.1,
   bilinear_sub_twoPoint_probabilisticStability_of_lt_one h.1 w₀ u₀,
   not_bilinear_add_twoPoint_probabilisticStability_of_one_lt h.2.2 hwu_add⟩

/-- **Dynamical behavior in Phase Ib (line 383)**: for any off-diagonal initialization
`w₀ ≠ u₀`, `w₀ ≠ -u₀`, `w_t - u_t` is probabilistically stable at `0` without being
$L_2$-stable at `0`, while `w_t + u_t` is not probabilistically stable at `0`. -/
theorem IsPhaseIb.dynamical_behavior {lam a : ℝ} (h : IsPhaseIb lam a)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀) :
    let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    ¬ IsLpStable bernoulliProductMeasure 2
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 :=
  ⟨bilinear_sub_twoPoint_probabilisticStability_of_lt_one h.1 w₀ u₀,
   fun hLp ↦ not_lt.mpr h.2.1 ((isLpStable_two_bilinear_sub_twoPoint_iff hwu_sub).mp hLp),
   not_bilinear_add_twoPoint_probabilisticStability_of_one_lt h.2.2 hwu_add⟩

/-- **Dynamical behavior in Phase II (line 384)**: for any initialization with `w₀ ≠ u₀`,
`w_t - u_t` fails probabilistic stability at `0`, while `w_t + u_t` is probabilistically stable
at `0`. -/
theorem IsPhaseII.dynamical_behavior {lam a : ℝ} (h : IsPhaseII lam a)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) :
    let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 :=
  ⟨not_bilinear_sub_twoPoint_probabilisticStability_of_one_lt h.1 hwu_sub,
   bilinear_add_twoPoint_probabilisticStability_of_lt_one h.2 w₀ u₀⟩

/-- **Dynamical behavior in Phase III (line 385)**: for every initialization `(w₀, u₀)`, both
modes `w_t - u_t` and `w_t + u_t` as well as both coordinates `w_t` and `u_t` converge to the
low-rank saddle `(0, 0)` in probability. -/
theorem IsPhaseIII.dynamical_behavior {lam a : ℝ} (h : IsPhaseIII lam a) (w₀ u₀ : ℝ) :
    let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    IsProbabilisticallyStable bernoulliProductMeasure (bilinearWIterate lam χ w₀ u₀) 0 ∧
    IsProbabilisticallyStable bernoulliProductMeasure (bilinearUIterate lam χ w₀ u₀) 0 := by
  have hsub := bilinear_sub_twoPoint_probabilisticStability_of_lt_one h.1 w₀ u₀
  have hadd := bilinear_add_twoPoint_probabilisticStability_of_lt_one h.2 w₀ u₀
  obtain ⟨hw, hu⟩ := bilinear_probabilisticStability_of_sub_and_add hsub hadd
  exact ⟨hsub, hadd, hw, hu⟩

/-- **Dynamical behavior in Phase IV (line 386)**: for any off-diagonal initialization
`w₀ ≠ u₀`, `w₀ ≠ -u₀`, both `w_t - u_t` and `w_t + u_t` fail probabilistic stability at `0`. -/
theorem IsPhaseIV.dynamical_behavior {lam a : ℝ} (h : IsPhaseIV lam a)
    {w₀ u₀ : ℝ} (hwu_sub : w₀ ≠ u₀) (hwu_add : w₀ ≠ -u₀) :
    let χ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointSignal a (ω k)
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω - bilinearUIterate lam χ w₀ u₀ t ω) 0 ∧
    ¬ IsProbabilisticallyStable bernoulliProductMeasure
      (fun t ω ↦ bilinearWIterate lam χ w₀ u₀ t ω + bilinearUIterate lam χ w₀ u₀ t ω) 0 :=
  ⟨not_bilinear_sub_twoPoint_probabilisticStability_of_one_lt h.1 hwu_sub,
   not_bilinear_add_twoPoint_probabilisticStability_of_one_lt h.2 hwu_add⟩

end TwoPointPhaseDiagram

end Papers.arxiv_2303_13093
