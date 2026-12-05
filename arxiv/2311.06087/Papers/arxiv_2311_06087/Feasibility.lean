module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06087.OneCycle
public import Papers.arxiv_2311_06087.TransientBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Impulsive Control Problem Specifications and 1-Cycle Output-Corridor Feasibility

This module formalizes the impulsive dosing control problem statements from Section IV and the
necessary and sufficient 1-cycle output-corridor feasibility conditions from Section V of Medvedev,
Proskurnikov, and Zhusubaliyev, *Impulsive feedback control for dosing applications*
(`arXiv:2311.06087v1`):

1. **Impulsive control problem specifications**: `Papers.«arxiv-2311.06087».InOutputCorridor`,
   `Papers.«arxiv-2311.06087».SolvesControlProblem1`,
   `Papers.«arxiv-2311.06087».solvesControlProblem1_of_isSchurStable`, and
   `Papers.«arxiv-2311.06087».SolvesControlProblem2`, formalizing Control Problem 1 (stabilizing a
   desired $(\lambda,
   T)$ 1-cycle) and Control Problem 2 (stabilizing a 1-cycle whose nonlinear Wiener output remains
   within $[y_{\min}, y_{\max}]$).
2. **Necessary feasibility bounds (`Corollary 1`)**:
`Papers.«arxiv-2311.06087».oneCycle_necess_bounds` and
   `Papers.«arxiv-2311.06087».oneCycle_necess_lam_max`, deriving the two-sided dose inequality
   $\frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (1 - e^{-a_1 T}) \le \lambda \le
   \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\max} (e^{a_1 T} - 1)$ and the minimal dose cap
   $\lambda_{\max} \ge \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (1 - e^{-a_1 T_{\min}})$ from the
   transient asymptotic envelopes in `TransientBounds.lean`.
3. **Exponential sufficient feasibility condition (`Corollary 2`)**:
   `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_le` and
   `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_lt`, constructing an explicit
   dose
   $\lambda \in [0, \lambda_{\max}]$ keeping the periodic Wiener output inside
   $[y_{\min}, y_{\max}]$ whenever $e^{a_1 T} \bar{y}_{\min} < \bar{y}_{\max}$ and
   $\lambda_{\max} \ge \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (e^{a_1 T} - 1)$.
4. **Exact profile characterization and optimal minimal dose (`Lemma 2`)**:
   `Papers.«arxiv-2311.06087».xiProfile_pos`,
   `Papers.«arxiv-2311.06087».oneCycleWienerOutput_mem_Icc_iff`,
   `Papers.«arxiv-2311.06087».xiProfileMax`, `Papers.«arxiv-2311.06087».xiProfileMin`,
   `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_iff`,
   `Papers.«arxiv-2311.06087».optimalOneCycleDose`, and
   `Papers.«arxiv-2311.06087».isLeast_oneCycle_inOutputCorridor_dose`, establishing the sharp ratio
   criterion
   $\frac{\max_{\tau \in [0, T]} \xi_T(\tau)}{\min_{\tau \in [0, T]} \xi_T(\tau)} \le
   \frac{\bar{y}_{\max}}{\bar{y}_{\min}}$ and the minimal feasible dose
   $\lambda_{\mathrm{opt}} = \frac{\bar{y}_{\min}}{\min_{\tau \in [0, T]} \xi_T(\tau)}$.

## Main declarations

- `Papers.«arxiv-2311.06087».InOutputCorridor`, `Papers.«arxiv-2311.06087».SolvesControlProblem1`,
  `Papers.«arxiv-2311.06087».solvesControlProblem1_of_isSchurStable`,
  `Papers.«arxiv-2311.06087».SolvesControlProblem2`.
- `Papers.«arxiv-2311.06087».oneCycle_necess_bounds`,
  `Papers.«arxiv-2311.06087».oneCycle_necess_lam_max`.
- `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_le`,
  `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_lt`.
- `Papers.«arxiv-2311.06087».xiProfile_eq_dotProduct_exp_oneCyclePostJump`,
  `Papers.«arxiv-2311.06087».xiProfile_pos`,
  `Papers.«arxiv-2311.06087».oneCycleWienerOutput_mem_Icc_iff`,
  `Papers.«arxiv-2311.06087».xiProfileMax`, `Papers.«arxiv-2311.06087».xiProfileMin`,
  `Papers.«arxiv-2311.06087».xiProfileMin_pos`, `Papers.«arxiv-2311.06087».xiProfileMax_pos`,
  `Papers.«arxiv-2311.06087».xiProfileMin_le_xiProfileMax`,
  `Papers.«arxiv-2311.06087».exists_mem_Icc_xiProfile_eq_xiProfileMin`,
  `Papers.«arxiv-2311.06087».exists_mem_Icc_xiProfile_eq_xiProfileMax`,
  `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_iff`,
  `Papers.«arxiv-2311.06087».optimalOneCycleDose`,
  `Papers.«arxiv-2311.06087».isLeast_oneCycle_inOutputCorridor_dose`.

## Source correspondence

- Section IV (`\label{sec:problems}`, lines 161–167) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - Control Problem 1, Control Problem 2, and `\eqref{eq:range-open}`:
    `Papers.«arxiv-2311.06087».InOutputCorridor`,
    `Papers.«arxiv-2311.06087».SolvesControlProblem1`,
    `Papers.«arxiv-2311.06087».solvesControlProblem1_of_isSchurStable`,
    `Papers.«arxiv-2311.06087».SolvesControlProblem2`.
- Section V.A (`\label{cor.1}`, `\eqref{eq:necess_bounds}`, lines 244–267) of `ecc24.tex`
  (`arXiv:2311.06087v1`):
  - Corollary 1: `Papers.«arxiv-2311.06087».oneCycle_necess_bounds`,
    `Papers.«arxiv-2311.06087».oneCycle_necess_lam_max`.
- Section V.B (`\label{cor.2}`, `\eqref{eq:1-cycle-suffic-simple1}`, lines 274–298) of `ecc24.tex`
  (`arXiv:2311.06087v1`):
  - Corollary 2: `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_le`,
    `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_of_exp_lt`.
- Section V.B (`\label{lem:suffic}`, `\eqref{eq:1-cycle-suffic}`, `\eqref{eq:1-cycle-suffic2}`,
  lines 302–341) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - Lemma 2: `Papers.«arxiv-2311.06087».xiProfile_eq_dotProduct_exp_oneCyclePostJump`,
    `Papers.«arxiv-2311.06087».xiProfile_pos`,
    `Papers.«arxiv-2311.06087».oneCycleWienerOutput_mem_Icc_iff`,
    `Papers.«arxiv-2311.06087».xiProfileMax`, `Papers.«arxiv-2311.06087».xiProfileMin`,
    `Papers.«arxiv-2311.06087».exists_oneCycle_inOutputCorridor_iff`,
    `Papers.«arxiv-2311.06087».optimalOneCycleDose`,
    `Papers.«arxiv-2311.06087».isLeast_oneCycle_inOutputCorridor_dose`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_06087

open Dynamics

/-! ### 1. Impulsive control problem specifications -/

section ControlProblems

/-- Output-corridor specification $y(t) \in [y_{\min}, y_{\max}]$ for all $t \ge t_0$. -/
def InOutputCorridor (y_min y_max t₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, y t ∈ Set.Icc y_min y_max

/-- Definitional expansion of `Papers.«arxiv-2311.06087».InOutputCorridor`. -/
theorem inOutputCorridor_def (y_min y_max t₀ : ℝ) (y : ℝ → ℝ) :
    InOutputCorridor y_min y_max t₀ y = (∀ t ≥ t₀, y t ∈ Set.Icc y_min y_max) := rfl

@[simp, grind =]
lemma inOutputCorridor_iff {y_min y_max t₀ : ℝ} {y : ℝ → ℝ} :
    InOutputCorridor y_min y_max t₀ y ↔ ∀ t ≥ t₀, y t ∈ Set.Icc y_min y_max := Iff.rfl

/-- Control Problem 1 (`\section{IMPULSIVE CONTROL PROBLEM}`): admissible pulse-modulation
functions $(\Phi, F)$ render the $(\lambda, T)$ 1-cycle fixed point
$X = \lambda (I - e^{T A})^{-1} e^{T A} B$ a locally asymptotically stable fixed point of the
closed-loop return map $Q$ with $\Phi(C X) = T$ and $F(C X) = \lambda$. -/
def SolvesControlProblem1 (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ₁ Φ₂ F₁ F₂ lam T : ℝ) (Φ F : ℝ → ℝ) : Prop :=
  IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F ∧
    let X := oneCycleFixedPoint A B lam T
    returnMap A B C Φ F X = X ∧
      Φ (dotProduct C X) = T ∧
      F (dotProduct C X) = lam ∧
      IsDiscreteLocallyAsymptoticallyStable (returnMap A B C Φ F) X

/-- Definitional expansion of `Papers.«arxiv-2311.06087».SolvesControlProblem1`. -/
theorem solvesControlProblem1_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ₁ Φ₂ F₁ F₂ lam T : ℝ) (Φ F : ℝ → ℝ) :
    SolvesControlProblem1 A B C Φ₁ Φ₂ F₁ F₂ lam T Φ F =
      (IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F ∧
        let X := oneCycleFixedPoint A B lam T
        returnMap A B C Φ F X = X ∧
          Φ (dotProduct C X) = T ∧
          F (dotProduct C X) = lam ∧
          IsDiscreteLocallyAsymptoticallyStable (returnMap A B C Φ F) X) := rfl

/-- Sufficient Jacobian criterion for `Papers.«arxiv-2311.06087».SolvesControlProblem1`: an
admissible modulation
pair matching $(\lambda, T)$ at $C X$ with Schur-stable return-map Jacobian solves Control
Problem 1. -/
theorem solvesControlProblem1_of_isSchurStable {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {Φ₁ Φ₂ F₁ F₂ lam T dF dPhi : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (hU : IsUnit (1 - NormedSpace.exp (T • A)))
    (hT : Φ (dotProduct C (oneCycleFixedPoint A B lam T)) = T)
    (hlam : F (dotProduct C (oneCycleFixedPoint A B lam T)) = lam)
    (hdF : HasDerivAt F dF (dotProduct C (oneCycleFixedPoint A B lam T)))
    (hdPhi : HasDerivAt Φ dPhi (dotProduct C (oneCycleFixedPoint A B lam T)))
    (hSchur : (returnJacobian A B C (oneCycleFixedPoint A B lam T) T dF dPhi).IsSchurStable) :
    SolvesControlProblem1 A B C Φ₁ Φ₂ F₁ F₂ lam T Φ F := by
  have hfix := returnMap_oneCycleFixedPoint (A := A) (B := B) (C := C) hU hT hlam
  exact ⟨hMod, hfix, hT, hlam,
    isDiscreteLocallyAsymptoticallyStable_returnMap hfix hT hdF hdPhi hSchur⟩

/-- Control Problem 2 (`\section{IMPULSIVE CONTROL PROBLEM}`): admissible pulse-modulation
functions $(\Phi, F)$ stabilize a 1-cycle with positive parameters $(\lambda, T)$ whose steady
nonlinear Wiener output $y(t)$ remains inside the prescribed range $[y_{\min}, y_{\max}]$ for
all $t \ge t_0$. -/
def SolvesControlProblem2 (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ₁ Φ₂ F₁ F₂ y_min y_max t₀ : ℝ) (Φ F : ℝ → ℝ) : Prop :=
  ∃ lam T : ℝ, 0 < lam ∧ 0 < T ∧
    SolvesControlProblem1 A B C Φ₁ Φ₂ F₁ F₂ lam T Φ F ∧
    InOutputCorridor y_min y_max t₀ (oneCycleWienerOutput C₅₀ γ A B C t₀ lam T)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».SolvesControlProblem2`. -/
theorem solvesControlProblem2_def (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ₁ Φ₂ F₁ F₂ y_min y_max t₀ : ℝ) (Φ F : ℝ → ℝ) :
    SolvesControlProblem2 C₅₀ γ A B C Φ₁ Φ₂ F₁ F₂ y_min y_max t₀ Φ F =
      (∃ lam T : ℝ, 0 < lam ∧ 0 < T ∧
        SolvesControlProblem1 A B C Φ₁ Φ₂ F₁ F₂ lam T Φ F ∧
        InOutputCorridor y_min y_max t₀ (oneCycleWienerOutput C₅₀ γ A B C t₀ lam T)) := rfl

end ControlProblems

/-! ### 2. Necessary feasibility condition (`Corollary 1`) -/

section NecessaryCondition

private lemma one_sub_exp_neg_mul_pos_feas {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    0 < 1 - Real.exp (-a * T) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha hT]))

private lemma exp_mul_sub_one_pos_feas {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    0 < Real.exp (a * T) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hT))

/-- Necessary 1-cycle dose bounds (`Corollary 1`, `\eqref{eq:necess_bounds}`): if the 1-cycle with
parameters $(\lambda, T)$ keeps the nonlinear Wiener output inside $[y_{\min}, y_{\max}]$ on
$[t_0, \infty)$, then
$\frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (1 - e^{-a_1 T}) \le \lambda \le
\frac{a_2 a_3}{g_1 g_2} \bar{y}_{\max} (e^{a_1 T} - 1)$,
where $\bar{y}_{\min} = \varphi^{-1}(y_{\max})$ and $\bar{y}_{\max} = \varphi^{-1}(y_{\min})$. -/
theorem oneCycle_necess_bounds {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max lam T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_lt : y_min < y_max) (hy_max : y_max ≤ 100)
    (hlam : 0 ≤ lam) (hT : 0 < T)
    (hcorr : InOutputCorridor y_min y_max t₀
      (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ lam T)) :
    (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_max * (1 - Real.exp (-a₁ * T)) ≤ lam ∧
      lam ≤ (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_min * (Real.exp (a₁ * T) - 1) := by
  let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let yBar := oneCycleLinearOutput A cascadeInput cascadeOutput t₀ lam T
  have hyBar_Icc : ∀ t ≥ t₀,
      yBar t ∈ Set.Icc (hillPDInv C₅₀ γ y_max) (hillPDInv C₅₀ γ y_min) := fun t ht ↦ by
    have hy_mem : hillPD C₅₀ γ (yBar t) ∈ Set.Icc y_min y_max := by
      simpa only [oneCycleWienerOutput_eq_hillPD, yBar, A] using hcorr t ht
    exact (mem_Icc_hillPD_iff hC hγ
      (oneCycleLinearOutput_nonneg t₀ ha₁ ha₂ ha₃ hg₁.le hg₂.le hlam hT ht)
      hy_min hy_lt.le hy_max).mp hy_mem
  have hup := isBoundedUnder_and_limsup_impulsiveLinearOutput_le (t₀ := t₀)
    (X₀ := oneCycleFixedPoint A cascadeInput lam T) (TSeq := fun _ ↦ T) (lamSeq := fun _ ↦ lam)
    ha₁ ha₂ ha₃ hg₁ hg₂ (fun _ ↦ hlam) (fun _ ↦ le_rfl) hT (fun _ ↦ le_rfl)
  have hlo := isBoundedUnder_and_liminf_impulsiveLinearOutput_ge (t₀ := t₀)
    (X₀ := oneCycleFixedPoint A cascadeInput lam T) (TSeq := fun _ ↦ T) (lamSeq := fun _ ↦ lam)
    ha₁ ha₂ ha₃ hg₁ hg₂ hlam (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hT (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hlimsup_ge : hillPDInv C₅₀ γ y_max ≤ Filter.limsup yBar atTop :=
    le_limsup_of_le hup.1 fun b hb ↦ by
      obtain ⟨t, ht₀, htb⟩ := ((eventually_ge_atTop t₀).and hb).exists
      exact (hyBar_Icc t ht₀).1.trans htb
  have hliminf_le : Filter.liminf yBar atTop ≤ hillPDInv C₅₀ γ y_min :=
    liminf_le_of_le hlo.1 fun b hb ↦ by
      obtain ⟨t, ht₀, htb⟩ := ((eventually_ge_atTop t₀).and hb).exists
      exact htb.trans (hyBar_Icc t ht₀).2
  have hupper_env : hillPDInv C₅₀ γ y_max ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ lam T :=
    hlimsup_ge.trans hup.2.2
  have hlower_env : transientLowerBound a₁ a₂ a₃ g₁ g₂ lam T ≤ hillPDInv C₅₀ γ y_min :=
    hlo.2.2.trans hliminf_le
  have ha23 : 0 < a₂ * a₃ := mul_pos ha₂ ha₃
  have hg12 : 0 < g₁ * g₂ := mul_pos hg₁ hg₂
  have h1e : 0 < 1 - Real.exp (-a₁ * T) := one_sub_exp_neg_mul_pos_feas ha₁ hT
  have he1 : 0 < Real.exp (a₁ * T) - 1 := exp_mul_sub_one_pos_feas ha₁ hT
  refine ⟨?_, ?_⟩
  · rw [transientUpperBound_def] at hupper_env
    have hmul := mul_le_mul_of_nonneg_left hupper_env (div_pos ha23 hg12).le
    have hcancel : (a₂ * a₃) / (g₁ * g₂) * ((g₁ * g₂) / (a₂ * a₃) *
        (lam / (1 - Real.exp (-a₁ * T)))) = lam / (1 - Real.exp (-a₁ * T)) := by
      field_simp [ha23.ne', hg12.ne']
    rw [hcancel, le_div_iff₀ h1e] at hmul
    exact hmul
  · rw [transientLowerBound_eq_div_exp_sub_one ha₁ hT] at hlower_env
    have hmul := mul_le_mul_of_nonneg_left hlower_env (div_pos ha23 hg12).le
    have hcancel : (a₂ * a₃) / (g₁ * g₂) * ((g₁ * g₂) / (a₂ * a₃) *
        (lam / (Real.exp (a₁ * T) - 1))) = lam / (Real.exp (a₁ * T) - 1) := by
      field_simp [ha23.ne', hg12.ne']
    rw [hcancel, div_le_iff₀ he1] at hmul
    exact hmul

/-- Minimal dose-cap bound (`Corollary 1`): if a feasible 1-cycle satisfies $\lambda \le
\lambda_{\max}$ and $T \ge T_{\min} > 0$, then
$\lambda_{\max} \ge \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (1 - e^{-a_1 T_{\min}})$. -/
theorem oneCycle_necess_lam_max {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max lam T lam_max T_min : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_lt : y_min < y_max) (hy_max : y_max ≤ 100)
    (hlam : 0 ≤ lam) (hlam_le : lam ≤ lam_max) (hT_min : 0 < T_min) (hT_ge : T_min ≤ T)
    (hcorr : InOutputCorridor y_min y_max t₀
      (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ lam T)) :
    (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_max * (1 - Real.exp (-a₁ * T_min)) ≤ lam_max := by
  have hT : 0 < T := lt_of_lt_of_le hT_min hT_ge
  have hnec := (oneCycle_necess_bounds hC hγ ha₁ ha₂ ha₃ hg₁ hg₂ hy_min hy_lt hy_max
    hlam hT hcorr).1
  have hyBar_nn : 0 ≤ hillPDInv C₅₀ γ y_max :=
    hillPDInv_nonneg hC (hy_min.trans hy_lt) hy_max
  have hexp_le : 1 - Real.exp (-a₁ * T_min) ≤ 1 - Real.exp (-a₁ * T) := by
    have hmul := mul_le_mul_of_nonneg_left hT_ge ha₁.le
    linarith [Real.exp_le_exp.mpr (show -a₁ * T ≤ -a₁ * T_min by linarith)]
  have hpref_nn : 0 ≤ (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_max :=
    mul_nonneg (div_nonneg (mul_pos ha₂ ha₃).le (mul_pos hg₁ hg₂).le) hyBar_nn
  exact (mul_le_mul_of_nonneg_left hexp_le hpref_nn).trans (hnec.trans hlam_le)

end NecessaryCondition

/-! ### 3. Exponential sufficient feasibility condition (`Corollary 2`) -/

section SimpleSufficientCondition

/-- Sufficient 1-cycle feasibility condition (`Corollary 2`, `\eqref{eq:1-cycle-suffic-simple1}`):
if $T > 0$ and $\lambda_{\max}$ satisfy $e^{a_1 T} \bar{y}_{\min} \le \bar{y}_{\max}$ and
$\lambda_{\max} \ge \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (e^{a_1 T} - 1)$, then
$\lambda = \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (e^{a_1 T} - 1) \in [0, \lambda_{\max}]$ yields a
1-cycle keeping the nonlinear Wiener output inside $[y_{\min}, y_{\max}]$ on $[t_0, \infty)$. -/
theorem exists_oneCycle_inOutputCorridor_of_exp_le
    {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max lam_max T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_lt : y_min < y_max) (hy_max : y_max ≤ 100)
    (hT : 0 < T)
    (hexp : Real.exp (a₁ * T) * hillPDInv C₅₀ γ y_max ≤ hillPDInv C₅₀ γ y_min)
    (hlam_max :
      (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_max * (Real.exp (a₁ * T) - 1) ≤ lam_max) :
    ∃ lam ∈ Set.Icc 0 lam_max,
      InOutputCorridor y_min y_max t₀
        (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ lam T) := by
  let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let yBar_min := hillPDInv C₅₀ γ y_max
  let yBar_max := hillPDInv C₅₀ γ y_min
  let lam := (a₂ * a₃) / (g₁ * g₂) * yBar_min * (Real.exp (a₁ * T) - 1)
  have ha23 : 0 < a₂ * a₃ := mul_pos ha₂ ha₃
  have hg12 : 0 < g₁ * g₂ := mul_pos hg₁ hg₂
  have hyBar_min_nn : 0 ≤ yBar_min := hillPDInv_nonneg hC (hy_min.trans hy_lt) hy_max
  have he1 : 0 < Real.exp (a₁ * T) - 1 := exp_mul_sub_one_pos_feas ha₁ hT
  have hlam_nn : 0 ≤ lam := mul_nonneg (mul_nonneg (div_pos ha23 hg12).le hyBar_min_nn) he1.le
  have hlow_eq : transientLowerBound a₁ a₂ a₃ g₁ g₂ lam T = yBar_min := by
    rw [transientLowerBound_eq_div_exp_sub_one ha₁ hT]
    dsimp only [lam]
    field_simp [ha23.ne', hg12.ne', he1.ne']
  have hup_le : transientUpperBound a₁ a₂ a₃ g₁ g₂ lam T ≤ yBar_max := by
    rw [transientUpperBound_eq_exp_mul_transientLowerBound, hlow_eq]
    exact hexp
  refine ⟨lam, ⟨hlam_nn, hlam_max⟩, fun t ht ↦ ?_⟩
  let yBar := oneCycleLinearOutput A cascadeInput cascadeOutput t₀ lam T
  have hper : ∀ k : ℕ, yBar (t + (k : ℝ) * T) = yBar t := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hshift : t + ((m + 1 : ℕ) : ℝ) * T = (t + (m : ℝ) * T) + T := by push_cast; ring
      have hge : t₀ ≤ t + (m : ℝ) * T := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hT.le]
      dsimp only [yBar]
      rw [hshift, oneCycleLinearOutput_add_period t₀ lam ha₁ ha₂ ha₃ hT hge]
      exact ih
  have hfreq : Filter.Frequently (fun s ↦ yBar s = yBar t) atTop := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk⟩ := exists_nat_ge ((N - t) / T)
    refine ⟨t + (k : ℝ) * T, ?_, hper k⟩
    have hmul : N - t ≤ (k : ℝ) * T := (div_le_iff₀ hT).mp hk
    linarith
  have hyBar_ge : yBar_min ≤ yBar t := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_le_impulsiveLinearOutput (t₀ := t₀)
      (X₀ := oneCycleFixedPoint A cascadeInput lam T) (TSeq := fun _ ↦ T) (lamSeq := fun _ ↦ lam)
      ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn (fun _ ↦ le_rfl) (fun _ ↦ hT) (fun _ ↦ le_rfl)
      (tendsto_firingTime_atTop_of_le (t₀ := t₀) hT fun _ ↦ le_rfl) hε
    obtain ⟨s, hs_eq, hs_ev⟩ := (hfreq.and_eventually hev).exists
    change transientLowerBound a₁ a₂ a₃ g₁ g₂ lam T - ε ≤ yBar s at hs_ev
    rw [hlow_eq, hs_eq] at hs_ev
    linarith
  have hyBar_le : yBar t ≤ yBar_max := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_impulsiveLinearOutput_le (t₀ := t₀)
      (X₀ := oneCycleFixedPoint A cascadeInput lam T) (TSeq := fun _ ↦ T) (lamSeq := fun _ ↦ lam)
      ha₁ ha₂ ha₃ hg₁ hg₂ (fun _ ↦ hlam_nn) (fun _ ↦ le_rfl) hT (fun _ ↦ le_rfl) hε
    obtain ⟨s, hs_eq, hs_ev⟩ := (hfreq.and_eventually hev).exists
    change yBar s ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ lam T + ε at hs_ev
    rw [hs_eq] at hs_ev
    linarith
  rw [oneCycleWienerOutput_eq_hillPD]
  exact (mem_Icc_hillPD_iff hC hγ
    (oneCycleLinearOutput_nonneg t₀ ha₁ ha₂ ha₃ hg₁.le hg₂.le hlam_nn hT ht)
    hy_min hy_lt.le hy_max).mpr ⟨hyBar_ge, hyBar_le⟩

/-- Strict-inequality statement of `Corollary 2` (`\eqref{eq:1-cycle-suffic-simple1}`): if
$e^{a_1 T} \bar{y}_{\min} < \bar{y}_{\max}$ and
$\lambda_{\max} \ge \frac{a_2 a_3}{g_1 g_2} \bar{y}_{\min} (e^{a_1 T} - 1)$, then there exists
$\lambda \in [0, \lambda_{\max}]$ whose 1-cycle satisfies the output corridor constraint. -/
theorem exists_oneCycle_inOutputCorridor_of_exp_lt
    {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max lam_max T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_lt : y_min < y_max) (hy_max : y_max ≤ 100)
    (hT : 0 < T)
    (hexp : Real.exp (a₁ * T) * hillPDInv C₅₀ γ y_max < hillPDInv C₅₀ γ y_min)
    (hlam_max :
      (a₂ * a₃) / (g₁ * g₂) * hillPDInv C₅₀ γ y_max * (Real.exp (a₁ * T) - 1) ≤ lam_max) :
    ∃ lam ∈ Set.Icc 0 lam_max,
      InOutputCorridor y_min y_max t₀
        (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ lam T) :=
  exists_oneCycle_inOutputCorridor_of_exp_le hC hγ ha₁ ha₂ ha₃ hg₁ hg₂ hy_min hy_lt hy_max
    hT hexp.le hlam_max

end SimpleSufficientCondition

/-! ### 4. Necessary and sufficient profile characterization (`Lemma 2`) -/

section ProfileCharacterization

/-- Identity $\xi_T(\tau) = C e^{\tau A} X_{\mathrm{post}}(1, T)$ expressing the normalized
1-cycle profile via the unit-dose post-jump state (`\eqref{eq:1-cycle-suffic}`). -/
theorem xiProfile_eq_dotProduct_exp_oneCyclePostJump (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (T τ : ℝ) :
    xiProfile A B C T τ =
      dotProduct C (NormedSpace.exp (τ • A) *ᵥ oneCyclePostJump A B 1 T) := by
  rw [xiProfile_def, oneCyclePostJump_def, one_smul]

private lemma exp_cascadeMatrix_one_zero_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (hg₁ : 0 < g₁) (hT : 0 < T) :
    0 < NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 1 0 := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let f : ℝ → ℝ := fun s ↦ Real.exp (a₁ * s) * NormedSpace.exp (s • A) 1 0
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt f (g₁ * Real.exp ((a₁ - a₂) * s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (a₁ * r)) (Real.exp (a₁ * s) * a₁) s := by
      simpa using ((hasDerivAt_id s).const_mul a₁).exp
    have hent : HasDerivAt (fun r ↦ NormedSpace.exp (r • A) 1 0)
        (g₁ * Real.exp (-a₂ * s) - a₁ * NormedSpace.exp (s • A) 1 0) s := by
      refine (Matrix.hasDerivAt_exp_smul_const_apply A s 1 0).congr_deriv ?_
      dsimp only [A]
      rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_one_one,
        exp_cascadeMatrix_one_two]
      simp only [cascadeMatrix_zero_zero, cascadeMatrix_one_zero, cascadeMatrix_two_zero, zero_mul,
        add_zero]
      ring
    refine (hexp.mul hent).congr_deriv ?_
    have hexp_add : Real.exp (a₁ * s) * Real.exp (-a₂ * s) = Real.exp ((a₁ - a₂) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (a₁ * s) * a₁ * NormedSpace.exp (s • A) 1 0 +
          Real.exp (a₁ * s) * (g₁ * Real.exp (-a₂ * s) - a₁ * NormedSpace.exp (s • A) 1 0) =
          g₁ * (Real.exp (a₁ * s) * Real.exp (-a₂ * s)) := by ring
      _ = g₁ * Real.exp ((a₁ - a₂) * s) := by rw [hexp_add]
  have hf_mono : StrictMono f :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hf_deriv s).deriv]
      exact mul_pos hg₁ (Real.exp_pos _)
  have hf0 : f 0 = 0 := by simp [f]
  have hfT : 0 < f T := by rw [← hf0]; exact hf_mono hT
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (a₁ * T))).mp hfT

private lemma exp_cascadeMatrix_two_one_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (hg₂ : 0 < g₂) (hT : 0 < T) :
    0 < NormedSpace.exp (T • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 2 1 := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let f : ℝ → ℝ := fun s ↦ Real.exp (a₂ * s) * NormedSpace.exp (s • A) 2 1
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt f (g₂ * Real.exp ((a₂ - a₃) * s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (a₂ * r)) (Real.exp (a₂ * s) * a₂) s := by
      simpa using ((hasDerivAt_id s).const_mul a₂).exp
    have hent : HasDerivAt (fun r ↦ NormedSpace.exp (r • A) 2 1)
        (g₂ * Real.exp (-a₃ * s) - a₂ * NormedSpace.exp (s • A) 2 1) s := by
      refine (Matrix.hasDerivAt_exp_smul_const_apply A s 2 1).congr_deriv ?_
      dsimp only [A]
      rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_two_two]
      simp only [cascadeMatrix_zero_one, cascadeMatrix_one_one, cascadeMatrix_two_one, mul_zero,
        zero_add]
      ring
    refine (hexp.mul hent).congr_deriv ?_
    have hexp_add : Real.exp (a₂ * s) * Real.exp (-a₃ * s) = Real.exp ((a₂ - a₃) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (a₂ * s) * a₂ * NormedSpace.exp (s • A) 2 1 +
          Real.exp (a₂ * s) * (g₂ * Real.exp (-a₃ * s) - a₂ * NormedSpace.exp (s • A) 2 1) =
          g₂ * (Real.exp (a₂ * s) * Real.exp (-a₃ * s)) := by ring
      _ = g₂ * Real.exp ((a₂ - a₃) * s) := by rw [hexp_add]
  have hf_mono : StrictMono f :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hf_deriv s).deriv]
      exact mul_pos hg₂ (Real.exp_pos _)
  have hf0 : f 0 = 0 := by simp [f]
  have hfT : 0 < f T := by rw [← hf0]; exact hf_mono hT
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (a₂ * T))).mp hfT

/-- Strict positivity $\xi_T(\tau) > 0$ of the normalized 1-cycle output profile for all
$\tau \ge 0$ whenever $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, and $T > 0$ (even without assuming
distinct clearance rates). -/
theorem xiProfile_pos {a₁ a₂ a₃ g₁ g₂ T τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hT : 0 < T) (hτ : 0 ≤ τ) :
    0 < xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T τ := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  set E := NormedSpace.exp (T • A)
  set z := (1 - E)⁻¹ *ᵥ cascadeInput
  have hU := isUnit_one_sub_exp_cascadeMatrix (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ hT
  have hdet : IsUnit (1 - E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hz_eq : (1 - E) *ᵥ z = cascadeInput := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hz0 : 0 < z 0 := by
    have h0 := congr_fun hz_eq 0
    simp only [E, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), exp_cascadeMatrix_zero_zero,
      exp_cascadeMatrix_zero_one, exp_cascadeMatrix_zero_two, sub_zero, zero_mul, add_zero,
      cascadeInput_zero] at h0
    have hprod : 0 < (1 - Real.exp (-a₁ * T)) * z 0 := by linarith
    exact pos_of_mul_pos_right hprod (one_sub_exp_neg_mul_pos_feas ha₁ hT).le
  have hz1 : 0 < z 1 := by
    have h1 := congr_fun hz_eq 1
    simp only [E, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), exp_cascadeMatrix_one_one,
      exp_cascadeMatrix_one_two, zero_sub, sub_zero, zero_mul, add_zero, cascadeInput_one] at h1
    have hE10 : 0 < E 1 0 := exp_cascadeMatrix_one_zero_pos hg₁ hT
    have hprod : 0 < (1 - Real.exp (-a₂ * T)) * z 1 := by
      have heq : (1 - Real.exp (-a₂ * T)) * z 1 = E 1 0 * z 0 := by linarith
      rw [heq]; exact mul_pos hE10 hz0
    exact pos_of_mul_pos_right hprod (one_sub_exp_neg_mul_pos_feas ha₂ hT).le
  have hz2 : 0 < z 2 := by
    have h2 := congr_fun hz_eq 2
    simp only [E, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), exp_cascadeMatrix_two_two,
      zero_sub, cascadeInput_two] at h2
    have hEnn := isEntrywiseNonneg_exp_cascadeMatrix (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
      hg₁.le hg₂.le hT.le
    have hE21 : 0 < E 2 1 := exp_cascadeMatrix_two_one_pos hg₂ hT
    have hprod : 0 < (1 - Real.exp (-a₃ * T)) * z 2 := by
      have heq : (1 - Real.exp (-a₃ * T)) * z 2 = E 2 0 * z 0 + E 2 1 * z 1 := by linarith
      rw [heq]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hEnn.apply 2 0) hz0.le) (mul_pos hE21 hz1)
    exact pos_of_mul_pos_right hprod (one_sub_exp_neg_mul_pos_feas ha₃ hT).le
  have hEτ := isEntrywiseNonneg_exp_cascadeMatrix (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
    hg₁.le hg₂.le hτ
  rw [xiProfile_def, dotProduct_cascadeOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    exp_cascadeMatrix_two_two]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (hEτ.apply 2 0) hz0.le) (mul_nonneg (hEτ.apply 2 1) hz1.le))
    (mul_pos (Real.exp_pos _) hz2)

/-- First assertion of `Lemma 2` (`\eqref{eq:1-cycle-suffic}`): for $\lambda \ge 0$ and $T > 0$,
the $(\lambda, T)$ 1-cycle satisfies $y(t) \in [y_{\min}, y_{\max}]$ for all $t \ge t_0$ if and
only if $\bar{y}_{\min} \le \lambda \xi_T(\tau) \le \bar{y}_{\max}$ for all
$\tau \in [0, T]$. -/
theorem oneCycleWienerOutput_mem_Icc_iff {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max lam T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hy_min : 0 < y_min) (hy_le : y_min ≤ y_max) (hy_max : y_max ≤ 100)
    (hlam : 0 ≤ lam) (hT : 0 < T) :
    InOutputCorridor y_min y_max t₀
        (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ lam T) ↔
      ∀ τ ∈ Set.Icc 0 T,
        lam * xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T τ ∈
          Set.Icc (hillPDInv C₅₀ γ y_max) (hillPDInv C₅₀ γ y_min) := by
  let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let yBar := oneCycleLinearOutput A cascadeInput cascadeOutput t₀ lam T
  have h1 : InOutputCorridor y_min y_max t₀
      (oneCycleWienerOutput C₅₀ γ A cascadeInput cascadeOutput t₀ lam T) ↔
      yBar '' Set.Ici t₀ ⊆ Set.Icc (hillPDInv C₅₀ γ y_max) (hillPDInv C₅₀ γ y_min) := by
    constructor
    · rintro hcorr _ ⟨t, ht, rfl⟩
      have hy_mem : hillPD C₅₀ γ (yBar t) ∈ Set.Icc y_min y_max := by
        simpa only [oneCycleWienerOutput_eq_hillPD, yBar, A] using hcorr t ht
      exact (mem_Icc_hillPD_iff hC hγ
        (oneCycleLinearOutput_nonneg t₀ ha₁ ha₂ ha₃ hg₁ hg₂ hlam hT ht)
        hy_min hy_le hy_max).mp hy_mem
    · intro hsub t ht
      have hyBar_mem : yBar t ∈ Set.Icc (hillPDInv C₅₀ γ y_max) (hillPDInv C₅₀ γ y_min) :=
        hsub ⟨t, ht, rfl⟩
      rw [oneCycleWienerOutput_eq_hillPD]
      exact (mem_Icc_hillPD_iff hC hγ
        (oneCycleLinearOutput_nonneg t₀ ha₁ ha₂ ha₃ hg₁ hg₂ hlam hT ht)
        hy_min hy_le hy_max).mpr hyBar_mem
  rw [h1, image_oneCycleLinearOutput_Ici t₀ lam ha₁ ha₂ ha₃ hT]
  exact Set.image_subset_iff

/-- Maximum value $\max_{\tau \in [0, T]} \xi_T(\tau)$ of the normalized 1-cycle profile on
$[0, T]$. -/
noncomputable def xiProfileMax (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) : ℝ :=
  sSup (xiProfile A B C T '' Set.Icc 0 T)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».xiProfileMax`. -/
theorem xiProfileMax_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) :
    xiProfileMax A B C T = sSup (xiProfile A B C T '' Set.Icc 0 T) := rfl

/-- Minimum value $\min_{\tau \in [0, T]} \xi_T(\tau)$ of the normalized 1-cycle profile on
$[0, T]$. -/
noncomputable def xiProfileMin (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) : ℝ :=
  sInf (xiProfile A B C T '' Set.Icc 0 T)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».xiProfileMin`. -/
theorem xiProfileMin_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) :
    xiProfileMin A B C T = sInf (xiProfile A B C T '' Set.Icc 0 T) := rfl

private lemma isCompact_image_xiProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (T : ℝ) :
    IsCompact (xiProfile A B C T '' Set.Icc 0 T) :=
  isCompact_Icc.image (continuous_xiProfile A B C T)

private lemma nonempty_image_xiProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    (xiProfile A B C T '' Set.Icc 0 T).Nonempty :=
  ⟨xiProfile A B C T 0, 0, Set.left_mem_Icc.mpr hT, rfl⟩

/-- Lower bound $\min_{\tau \in [0, T]} \xi_T(\tau) \le \xi_T(\tau)$ for $\tau \in [0, T]$. -/
theorem xiProfileMin_le_xiProfile (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    xiProfileMin A B C T ≤ xiProfile A B C T τ :=
  csInf_le (isCompact_image_xiProfile A B C T).bddBelow ⟨τ, hτ, rfl⟩

/-- Upper bound $\xi_T(\tau) \le \max_{\tau \in [0, T]} \xi_T(\tau)$ for $\tau \in [0, T]$. -/
theorem xiProfile_le_xiProfileMax (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    xiProfile A B C T τ ≤ xiProfileMax A B C T :=
  le_csSup (isCompact_image_xiProfile A B C T).bddAbove ⟨τ, hτ, rfl⟩

/-- Attainment of `Papers.«arxiv-2311.06087».xiProfileMin` at some $\tau_{\min} \in [0, T]$ when $T
\ge 0$. -/
theorem exists_mem_Icc_xiProfile_eq_xiProfileMin (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ τ ∈ Set.Icc 0 T, xiProfile A B C T τ = xiProfileMin A B C T := by
  obtain ⟨τ, hτ, heq⟩ :=
    (isCompact_image_xiProfile A B C T).sInf_mem (nonempty_image_xiProfile A B C hT)
  exact ⟨τ, hτ, heq⟩

/-- Attainment of `Papers.«arxiv-2311.06087».xiProfileMax` at some $\tau_{\max} \in [0, T]$ when $T
\ge 0$. -/
theorem exists_mem_Icc_xiProfile_eq_xiProfileMax (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ τ ∈ Set.Icc 0 T, xiProfile A B C T τ = xiProfileMax A B C T := by
  obtain ⟨τ, hτ, heq⟩ :=
    (isCompact_image_xiProfile A B C T).sSup_mem (nonempty_image_xiProfile A B C hT)
  exact ⟨τ, hτ, heq⟩

/-- Ordering `xiProfileMin ≤ xiProfileMax` whenever $T \ge 0$. -/
theorem xiProfileMin_le_xiProfileMax (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    xiProfileMin A B C T ≤ xiProfileMax A B C T :=
  csInf_le_csSup (nonempty_image_xiProfile A B C hT)
    (isCompact_image_xiProfile A B C T).bddBelow
    (isCompact_image_xiProfile A B C T).bddAbove

/-- Strict positivity $\min_{\tau \in [0, T]} \xi_T(\tau) > 0$ for the cascaded PK realization
when $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, and $T > 0$. -/
theorem xiProfileMin_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    0 < xiProfileMin (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T := by
  obtain ⟨τ, hτ, heq⟩ :=
    exists_mem_Icc_xiProfile_eq_xiProfileMin (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput
      cascadeOutput hT.le
  rw [← heq]
  exact xiProfile_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT hτ.1

/-- Strict positivity $\max_{\tau \in [0, T]} \xi_T(\tau) > 0$ for the cascaded PK realization
when $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, and $T > 0$. -/
theorem xiProfileMax_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    0 < xiProfileMax (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T :=
  lt_of_lt_of_le (xiProfileMin_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT)
    (xiProfileMin_le_xiProfileMax _ _ _ hT.le)

/-- Optimal minimal bolus dose
$\lambda_{\mathrm{opt}} = \frac{\bar{y}_{\min}}{\min_{\tau \in [0, T]} \xi_T(\tau)}$ for a
given period $T$. -/
noncomputable def optimalOneCycleDose (C₅₀ γ y_max : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (T : ℝ) : ℝ :=
  hillPDInv C₅₀ γ y_max / xiProfileMin A B C T

/-- Definitional expansion of `Papers.«arxiv-2311.06087».optimalOneCycleDose`. -/
theorem optimalOneCycleDose_def (C₅₀ γ y_max : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (T : ℝ) :
    optimalOneCycleDose C₅₀ γ y_max A B C T =
      hillPDInv C₅₀ γ y_max / xiProfileMin A B C T := rfl

/-- Second assertion of `Lemma 2` (`\eqref{eq:1-cycle-suffic2}`): a nonnegative bolus dose
$\lambda \ge 0$ yielding a $T$-periodic 1-cycle inside $[y_{\min}, y_{\max}]$ exists if and only
if $\frac{\max_{\tau \in [0, T]} \xi_T(\tau)}{\min_{\tau \in [0, T]} \xi_T(\tau)} \le
\frac{\bar{y}_{\max}}{\bar{y}_{\min}}$. -/
theorem exists_oneCycle_inOutputCorridor_iff {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_le : y_min ≤ y_max) (hy_max : y_max < 100) (hT : 0 < T) :
    (∃ lam : ℝ, 0 ≤ lam ∧
        InOutputCorridor y_min y_max t₀
          (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
            cascadeInput cascadeOutput t₀ lam T)) ↔
      xiProfileMax (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T /
          xiProfileMin (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T ≤
        hillPDInv C₅₀ γ y_min / hillPDInv C₅₀ γ y_max := by
  let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let yBar_min := hillPDInv C₅₀ γ y_max
  let yBar_max := hillPDInv C₅₀ γ y_min
  let m := xiProfileMin A cascadeInput cascadeOutput T
  let M := xiProfileMax A cascadeInput cascadeOutput T
  have hyBar_min_pos : 0 < yBar_min := hillPDInv_pos hC (hy_min.trans_le hy_le) hy_max
  have hm_pos : 0 < m := xiProfileMin_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT
  constructor
  · rintro ⟨lam, hlam, hcorr⟩
    have hprof := (oneCycleWienerOutput_mem_Icc_iff hC hγ ha₁ ha₂ ha₃ hg₁.le hg₂.le
      hy_min hy_le hy_max.le hlam hT).mp hcorr
    obtain ⟨τ_min, hτ_min, heq_min⟩ :=
      exists_mem_Icc_xiProfile_eq_xiProfileMin A cascadeInput cascadeOutput hT.le
    obtain ⟨τ_max, hτ_max, heq_max⟩ :=
      exists_mem_Icc_xiProfile_eq_xiProfileMax A cascadeInput cascadeOutput hT.le
    have hlow : yBar_min ≤ lam * m := by
      have h1 := (hprof τ_min hτ_min).1
      dsimp only [A] at heq_min
      dsimp only [yBar_min, m]
      rwa [heq_min] at h1
    have hhigh : lam * M ≤ yBar_max := by
      have h2 := (hprof τ_max hτ_max).2
      dsimp only [A] at heq_max
      dsimp only [yBar_max, M]
      rwa [heq_max] at h2
    have hlam_pos : 0 < lam := by
      by_contra hle
      push Not at hle
      have : lam = 0 := le_antisymm hle hlam
      rw [this, zero_mul] at hlow
      linarith
    rw [div_le_div_iff₀ hm_pos hyBar_min_pos]
    calc
      M * yBar_min ≤ M * (lam * m) := mul_le_mul_of_nonneg_left hlow
        (xiProfileMax_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT).le
      _ = (lam * M) * m := by ring
      _ ≤ yBar_max * m := mul_le_mul_of_nonneg_right hhigh hm_pos.le
  · intro hratio
    let lam_opt := optimalOneCycleDose C₅₀ γ y_max A cascadeInput cascadeOutput T
    have hlam_opt_nn : 0 ≤ lam_opt := div_nonneg hyBar_min_pos.le hm_pos.le
    refine ⟨lam_opt, hlam_opt_nn, ?_⟩
    rw [oneCycleWienerOutput_mem_Icc_iff hC hγ ha₁ ha₂ ha₃ hg₁.le hg₂.le
      hy_min hy_le hy_max.le hlam_opt_nn hT]
    intro τ hτ
    have hm_le : m ≤ xiProfile A cascadeInput cascadeOutput T τ :=
      xiProfileMin_le_xiProfile A cascadeInput cascadeOutput hτ
    have hM_ge : xiProfile A cascadeInput cascadeOutput T τ ≤ M :=
      xiProfile_le_xiProfileMax A cascadeInput cascadeOutput hτ
    have hratio' : yBar_min * M ≤ yBar_max * m := by
      have h := (div_le_div_iff₀ hm_pos hyBar_min_pos).mp hratio
      linarith [show M * yBar_min = yBar_min * M by ring]
    refine ⟨?_, ?_⟩
    · dsimp only [lam_opt, yBar_min, m]
      rw [optimalOneCycleDose_def, div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hm_le hyBar_min_pos.le
    · dsimp only [lam_opt, yBar_min, yBar_max, m]
      rw [optimalOneCycleDose_def, div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      exact (mul_le_mul_of_nonneg_left hM_ge hyBar_min_pos.le).trans hratio'

/-- Third assertion of `Lemma 2` (`\eqref{eq:1-cycle-suffic2}`): whenever the profile ratio
condition holds, $\lambda_{\mathrm{opt}} = \frac{\bar{y}_{\min}}{\min_{\tau \in [0, T]}
\xi_T(\tau)}$ is the least nonnegative bolus dose for which the $T$-periodic 1-cycle satisfies
$y(t) \in [y_{\min}, y_{\max}]$ on $[t_0, \infty)$. -/
theorem isLeast_oneCycle_inOutputCorridor_dose {C₅₀ γ a₁ a₂ a₃ g₁ g₂ t₀ y_min y_max T : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hy_min : 0 < y_min) (hy_le : y_min ≤ y_max) (hy_max : y_max < 100) (hT : 0 < T)
    (hratio :
      xiProfileMax (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T /
          xiProfileMin (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T ≤
        hillPDInv C₅₀ γ y_min / hillPDInv C₅₀ γ y_max) :
    IsLeast
      {lam : ℝ | 0 ≤ lam ∧
        InOutputCorridor y_min y_max t₀
          (oneCycleWienerOutput C₅₀ γ (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
            cascadeInput cascadeOutput t₀ lam T)}
      (optimalOneCycleDose C₅₀ γ y_max
        (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T) := by
  let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  let yBar_min := hillPDInv C₅₀ γ y_max
  let yBar_max := hillPDInv C₅₀ γ y_min
  let m := xiProfileMin A cascadeInput cascadeOutput T
  let M := xiProfileMax A cascadeInput cascadeOutput T
  have hyBar_min_pos : 0 < yBar_min := hillPDInv_pos hC (hy_min.trans_le hy_le) hy_max
  have hm_pos : 0 < m := xiProfileMin_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT
  let lam_opt := optimalOneCycleDose C₅₀ γ y_max A cascadeInput cascadeOutput T
  have hlam_opt_nn : 0 ≤ lam_opt := div_nonneg hyBar_min_pos.le hm_pos.le
  refine ⟨⟨hlam_opt_nn, ?_⟩, ?_⟩
  · rw [oneCycleWienerOutput_mem_Icc_iff hC hγ ha₁ ha₂ ha₃ hg₁.le hg₂.le
      hy_min hy_le hy_max.le hlam_opt_nn hT]
    intro τ hτ
    have hm_le : m ≤ xiProfile A cascadeInput cascadeOutput T τ :=
      xiProfileMin_le_xiProfile A cascadeInput cascadeOutput hτ
    have hM_ge : xiProfile A cascadeInput cascadeOutput T τ ≤ M :=
      xiProfile_le_xiProfileMax A cascadeInput cascadeOutput hτ
    have hratio' : yBar_min * M ≤ yBar_max * m := by
      have h := (div_le_div_iff₀ hm_pos hyBar_min_pos).mp hratio
      linarith [show M * yBar_min = yBar_min * M by ring]
    refine ⟨?_, ?_⟩
    · dsimp only [lam_opt, yBar_min, m]
      rw [optimalOneCycleDose_def, div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hm_le hyBar_min_pos.le
    · dsimp only [lam_opt, yBar_min, yBar_max, m]
      rw [optimalOneCycleDose_def, div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      exact (mul_le_mul_of_nonneg_left hM_ge hyBar_min_pos.le).trans hratio'
  · rintro lam ⟨hlam, hcorr⟩
    have hprof := (oneCycleWienerOutput_mem_Icc_iff hC hγ ha₁ ha₂ ha₃ hg₁.le hg₂.le
      hy_min hy_le hy_max.le hlam hT).mp hcorr
    obtain ⟨τ_min, hτ_min, heq_min⟩ :=
      exists_mem_Icc_xiProfile_eq_xiProfileMin A cascadeInput cascadeOutput hT.le
    have hlow : yBar_min ≤ lam * m := by
      have h1 := (hprof τ_min hτ_min).1
      dsimp only [A] at heq_min
      dsimp only [yBar_min, m]
      rwa [heq_min] at h1
    rw [optimalOneCycleDose_def, div_le_iff₀ hm_pos]
    exact hlow

end ProfileCharacterization

end Papers.arxiv_2311_06087

end
