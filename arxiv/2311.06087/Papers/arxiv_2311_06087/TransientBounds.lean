module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06087.ImpulsiveDynamics

import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Transient Output Bounds for the Three-Compartment Impulsive PK/PD Cascade

This module formalizes the asymptotic linear-block output bounds from Section V.A (`Lemma 1`) of
Medvedev, Proskurnikov, and Zhusubaliyev, *Impulsive feedback control for dosing applications*
(`arXiv:2311.06087v1`), in full parameter generality ($a_1, a_2, a_3 > 0$ and $g_1, g_2 > 0$,
without requiring distinct clearance rates or nonnegative initial states):

1. **Asymptotic output envelope expressions**: `Papers.«arxiv-2311.06087».transientUpperBound` and
   `Papers.«arxiv-2311.06087».transientLowerBound`, with positivity, monotonicity, $e^{a_1
   T}$-scaling, and
   $(e^{a_1 T^*} - 1)^{-1}$ denominator identities.
2. **First-compartment rollout and piecewise-`C¹` integrating-factor propagation**: exact
   first-compartment evolution (`Papers.«arxiv-2311.06087».preJumpState_cascade_zero_succ`,
   `Papers.«arxiv-2311.06087».impulsiveState_cascade_zero_eq_of_mem_Ico`) and eventual output bounds
   across the
   three-compartment cascade (`Papers.«arxiv-2311.06087».eventually_impulsiveLinearOutput_le`,
   `Papers.«arxiv-2311.06087».eventually_le_impulsiveLinearOutput`).
3. **Guarded `Filter.limsup` and `Filter.liminf` transient bounds**: explicit
   `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` proofs paired with sharp real
   `limsup`/`liminf` bounds for open-loop pulse schedules, autonomous closed-loop pulse-modulated
   feedback (`Papers.«arxiv-2311.06087».limsup_closedLoop_impulsiveLinearOutput_le`,
   `Papers.«arxiv-2311.06087».liminf_closedLoop_impulsiveLinearOutput_ge`), and continuous-output
   classical
   `Papers.«arxiv-2311.06087».IsImpulsiveSolution` trajectories.

## Main declarations

- `Papers.«arxiv-2311.06087».transientUpperBound`, `Papers.«arxiv-2311.06087».transientLowerBound`,
  `Papers.«arxiv-2311.06087».transientLowerBound_eq_div_exp_sub_one`,
  `Papers.«arxiv-2311.06087».transientUpperBound_eq_exp_mul_transientLowerBound`,
  `Papers.«arxiv-2311.06087».transientLowerBound_le_transientUpperBound`.
- `Papers.«arxiv-2311.06087».preJumpState_cascade_zero_succ`,
  `Papers.«arxiv-2311.06087».impulsiveState_cascade_zero_eq_of_mem_Ico`,
  `Papers.«arxiv-2311.06087».eventually_impulsiveLinearOutput_le`,
  `Papers.«arxiv-2311.06087».eventually_le_impulsiveLinearOutput`.
- `Papers.«arxiv-2311.06087».isBoundedUnder_and_limsup_impulsiveLinearOutput_le`,
  `Papers.«arxiv-2311.06087».limsup_impulsiveLinearOutput_le`,
  `Papers.«arxiv-2311.06087».isBoundedUnder_and_liminf_impulsiveLinearOutput_ge`,
  `Papers.«arxiv-2311.06087».liminf_impulsiveLinearOutput_ge`.
- `Papers.«arxiv-2311.06087».isBoundedUnder_and_limsup_closedLoop_impulsiveLinearOutput_le`,
  `Papers.«arxiv-2311.06087».limsup_closedLoop_impulsiveLinearOutput_le`,
  `Papers.«arxiv-2311.06087».limsup_closedLoop_impulsiveLinearOutput_le_modulation`,
  `Papers.«arxiv-2311.06087».isBoundedUnder_and_liminf_closedLoop_impulsiveLinearOutput_ge`,
  `Papers.«arxiv-2311.06087».liminf_closedLoop_impulsiveLinearOutput_ge`,
  `Papers.«arxiv-2311.06087».liminf_closedLoop_impulsiveLinearOutput_ge_modulation`.
- `Papers.«arxiv-2311.06087».IsImpulsiveSolution.eqOn_impulsiveLinearOutput_cascade`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.eventuallyEq_impulsiveLinearOutput_cascade`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.limsup_dotProduct_cascadeOutput_le`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.liminf_dotProduct_cascadeOutput_ge`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.limsup_closedLoop_dotProduct_cascadeOutput_le`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.liminf_closedLoop_dotProduct_cascadeOutput_ge`.

## Source correspondence

- Section V.A (`\label{lem.necess}`, `\eqref{eq.upper-bound1}`, `\eqref{eq.lower-bound1}`,
  lines 218–242) and line 263 of `ecc24.tex` (`arXiv:2311.06087v1`):
  - `\eqref{eq.upper-bound1}`: `Papers.«arxiv-2311.06087».transientUpperBound`,
    `Papers.«arxiv-2311.06087».eventually_impulsiveLinearOutput_le`,
    `Papers.«arxiv-2311.06087».isBoundedUnder_and_limsup_impulsiveLinearOutput_le`,
    `Papers.«arxiv-2311.06087».limsup_impulsiveLinearOutput_le`,
    `Papers.«arxiv-2311.06087».isBoundedUnder_and_limsup_closedLoop_impulsiveLinearOutput_le`,
    `Papers.«arxiv-2311.06087».limsup_closedLoop_impulsiveLinearOutput_le`,
    `Papers.«arxiv-2311.06087».limsup_closedLoop_impulsiveLinearOutput_le_modulation`,
    `Papers.«arxiv-2311.06087».IsImpulsiveSolution.limsup_dotProduct_cascadeOutput_le`,
    `Papers.«arxiv-2311.06087».IsImpulsiveSolution.limsup_closedLoop_dotProduct_cascadeOutput_le`.
  - `\eqref{eq.lower-bound1}` & line 263: `Papers.«arxiv-2311.06087».transientLowerBound`,
    `Papers.«arxiv-2311.06087».transientLowerBound_eq_div_exp_sub_one`,
    `Papers.«arxiv-2311.06087».transientUpperBound_eq_exp_mul_transientLowerBound`,
    `Papers.«arxiv-2311.06087».eventually_le_impulsiveLinearOutput`,
    `Papers.«arxiv-2311.06087».isBoundedUnder_and_liminf_impulsiveLinearOutput_ge`,
    `Papers.«arxiv-2311.06087».liminf_impulsiveLinearOutput_ge`,
    `Papers.«arxiv-2311.06087».isBoundedUnder_and_liminf_closedLoop_impulsiveLinearOutput_ge`,
    `Papers.«arxiv-2311.06087».liminf_closedLoop_impulsiveLinearOutput_ge`,
    `Papers.«arxiv-2311.06087».liminf_closedLoop_impulsiveLinearOutput_ge_modulation`,
    `Papers.«arxiv-2311.06087».IsImpulsiveSolution.liminf_dotProduct_cascadeOutput_ge`,
    `Papers.«arxiv-2311.06087».IsImpulsiveSolution.liminf_closedLoop_dotProduct_cascadeOutput_ge`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_06087

open Dynamics

/-! ### 1. Asymptotic output envelope expressions -/

section EnvelopeExpressions

/-- Asymptotic linear-output upper envelope
$\frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$ for bolus doses bounded above by
$\lambda^*$ and inter-dose periods bounded below by $T_*$. -/
noncomputable def transientUpperBound (a₁ a₂ a₃ g₁ g₂ lamStar TStar : ℝ) : ℝ :=
  (g₁ * g₂) / (a₂ * a₃) * (lamStar / (1 - Real.exp (-a₁ * TStar)))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».transientUpperBound`. -/
theorem transientUpperBound_def (a₁ a₂ a₃ g₁ g₂ lamStar TStar : ℝ) :
    transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar =
      (g₁ * g₂) / (a₂ * a₃) * (lamStar / (1 - Real.exp (-a₁ * TStar))) := rfl

/-- Asymptotic linear-output lower envelope
$\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ for bolus doses bounded
below by $\lambda_*$ and inter-dose periods bounded above by $T^*$. -/
noncomputable def transientLowerBound (a₁ a₂ a₃ g₁ g₂ lamSub TSup : ℝ) : ℝ :=
  (g₁ * g₂) / (a₂ * a₃) * (lamSub * Real.exp (-a₁ * TSup) / (1 - Real.exp (-a₁ * TSup)))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».transientLowerBound`. -/
theorem transientLowerBound_def (a₁ a₂ a₃ g₁ g₂ lamSub TSup : ℝ) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup =
      (g₁ * g₂) / (a₂ * a₃) * (lamSub * Real.exp (-a₁ * TSup) / (1 - Real.exp (-a₁ * TSup))) := rfl

private lemma one_sub_exp_neg_mul_pos {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    0 < 1 - Real.exp (-a * T) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha hT]))

/-- Equivalent positive-exponent denominator form
$\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_*}{e^{a_1 T^*} - 1}$ of
`Papers.«arxiv-2311.06087».transientLowerBound`
for $a_1 > 0$ and $T^* > 0$. -/
theorem transientLowerBound_eq_div_exp_sub_one {a₁ a₂ a₃ g₁ g₂ lamSub TSup : ℝ}
    (ha₁ : 0 < a₁) (hT : 0 < TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup =
      (g₁ * g₂) / (a₂ * a₃) * (lamSub / (Real.exp (a₁ * TSup) - 1)) := by
  have hden1 : 1 - Real.exp (-a₁ * TSup) ≠ 0 := (one_sub_exp_neg_mul_pos ha₁ hT).ne'
  have hden2 : Real.exp (a₁ * TSup) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT)).ne'
  have hexp : Real.exp (-a₁ * TSup) * Real.exp (a₁ * TSup) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [transientLowerBound_def]
  congr 1
  rw [div_eq_div_iff hden1 hden2]
  calc
    lamSub * Real.exp (-a₁ * TSup) * (Real.exp (a₁ * TSup) - 1) =
        lamSub * (Real.exp (-a₁ * TSup) * Real.exp (a₁ * TSup)) -
          lamSub * Real.exp (-a₁ * TSup) := by ring
    _ = lamSub * (1 - Real.exp (-a₁ * TSup)) := by rw [hexp]; ring

/-- Nonnegativity of `Papers.«arxiv-2311.06087».transientUpperBound` for positive clearance rates,
nonnegative
gains and dose cap $\lambda^* \ge 0$, and positive dwell time $T_* > 0$. -/
theorem transientUpperBound_nonneg {a₁ a₂ a₃ g₁ g₂ lamStar TStar : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam : 0 ≤ lamStar) (hT : 0 < TStar) :
    0 ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
  rw [transientUpperBound_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hg₁ hg₂) (mul_pos ha₂ ha₃).le)
    (div_nonneg hlam (one_sub_exp_neg_mul_pos ha₁ hT).le)

/-- Strict positivity of `Papers.«arxiv-2311.06087».transientUpperBound` for strictly positive
rates, gains, dose
cap $\lambda^* > 0$, and dwell time $T_* > 0$. -/
theorem transientUpperBound_pos {a₁ a₂ a₃ g₁ g₂ lamStar TStar : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam : 0 < lamStar) (hT : 0 < TStar) :
    0 < transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
  rw [transientUpperBound_def]
  exact mul_pos (div_pos (mul_pos hg₁ hg₂) (mul_pos ha₂ ha₃))
    (div_pos hlam (one_sub_exp_neg_mul_pos ha₁ hT))

/-- Nonnegativity of `Papers.«arxiv-2311.06087».transientLowerBound` for positive clearance rates,
nonnegative
gains and dose floor $\lambda_* \ge 0$, and positive period bound $T^* > 0$. -/
theorem transientLowerBound_nonneg {a₁ a₂ a₃ g₁ g₂ lamSub TSup : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam : 0 ≤ lamSub) (hT : 0 < TSup) :
    0 ≤ transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup := by
  rw [transientLowerBound_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hg₁ hg₂) (mul_pos ha₂ ha₃).le)
    (div_nonneg (mul_nonneg hlam (Real.exp_nonneg _)) (one_sub_exp_neg_mul_pos ha₁ hT).le)

/-- At common cycle parameters $(\lambda, T)$, `Papers.«arxiv-2311.06087».transientUpperBound`
equals $e^{a_1 T}$
times `Papers.«arxiv-2311.06087».transientLowerBound`. -/
theorem transientUpperBound_eq_exp_mul_transientLowerBound (a₁ a₂ a₃ g₁ g₂ lam T : ℝ) :
    transientUpperBound a₁ a₂ a₃ g₁ g₂ lam T =
      Real.exp (a₁ * T) * transientLowerBound a₁ a₂ a₃ g₁ g₂ lam T := by
  have hexp : Real.exp (a₁ * T) * Real.exp (-a₁ * T) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [transientUpperBound_def, transientLowerBound_def]
  calc
    g₁ * g₂ / (a₂ * a₃) * (lam / (1 - Real.exp (-a₁ * T))) =
        g₁ * g₂ / (a₂ * a₃) *
          (lam * (Real.exp (a₁ * T) * Real.exp (-a₁ * T)) / (1 - Real.exp (-a₁ * T))) := by
      rw [hexp, mul_one]
    _ = Real.exp (a₁ * T) *
          (g₁ * g₂ / (a₂ * a₃) * (lam * Real.exp (-a₁ * T) / (1 - Real.exp (-a₁ * T)))) := by ring

/-- Ordering `transientLowerBound ≤ transientUpperBound` whenever $0 \le \lambda_* \le \lambda^*$
and $0 < T_* \le T^*$. -/
theorem transientLowerBound_le_transientUpperBound
    {a₁ a₂ a₃ g₁ g₂ lamSub lamStar TStar TSup : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hlam_nn : 0 ≤ lamSub) (hlam : lamSub ≤ lamStar) (hT_pos : 0 < TStar) (hT : TStar ≤ TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
      transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
  have hTSup_pos : 0 < TSup := lt_of_lt_of_le hT_pos hT
  have hden_sup := one_sub_exp_neg_mul_pos ha₁ hTSup_pos
  have hden_star := one_sub_exp_neg_mul_pos ha₁ hT_pos
  have hexp_lt_one : Real.exp (-a₁ * TSup) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_pos ha₁ hTSup_pos])
  have hnum : lamSub * Real.exp (-a₁ * TSup) ≤ lamStar :=
    (mul_le_of_le_one_right hlam_nn hexp_lt_one).trans hlam
  have hden_le : 1 - Real.exp (-a₁ * TStar) ≤ 1 - Real.exp (-a₁ * TSup) := by
    have hmul := mul_le_mul_of_nonneg_left hT ha₁.le
    linarith [Real.exp_le_exp.mpr (show -a₁ * TSup ≤ -a₁ * TStar by linarith)]
  have hfrac : lamSub * Real.exp (-a₁ * TSup) / (1 - Real.exp (-a₁ * TSup)) ≤
      lamStar / (1 - Real.exp (-a₁ * TStar)) :=
    (div_le_div_of_nonneg_right hnum hden_sup.le).trans
      (div_le_div_of_nonneg_left (hlam_nn.trans hlam) hden_star hden_le)
  rw [transientLowerBound_def, transientUpperBound_def]
  exact mul_le_mul_of_nonneg_left hfrac (div_nonneg (mul_nonneg hg₁ hg₂) (mul_pos ha₂ ha₃).le)

end EnvelopeExpressions

/-! ### 2. Piecewise-`C¹` integrating-factor comparison helpers -/

section IntegratingFactorHelpers

private lemma tendsto_exp_neg_mul_sub_atTop {a S : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - S))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
      (tendsto_atTop_add_const_right atTop (-S) tendsto_id))

private lemma antitoneOn_Ici_of_piecewise_hasDerivAt_nonpos {t₀ S t : ℝ} {TSeq : ℕ → ℝ}
    {f f' : ℝ → ℝ} (ht₀ : t₀ ≤ S) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hf_cont : ContinuousOn f (Set.Ici S))
    (hf_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → HasDerivAt f (f' s) s)
    (hf_nonpos : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → f' s ≤ 0)
    (ht : S ≤ t) : f t ≤ f S := by
  let a : ℕ → ℝ := fun n ↦ max S (firingTime t₀ TSeq n)
  have ha_mono : ∀ n : ℕ, a n ≤ a (n + 1) := fun n ↦
    max_le_max_left S (monotone_firingTime hT (Nat.le_succ n))
  have hanti : ∀ n : ℕ, AntitoneOn f (Set.Icc (a n) (a (n + 1))) := fun n ↦ by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc (a n) (a (n + 1)))
      (hf_cont.mono fun x hx ↦ (le_max_left S _).trans hx.1) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      obtain ⟨hS, hlo⟩ := max_lt_iff.mp hs.1
      exact (hf_deriv n s ⟨hlo, (lt_max_iff.mp hs.2).resolve_left (not_lt_of_gt hS)⟩
        hS).hasDerivWithinAt
    · rw [interior_Icc] at hs
      obtain ⟨hS, hlo⟩ := max_lt_iff.mp hs.1
      exact hf_nonpos n s ⟨hlo, (lt_max_iff.mp hs.2).resolve_left (not_lt_of_gt hS)⟩ hS
  have hstep : ∀ n : ℕ, f (a n) ≤ f S := fun n ↦ by
    induction n with
    | zero => dsimp only [a]; rw [firingTime_zero, max_eq_left ht₀]
    | succ k ih => exact (hanti k ⟨le_rfl, ha_mono k⟩ ⟨ha_mono k, le_rfl⟩ (ha_mono k)).trans ih
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto (ht₀.trans ht)
  have han_le : a n ≤ t := max_le ht htn.1
  exact (hanti n ⟨le_rfl, ha_mono n⟩ ⟨han_le, htn.2.le.trans (le_max_right S _)⟩ han_le).trans
    (hstep n)

private lemma le_of_piecewise_hasDerivAt_sub_mul {t₀ S a M t : ℝ} {TSeq : ℕ → ℝ} {u v : ℝ → ℝ}
    (ht₀ : t₀ ≤ S) (ha : 0 < a) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hu_cont : ContinuousOn u (Set.Ici S))
    (hu_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → HasDerivAt u (v s - a * u s) s)
    (hv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → v s ≤ M)
    (ht : S ≤ t) : u t ≤ M / a + Real.exp (-a * (t - S)) * (u S - M / a) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (a * (s - S)) * (u s - M / a)
  let f' : ℝ → ℝ := fun s ↦ Real.exp (a * (s - S)) * (v s - M)
  have hf_cont : ContinuousOn f (Set.Ici S) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
      (hu_cont.sub continuousOn_const)
  have hf_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → HasDerivAt f (f' s) s := fun n s hs hS ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (a * (r - S))) (Real.exp (a * (s - S)) * a) s := by
      simpa only [mul_one, id_eq] using (((hasDerivAt_id s).sub_const S).const_mul a).exp
    have haM : a * (M / a) = M := mul_div_cancel₀ M ha.ne'
    refine (hexp.mul ((hu_deriv n s hs hS).sub_const (M / a))).congr_deriv ?_
    dsimp only [f']
    calc
      Real.exp (a * (s - S)) * a * (u s - M / a) + Real.exp (a * (s - S)) * (v s - a * u s) =
          Real.exp (a * (s - S)) * (v s - a * (M / a)) := by ring
      _ = Real.exp (a * (s - S)) * (v s - M) := by rw [haM]
  have hf_nonpos : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → f' s ≤ 0 := fun n s hs hS ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hv n s hs hS))
  have hft : f t ≤ f S :=
    antitoneOn_Ici_of_piecewise_hasDerivAt_nonpos ht₀ hT hTendsto hf_cont hf_deriv hf_nonpos ht
  have hfS : f S = u S - M / a := by dsimp only [f]; rw [sub_self, mul_zero, Real.exp_zero, one_mul]
  rw [hfS] at hft
  have hmul := mul_le_mul_of_nonneg_left hft (Real.exp_nonneg (-a * (t - S)))
  have hcancel : Real.exp (-a * (t - S)) * f t = u t - M / a := by
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add, show -a * (t - S) + a * (t - S) = 0 by ring, Real.exp_zero,
      one_mul]
  rw [hcancel] at hmul; linarith

private lemma ge_of_piecewise_hasDerivAt_sub_mul {t₀ S a m t : ℝ} {TSeq : ℕ → ℝ} {u v : ℝ → ℝ}
    (ht₀ : t₀ ≤ S) (ha : 0 < a) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hu_cont : ContinuousOn u (Set.Ici S))
    (hu_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → HasDerivAt u (v s - a * u s) s)
    (hv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      S < s → m ≤ v s)
    (ht : S ≤ t) : m / a + Real.exp (-a * (t - S)) * (u S - m / a) ≤ u t := by
  have hneg := le_of_piecewise_hasDerivAt_sub_mul (u := fun s ↦ -u s) (v := fun s ↦ -v s)
    (M := -m) ht₀ ha hT hTendsto hu_cont.neg
    (fun n s hs hS ↦ (hu_deriv n s hs hS).neg.congr_deriv (by ring))
    (fun n s hs hS ↦ neg_le_neg (hv n s hs hS)) ht
  rw [neg_div] at hneg; linarith

private lemma eventually_le_of_piecewise_hasDerivAt_sub_mul {t₀ a g M ε : ℝ} {TSeq : ℕ → ℝ}
    {u w : ℝ → ℝ} (ha : 0 < a) (hg : 0 < g) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hu_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      HasDerivAt u (g * w s - a * u s) s)
    (hw : ∀ δ > 0, ∀ᶠ t in atTop, w t ≤ M + δ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t ≤ g * M / a + ε := by
  let δ : ℝ := a * ε / (2 * g)
  have hδ : 0 < δ := div_pos (mul_pos ha hε) (mul_pos zero_lt_two hg)
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hw δ hδ)
  let S : ℝ := max t₀ S₁
  have ht₀S : t₀ ≤ S := le_max_left t₀ S₁
  have hS₁S : S₁ ≤ S := le_max_right t₀ S₁
  have hMδ : g * (M + δ) / a = g * M / a + ε / 2 := by
    dsimp only [δ]; field_simp [ha.ne', hg.ne']
  have hdecay : Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - S)) * (u S - g * (M + δ) / a))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_exp_neg_mul_sub_atTop (S := S) ha).mul_const (u S - g * (M + δ) / a)
  filter_upwards [eventually_ge_atTop S, hdecay.eventually (gt_mem_nhds (half_pos hε))]
    with t htS htexp
  have hcmp := le_of_piecewise_hasDerivAt_sub_mul (M := g * (M + δ)) ht₀S ha hT hTendsto
    (hu_cont.mono (Set.Ici_subset_Ici.mpr ht₀S)) (fun n s hs _ ↦ hu_deriv n s hs)
    (fun _ s _ hSs ↦ mul_le_mul_of_nonneg_left (hS₁ s (hS₁S.trans hSs.le)) hg.le) htS
  rw [hMδ] at hcmp htexp; linarith

private lemma eventually_ge_of_piecewise_hasDerivAt_sub_mul {t₀ a g m ε : ℝ} {TSeq : ℕ → ℝ}
    {u w : ℝ → ℝ} (ha : 0 < a) (hg : 0 < g) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hu_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      HasDerivAt u (g * w s - a * u s) s)
    (hw : ∀ δ > 0, ∀ᶠ t in atTop, m - δ ≤ w t) (hε : 0 < ε) :
    ∀ᶠ t in atTop, g * m / a - ε ≤ u t := by
  have hneg := eventually_le_of_piecewise_hasDerivAt_sub_mul (u := fun s ↦ -u s)
    (w := fun s ↦ -w s) (M := -m) ha hg hT hTendsto hu_cont.neg
    (fun n s hs ↦ (hu_deriv n s hs).neg.congr_deriv (by ring))
    (fun δ hδ ↦ (hw δ hδ).mono fun _ h ↦ by linarith) hε
  refine hneg.mono fun t ht ↦ ?_
  rw [show g * (-m) / a = -(g * m / a) by ring] at ht; linarith

private lemma min_le_of_piecewise_hasDerivAt_sub_mul {t₀ a g m t : ℝ} {TSeq : ℕ → ℝ}
    {u w : ℝ → ℝ} (ha : 0 < a) (hg : 0 < g) (hT : ∀ n, 0 ≤ TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hu_deriv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      HasDerivAt u (g * w s - a * u s) s)
    (hw : ∀ s ≥ t₀, m ≤ w s) (ht : t₀ ≤ t) : min (u t₀) (g * m / a) ≤ u t := by
  have hcmp := ge_of_piecewise_hasDerivAt_sub_mul (S := t₀) (m := g * m) le_rfl ha hT hTendsto
    hu_cont (fun n s hs _ ↦ hu_deriv n s hs)
    (fun _ s _ hts ↦ mul_le_mul_of_nonneg_left (hw s hts.le) hg.le) ht
  have hexp_le : Real.exp (-a * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha.le (sub_nonneg.mpr ht)])
  rcases le_or_gt (g * m / a) (u t₀) with hle | hgt
  · have hprod : 0 ≤ Real.exp (-a * (t - t₀)) * (u t₀ - g * m / a) :=
      mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hle)
    linarith [min_le_right (u t₀) (g * m / a)]
  · have hprod : u t₀ - g * m / a ≤ Real.exp (-a * (t - t₀)) * (u t₀ - g * m / a) := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp_le (sub_nonpos.mpr hgt.le)
    linarith [min_le_left (u t₀) (g * m / a)]

end IntegratingFactorHelpers

/-! ### 3. First-compartment exact rollout and cascaded output propagation -/

section CascadePropagation

/-- Discrete pre-jump recurrence $X_{n+1, 0} = e^{-a_1 T_n} (X_{n, 0} + \lambda_n)$ for the first
compartment of the cascaded PK realization. -/
theorem preJumpState_cascade_zero_succ (a₁ a₂ a₃ g₁ g₂ : ℝ) (TSeq lamSeq : ℕ → ℝ)
    (X₀ : Fin 3 → ℝ) (n : ℕ) :
    preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ (n + 1) 0 =
      Real.exp (-a₁ * TSeq n) *
        (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 +
          lamSeq n) := by
  rw [preJumpState_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    exp_cascadeMatrix_zero_zero, exp_cascadeMatrix_zero_one, exp_cascadeMatrix_zero_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero, mul_one, zero_mul,
    add_zero]

/-- Continuous-time exponential decay formula $x_0(t) = e^{-a_1 (t - t_n)} (X_{n, 0} + \lambda_n)$
for the first compartment on $[t_n, t_{n+1})$ under nonnegative inter-dose intervals. -/
theorem impulsiveState_cascade_zero_eq_of_mem_Ico {a₁ a₂ a₃ g₁ g₂ t₀ t : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ} (hT : ∀ k, 0 ≤ TSeq k)
    (ht : t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 0 =
      Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) *
        (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 +
          lamSeq n) := by
  rw [impulsiveState_eq_of_mem_Ico_nonneg hT ht, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    exp_cascadeMatrix_zero_zero, exp_cascadeMatrix_zero_one, exp_cascadeMatrix_zero_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero, mul_one, zero_mul,
    add_zero]

private lemma hasDerivAt_impulsiveState_cascade_one {a₁ a₂ a₃ g₁ g₂ t₀ s : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ} (hT : ∀ k, 0 < TSeq k)
    (hs : s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    HasDerivAt
      (fun t ↦ impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 1)
      (g₁ * impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ s 0 -
        a₂ * impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ s 1)
      s := by
  refine (hasDerivAt_pi.mp
    (hasDerivAt_impulsiveState (A := cascadeMatrix a₁ a₂ a₃ g₁ g₂) (B := cascadeInput)
      (lamSeq := lamSeq) (X₀ := X₀) hT hs) 1).congr_deriv ?_
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cascadeMatrix_one_zero,
    cascadeMatrix_one_one, cascadeMatrix_one_two]
  ring

private lemma hasDerivAt_impulsiveLinearOutput_cascade {a₁ a₂ a₃ g₁ g₂ t₀ s : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ} (hT : ∀ k, 0 < TSeq k)
    (hs : s ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    HasDerivAt
      (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀)
      (g₂ * impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ s 1 -
        a₃ * impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
          t₀ TSeq lamSeq X₀ s)
      s := by
  have heq : impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      t₀ TSeq lamSeq X₀ =
      fun t ↦ impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 2 := by
    funext t; rw [impulsiveLinearOutput_def, dotProduct_cascadeOutput]
  rw [heq]
  refine (hasDerivAt_pi.mp
    (hasDerivAt_impulsiveState (A := cascadeMatrix a₁ a₂ a₃ g₁ g₂) (B := cascadeInput)
      (lamSeq := lamSeq) (X₀ := X₀) hT hs) 2).congr_deriv ?_
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cascadeMatrix_two_zero,
    cascadeMatrix_two_one, cascadeMatrix_two_two]
  ring

private lemma exp_mul_min_le_preJumpState_cascade_zero (a₁ a₂ a₃ g₁ g₂ t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (hlam : ∀ n, 0 ≤ lamSeq n) :
    ∀ n : ℕ,
      Real.exp (-a₁ * (firingTime t₀ TSeq n - t₀)) * min (X₀ 0) 0 ≤
        min (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0) 0
  | 0 => by rw [firingTime_zero, sub_self, mul_zero, Real.exp_zero, one_mul, preJumpState_zero]
  | n + 1 => by
    have ih := exp_mul_min_le_preJumpState_cascade_zero a₁ a₂ a₃ g₁ g₂ t₀ TSeq lamSeq X₀ hlam n
    set Xn := preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0
    have hstep_val :
        Real.exp (-a₁ * TSeq n) * min Xn 0 ≤
          preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ (n + 1) 0 := by
      rw [preJumpState_cascade_zero_succ]
      exact mul_le_mul_of_nonneg_left ((min_le_left Xn 0).trans (le_add_of_nonneg_right (hlam n)))
        (Real.exp_nonneg _)
    have hstep_zero : Real.exp (-a₁ * TSeq n) * min Xn 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (min_le_right Xn 0)
    have hmul_ih := mul_le_mul_of_nonneg_left ih (Real.exp_nonneg (-a₁ * TSeq n))
    have hexp_eq :
        Real.exp (-a₁ * TSeq n) * Real.exp (-a₁ * (firingTime t₀ TSeq n - t₀)) =
          Real.exp (-a₁ * (firingTime t₀ TSeq (n + 1) - t₀)) := by
      rw [← Real.exp_add, firingTime_succ]; congr 1; ring
    rw [← mul_assoc, hexp_eq] at hmul_ih
    exact hmul_ih.trans (le_min hstep_val hstep_zero)

private lemma min_le_impulsiveState_cascade_zero {a₁ a₂ a₃ g₁ g₂ t₀ t : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (ha₁ : 0 < a₁) (hT : ∀ n, 0 ≤ TSeq n)
    (hlam : ∀ n, 0 ≤ lamSeq n) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop)
    (ht : t₀ ≤ t) :
    min (X₀ 0) 0 ≤
      impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 0 := by
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto ht
  have ht0_le_tn : t₀ ≤ firingTime t₀ TSeq n := by
    have hmono := monotone_firingTime (t₀ := t₀) hT (Nat.zero_le n)
    rwa [firingTime_zero] at hmono
  have hexp_n_le : Real.exp (-a₁ * (firingTime t₀ TSeq n - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha₁.le (sub_nonneg.mpr ht0_le_tn)])
  have hmin_nonpos : min (X₀ 0) 0 ≤ 0 := min_le_right (X₀ 0) 0
  have hpre : min (X₀ 0) 0 ≤
      preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 := by
    have h1 : min (X₀ 0) 0 ≤ Real.exp (-a₁ * (firingTime t₀ TSeq n - t₀)) * min (X₀ 0) 0 := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp_n_le hmin_nonpos
    exact (h1.trans
      (exp_mul_min_le_preJumpState_cascade_zero a₁ a₂ a₃ g₁ g₂ t₀ TSeq lamSeq X₀ hlam n)).trans
      (min_le_left _ 0)
  rw [impulsiveState_cascade_zero_eq_of_mem_Ico hT htn]
  have hexp_t_le : Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha₁.le (sub_nonneg.mpr htn.1)])
  have hsum : min (X₀ 0) 0 ≤
      preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 + lamSeq n :=
    hpre.trans (le_add_of_nonneg_right (hlam n))
  have hmin_t : min (X₀ 0) 0 ≤ Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) * min (X₀ 0) 0 := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp_t_le hmin_nonpos
  exact hmin_t.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))

private lemma exists_lower_bound_impulsiveLinearOutput_cascade {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam : ∀ n, 0 ≤ lamSeq n) (hT : ∀ n, 0 < TSeq n)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) :
    ∃ L : ℝ, ∀ t ≥ t₀,
      L ≤ impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀ t := by
  let x := impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀
  let yBar := impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
    t₀ TSeq lamSeq X₀
  have hT_nn : ∀ n, 0 ≤ TSeq n := fun n ↦ (hT n).le
  let b₁ : ℝ := min (x t₀ 1) (g₁ * min (X₀ 0) 0 / a₂)
  have hx1_lo : ∀ t ≥ t₀, b₁ ≤ x t 1 := fun t ht ↦
    min_le_of_piecewise_hasDerivAt_sub_mul ha₂ hg₁ hT_nn hTendsto
      (continuousOn_impulsiveState_cascade_one hT hTendsto)
      (fun _ _ hs ↦ hasDerivAt_impulsiveState_cascade_one hT hs)
      (fun _ hs ↦ min_le_impulsiveState_cascade_zero ha₁ hT_nn hlam hTendsto hs) ht
  exact ⟨min (yBar t₀) (g₂ * b₁ / a₃), fun t ht ↦
    min_le_of_piecewise_hasDerivAt_sub_mul ha₃ hg₂ hT_nn hTendsto
      (continuousOn_impulsiveLinearOutput_cascade hT hTendsto)
      (fun _ _ hs ↦ hasDerivAt_impulsiveLinearOutput_cascade hT hs) hx1_lo ht⟩

private lemma eventually_impulsiveState_cascade_zero_le {a₁ a₂ a₃ g₁ g₂ t₀ lamStar TStar ε : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (ha₁ : 0 < a₁)
    (hlam_nn : ∀ n, 0 ≤ lamSeq n) (hlam : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT : ∀ n, TStar ≤ TSeq n) (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 0 ≤
        lamStar / (1 - Real.exp (-a₁ * TStar)) + ε := by
  let r : ℝ := Real.exp (-a₁ * TStar)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha₁ hT_pos])
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hlamStar_nn : 0 ≤ lamStar := (hlam_nn 0).trans (hlam 0)
  have hT_all_pos : ∀ n, 0 < TSeq n := fun n ↦ lt_of_lt_of_le hT_pos (hT n)
  have hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop :=
    tendsto_firingTime_atTop_of_le hT_pos hT
  let u : ℕ → ℝ := fun n ↦
    max (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0) 0
  have hrec : ∀ n ≥ 0, u (n + 1) ≤ r * u n + r * lamStar := fun n _ ↦ by
    have hsum_nn : 0 ≤ u n + lamStar := add_nonneg (le_max_right _ 0) hlamStar_nn
    have hsum_le :
        preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 + lamSeq n ≤
          u n + lamStar := add_le_add (le_max_left _ 0) (hlam n)
    have hexp_le : Real.exp (-a₁ * TSeq n) ≤ r := by
      have hmul := mul_le_mul_of_nonneg_left (hT n) ha₁.le
      exact Real.exp_le_exp.mpr (by linarith)
    have hval :
        preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ (n + 1) 0 ≤
          r * u n + r * lamStar := by
      rw [preJumpState_cascade_zero_succ]
      calc
        Real.exp (-a₁ * TSeq n) *
            (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 +
              lamSeq n) ≤
            Real.exp (-a₁ * TSeq n) * (u n + lamStar) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
        _ ≤ r * (u n + lamStar) := mul_le_mul_of_nonneg_right hexp_le hsum_nn
        _ = r * u n + r * lamStar := by ring
    exact max_le hval (add_nonneg (mul_nonneg hr0 (le_max_right _ 0)) (mul_nonneg hr0 hlamStar_nn))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_add_of_affine_rec hr0 hr1 hrec hε)
  have ht₀N : t₀ ≤ firingTime t₀ TSeq N := by
    have hmono := monotone_firingTime (t₀ := t₀) (fun k ↦ (hT_all_pos k).le) (Nat.zero_le N)
    rwa [firingTime_zero] at hmono
  filter_upwards [eventually_ge_atTop (firingTime t₀ TSeq N)] with t ht
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto (ht₀N.trans ht)
  have hNn : N ≤ n := Nat.lt_succ_iff.mp
    ((strictMono_firingTime hT_all_pos).lt_iff_lt.mp (lt_of_le_of_lt ht htn.2))
  have hun : u n ≤ (r * lamStar) / (1 - r) + ε := (hN n hNn).le
  rw [impulsiveState_cascade_zero_eq_of_mem_Ico (fun k ↦ (hT_all_pos k).le) htn]
  have hexp_le : Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha₁.le (sub_nonneg.mpr htn.1)])
  have hsum_nn : 0 ≤ u n + lamStar := add_nonneg (le_max_right _ 0) hlamStar_nn
  have hsum_le :
      preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 + lamSeq n ≤
        u n + lamStar := add_le_add (le_max_left _ 0) (hlam n)
  have halg : (r * lamStar) / (1 - r) + lamStar = lamStar / (1 - r) := by field_simp [h1r]; ring
  calc
    Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) *
        (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0 +
          lamSeq n) ≤
        Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) * (u n + lamStar) :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
    _ ≤ 1 * (u n + lamStar) := mul_le_mul_of_nonneg_right hexp_le hsum_nn
    _ ≤ (r * lamStar) / (1 - r) + lamStar + ε := by linarith
    _ = lamStar / (1 - r) + ε := by rw [halg]

private lemma eventually_le_impulsiveState_cascade_zero {a₁ a₂ a₃ g₁ g₂ t₀ lamSub TSup ε : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (ha₁ : 0 < a₁)
    (hlam_nn : 0 ≤ lamSub) (hlam : ∀ n, lamSub ≤ lamSeq n)
    (hT_pos : ∀ n, 0 < TSeq n) (hT : ∀ n, TSeq n ≤ TSup)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      lamSub * Real.exp (-a₁ * TSup) / (1 - Real.exp (-a₁ * TSup)) - ε ≤
        impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 0 := by
  have hTSup_pos : 0 < TSup := lt_of_lt_of_le (hT_pos 0) (hT 0)
  let q : ℝ := Real.exp (-a₁ * TSup)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha₁ hTSup_pos])
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_lt : 1 - q < 1 := by linarith
  have hlam_all_nn : ∀ n, 0 ≤ lamSeq n := fun n ↦ hlam_nn.trans (hlam n)
  let X : ℕ → ℝ := fun n ↦
    preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n 0
  have hmin_tendsto : Tendsto (fun n ↦ min (X n) 0) atTop (𝓝 0) := by
    have hlow_tendsto :
        Tendsto (fun n ↦ Real.exp (-a₁ * (firingTime t₀ TSeq n - t₀)) * min (X₀ 0) 0)
          atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        ((tendsto_exp_neg_mul_sub_atTop (S := t₀) ha₁).comp hTendsto).mul_const (min (X₀ 0) 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto tendsto_const_nhds
      (exp_mul_min_le_preJumpState_cascade_zero a₁ a₂ a₃ g₁ g₂ t₀ TSeq lamSeq X₀ hlam_all_nn)
      (fun n ↦ min_le_right (X n) 0)
  let δ : ℝ := (1 - q) * (ε / 2)
  have hδ_pos : 0 < δ := mul_pos h1q_pos (half_pos hε)
  have hδ_lt : δ < ε / 2 := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right h1q_lt (half_pos hε)
  have hδ_div : δ / (1 - q) = ε / 2 := mul_div_cancel_left₀ (ε / 2) h1q_pos.ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hmin_tendsto.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ_pos)))
  have hX_ge_neg_δ : ∀ n ≥ N₀, -δ ≤ X n := fun n hn ↦
    (hN₀ n hn).le.trans (min_le_left (X n) 0)
  let y : ℕ → ℝ := fun n ↦ -X n
  have hrec : ∀ n ≥ N₀, y (n + 1) ≤ q * y n + (δ - q * lamSub) := fun n hn ↦ by
    have hXn_δ : max (X n) 0 - δ ≤ X n := by
      rcases le_or_gt 0 (X n) with hnn | hneg
      · rw [max_eq_left hnn]; linarith
      · rw [max_eq_right hneg.le]; linarith [hX_ge_neg_δ n hn]
    have hsum_ge : max (X n) 0 + lamSub - δ ≤ X n + lamSeq n := by linarith [hlam n]
    have hmax_nn : 0 ≤ max (X n) 0 + lamSub := add_nonneg (le_max_right _ 0) hlam_nn
    have hexp_ge : q ≤ Real.exp (-a₁ * TSeq n) := by
      have hmul := mul_le_mul_of_nonneg_left (hT n) ha₁.le
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_le : Real.exp (-a₁ * TSeq n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_pos ha₁ (hT_pos n)])
    have hstep : q * (X n + lamSub) - δ ≤ X (n + 1) := by
      dsimp only [X]
      rw [preJumpState_cascade_zero_succ]
      calc
        q * (X n + lamSub) - δ ≤ q * (max (X n) 0 + lamSub) - δ := by
          linarith [mul_le_mul_of_nonneg_left (le_max_left (X n) 0) hq0.le]
        _ ≤ Real.exp (-a₁ * TSeq n) * (max (X n) 0 + lamSub) -
              Real.exp (-a₁ * TSeq n) * δ := by
          have h1 := mul_le_mul_of_nonneg_right hexp_ge hmax_nn
          have h2 := mul_le_of_le_one_left hδ_pos.le hexp_le
          linarith
        _ = Real.exp (-a₁ * TSeq n) * (max (X n) 0 + lamSub - δ) := by ring
        _ ≤ Real.exp (-a₁ * TSeq n) * (X n + lamSeq n) :=
          mul_le_mul_of_nonneg_left hsum_ge (Real.exp_nonneg _)
    dsimp only [y]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_lt_add_of_affine_rec hq0.le hq1 hrec (half_pos hε))
  let N : ℕ := max N₀ N₁
  have ht₀N : t₀ ≤ firingTime t₀ TSeq N := by
    have hmono := monotone_firingTime (t₀ := t₀) (fun k ↦ (hT_pos k).le) (Nat.zero_le N)
    rwa [firingTime_zero] at hmono
  filter_upwards [eventually_ge_atTop (firingTime t₀ TSeq N)] with t ht
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto (ht₀N.trans ht)
  have hNn : N ≤ n := Nat.lt_succ_iff.mp
    ((strictMono_firingTime hT_pos).lt_iff_lt.mp (lt_of_le_of_lt ht htn.2))
  have hN₀n : N₀ ≤ n := (le_max_left N₀ N₁).trans hNn
  have hN₁_succ : N₁ ≤ n + 1 := ((le_max_right N₀ N₁).trans hNn).trans (Nat.le_succ n)
  rw [impulsiveState_cascade_zero_eq_of_mem_Ico (fun k ↦ (hT_pos k).le) htn]
  change lamSub * q / (1 - q) - ε ≤ Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) * (X n + lamSeq n)
  rcases le_or_gt 0 (X n + lamSeq n) with hsum_nn | hsum_neg
  · have hexp_ge : Real.exp (-a₁ * TSeq n) ≤ Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) := by
      have hsub : t - firingTime t₀ TSeq n ≤ TSeq n := by
        linarith [htn.2, firingTime_succ t₀ TSeq n]
      have hmul := mul_le_mul_of_nonneg_left hsub ha₁.le
      exact Real.exp_le_exp.mpr (by linarith)
    have hX_succ_le :
        X (n + 1) ≤ Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) * (X n + lamSeq n) := by
      dsimp only [X]; rw [preJumpState_cascade_zero_succ]
      exact mul_le_mul_of_nonneg_right hexp_ge hsum_nn
    have haff : -X (n + 1) ≤ (δ - q * lamSub) / (1 - q) + ε / 2 := (hN₁ (n + 1) hN₁_succ).le
    have halg : (δ - q * lamSub) / (1 - q) + ε / 2 = ε - lamSub * q / (1 - q) := by
      rw [sub_div, hδ_div]; ring
    rw [halg] at haff; linarith
  · have hexp_le : Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha₁.le (sub_nonneg.mpr htn.1)])
    have hprod_ge : X n + lamSeq n ≤
        Real.exp (-a₁ * (t - firingTime t₀ TSeq n)) * (X n + lamSeq n) := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp_le hsum_neg.le
    have hXn_lo : -δ ≤ X n := hX_ge_neg_δ n hN₀n
    have hlam_lt_δ : lamSub < δ := by linarith [hlam n]
    have hq_le : lamSub * q / (1 - q) ≤ ε / 2 := by
      have hnum : lamSub * q ≤ δ := (mul_le_of_le_one_right hlam_nn hq1.le).trans hlam_lt_δ.le
      exact (div_le_div_of_nonneg_right hnum h1q_pos.le).trans_eq hδ_div
    linarith [hlam_all_nn n]

/-- Eventual upper bound on `Papers.«arxiv-2311.06087».impulsiveLinearOutput` for any nonnegative
bolus train
bounded above by $\lambda^*$ with inter-dose periods bounded below by $T_* > 0$: for every
$\varepsilon > 0$, eventually $\bar{y}(t) \le \mathrm{transientUpperBound} + \varepsilon$. -/
theorem eventually_impulsiveLinearOutput_le
    {a₁ a₂ a₃ g₁ g₂ t₀ lamStar TStar : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : ∀ n, 0 ≤ lamSeq n) (hlam : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT : ∀ n, TStar ≤ TSeq n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀ t ≤
        transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar + ε := by
  have hT_all_pos : ∀ n, 0 < TSeq n := fun n ↦ lt_of_lt_of_le hT_pos (hT n)
  have hT_nn : ∀ n, 0 ≤ TSeq n := fun n ↦ (hT_all_pos n).le
  have hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop :=
    tendsto_firingTime_atTop_of_le hT_pos hT
  let M₀ : ℝ := lamStar / (1 - Real.exp (-a₁ * TStar))
  have hx1 : ∀ δ > 0, ∀ᶠ t in atTop,
      impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 1 ≤
        g₁ * M₀ / a₂ + δ := fun δ hδ ↦
    eventually_le_of_piecewise_hasDerivAt_sub_mul ha₂ hg₁ hT_nn hTendsto
      (continuousOn_impulsiveState_cascade_one hT_all_pos hTendsto)
      (fun _ _ hs ↦ hasDerivAt_impulsiveState_cascade_one hT_all_pos hs)
      (fun η hη ↦ eventually_impulsiveState_cascade_zero_le ha₁ hlam_nn hlam hT_pos hT hη) hδ
  have hyBar := eventually_le_of_piecewise_hasDerivAt_sub_mul ha₃ hg₂ hT_nn hTendsto
    (continuousOn_impulsiveLinearOutput_cascade hT_all_pos hTendsto)
    (fun _ _ hs ↦ hasDerivAt_impulsiveLinearOutput_cascade hT_all_pos hs) hx1 hε
  have halg : g₂ * (g₁ * M₀ / a₂) / a₃ = transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
    rw [transientUpperBound_def]; dsimp only [M₀]; ring
  rwa [halg] at hyBar

/-- Eventual lower bound on `Papers.«arxiv-2311.06087».impulsiveLinearOutput` for any bolus train
bounded below by
$\lambda_* \ge 0$ with positive inter-dose periods bounded above by $T^*$ and $t_n \to +\infty$:
for every $\varepsilon > 0$, eventually
$\mathrm{transientLowerBound} - \varepsilon \le \bar{y}(t)$. -/
theorem eventually_le_impulsiveLinearOutput
    {a₁ a₂ a₃ g₁ g₂ t₀ lamSub TSup : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : 0 ≤ lamSub) (hlam : ∀ n, lamSub ≤ lamSeq n)
    (hT_pos : ∀ n, 0 < TSeq n) (hT : ∀ n, TSeq n ≤ TSup)
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup - ε ≤
        impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
          t₀ TSeq lamSeq X₀ t := by
  have hT_nn : ∀ n, 0 ≤ TSeq n := fun n ↦ (hT_pos n).le
  let m₀ : ℝ := lamSub * Real.exp (-a₁ * TSup) / (1 - Real.exp (-a₁ * TSup))
  have hx1 : ∀ δ > 0, ∀ᶠ t in atTop,
      g₁ * m₀ / a₂ - δ ≤
        impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 1 :=
    fun δ hδ ↦
      eventually_ge_of_piecewise_hasDerivAt_sub_mul ha₂ hg₁ hT_nn hTendsto
        (continuousOn_impulsiveState_cascade_one hT_pos hTendsto)
        (fun _ _ hs ↦ hasDerivAt_impulsiveState_cascade_one hT_pos hs)
        (fun η hη ↦
          eventually_le_impulsiveState_cascade_zero ha₁ hlam_nn hlam hT_pos hT hTendsto hη) hδ
  have hyBar := eventually_ge_of_piecewise_hasDerivAt_sub_mul ha₃ hg₂ hT_nn hTendsto
    (continuousOn_impulsiveLinearOutput_cascade hT_pos hTendsto)
    (fun _ _ hs ↦ hasDerivAt_impulsiveLinearOutput_cascade hT_pos hs) hx1 hε
  have halg : g₂ * (g₁ * m₀ / a₂) / a₃ = transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup := by
    rw [transientLowerBound_def]; dsimp only [m₀]; ring
  rwa [halg] at hyBar

end CascadePropagation

/-! ### 4. Guarded `Filter.limsup` and `Filter.liminf` transient bounds -/

section LimsupLiminfBounds

/-- Guarded well-posedness (`IsBoundedUnder` and `IsCoboundedUnder`) and ultimate upper bound
$\limsup_{t \to \infty} \bar{y}(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$
for nonnegative bolus trains $\lambda_n \le \lambda^*$ with $T_n \ge T_* > 0$. -/
theorem isBoundedUnder_and_limsup_impulsiveLinearOutput_le
    {a₁ a₂ a₃ g₁ g₂ t₀ lamStar TStar : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : ∀ n, 0 ≤ lamSeq n) (hlam : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT : ∀ n, TStar ≤ TSeq n) :
    IsBoundedUnder (· ≤ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) ∧
      IsCoboundedUnder (· ≤ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) ∧
      Filter.limsup (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) atTop ≤
        transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
  have hT_all_pos : ∀ n, 0 < TSeq n := fun n ↦ lt_of_lt_of_le hT_pos (hT n)
  have hTendsto := tendsto_firingTime_atTop_of_le (t₀ := t₀) hT_pos hT
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
      cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) :=
    ⟨transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar + 1,
      eventually_impulsiveLinearOutput_le ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam hT_pos hT zero_lt_one⟩
  obtain ⟨L, hL⟩ := exists_lower_bound_impulsiveLinearOutput_cascade (X₀ := X₀)
    ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hT_all_pos hTendsto
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (impulsiveLinearOutput
      (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) :=
    isCoboundedUnder_le_of_eventually_le atTop ((eventually_ge_atTop t₀).mono hL)
  exact ⟨hbdd, hcobdd, le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcobdd
    (eventually_impulsiveLinearOutput_le ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam hT_pos hT hε)⟩

/-- Ultimate upper bound
$\limsup_{t \to \infty} \bar{y}(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$
along `Papers.«arxiv-2311.06087».impulsiveLinearOutput` when $0 \le \lambda_n \le \lambda^*$ and
$T_n \ge T_* > 0$. -/
theorem limsup_impulsiveLinearOutput_le
    {a₁ a₂ a₃ g₁ g₂ t₀ lamStar TStar : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : ∀ n, 0 ≤ lamSeq n) (hlam : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT : ∀ n, TStar ≤ TSeq n) :
    Filter.limsup (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
      cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) atTop ≤
      transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar :=
  (isBoundedUnder_and_limsup_impulsiveLinearOutput_le
    ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam hT_pos hT).2.2

/-- Guarded well-posedness (`IsBoundedUnder` and `IsCoboundedUnder`) and ultimate lower bound
$\liminf_{t \to \infty} \bar{y}(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ when
$0 \le \lambda_* \le \lambda_n \le \lambda^*$ and $0 < T_* \le T_n \le T^*$. -/
theorem isBoundedUnder_and_liminf_impulsiveLinearOutput_ge
    {a₁ a₂ a₃ g₁ g₂ t₀ lamSub lamStar TStar TSup : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : 0 ≤ lamSub) (hlam_lo : ∀ n, lamSub ≤ lamSeq n) (hlam_hi : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT_lo : ∀ n, TStar ≤ TSeq n) (hT_hi : ∀ n, TSeq n ≤ TSup) :
    IsBoundedUnder (· ≥ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) ∧
      IsCoboundedUnder (· ≥ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) ∧
      transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
        Filter.liminf (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) atTop := by
  have hlam_all_nn : ∀ n, 0 ≤ lamSeq n := fun n ↦ hlam_nn.trans (hlam_lo n)
  have hT_all_pos : ∀ n, 0 < TSeq n := fun n ↦ lt_of_lt_of_le hT_pos (hT_lo n)
  have hTendsto := tendsto_firingTime_atTop_of_le (t₀ := t₀) hT_pos hT_lo
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (impulsiveLinearOutput
      (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) :=
    (isBoundedUnder_and_limsup_impulsiveLinearOutput_le
      ha₁ ha₂ ha₃ hg₁ hg₂ hlam_all_nn hlam_hi hT_pos hT_lo).1.isCoboundedUnder_ge
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
      cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) :=
    ⟨transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup - 1,
      eventually_le_impulsiveLinearOutput ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam_lo
        hT_all_pos hT_hi hTendsto zero_lt_one⟩
  refine ⟨hbdd, hcobdd, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hev := eventually_le_impulsiveLinearOutput (X₀ := X₀) ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam_lo
    hT_all_pos hT_hi hTendsto hε
  linarith [le_liminf_of_le hcobdd hev]

/-- Ultimate lower bound
$\liminf_{t \to \infty} \bar{y}(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ along
`Papers.«arxiv-2311.06087».impulsiveLinearOutput` when $0 \le \lambda_* \le \lambda_n \le \lambda^*$
and
$0 < T_* \le T_n \le T^*$. -/
theorem liminf_impulsiveLinearOutput_ge
    {a₁ a₂ a₃ g₁ g₂ t₀ lamSub lamStar TStar TSup : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : 0 ≤ lamSub) (hlam_lo : ∀ n, lamSub ≤ lamSeq n) (hlam_hi : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT_lo : ∀ n, TStar ≤ TSeq n) (hT_hi : ∀ n, TSeq n ≤ TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
      Filter.liminf (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) atTop :=
  (isBoundedUnder_and_liminf_impulsiveLinearOutput_ge
    ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam_lo hlam_hi hT_pos hT_lo hT_hi).2.2

/-! ### 5. Autonomous closed-loop pulse-modulated feedback bounds -/

/-- Guarded well-posedness and ultimate upper output bound for the autonomous closed-loop
pulse-modulated cascade whenever $\lambda_n \le \lambda^*$ and $T_n \ge T_* > 0$. -/
theorem isBoundedUnder_and_limsup_closedLoop_impulsiveLinearOutput_le
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamStar TStar : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (hlam : ∀ n, closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ lamStar) (hT_pos : 0 < TStar)
    (hT : ∀ n, TStar ≤ closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n) :
    IsBoundedUnder (· ≤ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀) ∧
      IsCoboundedUnder (· ≤ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀) ∧
      Filter.limsup (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
        atTop ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar :=
  isBoundedUnder_and_limsup_impulsiveLinearOutput_le ha₁ ha₂ ha₃ hg₁ hg₂
    (fun n ↦ (closedLoopLamSeq_pos hMod _ _ _ _ n).le) hlam hT_pos hT

/-- Ultimate upper output bound
$\limsup_{t \to \infty} \bar{y}(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$
for the autonomous closed-loop pulse-modulated cascade whenever $\lambda_n \le \lambda^*$ and
$T_n \ge T_* > 0$. -/
theorem limsup_closedLoop_impulsiveLinearOutput_le
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamStar TStar : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (hlam : ∀ n, closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ lamStar) (hT_pos : 0 < TStar)
    (hT : ∀ n, TStar ≤ closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n) :
    Filter.limsup (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
      cascadeInput cascadeOutput t₀
      (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
      (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
      atTop ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar :=
  (isBoundedUnder_and_limsup_closedLoop_impulsiveLinearOutput_le
    ha₁ ha₂ ha₃ hg₁ hg₂ hMod hlam hT_pos hT).2.2

/-- Uniform modulation-envelope specialization
$\limsup_{t \to \infty} \bar{y}(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{F_2}{1 - e^{-a_1 \Phi_1}}$
for any trajectory of the autonomous closed-loop pulse-modulated cascade. -/
theorem limsup_closedLoop_impulsiveLinearOutput_le_modulation
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) :
    Filter.limsup (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
      cascadeInput cascadeOutput t₀
      (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
      (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
      atTop ≤ transientUpperBound a₁ a₂ a₃ g₁ g₂ F₂ Φ₁ :=
  limsup_closedLoop_impulsiveLinearOutput_le ha₁ ha₂ ha₃ hg₁ hg₂ hMod
    (fun n ↦ (closedLoopLamSeq_mem_Icc hMod _ _ _ _ n).2) hMod.phi_min_pos
    (fun n ↦ (closedLoopTSeq_mem_Icc hMod _ _ _ _ n).1)

/-- Guarded well-posedness and ultimate lower output bound for the autonomous closed-loop
pulse-modulated cascade whenever $\lambda_n \ge \lambda_* \ge 0$ and $T_n \le T^*$. -/
theorem isBoundedUnder_and_liminf_closedLoop_impulsiveLinearOutput_ge
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamSub TSup : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (hlam_nn : 0 ≤ lamSub)
    (hlam : ∀ n, lamSub ≤ closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput
      cascadeOutput Φ F X₀ n)
    (hT : ∀ n, closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ TSup) :
    IsBoundedUnder (· ≥ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀) ∧
      IsCoboundedUnder (· ≥ ·) atTop (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀) ∧
      transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
        Filter.liminf (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀
          (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
          (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
          atTop :=
  isBoundedUnder_and_liminf_impulsiveLinearOutput_ge ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam
    (fun n ↦ (closedLoopLamSeq_mem_Icc hMod _ _ _ _ n).2) hMod.phi_min_pos
    (fun n ↦ (closedLoopTSeq_mem_Icc hMod _ _ _ _ n).1) hT

/-- Ultimate lower output bound
$\liminf_{t \to \infty} \bar{y}(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ for the autonomous
closed-loop pulse-modulated cascade whenever $\lambda_n \ge \lambda_* \ge 0$ and $T_n \le T^*$. -/
theorem liminf_closedLoop_impulsiveLinearOutput_ge
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamSub TSup : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (hlam_nn : 0 ≤ lamSub)
    (hlam : ∀ n, lamSub ≤ closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput
      cascadeOutput Φ F X₀ n)
    (hT : ∀ n, closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
      Filter.liminf (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
        atTop :=
  (isBoundedUnder_and_liminf_closedLoop_impulsiveLinearOutput_ge
    ha₁ ha₂ ha₃ hg₁ hg₂ hMod hlam_nn hlam hT).2.2

/-- Uniform modulation-envelope specialization
$\liminf_{t \to \infty} \bar{y}(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{F_1 e^{-a_1 \Phi_2}}{1 - e^{-a_1 \Phi_2}}$ for any trajectory of
the autonomous closed-loop pulse-modulated cascade. -/
theorem liminf_closedLoop_impulsiveLinearOutput_ge_modulation
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ F₁ Φ₂ ≤
      Filter.liminf (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀
        (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
        (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀)
        atTop :=
  liminf_closedLoop_impulsiveLinearOutput_ge ha₁ ha₂ ha₃ hg₁ hg₂ hMod hMod.amp_min_pos.le
    (fun n ↦ (closedLoopLamSeq_mem_Icc hMod _ _ _ _ n).1)
    (fun n ↦ (closedLoopTSeq_mem_Icc hMod _ _ _ _ n).2)

/-! ### 6. Transfer to arbitrary classical `IsImpulsiveSolution` trajectories -/

/-- Any classical solution `Papers.«arxiv-2311.06087».IsImpulsiveSolution` of the cascaded PK plant
whose output
$t \mapsto C x(t)$ is continuous on $[t_0, \infty)$ agrees with
`Papers.«arxiv-2311.06087».impulsiveLinearOutput`
across $[t_0, \infty)$. -/
theorem IsImpulsiveSolution.eqOn_impulsiveLinearOutput_cascade
    {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ x)
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀)) :
    Set.EqOn (fun t ↦ dotProduct cascadeOutput (x t))
      (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀) (Set.Ici t₀) := by
  intro t ht
  change dotProduct cascadeOutput (x t) = _
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto ht
  rcases lt_or_eq_of_le htn.1 with hlt | rfl
  · rw [impulsiveLinearOutput_def, hx.eq_impulsiveState_of_mem_Ioo hT ⟨hlt, htn.2⟩]
  · set τ := firingTime t₀ TSeq n
    have hlt_succ : τ < firingTime t₀ TSeq (n + 1) :=
      (strictMono_firingTime hT) (Nat.lt_succ_self n)
    have hlim_x : Tendsto (fun s ↦ dotProduct cascadeOutput (x s)) (𝓝[>] τ)
        (𝓝 (dotProduct cascadeOutput (x τ))) :=
      (hcont τ ht).mono (fun s (hs : τ < s) ↦ ht.trans hs.le)
    have hlim_imp : Tendsto (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
        cascadeInput cascadeOutput t₀ TSeq lamSeq X₀) (𝓝[>] τ)
        (𝓝 (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ TSeq lamSeq X₀ τ)) :=
      ((continuousOn_impulsiveLinearOutput_cascade hT hTendsto) τ ht).mono
        (fun s (hs : τ < s) ↦ ht.trans hs.le)
    have heq_Ioo : (fun s ↦ dotProduct cascadeOutput (x s)) =ᶠ[𝓝[>] τ]
        impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂)
          cascadeInput cascadeOutput t₀ TSeq lamSeq X₀ := by
      filter_upwards [Ioo_mem_nhdsGT hlt_succ] with s hs
      rw [impulsiveLinearOutput_def, hx.eq_impulsiveState_of_mem_Ioo hT hs]
    exact tendsto_nhds_unique hlim_x (hlim_imp.congr' heq_Ioo.symm)

/-- Filter-eventual agreement `C x =ᶠ[atTop] impulsiveLinearOutput` for any continuous-output
classical impulsive solution of the cascaded PK plant. -/
theorem IsImpulsiveSolution.eventuallyEq_impulsiveLinearOutput_cascade
    {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ x)
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀)) :
    (fun t ↦ dotProduct cascadeOutput (x t)) =ᶠ[atTop]
      impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀ :=
  (eventually_ge_atTop t₀).mono (hx.eqOn_impulsiveLinearOutput_cascade hT hTendsto hcont)

/-- Ultimate upper bound
$\limsup_{t \to \infty} C x(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$
for any continuous-output classical solution `Papers.«arxiv-2311.06087».IsImpulsiveSolution` with
$0 \le \lambda_n \le \lambda^*$ and $T_n \ge T_* > 0$. -/
theorem IsImpulsiveSolution.limsup_dotProduct_cascadeOutput_le
    {a₁ a₂ a₃ g₁ g₂ t₀ lamStar TStar : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ x)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : ∀ n, 0 ≤ lamSeq n) (hlam : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT : ∀ n, TStar ≤ TSeq n) :
    Filter.limsup (fun t ↦ dotProduct cascadeOutput (x t)) atTop ≤
      transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar := by
  rw [limsup_congr (hx.eventuallyEq_impulsiveLinearOutput_cascade
    (fun k ↦ lt_of_lt_of_le hT_pos (hT k)) (tendsto_firingTime_atTop_of_le hT_pos hT) hcont)]
  exact limsup_impulsiveLinearOutput_le ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam hT_pos hT

/-- Ultimate lower bound
$\liminf_{t \to \infty} C x(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ for any
continuous-output classical solution `Papers.«arxiv-2311.06087».IsImpulsiveSolution` with
$0 \le \lambda_* \le \lambda_n \le \lambda^*$ and $0 < T_* \le T_n \le T^*$. -/
theorem IsImpulsiveSolution.liminf_dotProduct_cascadeOutput_ge
    {a₁ a₂ a₃ g₁ g₂ t₀ lamSub lamStar TStar TSup : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ x)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hlam_nn : 0 ≤ lamSub) (hlam_lo : ∀ n, lamSub ≤ lamSeq n) (hlam_hi : ∀ n, lamSeq n ≤ lamStar)
    (hT_pos : 0 < TStar) (hT_lo : ∀ n, TStar ≤ TSeq n) (hT_hi : ∀ n, TSeq n ≤ TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
      Filter.liminf (fun t ↦ dotProduct cascadeOutput (x t)) atTop := by
  rw [liminf_congr (hx.eventuallyEq_impulsiveLinearOutput_cascade
    (fun k ↦ lt_of_lt_of_le hT_pos (hT_lo k)) (tendsto_firingTime_atTop_of_le hT_pos hT_lo) hcont)]
  exact liminf_impulsiveLinearOutput_ge ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam_lo hlam_hi
    hT_pos hT_lo hT_hi

/-- Closed-loop ultimate upper bound
$\limsup_{t \to \infty} C x(t) \le \frac{g_1 g_2}{a_2 a_3} \frac{\lambda^*}{1 - e^{-a_1 T_*}}$
for any continuous-output classical solution `Papers.«arxiv-2311.06087».IsImpulsiveSolution` driven
by
`Papers.«arxiv-2311.06087».closedLoopTSeq` and `Papers.«arxiv-2311.06087».closedLoopLamSeq`. -/
theorem IsImpulsiveSolution.limsup_closedLoop_dotProduct_cascadeOutput_le
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamStar TStar : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀
      (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
      (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀ x)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (hlam : ∀ n, closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ lamStar) (hT_pos : 0 < TStar)
    (hT : ∀ n, TStar ≤ closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n) :
    Filter.limsup (fun t ↦ dotProduct cascadeOutput (x t)) atTop ≤
      transientUpperBound a₁ a₂ a₃ g₁ g₂ lamStar TStar :=
  hx.limsup_dotProduct_cascadeOutput_le hcont ha₁ ha₂ ha₃ hg₁ hg₂
    (fun n ↦ (closedLoopLamSeq_pos hMod _ _ _ _ n).le) hlam hT_pos hT

/-- Closed-loop ultimate lower bound
$\liminf_{t \to \infty} C x(t) \ge
\frac{g_1 g_2}{a_2 a_3} \frac{\lambda_* e^{-a_1 T^*}}{1 - e^{-a_1 T^*}}$ for any
continuous-output classical solution `Papers.«arxiv-2311.06087».IsImpulsiveSolution` driven by
`Papers.«arxiv-2311.06087».closedLoopTSeq` and `Papers.«arxiv-2311.06087».closedLoopLamSeq`. -/
theorem IsImpulsiveSolution.liminf_closedLoop_dotProduct_cascadeOutput_ge
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ t₀ lamSub TSup : ℝ} {Φ F : ℝ → ℝ} {X₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀
      (closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀)
      (closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput Φ F X₀) X₀ x)
    (hcont : ContinuousOn (fun t ↦ dotProduct cascadeOutput (x t)) (Set.Ici t₀))
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (hlam_nn : 0 ≤ lamSub)
    (hlam : ∀ n, lamSub ≤ closedLoopLamSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput
      cascadeOutput Φ F X₀ n)
    (hT : ∀ n, closedLoopTSeq (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      Φ F X₀ n ≤ TSup) :
    transientLowerBound a₁ a₂ a₃ g₁ g₂ lamSub TSup ≤
      Filter.liminf (fun t ↦ dotProduct cascadeOutput (x t)) atTop :=
  hx.liminf_dotProduct_cascadeOutput_ge hcont ha₁ ha₂ ha₃ hg₁ hg₂ hlam_nn hlam
    (fun n ↦ (closedLoopLamSeq_mem_Icc hMod _ _ _ _ n).2) hMod.phi_min_pos
    (fun n ↦ (closedLoopTSeq_mem_Icc hMod _ _ _ _ n).1) hT

end LimsupLiminfBounds

end Papers.arxiv_2311_06087

end
