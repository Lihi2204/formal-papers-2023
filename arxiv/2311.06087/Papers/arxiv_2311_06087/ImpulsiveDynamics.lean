module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import Papers.arxiv_2311_06087.Plant

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pulse-Modulated Impulsive Feedback Dynamics and Closed-Loop Trajectories

This module formalizes the combined frequency- and amplitude-modulated impulsive feedback
operator, discrete pre-jump rollouts, piecewise-smooth continuous-time impulsive trajectories, and
autonomous closed-loop feedback rollouts from Sections III–IV of Medvedev, Proskurnikov, and
Zhusubaliyev, *Impulsive feedback control for dosing applications* (`arXiv:2311.06087v1`):

1. **Admissible pulse-modulation laws and firing schedules**:
   `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, saturated Hill modulation admissibility
   `Papers.«arxiv-2311.06087».isAdmissibleModulation_saturated_hillPD`, and firing schedules
   `Papers.«arxiv-2311.06087».firingTime` bridged to `Dynamics.IsEventSchedule` and
   `Dynamics.HasDwellTime`.
2. **Pre-jump discrete dynamics and continuous-time impulsive trajectories**:
   `Papers.«arxiv-2311.06087».preJumpState`, `Papers.«arxiv-2311.06087».impulsiveState`,
   classical impulsive differential equation characterization
   `Papers.«arxiv-2311.06087».IsImpulsiveSolution` with existence and uniqueness on every
   inter-firing interval, linear and Wiener outputs
   (`Papers.«arxiv-2311.06087».impulsiveLinearOutput`,
   `Papers.«arxiv-2311.06087».impulsiveWienerOutput`) with global continuity across bolus jumps on
   `[t₀, ∞)`, and compartment nonnegativity (`Papers.«arxiv-2311.06087».impulsiveState_nonneg`).
3. **Autonomous closed-loop pulse-modulated rollout**:
   `Papers.«arxiv-2311.06087».closedLoopPreJump`, `Papers.«arxiv-2311.06087».closedLoopTSeq`,
   `Papers.«arxiv-2311.06087».closedLoopLamSeq`, and unbounded firing-time divergence
   `Papers.«arxiv-2311.06087».tendsto_firingTime_closedLoopTSeq_atTop`.

## Main declarations

- `Papers.«arxiv-2311.06087».IsAdmissibleModulation`,
  `Papers.«arxiv-2311.06087».isAdmissibleModulation_saturated_hillPD`,
  `Papers.«arxiv-2311.06087».firingTime`.
- `Papers.«arxiv-2311.06087».preJumpState`, `Papers.«arxiv-2311.06087».impulsiveState`,
  `Papers.«arxiv-2311.06087».hasDerivAt_impulsiveState`,
  `Papers.«arxiv-2311.06087».tendsto_impulsiveState_left`,
  `Papers.«arxiv-2311.06087».tendsto_impulsiveState_right`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution`,
  `Papers.«arxiv-2311.06087».isImpulsiveSolution_impulsiveState`,
  `Papers.«arxiv-2311.06087».IsImpulsiveSolution.eq_impulsiveState_of_mem_Ioo`,
  `Papers.«arxiv-2311.06087».impulsiveLinearOutput`,
  `Papers.«arxiv-2311.06087».impulsiveWienerOutput`,
  `Papers.«arxiv-2311.06087».continuousOn_impulsiveLinearOutput_cascade`,
  `Papers.«arxiv-2311.06087».continuousOn_impulsiveState_cascade_one`,
  `Papers.«arxiv-2311.06087».impulsiveState_nonneg`.
- `Papers.«arxiv-2311.06087».closedLoopPreJump`, `Papers.«arxiv-2311.06087».closedLoopTSeq`,
  `Papers.«arxiv-2311.06087».closedLoopLamSeq`,
  `Papers.«arxiv-2311.06087».closedLoopPreJump_eq_preJumpState`,
  `Papers.«arxiv-2311.06087».tendsto_firingTime_closedLoopTSeq_atTop`.

## Source correspondence

- Section III (`\eqref{eq:2}`, `\eqref{eq:2a}`, lines 125–154) and Section IV (`\eqref{eq:1c}`,
  `\eqref{eq:1d}`, lines 173–180) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - `Papers.«arxiv-2311.06087».IsAdmissibleModulation`,
    `Papers.«arxiv-2311.06087».isAdmissibleModulation_saturated_hillPD`,
    `Papers.«arxiv-2311.06087».firingTime`, `Papers.«arxiv-2311.06087».preJumpState`,
    `Papers.«arxiv-2311.06087».impulsiveState`, `Papers.«arxiv-2311.06087».IsImpulsiveSolution`,
    `Papers.«arxiv-2311.06087».impulsiveLinearOutput`,
    `Papers.«arxiv-2311.06087».impulsiveWienerOutput`,
    `Papers.«arxiv-2311.06087».continuousOn_impulsiveLinearOutput_cascade`,
    `Papers.«arxiv-2311.06087».impulsiveState_nonneg`,
    `Papers.«arxiv-2311.06087».closedLoopPreJump`, `Papers.«arxiv-2311.06087».closedLoopTSeq`,
    `Papers.«arxiv-2311.06087».closedLoopLamSeq`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_06087

open PaperLib.Dynamics

/-! ### 3. Combined pulse-modulated feedback and impulsive trajectories -/

section ImpulsiveFeedback

/-- Admissibility conditions on a frequency-modulation function $\Phi$ and an amplitude-modulation
function $F$: positive bounds $0 < \Phi_1 \le \Phi(\cdot) \le \Phi_2$ and
$0 < F_1 \le F(\cdot) \le F_2$, together with continuity, monotonicity of $\Phi$, and antitonicity
of $F$ on $[0, \infty)$. -/
def IsAdmissibleModulation (Φ₁ Φ₂ F₁ F₂ : ℝ) (Φ F : ℝ → ℝ) : Prop :=
  0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
    ContinuousOn Φ (Set.Ici 0) ∧ ContinuousOn F (Set.Ici 0) ∧
    MonotoneOn Φ (Set.Ici 0) ∧ AntitoneOn F (Set.Ici 0) ∧
    (∀ y, Φ y ∈ Set.Icc Φ₁ Φ₂) ∧ (∀ y, F y ∈ Set.Icc F₁ F₂)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».IsAdmissibleModulation`. -/
theorem isAdmissibleModulation_def (Φ₁ Φ₂ F₁ F₂ : ℝ) (Φ F : ℝ → ℝ) :
    IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F =
      (0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
        ContinuousOn Φ (Set.Ici 0) ∧ ContinuousOn F (Set.Ici 0) ∧
        MonotoneOn Φ (Set.Ici 0) ∧ AntitoneOn F (Set.Ici 0) ∧
        (∀ y, Φ y ∈ Set.Icc Φ₁ Φ₂) ∧ (∀ y, F y ∈ Set.Icc F₁ F₂)) := rfl

@[simp, grind =]
lemma isAdmissibleModulation_iff {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ} :
    IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F ↔
      0 < Φ₁ ∧ Φ₁ ≤ Φ₂ ∧ 0 < F₁ ∧ F₁ ≤ F₂ ∧
        ContinuousOn Φ (Set.Ici 0) ∧ ContinuousOn F (Set.Ici 0) ∧
        MonotoneOn Φ (Set.Ici 0) ∧ AntitoneOn F (Set.Ici 0) ∧
        (∀ y, Φ y ∈ Set.Icc Φ₁ Φ₂) ∧ (∀ y, F y ∈ Set.Icc F₁ F₂) := Iff.rfl

/-- Lower inter-dose period bound $\Phi_1 > 0$ of an admissible modulation pair. -/
theorem IsAdmissibleModulation.phi_min_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : 0 < Φ₁ := h.1
/-- Ordering $\Phi_1 \le \Phi_2$ of the inter-dose period bounds. -/
theorem IsAdmissibleModulation.phi_min_le_max {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : Φ₁ ≤ Φ₂ := h.2.1
/-- Lower bolus-dose bound $F_1 > 0$ of an admissible modulation pair. -/
theorem IsAdmissibleModulation.amp_min_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : 0 < F₁ := h.2.2.1
/-- Ordering $F_1 \le F_2$ of the bolus-dose bounds. -/
theorem IsAdmissibleModulation.amp_min_le_max {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : F₁ ≤ F₂ := h.2.2.2.1
/-- Continuity of the frequency-modulation function $\Phi$ on $[0, \infty)$. -/
theorem IsAdmissibleModulation.continuousOn_phi {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : ContinuousOn Φ (Set.Ici 0) := h.2.2.2.2.1
/-- Continuity of the amplitude-modulation function $F$ on $[0, \infty)$. -/
theorem IsAdmissibleModulation.continuousOn_amp {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : ContinuousOn F (Set.Ici 0) := h.2.2.2.2.2.1
/-- Nondecreasing property of $\Phi$ on $[0, \infty)$. -/
theorem IsAdmissibleModulation.monotoneOn_phi {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : MonotoneOn Φ (Set.Ici 0) := h.2.2.2.2.2.2.1
/-- Nonincreasing property of $F$ on $[0, \infty)$. -/
theorem IsAdmissibleModulation.antitoneOn_amp {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) : AntitoneOn F (Set.Ici 0) := h.2.2.2.2.2.2.2.1
/-- Interval range bound $\Phi(y) \in [\Phi_1, \Phi_2]$. -/
theorem IsAdmissibleModulation.phi_mem_Icc {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (y : ℝ) : Φ y ∈ Set.Icc Φ₁ Φ₂ :=
  h.2.2.2.2.2.2.2.2.1 y
/-- Interval range bound $F(y) \in [F_1, F_2]$. -/
theorem IsAdmissibleModulation.amp_mem_Icc {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (y : ℝ) : F y ∈ Set.Icc F₁ F₂ :=
  h.2.2.2.2.2.2.2.2.2 y
/-- Strict positivity $\Phi(y) > 0$ of every modulated inter-dose period. -/
theorem IsAdmissibleModulation.phi_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (y : ℝ) : 0 < Φ y :=
  lt_of_lt_of_le h.phi_min_pos (h.phi_mem_Icc y).1
/-- Strict positivity $F(y) > 0$ of every modulated bolus dose. -/
theorem IsAdmissibleModulation.amp_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F) (y : ℝ) : 0 < F y :=
  lt_of_lt_of_le h.amp_min_pos (h.amp_mem_Icc y).1

/-- Saturated piecewise-affine Hill modulation functions
$\Phi(\bar{y}) = \max(\Phi_1, \min(\Phi_2, k_2 \varphi(\bar{y}) + k_1))$ and
$F(\bar{y}) = \max(F_1, \min(F_2, k_4 \varphi(\bar{y}) + k_3))$ satisfy
`Papers.«arxiv-2311.06087».IsAdmissibleModulation` whenever $k_2 \le 0 \le k_4$. -/
theorem isAdmissibleModulation_saturated_hillPD {C₅₀ γ Φ₁ Φ₂ F₁ F₂ k₁ k₂ k₃ k₄ : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hΦ₁ : 0 < Φ₁) (hΦ : Φ₁ ≤ Φ₂)
    (hF₁ : 0 < F₁) (hF : F₁ ≤ F₂) (hk₂ : k₂ ≤ 0) (hk₄ : 0 ≤ k₄) :
    IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂
      (fun yBar ↦ max Φ₁ (min Φ₂ (k₂ * hillPD C₅₀ γ yBar + k₁)))
      (fun yBar ↦ max F₁ (min F₂ (k₄ * hillPD C₅₀ γ yBar + k₃))) := by
  have hcont_hill := continuousOn_hillPD hC hγ
  have hanti_hill := (strictAntiOn_hillPD hC hγ).antitoneOn
  refine ⟨hΦ₁, hΦ, hF₁, hF, ?_, ?_, ?_, ?_,
    fun _ ↦ ⟨le_max_left _ _, max_le hΦ (min_le_left _ _)⟩,
    fun _ ↦ ⟨le_max_left _ _, max_le hF (min_le_left _ _)⟩⟩
  · exact continuousOn_const.sup
      (continuousOn_const.inf ((continuousOn_const.mul hcont_hill).add continuousOn_const))
  · exact continuousOn_const.sup
      (continuousOn_const.inf ((continuousOn_const.mul hcont_hill).add continuousOn_const))
  · intro a ha b hb hab
    exact max_le_max_left Φ₁ (min_le_min_left Φ₂
      (by linarith [mul_le_mul_of_nonpos_left (hanti_hill ha hb hab) hk₂]))
  · intro a ha b hb hab
    exact max_le_max_left F₁ (min_le_min_left F₂
      (by linarith [mul_le_mul_of_nonneg_left (hanti_hill ha hb hab) hk₄]))

/-- Cumulative firing-time schedule $t_n = t_0 + \sum_{k=0}^{n-1} T_k$. -/
def firingTime (t₀ : ℝ) (TSeq : ℕ → ℝ) (n : ℕ) : ℝ :=
  t₀ + ∑ k ∈ Finset.range n, TSeq k

/-- Definitional expansion of `Papers.«arxiv-2311.06087».firingTime`. -/
theorem firingTime_def (t₀ : ℝ) (TSeq : ℕ → ℝ) (n : ℕ) :
    firingTime t₀ TSeq n = t₀ + ∑ k ∈ Finset.range n, TSeq k := rfl

@[simp, grind =]
lemma firingTime_zero (t₀ : ℝ) (TSeq : ℕ → ℝ) :
    firingTime t₀ TSeq 0 = t₀ := by simp [firingTime_def]

@[simp, grind =]
lemma firingTime_succ (t₀ : ℝ) (TSeq : ℕ → ℝ) (n : ℕ) :
    firingTime t₀ TSeq (n + 1) = firingTime t₀ TSeq n + TSeq n := by
  rw [firingTime_def, firingTime_def, Finset.sum_range_succ, add_assoc]

@[simp]
lemma firingTime_const (t₀ T : ℝ) (n : ℕ) :
    firingTime t₀ (fun _ ↦ T) n = t₀ + n * T := by simp [firingTime_def]

/-- Monotonicity of `Papers.«arxiv-2311.06087».firingTime` under nonnegative inter-firing intervals.
-/
theorem monotone_firingTime {t₀ : ℝ} {TSeq : ℕ → ℝ} (hT : ∀ n, 0 ≤ TSeq n) :
    Monotone (firingTime t₀ TSeq) :=
  monotone_nat_of_le_succ fun n ↦ by rw [firingTime_succ]; linarith [hT n]

/-- Strict monotonicity of `Papers.«arxiv-2311.06087».firingTime` under strictly positive
inter-firing intervals. -/
theorem strictMono_firingTime {t₀ : ℝ} {TSeq : ℕ → ℝ} (hT : ∀ n, 0 < TSeq n) :
    StrictMono (firingTime t₀ TSeq) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [firingTime_succ]; linarith [hT n]

/-- Linear growth lower bound $t_0 + n T_{\min} \le t_n$ when $T_k \ge T_{\min}$ for all $k$. -/
theorem firingTime_ge_add_mul {t₀ T_min : ℝ} {TSeq : ℕ → ℝ} (hT : ∀ n, T_min ≤ TSeq n) (n : ℕ) :
    t₀ + n * T_min ≤ firingTime t₀ TSeq n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [firingTime_succ, Nat.cast_succ, right_distrib, one_mul]
    linarith [hT k]

/-- Divergence $t_n \to +\infty$ as $n \to \infty$ whenever $T_n \ge T_{\min} > 0$. -/
theorem tendsto_firingTime_atTop_of_le {t₀ T_min : ℝ} {TSeq : ℕ → ℝ}
    (hmin : 0 < T_min) (hT : ∀ n, T_min ≤ TSeq n) :
    Tendsto (firingTime t₀ TSeq) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - t₀) / T_min)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmul : b - t₀ ≤ N * T_min := (div_le_iff₀ hmin).mp hN
  have hNn : (N : ℝ) * T_min ≤ (n : ℝ) * T_min :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hmin.le
  linarith [firingTime_ge_add_mul (t₀ := t₀) hT n]

/-- Anchored at $t_0 = 0$, `Papers.«arxiv-2311.06087».firingTime` with nonnegative steps is a hybrid
event schedule
(`Papers.«arxiv-2311.06087».IsEventSchedule`). -/
theorem isEventSchedule_firingTime_zero {TSeq : ℕ → ℝ} (hT : ∀ n, 0 ≤ TSeq n) :
    IsEventSchedule (firingTime 0 TSeq) := by
  rw [isEventSchedule_iff]
  exact ⟨firingTime_zero 0 TSeq, monotone_firingTime hT⟩

/-- Anchored at $t_0 = 0$, `Papers.«arxiv-2311.06087».firingTime` with $T_n \ge T_{\min} > 0$
satisfies the uniform
dwell-time condition `Papers.«arxiv-2311.06087».HasDwellTime`. -/
theorem hasDwellTime_firingTime_zero {T_min : ℝ} {TSeq : ℕ → ℝ}
    (hmin : 0 < T_min) (hT : ∀ n, T_min ≤ TSeq n) :
    HasDwellTime (firingTime 0 TSeq) T_min := by
  rw [hasDwellTime_iff]
  refine ⟨isEventSchedule_firingTime_zero fun n ↦ le_trans hmin.le (hT n), hmin, fun j ↦ ?_⟩
  rw [firingTime_succ, add_sub_cancel_left]
  exact hT j

/-- Pairwise disjointness of the half-open inter-firing intervals $[t_m, t_{m+1})$ when
$T_k \ge 0$. -/
theorem eq_of_mem_Ico_firingTime {t₀ t : ℝ} {TSeq : ℕ → ℝ} (hT : ∀ k, 0 ≤ TSeq k) {m n : ℕ}
    (hm : t ∈ Set.Ico (firingTime t₀ TSeq m) (firingTime t₀ TSeq (m + 1)))
    (hn : t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    m = n := by
  have hmono := monotone_firingTime (t₀ := t₀) hT
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso; linarith [hmono hlt, hm.2, hn.1]
  · rfl
  · exfalso; linarith [hmono hgt, hn.2, hm.1]

/-- Unbounded monotone firing schedules partition $[t_0, \infty)$ into half-open intervals
$[t_n, t_{n+1})$. -/
theorem exists_mem_Ico_firingTime {t₀ t : ℝ} {TSeq : ℕ → ℝ}
    (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) (ht₀ : t₀ ≤ t) :
    ∃ n : ℕ, t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hTendsto (t + 1)).exists
  suffices ∀ K : ℕ, t < firingTime t₀ TSeq K →
      ∃ n < K, t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)) by
    obtain ⟨n, _, hn⟩ := this N (by linarith)
    exact ⟨n, hn⟩
  intro K
  induction K with
  | zero => intro h0; rw [firingTime_zero] at h0; linarith
  | succ k ih =>
    intro hsucc
    rcases lt_or_ge t (firingTime t₀ TSeq k) with hlt | hge
    · obtain ⟨n, hnk, hn⟩ := ih hlt
      exact ⟨n, Nat.lt_succ_of_lt hnk, hn⟩
    · exact ⟨k, Nat.lt_succ_self k, ⟨hge, hsucc⟩⟩

/-- Discrete pre-jump state sequence $X_n = x(t_n^-)$ governed by
$X_{n+1} = e^{T_n A} (X_n + \lambda_n B)$ starting from $X_0$. -/
noncomputable def preJumpState (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => X₀
  | n + 1 => NormedSpace.exp (TSeq n • A) *ᵥ (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B)

@[simp, grind =]
lemma preJumpState_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) :
    preJumpState A B TSeq lamSeq X₀ 0 = X₀ := rfl

@[simp, grind =]
lemma preJumpState_succ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    preJumpState A B TSeq lamSeq X₀ (n + 1) =
      NormedSpace.exp (TSeq n • A) *ᵥ (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B) := rfl

/-- Continuous-time impulsive state trajectory $x(t) = e^{(t - t_n) A} (X_n + \lambda_n B)$ on each
inter-firing interval $[t_n, t_{n+1})$, defaulting to $X_0$ outside $\bigcup_n [t_n, t_{n+1})$. -/
noncomputable def impulsiveState (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  @dite _ (∃ n : ℕ, t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)))
    (Classical.propDecidable _)
    (fun h ↦
      let n := Classical.choose h
      NormedSpace.exp ((t - firingTime t₀ TSeq n) • A) *ᵥ
        (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B))
    (fun _ ↦ X₀)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».impulsiveState`. -/
theorem impulsiveState_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) :
    impulsiveState A B t₀ TSeq lamSeq X₀ t =
      @dite _ (∃ n : ℕ, t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)))
        (Classical.propDecidable _)
        (fun h ↦
          let n := Classical.choose h
          NormedSpace.exp ((t - firingTime t₀ TSeq n) • A) *ᵥ
            (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B))
        (fun _ ↦ X₀) := rfl

/-- Explicit exponential flow formula for `Papers.«arxiv-2311.06087».impulsiveState` on $[t_n,
t_{n+1})$ when
$T_k \ge 0$ for all $k$. -/
theorem impulsiveState_eq_of_mem_Ico_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ t : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ}
    (hT : ∀ k, 0 ≤ TSeq k)
    (ht : t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    impulsiveState A B t₀ TSeq lamSeq X₀ t =
      NormedSpace.exp ((t - firingTime t₀ TSeq n) • A) *ᵥ
        (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B) := by
  have hex : ∃ m : ℕ, t ∈ Set.Ico (firingTime t₀ TSeq m) (firingTime t₀ TSeq (m + 1)) := ⟨n, ht⟩
  rw [impulsiveState_def, dite_eq_left hex,
    eq_of_mem_Ico_firingTime hT (Classical.choose_spec hex) ht]

/-- Explicit exponential flow formula for `Papers.«arxiv-2311.06087».impulsiveState` on $[t_n,
t_{n+1})$ when
$T_k > 0$ for all $k$. -/
theorem impulsiveState_eq_of_mem_Ico {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ t : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ}
    (hT : ∀ k, 0 < TSeq k)
    (ht : t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    impulsiveState A B t₀ TSeq lamSeq X₀ t =
      NormedSpace.exp ((t - firingTime t₀ TSeq n) • A) *ᵥ
        (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B) :=
  impulsiveState_eq_of_mem_Ico_nonneg (fun k ↦ (hT k).le) ht

/-- Post-jump value $x(t_n) = X_n + \lambda_n B$ of `Papers.«arxiv-2311.06087».impulsiveState` at
each firing
instant $t_n$ when $T_k > 0$. -/
theorem impulsiveState_firingTime {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    impulsiveState A B t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq n) =
      preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B := by
  have hmem : firingTime t₀ TSeq n ∈
      Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)) :=
    ⟨le_rfl, (strictMono_firingTime hT) (Nat.lt_succ_self n)⟩
  rw [impulsiveState_eq_of_mem_Ico hT hmem, sub_self, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mulVec]

/-- On every open inter-firing interval $(t_n, t_{n+1})$, `Papers.«arxiv-2311.06087».impulsiveState`
satisfies the
homogeneous linear ODE $\dot{x}(t) = A x(t)$. -/
theorem hasDerivAt_impulsiveState {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ t : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {n : ℕ}
    (hT : ∀ k, 0 < TSeq k)
    (ht : t ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    HasDerivAt (impulsiveState A B t₀ TSeq lamSeq X₀)
      (A *ᵥ impulsiveState A B t₀ TSeq lamSeq X₀ t) t := by
  set v := preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B
  have heq : impulsiveState A B t₀ TSeq lamSeq X₀ =ᶠ[𝓝 t]
      fun s ↦ NormedSpace.exp ((s - firingTime t₀ TSeq n) • A) *ᵥ v := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact impulsiveState_eq_of_mem_Ico hT ⟨hs.1.le, hs.2⟩
  rw [impulsiveState_eq_of_mem_Ico hT ⟨ht.1.le, ht.2⟩]
  exact (hasDerivAt_exp_sub_mulVec A (firingTime t₀ TSeq n) v t).congr_of_eventuallyEq heq

/-- Left-sided limit $\lim_{t \to t_{n+1}^-} x(t) = X_{n+1}$ of
`Papers.«arxiv-2311.06087».impulsiveState`. -/
theorem tendsto_impulsiveState_left {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    Tendsto (impulsiveState A B t₀ TSeq lamSeq X₀)
      (𝓝[<] (firingTime t₀ TSeq (n + 1))) (𝓝 (preJumpState A B TSeq lamSeq X₀ (n + 1))) := by
  set v := preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B
  have hlt : firingTime t₀ TSeq n < firingTime t₀ TSeq (n + 1) :=
    (strictMono_firingTime hT) (Nat.lt_succ_self n)
  have hval : NormedSpace.exp
      ((firingTime t₀ TSeq (n + 1) - firingTime t₀ TSeq n) • A) *ᵥ v =
      preJumpState A B TSeq lamSeq X₀ (n + 1) := by
    rw [firingTime_succ, add_sub_cancel_left, preJumpState_succ]
  have hcont : Tendsto (fun s ↦ NormedSpace.exp ((s - firingTime t₀ TSeq n) • A) *ᵥ v)
      (𝓝[<] (firingTime t₀ TSeq (n + 1))) (𝓝 (preJumpState A B TSeq lamSeq X₀ (n + 1))) := by
    rw [← hval]
    exact ((continuous_exp_sub_mulVec A (firingTime t₀ TSeq n) v).tendsto
      (firingTime t₀ TSeq (n + 1))).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  exact (impulsiveState_eq_of_mem_Ico hT ⟨hs.1.le, hs.2⟩).symm

/-- Right-sided limit $\lim_{t \to t_n^+} x(t) = X_n + \lambda_n B$ of
`Papers.«arxiv-2311.06087».impulsiveState`. -/
theorem tendsto_impulsiveState_right {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    Tendsto (impulsiveState A B t₀ TSeq lamSeq X₀)
      (𝓝[>] (firingTime t₀ TSeq n)) (𝓝 (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B)) := by
  set v := preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B
  have hlt : firingTime t₀ TSeq n < firingTime t₀ TSeq (n + 1) :=
    (strictMono_firingTime hT) (Nat.lt_succ_self n)
  have hcont : Tendsto (fun s ↦ NormedSpace.exp ((s - firingTime t₀ TSeq n) • A) *ᵥ v)
      (𝓝[>] (firingTime t₀ TSeq n)) (𝓝 v) := by
    have hraw := ((continuous_exp_sub_mulVec A (firingTime t₀ TSeq n) v).tendsto
      (firingTime t₀ TSeq n)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (firingTime t₀ TSeq n)))
    simpa only [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hraw
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
  exact (impulsiveState_eq_of_mem_Ico hT ⟨hs.1.le, hs.2⟩).symm

/-- Classical piecewise-smooth solution predicate for the impulsive linear system $\dot{x} = A x$
on $(t_n, t_{n+1})$ with right-sided initialization $x(t_0^+) = X_0 + \lambda_0 B$ and jump laws
$x(t_{n+1}^+) = x(t_{n+1}^-) + \lambda_{n+1} B$. -/
def IsImpulsiveSolution (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ n, ∀ t ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
      HasDerivAt x (A *ᵥ x t) t) ∧
    Tendsto x (𝓝[>] t₀) (𝓝 (X₀ + lamSeq 0 • B)) ∧
    (∀ n, ∃ xLeft : Fin 3 → ℝ,
      Tendsto x (𝓝[<] (firingTime t₀ TSeq (n + 1))) (𝓝 xLeft) ∧
      Tendsto x (𝓝[>] (firingTime t₀ TSeq (n + 1))) (𝓝 (xLeft + lamSeq (n + 1) • B)))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».IsImpulsiveSolution`. -/
theorem isImpulsiveSolution_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ x =
      ((∀ n, ∀ t ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
          HasDerivAt x (A *ᵥ x t) t) ∧
        Tendsto x (𝓝[>] t₀) (𝓝 (X₀ + lamSeq 0 • B)) ∧
        (∀ n, ∃ xLeft : Fin 3 → ℝ,
          Tendsto x (𝓝[<] (firingTime t₀ TSeq (n + 1))) (𝓝 xLeft) ∧
          Tendsto x (𝓝[>] (firingTime t₀ TSeq (n + 1))) (𝓝 (xLeft + lamSeq (n + 1) • B)))) := rfl

@[simp, grind =]
lemma isImpulsiveSolution_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ} {t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ} :
    IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ x ↔
      (∀ n, ∀ t ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1)),
          HasDerivAt x (A *ᵥ x t) t) ∧
        Tendsto x (𝓝[>] t₀) (𝓝 (X₀ + lamSeq 0 • B)) ∧
        (∀ n, ∃ xLeft : Fin 3 → ℝ,
          Tendsto x (𝓝[<] (firingTime t₀ TSeq (n + 1))) (𝓝 xLeft) ∧
          Tendsto x (𝓝[>] (firingTime t₀ TSeq (n + 1))) (𝓝 (xLeft + lamSeq (n + 1) • B))) :=
  Iff.rfl

/-- For any positive inter-firing schedule $T_k > 0$, `Papers.«arxiv-2311.06087».impulsiveState` is
a classical
impulsive solution (`Papers.«arxiv-2311.06087».IsImpulsiveSolution`). -/
theorem isImpulsiveSolution_impulsiveState {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hT : ∀ k, 0 < TSeq k) :
    IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ (impulsiveState A B t₀ TSeq lamSeq X₀) := by
  refine ⟨fun _ _ ht ↦ hasDerivAt_impulsiveState hT ht, ?_, fun n ↦
    ⟨preJumpState A B TSeq lamSeq X₀ (n + 1), tendsto_impulsiveState_left hT n,
      tendsto_impulsiveState_right hT (n + 1)⟩⟩
  simpa using tendsto_impulsiveState_right (A := A) (B := B) (t₀ := t₀)
    (lamSeq := lamSeq) (X₀ := X₀) hT 0

private lemma eq_exp_sub_mulVec_of_hasDerivAt_Ioo {A : Matrix (Fin 3) (Fin 3) ℝ} {a b : ℝ}
    {x : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t) t)
    (hright : Tendsto x (𝓝[>] a) (𝓝 v)) :
    (∀ t ∈ Set.Ioo a b, x t = NormedSpace.exp ((t - a) • A) *ᵥ v) ∧
      Tendsto x (𝓝[<] b) (𝓝 (NormedSpace.exp ((b - a) • A) *ᵥ v)) := by
  let z : ℝ → Fin 3 → ℝ := fun s ↦ NormedSpace.exp ((a - s) • A) *ᵥ x s
  have hz_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt z 0 t := fun t ht ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    rw [Pi.zero_apply]
    have hxt := hasDerivAt_pi.mp (hderiv t ht)
    have hterm : ∀ j : Fin 3,
        HasDerivAt (fun s ↦ NormedSpace.exp ((a - s) • A) i j * x s j)
          (-((NormedSpace.exp ((a - t) • A) * A) i j) * x t j +
            NormedSpace.exp ((a - t) • A) i j * (A *ᵥ x t) j) t := fun j ↦ by
      have hsub := (hasDerivAt_const t a).sub (hasDerivAt_id t)
      have hexp := HasDerivAt.comp t (Matrix.hasDerivAt_exp_smul_const_apply A (a - t) i j) hsub
      exact (hexp.congr_deriv (by ring)).mul (hxt j)
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3, NormedSpace.exp ((a - s) • A) i j * x s j)
        (∑ j : Fin 3, (-((NormedSpace.exp ((a - t) • A) * A) i j) * x t j +
          NormedSpace.exp ((a - t) • A) i j * (A *ᵥ x t) j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ hterm j
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 3, -((NormedSpace.exp ((a - t) • A) * A) i j) * x t j =
        -(((NormedSpace.exp ((a - t) • A) * A) *ᵥ x t) i) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    have h2 : ∑ j : Fin 3, NormedSpace.exp ((a - t) • A) i j * (A *ᵥ x t) j =
        (NormedSpace.exp ((a - t) • A) *ᵥ (A *ᵥ x t)) i := rfl
    rw [h1, h2, Matrix.mulVec_mulVec, neg_add_cancel]
  have hz_const : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, z s = z t := fun s hs t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hz_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hz_deriv u hu).deriv) hs ht
  have hz_right : Tendsto z (𝓝[>] a) (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hterm_lim : ∀ j : Fin 3,
        Tendsto (fun s ↦ NormedSpace.exp ((a - s) • A) i j * x s j) (𝓝[>] a)
          (𝓝 (NormedSpace.exp ((a - a) • A) i j * v j)) := fun j ↦ by
      have hsub : Continuous (fun s ↦ a - s) := continuous_const.sub continuous_id
      have hexp_cont : Continuous (fun s ↦ NormedSpace.exp ((a - s) • A) i j) :=
        (continuous_iff_continuousAt.mpr fun u ↦
          (Matrix.hasDerivAt_exp_smul_const_apply A u i j).continuousAt).comp hsub
      exact (hexp_cont.tendsto a |>.mono_left nhdsWithin_le_nhds).mul
        (tendsto_pi_nhds.mp hright j)
    have hsum_lim := ((hterm_lim 0).add (hterm_lim 1)).add (hterm_lim 2)
    have hval : NormedSpace.exp ((a - a) • A) i 0 * v 0 +
        NormedSpace.exp ((a - a) • A) i 1 * v 1 +
        NormedSpace.exp ((a - a) • A) i 2 * v 2 = v i := by
      have h1 : (NormedSpace.exp ((a - a) • A) *ᵥ v) i = v i := by simp
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
    rw [hval] at hsum_lim
    simpa only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsum_lim
  have hpoint : ∀ t ∈ Set.Ioo a b, x t = NormedSpace.exp ((t - a) • A) *ᵥ v := fun t ht ↦ by
    have hz_eq_zt : Tendsto z (𝓝[>] a) (𝓝 (z t)) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [Ioo_mem_nhdsGT hab] with s hs; exact hz_const t ht s hs)
    have hzt : z t = v := tendsto_nhds_unique hz_eq_zt hz_right
    rw [← hzt]
    dsimp only [z]
    rw [Matrix.mulVec_mulVec]
    have hcomm : Commute ((t - a) • A) ((a - t) • A) :=
      ((Commute.refl A).smul_left (t - a)).smul_right (a - t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm,
      show (t - a) • A + (a - t) • A = 0 by rw [← add_smul]; simp,
      NormedSpace.exp_zero, Matrix.one_mulVec]
  refine ⟨hpoint, ?_⟩
  have hcont : Tendsto (fun s ↦ NormedSpace.exp ((s - a) • A) *ᵥ v) (𝓝[<] b)
      (𝓝 (NormedSpace.exp ((b - a) • A) *ᵥ v)) :=
    ((continuous_exp_sub_mulVec A a v).tendsto b).mono_left nhdsWithin_le_nhds
  exact hcont.congr' (by filter_upwards [Ioo_mem_nhdsLT hab] with s hs; exact (hpoint s hs).symm)

/-- Every classical impulsive solution has right-sided limit $X_n + \lambda_n B$ at $t_n$. -/
theorem IsImpulsiveSolution.tendsto_right_firingTime {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ x) (hT : ∀ k, 0 < TSeq k) :
    ∀ n : ℕ, Tendsto x (𝓝[>] (firingTime t₀ TSeq n))
      (𝓝 (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B))
  | 0 => by simpa using hx.2.1
  | n + 1 => by
    have ih := hx.tendsto_right_firingTime hT n
    have hlt : firingTime t₀ TSeq n < firingTime t₀ TSeq (n + 1) :=
      (strictMono_firingTime hT) (Nat.lt_succ_self n)
    have hleft_exp := (eq_exp_sub_mulVec_of_hasDerivAt_Ioo hlt (hx.1 n) ih).2
    have hpre : NormedSpace.exp ((firingTime t₀ TSeq (n + 1) - firingTime t₀ TSeq n) • A) *ᵥ
        (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B) =
        preJumpState A B TSeq lamSeq X₀ (n + 1) := by
      rw [firingTime_succ, add_sub_cancel_left, preJumpState_succ]
    rw [hpre] at hleft_exp
    obtain ⟨xLeft, hxL, hxR⟩ := hx.2.2 n
    rwa [tendsto_nhds_unique hxL hleft_exp] at hxR

/-- Every classical impulsive solution has left-sided limit $X_{n+1}$ at $t_{n+1}$. -/
theorem IsImpulsiveSolution.tendsto_left_preJumpState {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ x) (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    Tendsto x (𝓝[<] (firingTime t₀ TSeq (n + 1)))
      (𝓝 (preJumpState A B TSeq lamSeq X₀ (n + 1))) := by
  have hlt : firingTime t₀ TSeq n < firingTime t₀ TSeq (n + 1) :=
    (strictMono_firingTime hT) (Nat.lt_succ_self n)
  have hleft :=
    (eq_exp_sub_mulVec_of_hasDerivAt_Ioo hlt (hx.1 n) (hx.tendsto_right_firingTime hT n)).2
  have hpre : NormedSpace.exp ((firingTime t₀ TSeq (n + 1) - firingTime t₀ TSeq n) • A) *ᵥ
      (preJumpState A B TSeq lamSeq X₀ n + lamSeq n • B) =
      preJumpState A B TSeq lamSeq X₀ (n + 1) := by
    rw [firingTime_succ, add_sub_cancel_left, preJumpState_succ]
  rwa [hpre] at hleft

/-- Uniqueness of impulsive trajectories: any classical solution
`Papers.«arxiv-2311.06087».IsImpulsiveSolution`
coincides with `Papers.«arxiv-2311.06087».impulsiveState` on every open inter-firing interval $(t_n,
t_{n+1})$. -/
theorem IsImpulsiveSolution.eq_impulsiveState_of_mem_Ioo {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Fin 3 → ℝ} {t₀ t : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    {n : ℕ} (hx : IsImpulsiveSolution A B t₀ TSeq lamSeq X₀ x) (hT : ∀ k, 0 < TSeq k)
    (ht : t ∈ Set.Ioo (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))) :
    x t = impulsiveState A B t₀ TSeq lamSeq X₀ t := by
  have hlt : firingTime t₀ TSeq n < firingTime t₀ TSeq (n + 1) :=
    (strictMono_firingTime hT) (Nat.lt_succ_self n)
  rw [(eq_exp_sub_mulVec_of_hasDerivAt_Ioo hlt (hx.1 n) (hx.tendsto_right_firingTime hT n)).1 t ht,
    impulsiveState_eq_of_mem_Ico hT ⟨ht.1.le, ht.2⟩]

/-- Linear block output $\bar{y}(t) = C x(t)$ along `Papers.«arxiv-2311.06087».impulsiveState`. -/
noncomputable def impulsiveLinearOutput (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ t)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».impulsiveLinearOutput`. -/
theorem impulsiveLinearOutput_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (t₀ : ℝ)
    (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) :
    impulsiveLinearOutput A B C t₀ TSeq lamSeq X₀ t =
      dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ t) := rfl

/-- Nonlinear Wiener plant output $y(t) = \varphi(\bar{y}(t))$ along
`Papers.«arxiv-2311.06087».impulsiveState`. -/
noncomputable def impulsiveWienerOutput (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (t₀ : ℝ) (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  hillPD C₅₀ γ (impulsiveLinearOutput A B C t₀ TSeq lamSeq X₀ t)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».impulsiveWienerOutput`. -/
theorem impulsiveWienerOutput_def (C₅₀ γ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Fin 3 → ℝ) (t₀ : ℝ) (TSeq lamSeq : ℕ → ℝ) (X₀ : Fin 3 → ℝ) (t : ℝ) :
    impulsiveWienerOutput C₅₀ γ A B C t₀ TSeq lamSeq X₀ t =
      hillPD C₅₀ γ (impulsiveLinearOutput A B C t₀ TSeq lamSeq X₀ t) := rfl

/-- Whenever $C B = 0$, the linear output $\bar{y}(t_n)$ at every firing instant equals the
pre-jump output $C X_n$. -/
theorem impulsiveLinearOutput_firingTime_of_dotProduct_eq_zero
    {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ} {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ}
    {X₀ : Fin 3 → ℝ} (hCB : dotProduct C B = 0) (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    impulsiveLinearOutput A B C t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq n) =
      dotProduct C (preJumpState A B TSeq lamSeq X₀ n) := by
  rw [impulsiveLinearOutput_def, impulsiveState_firingTime hT n, dotProduct_add, dotProduct_smul,
    hCB, smul_zero, add_zero]

/-- For the three-compartment cascade `(cascadeMatrix, cascadeInput, cascadeOutput)`, the linear
output at every firing instant $t_n$ equals `C X_n = X_n 2`. -/
theorem impulsiveLinearOutput_cascade_firingTime {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hT : ∀ k, 0 < TSeq k) (n : ℕ) :
    impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq n) =
      dotProduct cascadeOutput
        (preJumpState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput TSeq lamSeq X₀ n) :=
  impulsiveLinearOutput_firingTime_of_dotProduct_eq_zero dotProduct_cascadeOutput_cascadeInput hT n

/-- Whenever $C B = 0$, $T_k > 0$, and $t_n \to +\infty$, the linear projection
$t \mapsto C x(t)$ of `Papers.«arxiv-2311.06087».impulsiveState` is continuous on the entire
half-line
$[t_0, \infty)$ across all impulse instants. -/
theorem continuousOn_dotProduct_impulsiveState {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hCB : dotProduct C B = 0)
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) :
    ContinuousOn (fun t ↦ dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ t)) (Set.Ici t₀) := by
  have hlin : Continuous (fun v : Fin 3 → ℝ ↦ dotProduct C v) :=
    continuous_const.dotProduct continuous_id
  intro t ht
  obtain ⟨n, htn⟩ := exists_mem_Ico_firingTime hTendsto ht
  rcases lt_or_eq_of_le htn.1 with hlt | hEq
  · exact ((hlin.continuousAt.comp
      (hasDerivAt_impulsiveState hT ⟨hlt, htn.2⟩).continuousAt)).continuousWithinAt
  · subst hEq
    have hval : dotProduct C
        (impulsiveState A B t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq n)) =
        dotProduct C (preJumpState A B TSeq lamSeq X₀ n) :=
      impulsiveLinearOutput_firingTime_of_dotProduct_eq_zero hCB hT n
    have hright : ContinuousWithinAt
        (fun s ↦ dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ s))
        (Set.Ioi (firingTime t₀ TSeq n)) (firingTime t₀ TSeq n) := by
      change Tendsto (fun s ↦ dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ s))
        (𝓝[>] (firingTime t₀ TSeq n))
        (𝓝 (dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq n))))
      rw [hval]
      have hlim := (hlin.tendsto _).comp
        (tendsto_impulsiveState_right (A := A) (B := B) (t₀ := t₀) (lamSeq := lamSeq) (X₀ := X₀)
          hT n)
      simpa [Function.comp_def, dotProduct_add, dotProduct_smul, hCB] using hlim
    cases n with
    | zero =>
      simpa only [firingTime_zero] using continuousWithinAt_Ioi_iff_Ici.mp hright
    | succ m =>
      refine (continuousAt_iff_continuous_left'_right'.mpr ⟨?_, hright⟩).continuousWithinAt
      change Tendsto (fun s ↦ dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ s))
        (𝓝[<] (firingTime t₀ TSeq (m + 1)))
        (𝓝 (dotProduct C (impulsiveState A B t₀ TSeq lamSeq X₀ (firingTime t₀ TSeq (m + 1)))))
      rw [hval]
      exact (hlin.tendsto _).comp (tendsto_impulsiveState_left hT m)

/-- Continuity on $[t_0, \infty)$ of `Papers.«arxiv-2311.06087».impulsiveLinearOutput` whenever $C B
= 0$,
$T_k > 0$, and $t_n \to +\infty$. -/
theorem continuousOn_impulsiveLinearOutput {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ}
    {t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hCB : dotProduct C B = 0)
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) :
    ContinuousOn (impulsiveLinearOutput A B C t₀ TSeq lamSeq X₀) (Set.Ici t₀) :=
  continuousOn_dotProduct_impulsiveState hCB hT hTendsto

/-- Continuity on $[t_0, \infty)$ of the third-compartment output
`Papers.«arxiv-2311.06087».impulsiveLinearOutput` for the cascaded PK realization. -/
theorem continuousOn_impulsiveLinearOutput_cascade {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) :
    ContinuousOn (impulsiveLinearOutput (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
      t₀ TSeq lamSeq X₀) (Set.Ici t₀) :=
  continuousOn_impulsiveLinearOutput dotProduct_cascadeOutput_cascadeInput hT hTendsto

/-- Continuity on $[t_0, \infty)$ of the second-compartment concentration `x(t) 1` for the
cascaded PK realization across all bolus impulses. -/
theorem continuousOn_impulsiveState_cascade_one {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (hT : ∀ k, 0 < TSeq k) (hTendsto : Tendsto (firingTime t₀ TSeq) atTop atTop) :
    ContinuousOn (fun t ↦
      impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 1)
      (Set.Ici t₀) := by
  have hCB : dotProduct (![0, 1, 0] : Fin 3 → ℝ) cascadeInput = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have heq : (fun t ↦
      impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t 1) =
      fun t ↦ dotProduct (![0, 1, 0] : Fin 3 → ℝ)
        (impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t) := by
    funext t; simp [dotProduct, Fin.sum_univ_three]
  rw [heq]
  exact continuousOn_dotProduct_impulsiveState hCB hT hTendsto

/-- Orthant invariance of `Papers.«arxiv-2311.06087».preJumpState` for any Metzler matrix $A$,
nonnegative input
vector $B$, nonnegative periods and doses, and nonnegative initial state $X_0$. -/
theorem preJumpState_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → ℝ}
    {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ} (hA : A.IsMetzler) (hB : ∀ i, 0 ≤ B i)
    (hT : ∀ n, 0 ≤ TSeq n) (hlam : ∀ n, 0 ≤ lamSeq n) (hX₀ : ∀ i, 0 ≤ X₀ i) :
    ∀ (n : ℕ) (i : Fin 3), 0 ≤ preJumpState A B TSeq lamSeq X₀ n i
  | 0, i => hX₀ i
  | n + 1, i => by
    rw [preJumpState_succ]
    refine (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg A).mp hA (TSeq n) (hT n) _ (fun j ↦ ?_) i
    exact add_nonneg (preJumpState_nonneg hA hB hT hlam hX₀ n j) (mul_nonneg (hlam n) (hB j))

/-- Compartment concentrations of the three-compartment cascaded PK model remain nonnegative along
`Papers.«arxiv-2311.06087».impulsiveState` for nonnegative gains, periods, doses, and initial state.
-/
theorem impulsiveState_nonneg {a₁ a₂ a₃ g₁ g₂ t₀ : ℝ} {TSeq lamSeq : ℕ → ℝ} {X₀ : Fin 3 → ℝ}
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hT : ∀ n, 0 ≤ TSeq n) (hlam : ∀ n, 0 ≤ lamSeq n)
    (hX₀ : ∀ i, 0 ≤ X₀ i) (t : ℝ) (i : Fin 3) :
    0 ≤ impulsiveState (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput t₀ TSeq lamSeq X₀ t i := by
  have hMetz := isMetzler_cascadeMatrix (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) hg₁ hg₂
  have hB : ∀ j : Fin 3, 0 ≤ cascadeInput j := fun j ↦ by fin_cases j <;> simp
  by_cases hex : ∃ n : ℕ, t ∈ Set.Ico (firingTime t₀ TSeq n) (firingTime t₀ TSeq (n + 1))
  · obtain ⟨n, htn⟩ := hex
    rw [impulsiveState_eq_of_mem_Ico_nonneg hT htn]
    refine (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg _).mp hMetz
      (t - firingTime t₀ TSeq n) (sub_nonneg.mpr htn.1) _ (fun j ↦ ?_) i
    exact add_nonneg (preJumpState_nonneg hMetz hB hT hlam hX₀ n j)
      (mul_nonneg (hlam n) (hB j))
  · rw [impulsiveState_def, dite_eq_right hex]
    exact hX₀ i

/-- Closed-loop pre-jump state sequence $X_n$ generated autonomously by pulse-modulated feedback
$X_{n+1} = e^{\Phi(C X_n) A} (X_n + F(C X_n) B)$. -/
noncomputable def closedLoopPreJump (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => X₀
  | n + 1 =>
    let X := closedLoopPreJump A B C Φ F X₀ n
    let yBar := dotProduct C X
    NormedSpace.exp (Φ yBar • A) *ᵥ (X + F yBar • B)

/-- Closed-loop inter-firing period sequence $T_n = \Phi(C X_n)$. -/
noncomputable def closedLoopTSeq (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  Φ (dotProduct C (closedLoopPreJump A B C Φ F X₀ n))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».closedLoopTSeq`. -/
theorem closedLoopTSeq_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopTSeq A B C Φ F X₀ n = Φ (dotProduct C (closedLoopPreJump A B C Φ F X₀ n)) := rfl

/-- Closed-loop impulse-weight (bolus-dose) sequence $\lambda_n = F(C X_n)$. -/
noncomputable def closedLoopLamSeq (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  F (dotProduct C (closedLoopPreJump A B C Φ F X₀ n))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».closedLoopLamSeq`. -/
theorem closedLoopLamSeq_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopLamSeq A B C Φ F X₀ n = F (dotProduct C (closedLoopPreJump A B C Φ F X₀ n)) := rfl

@[simp, grind =]
lemma closedLoopPreJump_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) :
    closedLoopPreJump A B C Φ F X₀ 0 = X₀ := rfl

@[simp, grind =]
lemma closedLoopPreJump_succ (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopPreJump A B C Φ F X₀ (n + 1) =
      NormedSpace.exp (closedLoopTSeq A B C Φ F X₀ n • A) *ᵥ
        (closedLoopPreJump A B C Φ F X₀ n + closedLoopLamSeq A B C Φ F X₀ n • B) := rfl

/-- Consistency between `Papers.«arxiv-2311.06087».closedLoopPreJump` and
`Papers.«arxiv-2311.06087».preJumpState` driven by
`Papers.«arxiv-2311.06087».closedLoopTSeq` and `Papers.«arxiv-2311.06087».closedLoopLamSeq`. -/
theorem closedLoopPreJump_eq_preJumpState (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ)
    (Φ F : ℝ → ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopPreJump A B C Φ F X₀ n =
      preJumpState A B (closedLoopTSeq A B C Φ F X₀) (closedLoopLamSeq A B C Φ F X₀) X₀ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [closedLoopPreJump_succ, preJumpState_succ, ih]

/-- Under `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, every closed-loop inter-dose interval
$T_n$ lies in
$[\Phi_1, \Phi_2]$. -/
theorem closedLoopTSeq_mem_Icc {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopTSeq A B C Φ F X₀ n ∈ Set.Icc Φ₁ Φ₂ := hMod.phi_mem_Icc _
/-- Under `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, every closed-loop inter-dose interval
$T_n$ is
strictly positive. -/
theorem closedLoopTSeq_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X₀ : Fin 3 → ℝ) (n : ℕ) :
    0 < closedLoopTSeq A B C Φ F X₀ n := hMod.phi_pos _
/-- Under `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, every closed-loop bolus dose
$\lambda_n$ lies in
$[F_1, F_2]$. -/
theorem closedLoopLamSeq_mem_Icc {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopLamSeq A B C Φ F X₀ n ∈ Set.Icc F₁ F₂ := hMod.amp_mem_Icc _
/-- Under `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, every closed-loop bolus dose
$\lambda_n$ is strictly
positive. -/
theorem closedLoopLamSeq_pos {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B C X₀ : Fin 3 → ℝ) (n : ℕ) :
    0 < closedLoopLamSeq A B C Φ F X₀ n := hMod.amp_pos _

/-- Under `Papers.«arxiv-2311.06087».IsAdmissibleModulation`, the closed-loop firing times $t_n$
diverge to
$+\infty$. -/
theorem tendsto_firingTime_closedLoopTSeq_atTop {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B C : Fin 3 → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ) :
    Tendsto (firingTime t₀ (closedLoopTSeq A B C Φ F X₀)) atTop atTop :=
  tendsto_firingTime_atTop_of_le hMod.phi_min_pos fun n ↦ (closedLoopTSeq_mem_Icc hMod A B C X₀ n).1

/-- Whenever $C B = 0$, the closed-loop inter-dose period $T_n = \Phi(C X_n)$ equals
$\Phi(\bar{y}(t_n))$ evaluated at the continuous-time output at firing time $t_n$. -/
theorem closedLoopTSeq_eq_phi_impulsiveLinearOutput {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ} (hCB : dotProduct C B = 0)
    (t₀ : ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopTSeq A B C Φ F X₀ n =
      Φ (impulsiveLinearOutput A B C t₀ (closedLoopTSeq A B C Φ F X₀)
        (closedLoopLamSeq A B C Φ F X₀) X₀
        (firingTime t₀ (closedLoopTSeq A B C Φ F X₀) n)) := by
  rw [impulsiveLinearOutput_firingTime_of_dotProduct_eq_zero hCB
    (closedLoopTSeq_pos hMod A B C X₀) n, ← closedLoopPreJump_eq_preJumpState, closedLoopTSeq_def]

/-- Whenever $C B = 0$, the closed-loop bolus dose $\lambda_n = F(C X_n)$ equals
$F(\bar{y}(t_n))$ evaluated at the continuous-time output at firing time $t_n$. -/
theorem closedLoopLamSeq_eq_amp_impulsiveLinearOutput {Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂ Φ F)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {B C : Fin 3 → ℝ} (hCB : dotProduct C B = 0)
    (t₀ : ℝ) (X₀ : Fin 3 → ℝ) (n : ℕ) :
    closedLoopLamSeq A B C Φ F X₀ n =
      F (impulsiveLinearOutput A B C t₀ (closedLoopTSeq A B C Φ F X₀)
        (closedLoopLamSeq A B C Φ F X₀) X₀
        (firingTime t₀ (closedLoopTSeq A B C Φ F X₀) n)) := by
  rw [impulsiveLinearOutput_firingTime_of_dotProduct_eq_zero hCB
    (closedLoopTSeq_pos hMod A B C X₀) n, ← closedLoopPreJump_eq_preJumpState, closedLoopLamSeq_def]

end ImpulsiveFeedback

end Papers.arxiv_2311_06087

end
