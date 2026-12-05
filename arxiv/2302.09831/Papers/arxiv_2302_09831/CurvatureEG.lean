module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2302_09831.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Lipschitz Constant Backtracking and CurvatureEG+

Formalization of the Lipschitz-constant backtracking line search (Algorithm 2), its finite
termination and asymptotic acceptance theory (Lemma 4.1), the `CurvatureEG+` algorithm, and its
convergence theory (Corollary B.1) for structured inclusions $0 \in A(z) + F(z)$ under the weak
Minty variational inequality (W-MVI) from Pethick–Latafat–Patrinos–Fercoq–Cevher
(`arXiv:2302.09831`).

## Main declarations

- **Lipschitz backtracking**:
  `backtrackCond`, `exists_backtrack_step`, `backtrackCount`, `backtrackCount_spec`,
  `backtrackCount_min`, `backtrackCount_eq_zero_iff`, `backtrackGamma`, `backtrackZBar`,
  `lem_LS_lb`.
- **Asymptotic acceptance**:
  `lem_LS_acc`, `lem_LS_acc_contDiff`, `lem_LS_acc_const`, `lem_LS_acc_sub_nu`.
- **CurvatureEG+ and Corollary B.1**:
  `curvatureEGGammaInit`, `curvatureEGDir`, `curvatureEGAlpha`, `curvatureEGStep`,
  `curvatureEGSeq`, `curvatureEGGamma`, `curvatureEGZBar`,
  `backtrackGamma_add_two_mul_pos_of_lt`, `curvatureEGStep_norm_sub_sq_le`,
  `curvatureEG_isFejerMonotone`, `curvatureEG_summable_norm_sub_sq`,
  `cor_curvatureEG_general`, `cor_curvatureEG`, `cor_curvatureEG_asymptotic_acceptance`,
  `cor_curvatureEG_nonmonotoneRotationOp`.
- **Boundary counterexamples**:
  `arctanExampleOp`, `curvatureEG_arctan_backtracks_always`,
  `lem_LS_acc_strict_lt_counterexample`.

## Source correspondence

- `TeX/Alg/LSBT.tex`: `backtrackCond`, `backtrackCount`,
  `backtrackGamma`, `backtrackZBar`.
- `TeX/Text/BackCurv.tex` and
  `TeX/ICLRText/Supp/Proofs/LSProof.tex`: `exists_backtrack_step`, `lem_LS_lb`, `lem_LS_acc`,
  `lem_LS_acc_contDiff`, `lem_LS_acc_const`, `lem_LS_acc_sub_nu`.
- `TeX/ICLRText/Sections/Curvature.tex` and
  `TeX/Text/BackCurvCor.tex`: `curvatureEGGammaInit`,
  `curvatureEGStep`, `curvatureEGSeq`, `backtrackGamma_add_two_mul_pos_of_lt`,
  `cor_curvatureEG_general`, `cor_curvatureEG`, `cor_curvatureEG_asymptotic_acceptance`.

## Formalization Notes

1. `TeX/Text/BackCurv.tex` (`\label{lem:LS:acc}`, line 9) and `TeX/ICLRText/Supp/Proofs/LSProof.tex`
   (lines 20–30): assuming only $\gamma^{\mathrm{init}}_k \in (0, \nu \|J F(z^k)\|^{-1})$
   allows $\gamma^{\mathrm{init}}_k$ to approach $\nu \|J F(z^\star)\|^{-1}$ as $z^k \to z^\star$,
   where $\gamma^{\mathrm{init}}_k \|F(\bar z^k) - F(z^k)\| / \|\bar z^k - z^k\|$ can approach
   $\nu$ from above and trigger backtracking at every step
   (`lem_LS_acc_strict_lt_counterexample`). Requiring a uniform margin
   $M \|J F(z^\star)\| < \nu$ (e.g. $\gamma^{\mathrm{init}}_k = \nu' \|J F(z^k)\|^{-1}$ with
   $0 < \nu' < \nu$) repairs asymptotic acceptance (`lem_LS_acc`, `lem_LS_acc_sub_nu`).
2. `TeX/Text/BackCurvCor.tex` (`\label{cor:curvatureEG}`, lines 15–16): with the choice
   $\gamma^{\mathrm{init}}_k = \nu \|J F(z^k)\|^{-1}$ from `\label{eq:CurvatureEG}`, backtracking
   can occur at every iteration even when $z^k, \bar z^k \to z^\star \in \mathrm{zer}\,T$
   (`curvatureEG_arctan_backtracks_always`); asymptotic zero-backtrack acceptance again requires a
   strictly sub-$\nu$ margin (`cor_curvatureEG_asymptotic_acceptance`).
3. `TeX/Text/BackCurvCor.tex` (proof, line 25): the descent factor $(1 - \nu)$ should be
   $(1 - \nu)^2$ when substituting $\|H \bar z^k - H z^k\| \ge (1 - \nu) \|\bar z^k - z^k\|$ into
   the $\varepsilon_k / \gamma_k^2 \|H \bar z^k - H z^k\|^2$ descent term; moreover, using the
   $(1 + \nu)^{-1}$-cocoercivity inequality `inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le`
   yields the uniform lower bound $\alpha_k \ge (1 - \nu) / (2(1 + \nu))$ without requiring
   upper boundedness of $(\gamma_k)$ (`curvatureEGStep_norm_sub_sq_le`, `cor_curvatureEG`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

open MonotoneOperator

/-! ### Algorithm 2: Lipschitz Constant Backtracking -/

section Backtracking

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Backtracking termination failure condition:
$\nu \|G_\gamma(z) - z\| < \gamma \|F(G_\gamma(z)) - F(z)\|$. -/
def backtrackCond (A : H → Set H) (F : H → H) (ν γ : ℝ) (z : H) : Prop :=
  ν * ‖fbOp A F γ z - z‖ < γ * ‖F (fbOp A F γ z) - F z‖
theorem backtrackCond_def (A : H → Set H) (F : H → H) (ν γ : ℝ) (z : H) :
    backtrackCond A F ν γ z = (ν * ‖fbOp A F γ z - z‖ < γ * ‖F (fbOp A F γ z) - F z‖) := rfl
@[simp, grind =]
theorem backtrackCond_iff {A : H → Set H} {F : H → H} {ν γ : ℝ} {z : H} :
    backtrackCond A F ν γ z ↔ ν * ‖fbOp A F γ z - z‖ < γ * ‖F (fbOp A F γ z) - F z‖ := Iff.rfl
/-- Negated characterization of `backtrackCond`. -/
theorem not_backtrackCond_iff {A : H → Set H} {F : H → H} {ν γ : ℝ} {z : H} :
    ¬ backtrackCond A F ν γ z ↔ γ * ‖F (fbOp A F γ z) - F z‖ ≤ ν * ‖fbOp A F γ z - z‖ := not_lt

/-- Finite termination witness for Algorithm 2: when $F$ is $L$-Lipschitz, $\tau \in (0, 1)$,
$\nu > 0$, and $\gamma_{\mathrm{init}} > 0$, some iterate $\tau^j \gamma_{\mathrm{init}}$
satisfies the backtracking acceptance condition. -/
theorem exists_backtrack_step (A : H → Set H) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {τ ν γInit : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : 0 < ν) (hγ : 0 < γInit) (z : H) :
    ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z := by
  by_cases hL : (L : ℝ) = 0
  · refine ⟨0, not_backtrackCond_iff.mpr ?_⟩
    have hle : ‖F (fbOp A F (τ ^ 0 * γInit) z) - F z‖ ≤
        (L : ℝ) * ‖fbOp A F (τ ^ 0 * γInit) z - z‖ := by
      simpa only [dist_eq_norm] using hF.dist_le_mul (fbOp A F (τ ^ 0 * γInit) z) z
    rw [hL, zero_mul] at hle
    rw [le_antisymm hle (norm_nonneg _), mul_zero]
    exact mul_nonneg hν.le (norm_nonneg _)
  · have hpow : Tendsto (fun j : ℕ ↦ τ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hτ.1.le hτ.2
    have hprod : Tendsto (fun j : ℕ ↦ τ ^ j * (γInit * L)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const (γInit * L)
    obtain ⟨j, hj⟩ := ((tendsto_order.mp hprod).2 ν hν).exists
    refine ⟨j, not_backtrackCond_iff.mpr ?_⟩
    have hpow_nn : 0 ≤ τ ^ j * γInit := mul_nonneg (pow_nonneg hτ.1.le j) hγ.le
    have hF_le : ‖F (fbOp A F (τ ^ j * γInit) z) - F z‖ ≤
        (L : ℝ) * ‖fbOp A F (τ ^ j * γInit) z - z‖ := by
      simpa only [dist_eq_norm] using hF.dist_le_mul (fbOp A F (τ ^ j * γInit) z) z
    calc (τ ^ j * γInit) * ‖F (fbOp A F (τ ^ j * γInit) z) - F z‖
        ≤ (τ ^ j * γInit) * ((L : ℝ) * ‖fbOp A F (τ ^ j * γInit) z - z‖) :=
          mul_le_mul_of_nonneg_left hF_le hpow_nn
      _ = (τ ^ j * (γInit * L)) * ‖fbOp A F (τ ^ j * γInit) z - z‖ := by ring
      _ ≤ ν * ‖fbOp A F (τ ^ j * γInit) z - z‖ :=
          mul_le_mul_of_nonneg_right hj.le (norm_nonneg _)

/-- Number of backtracking reductions taken by Algorithm 2, returning
`0` if no iterate $\tau^j \gamma_{\mathrm{init}}$ terminates the loop. -/
noncomputable def backtrackCount (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z then Nat.find h else 0
theorem backtrackCount_def (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) :
    backtrackCount A F τ ν γInit z = by
      classical
      exact if h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z then Nat.find h else 0 := rfl

/-- Acceptance property at `backtrackCount` whenever a terminating index exists. -/
theorem backtrackCount_spec {A : H → Set H} {F : H → H} {τ ν γInit : ℝ} {z : H}
    (h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z) :
    ¬ backtrackCond A F ν (τ ^ backtrackCount A F τ ν γInit z * γInit) z := by
  classical
  have heq : backtrackCount A F τ ν γInit z = Nat.find h := by
    simp only [backtrackCount_def, h, ↓reduceDIte]
  rw [heq]; exact Nat.find_spec h

/-- Every strictly smaller step count `m < backtrackCount` violates the acceptance condition. -/
theorem backtrackCount_min {A : H → Set H} {F : H → H} {τ ν γInit : ℝ} {z : H}
    {m : ℕ} (hm : m < backtrackCount A F τ ν γInit z) :
    backtrackCond A F ν (τ ^ m * γInit) z := by
  classical
  by_cases h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z
  · exact not_not.mp (Nat.find_min h (by simpa only [backtrackCount_def, h, ↓reduceDIte] using hm))
  · simp only [backtrackCount_def, h, ↓reduceDIte] at hm; exact False.elim (Nat.not_lt_zero m hm)

/-- If the initial guess satisfies `¬ backtrackCond`, `backtrackCount` equals `0`. -/
theorem backtrackCount_eq_zero_of_not_backtrackCond {A : H → Set H} {F : H → H}
    {τ ν γInit : ℝ} {z : H} (h0 : ¬ backtrackCond A F ν γInit z) :
    backtrackCount A F τ ν γInit z = 0 := by
  classical
  have hex : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z :=
    ⟨0, by simpa only [pow_zero, one_mul] using h0⟩
  simp only [backtrackCount_def, hex, ↓reduceDIte, Nat.find_eq_zero, pow_zero, one_mul]
  exact h0

/-- Whenever a terminating index exists, `backtrackCount = 0` iff `¬ backtrackCond` at `γInit`. -/
theorem backtrackCount_eq_zero_iff {A : H → Set H} {F : H → H} {τ ν γInit : ℝ} {z : H}
    (h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z) :
    backtrackCount A F τ ν γInit z = 0 ↔ ¬ backtrackCond A F ν γInit z := by
  classical
  simp only [backtrackCount_def, h, ↓reduceDIte, Nat.find_eq_zero, pow_zero, one_mul]

/-- Stepsize $\gamma_k = \tau^{j_k} \gamma_{\mathrm{init}}$ returned by Algorithm 2. -/
noncomputable def backtrackGamma (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) : ℝ :=
  τ ^ backtrackCount A F τ ν γInit z * γInit
theorem backtrackGamma_def (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) :
    backtrackGamma A F τ ν γInit z = τ ^ backtrackCount A F τ ν γInit z * γInit := rfl
/-- Positivity of `backtrackGamma` whenever `0 < τ` and `0 < γInit`. -/
theorem backtrackGamma_pos {A : H → Set H} {F : H → H} {τ ν γInit : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γInit) (z : H) : 0 < backtrackGamma A F τ ν γInit z :=
  mul_pos (pow_pos hτ _) hγ
/-- Upper bound `backtrackGamma ≤ γInit` whenever `0 ≤ τ ≤ 1` and `0 ≤ γInit`. -/
theorem backtrackGamma_le {A : H → Set H} {F : H → H} {τ ν γInit : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hγ : 0 ≤ γInit) (z : H) :
    backtrackGamma A F τ ν γInit z ≤ γInit := by
  rw [backtrackGamma_def]; exact mul_le_of_le_one_left hγ (pow_le_one₀ hτ₀ hτ₁)
/-- When the initial guess is accepted immediately, `backtrackGamma` equals `γInit`. -/
theorem backtrackGamma_eq_init_of_not_backtrackCond {A : H → Set H} {F : H → H}
    {τ ν γInit : ℝ} {z : H} (h0 : ¬ backtrackCond A F ν γInit z) :
    backtrackGamma A F τ ν γInit z = γInit := by
  rw [backtrackGamma_def, backtrackCount_eq_zero_of_not_backtrackCond h0, pow_zero, one_mul]

/-- Characterization of when `backtrackGamma` equals `γInit`. -/
theorem backtrackGamma_eq_init_iff {A : H → Set H} {F : H → H} {τ ν γInit : ℝ} {z : H}
    (h : ∃ j : ℕ, ¬ backtrackCond A F ν (τ ^ j * γInit) z)
    (hτ : τ ∈ Set.Ioo 0 1) (hγ : 0 < γInit) :
    backtrackGamma A F τ ν γInit z = γInit ↔ ¬ backtrackCond A F ν γInit z := by
  rw [backtrackGamma_def, ← backtrackCount_eq_zero_iff (τ := τ) h]
  refine ⟨fun heq ↦ ?_, fun hc ↦ by rw [hc, pow_zero, one_mul]⟩
  cases hcnt : backtrackCount A F τ ν γInit z with
  | zero => rfl
  | succ m =>
    exfalso
    have hlt : τ ^ (m + 1) < 1 := pow_lt_one₀ hτ.1.le hτ.2 (Nat.succ_ne_zero m)
    rw [hcnt] at heq
    nlinarith

/-- Forward-backward point $\bar z = G_\gamma(z)$ returned by Algorithm 2. -/
noncomputable def backtrackZBar (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) : H :=
  fbOp A F (backtrackGamma A F τ ν γInit z) z
theorem backtrackZBar_def (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) :
    backtrackZBar A F τ ν γInit z = fbOp A F (backtrackGamma A F τ ν γInit z) z := rfl

/-- **Lemma 4.1, Part 1**: for $L$-Lipschitz $F$, $\tau \in (0, 1)$,
$\nu > 0$, and $\gamma_{\mathrm{init}} > 0$, Algorithm 2 terminates at a positive stepsize
$\gamma \in [\min\{\gamma_{\mathrm{init}}, \nu \tau / L\}, \gamma_{\mathrm{init}}]$ satisfying
$\gamma \|F(\bar z) - F(z)\| \le \nu \|\bar z - z\|$. -/
theorem lem_LS_lb (A : H → Set H) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {τ ν γInit : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : 0 < ν) (hγ : 0 < γInit) (z : H) :
    0 < backtrackGamma A F τ ν γInit z ∧
      backtrackGamma A F τ ν γInit z ≤ γInit ∧
      ¬ backtrackCond A F ν (backtrackGamma A F τ ν γInit z) z ∧
      min γInit (ν * τ / (L : ℝ)) ≤ backtrackGamma A F τ ν γInit z := by
  have hex := exists_backtrack_step A hF hτ hν hγ z
  refine ⟨backtrackGamma_pos hτ.1 hγ z, backtrackGamma_le hτ.1.le hτ.2.le hγ.le z,
    by rw [backtrackGamma_def]; exact backtrackCount_spec hex, ?_⟩
  cases hcnt : backtrackCount A F τ ν γInit z with
  | zero => rw [backtrackGamma_def, hcnt, pow_zero, one_mul]; exact min_le_left _ _
  | succ m =>
    have hprev := backtrackCond_iff.mp
      (backtrackCount_min (by rw [hcnt]; exact Nat.lt_succ_self m))
    set γPrev : ℝ := τ ^ m * γInit
    have hγPrev_pos : 0 < γPrev := mul_pos (pow_pos hτ.1 m) hγ
    have hF_le : ‖F (fbOp A F γPrev z) - F z‖ ≤ (L : ℝ) * ‖fbOp A F γPrev z - z‖ := by
      simpa only [dist_eq_norm] using hF.dist_le_mul (fbOp A F γPrev z) z
    have hmul_lt : ν * ‖fbOp A F γPrev z - z‖ < (γPrev * L) * ‖fbOp A F γPrev z - z‖ := by
      calc ν * ‖fbOp A F γPrev z - z‖
          < γPrev * ‖F (fbOp A F γPrev z) - F z‖ := hprev
        _ ≤ γPrev * ((L : ℝ) * ‖fbOp A F γPrev z - z‖) :=
          mul_le_mul_of_nonneg_left hF_le hγPrev_pos.le
        _ = (γPrev * L) * ‖fbOp A F γPrev z - z‖ := by ring
    have hν_lt : ν < γPrev * (L : ℝ) := lt_of_mul_lt_mul_right hmul_lt (norm_nonneg _)
    have hL_pos : 0 < (L : ℝ) := by
      by_contra hnot
      have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.mp hnot) L.coe_nonneg
      rw [hL0, mul_zero] at hν_lt; linarith
    have hdiv_lt : ν * τ / (L : ℝ) < backtrackGamma A F τ ν γInit z := by
      rw [div_lt_iff₀ hL_pos, backtrackGamma_def, hcnt, pow_succ', mul_comm ν τ]
      rw [show τ * τ ^ m * γInit * (L : ℝ) = τ * (γPrev * (L : ℝ)) by dsimp only [γPrev]; ring]
      exact mul_lt_mul_of_pos_left hν_lt hτ.1
    exact min_le_of_right_le hdiv_lt.le

/-- When $F$ is $0$-Lipschitz (constant), Algorithm 2 terminates immediately at `γInit`. -/
theorem backtrackGamma_eq_init_of_lipschitzWith_zero (A : H → Set H) {F : H → H}
    (hF : LipschitzWith 0 F) {τ ν γInit : ℝ} (hν : 0 ≤ ν) (z : H) :
    backtrackGamma A F τ ν γInit z = γInit := by
  refine backtrackGamma_eq_init_of_not_backtrackCond (not_backtrackCond_iff.mpr ?_)
  have hle : ‖F (fbOp A F γInit z) - F z‖ ≤ (0 : ℝ) * ‖fbOp A F γInit z - z‖ := by
    simpa only [NNReal.coe_zero, dist_eq_norm] using hF.dist_le_mul (fbOp A F γInit z) z
  rw [zero_mul] at hle
  rw [le_antisymm hle (norm_nonneg _), mul_zero]
  exact mul_nonneg hν (norm_nonneg _)

end Backtracking

/-! ### Lemma 4.1(2): Asymptotic Acceptance -/

section AsymptoticAcceptance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 4.1, Part 2 (`\label{lem:LS:acc}`, sharp form)**: if $A$ is maximally monotone, $F$ is
$L$-Lipschitz and strictly differentiable at $z^\star \in \mathrm{zer}(A + F)$, $z_k \to z^\star$,
and the eventually positive initial stepsizes $\gamma^{\mathrm{init}}_k$ are eventually bounded by
some $M$ with $M \|J F(z^\star)\| < \nu$, then backtracking is eventually never invoked. -/
theorem lem_LS_acc {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {z : ℕ → H} {zStar : H} (hz : Tendsto z atTop (𝓝 zStar))
    (hzStar : zStar ∈ zeroSet (structuredOp A F))
    (hF_diff : HasStrictFDerivAt F (fderiv ℝ F zStar) zStar)
    {τ ν : ℝ} {γInit : ℕ → ℝ} (hγ_pos : ∀ᶠ k in atTop, 0 < γInit k)
    (hγ_ub : ∃ M : ℝ, M * ‖fderiv ℝ F zStar‖ < ν ∧ ∀ᶠ k in atTop, γInit k ≤ M) :
    ∀ᶠ k in atTop,
      backtrackCount A F τ ν (γInit k) (z k) = 0 ∧
        backtrackGamma A F τ ν (γInit k) (z k) = γInit k := by
  obtain ⟨M, hM_lt, hM_ev⟩ := hγ_ub
  have hM_pos : 0 < M := by
    obtain ⟨k, hk_pos, hk_le⟩ := (hγ_pos.and hM_ev).exists; exact lt_of_lt_of_le hk_pos hk_le
  set Kval : ℝ := ‖fderiv ℝ F zStar‖ + (ν - M * ‖fderiv ℝ F zStar‖) / (2 * M)
  have hdiff_pos : 0 < ν - M * ‖fderiv ℝ F zStar‖ := sub_pos.mpr hM_lt
  set K : ℝ≥0 := ⟨Kval, by positivity⟩
  have hK_gt : ‖fderiv ℝ F zStar‖₊ < K := by
    rw [← NNReal.coe_lt_coe]; change ‖fderiv ℝ F zStar‖ < Kval
    dsimp only [Kval]; linarith [show 0 < (ν - M * ‖fderiv ℝ F zStar‖) / (2 * M) by positivity]
  have hMK_le : M * (K : ℝ) ≤ ν := by
    change M * Kval ≤ ν; dsimp only [Kval]
    have hrew : M * (‖fderiv ℝ F zStar‖ + (ν - M * ‖fderiv ℝ F zStar‖) / (2 * M)) =
        (M * ‖fderiv ℝ F zStar‖ + ν) / 2 := by field_simp [hM_pos.ne']; ring
    linarith [hrew]
  obtain ⟨t, ht_nhds, ht_lip⟩ := hF_diff.exists_lipschitzOnWith_of_nnNorm_lt K hK_gt
  have hzBar_lim : Tendsto (fun k ↦ fbOp A F (γInit k) (z k)) atTop (𝓝 zStar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun k ↦ (1 + M * (L : ℝ)) * ‖z k - zStar‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hγ_pos, hM_ev] with k hk_pos hk_le
      have hfb := norm_fbOp_sub_le hA hF hk_pos hzStar (z := z k)
      have hfac : 1 + γInit k * (L : ℝ) ≤ 1 + M * (L : ℝ) := by gcongr
      exact hfb.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
    · have hnorm0 : Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hz
      simpa only [mul_zero] using hnorm0.const_mul (1 + M * (L : ℝ))
  filter_upwards [hγ_pos, hM_ev, hz.eventually ht_nhds, hzBar_lim.eventually ht_nhds]
    with k hk_pos hk_le hzk hzbark
  have hlip_k : ‖F (fbOp A F (γInit k) (z k)) - F (z k)‖ ≤
      (K : ℝ) * ‖fbOp A F (γInit k) (z k) - z k‖ := by
    simpa only [dist_eq_norm] using
      ht_lip.dist_le_mul (fbOp A F (γInit k) (z k)) hzbark (z k) hzk
  have hnot : ¬ backtrackCond A F ν (γInit k) (z k) := not_backtrackCond_iff.mpr <| by
    calc γInit k * ‖F (fbOp A F (γInit k) (z k)) - F (z k)‖
        ≤ γInit k * ((K : ℝ) * ‖fbOp A F (γInit k) (z k) - z k‖) :=
          mul_le_mul_of_nonneg_left hlip_k hk_pos.le
      _ = (γInit k * (K : ℝ)) * ‖fbOp A F (γInit k) (z k) - z k‖ := by ring
      _ ≤ (M * (K : ℝ)) * ‖fbOp A F (γInit k) (z k) - z k‖ := by gcongr
      _ ≤ ν * ‖fbOp A F (γInit k) (z k) - z k‖ :=
          mul_le_mul_of_nonneg_right hMK_le (norm_nonneg _)
  exact ⟨backtrackCount_eq_zero_of_not_backtrackCond hnot,
    backtrackGamma_eq_init_of_not_backtrackCond hnot⟩

/-- `ContDiffAt ℝ 1` form of `lem_LS_acc`. -/
theorem lem_LS_acc_contDiff {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {z : ℕ → H} {zStar : H} (hz : Tendsto z atTop (𝓝 zStar))
    (hzStar : zStar ∈ zeroSet (structuredOp A F)) (hF_c1 : ContDiffAt ℝ 1 F zStar)
    {τ ν : ℝ} {γInit : ℕ → ℝ} (hγ_pos : ∀ᶠ k in atTop, 0 < γInit k)
    (hγ_ub : ∃ M : ℝ, M * ‖fderiv ℝ F zStar‖ < ν ∧ ∀ᶠ k in atTop, γInit k ≤ M) :
    ∀ᶠ k in atTop,
      backtrackCount A F τ ν (γInit k) (z k) = 0 ∧
        backtrackGamma A F τ ν (γInit k) (z k) = γInit k :=
  lem_LS_acc hA hF hz hzStar (hF_c1.hasStrictFDerivAt_fderiv one_ne_zero) hγ_pos hγ_ub

/-- Constant-stepsize corollary of `lem_LS_acc` when `0 < γInit` and `γInit * ‖J F(z^\star)‖ < ν`.
-/
theorem lem_LS_acc_const {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {z : ℕ → H} {zStar : H} (hz : Tendsto z atTop (𝓝 zStar))
    (hzStar : zStar ∈ zeroSet (structuredOp A F)) (hF_c1 : ContDiffAt ℝ 1 F zStar)
    {τ ν γInit : ℝ} (hγ_pos : 0 < γInit) (hγ_lt : γInit * ‖fderiv ℝ F zStar‖ < ν) :
    ∀ᶠ k in atTop,
      backtrackCount A F τ ν γInit (z k) = 0 ∧ backtrackGamma A F τ ν γInit (z k) = γInit :=
  lem_LS_acc_contDiff hA hF hz hzStar hF_c1 (Eventually.of_forall fun _ ↦ hγ_pos)
    ⟨γInit, hγ_lt, Eventually.of_forall fun _ ↦ le_rfl⟩

end AsymptoticAcceptance

/-! ### CurvatureEG+ and Corollary B.1 -/

section CurvatureEGDefs

/-- Curvature-based initial stepsize $\gamma^{\mathrm{init}}(z) = \nu \|J F(z)\|^{-1}$
(`\label{eq:CurvatureEG}`, totalized to `0` if $J F(z) = 0$). -/
noncomputable def curvatureEGGammaInit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → H) (ν : ℝ) (z : H) : ℝ := ν * ‖fderiv ℝ F z‖⁻¹
theorem curvatureEGGammaInit_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → H) (ν : ℝ) (z : H) : curvatureEGGammaInit F ν z = ν * ‖fderiv ℝ F z‖⁻¹ := rfl
/-- `curvatureEGGammaInit F ν z` is positive iff `fderiv ℝ F z ≠ 0` (when `0 < ν`). -/
theorem curvatureEGGammaInit_pos_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → H} {ν : ℝ} (hν : 0 < ν) {z : H} :
    0 < curvatureEGGammaInit F ν z ↔ fderiv ℝ F z ≠ 0 := by
  rw [curvatureEGGammaInit_def, mul_pos_iff_of_pos_left hν, inv_pos, norm_pos_iff]

/-- Whenever $F$ is $L$-Lipschitz and $J F(z) \neq 0$, we have $0 < L$ and
$\nu / L \le \gamma^{\mathrm{init}}(z)$. -/
theorem curvatureEGGammaInit_ge_of_lipschitzWith {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {ν : ℝ} (hν : 0 ≤ ν)
    {z : H} (hdf : fderiv ℝ F z ≠ 0) :
    0 < (L : ℝ) ∧ ν / (L : ℝ) ≤ curvatureEGGammaInit F ν z := by
  have hnorm_pos : 0 < ‖fderiv ℝ F z‖ := norm_pos_iff.mpr hdf
  have hnorm_le : ‖fderiv ℝ F z‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hF
  refine ⟨lt_of_lt_of_le hnorm_pos hnorm_le, ?_⟩
  rw [curvatureEGGammaInit_def, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hnorm_pos hnorm_le) hν

/-- Lower bound $\gamma + 2\rho > 0$ for `CurvatureEG+` when $\rho > -\nu \tau / (2 L)$ and
$J F(z) \neq 0$. -/
theorem backtrackGamma_add_two_mul_pos_of_lt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H → Set H) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < L) {τ ν ρ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1) {z : H} (hdf : fderiv ℝ F z ≠ 0)
    (hρ : -(ν * τ / (2 * (L : ℝ))) < ρ) :
    0 < backtrackGamma A F τ ν (curvatureEGGammaInit F ν z) z + 2 * ρ := by
  have hγ_ge := (curvatureEGGammaInit_ge_of_lipschitzWith hF hν.1.le hdf).2
  have hlb := (lem_LS_lb A hF hτ hν.1 ((curvatureEGGammaInit_pos_iff hν.1).mpr hdf) z).2.2.2
  have hmul : ν * τ ≤ ν := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ.2.le hν.1.le
  have hτL : ν * τ / (L : ℝ) ≤ ν / (L : ℝ) := div_le_div_of_nonneg_right hmul L.coe_nonneg
  have hmin : ν * τ / (L : ℝ) ≤ backtrackGamma A F τ ν (curvatureEGGammaInit F ν z) z :=
    (le_min (hτL.trans hγ_ge) le_rfl).trans hlb
  have hL_pos : 0 < (L : ℝ) := hL
  have hneg : -(ν * τ / (L : ℝ)) < 2 * ρ := by
    have hmul' : -(ν * τ / (2 * (L : ℝ))) * 2 < ρ * 2 := by linarith
    rw [show -(ν * τ / (2 * (L : ℝ))) * 2 = -(ν * τ / (L : ℝ)) by field_simp [hL_pos.ne']] at hmul'
    linarith
  linarith

/-- Repaired sub-$\nu$ curvature acceptance: for $C^1$ $L$-Lipschitz $F$,
$z_k \to z^\star \in \mathrm{zer}(A + F)$ with $J F(z^\star) \neq 0$, and
$\gamma^{\mathrm{init}}_k = \nu' \|J F(z_k)\|^{-1}$ with $0 < \nu' < \nu$, backtracking is
eventually never invoked. -/
theorem lem_LS_acc_sub_nu {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {z : ℕ → H} {zStar : H} (hz : Tendsto z atTop (𝓝 zStar))
    (hzStar : zStar ∈ zeroSet (structuredOp A F)) (hF_c1 : ContDiffAt ℝ 1 F zStar)
    (hdf : fderiv ℝ F zStar ≠ 0) {τ ν ν' : ℝ} (hν'₀ : 0 < ν') (hν' : ν' < ν) :
    ∀ᶠ k in atTop,
      backtrackCount A F τ ν (curvatureEGGammaInit F ν' (z k)) (z k) = 0 ∧
        backtrackGamma A F τ ν (curvatureEGGammaInit F ν' (z k)) (z k) =
          curvatureEGGammaInit F ν' (z k) := by
  have hlim_df : Tendsto (fun k ↦ ‖fderiv ℝ F (z k)‖) atTop (𝓝 ‖fderiv ℝ F zStar‖) :=
    ((hF_c1.continuousAt_fderiv one_ne_zero).norm.tendsto).comp hz
  have hnorm_pos : 0 < ‖fderiv ℝ F zStar‖ := norm_pos_iff.mpr hdf
  have hγ_pos : ∀ᶠ k in atTop, 0 < curvatureEGGammaInit F ν' (z k) :=
    ((tendsto_order.mp hlim_df).1 0 hnorm_pos).mono fun _ hk ↦
      (curvatureEGGammaInit_pos_iff hν'₀).mpr (norm_pos_iff.mp hk)
  have hlim_γ : Tendsto (fun k ↦ curvatureEGGammaInit F ν' (z k)) atTop
      (𝓝 (ν' * ‖fderiv ℝ F zStar‖⁻¹)) := by
    simpa only [curvatureEGGammaInit_def] using
      tendsto_const_nhds.mul (hlim_df.inv₀ hnorm_pos.ne')
  set νMid : ℝ := (ν' + ν) / 2
  set M : ℝ := νMid * ‖fderiv ℝ F zStar‖⁻¹
  have hM_lt : M * ‖fderiv ℝ F zStar‖ < ν := by
    rw [show M * ‖fderiv ℝ F zStar‖ = νMid by dsimp only [M]; field_simp [hnorm_pos.ne']]
    dsimp only [νMid]; linarith
  have hlt : ν' * ‖fderiv ℝ F zStar‖⁻¹ < M := by
    dsimp only [M, νMid]; exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hnorm_pos)
  have hγ_le : ∀ᶠ k in atTop, curvatureEGGammaInit F ν' (z k) ≤ M :=
    ((tendsto_order.mp hlim_γ).2 M hlt).mono fun _ hk ↦ hk.le
  exact lem_LS_acc_contDiff hA hF hz hzStar hF_c1 hγ_pos ⟨M, hM_lt, hγ_le⟩

section StepAndSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hyperplane direction vector $d = H(\bar z) - H(z)$ with $H = \mathrm{id} - \gamma F$. -/
noncomputable def curvatureEGDir (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) : H :=
  idSubSmul F (backtrackGamma A F τ ν γInit z) (backtrackZBar A F τ ν γInit z) -
    idSubSmul F (backtrackGamma A F τ ν γInit z) z
theorem curvatureEGDir_def (A : H → Set H) (F : H → H) (τ ν γInit : ℝ) (z : H) :
    curvatureEGDir A F τ ν γInit z =
      idSubSmul F (backtrackGamma A F τ ν γInit z) (backtrackZBar A F τ ν γInit z) -
        idSubSmul F (backtrackGamma A F τ ν γInit z) z := rfl

/-- Adaptive hyperplane stepsize
$\alpha = \frac{\delta}{\gamma} + \frac{\langle \bar z - z, d \rangle}{\|d\|^2}$
(totalized to $\delta / \gamma$ when $d = 0$). -/
noncomputable def curvatureEGAlpha (A : H → Set H) (F : H → H) (τ ν γInit δ : ℝ) (z : H) : ℝ :=
  δ / backtrackGamma A F τ ν γInit z +
    ⟪backtrackZBar A F τ ν γInit z - z, curvatureEGDir A F τ ν γInit z⟫_ℝ /
      ‖curvatureEGDir A F τ ν γInit z‖ ^ 2
theorem curvatureEGAlpha_def (A : H → Set H) (F : H → H) (τ ν γInit δ : ℝ) (z : H) :
    curvatureEGAlpha A F τ ν γInit δ z =
      δ / backtrackGamma A F τ ν γInit z +
        ⟪backtrackZBar A F τ ν γInit z - z, curvatureEGDir A F τ ν γInit z⟫_ℝ /
          ‖curvatureEGDir A F τ ν γInit z‖ ^ 2 := rfl

/-- One step of the backtracking Extragradient+ (`CurvatureEG+`) scheme:
$z^+ = z + \lambda \alpha (H(\bar z) - H(z))$. -/
noncomputable def curvatureEGStep (A : H → Set H) (F : H → H) (τ ν γInit δ lam : ℝ)
    (z : H) : H :=
  z + (lam * curvatureEGAlpha A F τ ν γInit δ z) • curvatureEGDir A F τ ν γInit z
theorem curvatureEGStep_def (A : H → Set H) (F : H → H) (τ ν γInit δ lam : ℝ) (z : H) :
    curvatureEGStep A F τ ν γInit δ lam z =
      z + (lam * curvatureEGAlpha A F τ ν γInit δ z) • curvatureEGDir A F τ ν γInit z := rfl
/-- When `curvatureEGDir` vanishes, `curvatureEGStep` leaves `z` unchanged. -/
theorem curvatureEGStep_eq_self_of_dir_eq_zero {A : H → Set H} {F : H → H}
    {τ ν γInit δ lam : ℝ} {z : H} (hd : curvatureEGDir A F τ ν γInit z = 0) :
    curvatureEGStep A F τ ν γInit δ lam z = z := by
  rw [curvatureEGStep_def, hd, smul_zero, add_zero]

/-- Iterate sequence `(z^k)_{k ∈ ℕ}` generated by backtracking Extragradient+ starting at `z₀`. -/
noncomputable def curvatureEGSeq (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 =>
    curvatureEGStep A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
      (δ k) (lam k) (curvatureEGSeq A F τ ν γInit δ lam z₀ k)
@[simp, grind =]
theorem curvatureEGSeq_zero (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) :
    curvatureEGSeq A F τ ν γInit δ lam z₀ 0 = z₀ := rfl
@[simp, grind =]
theorem curvatureEGSeq_succ (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    curvatureEGSeq A F τ ν γInit δ lam z₀ (k + 1) =
      curvatureEGStep A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
        (δ k) (lam k) (curvatureEGSeq A F τ ν γInit δ lam z₀ k) := rfl

/-- Backtracked stepsize $\gamma_k$ at iteration $k$ of `curvatureEGSeq`. -/
noncomputable def curvatureEGGamma (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) (k : ℕ) : ℝ :=
  backtrackGamma A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
    (curvatureEGSeq A F τ ν γInit δ lam z₀ k)
theorem curvatureEGGamma_def (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    curvatureEGGamma A F τ ν γInit δ lam z₀ k =
      backtrackGamma A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
        (curvatureEGSeq A F τ ν γInit δ lam z₀ k) := rfl

/-- Forward-backward point $\bar z^k$ at iteration $k$ of `curvatureEGSeq`. -/
noncomputable def curvatureEGZBar (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) (k : ℕ) : H :=
  backtrackZBar A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
    (curvatureEGSeq A F τ ν γInit δ lam z₀ k)
theorem curvatureEGZBar_def (A : H → Set H) (F : H → H) (τ ν : ℝ)
    (γInit : ℕ → H → ℝ) (δ lam : ℕ → ℝ) (z₀ : H) (k : ℕ) :
    curvatureEGZBar A F τ ν γInit δ lam z₀ k =
      backtrackZBar A F τ ν (γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
        (curvatureEGSeq A F τ ν γInit δ lam z₀ k) := rfl

end StepAndSequence

end CurvatureEGDefs

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fundamental one-step descent inequality for `curvatureEGStep`: under the weak MVI at
$z^\star$, $\nu \in (0, 1)$, $\delta \in (-\gamma/2, \rho]$, and $\lambda \in (0, 2)$,
$\|z^+ - z^\star\|^2 \le \|z - z^\star\|^2 -
\lambda(2 - \lambda)\frac{(1 - \nu)^4}{4(1 + \nu)^2} \|\bar z - z\|^2$. -/
theorem curvatureEGStep_norm_sub_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {τ ν γInit δ lam ρ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1) (hγInit : 0 < γInit) {z zStar : H}
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar)
    (hδ₀ : -(backtrackGamma A F τ ν γInit z / 2) < δ) (hδ₁ : δ ≤ ρ)
    (hlam : lam ∈ Set.Ioo 0 2) :
    ‖curvatureEGStep A F τ ν γInit δ lam z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 -
        lam * (2 - lam) * ((1 - ν) ^ 4 / (4 * (1 + ν) ^ 2)) *
          ‖backtrackZBar A F τ ν γInit z - z‖ ^ 2 := by
  set γ : ℝ := backtrackGamma A F τ ν γInit z
  set zBar : H := backtrackZBar A F τ ν γInit z
  set d : H := curvatureEGDir A F τ ν γInit z
  set α : ℝ := curvatureEGAlpha A F τ ν γInit δ z
  obtain ⟨hγ_pos, -, hnot, -⟩ := lem_LS_lb A hF hτ hν.1 hγInit z
  have hcond : γ * ‖F zBar - F z‖ ≤ ν * ‖zBar - z‖ := not_backtrackCond_iff.mp hnot
  have hsmul_cond : ‖γ • (F zBar - F z)‖ ≤ ν * ‖zBar - z‖ := by
    rwa [norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hd_eq : d = (zBar - γ • F zBar) - (z - γ • F z) := by
    simp only [d, curvatureEGDir_def, zBar, backtrackZBar_def, idSubSmul_apply]; rfl
  have hd_lower : (1 - ν) * ‖zBar - z‖ ≤ ‖d‖ := by
    rw [hd_eq]; exact one_sub_mul_norm_sub_le_of_norm_sub_le hγ_pos.le hcond
  have hd_coco' : (1 / (1 + ν)) * ‖d‖ ^ 2 ≤ ⟪zBar - z, d⟫_ℝ := by
    rw [real_inner_comm, hd_eq]
    exact inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le hν.1.le hν.2.le hsmul_cond
  have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam.1.le (sub_nonneg.mpr hlam.2.le)
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · have hz_step := curvatureEGStep_eq_self_of_dir_eq_zero (A := A) (F := F)
      (τ := τ) (ν := ν) (γInit := γInit) (δ := δ) (lam := lam) hd0
    have hnorm_zero : ‖zBar - z‖ = 0 := by
      rw [hd0, norm_zero] at hd_lower
      have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2
      nlinarith [norm_nonneg (zBar - z)]
    rw [hz_step, hnorm_zero]; simp
  · have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have hinner_div : 1 / (1 + ν) ≤ ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2 :=
      (le_div_iff₀ hd_sq_pos).mpr hd_coco'
    have hδ_div : -(1 / 2 : ℝ) < δ / γ := by
      rw [lt_div_iff₀ hγ_pos]; linarith [show -(γ / 2) < δ from hδ₀]
    have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
    have hα_lb : (1 - ν) / (2 * (1 + ν)) ≤ α := by
      have hid : -(1 / 2 : ℝ) + 1 / (1 + ν) = (1 - ν) / (2 * (1 + ν)) := by
        field_simp [h1ν_pos.ne']; ring
      change (1 - ν) / (2 * (1 + ν)) ≤ δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2
      linarith
    have hα_pos : 0 < α := lt_of_lt_of_le (div_pos (sub_pos.mpr hν.2) (by linarith)) hα_lb
    have hmem : γ⁻¹ • (-d) ∈ structuredOp A F zBar := by
      have hm : γ⁻¹ • (idSubSmul F γ z - idSubSmul F γ zBar) ∈ structuredOp A F zBar :=
        mem_structuredOp_fbOp hA F hγ_pos z
      have heq : idSubSmul F γ z - idSubSmul F γ zBar = -d := by
        dsimp only [d, curvatureEGDir_def, γ, zBar, backtrackZBar_def]; abel
      rwa [heq] at hm
    have hmvi_le := hmvi hmem
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), mul_pow,
      real_inner_smul_left, inner_neg_left, mul_neg] at hmvi_le
    have hρ_le : (ρ / γ) * ‖d‖ ^ 2 ≤ -⟪d, zBar - zStar⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hmvi_le hγ_pos.le
      have h1 : γ * (ρ * ((γ⁻¹) ^ 2 * ‖d‖ ^ 2)) = (ρ / γ) * ‖d‖ ^ 2 := by
        field_simp [hγ_pos.ne']
      have h2 : γ * -(γ⁻¹ * ⟪d, zBar - zStar⟫_ℝ) = -⟪d, zBar - zStar⟫_ℝ := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
      linarith
    have hδ_le : (δ / γ) * ‖d‖ ^ 2 ≤ -⟪d, zBar - zStar⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ₁ hγ_pos.le)
        (sq_nonneg _)).trans hρ_le
    have hα_inner : α * ‖d‖ ^ 2 = (δ / γ) * ‖d‖ ^ 2 + ⟪zBar - z, d⟫_ℝ := by
      change (δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2) * ‖d‖ ^ 2 = _
      field_simp [hd_sq_pos.ne']
    have hdz_le : ⟪d, z - zStar⟫_ℝ ≤ -(α * ‖d‖ ^ 2) := by
      have hsplit : z - zStar = (z - zBar) + (zBar - zStar) := by abel
      have hswap : ⟪d, z - zBar⟫_ℝ = -⟪zBar - z, d⟫_ℝ := by
        rw [real_inner_comm, show z - zBar = -(zBar - z) by abel, inner_neg_left]
      rw [hsplit, inner_add_right, hswap]; linarith
    have hsq_exp : ‖curvatureEGStep A F τ ν γInit δ lam z - zStar‖ ^ 2 =
        ‖z - zStar‖ ^ 2 + 2 * (lam * α) * ⟪d, z - zStar⟫_ℝ + (lam * α) ^ 2 * ‖d‖ ^ 2 := by
      rw [curvatureEGStep_def]
      rw [show z + (lam * α) • d - zStar = (z - zStar) + (lam * α) • d by abel,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hlam.1.le hα_pos.le), real_inner_comm (z - zStar) d]
      ring
    have hdescent1 : ‖curvatureEGStep A F τ ν γInit δ lam z - zStar‖ ^ 2 ≤
        ‖z - zStar‖ ^ 2 - lam * (2 - lam) * (α ^ 2 * ‖d‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hdz_le
        (mul_nonneg zero_le_two (mul_nonneg hlam.1.le hα_pos.le))
      linarith [hsq_exp]
    have hd_sq_lb : (1 - ν) ^ 2 * ‖zBar - z‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀
        (mul_nonneg (sub_nonneg.mpr hν.2.le) (norm_nonneg _)) hd_lower 2
    have hα_sq_lb : ((1 - ν) / (2 * (1 + ν))) ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hν.2.le) (by linarith)) hα_lb 2
    have hprod_lb : ((1 - ν) ^ 4 / (4 * (1 + ν) ^ 2)) * ‖zBar - z‖ ^ 2 ≤ α ^ 2 * ‖d‖ ^ 2 := by
      have hmul := mul_le_mul hα_sq_lb hd_sq_lb (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg α)
      have hid : ((1 - ν) / (2 * (1 + ν))) ^ 2 * ((1 - ν) ^ 2 * ‖zBar - z‖ ^ 2) =
          ((1 - ν) ^ 4 / (4 * (1 + ν) ^ 2)) * ‖zBar - z‖ ^ 2 := by
        field_simp [h1ν_pos.ne']; ring
      linarith
    linarith [mul_le_mul_of_nonneg_left hprod_lb hlam_nn]

/-- Fejér monotonicity of `curvatureEGSeq` with respect to `SStar`. -/
theorem curvatureEG_isFejerMonotone {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {SStar : Set H} {ρ : ℝ}
    (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    {γInit : ℕ → H → ℝ} {δ lam : ℕ → ℝ} {z₀ : H}
    (hγInit_pos : ∀ k, 0 < γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
    (hδ : ∀ k, δ k ∈ Set.Ioc (-(curvatureEGGamma A F τ ν γInit δ lam z₀ k / 2)) ρ)
    (hlam : ∀ k, lam k ∈ Set.Ioo 0 2) :
    Metric.IsFejerMonotone SStar (curvatureEGSeq A F τ ν γInit δ lam z₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro zStar hzStar k
  rw [dist_eq_norm, dist_eq_norm, curvatureEGSeq_succ]
  set zk := curvatureEGSeq A F τ ν γInit δ lam z₀ k
  have hdesc := curvatureEGStep_norm_sub_sq_le hA hF hτ hν (hγInit_pos k) (hmvi.at hzStar)
    (hδ k).1 (hδ k).2 (hlam k)
  have hterm_nn : 0 ≤ lam k * (2 - lam k) * ((1 - ν) ^ 4 / (4 * (1 + ν) ^ 2)) *
      ‖backtrackZBar A F τ ν (γInit k zk) zk - zk‖ ^ 2 := by
    have h1 : 0 ≤ lam k * (2 - lam k) := mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le)
    have h2 : 0 ≤ (1 - ν) ^ 4 / (4 * (1 + ν) ^ 2) := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  have habs := sq_le_sq.mp (show ‖curvatureEGStep A F τ ν (γInit k zk) (δ k) (lam k) zk -
      zStar‖ ^ 2 ≤ ‖zk - zStar‖ ^ 2 by linarith)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Summability of the squared step residuals `‖zBar k - z k‖ ^ 2` for `curvatureEGSeq` when
`0 < liminf (fun k ↦ lam k * (2 - lam k)) atTop`. -/
theorem curvatureEG_summable_norm_sub_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {SStar : Set H} {ρ : ℝ}
    (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    {γInit : ℕ → H → ℝ} {δ lam : ℕ → ℝ} {z₀ : H}
    (hγInit_pos : ∀ k, 0 < γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
    (hδ : ∀ k, δ k ∈ Set.Ioc (-(curvatureEGGamma A F τ ν γInit δ lam z₀ k / 2)) ρ)
    (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop) :
    Summable (fun k ↦
      ‖curvatureEGZBar A F τ ν γInit δ lam z₀ k -
        curvatureEGSeq A F τ ν γInit δ lam z₀ k‖ ^ 2) := by
  obtain ⟨zStar, hzStar⟩ := hmvi.nonempty
  set z : ℕ → H := curvatureEGSeq A F τ ν γInit δ lam z₀
  set zBar : ℕ → H := curvatureEGZBar A F τ ν γInit δ lam z₀
  set cν : ℝ := (1 - ν) ^ 4 / (4 * (1 + ν) ^ 2)
  have hcν_pos : 0 < cν := by
    have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2
    have h1ν' : 0 < 1 + ν := by linarith [hν.1]
    positivity
  have hrec : ∀ k, ‖z (k + 1) - zStar‖ ^ 2 ≤
      ‖z k - zStar‖ ^ 2 - (lam k * (2 - lam k) * cν * ‖zBar k - z k‖ ^ 2) + 0 := fun k ↦ by
    simpa only [add_zero, z, zBar, curvatureEGSeq_succ, curvatureEGZBar_def] using
      curvatureEGStep_norm_sub_sq_le hA hF hτ hν (hγInit_pos k) (hmvi.at hzStar)
        (hδ k).1 (hδ k).2 (hlam k)
  have hb_nn : ∀ k, 0 ≤ lam k * (2 - lam k) * cν * ‖zBar k - z k‖ ^ 2 := fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le))
      hcν_pos.le) (sq_nonneg _)
  have hsum_w : Summable (fun k ↦ lam k * (2 - lam k) * cν * ‖zBar k - z k‖ ^ 2) :=
    (quasi_fejer_additive (u := fun k ↦ ‖z k - zStar‖ ^ 2) (fun _ ↦ sq_nonneg _) hb_nn
      (fun _ ↦ le_rfl) hrec summable_zero).1
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ lam k * (2 - lam k)) :=
    isBoundedUnder_of ⟨0, fun k ↦ mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le)⟩
  set lLim : ℝ := Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (half_lt_self hlam_liminf) hbdd)
  set c : ℝ := (lLim / 2) * cν
  have hc_pos : 0 < c := mul_pos (half_pos hlam_liminf) hcν_pos
  have hsum_tail : Summable (fun s ↦ ‖zBar (s + N) - z (s + N)‖ ^ 2) := by
    have hshift : Summable (fun s ↦ c⁻¹ * (lam (s + N) * (2 - lam (s + N)) * cν *
        ‖zBar (s + N) - z (s + N)‖ ^ 2)) :=
      (hsum_w.comp_injective (add_left_injective N)).mul_left c⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_) hshift
    have hle : c ≤ lam (s + N) * (2 - lam (s + N)) * cν :=
      mul_le_mul_of_nonneg_right (hN (s + N) (Nat.le_add_left N s)).le hcν_pos.le
    calc ‖zBar (s + N) - z (s + N)‖ ^ 2
        = c⁻¹ * (c * ‖zBar (s + N) - z (s + N)‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (lam (s + N) * (2 - lam (s + N)) * cν * ‖zBar (s + N) - z (s + N)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
          (inv_nonneg.mpr hc_pos.le)
  exact (summable_nat_add_iff N).mp hsum_tail

/-- **Corollary B.1 (general backtracking EG+ convergence)**:
assuming `γInit k (z k)` is uniformly bounded below by some `γMin > 0`, the backtracking
Extragradient+ sequence is Fejér monotone to `SStar`, satisfies `∑ ‖zBar k - z k‖ ^ 2 < ∞` and
`‖zBar k - z k‖ ^ 2 → 0`, both `(z k)` and `(zBar k)` are bounded with identical cluster points
all lying in `zer(A + F)`, and in finite dimensions with `SStar = zer(A + F)` both converge to a
zero `zStar ∈ zer(A + F)`. -/
theorem cor_curvatureEG_general {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {SStar : Set H} {ρ : ℝ}
    (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    {γInit : ℕ → H → ℝ} {δ lam : ℕ → ℝ} {z₀ : H}
    (hγInit_min : ∃ γMin > 0, ∀ k, γMin ≤ γInit k (curvatureEGSeq A F τ ν γInit δ lam z₀ k))
    (hδ : ∀ k, δ k ∈ Set.Ioc (-(curvatureEGGamma A F τ ν γInit δ lam z₀ k / 2)) ρ)
    (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop) :
    let z := curvatureEGSeq A F τ ν γInit δ lam z₀
    let zBar := curvatureEGZBar A F τ ν γInit δ lam z₀
    Metric.IsFejerMonotone SStar z ∧
      Summable (fun k ↦ ‖zBar k - z k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖zBar k - z k‖ ^ 2) atTop (𝓝 0) ∧
      Bornology.IsBounded (Set.range z) ∧
      Bornology.IsBounded (Set.range zBar) ∧
      (∀ w, MapClusterPt w atTop z ↔ MapClusterPt w atTop zBar) ∧
      (∀ w, MapClusterPt w atTop z → w ∈ zeroSet (structuredOp A F)) ∧
      (∀ w, MapClusterPt w atTop zBar → w ∈ zeroSet (structuredOp A F)) ∧
      (FiniteDimensional ℝ H → SStar = zeroSet (structuredOp A F) →
        ∃ zStar ∈ zeroSet (structuredOp A F),
          Tendsto z atTop (𝓝 zStar) ∧ Tendsto zBar atTop (𝓝 zStar)) := by
  dsimp only
  obtain ⟨γMin, hγMin_pos, hγMin_le⟩ := hγInit_min
  set z : ℕ → H := curvatureEGSeq A F τ ν γInit δ lam z₀
  set zBar : ℕ → H := curvatureEGZBar A F τ ν γInit δ lam z₀
  set γ : ℕ → ℝ := curvatureEGGamma A F τ ν γInit δ lam z₀
  have hγInit_pos : ∀ k, 0 < γInit k (z k) := fun k ↦ lt_of_lt_of_le hγMin_pos (hγMin_le k)
  have hfejer := curvatureEG_isFejerMonotone hA hF hmvi hτ hν hγInit_pos hδ hlam
  have hsum := curvatureEG_summable_norm_sub_sq hA hF hmvi hτ hν hγInit_pos hδ hlam hlam_liminf
  have hsq_lim : Tendsto (fun k ↦ ‖zBar k - z k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnorm_lim : Tendsto (fun k ↦ ‖zBar k - z k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hdiff_lim : Tendsto (fun k ↦ zBar k - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hz_bdd : Bornology.IsBounded (Set.range z) := hfejer.isBounded_range hmvi.nonempty
  have hzBar_bdd : Bornology.IsBounded (Set.range zBar) := by
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun k ↦ zBar k - z k) hdiff_lim)
    refine isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [show zBar k = (zBar k - z k) + z k by abel]
    exact (norm_add_le _ _).trans ((add_le_add (hC₂ _ (Set.mem_range_self k))
      (hC₁ _ (Set.mem_range_self k))).trans_eq (add_comm C₂ C₁))
  have hcluster_iff : ∀ w, MapClusterPt w atTop z ↔ MapClusterPt w atTop zBar := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩ <;> obtain ⟨φ, hφ, hφ_lim⟩ := hw.tendsto_subseq
    · have hsum_lim : Tendsto (fun k ↦ (zBar (φ k) - z (φ k)) + z (φ k)) atTop (𝓝 (0 + w)) :=
        (hdiff_lim.comp hφ.tendsto_atTop).add hφ_lim
      rw [zero_add] at hsum_lim
      exact (hsum_lim.congr fun k ↦ sub_add_cancel _ _).mapClusterPt.of_comp hφ.tendsto_atTop
    · have hsub_lim : Tendsto (fun k ↦ zBar (φ k) - (zBar (φ k) - z (φ k))) atTop (𝓝 (w - 0)) :=
        hφ_lim.sub (hdiff_lim.comp hφ.tendsto_atTop)
      rw [sub_zero] at hsub_lim
      exact (hsub_lim.congr fun k ↦ sub_sub_cancel _ _).mapClusterPt.of_comp hφ.tendsto_atTop
  have hzBar_zero : ∀ w, MapClusterPt w atTop zBar → w ∈ zeroSet (structuredOp A F) := by
    intro w hw
    obtain ⟨φ, hφ, hφ_lim⟩ := hw.tendsto_subseq
    obtain ⟨γLb, hγLb_pos, hγLb_le⟩ : ∃ γLb > 0, ∀ k, γLb ≤ γ k := by
      rcases eq_or_lt_of_le L.coe_nonneg with hL0 | hL_pos
      · exact ⟨γMin, hγMin_pos, fun k ↦ (hγMin_le k).trans_eq
          (backtrackGamma_eq_init_of_lipschitzWith_zero A (NNReal.coe_eq_zero.mp hL0.symm ▸ hF)
            (τ := τ) hν.1.le (z k)).symm⟩
      · exact ⟨min γMin (ν * τ / (L : ℝ)), lt_min hγMin_pos
          (div_pos (mul_pos hν.1 hτ.1) hL_pos), fun k ↦
          (min_le_min_right _ (hγMin_le k)).trans
            (lem_LS_lb A hF hτ hν.1 (hγInit_pos k) (z k)).2.2.2⟩
    let dSeq : ℕ → H := fun k ↦ idSubSmul F (γ k) (z k) - idSubSmul F (γ k) (zBar k)
    let vSeq : ℕ → H := fun k ↦ (γ k)⁻¹ • dSeq k
    let uSeq : ℕ → H := fun k ↦ vSeq (φ k) - F (zBar (φ k))
    have hγ_pos : ∀ k, 0 < γ k := fun k ↦ lt_of_lt_of_le hγLb_pos (hγLb_le k)
    have hv_norm : ∀ k, ‖vSeq k‖ ≤ γLb⁻¹ * (1 + ν) * ‖zBar k - z k‖ := fun k ↦ by
      have hcond : γ k * ‖F (zBar k) - F (z k)‖ ≤ ν * ‖zBar k - z k‖ :=
        not_backtrackCond_iff.mp (lem_LS_lb A hF hτ hν.1 (hγInit_pos k) (z k)).2.2.1
      have hd_le : ‖dSeq k‖ ≤ (1 + ν) * ‖zBar k - z k‖ := by
        rw [show dSeq k = -(zBar k - z k) + γ k • (F (zBar k) - F (z k)) by
          simp only [dSeq, idSubSmul_apply, smul_sub]; abel]
        calc ‖-(zBar k - z k) + γ k • (F (zBar k) - F (z k))‖
            ≤ ‖-(zBar k - z k)‖ + ‖γ k • (F (zBar k) - F (z k))‖ := norm_add_le _ _
          _ = ‖zBar k - z k‖ + γ k * ‖F (zBar k) - F (z k)‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos k).le]
          _ ≤ (1 + ν) * ‖zBar k - z k‖ := by linarith
      calc ‖vSeq k‖ = (γ k)⁻¹ * ‖dSeq k‖ := by
            rw [show vSeq k = (γ k)⁻¹ • dSeq k from rfl, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos k).le)]
        _ ≤ γLb⁻¹ * ((1 + ν) * ‖zBar k - z k‖) :=
            mul_le_mul (inv_anti₀ hγLb_pos (hγLb_le k)) hd_le (norm_nonneg _)
              (inv_nonneg.mpr hγLb_pos.le)
        _ = γLb⁻¹ * (1 + ν) * ‖zBar k - z k‖ := by ring
    have hv_lim : Tendsto vSeq atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hv_norm <| by
        simpa only [mul_zero] using hnorm_lim.const_mul (γLb⁻¹ * (1 + ν))
    have hu_mem : ∀ k, uSeq k ∈ A (zBar (φ k)) := fun k ↦
      mem_structuredOp_iff_sub.mp (mem_structuredOp_fbOp hA F (hγ_pos (φ k)) (z (φ k)))
    have hu_lim : Tendsto uSeq atTop (𝓝 (-F w)) := by
      have hsub : Tendsto (fun k ↦ vSeq (φ k) - F (zBar (φ k))) atTop (𝓝 (0 - F w)) :=
        (hv_lim.comp hφ.tendsto_atTop).sub ((hF.continuous.tendsto w).comp hφ_lim)
      rwa [zero_sub] at hsub
    exact mem_zeroSet_structuredOp_iff.mpr <| hA.mem_of_monotone fun y v hv ↦
      ge_of_tendsto ((hφ_lim.sub_const y).inner (hu_lim.sub_const v))
        (Eventually.of_forall fun k ↦ hA.isSetMonotone (hu_mem k) hv)
  have hz_zero : ∀ w, MapClusterPt w atTop z → w ∈ zeroSet (structuredOp A F) := fun w hw ↦
    hzBar_zero w ((hcluster_iff w).mp hw)
  refine ⟨hfejer, hsum, hsq_lim, hz_bdd, hzBar_bdd, hcluster_iff, hz_zero, hzBar_zero, ?_⟩
  intro _ hSStar
  have hproper : ProperSpace H := inferInstance
  obtain ⟨zStar, -, φ, hφ, hφ_lim⟩ := tendsto_subseq_of_bounded hz_bdd fun k ↦ Set.mem_range_self k
  have hzStar_mem : zStar ∈ zeroSet (structuredOp A F) :=
    hz_zero zStar (hφ_lim.mapClusterPt.of_comp hφ.tendsto_atTop)
  obtain ⟨l, -, hl⟩ := hfejer.exists_tendsto_dist (hSStar.symm ▸ hzStar_mem)
  have h0_sub : Tendsto (fun k ↦ dist (z (φ k)) zStar) atTop (𝓝 (dist zStar zStar)) :=
    ((continuous_id.dist (continuous_const (y := zStar))).tendsto zStar).comp hφ_lim
  rw [dist_self] at h0_sub
  rw [tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) h0_sub] at hl
  have hz_lim : Tendsto z atTop (𝓝 zStar) := tendsto_iff_dist_tendsto_zero.mpr hl
  have hzBar_lim : Tendsto zBar atTop (𝓝 zStar) := by
    have hsum_lim : Tendsto (fun k ↦ (zBar k - z k) + z k) atTop (𝓝 (0 + zStar)) :=
      hdiff_lim.add hz_lim
    rw [zero_add] at hsum_lim
    exact hsum_lim.congr fun k ↦ sub_add_cancel _ _
  exact ⟨zStar, hzStar_mem, hz_lim, hzBar_lim⟩

/-- **Corollary B.1**: convergence of `CurvatureEG+` using
$\gamma^{\mathrm{init}}(z) = \nu \|J F(z)\|^{-1}$ whenever $J F(z^k) \neq 0$ along the
trajectory. -/
theorem cor_curvatureEG {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) {SStar : Set H} {ρ : ℝ}
    (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    {τ ν : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    {δ lam : ℕ → ℝ} {z₀ : H}
    (hdf : ∀ k, fderiv ℝ F
      (curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν) δ lam z₀ k) ≠ 0)
    (hδ : ∀ k, δ k ∈ Set.Ioc
      (-(curvatureEGGamma A F τ ν (fun _ ↦ curvatureEGGammaInit F ν) δ lam z₀ k / 2)) ρ)
    (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop) :
    let z := curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν) δ lam z₀
    let zBar := curvatureEGZBar A F τ ν (fun _ ↦ curvatureEGGammaInit F ν) δ lam z₀
    Metric.IsFejerMonotone SStar z ∧
      Summable (fun k ↦ ‖zBar k - z k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖zBar k - z k‖ ^ 2) atTop (𝓝 0) ∧
      Bornology.IsBounded (Set.range z) ∧
      Bornology.IsBounded (Set.range zBar) ∧
      (∀ w, MapClusterPt w atTop z ↔ MapClusterPt w atTop zBar) ∧
      (∀ w, MapClusterPt w atTop z → w ∈ zeroSet (structuredOp A F)) ∧
      (∀ w, MapClusterPt w atTop zBar → w ∈ zeroSet (structuredOp A F)) ∧
      (FiniteDimensional ℝ H → SStar = zeroSet (structuredOp A F) →
        ∃ zStar ∈ zeroSet (structuredOp A F),
          Tendsto z atTop (𝓝 zStar) ∧ Tendsto zBar atTop (𝓝 zStar)) :=
  cor_curvatureEG_general hA hF hmvi hτ hν
    ⟨ν / (L : ℝ), div_pos hν.1 (curvatureEGGammaInit_ge_of_lipschitzWith hF hν.1.le (hdf 0)).1,
      fun k ↦ (curvatureEGGammaInit_ge_of_lipschitzWith hF hν.1.le (hdf k)).2⟩
    hδ hlam hlam_liminf

/-- Repaired asymptotic-acceptance corollary of Corollary B.1 (`\label{cor:curvatureEG}`, final
sentence): in finite dimensions with $\mathcal{S}^\star = \mathrm{zer}(A + F)$ and sub-$\nu$
curvature initialization $\gamma^{\mathrm{init}}(z) = \nu' \|J F(z)\|^{-1}$ ($0 < \nu' < \nu$),
if $F$ is $C^1$ with $J F \neq 0$ along the trajectory and at the limit point, then the iterates
converge to a zero $z^\star$ and backtracking is eventually never invoked. -/
theorem cor_curvatureEG_asymptotic_acceptance [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hF_c1 : ContDiff ℝ 1 F)
    {SStar : Set H} {ρ : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    (hSStar : SStar = zeroSet (structuredOp A F))
    {τ ν ν' : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hν : ν ∈ Set.Ioo 0 1)
    (hν'₀ : 0 < ν') (hν' : ν' < ν) {δ lam : ℕ → ℝ} {z₀ : H}
    (hdf : ∀ k, fderiv ℝ F
      (curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀ k) ≠ 0)
    (hdf_lim : ∀ zStar ∈ zeroSet (structuredOp A F), fderiv ℝ F zStar ≠ 0)
    (hδ : ∀ k, δ k ∈ Set.Ioc
      (-(curvatureEGGamma A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀ k / 2)) ρ)
    (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop) :
    let z := curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀
    let zBar := curvatureEGZBar A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto z atTop (𝓝 zStar) ∧
      Tendsto zBar atTop (𝓝 zStar) ∧
      (∀ᶠ k in atTop,
        backtrackCount A F τ ν (curvatureEGGammaInit F ν' (z k)) (z k) = 0 ∧
          curvatureEGGamma A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀ k =
            curvatureEGGammaInit F ν' (z k)) := by
  have hγMin : ∃ γMin > 0, ∀ k, γMin ≤ curvatureEGGammaInit F ν'
      (curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν') δ lam z₀ k) :=
    ⟨ν' / (L : ℝ), div_pos hν'₀ (curvatureEGGammaInit_ge_of_lipschitzWith hF hν'₀.le (hdf 0)).1,
      fun k ↦ (curvatureEGGammaInit_ge_of_lipschitzWith hF hν'₀.le (hdf k)).2⟩
  obtain ⟨zStar, hzStar, hz_lim, hzBar_lim⟩ :=
    (cor_curvatureEG_general hA hF hmvi hτ hν hγMin hδ hlam hlam_liminf).2.2.2.2.2.2.2.2
      inferInstance hSStar
  exact ⟨zStar, hzStar, hz_lim, hzBar_lim,
    lem_LS_acc_sub_nu hA hF hz_lim hzStar hF_c1.contDiffAt (hdf_lim zStar hzStar)
      hν'₀ hν' (τ := τ)⟩

end Convergence

/-! ### Non-Vacuity Witness on a Constrained Non-Monotone Weak-MVI Operator -/

section NonVacuityWitness

private lemma norm_nonmonotoneRotationOp_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖nonmonotoneRotationOp v‖ = Real.sqrt (5 / 4) * ‖v‖ := by
  have hsq : ‖nonmonotoneRotationOp v‖ ^ 2 = (Real.sqrt (5 / 4) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [nonmonotoneRotationOp_apply_zero, nonmonotoneRotationOp_apply_one]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

private noncomputable def nonmonotoneRotationCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := nonmonotoneRotationOp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
    (Real.sqrt (5 / 4)) fun v ↦ (norm_nonmonotoneRotationOp_eq v).le

private lemma norm_fderiv_nonmonotoneRotationOp (z : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ nonmonotoneRotationOp z‖ = Real.sqrt (5 / 4) := by
  rw [show nonmonotoneRotationOp = ⇑nonmonotoneRotationCLM from rfl, ContinuousLinearMap.fderiv]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hnorm_e₀ : ‖nonmonotoneRotationCLM e₀‖ = Real.sqrt (5 / 4) := by
    change ‖nonmonotoneRotationOp e₀‖ = Real.sqrt (5 / 4)
    rw [norm_nonmonotoneRotationOp_eq, he₀, mul_one]
  simpa only [hnorm_e₀, he₀, mul_one] using nonmonotoneRotationCLM.le_opNorm e₀

/-- Joint intended-domain non-vacuity check for `cor_curvatureEG`: on the constrained non-monotone
2D operator `convexNormalCone (closedBall 0 1) + nonmonotoneRotationOp` ($\rho = -2/5 < 0$),
every hypothesis of `cor_curvatureEG` holds with $\nu = 49/50$, $\tau = 1/2$, $\delta_k = -2/5$,
and $\lambda_k = 1$, and both `z` and `zBar` converge to `0`. -/
theorem cor_curvatureEG_nonmonotoneRotationOp (z₀ : EuclideanSpace ℝ (Fin 2)) :
    let A := VariationalAnalysis.convexNormalCone
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let F := nonmonotoneRotationOp
    let z := curvatureEGSeq A F (1 / 2) (49 / 50)
      (fun _ ↦ curvatureEGGammaInit F (49 / 50)) (fun _ ↦ -2 / 5) (fun _ ↦ 1) z₀
    let zBar := curvatureEGZBar A F (1 / 2) (49 / 50)
      (fun _ ↦ curvatureEGGammaInit F (49 / 50)) (fun _ ↦ -2 / 5) (fun _ ↦ 1) z₀
    Tendsto z atTop (𝓝 0) ∧ Tendsto zBar atTop (𝓝 0) := by
  dsimp only
  set A := VariationalAnalysis.convexNormalCone
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  set F := nonmonotoneRotationOp
  have hmvi : SatisfiesWeakMVI (structuredOp A F) (zeroSet (structuredOp A F)) (-2 / 5) := by
    rw [zeroSet_structuredOp_closedBall_nonmonotoneRotationOp]
    exact satisfiesWeakMVI_closedBall_nonmonotoneRotationOp
  have hsqrt_pos : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le : Real.sqrt (5 / 4) ≤ 6 / 5 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hdf : ∀ k, fderiv ℝ F (curvatureEGSeq A F (1 / 2) (49 / 50)
      (fun _ ↦ curvatureEGGammaInit F (49 / 50)) (fun _ ↦ -2 / 5) (fun _ ↦ 1) z₀ k) ≠ 0 := by
    intro k h0
    have hnorm := norm_fderiv_nonmonotoneRotationOp (curvatureEGSeq A F (1 / 2) (49 / 50)
      (fun _ ↦ curvatureEGGammaInit F (49 / 50)) (fun _ ↦ -2 / 5) (fun _ ↦ 1) z₀ k)
    rw [h0, norm_zero] at hnorm; linarith
  have hγ_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      backtrackGamma A F (1 / 2) (49 / 50) (curvatureEGGammaInit F (49 / 50) z) z =
        (49 / 50 : ℝ) / Real.sqrt (5 / 4) := fun z ↦ by
    rw [curvatureEGGammaInit_def, norm_fderiv_nonmonotoneRotationOp, ← div_eq_mul_inv]
    refine backtrackGamma_eq_init_of_not_backtrackCond (not_backtrackCond_iff.mpr ?_)
    set zBar := fbOp A F ((49 / 50 : ℝ) / Real.sqrt (5 / 4)) z
    have hsub : F zBar - F z = F (zBar - z) := by
      ext i; fin_cases i <;> simp [F, sub_div] <;> ring
    rw [hsub, norm_nonmonotoneRotationOp_eq]
    exact (by field_simp [hsqrt_pos.ne'] :
      ((49 / 50 : ℝ) / Real.sqrt (5 / 4)) * (Real.sqrt (5 / 4) * ‖zBar - z‖) =
        (49 / 50 : ℝ) * ‖zBar - z‖).le
  have hδ : ∀ k, (-2 / 5 : ℝ) ∈ Set.Ioc (-(curvatureEGGamma A F (1 / 2) (49 / 50)
      (fun _ ↦ curvatureEGGammaInit F (49 / 50)) (fun _ ↦ -2 / 5) (fun _ ↦ 1) z₀ k / 2))
      (-2 / 5) := fun k ↦ by
    refine ⟨?_, le_rfl⟩
    rw [curvatureEGGamma_def, hγ_eq]
    have hle : (49 / 50 : ℝ) / (6 / 5) ≤ (49 / 50 : ℝ) / Real.sqrt (5 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    linarith [show (4 / 5 : ℝ) < (49 / 50 : ℝ) / (6 / 5) by norm_num]
  have hliminf : 0 < Filter.liminf (fun _ : ℕ ↦ (1 : ℝ) * (2 - 1)) atTop := by
    rw [show (fun _ : ℕ ↦ (1 : ℝ) * (2 - 1)) = fun _ ↦ (1 : ℝ) by funext _; norm_num,
      liminf_const]
    norm_num
  obtain ⟨zStar, hzStar, hz_lim, hzBar_lim⟩ :=
    (cor_curvatureEG isMaximalMonotone_convexNormalCone_unitClosedBall
      lipschitzWith_nonmonotoneRotationOp hmvi (by norm_num) (by norm_num) hdf hδ
      (fun _ ↦ by norm_num) hliminf).2.2.2.2.2.2.2.2 inferInstance rfl
  rw [zeroSet_structuredOp_closedBall_nonmonotoneRotationOp, Set.mem_singleton_iff] at hzStar
  subst hzStar; exact ⟨hz_lim, hzBar_lim⟩

end NonVacuityWitness

/-! ### Boundary Counterexamples for Lemma 4.1(2) and Corollary B.1 -/

section BoundaryCounterexamples

private noncomputable def euclid1Unit : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma norm_euclid1Unit : ‖euclid1Unit‖ = 1 := by
  have hsq : ‖euclid1Unit‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [euclid1Unit]
  nlinarith [norm_nonneg euclid1Unit]

private lemma inner_euclid1Unit (z : EuclideanSpace ℝ (Fin 1)) : ⟪euclid1Unit, z⟫_ℝ = z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [euclid1Unit]

/-- Smooth $1$-Lipschitz strictly monotone operator $F(z) = \arctan(z_0) e_0$ on
`EuclideanSpace ℝ (Fin 1)` exhibiting permanent backtracking in `CurvatureEG+` when
$\gamma^{\mathrm{init}}(z) = \nu \|J F(z)\|^{-1}$ (or even strictly below $\nu \|J F(z)\|^{-1}$
without a sub-$\nu$ margin). -/
noncomputable def arctanExampleOp (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arctan (z 0))
theorem arctanExampleOp_def (z : EuclideanSpace ℝ (Fin 1)) :
    arctanExampleOp z = WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.arctan (z 0)) := rfl
@[simp, grind =]
theorem arctanExampleOp_apply (z : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    arctanExampleOp z i = Real.arctan (z 0) := rfl

/-- `arctanExampleOp` is $C^\infty$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_arctanExampleOp : ContDiff ℝ ⊤ arctanExampleOp := by
  have hfun : arctanExampleOp = fun z ↦ Real.arctan ⟪euclid1Unit, z⟫_ℝ • euclid1Unit := by
    funext z; ext i
    rw [arctanExampleOp_apply, PiLp.smul_apply, smul_eq_mul, inner_euclid1Unit]; simp [euclid1Unit]
  rw [hfun]
  exact (Real.contDiff_arctan.comp (innerSL ℝ euclid1Unit).contDiff).smul contDiff_const

private lemma hasFDerivAt_arctanExampleOp (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt arctanExampleOp
      ((1 / (1 + (z 0) ^ 2)) • (innerSL ℝ euclid1Unit).smulRight euclid1Unit) z := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.arctan ⟪euclid1Unit, w⟫_ℝ)
      ((1 / (1 + (z 0) ^ 2)) • innerSL ℝ euclid1Unit) z := by
    simpa only [innerSL_apply_apply, inner_euclid1Unit] using
      (innerSL ℝ euclid1Unit).hasFDerivAt.arctan
  have h2 := h1.smul_const euclid1Unit
  have hfun : (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.arctan ⟪euclid1Unit, w⟫_ℝ • euclid1Unit) =
      arctanExampleOp := by
    funext w; ext i
    rw [arctanExampleOp_apply, PiLp.smul_apply, smul_eq_mul, inner_euclid1Unit]; simp [euclid1Unit]
  have hclm : ((1 / (1 + (z 0) ^ 2)) • innerSL ℝ euclid1Unit).smulRight euclid1Unit =
      (1 / (1 + (z 0) ^ 2)) • (innerSL ℝ euclid1Unit).smulRight euclid1Unit := by
    ext v; simp [smul_smul]
  rwa [hfun, hclm] at h2

/-- Operator norm of `fderiv ℝ arctanExampleOp z` equals `(1 + (z 0) ^ 2)⁻¹`. -/
theorem norm_fderiv_arctanExampleOp (z : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ arctanExampleOp z‖ = (1 + (z 0) ^ 2)⁻¹ := by
  rw [(hasFDerivAt_arctanExampleOp z).fderiv]
  set c : ℝ := 1 / (1 + (z 0) ^ 2)
  have hc_pos : 0 < c := by positivity
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_euclid1Unit, mul_one,
      Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm euclid1Unit v
    rw [norm_euclid1Unit, one_mul] at hcs
    calc c * |⟪euclid1Unit, v⟫_ℝ| ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left hcs hc_pos.le
      _ = (1 + (z 0) ^ 2)⁻¹ * ‖v‖ := by simp [c, one_div]
  · have hev := (c • (innerSL ℝ euclid1Unit).smulRight euclid1Unit).le_opNorm euclid1Unit
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_euclid1Unit, show euclid1Unit 0 = (1 : ℝ) from rfl, one_smul, norm_smul,
      Real.norm_of_nonneg hc_pos.le, norm_euclid1Unit, mul_one, mul_one] at hev
    simpa only [c, one_div] using hev

/-- `fderiv ℝ arctanExampleOp z` is nonzero everywhere. -/
theorem fderiv_arctanExampleOp_ne_zero (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ arctanExampleOp z ≠ 0 := by
  rw [← norm_pos_iff, norm_fderiv_arctanExampleOp]; positivity

/-- `arctanExampleOp` is $1$-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lipschitzWith_arctanExampleOp : LipschitzWith 1 arctanExampleOp := by
  refine lipschitzWith_of_nnNorm_fderiv_le (contDiff_arctanExampleOp.differentiable (by simp))
    fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_fderiv_arctanExampleOp]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (z 0)])

/-- The zero set of `structuredOp (ofFun 0) arctanExampleOp` is `{0}`. -/
theorem zeroSet_structuredOp_arctanExampleOp :
    zeroSet (structuredOp (ofFun (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      arctanExampleOp) = {0} := by
  ext z
  rw [mem_zeroSet_structuredOp_iff, mem_ofFun_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; ext i; simp⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hz
  simp only [PiLp.neg_apply, arctanExampleOp_apply, Pi.zero_apply] at h0
  have hz0 : z 0 = 0 := Real.arctan_eq_zero_iff.mp (neg_eq_zero.mp h0)
  ext i; rw [Fin.eq_zero i, hz0, PiLp.zero_apply]

/-- `structuredOp (ofFun 0) arctanExampleOp` satisfies `SatisfiesWeakMVI` on `{0}` with $\rho = 0$.
-/
theorem satisfiesWeakMVI_arctanExampleOp :
    SatisfiesWeakMVI (structuredOp (ofFun (0 : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1))) arctanExampleOp) {0} 0 := by
  refine ⟨⟨0, Set.mem_singleton 0⟩, by rw [zeroSet_structuredOp_arctanExampleOp], ?_⟩
  rintro _ rfl z v hv
  rw [mem_structuredOp_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rw [mem_ofFun_iff] at hu; subst hu
  simp only [Pi.zero_apply, zero_add, sub_zero, zero_mul, PiLp.inner_apply, Fin.sum_univ_one,
    arctanExampleOp_apply, RCLike.inner_apply, conj_trivial]
  rcases le_total 0 (z 0) with hz | hz
  · exact mul_nonneg hz (Real.arctan_nonneg.mpr hz)
  · exact mul_nonneg_of_nonpos_of_nonpos hz (Real.arctan_le_zero.mpr hz)

private lemma arctan_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (Real.arctan_lt_self hx_pos).le

private lemma arctan_sub_arctan_ge {u x : ℝ} (hux : u ≤ x) :
    (x - u) - (x ^ 3 - u ^ 3) / 3 ≤ Real.arctan x - Real.arctan u := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 4 / (1 + t ^ 2)) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    refine ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub hp)).congr_deriv ?_
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hle := monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt)
    (fun t ↦ by rw [(hg_deriv t).deriv]; positivity) hux
  dsimp only [g] at hle; linarith

private lemma arctan_ge_eleven_twelfths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (11 / 12 : ℝ) * x ≤ Real.arctan x := by
  have h1 : x - x ^ 3 / 3 ≤ Real.arctan x := by simpa using arctan_sub_arctan_ge hx0
  have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hnn : 0 ≤ x * (1 / 4 - x ^ 2) / 3 := by positivity
  linarith [show x - x ^ 3 / 3 - (11 / 12 : ℝ) * x = x * (1 / 4 - x ^ 2) / 3 by ring]

private lemma fbOp_zero_arctanExampleOp {γ : ℝ} (hγ : 0 < γ) (z : EuclideanSpace ℝ (Fin 1)) :
    fbOp (ofFun 0) arctanExampleOp γ z 0 = z 0 - γ * Real.arctan (z 0) := by
  rw [fbOp_zero arctanExampleOp hγ z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    arctanExampleOp_apply]

private lemma arctan_backtrackCond_of_bounds {γInit : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < z 0) (hx1 : z 0 ≤ 1 / 2)
    (hγ_lb : (1 / 2 : ℝ) * (1 + (9 / 10 : ℝ) * (z 0) ^ 2) ≤ γInit)
    (hγ_ub : γInit ≤ (1 / 2 : ℝ) * (1 + (z 0) ^ 2)) :
    backtrackCond (ofFun 0) arctanExampleOp (1 / 2) γInit z := by
  set x : ℝ := z 0; set u : ℝ := x - γInit * Real.arctan x
  have hγ_half : (1 / 2 : ℝ) ≤ γInit := by nlinarith [sq_nonneg x]
  have hγ_58 : γInit ≤ 5 / 8 := by nlinarith
  have hγ_pos : 0 < γInit := by linarith
  have hu_lb : (3 / 8 : ℝ) * x ≤ u := by
    have harc := arctan_le_self_nonneg hx0.le; dsimp only [u]; nlinarith [Real.arctan_pos.mpr hx0]
  have hu_pos : 0 < u := by nlinarith
  have hu_ub : u ≤ (13 / 24 : ℝ) * x := by
    have harc := arctan_ge_eleven_twelfths hx0.le hx1; dsimp only [u]; nlinarith
  have hux : u < x := by nlinarith
  have hfb0 : fbOp (ofFun 0) arctanExampleOp γInit z 0 = u := fbOp_zero_arctanExampleOp hγ_pos z
  have hnorm_diff : ‖fbOp (ofFun 0) arctanExampleOp γInit z - z‖ = x - u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, hfb0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [abs_of_neg (sub_neg.mpr hux), neg_sub]
  have hnorm_F : ‖arctanExampleOp (fbOp (ofFun 0) arctanExampleOp γInit z) -
      arctanExampleOp z‖ = Real.arctan x - Real.arctan u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, arctanExampleOp_apply, hfb0, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.arctan_mono hux.le)), neg_sub]
  have hquad : x ^ 2 + x * u + u ^ 2 ≤ (1057 / 576 : ℝ) * x ^ 2 := by
    have h1 : x * u ≤ (13 / 24 : ℝ) * x ^ 2 := by nlinarith
    have h2 : u ^ 2 ≤ (169 / 576 : ℝ) * x ^ 2 := by nlinarith
    linarith
  have harc_lb : (x - u) * (1 - (1057 / 1728 : ℝ) * x ^ 2) ≤ Real.arctan x - Real.arctan u := by
    have hbase := arctan_sub_arctan_ge hux.le
    rw [show x ^ 3 - u ^ 3 = (x - u) * (x ^ 2 + x * u + u ^ 2) by ring] at hbase
    exact (show (x - u) * (1 - (1057 / 1728 : ℝ) * x ^ 2) ≤
      (x - u) - (x - u) * (x ^ 2 + x * u + u ^ 2) / 3 by nlinarith).trans hbase
  have hstrict : 1 < (1 + (9 / 10 : ℝ) * x ^ 2) * (1 - (1057 / 1728 : ℝ) * x ^ 2) := by
    have hsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hsq_le : x ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hstep1 : (1 / 2 : ℝ) * (x - u) < ((1 / 2 : ℝ) * (1 + (9 / 10 : ℝ) * x ^ 2)) *
      ((x - u) * (1 - (1057 / 1728 : ℝ) * x ^ 2)) := by nlinarith
  have hfactor_nn : 0 ≤ (x - u) * (1 - (1057 / 1728 : ℝ) * x ^ 2) :=
    mul_nonneg (sub_pos.mpr hux).le (by nlinarith)
  rw [backtrackCond_iff, hnorm_diff, hnorm_F]
  exact lt_of_lt_of_le hstep1 (mul_le_mul hγ_lb harc_lb hfactor_nn hγ_pos.le)

private lemma curvatureEGStep_arctanExampleOp {γInit : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < z 0) (hx1 : z 0 ≤ 1 / 2)
    (hγ_lb : (1 / 2 : ℝ) ≤ γInit) (hγ_ub : γInit ≤ (1 / 2 : ℝ) * (1 + (z 0) ^ 2)) :
    curvatureEGStep (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit 0 1 z =
      backtrackZBar (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z ∧
      0 < backtrackZBar (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z 0 ∧
      backtrackZBar (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z 0 ≤ (37 / 48 : ℝ) * z 0 := by
  have hlb := lem_LS_lb (ofFun (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
    lipschitzWith_arctanExampleOp (τ := 1 / 2) (ν := 1 / 2) (γInit := γInit)
    (by norm_num) (by norm_num) (by linarith) z
  set γ : ℝ := backtrackGamma (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z
  set zBar : EuclideanSpace ℝ (Fin 1) :=
    backtrackZBar (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z
  have hγ_14 : 1 / 4 ≤ γ := (le_min (by linarith) (by norm_num :
    (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2) / ((1 : ℝ≥0) : ℝ))).trans hlb.2.2.2
  have hγ_58 : γ ≤ 5 / 8 := hlb.2.1.trans (by nlinarith)
  have hzBar0 : zBar 0 = z 0 - γ * Real.arctan (z 0) := fbOp_zero_arctanExampleOp hlb.1 z
  have hzBar_pos : 0 < zBar 0 := by have harc := arctan_le_self_nonneg hx0.le; nlinarith
  have hzBar_ub : zBar 0 ≤ (37 / 48 : ℝ) * z 0 := by
    have harc := arctan_ge_eleven_twelfths hx0.le hx1; nlinarith
  set d : EuclideanSpace ℝ (Fin 1) :=
    curvatureEGDir (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit z
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hd_lb := one_sub_mul_norm_sub_le_of_norm_sub_le (F := arctanExampleOp) hlb.1.le
      (not_backtrackCond_iff.mp hlb.2.2.1)
    have hzBar_eq : fbOp (ofFun 0) arctanExampleOp γ z = zBar := rfl
    have hd_eq : zBar - γ • arctanExampleOp zBar - (z - γ • arctanExampleOp z) = d := by
      dsimp only [d, zBar]; rw [curvatureEGDir_def, backtrackZBar_def]; rfl
    rw [hzBar_eq, hd_eq, hd0, norm_zero] at hd_lb
    have hnorm0 : ‖zBar - z‖ = 0 := by nlinarith [norm_nonneg (zBar - z)]
    have h0_eq : zBar 0 = z 0 := congrArg (fun w ↦ w 0) (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
    linarith
  have hd0_ne : d 0 ≠ 0 := fun h0 ↦ hd_ne (by ext i; rw [Fin.eq_zero i, h0, PiLp.zero_apply])
  have hstep : curvatureEGStep (ofFun 0) arctanExampleOp (1 / 2) (1 / 2) γInit 0 1 z = zBar := by
    rw [curvatureEGStep_def, curvatureEGAlpha_def, zero_div, zero_add, one_mul]
    ext i; rw [Fin.eq_zero i]
    have hinner : ⟪zBar - z, d⟫_ℝ = (zBar 0 - z 0) * d 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [RCLike.inner_apply, mul_comm]
    have hnormsq : ‖d‖ ^ 2 = d 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rw [hinner, hnormsq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ((zBar 0 - z 0) * d 0 / d 0 ^ 2) * d 0 = zBar 0 - z 0 by field_simp [hd0_ne]]; ring
  exact ⟨hstep, hzBar_pos, hzBar_ub⟩

private lemma arctanExampleSeq_bounds_and_tendsto (γInit : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hγ : ∀ w : EuclideanSpace ℝ (Fin 1), 0 < w 0 → w 0 ≤ 1 / 2 →
      (1 / 2 : ℝ) * (1 + (9 / 10 : ℝ) * (w 0) ^ 2) ≤ γInit w ∧
      γInit w ≤ (1 / 2 : ℝ) * (1 + (w 0) ^ 2)) :
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
    let F := arctanExampleOp
    let z₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • euclid1Unit
    let z := curvatureEGSeq A F (1 / 2) (1 / 2) (fun _ ↦ γInit) (fun _ ↦ 0) (fun _ ↦ 1) z₀
    (∀ k, 0 < z k 0 ∧ z k 0 ≤ (37 / 48 : ℝ) ^ k * (1 / 2)) ∧
      Tendsto z atTop (𝓝 0) ∧
      ∀ k, 1 ≤ backtrackCount A F (1 / 2) (1 / 2) (γInit (z k)) (z k) := by
  dsimp only
  set A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
  set z₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • euclid1Unit
  set z := curvatureEGSeq A arctanExampleOp (1 / 2) (1 / 2) (fun _ ↦ γInit) (fun _ ↦ 0)
    (fun _ ↦ 1) z₀
  have hbounds : ∀ k : ℕ, 0 < z k 0 ∧ z k 0 ≤ (37 / 48 : ℝ) ^ k * (1 / 2) := by
    intro k
    induction k with
    | zero =>
      simp only [z, curvatureEGSeq_zero, pow_zero, one_mul, z₀, PiLp.smul_apply, smul_eq_mul,
        euclid1Unit]
      norm_num
    | succ k ih =>
      have hk1 : z k 0 ≤ 1 / 2 := ih.2.trans (mul_le_of_le_one_left (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num)))
      have hγk := hγ (z k) ih.1 hk1
      have hstep := curvatureEGStep_arctanExampleOp ih.1 hk1
        (by nlinarith [sq_nonneg (z k 0), hγk.1]) hγk.2
      rw [show z (k + 1) = curvatureEGStep A arctanExampleOp (1 / 2) (1 / 2)
        (γInit (z k)) 0 1 (z k) from rfl, hstep.1]
      exact ⟨hstep.2.1, hstep.2.2.trans <| by
        calc (37 / 48 : ℝ) * z k 0 ≤ (37 / 48 : ℝ) * ((37 / 48 : ℝ) ^ k * (1 / 2)) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = (37 / 48 : ℝ) ^ (k + 1) * (1 / 2) := by rw [pow_succ']; ring⟩
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have hnorm : ∀ k : ℕ, ‖z k‖ ≤ (37 / 48 : ℝ) ^ k * (1 / 2) := fun k ↦ by
      have heq : ‖z k‖ = z k 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs, abs_of_pos (hbounds k).1]
      exact heq.trans_le (hbounds k).2
    have hpow : Tendsto (fun k : ℕ ↦ (37 / 48 : ℝ) ^ k * (1 / 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (37 / 48 : ℝ))
        (by norm_num) (by norm_num)).mul_const (1 / 2 : ℝ)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm hpow)
  have hbt : ∀ k : ℕ,
      1 ≤ backtrackCount A arctanExampleOp (1 / 2) (1 / 2) (γInit (z k)) (z k) := by
    intro k
    have hk0 := (hbounds k).1
    have hk1 : z k 0 ≤ 1 / 2 := (hbounds k).2.trans (mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    have hγk := hγ (z k) hk0 hk1
    have hcond := arctan_backtrackCond_of_bounds hk0 hk1 hγk.1 hγk.2
    have hγ_pos : 0 < γInit (z k) := by nlinarith [sq_nonneg (z k 0), hγk.1]
    have hex := exists_backtrack_step A lipschitzWith_arctanExampleOp
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (0 : ℝ) < 1 / 2) hγ_pos (z k)
    exact Nat.pos_of_ne_zero
      (by rw [ne_eq, backtrackCount_eq_zero_iff hex]; exact not_not.mpr hcond)
  exact ⟨hbounds, hz_lim, hbt⟩

/-- **Boundary counterexample for Corollary B.1 (`\label{cor:curvatureEG}`, final sentence)**:
on `EuclideanSpace ℝ (Fin 1)` with $A = 0$ and $F(z) = \arctan(z_0) e_0$, `CurvatureEG+` with
$\gamma^{\mathrm{init}}(z) = \nu \|J F(z)\|^{-1}$ ($\nu = 1/2$, $\tau = 1/2$, $\delta_k = 0$,
$\lambda_k = 1$, $z^0 = (1/2,)$) converges to $0 \in \mathrm{zer}(A + F)$, yet backtracking
is invoked at **every** iteration $k \in \mathbb{N}$ (`1 ≤ backtrackCount ...`). -/
theorem curvatureEG_arctan_backtracks_always :
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
    let F := arctanExampleOp
    let τ : ℝ := 1 / 2; let ν : ℝ := 1 / 2
    let δ : ℕ → ℝ := fun _ ↦ 0; let lam : ℕ → ℝ := fun _ ↦ 1
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let z := curvatureEGSeq A F τ ν (fun _ ↦ curvatureEGGammaInit F ν) δ lam z₀
    IsMaximalMonotone A ∧ ContDiff ℝ ⊤ F ∧ LipschitzWith 1 F ∧
      SatisfiesWeakMVI (structuredOp A F) {0} 0 ∧ zeroSet (structuredOp A F) = {0} ∧
      (∀ w, fderiv ℝ F w ≠ 0) ∧ Tendsto z atTop (𝓝 0) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ zeroSet (structuredOp A F) ∧
      ∀ k : ℕ, 1 ≤ backtrackCount A F τ ν (curvatureEGGammaInit F ν (z k)) (z k) := by
  dsimp only
  have hz₀_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • euclid1Unit := by
    ext i; simp [euclid1Unit]
  have hseq := arctanExampleSeq_bounds_and_tendsto (curvatureEGGammaInit arctanExampleOp (1 / 2))
    fun w _ _ ↦ by
      rw [curvatureEGGammaInit_def, norm_fderiv_arctanExampleOp, inv_inv]
      exact ⟨by nlinarith [sq_nonneg (w 0)], le_rfl⟩
  rw [hz₀_eq]
  refine ⟨isMaximalMonotone_zero, contDiff_arctanExampleOp, lipschitzWith_arctanExampleOp,
    satisfiesWeakMVI_arctanExampleOp, zeroSet_structuredOp_arctanExampleOp,
    fderiv_arctanExampleOp_ne_zero, hseq.2.1, ?_, hseq.2.2⟩
  rw [zeroSet_structuredOp_arctanExampleOp]; exact Set.mem_singleton 0

/-- **Boundary counterexample for Lemma 4.1(2) (`\label{lem:LS:acc}`, unbounded-ratio phrasing)**:
even when $\gamma^{\mathrm{init}}(z^k) = \nu (1 + \frac{9}{10} (z^k_0)^2) \in
(0, \nu \|J F(z^k)\|^{-1})$ holds **strictly** for every $k \in \mathbb{N}$ and
$z^k \to 0 \in \mathrm{zer}(A + F)$, backtracking can still be invoked at every step $k$. -/
theorem lem_LS_acc_strict_lt_counterexample :
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
    let F := arctanExampleOp
    let τ : ℝ := 1 / 2; let ν : ℝ := 1 / 2
    let γInitStrict : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun w ↦ (1 / 2 : ℝ) * (1 + (9 / 10 : ℝ) * (w 0) ^ 2)
    let δ : ℕ → ℝ := fun _ ↦ 0; let lam : ℕ → ℝ := fun _ ↦ 1
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    let z := curvatureEGSeq A F τ ν (fun _ ↦ γInitStrict) δ lam z₀
    (∀ k, γInitStrict (z k) ∈ Set.Ioo 0 (ν * ‖fderiv ℝ F (z k)‖⁻¹)) ∧
      Tendsto z atTop (𝓝 0) ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ zeroSet (structuredOp A F) ∧
      ∀ k : ℕ, 1 ≤ backtrackCount A F τ ν (γInitStrict (z k)) (z k) := by
  dsimp only
  have hz₀_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • euclid1Unit := by
    ext i; simp [euclid1Unit]
  let γInitStrict : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun w ↦ (1 / 2 : ℝ) * (1 + (9 / 10 : ℝ) * (w 0) ^ 2)
  have hseq := arctanExampleSeq_bounds_and_tendsto γInitStrict fun w _ _ ↦ by
    dsimp only [γInitStrict]; exact ⟨le_rfl, by nlinarith [sq_nonneg (w 0)]⟩
  rw [hz₀_eq]
  refine ⟨fun k ↦ ?_, hseq.2.1, ?_, hseq.2.2⟩
  · rw [norm_fderiv_arctanExampleOp, inv_inv]
    have hsq : 0 < ((curvatureEGSeq (ofFun 0) arctanExampleOp (1 / 2) (1 / 2)
        (fun _ ↦ γInitStrict) (fun _ ↦ 0) (fun _ ↦ 1) ((1 / 2 : ℝ) • euclid1Unit) k) 0) ^ 2 :=
      sq_pos_of_pos (hseq.1 k).1
    dsimp only [γInitStrict]; exact ⟨by positivity, by nlinarith⟩
  · rw [zeroSet_structuredOp_arctanExampleOp]; exact Set.mem_singleton 0

end BoundaryCounterexamples

end Papers.arxiv_2302_09831

end
