module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun,
   "A new subspace minimization conjugate gradient method for unconstrained minimization",
   arXiv:2303.13345, https://arxiv.org/abs/2303.13345. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Core Definitions for the Projected Subspace Minimization CG Method

Core definitions, search directions, adaptive scaling rules, improved Wolfe line search, and
standing assumptions from Liu–Ni–Liu–Sun (arXiv:2303.13345v1).

## Main declarations

- `Papers.arxiv_2303_13345.TauChoice`: enumeration of the three scaling choices
  `τ_k^B`, `τ_k^H`, and `τ_k^(1) = 1` (equation (2.8)).
- `Papers.arxiv_2303_13345.smcgPSDir`: scaled Perry–Shanno memoryless BFGS search direction
  (`d_k^{PS}`, equation (2.1)).
- `Papers.arxiv_2303_13345.smcgOmegaBar`, `smcgDelta`, `smcgU`, `smcgV`, `smcgUAlt`, `smcgVAlt`:
  collinearity ratio `ω̄_k` (equation (2.2)), Gram determinant `Δ_k`, and
  projected direction coefficients (equations (2.5), (2.6), (2.7)).
- `Papers.arxiv_2303_13345.smcgDir0`, `smcgDir1`, `smcgDir2`:
  bare projected direction (equation (2.4)), safeguarded untruncated direction
  (equation (2.13)), and truncated restarted direction (equation (2.35)).
- `Papers.arxiv_2303_13345.smcgTruncL`, `smcgEta`, `smcgVBar`, `smcgRestartCond`:
  truncation bound `η_k` (equations (2.31), (2.32)) and restart rule
  (equation (2.33)).
- `Papers.arxiv_2303_13345.smcgTau`, `smcgAdaptiveTau`, `smcgAlpha0`, `smcgBarAlpha0`:
  scaling parameter (equation (2.8)), adaptive choice, and initial stepsize.
- `Papers.arxiv_2303_13345.IsImprovedWolfeStep`, `smcgLevelSet`, `IsSMCGAssumption`:
  improved Wolfe line search, enlarged sublevel set, and standing Assumption 2.1.

## Source correspondence

Read against `ProSMCG.tex` (arXiv:2303.13345v1):
- equations (1.1), (2.1)–(2.8), (2.13), Assumption 2.1, equations (2.15), (2.31)–(2.35),
  adaptive scaling, initial stepsize, improved Wolfe line search, and Algorithm 1 restart ratios.
-/

namespace Papers.arxiv_2303_13345

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

section TauEnum

@[expose] public section

/-- Three candidate scaling parameters `\tau_k^B`, `\tau_k^H`, and `\tau_k^(1) = 1`
in `\eqref{eq:sometauk}`. -/
inductive TauChoice : Type
  | tauB
  | tauH
  | tauOne
  deriving DecidableEq, Repr

end

end TauEnum

public section

section LevelSetDefs

variable {E : Type*}

/-- Enlarged level set `\mathcal{L}` from `Assumption` (ii) (`ProSMCG.tex:421`). -/
noncomputable def smcgLevelSet (f : E → ℝ) (x₀ : E) (ηBar : ℕ → ℝ) : Set E :=
  {x : E | f x ≤ f x₀ + ∑' k : ℕ, ηBar k}

/-- Definitional unfolding of `smcgLevelSet`. -/
theorem smcgLevelSet_def (f : E → ℝ) (x₀ : E) (ηBar : ℕ → ℝ) :
    smcgLevelSet f x₀ ηBar = {x : E | f x ≤ f x₀ + ∑' k : ℕ, ηBar k} := by rfl

@[simp]
theorem mem_smcgLevelSet_iff (f : E → ℝ) (x₀ : E) (ηBar : ℕ → ℝ) (x : E) :
    x ∈ smcgLevelSet f x₀ ηBar ↔ f x ≤ f x₀ + ∑' k : ℕ, ηBar k := Iff.rfl

end LevelSetDefs

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaled Perry–Shanno memoryless BFGS search direction `d_k^{PS}` (`\eqref{eq:d(PS)}`). -/
noncomputable def smcgPSDir (g s y : E) (τ : ℝ) : E :=
  -g + (⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ - (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ) * (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ)) • s +
    (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ) • y

/-- Definitional unfolding of `smcgPSDir`. -/
theorem smcgPSDir_def (g s y : E) (τ : ℝ) :
    smcgPSDir g s y τ =
      -g + (⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ - (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ) * (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ)) • s +
        (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ) • y := by rfl

/-- Collinearity measure `\overline{ω}_k = ⟪g, s⟫^2 / (‖g‖^2 ‖s‖^2)` (`\eqref{eq:wkparalel}`). -/
noncomputable def smcgOmegaBar (g s : E) : ℝ :=
  ⟪g, s⟫_ℝ ^ 2 / (‖g‖ ^ 2 * ‖s‖ ^ 2)

/-- Definitional unfolding of `smcgOmegaBar`. -/
theorem smcgOmegaBar_def (g s : E) :
    smcgOmegaBar g s = ⟪g, s⟫_ℝ ^ 2 / (‖g‖ ^ 2 * ‖s‖ ^ 2) := by rfl

/-- Nonnegativity of `smcgOmegaBar`. -/
theorem smcgOmegaBar_nonneg (g s : E) : 0 ≤ smcgOmegaBar g s := by
  rw [smcgOmegaBar_def]
  positivity

/-- Cauchy–Schwarz upper bound `smcgOmegaBar g s ≤ 1`. -/
theorem smcgOmegaBar_le_one (g s : E) : smcgOmegaBar g s ≤ 1 := by
  rw [smcgOmegaBar_def]
  by_cases hden : ‖g‖ ^ 2 * ‖s‖ ^ 2 = 0
  · simp [hden]
  · have hpos : 0 < ‖g‖ ^ 2 * ‖s‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    have hcs := abs_real_inner_le_norm g s
    have hsq : ⟪g, s⟫_ℝ ^ 2 ≤ (‖g‖ * ‖s‖) ^ 2 := by
      rw [← sq_abs ⟪g, s⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc ⟪g, s⟫_ℝ ^ 2 ≤ (‖g‖ * ‖s‖) ^ 2 := hsq
      _ = ‖g‖ ^ 2 * ‖s‖ ^ 2 := by ring

/-- Gram determinant `Δ_k = ‖g‖^2 ‖s‖^2 - ⟪g, s⟫^2`. -/
noncomputable def smcgDelta (g s : E) : ℝ :=
  ‖g‖ ^ 2 * ‖s‖ ^ 2 - ⟪g, s⟫_ℝ ^ 2

/-- Definitional unfolding of `smcgDelta`. -/
theorem smcgDelta_def (g s : E) :
    smcgDelta g s = ‖g‖ ^ 2 * ‖s‖ ^ 2 - ⟪g, s⟫_ℝ ^ 2 := by rfl

/-- Nonnegativity of `smcgDelta`. -/
theorem smcgDelta_nonneg (g s : E) : 0 ≤ smcgDelta g s := by
  rw [smcgDelta_def]
  have hcs := abs_real_inner_le_norm g s
  have hsq : ⟪g, s⟫_ℝ ^ 2 ≤ (‖g‖ * ‖s‖) ^ 2 := by
    rw [← sq_abs ⟪g, s⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  nlinarith

/-- Coefficient `u_k` in the projected search direction (`\eqref{eq:uk1}`). -/
noncomputable def smcgU (g s y : E) : ℝ :=
  -1 + ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ / (⟪s, y⟫_ℝ * ‖g‖ ^ 2) -
    (‖g‖ ^ 2 * ⟪g, s⟫_ℝ ^ 2 - ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ ^ 3 / ⟪s, y⟫_ℝ) /
      (‖g‖ ^ 2 * smcgDelta g s)

/-- Definitional unfolding of `smcgU`. -/
theorem smcgU_def (g s y : E) :
    smcgU g s y =
      -1 + ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ / (⟪s, y⟫_ℝ * ‖g‖ ^ 2) -
        (‖g‖ ^ 2 * ⟪g, s⟫_ℝ ^ 2 - ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ ^ 3 / ⟪s, y⟫_ℝ) /
          (‖g‖ ^ 2 * smcgDelta g s) := by rfl

/-- Coefficient `v_k` in the projected search direction (`\eqref{eq:vk1}`). -/
noncomputable def smcgV (g s y : E) (τ : ℝ) : ℝ :=
  ⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ +
    (‖g‖ ^ 2 * ⟪g, s⟫_ℝ - ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ ^ 2 / ⟪s, y⟫_ℝ) / smcgDelta g s -
    (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ) * (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ)

/-- Definitional unfolding of `smcgV`. -/
theorem smcgV_def (g s y : E) (τ : ℝ) :
    smcgV g s y τ =
      ⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ +
        (‖g‖ ^ 2 * ⟪g, s⟫_ℝ - ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ ^ 2 / ⟪s, y⟫_ℝ) / smcgDelta g s -
        (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ) * (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ) := by rfl

/-- Alternative form of `u_k` (`\eqref{eq:newukvk}`). -/
noncomputable def smcgUAlt (g s y : E) : ℝ :=
  (1 / (1 - smcgOmegaBar g s)) * (-1 + ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ / (⟪s, y⟫_ℝ * ‖g‖ ^ 2))

/-- Definitional unfolding of `smcgUAlt`. -/
theorem smcgUAlt_def (g s y : E) :
    smcgUAlt g s y =
      (1 / (1 - smcgOmegaBar g s)) * (-1 + ⟪g, y⟫_ℝ * ⟪g, s⟫_ℝ / (⟪s, y⟫_ℝ * ‖g‖ ^ 2)) := by rfl

/-- Alternative form of `v_k` (`\eqref{eq:newukvk}`). -/
noncomputable def smcgVAlt (g s y : E) (τ : ℝ) : ℝ :=
  ((1 - 2 * smcgOmegaBar g s) / (1 - smcgOmegaBar g s)) * (⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ) -
    (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ - ⟪s, y⟫_ℝ / ((1 - smcgOmegaBar g s) * ‖s‖ ^ 2)) *
      (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ)

/-- Definitional unfolding of `smcgVAlt`. -/
theorem smcgVAlt_def (g s y : E) (τ : ℝ) :
    smcgVAlt g s y τ =
      ((1 - 2 * smcgOmegaBar g s) / (1 - smcgOmegaBar g s)) * (⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ) -
        (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ - ⟪s, y⟫_ℝ / ((1 - smcgOmegaBar g s) * ‖s‖ ^ 2)) *
          (⟪g, s⟫_ℝ / ⟪s, y⟫_ℝ) := by rfl

/-- Bare projected search direction `d_k = u_k g + v_k s` (`\eqref{eq:direction0}`). -/
noncomputable def smcgDir0 (g s y : E) (τ : ℝ) : E :=
  smcgU g s y • g + smcgV g s y τ • s

/-- Definitional unfolding of `smcgDir0`. -/
theorem smcgDir0_def (g s y : E) (τ : ℝ) :
    smcgDir0 g s y τ = smcgU g s y • g + smcgV g s y τ • s := by rfl

/-- Candidate scaling parameter `\tau_k \in \{\tau_k^B, \tau_k^H, 1\}` (`\eqref{eq:sometauk}`). -/
noncomputable def smcgTau (s y : E) : TauChoice → ℝ
  | TauChoice.tauB => ⟪s, y⟫_ℝ / ‖s‖ ^ 2
  | TauChoice.tauH => ‖y‖ ^ 2 / ⟪s, y⟫_ℝ
  | TauChoice.tauOne => 1

/-- Definitional unfolding of `smcgTau` on `TauChoice.tauB`. -/
@[simp]
theorem smcgTau_tauB (s y : E) : smcgTau s y TauChoice.tauB = ⟪s, y⟫_ℝ / ‖s‖ ^ 2 := by rfl

/-- Definitional unfolding of `smcgTau` on `TauChoice.tauH`. -/
@[simp]
theorem smcgTau_tauH (s y : E) : smcgTau s y TauChoice.tauH = ‖y‖ ^ 2 / ⟪s, y⟫_ℝ := by rfl

/-- Definitional unfolding of `smcgTau` on `TauChoice.tauOne`. -/
@[simp]
theorem smcgTau_tauOne (s y : E) : smcgTau s y TauChoice.tauOne = 1 := by rfl

/-- Positivity of `smcgTau s y choice` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem smcgTau_pos {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) (choice : TauChoice) :
    0 < smcgTau s y choice := by
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, inner_zero_left] at hsy
    exact lt_irrefl 0 hsy
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, inner_zero_right] at hsy
    exact lt_irrefl 0 hsy
  cases choice with
  | tauB => exact div_pos hsy (sq_pos_of_pos (norm_pos_iff.mpr hs_ne))
  | tauH => exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)) hsy
  | tauOne => exact zero_lt_one

/-- Safeguarded untruncated search direction (`\eqref{eq:direction1}`). -/
noncomputable def smcgDir1 (k : ℕ) (g s y : E) (τ ξ₁ : ℝ) : E :=
  if k = 0 ∨ ξ₁ < smcgOmegaBar g s then -g else smcgDir0 g s y τ

/-- Definitional unfolding of `smcgDir1`. -/
theorem smcgDir1_def (k : ℕ) (g s y : E) (τ ξ₁ : ℝ) :
    smcgDir1 k g s y τ ξ₁ =
      if k = 0 ∨ ξ₁ < smcgOmegaBar g s then -g else smcgDir0 g s y τ := by rfl

@[simp]
theorem smcgDir1_zero (g s y : E) (τ ξ₁ : ℝ) :
    smcgDir1 0 g s y τ ξ₁ = -g := by
  simp [smcgDir1_def]

/-- Auxiliary quantities `p_k` and `γ_k` (`\eqref{eq:pkandgammak}`). -/
noncomputable def smcgP (s y : E) : ℝ :=
  ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2

/-- Definitional unfolding of `smcgP`. -/
theorem smcgP_def (s y : E) :
    smcgP s y = ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 := by rfl

/-- Auxiliary quantity `γ_k = τ_k * ‖s‖^2 / ⟪s, y⟫_ℝ` (`\eqref{eq:pkandgammak}`). -/
noncomputable def smcgGamma (s y : E) (τ : ℝ) : ℝ :=
  τ * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ

/-- Definitional unfolding of `smcgGamma`. -/
theorem smcgGamma_def (s y : E) (τ : ℝ) :
    smcgGamma s y τ = τ * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ := by rfl

/-- Lower bound `1 ≤ smcgP s y` from Cauchy–Schwarz when `⟪s, y⟫_ℝ ≠ 0`. -/
theorem one_le_smcgP {s y : E} (hsy : ⟪s, y⟫_ℝ ≠ 0) : 1 ≤ smcgP s y := by
  rw [smcgP_def, one_le_div (sq_pos_of_ne_zero hsy)]
  have hcs := abs_real_inner_le_norm s y
  have hsq : ⟪s, y⟫_ℝ ^ 2 ≤ (‖s‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs ⟪s, y⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  nlinarith

/-- Truncation factor `l_k` (`\eqref{eq:etakk}`). -/
noncomputable def smcgTruncL (g s y : E) (ξ₂ ξbar₂ ξbbar₂ : ℝ) : ℝ :=
  if ⟪g, s⟫_ℝ ≤ 0 then ξ₂
  else min (max ξbbar₂ (-1 + (1 + smcgU g s y) / smcgOmegaBar g s)) ξbar₂

/-- Definitional unfolding of `smcgTruncL`. -/
theorem smcgTruncL_def (g s y : E) (ξ₂ ξbar₂ ξbbar₂ : ℝ) :
    smcgTruncL g s y ξ₂ ξbar₂ ξbbar₂ =
      if ⟪g, s⟫_ℝ ≤ 0 then ξ₂
      else min (max ξbbar₂ (-1 + (1 + smcgU g s y) / smcgOmegaBar g s)) ξbar₂ := by rfl

/-- Truncation lower bound `η_k` on `v_k` (`\eqref{eq:etakk}`). -/
noncomputable def smcgEta (g s y : E) (ξ₂ ξbar₂ ξbbar₂ : ℝ) : ℝ :=
  -smcgTruncL g s y ξ₂ ξbar₂ ξbbar₂ * (|⟪g, s⟫_ℝ| / ‖s‖ ^ 2)

/-- Definitional unfolding of `smcgEta`. -/
theorem smcgEta_def (g s y : E) (ξ₂ ξbar₂ ξbbar₂ : ℝ) :
    smcgEta g s y ξ₂ ξbar₂ ξbbar₂ =
      -smcgTruncL g s y ξ₂ ξbar₂ ξbbar₂ * (|⟪g, s⟫_ℝ| / ‖s‖ ^ 2) := by rfl

/-- Truncated coefficient `\bar{v}_k = max v_k η_k` (`\eqref{eq:Tru-vketak}`). -/
noncomputable def smcgVBar (g s y : E) (τ ξ₂ ξbar₂ ξbbar₂ : ℝ) : ℝ :=
  max (smcgV g s y τ) (smcgEta g s y ξ₂ ξbar₂ ξbbar₂)

/-- Definitional unfolding of `smcgVBar`. -/
theorem smcgVBar_def (g s y : E) (τ ξ₂ ξbar₂ ξbbar₂ : ℝ) :
    smcgVBar g s y τ ξ₂ ξbar₂ ξbbar₂ =
      max (smcgV g s y τ) (smcgEta g s y ξ₂ ξbar₂ ξbbar₂) := by rfl

/-- Powell-style restart condition `-η₁ ‖g_k‖^2 ≤ ⟪g_k, g_{k-1}⟫_ℝ ≤ η₂ ‖g_k‖^2`
(`\eqref{eq:restart1}`). -/
def smcgRestartCond (g gPrev : E) (η₁ η₂ : ℝ) : Prop :=
  -η₁ * ‖g‖ ^ 2 ≤ ⟪g, gPrev⟫_ℝ ∧ ⟪g, gPrev⟫_ℝ ≤ η₂ * ‖g‖ ^ 2

/-- Definitional unfolding of `smcgRestartCond`. -/
theorem smcgRestartCond_def (g gPrev : E) (η₁ η₂ : ℝ) :
    smcgRestartCond g gPrev η₁ η₂ =
      (-η₁ * ‖g‖ ^ 2 ≤ ⟪g, gPrev⟫_ℝ ∧ ⟪g, gPrev⟫_ℝ ≤ η₂ * ‖g‖ ^ 2) := by rfl

@[simp]
theorem smcgRestartCond_iff (g gPrev : E) (η₁ η₂ : ℝ) :
    smcgRestartCond g gPrev η₁ η₂ ↔
      -η₁ * ‖g‖ ^ 2 ≤ ⟪g, gPrev⟫_ℝ ∧ ⟪g, gPrev⟫_ℝ ≤ η₂ * ‖g‖ ^ 2 := Iff.rfl

/-- Truncated and restarted subspace minimization search direction (`\eqref{eq:Truconditon2}`). -/
noncomputable def smcgDir2 (k : ℕ) (g gPrev s y : E) (τ ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ : ℝ) : E :=
  by
    classical
    exact if k = 0 ∨ ξ₁ < smcgOmegaBar g s ∨ smcgRestartCond g gPrev η₁ η₂ then -g
      else smcgU g s y • g + smcgVBar g s y τ ξ₂ ξbar₂ ξbbar₂ • s

/-- Definitional unfolding of `smcgDir2`. -/
theorem smcgDir2_def (k : ℕ) (g gPrev s y : E) (τ ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ : ℝ) :
    smcgDir2 k g gPrev s y τ ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ =
      by
        classical
        exact if k = 0 ∨ ξ₁ < smcgOmegaBar g s ∨ smcgRestartCond g gPrev η₁ η₂ then -g
          else smcgU g s y • g + smcgVBar g s y τ ξ₂ ξbar₂ ξbbar₂ • s := by
  classical
  rfl

@[simp]
theorem smcgDir2_zero (g gPrev s y : E) (τ ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ : ℝ) :
    smcgDir2 0 g gPrev s y τ ξ₁ ξ₂ ξbar₂ ξbbar₂ η₁ η₂ = -g := by
  classical
  simp [smcgDir2_def]

/-- Curvature-ratio bounds implied by `smcgRestartCond` (`\eqref{eq:gy>0}`). -/
theorem smcgRestartCond_gy_bounds {g gPrev : E} {η₁ η₂ : ℝ} (hg : g ≠ 0)
    (hr : smcgRestartCond g gPrev η₁ η₂) :
    1 - η₂ ≤ ⟪g, g - gPrev⟫_ℝ / ‖g‖ ^ 2 ∧ ⟪g, g - gPrev⟫_ℝ / ‖g‖ ^ 2 ≤ 1 + η₁ := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hgy : ⟪g, g - gPrev⟫_ℝ = ‖g‖ ^ 2 - ⟪g, gPrev⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hgy, le_div_iff₀ hg2, div_le_iff₀ hg2]
  constructor <;> nlinarith [hr.1, hr.2]

/-- Quadratic-closeness ratio `μ_k` (`\eqref{eq:QuadraticUk}`). -/
noncomputable def smcgQuadRatio (fPrev fCurr : ℝ) (gCurr sPrev yPrev : E) : ℝ :=
  |2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ) / ⟪sPrev, yPrev⟫_ℝ - 1|

/-- Definitional unfolding of `smcgQuadRatio`. -/
theorem smcgQuadRatio_def (fPrev fCurr : ℝ) (gCurr sPrev yPrev : E) :
    smcgQuadRatio fPrev fCurr gCurr sPrev yPrev =
      |2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ) / ⟪sPrev, yPrev⟫_ℝ - 1| := by rfl

/-- Adaptive scaling factor `\tau_k` (`\eqref{eq:Trutauk}`, `\eqref{eq:judgequa2}`,
`\eqref{eq:TauCon}`). -/
noncomputable def smcgAdaptiveTau (μCurr μPrev : ℝ) (gCurr sPrev yPrev : E)
    (ξ₃ ξ₄ ξ₅ ξ₆ : ℝ) : ℝ :=
  if (μCurr ≤ ξ₃ ∨ max μCurr μPrev ≤ ξ₄) ∧
      (‖gCurr‖ ^ 2 ≤ ξ₆ ∨ (ξ₆ < ‖gCurr‖ ^ 2 ∧ ‖sPrev‖ ^ 2 ≤ ξ₅))
  then 1
  else smcgTau sPrev yPrev TauChoice.tauB

/-- Definitional unfolding of `smcgAdaptiveTau`. -/
theorem smcgAdaptiveTau_def (μCurr μPrev : ℝ) (gCurr sPrev yPrev : E) (ξ₃ ξ₄ ξ₅ ξ₆ : ℝ) :
    smcgAdaptiveTau μCurr μPrev gCurr sPrev yPrev ξ₃ ξ₄ ξ₅ ξ₆ =
      if (μCurr ≤ ξ₃ ∨ max μCurr μPrev ≤ ξ₄) ∧
          (‖gCurr‖ ^ 2 ≤ ξ₆ ∨ (ξ₆ < ‖gCurr‖ ^ 2 ∧ ‖sPrev‖ ^ 2 ≤ ξ₅))
      then 1
      else smcgTau sPrev yPrev TauChoice.tauB := by rfl

/-- Initial step size `\alpha_k^{(0)}` (`\eqref{eq:alpha0}`). -/
noncomputable def smcgAlpha0 (φ αPrev fCurr fPrev : ℝ) (gCurr dCurr : E) : ℝ :=
  max (φ * αPrev) (-2 * |fCurr - fPrev| / ⟪gCurr, dCurr⟫_ℝ)

/-- Definitional unfolding of `smcgAlpha0`. -/
theorem smcgAlpha0_def (φ αPrev fCurr fPrev : ℝ) (gCurr dCurr : E) :
    smcgAlpha0 φ αPrev fCurr fPrev gCurr dCurr =
      max (φ * αPrev) (-2 * |fCurr - fPrev| / ⟪gCurr, dCurr⟫_ℝ) := by rfl

/-- Safeguarded initial step size `\bar{α}_k^{(0)}` (`ProSMCG.tex:795-798`). -/
noncomputable def smcgBarAlpha0 (φ αPrev fCurr fPrev : ℝ) (gCurr dCurr : E) : ℝ :=
  by
    classical
    exact if dCurr = -gCurr then smcgAlpha0 φ αPrev fCurr fPrev gCurr dCurr
      else min 1 (smcgAlpha0 φ αPrev fCurr fPrev gCurr dCurr)

/-- Definitional unfolding of `smcgBarAlpha0`. -/
theorem smcgBarAlpha0_def (φ αPrev fCurr fPrev : ℝ) (gCurr dCurr : E) :
    smcgBarAlpha0 φ αPrev fCurr fPrev gCurr dCurr =
      by
        classical
        exact if dCurr = -gCurr then smcgAlpha0 φ αPrev fCurr fPrev gCurr dCurr
          else min 1 (smcgAlpha0 φ αPrev fCurr fPrev gCurr dCurr) := by
  classical
  rfl

/-- Improved Wolfe line-search conditions of Dai–Kou (`\eqref{eq:Daiimprlinsear1}` and
`\eqref{eq:Daiimprlinsear2}`). -/
def IsImprovedWolfeStep (f : E → ℝ) (g : E → E) (x d : E)
    (α ε δ σ ηBar : ℝ) : Prop :=
  0 < α ∧
    f (x + α • d) ≤ f x + min (ε * |f x|) (δ * α * ⟪g x, d⟫_ℝ + ηBar) ∧
    σ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + α • d), d⟫_ℝ

/-- Definitional unfolding of `IsImprovedWolfeStep`. -/
theorem isImprovedWolfeStep_def (f : E → ℝ) (g : E → E) (x d : E)
    (α ε δ σ ηBar : ℝ) :
    IsImprovedWolfeStep f g x d α ε δ σ ηBar =
      (0 < α ∧
        f (x + α • d) ≤ f x + min (ε * |f x|) (δ * α * ⟪g x, d⟫_ℝ + ηBar) ∧
        σ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + α • d), d⟫_ℝ) := by rfl

@[simp]
theorem isImprovedWolfeStep_iff (f : E → ℝ) (g : E → E) (x d : E)
    (α ε δ σ ηBar : ℝ) :
    IsImprovedWolfeStep f g x d α ε δ σ ηBar ↔
      0 < α ∧
        f (x + α • d) ≤ f x + min (ε * |f x|) (δ * α * ⟪g x, d⟫_ℝ + ηBar) ∧
        σ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + α • d), d⟫_ℝ := Iff.rfl

/-- Standing assumption `\label{Assumption}` (`ProSMCG.tex:419-426`):
(i) `f` is `C¹`;
(ii) `smcgLevelSet f x₀ ηBar` is bounded with `∑' k, ηBar k < +∞` (and `0 < ηBar k`);
(iii) `g` is the gradient of `f` and is globally `L`-Lipschitz with `0 < L`. -/
def IsSMCGAssumption (f : E → ℝ) (g : E → E) (x₀ : E) (ηBar : ℕ → ℝ) (L : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    (∀ k, 0 < ηBar k) ∧ Summable ηBar ∧ Bornology.IsBounded (smcgLevelSet f x₀ ηBar) ∧
    0 < L ∧ TauCeti.HasLipschitzGrad L f g

/-- Definitional unfolding of `IsSMCGAssumption`. -/
theorem isSMCGAssumption_def (f : E → ℝ) (g : E → E) (x₀ : E) (ηBar : ℕ → ℝ) (L : ℝ) :
    IsSMCGAssumption f g x₀ ηBar L =
      (ContDiff ℝ 1 f ∧
        (∀ k, 0 < ηBar k) ∧ Summable ηBar ∧ Bornology.IsBounded (smcgLevelSet f x₀ ηBar) ∧
        0 < L ∧ TauCeti.HasLipschitzGrad L f g) := by rfl

@[simp]
theorem isSMCGAssumption_iff (f : E → ℝ) (g : E → E) (x₀ : E) (ηBar : ℕ → ℝ) (L : ℝ) :
    IsSMCGAssumption f g x₀ ηBar L ↔
      ContDiff ℝ 1 f ∧
        (∀ k, 0 < ηBar k) ∧ Summable ηBar ∧ Bornology.IsBounded (smcgLevelSet f x₀ ηBar) ∧
        0 < L ∧ TauCeti.HasLipschitzGrad L f g := Iff.rfl

/-- Restart ratio `r_{k-1}` in Step 4 of Algorithm 1 (`\eqref{eq:restartPara}`). -/
noncomputable def smcgRestartR (fPrev fCurr : ℝ) (gPrev gCurr sPrev : E) : ℝ :=
  2 * (fCurr - fPrev) / ⟪gCurr + gPrev, sPrev⟫_ℝ - 1

/-- Definitional unfolding of `smcgRestartR`. -/
theorem smcgRestartR_def (fPrev fCurr : ℝ) (gPrev gCurr sPrev : E) :
    smcgRestartR fPrev fCurr gPrev gCurr sPrev =
      2 * (fCurr - fPrev) / ⟪gCurr + gPrev, sPrev⟫_ℝ - 1 := by rfl

/-- Auxiliary restart residual `\bar{r}_{k-1}` (`\eqref{eq:restartPara}`). -/
noncomputable def smcgRestartRBar (fPrev fCurr : ℝ) (gCurr sPrev sCurr : E) : ℝ :=
  fCurr - fPrev - (1 / 2 : ℝ) * (⟪gCurr, sPrev⟫_ℝ + ⟪gCurr, sCurr⟫_ℝ)

/-- Definitional unfolding of `smcgRestartRBar`. -/
theorem smcgRestartRBar_def (fPrev fCurr : ℝ) (gCurr sPrev sCurr : E) :
    smcgRestartRBar fPrev fCurr gCurr sPrev sCurr =
      fCurr - fPrev - (1 / 2 : ℝ) * (⟪gCurr, sPrev⟫_ℝ + ⟪gCurr, sCurr⟫_ℝ) := by rfl

/-- Every iterate generated by `x (k + 1) = x k + α k • d k` under improved Wolfe steps along
descent directions (`⟪g (x k), d k⟫_ℝ ≤ 0`) stays inside `smcgLevelSet f (x 0) ηBar`. -/
theorem mem_smcgLevelSet_of_improvedWolfe {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {α ηBar : ℕ → ℝ} {ε δ σ : ℝ}
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hδ : 0 ≤ δ) (hηnn : ∀ k, 0 ≤ ηBar k) (hηsum : Summable ηBar)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0)
    (hwolfe : ∀ k, IsImprovedWolfeStep f g (x k) (d k) (α k) ε δ σ (ηBar k)) :
    ∀ k, x k ∈ smcgLevelSet f (x 0) ηBar := by
  intro k
  rw [mem_smcgLevelSet_iff]
  have hdiff : ∀ j, f (x (j + 1)) ≤ f (x j) + ηBar j := fun j ↦ by
    obtain ⟨hα, harm, _⟩ := hwolfe j
    have hmin := harm.trans (add_le_add_right (min_le_right _ _) _)
    have hnp : δ * α j * ⟪g (x j), d j⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ hα.le) (hdesc j)
    rw [hstep j]
    linarith
  have htel : f (x k) ≤ f (x 0) + ∑ j ∈ Finset.range k, ηBar j := by
    induction k with
    | zero => simp
    | succ m hm =>
      rw [Finset.sum_range_succ]
      linarith [hdiff m]
  have hsum_le : ∑ j ∈ Finset.range k, ηBar j ≤ ∑' j : ℕ, ηBar j :=
    hηsum.sum_le_tsum (Finset.range k) (fun j _ ↦ hηnn j)
  linarith

end InnerProductDefs

end

end Papers.arxiv_2303_13345
