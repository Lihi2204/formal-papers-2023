module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Rastegaev, "On the sufficient
   conditions for the S-shaped Buckley--Leverett function", arXiv:2303.16803,
   https://arxiv.org/abs/2303.16803. Original paper copyright (c) 2023 Nikita Rastegaev,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.BuckleyLeverett
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2303_16803.Defs
public import Papers.arxiv_2303_16803.SufficientConditions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relative Mobility Models and S-Shaped Fractional Flow

This module formalizes Appendix B (`\label{ap:B}`) of Nikita Rastegaev, "On the sufficient
conditions for the S-shaped Buckley--Leverett function" (`arXiv:2303.16803`):

- Appendix B.1 (Modified Brooks--Corey power-law mobilities): S-shapedness of the fractional
  flow for $m_a(s) = A s^a$ and $m_b(s) = B s^b$ ($A, B > 0$, $a, b > 1$).
- Appendix B.2 (Brooks--Corey, Corey, and Chen et al. mobilities): positivity, strict
  monotonicity, and condition `(C4*)` for $n_\alpha(s) = 1 - (1 - s)^\alpha$ ($\alpha > 1$);
  blow-up of $m_b''(s)$ to $-\infty$ as $s \to 1^-$ and failure of `(C3)` / `IsConvexMobility`
  for $1 < \alpha < 2$ ($\lambda > 2$); strict positivity of $m_b''$ on $(0, 1)$,
  `IsConvexMobility`, and strict convexity on $[0, 1]$ for $m_b(s) = s^\eta (1 - (1 - s)^\alpha)$
  ($\eta, \alpha \ge 2$); membership in $\mathcal{M}$ for $\alpha = 2, \eta \ge 2$ and for
  $(\eta, \alpha) = (3, 3)$; counterexample showing $m_b \notin \mathcal{M}$ at
  $(\eta, \alpha) = (2, 3)$; S-shapedness for the $\lambda = 2$ ($\alpha = 2$) family and
  Corey's case $(\eta, \alpha) = (2, 2)$; and the canonical `ConservationLaw.IsSShapedFlow`
  bridge corollary for Corey's model.
- Appendix B.3 (Chierici exponential mobility, $M = 1$, $A > 0$, $B > 2$): $C^\infty$
  representation via `expNegInvGlue`, membership in $\mathcal{M}$, and S-shapedness of the
  associated fractional flow function.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2303.16803»`:

- `Papers.«arxiv-2303.16803».isSShaped_modifiedBrooksCorey`.
- `Papers.«arxiv-2303.16803».brooksCoreyBracket`,
  `Papers.«arxiv-2303.16803».brooksCoreyBracket_def`,
  `Papers.«arxiv-2303.16803».brooksCoreyBracket_zero`,
  `Papers.«arxiv-2303.16803».brooksCoreyBracket_one`,
  `Papers.«arxiv-2303.16803».brooksCoreyBracket_pos`,
  `Papers.«arxiv-2303.16803».strictMonoOn_brooksCoreyBracket`,
  `Papers.«arxiv-2303.16803».hasC4Star_brooksCoreyBracket`.
- `Papers.«arxiv-2303.16803».brooksCoreyOil`, `Papers.«arxiv-2303.16803».brooksCoreyOil_def`,
  `Papers.«arxiv-2303.16803».brooksCoreyOil_zero`,
  `Papers.«arxiv-2303.16803».exists_deriv_deriv_brooksCoreyOil_neg_of_Ioo_one_two`,
  `Papers.«arxiv-2303.16803».not_isConvexMobility_brooksCoreyOil_of_Ioo_one_two`,
  `Papers.«arxiv-2303.16803».deriv_deriv_brooksCoreyOil_pos`,
  `Papers.«arxiv-2303.16803».isConvexMobility_brooksCoreyOil_of_two_le`,
  `Papers.«arxiv-2303.16803».strictConvexOn_brooksCoreyOil_of_two_le`,
  `Papers.«arxiv-2303.16803».isMobilityClass_brooksCoreyOil_two`,
  `Papers.«arxiv-2303.16803».isMobilityClass_brooksCoreyOil_three_three`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCoreyOil_two_three`,
  `Papers.«arxiv-2303.16803».isSShaped_brooksCorey_two`,
  `Papers.«arxiv-2303.16803».isSShaped_corey`,
  `Papers.«arxiv-2303.16803».existsUnique_isSShapedFlow_corey`.
- `Papers.«arxiv-2303.16803».chiericiMobility`,
  `Papers.«arxiv-2303.16803».chiericiMobility_def`,
  `Papers.«arxiv-2303.16803».chiericiMobility_of_nonpos`,
  `Papers.«arxiv-2303.16803».chiericiMobility_zero`,
  `Papers.«arxiv-2303.16803».chiericiMobility_of_pos`,
  `Papers.«arxiv-2303.16803».chiericiMobility_eq_expNegInvGlue`,
  `Papers.«arxiv-2303.16803».contDiff_chiericiMobility`,
  `Papers.«arxiv-2303.16803».isMobilityClass_chiericiMobility`,
  `Papers.«arxiv-2303.16803».isSShaped_chiericiMobility`.

## Source correspondence

- `main.tex`:
  - Appendix B.1 (`\label{ap:B}`): `Papers.«arxiv-2303.16803».isSShaped_modifiedBrooksCorey`.
  - Appendix B.2 (`\label{ap:B}`): `Papers.«arxiv-2303.16803».brooksCoreyBracket`,
    `Papers.«arxiv-2303.16803».brooksCoreyBracket_pos`,
    `Papers.«arxiv-2303.16803».strictMonoOn_brooksCoreyBracket`,
    `Papers.«arxiv-2303.16803».hasC4Star_brooksCoreyBracket`,
    `Papers.«arxiv-2303.16803».brooksCoreyOil`,
    `Papers.«arxiv-2303.16803».exists_deriv_deriv_brooksCoreyOil_neg_of_Ioo_one_two`,
    `Papers.«arxiv-2303.16803».not_isConvexMobility_brooksCoreyOil_of_Ioo_one_two`,
    `Papers.«arxiv-2303.16803».deriv_deriv_brooksCoreyOil_pos`,
    `Papers.«arxiv-2303.16803».isConvexMobility_brooksCoreyOil_of_two_le`,
    `Papers.«arxiv-2303.16803».strictConvexOn_brooksCoreyOil_of_two_le`,
    `Papers.«arxiv-2303.16803».isMobilityClass_brooksCoreyOil_two`,
    `Papers.«arxiv-2303.16803».isMobilityClass_brooksCoreyOil_three_three`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCoreyOil_two_three`,
    `Papers.«arxiv-2303.16803».isSShaped_brooksCorey_two`,
    `Papers.«arxiv-2303.16803».isSShaped_corey`,
    `Papers.«arxiv-2303.16803».existsUnique_isSShapedFlow_corey`.
  - Appendix B.3 (`\label{ap:B}`): `Papers.«arxiv-2303.16803».chiericiMobility`,
    `Papers.«arxiv-2303.16803».chiericiMobility_eq_expNegInvGlue`,
    `Papers.«arxiv-2303.16803».contDiff_chiericiMobility`,
    `Papers.«arxiv-2303.16803».isMobilityClass_chiericiMobility`,
    `Papers.«arxiv-2303.16803».isSShaped_chiericiMobility`.
-/

public section

namespace Papers.arxiv_2303_16803

noncomputable section

open Filter Set
open scoped Topology

/-! ### Appendix B.1: Modified Brooks--Corey power-law model -/

section ModifiedBrooksCorey

/-- For `0 < A, B` and `1 < a, b`, the modified Brooks--Corey power-law fractional flow
function `fractionalFlow (fun s ↦ A * s ^ a) (fun s ↦ B * s ^ b)` is S-shaped on `(0, 1)`. -/
theorem isSShaped_modifiedBrooksCorey {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 1 < a) (hb : 1 < b) :
    IsSShaped (fractionalFlow (fun s ↦ A * s ^ a) (fun s ↦ B * s ^ b)) :=
  isSShaped_fractionalFlow_rpow hA hB ha hb

end ModifiedBrooksCorey

/-! ### Appendix B.2: Brooks--Corey bracket factor and oil mobility -/

section BrooksCoreyBracket

private lemma hasDerivAt_one_sub_local (s : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)

/-- The Brooks--Corey bracket factor `1 - (1 - s) ^ α`. -/
def brooksCoreyBracket (α s : ℝ) : ℝ :=
  1 - (1 - s) ^ α

/-- Definitional expansion of `Papers.«arxiv-2303.16803».brooksCoreyBracket`. -/
theorem brooksCoreyBracket_def (α s : ℝ) :
    brooksCoreyBracket α s = 1 - (1 - s) ^ α := by rfl

/-- Evaluation of `brooksCoreyBracket α` at `0`. -/
@[simp, grind =]
theorem brooksCoreyBracket_zero (α : ℝ) : brooksCoreyBracket α 0 = 0 := by
  simp [brooksCoreyBracket_def]

/-- Evaluation of `brooksCoreyBracket α` at `1` when `α ≠ 0`. -/
@[simp, grind =]
theorem brooksCoreyBracket_one {α : ℝ} (hα : α ≠ 0) : brooksCoreyBracket α 1 = 1 := by
  simp [brooksCoreyBracket_def, Real.zero_rpow hα]

private lemma hasDerivAt_brooksCoreyBracket {α s : ℝ} (hs : s < 1) :
    HasDerivAt (brooksCoreyBracket α) (α * (1 - s) ^ (α - 1)) s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hr : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α) ((-1) * α * (1 - s) ^ (α - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inl h1s)
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ α) (α * (1 - s) ^ (α - 1)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub hr).congr_deriv (by ring)
  have heq : (fun y : ℝ ↦ 1 - (1 - y) ^ α) = brooksCoreyBracket α :=
    (funext (brooksCoreyBracket_def α)).symm
  rwa [heq] at hsub

private lemma hasDerivAt_deriv_brooksCoreyBracket {α s : ℝ} (hs : s < 1) :
    HasDerivAt (deriv (brooksCoreyBracket α)) (-α * (α - 1) * (1 - s) ^ (α - 2)) s := by
  have hev : deriv (brooksCoreyBracket α) =ᶠ[𝓝 s] fun y ↦ α * (1 - y) ^ (α - 1) := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact (hasDerivAt_brooksCoreyBracket hy).deriv
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hr : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (α - 1))
      ((-1) * (α - 1) * (1 - s) ^ (α - 1 - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inl h1s)
  refine ((hr.const_mul α).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

/-- For `1 < α`, `brooksCoreyBracket α` is strictly positive on `Set.Ioo (0 : ℝ) 1`. -/
theorem brooksCoreyBracket_pos {α : ℝ} (hα : 1 < α) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < brooksCoreyBracket α s := by
  intro s hs
  rw [brooksCoreyBracket_def]
  have hlt : (1 - s) ^ α < 1 :=
    Real.rpow_lt_one (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
  linarith

/-- For `1 < α`, `brooksCoreyBracket α` is strictly increasing on `Set.Ioo (0 : ℝ) 1`. -/
theorem strictMonoOn_brooksCoreyBracket {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (brooksCoreyBracket α) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [brooksCoreyBracket_def, brooksCoreyBracket_def]
  have hlt : (1 - y) ^ α < (1 - x) ^ α :=
    Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith) (by linarith)
  linarith

/-- For `1 < α`, `brooksCoreyBracket α` satisfies condition `(C4*)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hasC4Star_brooksCoreyBracket {α : ℝ} (hα : 1 < α) :
    HasC4Star (brooksCoreyBracket α) := by
  rw [hasC4Star_iff]
  have hd_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (brooksCoreyBracket α) s := by
    intro s hs
    rw [(hasDerivAt_brooksCoreyBracket hs.2).deriv]
    have hpow : 0 < (1 - s) ^ (α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
    have hα0 : 0 < α := by linarith
    positivity
  have hdd_neg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (brooksCoreyBracket α)) s < 0 := by
    intro s hs
    rw [(hasDerivAt_deriv_brooksCoreyBracket hs.2).deriv]
    have hpow : 0 < (1 - s) ^ (α - 2) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    nlinarith [mul_pos (mul_pos hα0 hα1) hpow]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun s ↦ deriv (brooksCoreyBracket α) s / brooksCoreyBracket α s)
        (Set.Ioo 0 1) := by
      have hcd : ContinuousOn (deriv (brooksCoreyBracket α)) (Set.Ioo 0 1) := by
        refine ContinuousOn.congr ?_ fun s hs ↦ (hasDerivAt_brooksCoreyBracket hs.2).deriv
        have h1 : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (α - 1)) (Set.Ioo 0 1) :=
          (continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
            Or.inl (sub_pos.mpr hs.2).ne'
        exact continuousOn_const.mul h1
      have hcn : ContinuousOn (brooksCoreyBracket α) (Set.Ioo 0 1) :=
        fun s hs ↦ (hasDerivAt_brooksCoreyBracket hs.2).continuousAt.continuousWithinAt
      exact hcd.div hcn fun s hs ↦ (brooksCoreyBracket_pos hα s hs).ne'
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hd1 : HasDerivAt (brooksCoreyBracket α) (deriv (brooksCoreyBracket α) s) s :=
      (hasDerivAt_brooksCoreyBracket hs.2).congr_deriv
        (hasDerivAt_brooksCoreyBracket hs.2).deriv.symm
    have hd2 : HasDerivAt (deriv (brooksCoreyBracket α))
        (deriv (deriv (brooksCoreyBracket α)) s) s :=
      (hasDerivAt_deriv_brooksCoreyBracket hs.2).congr_deriv
        (hasDerivAt_deriv_brooksCoreyBracket hs.2).deriv.symm
    rw [(hd2.fun_div hd1 (brooksCoreyBracket_pos hα s hs).ne').deriv]
    have hn : 0 < brooksCoreyBracket α s := brooksCoreyBracket_pos hα s hs
    have hd' : 0 < deriv (brooksCoreyBracket α) s := hd_pos s hs
    have hd'' : deriv (deriv (brooksCoreyBracket α)) s < 0 := hdd_neg s hs
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hn)
    nlinarith [sq_pos_of_pos hd']
  · have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv (brooksCoreyBracket α)) s / deriv (brooksCoreyBracket α) s =
          (1 - α) / (1 - s) := by
      intro s hs
      rw [(hasDerivAt_deriv_brooksCoreyBracket hs.2).deriv,
        (hasDerivAt_brooksCoreyBracket hs.2).deriv]
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hpow : (1 - s) ^ (α - 1) = (1 - s) ^ (α - 2) * (1 - s) := by
        conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add h1s, Real.rpow_one]
      rw [hpow]
      have hpow_ne : (1 - s) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
      have hα_ne : α ≠ 0 := by linarith
      have h1s_ne : 1 - s ≠ 0 := h1s.ne'
      field_simp
      ring
    intro x hx y hy hxy
    dsimp only
    rw [hratio x hx, hratio y hy, div_lt_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)]
    exact mul_lt_mul_of_neg_left (by linarith) (sub_neg.mpr hα)

end BrooksCoreyBracket

section BrooksCoreyOil

/-- The Brooks--Corey oil mobility `brooksCoreyOil η α s = s ^ η * (1 - (1 - s) ^ α)`. -/
def brooksCoreyOil (η α s : ℝ) : ℝ :=
  s ^ η * (1 - (1 - s) ^ α)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».brooksCoreyOil`. -/
theorem brooksCoreyOil_def (η α s : ℝ) :
    brooksCoreyOil η α s = s ^ η * (1 - (1 - s) ^ α) := by rfl

/-- Evaluation of `brooksCoreyOil η α` at `0`. -/
@[simp, grind =]
theorem brooksCoreyOil_zero (η α : ℝ) : brooksCoreyOil η α 0 = 0 := by
  simp [brooksCoreyOil_def]

private lemma hasDerivAt_brooksCoreyOil_of_mem_Ioo {η α s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (brooksCoreyOil η α)
      (η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1)) s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ η) (η * s ^ (η - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs0)
  have h2_pow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α) ((-1) * α * (1 - s) ^ (α - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inl h1s)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ α) (α * (1 - s) ^ (α - 1)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub h2_pow).congr_deriv (by ring)
  have hmul : HasDerivAt (fun y : ℝ ↦ y ^ η * (1 - (1 - y) ^ α))
      (η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1)) s :=
    (h1.fun_mul h2).congr_deriv (by ring)
  have heq : (fun y : ℝ ↦ y ^ η * (1 - (1 - y) ^ α)) = brooksCoreyOil η α :=
    (funext (brooksCoreyOil_def η α)).symm
  rwa [heq] at hmul

private lemma hasDerivAt_deriv_brooksCoreyOil_of_mem_Ioo {η α s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (brooksCoreyOil η α))
      (η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) -
        α * (α - 1) * s ^ η * (1 - s) ^ (α - 2)) s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hev : deriv (brooksCoreyOil η α) =ᶠ[𝓝 s]
      fun y ↦ η * y ^ (η - 1) * (1 - (1 - y) ^ α) + α * y ^ η * (1 - y) ^ (α - 1) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact (hasDerivAt_brooksCoreyOil_of_mem_Ioo hy).deriv
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (η - 1)) ((η - 1) * s ^ (η - 1 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs0)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α) ((-1) * α * (1 - s) ^ (α - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inl h1s)
  have hterm1 : HasDerivAt (fun y : ℝ ↦ η * y ^ (η - 1) * (1 - (1 - y) ^ α))
      (η * ((η - 1) * s ^ (η - 2)) * (1 - (1 - s) ^ α) +
        η * s ^ (η - 1) * (α * (1 - s) ^ (α - 1))) s := by
    have h := (hp1.const_mul η).fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hp2)
    refine h.congr_deriv ?_
    rw [show η - 1 - 1 = η - 2 by ring]
    ring
  have hq1 : HasDerivAt (fun y : ℝ ↦ y ^ η) (η * s ^ (η - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs0)
  have hq2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (α - 1))
      ((-1) * (α - 1) * (1 - s) ^ (α - 1 - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inl h1s)
  have hterm2 : HasDerivAt (fun y : ℝ ↦ α * y ^ η * (1 - y) ^ (α - 1))
      (α * (η * s ^ (η - 1)) * (1 - s) ^ (α - 1) +
        α * s ^ η * (-(α - 1) * (1 - s) ^ (α - 2))) s := by
    have h := (hq1.const_mul α).fun_mul hq2
    refine h.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]
    ring
  exact ((hterm1.fun_add hterm2).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma tendsto_rpow_nhdsLT_one_local (p : ℝ) :
    Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
    Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  simpa [Real.one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_rpow_nhdsLT_one_local {p : ℝ} (hp : 0 < p) :
    Tendsto (fun s : ℝ ↦ (1 - s) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc1 : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := (continuous_const.sub continuous_id).continuousAt
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
  have hc2 : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have ht : Tendsto (fun s : ℝ ↦ (1 - s) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
    hc2.tendsto.comp hsub
  simpa [Real.zero_rpow hp.ne'] using ht

/-- For `1 < η` and `α ∈ Set.Ioo (1 : ℝ) 2` (`λ > 2`), the second derivative of
`brooksCoreyOil η α` tends to `-∞` as `s → 1⁻` and in particular takes strictly negative
values on `Set.Ioo (0 : ℝ) 1`. -/
theorem exists_deriv_deriv_brooksCoreyOil_neg_of_Ioo_one_two {η α : ℝ}
    (hη : 1 < η) (hα : α ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (brooksCoreyOil η α)) s < 0 := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hη0 : 0 < η := by linarith
  have h1s_gt : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact sub_pos.mpr hs
  have hpow_top : Tendsto (fun s : ℝ ↦ (1 - s) ^ (α - 2)) (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα.2)).comp h1s_gt
  have hterm1 : Tendsto (fun s : ℝ ↦ η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α))
      (𝓝[<] (1 : ℝ)) (𝓝 (η * (η - 1))) := by
    have h := ((tendsto_rpow_nhdsLT_one_local (η - 2)).const_mul (η * (η - 1))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_sub_rpow_nhdsLT_one_local hα0))
    simpa using h
  have hterm2 : Tendsto (fun s : ℝ ↦ 2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h := ((tendsto_rpow_nhdsLT_one_local (η - 1)).const_mul (2 * η * α)).mul
      (tendsto_one_sub_rpow_nhdsLT_one_local hα1)
    simpa using h
  have hsum12 : Tendsto (fun s : ℝ ↦
      η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (η * (η - 1))) := by
    simpa using hterm1.add hterm2
  let c : ℝ := α * (α - 1) * (1 / 2 : ℝ) ^ η
  have hc_pos : 0 < c := mul_pos (mul_pos hα0 hα1) (Real.rpow_pos_of_pos (by norm_num) η)
  have hblow : Tendsto (fun s : ℝ ↦ c * (1 - s) ^ (α - 2)) (𝓝[<] (1 : ℝ)) atTop :=
    hpow_top.const_mul_atTop hc_pos
  have hev1 : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) < η * (η - 1) + 1 :=
    hsum12.eventually (gt_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), η * (η - 1) + 1 ≤ c * (1 - s) ^ (α - 2) :=
    tendsto_atTop.mp hblow (η * (η - 1) + 1)
  have hev3 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨s, hs12, hs_blow, hs_Ioo_half⟩ := (hev1.and (hev2.and hev3)).exists
  have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hs_Ioo_half.1, hs_Ioo_half.2⟩
  refine ⟨s, hs_Ioo, ?_⟩
  rw [(hasDerivAt_deriv_brooksCoreyOil_of_mem_Ioo hs_Ioo).deriv]
  have hpow_le : (1 / 2 : ℝ) ^ η ≤ s ^ η :=
    Real.rpow_le_rpow (by norm_num) hs_Ioo_half.1.le hη0.le
  have h1s_pow_pos : 0 < (1 - s) ^ (α - 2) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hs_Ioo.2) _
  have hc_le : c * (1 - s) ^ (α - 2) ≤ α * (α - 1) * s ^ η * (1 - s) ^ (α - 2) := by
    have h1 : c ≤ α * (α - 1) * s ^ η := by
      dsimp [c]
      exact mul_le_mul_of_nonneg_left hpow_le (mul_pos hα0 hα1).le
    exact mul_le_mul_of_nonneg_right h1 h1s_pow_pos.le
  linarith

/-- For `1 < η` and `α ∈ Set.Ioo (1 : ℝ) 2` (`λ > 2`), `brooksCoreyOil η α` violates condition
`(C3)` and therefore does not satisfy `IsConvexMobility`. -/
theorem not_isConvexMobility_brooksCoreyOil_of_Ioo_one_two {η α : ℝ}
    (hη : 1 < η) (hα : α ∈ Set.Ioo (1 : ℝ) 2) :
    ¬ IsConvexMobility (brooksCoreyOil η α) := by
  intro hm
  obtain ⟨s, hs, hneg⟩ := exists_deriv_deriv_brooksCoreyOil_neg_of_Ioo_one_two hη hα
  exact not_lt_of_gt (hm.deriv_deriv_pos_of_mem_Ioo hs) hneg

private lemma hasDerivAt_brooksCoreyOil_global {η α : ℝ} (hη : 1 ≤ η) (hα : 1 ≤ α) (s : ℝ) :
    HasDerivAt (brooksCoreyOil η α)
      (η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1)) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ η) (η * s ^ (η - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inr hη)
  have h2_pow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α) ((-1) * α * (1 - s) ^ (α - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inr hα)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ α) (α * (1 - s) ^ (α - 1)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub h2_pow).congr_deriv (by ring)
  have hmul : HasDerivAt (fun y : ℝ ↦ y ^ η * (1 - (1 - y) ^ α))
      (η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1)) s :=
    (h1.fun_mul h2).congr_deriv (by ring)
  have heq : (fun y : ℝ ↦ y ^ η * (1 - (1 - y) ^ α)) = brooksCoreyOil η α :=
    (funext (brooksCoreyOil_def η α)).symm
  rwa [heq] at hmul

private lemma hasDerivAt_deriv_brooksCoreyOil_global {η α : ℝ}
    (hη : 2 ≤ η) (hα : 2 ≤ α) (s : ℝ) :
    HasDerivAt (deriv (brooksCoreyOil η α))
      (η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) -
        α * (α - 1) * s ^ η * (1 - s) ^ (α - 2)) s := by
  have heq_d : deriv (brooksCoreyOil η α) =
      fun y ↦ η * y ^ (η - 1) * (1 - (1 - y) ^ α) + α * y ^ η * (1 - y) ^ (α - 1) := by
    ext y
    exact (hasDerivAt_brooksCoreyOil_global (by linarith) (by linarith) y).deriv
  have hη1 : 1 ≤ η - 1 := by linarith
  have hα1 : 1 ≤ α - 1 := by linarith
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (η - 1)) ((η - 1) * s ^ (η - 1 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inr hη1)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ α) ((-1) * α * (1 - s) ^ (α - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inr (by linarith))
  have hterm1 : HasDerivAt (fun y : ℝ ↦ η * y ^ (η - 1) * (1 - (1 - y) ^ α))
      (η * ((η - 1) * s ^ (η - 2)) * (1 - (1 - s) ^ α) +
        η * s ^ (η - 1) * (α * (1 - s) ^ (α - 1))) s := by
    have h := (hp1.const_mul η).fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hp2)
    refine h.congr_deriv ?_
    rw [show η - 1 - 1 = η - 2 by ring]
    ring
  have hq1 : HasDerivAt (fun y : ℝ ↦ y ^ η) (η * s ^ (η - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hq2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (α - 1))
      ((-1) * (α - 1) * (1 - s) ^ (α - 1 - 1)) s :=
    (hasDerivAt_one_sub_local s).rpow_const (Or.inr hα1)
  have hterm2 : HasDerivAt (fun y : ℝ ↦ α * y ^ η * (1 - y) ^ (α - 1))
      (α * (η * s ^ (η - 1)) * (1 - s) ^ (α - 1) +
        α * s ^ η * (-(α - 1) * (1 - s) ^ (α - 2))) s := by
    have h := (hq1.const_mul α).fun_mul hq2
    refine h.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]
    ring
  rw [heq_d]
  exact (hterm1.fun_add hterm2).congr_deriv (by ring)

private def bcPolyP (η α s : ℝ) : ℝ :=
  η * (η - 1) - 2 * η * (η + α - 1) * s + (η + α - 1) * (η + α) * s ^ 2

private lemma deriv_deriv_brooksCoreyOil_eq_poly {η α s : ℝ}
    (hη : 2 ≤ η) (hα : 2 ≤ α) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (brooksCoreyOil η α)) s =
      s ^ (η - 2) * (η * (η - 1) - bcPolyP η α s * (1 - s) ^ (α - 2)) := by
  rw [(hasDerivAt_deriv_brooksCoreyOil_global hη hα s).deriv]
  have hs0 : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hs1 : s ^ (η - 1) = s ^ (η - 2) * s := by
    conv_lhs => rw [show η - 1 = (η - 2) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
  have hs2 : s ^ η = s ^ (η - 2) * s ^ 2 := by
    conv_lhs => rw [show η = (η - 2) + 2 by ring, Real.rpow_add hs0, Real.rpow_two]
  have ht1 : (1 - s) ^ (α - 1) = (1 - s) ^ (α - 2) * (1 - s) := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add h1s, Real.rpow_one]
  have ht2 : (1 - s) ^ α = (1 - s) ^ (α - 2) * (1 - s) ^ 2 := by
    conv_lhs => rw [show α = (α - 2) + 2 by ring, Real.rpow_add h1s, Real.rpow_two]
  rw [hs1, hs2, ht1, ht2, bcPolyP]
  ring

private lemma one_add_mul_le_rpow_neg {α z : ℝ} (hα : 2 ≤ α) (hz : z < 1) :
    1 + (α - 2) * z ≤ (1 - z) ^ (2 - α) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hlog : Real.log (1 - z) ≤ -z := by
    have hexp : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    simpa [Real.log_exp] using Real.log_le_log h1z hexp
  have hmul : (α - 2) * z ≤ Real.log (1 - z) * (2 - α) := by nlinarith
  have hexp2 : 1 + (α - 2) * z ≤ Real.exp ((α - 2) * z) := by
    linarith [Real.add_one_le_exp ((α - 2) * z)]
  calc
    1 + (α - 2) * z ≤ Real.exp ((α - 2) * z) := hexp2
    _ ≤ Real.exp (Real.log (1 - z) * (2 - α)) := Real.exp_le_exp.mpr hmul
    _ = (1 - z) ^ (2 - α) := (Real.rpow_def_of_pos h1z (2 - α)).symm

/-- For `2 ≤ η` and `2 ≤ α`, the second derivative of `brooksCoreyOil η α` is strictly positive
on `Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_deriv_brooksCoreyOil_pos {η α : ℝ} (hη : 2 ≤ η) (hα : 2 ≤ α) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv (brooksCoreyOil η α)) s := by
  intro s hs
  rw [deriv_deriv_brooksCoreyOil_eq_poly hη hα hs]
  refine mul_pos (Real.rpow_pos_of_pos hs.1 _) ?_
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rw [sub_self, Real.rpow_zero, mul_one, bcPolyP]
    have hlin : η * (η - 1) -
        (η * (η - 1) - 2 * η * (η + 2 - 1) * s + (η + 2 - 1) * (η + 2) * s ^ 2) =
        (η + 1) * s * (2 * η - (η + 2) * s) := by ring
    rw [hlin]
    have hs0 : 0 < s := hs.1
    have hpos1 : 0 < η + 1 := by linarith
    have hpos2 : 0 < 2 * η - (η + 2) * s := by nlinarith [hs.2]
    positivity
  · let γ : ℝ := η + α - 1
    let g : ℝ → ℝ := fun y ↦ η * (η - 1) - bcPolyP η α y * (1 - y) ^ (α - 2)
    change 0 < g s
    by_contra! hgs_le
    have hg_deriv : ∀ y : ℝ, y < 1 →
        HasDerivAt g ((1 - y) ^ (α - 3) *
          ((α - 2) * bcPolyP η α y - (1 - y) * (-2 * η * γ + 2 * γ * (γ + 1) * y))) y := by
      intro y hy
      have h1y : 0 < 1 - y := sub_pos.mpr hy
      have hP : HasDerivAt (bcPolyP η α) (-2 * η * γ + 2 * γ * (γ + 1) * y) y := by
        have hp1 : HasDerivAt (fun t : ℝ ↦ η * (η - 1) - 2 * η * γ * t) (-2 * η * γ) y :=
          ((hasDerivAt_const y _).fun_sub ((hasDerivAt_id y).const_mul (2 * η * γ))).congr_deriv
            (by ring)
        have hp2 : HasDerivAt (fun t : ℝ ↦ γ * (γ + 1) * t ^ 2) (γ * (γ + 1) * (2 * y)) y := by
          have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
            simpa using hasDerivAt_pow 2 y
          exact hsq.const_mul _
        have heqP : (fun t : ℝ ↦ (η * (η - 1) - 2 * η * γ * t) + γ * (γ + 1) * t ^ 2) =
            bcPolyP η α := by
          ext t
          dsimp [bcPolyP, γ]
          ring
        rw [← heqP]
        exact (hp1.fun_add hp2).congr_deriv (by ring)
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (α - 2))
          ((-1) * (α - 2) * (1 - y) ^ (α - 2 - 1)) y :=
        (hasDerivAt_one_sub_local y).rpow_const (Or.inl h1y.ne')
      have hsub := (hasDerivAt_const y (η * (η - 1))).fun_sub (hP.fun_mul hpow)
      refine hsub.congr_deriv ?_
      have heq1 : (1 - y) ^ (α - 2) = (1 - y) ^ (α - 3) * (1 - y) := by
        conv_lhs => rw [show α - 2 = (α - 3) + 1 by ring, Real.rpow_add h1y, Real.rpow_one]
      have heq2 : (1 - y) ^ (α - 2 - 1) = (1 - y) ^ (α - 3) := by
        rw [show α - 2 - 1 = α - 3 by ring]
      rw [heq1, heq2]
      ring
    have hg0_val : g 0 = 0 := by simp [g, bcPolyP]
    have hg0_deriv : HasDerivAt g (α * η * (η + 1)) 0 := by
      refine (hg_deriv 0 zero_lt_one).congr_deriv ?_
      simp [bcPolyP, γ]
      ring
    have hslope : Filter.Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (α * η * (η + 1))) :=
      (hasDerivAt_iff_tendsto_slope.mp hg0_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)
    have hpos_d0 : 0 < α * η * (η + 1) := by positivity
    obtain ⟨a, ha_pos, ha_mem⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hpos_d0)).and (Ioo_mem_nhdsGT hs.1)).exists
    have hga : 0 < g a := by
      rw [slope_def_field, hg0_val, sub_zero, sub_zero] at ha_pos
      exact (div_pos_iff_of_pos_right ha_mem.1).mp ha_pos
    have hg_cont : ContinuousOn g (Set.Icc a 1) := by
      have hP_cont : Continuous (bcPolyP η α) := by
        change Continuous (fun y ↦ η * (η - 1) - 2 * η * (η + α - 1) * y +
          (η + α - 1) * (η + α) * y ^ 2)
        fun_prop
      have hpow_cont : Continuous (fun y : ℝ ↦ (1 - y) ^ (α - 2)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
      exact (continuous_const.sub (hP_cont.mul hpow_cont)).continuousOn
    have hs_mem_Icc : s ∈ Set.Icc a 1 := ⟨ha_mem.2.le, hs.2.le⟩
    obtain ⟨z, hz_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn ⟨s, hs_mem_Icc⟩ hg_cont
    have hgz_le : g z ≤ 0 := (hz_min hs_mem_Icc).trans hgs_le
    have hg1 : g 1 = η * (η - 1) := by
      simp [g, Real.zero_rpow (by linarith : α - 2 ≠ 0)]
    have hz_ne_a : z ≠ a := by rintro rfl; linarith
    have hz_ne_1 : z ≠ 1 := by
      rintro rfl
      rw [hg1] at hgz_le
      nlinarith
    have hz_Ioo_a1 : z ∈ Set.Ioo a 1 :=
      ⟨lt_of_le_of_ne hz_mem.1 hz_ne_a.symm, lt_of_le_of_ne hz_mem.2 hz_ne_1⟩
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_mem.1.trans hz_Ioo_a1.1, hz_Ioo_a1.2⟩
    have hz_loc : IsLocalMin g z := hz_min.isLocalMin (Icc_mem_nhds hz_Ioo_a1.1 hz_Ioo_a1.2)
    have hdz : deriv g z = 0 := hz_loc.deriv_eq_zero
    rw [(hg_deriv z hz_Ioo.2).deriv] at hdz
    have hpow_ne : (1 - z) ^ (α - 3) ≠ 0 :=
      (Real.rpow_pos_of_pos (sub_pos.mpr hz_Ioo.2) _).ne'
    have hquad_zero : (α - 2) * bcPolyP η α z -
        (1 - z) * (-2 * η * γ + 2 * γ * (γ + 1) * z) = 0 :=
      (mul_eq_zero.mp hdz).resolve_left hpow_ne
    have hquad_id : (α - 2) * bcPolyP η α z -
        (1 - z) * (-2 * η * γ + 2 * γ * (γ + 1) * z) =
        α * (bcPolyP η α z - (2 * γ * z - 2 * η)) := by
      dsimp [bcPolyP, γ]
      ring
    rw [hquad_id] at hquad_zero
    have hPz : bcPolyP η α z = 2 * γ * z - 2 * η :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquad_zero).resolve_left (by linarith))
    have hbern := one_add_mul_le_rpow_neg hα hz_Ioo.2
    have hest1 : η * (η - 1) * (1 + (α - 2) * z) ≤ η * (η - 1) * (1 - z) ^ (2 - α) :=
      mul_le_mul_of_nonneg_left hbern (by nlinarith)
    have halg : η * (η - 1) * (1 + (α - 2) * z) - (2 * γ * z - 2 * η) =
        (η - 2 * z) * (η + 1) + (α - 2) * (η - 2) * (η + 1) * z := by
      dsimp [γ]
      ring
    have hpos_est : 0 < (η - 2 * z) * (η + 1) + (α - 2) * (η - 2) * (η + 1) * z := by
      have h1 : 0 < η - 2 * z := by linarith [hz_Ioo.2]
      have h2 : 0 < η + 1 := by linarith
      have h3 : 0 ≤ (α - 2) * (η - 2) * (η + 1) * z := by
        have ha2 : 0 ≤ α - 2 := by linarith
        have he2 : 0 ≤ η - 2 := by linarith
        have hz0 : 0 ≤ z := hz_Ioo.1.le
        positivity
      nlinarith
    have hgt_pow : 0 < η * (η - 1) * (1 - z) ^ (2 - α) - bcPolyP η α z := by
      rw [hPz]
      linarith
    have h1z : 0 < 1 - z := sub_pos.mpr hz_Ioo.2
    have hmul_pos : 0 < (η * (η - 1) * (1 - z) ^ (2 - α) - bcPolyP η α z) * (1 - z) ^ (α - 2) :=
      mul_pos hgt_pow (Real.rpow_pos_of_pos h1z _)
    have hinv_pow : (1 - z) ^ (2 - α) * (1 - z) ^ (α - 2) = 1 := by
      rw [← Real.rpow_add h1z]
      norm_num
    have hgz_pos : 0 < g z := by
      dsimp [g]
      calc
        0 < (η * (η - 1) * (1 - z) ^ (2 - α) - bcPolyP η α z) * (1 - z) ^ (α - 2) := hmul_pos
        _ = η * (η - 1) * ((1 - z) ^ (2 - α) * (1 - z) ^ (α - 2)) -
              bcPolyP η α z * (1 - z) ^ (α - 2) := by ring
        _ = η * (η - 1) - bcPolyP η α z * (1 - z) ^ (α - 2) := by rw [hinv_pow, mul_one]
    linarith

/-- For `2 ≤ η` and `2 ≤ α`, `brooksCoreyOil η α` satisfies `IsConvexMobility`. -/
theorem isConvexMobility_brooksCoreyOil_of_two_le {η α : ℝ} (hη : 2 ≤ η) (hα : 2 ≤ α) :
    IsConvexMobility (brooksCoreyOil η α) := by
  have hc1 : ContDiffOn ℝ 2 (fun y : ℝ ↦ y ^ η) (Set.Icc 0 1) :=
    (Real.contDiff_rpow_const_of_le (n := 2) (by exact_mod_cast hη)).contDiffOn
  have hc2 : ContDiffOn ℝ 2 (fun y : ℝ ↦ 1 - (1 - y) ^ α) (Set.Icc 0 1) :=
    contDiffOn_const.sub
      ((Real.contDiff_rpow_const_of_le (n := 2) (by exact_mod_cast hα)).comp
        (contDiff_const.sub contDiff_id)).contDiffOn
  have hc : ContDiffOn ℝ 2 (brooksCoreyOil η α) (Set.Icc 0 1) := by
    refine (hc1.mul hc2).congr fun s _ ↦ ?_
    exact (brooksCoreyOil_def η α s).symm
  refine isConvexMobility_of_contDiffOn_two hc (brooksCoreyOil_zero η α) ?_
    (deriv_deriv_brooksCoreyOil_pos hη hα)
  have hd0 : HasDerivAt (brooksCoreyOil η α) 0 0 := by
    have h := hasDerivAt_brooksCoreyOil_global (by linarith : 1 ≤ η) (by linarith : 1 ≤ α) (0 : ℝ)
    rwa [Real.zero_rpow (by linarith : η - 1 ≠ 0), Real.zero_rpow (by linarith : η ≠ 0),
      mul_zero, zero_mul, mul_zero, zero_mul, add_zero] at h
  exact hd0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))

/-- For `2 ≤ η` and `2 ≤ α`, `brooksCoreyOil η α` is strictly convex on `Set.Icc (0 : ℝ) 1`. -/
theorem strictConvexOn_brooksCoreyOil_of_two_le {η α : ℝ} (hη : 2 ≤ η) (hα : 2 ≤ α) :
    StrictConvexOn ℝ (Set.Icc 0 1) (brooksCoreyOil η α) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
    (isConvexMobility_brooksCoreyOil_of_two_le hη hα).continuousOn_Icc fun s hs ↦ ?_
  rw [interior_Icc] at hs
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    deriv_deriv_brooksCoreyOil_pos hη hα s hs

/-! ### Repaired Appendix B.2 membership in `ℳ` and S-shapedness -/

/-- For `2 ≤ η`, the `α = 2` (`λ = 2`) Brooks--Corey oil mobility `brooksCoreyOil η 2` belongs
to the mobility class `ℳ`. -/
theorem isMobilityClass_brooksCoreyOil_two {η : ℝ} (hη : 2 ≤ η) :
    IsMobilityClass (brooksCoreyOil η 2) := by
  rw [isMobilityClass_iff]
  refine ⟨isConvexMobility_brooksCoreyOil_of_two_le hη le_rfl, ?_⟩
  let r : ℝ → ℝ := fun s ↦ (η + 1) * (2 * η - (η + 2) * s) / (2 * (η + 1) * s - (η + 2) * s ^ 2)
  have hden_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 2 * (η + 1) * s - (η + 2) * s ^ 2 := by
    intro s hs
    have heq : 2 * (η + 1) * s - (η + 2) * s ^ 2 = s * (2 * (η + 1) - (η + 2) * s) := by ring
    rw [heq]
    have hfac : 0 < 2 * (η + 1) - (η + 2) * s := by nlinarith [hs.2]
    exact mul_pos hs.1 hfac
  have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (brooksCoreyOil η 2)) s / deriv (brooksCoreyOil η 2) s = r s := by
    intro s hs
    have hd1 : deriv (brooksCoreyOil η 2) s =
        s ^ (η - 1) * (2 * (η + 1) * s - (η + 2) * s ^ 2) := by
      rw [(hasDerivAt_brooksCoreyOil_global (by linarith) (by norm_num) s).deriv]
      have hs0 : 0 < s := hs.1
      have hs_pow : s ^ η = s ^ (η - 1) * s := by
        conv_lhs => rw [show η = (η - 1) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hs_pow, Real.rpow_two, h21, Real.rpow_one]
      ring
    have hd2 : deriv (deriv (brooksCoreyOil η 2)) s =
        s ^ (η - 1) * ((η + 1) * (2 * η - (η + 2) * s)) := by
      rw [deriv_deriv_brooksCoreyOil_eq_poly hη le_rfl hs, sub_self, Real.rpow_zero, mul_one,
        bcPolyP]
      have hs0 : 0 < s := hs.1
      have hs_pow : s ^ (η - 2) * s = s ^ (η - 1) := by
        conv_rhs => rw [show η - 1 = (η - 2) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      calc
        s ^ (η - 2) * (η * (η - 1) -
            (η * (η - 1) - 2 * η * (η + 2 - 1) * s + (η + 2 - 1) * (η + 2) * s ^ 2)) =
            (s ^ (η - 2) * s) * ((η + 1) * (2 * η - (η + 2) * s)) := by ring
        _ = s ^ (η - 1) * ((η + 1) * (2 * η - (η + 2) * s)) := by rw [hs_pow]
    rw [hd1, hd2]
    have hsp_ne : s ^ (η - 1) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
    dsimp [r]
    exact mul_div_mul_left _ _ hsp_ne
  have hr_anti : StrictAntiOn r (Set.Ioo 0 1) := by
    have hnum_cont : Continuous (fun s : ℝ ↦ (η + 1) * (2 * η - (η + 2) * s)) := by fun_prop
    have hden_cont : Continuous (fun s : ℝ ↦ 2 * (η + 1) * s - (η + 2) * s ^ 2) := by fun_prop
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (hnum_cont.continuousOn.div hden_cont.continuousOn fun s hs ↦ (hden_pos s hs).ne')
      fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hu : HasDerivAt (fun t : ℝ ↦ (η + 1) * (2 * η - (η + 2) * t))
        (-(η + 1) * (η + 2)) s := by
      have h := ((hasDerivAt_const s (2 * η)).fun_sub
        ((hasDerivAt_id s).const_mul (η + 2))).const_mul (η + 1)
      exact h.congr_deriv (by ring)
    have hv : HasDerivAt (fun t : ℝ ↦ 2 * (η + 1) * t - (η + 2) * t ^ 2)
        (2 * (η + 1) - 2 * (η + 2) * s) s := by
      have h1 := (hasDerivAt_id s).const_mul (2 * (η + 1))
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 := hsq.const_mul (η + 2)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    rw [(hu.fun_div hv (hden_pos s hs).ne').deriv]
    have hnum_eq : -(η + 1) * (η + 2) * (2 * (η + 1) * s - (η + 2) * s ^ 2) -
        (η + 1) * (2 * η - (η + 2) * s) * (2 * (η + 1) - 2 * (η + 2) * s) =
        -(η + 1) * (((η + 2) * s - 2 * η) ^ 2 + 4 * η) := by ring
    rw [hnum_eq]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (hden_pos s hs))
    have h1 : 0 < η + 1 := by linarith
    have h2 : 0 < ((η + 2) * s - 2 * η) ^ 2 + 4 * η := by positivity
    nlinarith
  exact hr_anti.congr fun s hs ↦ (hratio s hs).symm

/-- For `(η, α) = (3, 3)`, the Brooks--Corey oil mobility `brooksCoreyOil 3 3` belongs to the
mobility class `ℳ`. -/
theorem isMobilityClass_brooksCoreyOil_three_three :
    IsMobilityClass (brooksCoreyOil 3 3) := by
  rw [isMobilityClass_iff]
  refine ⟨isConvexMobility_brooksCoreyOil_of_two_le (by norm_num) (by norm_num), ?_⟩
  let r : ℝ → ℝ := fun s ↦ 2 * (6 - 10 * s + 5 * s ^ 2) / (4 * s - 5 * s ^ 2 + 2 * s ^ 3)
  have hden_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 4 * s - 5 * s ^ 2 + 2 * s ^ 3 := by
    intro s hs
    have heq : 4 * s - 5 * s ^ 2 + 2 * s ^ 3 = s * (2 * (s - 5 / 4) ^ 2 + 7 / 8) := by ring
    rw [heq]
    exact mul_pos hs.1 (by positivity)
  have hrpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x ↦ by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (brooksCoreyOil 3 3)) s / deriv (brooksCoreyOil 3 3) s = r s := by
    intro s hs
    have hd1 : deriv (brooksCoreyOil 3 3) s = 3 * s ^ 2 * (4 * s - 5 * s ^ 2 + 2 * s ^ 3) := by
      rw [(hasDerivAt_brooksCoreyOil_global (by norm_num) (by norm_num) s).deriv]
      rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, Real.rpow_two, hrpow3, hrpow3]
      ring
    have hd2 : deriv (deriv (brooksCoreyOil 3 3)) s =
        6 * s ^ 2 * (6 - 10 * s + 5 * s ^ 2) := by
      rw [(hasDerivAt_deriv_brooksCoreyOil_global (by norm_num) (by norm_num) s).deriv]
      rw [show (3 : ℝ) - 2 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num,
        Real.rpow_one, Real.rpow_one, Real.rpow_two, Real.rpow_two, hrpow3, hrpow3]
      ring
    rw [hd1, hd2]
    have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.1.ne'
    dsimp [r]
    field_simp
    ring
  have hr_anti : StrictAntiOn r (Set.Ioo 0 1) := by
    have hnum_cont : Continuous (fun s : ℝ ↦ 2 * (6 - 10 * s + 5 * s ^ 2)) := by fun_prop
    have hden_cont : Continuous (fun s : ℝ ↦ 4 * s - 5 * s ^ 2 + 2 * s ^ 3) := by fun_prop
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (hnum_cont.continuousOn.div hden_cont.continuousOn fun s hs ↦ (hden_pos s hs).ne')
      fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hu : HasDerivAt (fun t : ℝ ↦ 2 * (6 - 10 * t + 5 * t ^ 2)) (2 * (-10 + 10 * s)) s := by
      have hp1 := (hasDerivAt_const s (6 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul 10)
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hp2 := hsq.const_mul 5
      exact ((hp1.fun_add hp2).const_mul 2).congr_deriv (by ring)
    have hv : HasDerivAt (fun t : ℝ ↦ 4 * t - 5 * t ^ 2 + 2 * t ^ 3)
        (4 - 10 * s + 6 * s ^ 2) s := by
      have h1 := (hasDerivAt_id s).const_mul 4
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hcube : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      have h2 := hsq.const_mul 5
      have h3 := hcube.const_mul 2
      exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by ring)
    rw [(hu.fun_div hv (hden_pos s hs).ne').deriv]
    have hnum_eq : 2 * (-10 + 10 * s) * (4 * s - 5 * s ^ 2 + 2 * s ^ 3) -
        2 * (6 - 10 * s + 5 * s ^ 2) * (4 - 10 * s + 6 * s ^ 2) =
        -2 * (1 - s) * (10 * (1 - s) ^ 3 + 6 * (1 - s) + 8) := by ring
    rw [hnum_eq]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (hden_pos s hs))
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    nlinarith [pow_pos h1s 3]
  exact hr_anti.congr fun s hs ↦ (hratio s hs).symm

/-- At `(η, α) = (2, 3)` (`λ = 1`), `brooksCoreyOil 2 3` satisfies `IsConvexMobility` but fails
condition `(C4)` and therefore does not belong to `IsMobilityClass`. -/
theorem not_isMobilityClass_brooksCoreyOil_two_three :
    ¬ IsMobilityClass (brooksCoreyOil 2 3) := by
  intro hm
  have hanti := hm.strictAntiOn_deriv_deriv_div_deriv
  have hx : (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hy : (19 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt := hanti hx hy (by norm_num)
  have hrpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x ↦ by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hratio : ∀ s : ℝ, deriv (deriv (brooksCoreyOil 2 3)) s / deriv (brooksCoreyOil 2 3) s =
      (18 * s - 36 * s ^ 2 + 20 * s ^ 3) / (9 * s ^ 2 - 12 * s ^ 3 + 5 * s ^ 4) := by
    intro s
    have hd1 : deriv (brooksCoreyOil 2 3) s = 9 * s ^ 2 - 12 * s ^ 3 + 5 * s ^ 4 := by
      rw [(hasDerivAt_brooksCoreyOil_global (by norm_num) (by norm_num) s).deriv]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num,
        Real.rpow_one, Real.rpow_two, Real.rpow_two, hrpow3]
      ring
    have hd2 : deriv (deriv (brooksCoreyOil 2 3)) s = 18 * s - 36 * s ^ 2 + 20 * s ^ 3 := by
      rw [(hasDerivAt_deriv_brooksCoreyOil_global (by norm_num) (by norm_num) s).deriv]
      rw [show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        show (3 : ℝ) - 2 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num,
        Real.rpow_zero, Real.rpow_one, Real.rpow_one, Real.rpow_two, Real.rpow_two, hrpow3]
      ring
    rw [hd1, hd2]
  dsimp only at hlt
  rw [hratio (9 / 10), hratio (19 / 20)] at hlt
  norm_num at hlt

/-- For `2 ≤ η`, the Brooks--Corey fractional flow with `λ = 2` (`α = 2`), water mobility
`s ↦ s ^ (η + 2)`, and oil mobility `brooksCoreyOil η 2` is S-shaped on `(0, 1)`. -/
theorem isSShaped_brooksCorey_two {η : ℝ} (hη : 2 ≤ η) :
    IsSShaped (fractionalFlow (fun s ↦ s ^ (η + 2)) (brooksCoreyOil η 2)) := by
  have hmₐ : IsMobilityClass (fun s : ℝ ↦ s ^ (η + 2)) := by
    simpa only [one_mul] using isMobilityClass_const_mul_rpow one_pos (by linarith : 1 < η + 2)
  exact hmₐ.isSShaped_fractionalFlow (isMobilityClass_brooksCoreyOil_two hη)

/-- Corey's fractional flow function (`η = 2, α = 2`) with water mobility `s ↦ s ^ (4 : ℝ)` and
oil mobility `brooksCoreyOil 2 2` is S-shaped on `(0, 1)`. -/
theorem isSShaped_corey :
    IsSShaped (fractionalFlow (fun s ↦ s ^ (4 : ℝ)) (brooksCoreyOil 2 2)) := by
  simpa [show (2 : ℝ) + 2 = 4 by norm_num] using isSShaped_brooksCorey_two le_rfl

/-- Canonical carrier bridge corollary for Corey's fractional flow function (`η = 2, α = 2`):
`fractionalFlow (fun s ↦ s ^ (4 : ℝ)) (brooksCoreyOil 2 2)` satisfies
`ConservationLaw.IsSShapedFlow` at a unique inflection point `sStar`. -/
theorem existsUnique_isSShapedFlow_corey :
    ∃! sStar, ConservationLaw.IsSShapedFlow
      (fractionalFlow (fun s ↦ s ^ (4 : ℝ)) (brooksCoreyOil 2 2)) sStar := by
  have hmₐ : IsMobilityClass (fun s : ℝ ↦ s ^ (4 : ℝ)) := by
    simpa only [one_mul] using isMobilityClass_const_mul_rpow one_pos (by norm_num : (1 : ℝ) < 4)
  exact hmₐ.existsUnique_isSShapedFlow_fractionalFlow (isMobilityClass_brooksCoreyOil_two le_rfl)

end BrooksCoreyOil

/-! ### Appendix B.3: Chierici exponential mobility (`M = 1`) -/

section ChiericiMobility

/-- Chierici relative mobility for `M = 1`, extended smoothly by `0` on `(-∞, 0]`. -/
def chiericiMobility (A B s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else A * Real.exp (-B * (1 - s) / s)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».chiericiMobility`. -/
theorem chiericiMobility_def (A B s : ℝ) :
    chiericiMobility A B s = if s ≤ 0 then 0 else A * Real.exp (-B * (1 - s) / s) := by rfl

/-- Evaluation of `chiericiMobility A B` on `(-∞, 0]`. -/
@[simp, grind =]
theorem chiericiMobility_of_nonpos {A B s : ℝ} (hs : s ≤ 0) :
    chiericiMobility A B s = 0 := by
  simp [chiericiMobility_def, hs]

/-- Evaluation of `chiericiMobility A B` at `0`. -/
theorem chiericiMobility_zero (A B : ℝ) : chiericiMobility A B 0 = 0 :=
  chiericiMobility_of_nonpos le_rfl

/-- Evaluation of `chiericiMobility A B` on `(0, +∞)`. -/
theorem chiericiMobility_of_pos {A B s : ℝ} (hs : 0 < s) :
    chiericiMobility A B s = A * Real.exp (-B * (1 - s) / s) := by
  simp [chiericiMobility_def, hs.not_ge]

/-- Representation of `chiericiMobility A B` in terms of `expNegInvGlue` when `0 < B`. -/
theorem chiericiMobility_eq_expNegInvGlue {A B : ℝ} (hB : 0 < B) (s : ℝ) :
    chiericiMobility A B s = (A * Real.exp B) * expNegInvGlue (s / B) := by
  rcases le_or_gt s 0 with hs | hs
  · have hdiv : s / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hB.le
    rw [chiericiMobility_of_nonpos hs, expNegInvGlue.zero_of_nonpos hdiv, mul_zero]
  · have hdiv : 0 < s / B := div_pos hs hB
    simp only [chiericiMobility_of_pos hs, expNegInvGlue, hdiv.not_ge, ↓reduceIte,
      mul_assoc, ← Real.exp_add]
    congr 2
    have hs0 : s ≠ 0 := hs.ne'
    have hB0 : B ≠ 0 := hB.ne'
    field_simp
    ring

/-- For `0 < B`, `chiericiMobility A B` is `C^∞` on `ℝ`. -/
theorem contDiff_chiericiMobility {A B : ℝ} (hB : 0 < B) :
    ContDiff ℝ (⊤ : ℕ∞) (chiericiMobility A B) := by
  rw [show chiericiMobility A B = fun s ↦ (A * Real.exp B) * expNegInvGlue (s / B) from
    funext (chiericiMobility_eq_expNegInvGlue hB)]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const B))

private lemma hasDerivAt_chiericiMobility {A B s : ℝ} (hs : 0 < s) :
    HasDerivAt (chiericiMobility A B) ((A * B / s ^ 2) * Real.exp (-B * (1 - s) / s)) s := by
  have hev : chiericiMobility A B =ᶠ[𝓝 s] fun y ↦ A * Real.exp (B - B * y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [chiericiMobility_of_pos hy]
    congr 2
    have hy0 : y ≠ 0 := hy.ne'
    field_simp
    ring
  have harg : HasDerivAt (fun y : ℝ ↦ B - B * y⁻¹) (B / s ^ 2) s := by
    have h := (hasDerivAt_const s B).fun_sub ((hasDerivAt_inv hs.ne').const_mul B)
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun y : ℝ ↦ A * Real.exp (B - B * y⁻¹))
      (A * (Real.exp (B - B * s⁻¹) * (B / s ^ 2))) s :=
    harg.exp.const_mul A
  have hexp_eq : B - B * s⁻¹ = -B * (1 - s) / s := by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hexp_eq]
  ring

private lemma hasDerivAt_deriv_chiericiMobility {A B s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (chiericiMobility A B))
      ((A * B * (B - 2 * s) / s ^ 4) * Real.exp (-B * (1 - s) / s)) s := by
  have hev : deriv (chiericiMobility A B) =ᶠ[𝓝 s]
      fun y ↦ (A * B / y ^ 2) * Real.exp (B - B * y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [(hasDerivAt_chiericiMobility hy).deriv]
    congr 2
    have hy0 : y ≠ 0 := hy.ne'
    field_simp
    ring
  have hfac : HasDerivAt (fun y : ℝ ↦ A * B / y ^ 2) (-2 * A * B / s ^ 3) s := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hdiv := (hasDerivAt_const s (A * B)).fun_div hsq (pow_ne_zero 2 hs.ne')
    refine hdiv.congr_deriv ?_
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring
  have harg : HasDerivAt (fun y : ℝ ↦ B - B * y⁻¹) (B / s ^ 2) s := by
    have h := (hasDerivAt_const s B).fun_sub ((hasDerivAt_inv hs.ne').const_mul B)
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (B - B * y⁻¹))
      (Real.exp (B - B * s⁻¹) * (B / s ^ 2)) s :=
    harg.exp
  have hexp_eq : B - B * s⁻¹ = -B * (1 - s) / s := by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring
  refine ((hfac.fun_mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hexp_eq]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- For `0 < A` and `2 < B`, `chiericiMobility A B` belongs to the mobility class `ℳ`. -/
theorem isMobilityClass_chiericiMobility {A B : ℝ} (hA : 0 < A) (hB : 2 < B) :
    IsMobilityClass (chiericiMobility A B) := by
  have hB0 : 0 < B := by linarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (chiericiMobility A B) := contDiff_chiericiMobility hB0
  have hcd2 : ContDiffOn ℝ 2 (chiericiMobility A B) (Set.Icc 0 1) :=
    (hcd.of_le (by simp)).contDiffOn
  have hd0_diff : DifferentiableAt ℝ (chiericiMobility A B) 0 :=
    (hcd.differentiable (by simp)) 0
  have hd0_iic : HasDerivWithinAt (chiericiMobility A B) 0 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
      (fun y hy ↦ chiericiMobility_of_nonpos hy) (chiericiMobility_zero A B)
  have hd0_eq : deriv (chiericiMobility A B) 0 = 0 := by
    rw [← hd0_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)),
      hd0_iic.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))]
  have hd0_within : derivWithin (chiericiMobility A B) (Set.Icc 0 1) 0 = 0 := by
    have h0 : HasDerivAt (chiericiMobility A B) 0 0 := by
      simpa [hd0_eq] using hd0_diff.hasDerivAt
    exact h0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))
  have hconv : IsConvexMobility (chiericiMobility A B) := by
    refine isConvexMobility_of_contDiffOn_two hcd2 (chiericiMobility_zero A B) hd0_within ?_
    intro s hs
    rw [(hasDerivAt_deriv_chiericiMobility hs.1).deriv]
    have hB2 : 0 < B - 2 * s := by linarith [hs.2]
    have hexp : 0 < Real.exp (-B * (1 - s) / s) := Real.exp_pos _
    have hs4 : 0 < s ^ 4 := pow_pos hs.1 4
    positivity
  rw [isMobilityClass_iff]
  refine ⟨hconv, ?_⟩
  have hratio : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (chiericiMobility A B)) s / deriv (chiericiMobility A B) s =
        (B - 2 * s) / s ^ 2 := by
    intro s hs
    rw [(hasDerivAt_deriv_chiericiMobility hs.1).deriv, (hasDerivAt_chiericiMobility hs.1).deriv]
    have hs0 : s ≠ 0 := hs.1.ne'
    have hexp0 : Real.exp (-B * (1 - s) / s) ≠ 0 := (Real.exp_pos _).ne'
    have hA0 : A ≠ 0 := hA.ne'
    have hB_ne : B ≠ 0 := hB0.ne'
    field_simp
  intro x hx y hy hxy
  dsimp only
  rw [hratio x hx, hratio y hy, div_lt_div_iff₀ (sq_pos_of_pos hy.1) (sq_pos_of_pos hx.1)]
  have hdiff : (B - 2 * x) * y ^ 2 - (B - 2 * y) * x ^ 2 =
      (y - x) * ((B - 2) * (x + y) + 2 * x * (1 - y) + 2 * y) := by ring
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < (B - 2) * (x + y) + 2 * x * (1 - y) + 2 * y := by
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hB2 : 0 < B - 2 := sub_pos.mpr hB
    positivity
  linarith [mul_pos h1 h2]

/-- For `0 < A₁, A₂` and `2 < B₁, B₂`, the Chierici fractional flow function
`fractionalFlow (chiericiMobility A₁ B₁) (chiericiMobility A₂ B₂)` is S-shaped on `(0, 1)`. -/
theorem isSShaped_chiericiMobility {A₁ A₂ B₁ B₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 2 < B₁) (hB₂ : 2 < B₂) :
    IsSShaped (fractionalFlow (chiericiMobility A₁ B₁) (chiericiMobility A₂ B₂)) :=
  (isMobilityClass_chiericiMobility hA₁ hB₁).isSShaped_fractionalFlow
    (isMobilityClass_chiericiMobility hA₂ hB₂)

end ChiericiMobility

end

end Papers.arxiv_2303_16803

end
