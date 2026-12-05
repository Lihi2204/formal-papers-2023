module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Extended-Horizon Desingularizing Functions, Proximal Length Bounds, and KL Predicates

This module formalizes Section 1 and Section 2a (lines 117–402) of Qinian Jin, *On growth error
bound conditions with an application to heavy ball method* (`arXiv:2310.03947v2`), in Lean with
standard axioms:

1. The desingularizing function class $\mathcal{K}(0, \eta)$ for extended horizons
   $\eta \in (0, \infty]$ (`IsDesingularizingFun`), its interval geometry (`desingIco`,
   `desingIoo`), equivalence at finite horizons with `TauCeti.IsDesingularizingOn` via continuity
   of concave derivatives on open intervals, power profiles `s ↦ c * s ^ α`, concave tangent
   bounds, and the reusable proximal-step and telescoping length inequalities shared with the
   nonconvex proximal analysis.
2. Hilbert-space growth error bounds (`SatisfiesGrowthErrorBoundAt`), quadratic growth
   (`SatisfiesQuadraticGrowthAt`), and convex subdifferential Kurdyka–Łojasiewicz (`KL`)
   conditions (`SatisfiesConvexKLAt`) guarded with `Metric.infEDist` and `(η : EReal)` so empty
   subdifferentials and infinite horizons carry their exact mathematical meaning, together with the
   forward convex subgradient implication from growth error bounds to `KL` inequalities.
3. The proximal-point proof that convex `KL` conditions imply growth error bounds with factor `2`
   (`infDist_argminSet_le_two_mul_of_convex_kl`,
   `infDist_argminSet_le_two_mul_of_convex_kl_real`, and
   `SatisfiesConvexKLAt.satisfiesGrowthErrorBoundAt`).
4. Tight `KL`-exponent transfer (`max (1 / 2) γ` for `γ ∈ [0, 1)`) and growth error bound transfer
   (`min α (1 / 2)` for `α ∈ (0, 1]`) from a proper lower semicontinuous convex functional to its
   Moreau envelope `TauCeti.moreauEnvelope`.
5. Non-degenerate witnesses on arbitrary nontrivial Hilbert spaces (`f(x) = ‖x‖`) and with a
   non-singleton line of minimizers (`f(x) = |x₀| + x₀²` on `ℝ²`).

## Main declarations

* `Papers.arxiv_2310_03947.desingIco`, `Papers.arxiv_2310_03947.desingIoo`,
  `Papers.arxiv_2310_03947.IsDesingularizingFun`: extended-horizon desingularizing functions in
  $\mathcal{K}(0, \eta)$ for $\eta \in (0, \infty]$.
* `Papers.arxiv_2310_03947.isDesingularizingFun_ofReal_iff`: equivalence between
  `IsDesingularizingFun (ENNReal.ofReal η₀) φ` and `TauCeti.IsDesingularizingOn η₀ φ`.
* `Papers.arxiv_2310_03947.powerDesingFun`,
  `Papers.arxiv_2310_03947.isDesingularizingFun_top_powerDesingFun`: power profiles
  `s ↦ c * s ^ α` (`c > 0`, `α ∈ (0, 1]`) in $\mathcal{K}(0, \infty)$.
* `Papers.arxiv_2310_03947.IsDesingularizingFun.two_mul_norm_sub_le_of_proximal_step`,
  `Papers.arxiv_2310_03947.IsDesingularizingFun.sum_Icc_norm_sub_le_of_proximal_steps`:
  reusable single-step and telescoping proximal step-length bounds.
* `Papers.arxiv_2310_03947.argminSet`,
  `Papers.arxiv_2310_03947.SatisfiesGrowthErrorBoundAt`,
  `Papers.arxiv_2310_03947.SatisfiesQuadraticGrowthAt`,
  `Papers.arxiv_2310_03947.SatisfiesConvexKLAt`: error bound and convex `KL` predicates.
* `Papers.arxiv_2310_03947.satisfiesConvexKLAt_inv_smul_of_growthErrorBound`,
  `Papers.arxiv_2310_03947.rpow_sub_le_mul_norm_of_growthErrorBound`: convex forward
  implications from growth error bounds to `KL` inequalities.
* `Papers.arxiv_2310_03947.infDist_argminSet_le_two_mul_of_convex_kl`,
  `Papers.arxiv_2310_03947.infDist_argminSet_le_two_mul_of_convex_kl_real`: convex `KL` implies
  growth error bound via the proximal point algorithm.
* `Papers.arxiv_2310_03947.satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile`,
  `Papers.arxiv_2310_03947.exists_infDist_le_mul_moreauEnvelope_rpow`: Moreau envelope `KL`
  exponent transfer (`max (1 / 2) γ`) and growth error bound transfer (`min α (1 / 2)`).
* `Papers.arxiv_2310_03947.exists_hilbert_norm_convex_kl_and_moreau_geb_witness`,
  `Papers.arxiv_2310_03947.exists_nonSingleton_argmin_convex_kl_and_moreau_geb_witness`:
  non-degenerate witnesses satisfying all hypotheses of the convex theorems.

## Source correspondence

Read against `main2024.tex`:

* Lines 130–153: `argminSet`, `desingIco`, `desingIoo`,
  `IsDesingularizingFun`, `SatisfiesGrowthErrorBoundAt`, `SatisfiesQuadraticGrowthAt`,
  `satisfiesGrowthErrorBoundAt_sqrt_iff`.
* Lines 157–174: `SatisfiesConvexKLAt`,
  `one_le_ofReal_mul_infEDist_zero_iff`, `satisfiesConvexKLAt_inv_smul_of_growthErrorBound`,
  `not_satisfiesConvexKLAt_unscaled_example`.
* Lines 210–301 (Theorem 2.1):
  `IsDesingularizingFun.two_mul_norm_sub_le_of_proximal_step`,
  `IsDesingularizingFun.sum_Icc_norm_sub_le_of_proximal_steps`,
  `infDist_argminSet_le_two_mul_of_convex_kl`,
  `infDist_argminSet_le_two_mul_of_convex_kl_real`,
  `SatisfiesConvexKLAt.satisfiesGrowthErrorBoundAt`.
* Lines 303–390 (Corollary 2.2): `subdifferential_coe_moreauEnvelope_eq_singleton`,
  `rpow_sub_le_mul_norm_of_growthErrorBound`,
  `rpow_sub_le_div_mul_norm_of_growthErrorBound`,
  `exists_infDist_le_mul_moreauEnvelope_rpow`.
* Lines 392–401 (Remark 2.3): `satisfiesConvexKLAt_moreauEnvelope_lojasiewiczProfile`.

## Formalization Notes

* In Section 1's introductory summary of `[BNPS2017, Theorem 5(ii)]` (lines 158–167,
  `\label{phi}`–`\label{KL0}`), assuming $d(x, S) \le \varphi(f(x) - f(\bar x))$ together with
  $s \varphi'(s) \ge c \varphi(s)$ ($c > 0$) yields the `KL` inequality for the rescaled
  desingularizing profile $c^{-1} \varphi$ (i.e.,
  $c^{-1} \varphi'(f(x) - f(\bar x)) d(0, \partial f(x)) \ge 1$, matching `[BNPS2017, Theorem 5]`
  and the $C / \alpha$ factor at `\label{KL.131}`), rather than for unscaled $\varphi$ when $c < 1$;
  see `satisfiesConvexKLAt_inv_smul_of_growthErrorBound` and
  `not_satisfiesConvexKLAt_unscaled_example` ($f(x) = 4 |x|$, $\varphi(s) = \sqrt{s}$, $c = 1/2$,
  $x = 3$).
-/

@[expose] public section

noncomputable section

open Filter Set Topology Real
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2310_03947

/-! ### Extended-horizon desingularizing intervals and function class -/

/-- The half-open interval `[0, η)` in `ℝ` for an extended-nonnegative horizon `η : ℝ≥0∞`:
`Set.Ici 0` when `η = ⊤`, `Set.Ico 0 η₀` when `η = ENNReal.ofReal η₀`, and `∅` when `η = 0`. -/
def desingIco (η : ℝ≥0∞) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < η}

/-- Defining formula of `desingIco`. -/
theorem desingIco_def (η : ℝ≥0∞) :
    desingIco η = {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < η} := rfl

/-- Membership characterization for `desingIco`. -/
@[simp, grind =] theorem mem_desingIco {η : ℝ≥0∞} {s : ℝ} :
    s ∈ desingIco η ↔ 0 ≤ s ∧ ENNReal.ofReal s < η := Iff.rfl

/-- At `η = ⊤`, `desingIco ⊤` is the nonnegative ray `Set.Ici 0`. -/
@[simp, grind =] theorem desingIco_top : desingIco ⊤ = Ici 0 := by
  ext s
  simp [ENNReal.ofReal_lt_top]

/-- At `η = 0`, `desingIco 0` is empty. -/
@[simp, grind =] theorem desingIco_zero : desingIco 0 = ∅ := by
  ext s
  simp

/-- At `ENNReal.ofReal η₀`, `desingIco (ENNReal.ofReal η₀)` equals `Set.Ico 0 η₀` for every
`η₀ : ℝ`. -/
@[simp, grind =] theorem desingIco_ofReal (η₀ : ℝ) :
    desingIco (ENNReal.ofReal η₀) = Ico 0 η₀ := by
  ext s
  simp only [mem_desingIco, mem_Ico]
  rcases le_or_gt η₀ 0 with hle | hgt
  · simp only [ENNReal.ofReal_of_nonpos hle, not_lt_zero, and_false, false_iff, not_and, not_lt]
    intro hs
    exact hle.trans hs
  · exact and_congr_right fun _ ↦ ENNReal.ofReal_lt_ofReal_iff hgt

/-- Zero belongs to `desingIco η` if and only if `0 < η`. -/
theorem zero_mem_desingIco {η : ℝ≥0∞} : (0 : ℝ) ∈ desingIco η ↔ 0 < η := by
  simp

/-- The open interval `(0, η)` in `ℝ` for an extended-nonnegative horizon `η : ℝ≥0∞`:
`Set.Ioi 0` when `η = ⊤`, `Set.Ioo 0 η₀` when `η = ENNReal.ofReal η₀`, and `∅` when `η = 0`. -/
def desingIoo (η : ℝ≥0∞) : Set ℝ :=
  {s : ℝ | 0 < s ∧ ENNReal.ofReal s < η}

/-- Defining formula of `desingIoo`. -/
theorem desingIoo_def (η : ℝ≥0∞) :
    desingIoo η = {s : ℝ | 0 < s ∧ ENNReal.ofReal s < η} := rfl

/-- Membership characterization for `desingIoo`. -/
@[simp, grind =] theorem mem_desingIoo {η : ℝ≥0∞} {s : ℝ} :
    s ∈ desingIoo η ↔ 0 < s ∧ ENNReal.ofReal s < η := Iff.rfl

/-- At `η = ⊤`, `desingIoo ⊤` is the positive open ray `Set.Ioi 0`. -/
@[simp, grind =] theorem desingIoo_top : desingIoo ⊤ = Ioi 0 := by
  ext s
  simp [ENNReal.ofReal_lt_top]

/-- At `η = 0`, `desingIoo 0` is empty. -/
@[simp, grind =] theorem desingIoo_zero : desingIoo 0 = ∅ := by
  ext s
  simp

/-- At `ENNReal.ofReal η₀`, `desingIoo (ENNReal.ofReal η₀)` equals `Set.Ioo 0 η₀` for every
`η₀ : ℝ`. -/
@[simp, grind =] theorem desingIoo_ofReal (η₀ : ℝ) :
    desingIoo (ENNReal.ofReal η₀) = Ioo 0 η₀ := by
  ext s
  simp only [mem_desingIoo, mem_Ioo]
  rcases le_or_gt η₀ 0 with hle | hgt
  · simp only [ENNReal.ofReal_of_nonpos hle, not_lt_zero, and_false, false_iff, not_and, not_lt]
    intro hs
    exact hle.trans hs.le
  · exact and_congr_right fun _ ↦ ENNReal.ofReal_lt_ofReal_iff hgt

/-- `desingIoo η` is contained in `desingIco η`. -/
theorem desingIoo_subset_desingIco (η : ℝ≥0∞) : desingIoo η ⊆ desingIco η :=
  fun _ hs ↦ ⟨hs.1.le, hs.2⟩

/-- Monotonicity of `desingIco` with respect to the horizon `η`. -/
theorem desingIco_mono {η₁ η₂ : ℝ≥0∞} (h : η₁ ≤ η₂) : desingIco η₁ ⊆ desingIco η₂ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans_le h⟩

/-- Monotonicity of `desingIoo` with respect to the horizon `η`. -/
theorem desingIoo_mono {η₁ η₂ : ℝ≥0∞} (h : η₁ ≤ η₂) : desingIoo η₁ ⊆ desingIoo η₂ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans_le h⟩

/-- `desingIco η` is convex for every `η : ℝ≥0∞`. -/
theorem convex_desingIco (η : ℝ≥0∞) : Convex ℝ (desingIco η) := by
  rcases eq_or_ne η ⊤ with rfl | hne
  · rw [desingIco_top]
    exact convex_Ici 0
  · rw [← ENNReal.ofReal_toReal hne, desingIco_ofReal]
    exact convex_Ico 0 η.toReal

/-- `desingIoo η` is convex for every `η : ℝ≥0∞`. -/
theorem convex_desingIoo (η : ℝ≥0∞) : Convex ℝ (desingIoo η) := by
  rcases eq_or_ne η ⊤ with rfl | hne
  · rw [desingIoo_top]
    exact convex_Ioi 0
  · rw [← ENNReal.ofReal_toReal hne, desingIoo_ofReal]
    exact convex_Ioo 0 η.toReal

/-- `desingIoo η` is open in `ℝ` for every `η : ℝ≥0∞`. -/
theorem isOpen_desingIoo (η : ℝ≥0∞) : IsOpen (desingIoo η) := by
  rcases eq_or_ne η ⊤ with rfl | hne
  · rw [desingIoo_top]
    exact isOpen_Ioi
  · rw [← ENNReal.ofReal_toReal hne, desingIoo_ofReal]
    exact isOpen_Ioo

/-- The topological interior of `desingIco η` is `desingIoo η`. -/
@[simp] theorem interior_desingIco (η : ℝ≥0∞) : interior (desingIco η) = desingIoo η := by
  rcases eq_or_ne η ⊤ with rfl | hne
  · rw [desingIco_top, desingIoo_top, interior_Ici]
  · rw [← ENNReal.ofReal_toReal hne, desingIco_ofReal, desingIoo_ofReal, interior_Ico]

/-- Extended-real sublevel membership `(c : EReal) ≤ v ∧ v < (c : EReal) + (η : EReal)` is
equivalent to finiteness of `v` together with `v.toReal - c ∈ desingIco η`. -/
theorem coe_le_and_lt_add_coe_iff_mem_desingIco {c : ℝ} {v : EReal} {η : ℝ≥0∞} :
    (c : EReal) ≤ v ∧ v < (c : EReal) + (η : EReal) ↔
      v ≠ ⊥ ∧ v ≠ ⊤ ∧ v.toReal - c ∈ desingIco η := by
  induction v with
  | bot => simp
  | top =>
    simp only [le_top, true_and, ne_eq, top_ne_bot, not_false_eq_true, not_true_eq_false,
      false_and, iff_false, not_lt]
  | coe u =>
    simp only [EReal.coe_le_coe_iff, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
      EReal.coe_ne_top, EReal.toReal_coe, mem_desingIco, sub_nonneg, true_and]
    rcases eq_or_ne η ⊤ with rfl | hne
    · simp [EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot c),
        ENNReal.ofReal_lt_top]
    · rw [← ENNReal.ofReal_toReal hne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      refine and_congr_right fun hcu ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ η.toReal) with h0 | hpos
      · rw [← h0, ENNReal.ofReal_zero]
        simp only [not_lt_zero, iff_false, not_lt]
        linarith
      · rw [ENNReal.ofReal_lt_ofReal_iff hpos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Extended-real strict band membership `(c : EReal) < v ∧ v < (c : EReal) + (η : EReal)` is
equivalent to finiteness of `v` together with `v.toReal - c ∈ desingIoo η`. -/
theorem coe_lt_and_lt_add_coe_iff_mem_desingIoo {c : ℝ} {v : EReal} {η : ℝ≥0∞} :
    (c : EReal) < v ∧ v < (c : EReal) + (η : EReal) ↔
      v ≠ ⊥ ∧ v ≠ ⊤ ∧ v.toReal - c ∈ desingIoo η := by
  induction v with
  | bot => simp
  | top => simp
  | coe u =>
    have hico := coe_le_and_lt_add_coe_iff_mem_desingIco (c := c) (v := (u : EReal)) (η := η)
    simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, ne_eq, EReal.coe_ne_bot,
      not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe, mem_desingIco, mem_desingIoo,
      sub_nonneg, sub_pos, true_and] at hico ⊢
    exact ⟨fun ⟨hcu, hlt⟩ ↦ ⟨hcu, (hico.1 ⟨hcu.le, hlt⟩).2⟩,
      fun ⟨hcu, hlt⟩ ↦ ⟨hcu, (hico.2 ⟨hcu.le, hlt⟩).2⟩⟩

/-- A function `φ : ℝ → ℝ` belongs to the *desingularizing class $\mathcal{K}(0, \eta)$*
(`η ∈ (0, ∞]`) if `0 < η`, `φ 0 = 0`, `φ` is continuous and concave on `desingIco η`, `φ` is
continuously differentiable (`C¹`) on `desingIoo η`, and `0 < deriv φ s` for all
`s ∈ desingIoo η`. -/
def IsDesingularizingFun (η : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  0 < η ∧ φ 0 = 0 ∧ ContinuousOn φ (desingIco η) ∧ ContDiffOn ℝ 1 φ (desingIoo η) ∧
    ConcaveOn ℝ (desingIco η) φ ∧ ∀ s ∈ desingIoo η, 0 < deriv φ s

/-- Defining formula of `IsDesingularizingFun`. -/
theorem isDesingularizingFun_def (η : ℝ≥0∞) (φ : ℝ → ℝ) :
    IsDesingularizingFun η φ =
      (0 < η ∧ φ 0 = 0 ∧ ContinuousOn φ (desingIco η) ∧ ContDiffOn ℝ 1 φ (desingIoo η) ∧
        ConcaveOn ℝ (desingIco η) φ ∧ ∀ s ∈ desingIoo η, 0 < deriv φ s) := rfl

/-- Simplification equivalence for `IsDesingularizingFun`. -/
@[simp, grind =] theorem isDesingularizingFun_iff {η : ℝ≥0∞} {φ : ℝ → ℝ} :
    IsDesingularizingFun η φ ↔
      0 < η ∧ φ 0 = 0 ∧ ContinuousOn φ (desingIco η) ∧ ContDiffOn ℝ 1 φ (desingIoo η) ∧
        ConcaveOn ℝ (desingIco η) φ ∧ ∀ s ∈ desingIoo η, 0 < deriv φ s := Iff.rfl

namespace IsDesingularizingFun

/-- The horizon `η` of a desingularizing function is strictly positive. -/
theorem eta_pos {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) : 0 < η := h.1

/-- Every desingularizing function vanishes at `0`. -/
theorem map_zero {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) : φ 0 = 0 := h.2.1

/-- Every desingularizing function is continuous on `desingIco η`. -/
theorem continuousOn {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    ContinuousOn φ (desingIco η) := h.2.2.1

/-- Every desingularizing function is `C¹` on `desingIoo η`. -/
theorem contDiffOn {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    ContDiffOn ℝ 1 φ (desingIoo η) := h.2.2.2.1

/-- Every desingularizing function is concave on `desingIco η`. -/
theorem concaveOn {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    ConcaveOn ℝ (desingIco η) φ := h.2.2.2.2.1

/-- Every desingularizing function has strictly positive derivative on `desingIoo η`. -/
theorem deriv_pos {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {s : ℝ}
    (hs : s ∈ desingIoo η) : 0 < deriv φ s := h.2.2.2.2.2 s hs

/-- Every desingularizing function is differentiable at each point of `desingIoo η`. -/
theorem differentiableAt {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {s : ℝ}
    (hs : s ∈ desingIoo η) : DifferentiableAt ℝ φ s :=
  (h.contDiffOn.contDiffAt ((isOpen_desingIoo η).mem_nhds hs)).differentiableAt one_ne_zero

/-- The derivative `deriv φ` of a desingularizing function is continuous on `desingIoo η`. -/
theorem continuousOn_deriv {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    ContinuousOn (deriv φ) (desingIoo η) :=
  h.contDiffOn.continuousOn_deriv_of_isOpen (isOpen_desingIoo η) le_rfl

/-- Restriction of a desingularizing function to a smaller positive horizon `0 < η' ≤ η`. -/
theorem mono {η' η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) (hη' : 0 < η')
    (hle : η' ≤ η) : IsDesingularizingFun η' φ :=
  ⟨hη', h.map_zero, h.continuousOn.mono (desingIco_mono hle),
    h.contDiffOn.mono (desingIoo_mono hle),
    h.concaveOn.subset (desingIco_mono hle) (convex_desingIco η'),
    fun _ hs ↦ h.deriv_pos (desingIoo_mono hle hs)⟩

/-- Positive scalar multiples `c * φ` (`0 < c`) of a desingularizing function remain in
`IsDesingularizingFun η`. -/
theorem const_mul {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {c : ℝ} (hc : 0 < c) :
    IsDesingularizingFun η (fun s ↦ c * φ s) := by
  refine ⟨h.eta_pos, by simp [h.map_zero], continuousOn_const.mul h.continuousOn,
    contDiffOn_const.mul h.contDiffOn, h.concaveOn.smul hc.le, fun s hs ↦ ?_⟩
  rw [deriv_const_mul c (h.differentiableAt hs)]
  exact mul_pos hc (h.deriv_pos hs)

/-- Every desingularizing function on `desingIco η` is strictly increasing on `desingIco η`. -/
theorem strictMonoOn {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    StrictMonoOn φ (desingIco η) := by
  refine strictMonoOn_of_deriv_pos (convex_desingIco η) h.continuousOn ?_
  rw [interior_desingIco]
  exact fun _ hs ↦ h.deriv_pos hs

/-- Every desingularizing function on `desingIco η` is monotone on `desingIco η`. -/
theorem monotoneOn {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    MonotoneOn φ (desingIco η) :=
  h.strictMonoOn.monotoneOn

/-- Every desingularizing function is strictly positive on `desingIoo η`. -/
theorem pos {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {s : ℝ}
    (hs : s ∈ desingIoo η) : 0 < φ s := by
  rw [← h.map_zero]
  exact h.strictMonoOn (zero_mem_desingIco.2 h.eta_pos) (desingIoo_subset_desingIco η hs) hs.1

/-- Every desingularizing function is nonnegative on `desingIco η`. -/
theorem nonneg {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {s : ℝ}
    (hs : s ∈ desingIco η) : 0 ≤ φ s := by
  rw [← h.map_zero]
  exact h.monotoneOn (zero_mem_desingIco.2 h.eta_pos) hs hs.1

/-- Right-continuity of a desingularizing function at `0`: `φ s → 0` along `𝓝[≥] 0`. -/
theorem tendsto_nhdsWithin_Ici_zero {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    Tendsto φ (𝓝[≥] 0) (𝓝 0) := by
  have h0 : ContinuousWithinAt φ (desingIco η) 0 :=
    h.continuousOn 0 (zero_mem_desingIco.2 h.eta_pos)
  rw [ContinuousWithinAt, h.map_zero] at h0
  refine h0.mono_left (nhdsWithin_le_iff.2 ?_)
  rcases eq_or_ne η ⊤ with rfl | hne
  · rw [desingIco_top]
    exact self_mem_nhdsWithin
  · have hpos : 0 < η.toReal := ENNReal.toReal_pos h.eta_pos.ne' hne
    rw [← ENNReal.ofReal_toReal hne, desingIco_ofReal]
    exact Ico_mem_nhdsGE hpos

/-- For every `ε > 0`, there exists a finite positive threshold `η' > 0` with
`ENNReal.ofReal η' < η` and `φ η' < ε`. -/
theorem exists_pos_lt {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' < η ∧ φ η' < ε := by
  have hev1 : ∀ᶠ s : ℝ in 𝓝[≥] 0, φ s < ε :=
    h.tendsto_nhdsWithin_Ici_zero.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ s : ℝ in 𝓝[≥] 0, s ∈ desingIco η := by
    rcases eq_or_ne η ⊤ with rfl | hne
    · rw [desingIco_top]
      exact self_mem_nhdsWithin
    · rw [← ENNReal.ofReal_toReal hne, desingIco_ofReal]
      exact Ico_mem_nhdsGE (ENNReal.toReal_pos h.eta_pos.ne' hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hev1.and hev2)
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Ici 0 := by
    refine ⟨?_, (half_pos hδ_pos).le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨hφε, hico⟩ := hδ hmem
  exact ⟨hico.2, hφε⟩

/-- The derivative of a desingularizing function is antitone on `desingIoo η`. -/
theorem antitoneOn_deriv {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) :
    AntitoneOn (deriv φ) (desingIoo η) :=
  (h.concaveOn.subset (desingIoo_subset_desingIco η) (convex_desingIoo η)).antitoneOn_deriv
    fun _ hs ↦ h.differentiableAt hs

/-- **Concave tangent inequality** for `IsDesingularizingFun`: for every `u ∈ desingIco η` and
`s ∈ desingIoo η`, `φ u - φ s ≤ deriv φ s * (u - s)`. -/
theorem sub_le_deriv_mul_sub {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {u s : ℝ}
    (hu : u ∈ desingIco η) (hs : s ∈ desingIoo η) :
    φ u - φ s ≤ deriv φ s * (u - s) := by
  have hs' : s ∈ desingIco η := desingIoo_subset_desingIco η hs
  rcases lt_trichotomy u s with hlt | rfl | hgt
  · have hslope := h.concaveOn.deriv_le_slope hu hs' hlt (h.differentiableAt hs)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hslope
    linarith
  · simp
  · have hslope := h.concaveOn.slope_le_deriv hs' hu hgt (h.differentiableAt hs)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hslope
    linarith

/-- Rearranged concave tangent upper bound: `φ u ≤ φ s + deriv φ s * (u - s)` for `u ∈ desingIco η`
and `s ∈ desingIoo η`. -/
theorem le_add_deriv_mul_sub {η : ℝ≥0∞} {φ : ℝ → ℝ} (h : IsDesingularizingFun η φ) {u s : ℝ}
    (hu : u ∈ desingIco η) (hs : s ∈ desingIoo η) :
    φ u ≤ φ s + deriv φ s * (u - s) := by
  linarith [h.sub_le_deriv_mul_sub hu hs]

/-! ### Reusable proximal step-length and telescoping bounds -/

/-- **Single-step proximal desingularization inequality.** Given three consecutive iterates
`x_prev, x_curr, x_next` in a seminormed group, positive step size `τ > 0`, and nonnegative energy
gaps `e_curr ∈ desingIco η`, `0 ≤ e_next` satisfying the proximal quadratic decrease
`e_next + ‖x_next - x_curr‖ ^ 2 / (2 * τ) ≤ e_curr` and the `KL` step bound
`0 < e_curr → τ ≤ deriv φ e_curr * ‖x_curr - x_prev‖`, one has
`2 * ‖x_next - x_curr‖ ≤ ‖x_curr - x_prev‖ + 2 * (φ e_curr - φ e_next)`. -/
theorem two_mul_norm_sub_le_of_proximal_step {E : Type*} [SeminormedAddCommGroup E]
    {η : ℝ≥0∞} {φ : ℝ → ℝ} (hφ : IsDesingularizingFun η φ)
    {τ e_curr e_next : ℝ} (hτ : 0 < τ) (he_curr : e_curr ∈ desingIco η) (he_next_nn : 0 ≤ e_next)
    {x_prev x_curr x_next : E}
    (hdec : e_next + ‖x_next - x_curr‖ ^ 2 / (2 * τ) ≤ e_curr)
    (hkl : 0 < e_curr → τ ≤ deriv φ e_curr * ‖x_curr - x_prev‖) :
    2 * ‖x_next - x_curr‖ ≤ ‖x_curr - x_prev‖ + 2 * (φ e_curr - φ e_next) := by
  have hsq_nn : 0 ≤ ‖x_next - x_curr‖ ^ 2 / (2 * τ) := by positivity
  have he_le : e_next ≤ e_curr := by linarith
  have he_next : e_next ∈ desingIco η :=
    ⟨he_next_nn, (ENNReal.ofReal_le_ofReal he_le).trans_lt he_curr.2⟩
  rcases eq_or_lt_of_le he_curr.1 with he0 | he_pos
  · have he_next0 : e_next = 0 := le_antisymm (he_le.trans_eq he0.symm) he_next_nn
    have hdiv_le : ‖x_next - x_curr‖ ^ 2 / (2 * τ) ≤ 0 := by linarith
    have hmul : ‖x_next - x_curr‖ ^ 2 ≤ 0 := by
      have h2τ : (0 : ℝ) < 2 * τ := by positivity
      have h1 := mul_le_mul_of_nonneg_left hdiv_le h2τ.le
      rwa [mul_div_cancel₀ _ h2τ.ne', mul_zero] at h1
    have hnorm0 : ‖x_next - x_curr‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x_next - x_curr)]) (norm_nonneg _)
    rw [hnorm0, ← he0, he_next0, sub_self, mul_zero, add_zero]
    linarith [norm_nonneg (x_curr - x_prev)]
  · have hs_oo : e_curr ∈ desingIoo η := ⟨he_pos, he_curr.2⟩
    have hd_pos : 0 < deriv φ e_curr := hφ.deriv_pos hs_oo
    have hτ_le : τ ≤ deriv φ e_curr * ‖x_curr - x_prev‖ := hkl he_pos
    have hprev_pos : 0 < ‖x_curr - x_prev‖ := by
      by_contra! hle
      have h0 : ‖x_curr - x_prev‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at hτ_le
      linarith
    have htan := hφ.sub_le_deriv_mul_sub he_next hs_oo
    have hdiff_le : e_next - e_curr ≤ -(‖x_next - x_curr‖ ^ 2 / (2 * τ)) := by linarith
    have hmul_tan : deriv φ e_curr * (e_next - e_curr) ≤
        -(deriv φ e_curr * ‖x_next - x_curr‖ ^ 2 / (2 * τ)) := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_le hd_pos.le
      linarith [show deriv φ e_curr * -(‖x_next - x_curr‖ ^ 2 / (2 * τ)) =
        -(deriv φ e_curr * ‖x_next - x_curr‖ ^ 2 / (2 * τ)) by ring]
    have hratio : ‖x_next - x_curr‖ ^ 2 / (2 * ‖x_curr - x_prev‖) ≤
        deriv φ e_curr * ‖x_next - x_curr‖ ^ 2 / (2 * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : τ * ‖x_next - x_curr‖ ^ 2 ≤
          (deriv φ e_curr * ‖x_curr - x_prev‖) * ‖x_next - x_curr‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _)
      linarith
    have hφ_bound : ‖x_next - x_curr‖ ^ 2 / ‖x_curr - x_prev‖ ≤ 2 * (φ e_curr - φ e_next) := by
      linarith [show 2 * (‖x_next - x_curr‖ ^ 2 / (2 * ‖x_curr - x_prev‖)) =
        ‖x_next - x_curr‖ ^ 2 / ‖x_curr - x_prev‖ by field_simp [hprev_pos.ne']]
    have hamgm : 2 * ‖x_next - x_curr‖ ≤
        ‖x_curr - x_prev‖ + ‖x_next - x_curr‖ ^ 2 / ‖x_curr - x_prev‖ := by
      have hsq : 0 ≤ (‖x_next - x_curr‖ - ‖x_curr - x_prev‖) ^ 2 := sq_nonneg _
      have hmul : 2 * ‖x_next - x_curr‖ * ‖x_curr - x_prev‖ ≤
          ‖x_curr - x_prev‖ ^ 2 + ‖x_next - x_curr‖ ^ 2 := by nlinarith
      have hdiv := (le_div_iff₀ hprev_pos).2 hmul
      have hadd : (‖x_curr - x_prev‖ ^ 2 + ‖x_next - x_curr‖ ^ 2) / ‖x_curr - x_prev‖ =
          ‖x_curr - x_prev‖ + ‖x_next - x_curr‖ ^ 2 / ‖x_curr - x_prev‖ := by
        field_simp [hprev_pos.ne']
      linarith
    linarith

/-- Exact telescoping proximal step-length sum on `{1, ..., j}` before dropping
`- 2 * φ (e (j + 1))`. -/
private lemma two_mul_sum_Icc_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {φ : ℝ → ℝ} {x : ℕ → E} {e : ℕ → ℝ} (j : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ j →
      2 * ‖x (k + 1) - x k‖ ≤ ‖x k - x (k - 1)‖ + 2 * (φ (e k) - φ (e (k + 1)))) :
    2 * (∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖) ≤
      (∑ k ∈ Finset.Icc 1 j, ‖x k - x (k - 1)‖) + 2 * (φ (e 1) - φ (e (j + 1))) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hih := ih (fun k hk1 hkm ↦ hstep k hk1 (hkm.trans (Nat.le_succ m)))
    have hlast := hstep (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) le_rfl
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), mul_add]
    linarith

private lemma sum_Icc_shift_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (j : ℕ) :
    (∑ k ∈ Finset.Icc 1 j, ‖x k - x (k - 1)‖) + ‖x (j + 1) - x j‖ =
      ‖x 1 - x 0‖ + ∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖ := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    simp only [Nat.add_sub_cancel]
    linarith

/-- **Telescoping proximal step-length inequality** on `{1, ..., j}`: if
`2 * ‖x (k + 1) - x k‖ ≤ ‖x k - x (k - 1)‖ + 2 * (φ (e k) - φ (e (k + 1)))` holds for all
`1 ≤ k ≤ j`, with `e 0, e 1, e (j + 1) ∈ desingIco η` and `e 1 ≤ e 0`, then
`(∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖) + ‖x (j + 1) - x j‖ ≤ ‖x 1 - x 0‖ + 2 * φ (e 0)` and
`‖x (j + 1) - x 0‖ ≤ 2 * ‖x 1 - x 0‖ + 2 * φ (e 0)`. -/
theorem sum_Icc_norm_sub_le_of_proximal_steps {E : Type*} [SeminormedAddCommGroup E]
    {η : ℝ≥0∞} {φ : ℝ → ℝ} (hφ : IsDesingularizingFun η φ)
    {x : ℕ → E} {e : ℕ → ℝ} {j : ℕ}
    (he0 : e 0 ∈ desingIco η) (he1 : e 1 ∈ desingIco η) (hej : e (j + 1) ∈ desingIco η)
    (he10 : e 1 ≤ e 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ j →
      2 * ‖x (k + 1) - x k‖ ≤ ‖x k - x (k - 1)‖ + 2 * (φ (e k) - φ (e (k + 1)))) :
    (∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖) + ‖x (j + 1) - x j‖ ≤
      ‖x 1 - x 0‖ + 2 * φ (e 0) ∧
      ‖x (j + 1) - x 0‖ ≤ 2 * ‖x 1 - x 0‖ + 2 * φ (e 0) := by
  have htel := two_mul_sum_Icc_norm_sub_le j hstep
  have hshift := sum_Icc_shift_norm_sub x j
  have hφ10 : φ (e 1) ≤ φ (e 0) := hφ.monotoneOn he1 he0 he10
  have hφj_nn : 0 ≤ φ (e (j + 1)) := hφ.nonneg hej
  have hsum_le : (∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖) + ‖x (j + 1) - x j‖ ≤
      ‖x 1 - x 0‖ + 2 * φ (e 0) := by
    linarith
  have hnorm_sum : ‖x (j + 1) - x 0‖ ≤ ‖x 1 - x 0‖ + ∑ k ∈ Finset.Icc 1 j, ‖x (k + 1) - x k‖ := by
    clear htel hshift hφ10 hφj_nn hsum_le hstep he0 he1 hej he10
    induction j with
    | zero => simp
    | succ m ih =>
      have htri : ‖x (m + 1 + 1) - x 0‖ ≤ ‖x (m + 1 + 1) - x (m + 1)‖ + ‖x (m + 1) - x 0‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (x (m + 1 + 1) - x (m + 1))
          (x (m + 1) - x 0)
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
      linarith
  exact ⟨hsum_le, by linarith [norm_nonneg (x (j + 1) - x j)]⟩

end IsDesingularizingFun

/-! ### Equivalence with `TauCeti.IsDesingularizingOn` and power profiles -/

/-- A concave function that is differentiable on an open interval has continuous derivative there,
via secant-slope sandwiching on left/right neighborhoods. -/
private lemma continuousOn_deriv_of_concaveOn_of_isOpen {s : Set ℝ} (hs_open : IsOpen s)
    {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ s φ)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ φ x) : ContinuousOn (deriv φ) s := by
  intro x₀ hx₀
  have hanti : AntitoneOn (deriv φ) s := hconc.antitoneOn_deriv hdiff
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hs_open x₀ hx₀
  have hsub_oo : Ioo (x₀ - r) (x₀ + r) ⊆ s := fun z hz ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmem_gt (t : ℝ) (ht : t ∈ Ioo 0 (r / 2)) : x₀ + t ∈ s :=
    hsub_oo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem_lt (t : ℝ) (ht : t ∈ Ioo 0 (r / 2)) : x₀ - t ∈ s :=
    hsub_oo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmono_right : Tendsto (fun t : ℝ ↦ deriv φ (x₀ + t)) (𝓝[>] 0) (𝓝 (deriv φ x₀)) := by
    rw [tendsto_order]
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · have hslope : Tendsto (fun t : ℝ ↦ (φ (x₀ + t) - φ x₀) / t) (𝓝[>] 0) (𝓝 (deriv φ x₀)) := by
        have hd := (hdiff x₀ hx₀).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd
        have hcomp : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[>] 0) (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.add continuous_id).tendsto' 0 x₀ (add_zero x₀)).mono_left
              nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact ne_of_gt (by linarith)
        refine (hd.comp hcomp).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [slope_def_field]
      obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
        Metric.mem_nhdsWithin_iff.1 (hslope.eventually (Ioi_mem_nhds hl))
      set δ := min (t₁ / 2) (r / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos ht₁_pos) (by positivity)
      have hδ_lt_t₁ : δ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁_pos)
      have hδ_lt_r : δ < r / 2 := (min_le_right _ _).trans_lt (by linarith)
      have hmem_δ : δ ∈ Metric.ball (0 : ℝ) t₁ ∩ Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_t₁, hδ_pos⟩
      have hl_slope : l < (φ (x₀ + δ) - φ x₀) / δ := ht₁ hmem_δ
      have hcont_chord : ContinuousAt (fun t : ℝ ↦ (φ (x₀ + δ) - φ (x₀ + t)) / (δ - t)) 0 := by
        refine ContinuousAt.div (continuousAt_const.sub ?_)
          (continuousAt_const.sub continuousAt_id) (by linarith)
        rw [ContinuousAt, add_zero]
        exact (hdiff x₀ hx₀).continuousAt.tendsto.comp
          ((continuous_const.add continuous_id).tendsto' 0 x₀ (add_zero x₀))
      have hchord_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, l < (φ (x₀ + δ) - φ (x₀ + t)) / (δ - t) :=
        nhdsWithin_le_nhds (hcont_chord.eventually (lt_mem_nhds (by
          simpa only [add_zero, sub_zero] using hl_slope)))
      filter_upwards [Ioo_mem_nhdsGT hδ_pos, hchord_ev] with t ht hlt_chord
      have ht_mem : x₀ + t ∈ s := hmem_gt t ⟨ht.1, ht.2.trans hδ_lt_r⟩
      have hδ_mem : x₀ + δ ∈ s := hmem_gt δ ⟨hδ_pos, hδ_lt_r⟩
      have hsec := hconc.slope_le_deriv ht_mem hδ_mem (by linarith [ht.2])
        (hdiff (x₀ + t) ht_mem)
      have hslope_eq : (φ (x₀ + δ) - φ (x₀ + t)) / (δ - t) = slope φ (x₀ + t) (x₀ + δ) := by
        rw [slope_def_field]; ring
      exact hlt_chord.trans_le (hslope_eq ▸ hsec)
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r / 2)] with t ht
      exact (hanti hx₀ (hmem_gt t ht) (by linarith [ht.1])).trans_lt hu
  have hmono_left : Tendsto (fun t : ℝ ↦ deriv φ (x₀ - t)) (𝓝[>] 0) (𝓝 (deriv φ x₀)) := by
    rw [tendsto_order]
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r / 2)] with t ht
      exact hl.trans_le (hanti (hmem_lt t ht) hx₀ (by linarith [ht.1]))
    · have hslope : Tendsto (fun t : ℝ ↦ (φ x₀ - φ (x₀ - t)) / t) (𝓝[>] 0) (𝓝 (deriv φ x₀)) := by
        have hd := (hdiff x₀ hx₀).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd
        have hcomp : Tendsto (fun t : ℝ ↦ x₀ - t) (𝓝[>] 0) (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.sub continuous_id).tendsto' 0 x₀ (sub_zero x₀)).mono_left
              nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact ne_of_lt (by linarith)
        refine (hd.comp hcomp).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [Function.comp_apply, slope_def_field]
        ring
      obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
        Metric.mem_nhdsWithin_iff.1 (hslope.eventually (Iio_mem_nhds hu))
      set δ := min (t₁ / 2) (r / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos ht₁_pos) (by positivity)
      have hδ_lt_t₁ : δ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁_pos)
      have hδ_lt_r : δ < r / 2 := (min_le_right _ _).trans_lt (by linarith)
      have hmem_δ : δ ∈ Metric.ball (0 : ℝ) t₁ ∩ Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_t₁, hδ_pos⟩
      have hu_slope : (φ x₀ - φ (x₀ - δ)) / δ < u := ht₁ hmem_δ
      have hcont_chord : ContinuousAt (fun t : ℝ ↦ (φ (x₀ - t) - φ (x₀ - δ)) / (δ - t)) 0 := by
        refine ContinuousAt.div (ContinuousAt.sub ?_ continuousAt_const)
          (continuousAt_const.sub continuousAt_id) (by linarith)
        rw [ContinuousAt, sub_zero]
        exact (hdiff x₀ hx₀).continuousAt.tendsto.comp
          ((continuous_const.sub continuous_id).tendsto' 0 x₀ (sub_zero x₀))
      have hchord_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ (x₀ - t) - φ (x₀ - δ)) / (δ - t) < u :=
        nhdsWithin_le_nhds (hcont_chord.eventually (gt_mem_nhds (by
          simpa only [sub_zero] using hu_slope)))
      filter_upwards [Ioo_mem_nhdsGT hδ_pos, hchord_ev] with t ht hlt_chord
      have ht_mem : x₀ - t ∈ s := hmem_lt t ⟨ht.1, ht.2.trans hδ_lt_r⟩
      have hδ_mem : x₀ - δ ∈ s := hmem_lt δ ⟨hδ_pos, hδ_lt_r⟩
      have hsec := hconc.deriv_le_slope hδ_mem ht_mem (by linarith [ht.2])
        (hdiff (x₀ - t) ht_mem)
      have hslope_eq : slope φ (x₀ - δ) (x₀ - t) = (φ (x₀ - t) - φ (x₀ - δ)) / (δ - t) := by
        rw [slope_def_field]; ring
      exact hsec.trans_lt (hslope_eq ▸ hlt_chord)
  have hgt_lim : Tendsto (deriv φ) (𝓝[>] x₀) (𝓝 (deriv φ x₀)) := by
    have hmap : Tendsto (fun z : ℝ ↦ z - x₀) (𝓝[>] x₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.sub continuous_const).tendsto' x₀ 0 (sub_self x₀)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_pos.2 hz
    exact (hmono_right.comp hmap).congr fun z ↦ by simp [add_sub_cancel]
  have hlt_lim : Tendsto (deriv φ) (𝓝[<] x₀) (𝓝 (deriv φ x₀)) := by
    have hmap : Tendsto (fun z : ℝ ↦ x₀ - z) (𝓝[<] x₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto' x₀ 0 (sub_self x₀)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_pos.2 hz
    exact (hmono_left.comp hmap).congr fun z ↦ by simp [sub_sub_cancel]
  rw [continuousWithinAt_iff_continuousAt (hs_open.mem_nhds hx₀),
    continuousAt_iff_continuous_left_right]
  refine ⟨?_, ?_⟩
  · exact (continuousWithinAt_Iio_iff_Iic.1 hlt_lim)
  · exact (continuousWithinAt_Ioi_iff_Ici.1 hgt_lim)

/-- For any finite positive horizon `η₀ > 0`, `IsDesingularizingFun (ENNReal.ofReal η₀) φ` is
equivalent to `TauCeti.IsDesingularizingOn η₀ φ`. -/
theorem isDesingularizingFun_ofReal_iff {η₀ : ℝ} (hη₀ : 0 < η₀) {φ : ℝ → ℝ} :
    IsDesingularizingFun (ENNReal.ofReal η₀) φ ↔ TauCeti.IsDesingularizingOn η₀ φ := by
  constructor
  · intro h
    refine ⟨hη₀, h.map_zero, ?_, ?_, ?_⟩
    · simpa [desingIco_ofReal] using h.continuousOn
    · simpa [desingIco_ofReal] using h.concaveOn
    · intro r hr
      have hr' : r ∈ desingIoo (ENNReal.ofReal η₀) := by simpa [desingIoo_ofReal] using hr
      exact ⟨h.differentiableAt hr', h.deriv_pos hr'⟩
  · intro h
    refine ⟨ENNReal.ofReal_pos.2 hη₀, h.map_zero, ?_, ?_, ?_, ?_⟩
    · simpa [desingIco_ofReal] using h.continuousOn
    · rw [desingIoo_ofReal, show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      have hdiff_on : DifferentiableOn ℝ φ (Ioo 0 η₀) :=
        fun r hr ↦ (h.differentiableAt hr).differentiableWithinAt
      have hcont_deriv : ContinuousOn (deriv φ) (Ioo 0 η₀) :=
        continuousOn_deriv_of_concaveOn_of_isOpen isOpen_Ioo
          (h.concaveOn.subset Ioo_subset_Ico_self (convex_Ioo 0 η₀))
          fun r hr ↦ h.differentiableAt hr
      exact ⟨hdiff_on, by simp, contDiffOn_zero.2 hcont_deriv⟩
    · simpa [desingIco_ofReal] using h.concaveOn
    · intro s hs
      rw [desingIoo_ofReal] at hs
      exact h.deriv_pos hs

/-- Power desingularizing profile `s ↦ c * s ^ α` on `(0, ∞)`, extended by `0` on `(-∞, 0]`. -/
def powerDesingFun (c α s : ℝ) : ℝ :=
  if 0 < s then c * s ^ α else 0

/-- Defining formula of `powerDesingFun`. -/
theorem powerDesingFun_def (c α s : ℝ) :
    powerDesingFun c α s = if 0 < s then c * s ^ α else 0 := rfl

/-- Evaluation of `powerDesingFun` on positive arguments `0 < s`. -/
@[simp, grind =] theorem powerDesingFun_of_pos {c α s : ℝ} (hs : 0 < s) :
    powerDesingFun c α s = c * s ^ α := by
  rw [powerDesingFun_def, ite_eq_left_iff]
  exact fun h ↦ absurd hs h

/-- Evaluation of `powerDesingFun` on nonpositive arguments `s ≤ 0`. -/
@[simp, grind =] theorem powerDesingFun_of_nonpos {c α s : ℝ} (hs : s ≤ 0) :
    powerDesingFun c α s = 0 := by
  rw [powerDesingFun_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hs.not_gt

/-- `powerDesingFun` equals `c * s ^ α` for all `0 ≤ s` whenever `0 < α`. -/
theorem powerDesingFun_eq_mul_rpow_of_nonneg {c α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    powerDesingFun c α s = c * s ^ α := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [Real.zero_rpow hα.ne']
  · exact powerDesingFun_of_pos hpos

/-- For `0 < c` and `α ∈ Set.Ioc 0 1`, `powerDesingFun c α` belongs to `IsDesingularizingFun ⊤`
(and hence to `IsDesingularizingFun η` for every `0 < η`). -/
theorem isDesingularizingFun_top_powerDesingFun {c α : ℝ} (hc : 0 < c) (hα : α ∈ Ioc 0 1) :
    IsDesingularizingFun ⊤ (powerDesingFun c α) := by
  have heq : EqOn (powerDesingFun c α) (fun s ↦ c * s ^ α) (Ici 0) :=
    fun _ hs ↦ powerDesingFun_eq_mul_rpow_of_nonneg hα.1 hs
  have hcont : ContinuousOn (powerDesingFun c α) (desingIco ⊤) := by
    rw [desingIco_top]
    refine ContinuousOn.congr ?_ heq
    exact continuousOn_const.mul (Real.continuous_rpow_const hα.1.le).continuousOn
  have hconc : ConcaveOn ℝ (desingIco ⊤) (powerDesingFun c α) := by
    rw [desingIco_top]
    exact ((Real.concaveOn_rpow hα.1.le hα.2).smul hc.le).congr heq.symm
  have hderiv (s : ℝ) (hs : s ∈ Ioi 0) :
      HasDerivAt (powerDesingFun c α) (c * α * s ^ (α - 1)) s := by
    have hd := (Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs.ne')).const_mul c
    have hd' : HasDerivAt (fun t : ℝ ↦ c * t ^ α) (c * α * s ^ (α - 1)) s := by
      simpa [mul_assoc] using hd
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact powerDesingFun_of_pos ht
  have hcd : ContDiffOn ℝ 1 (powerDesingFun c α) (desingIoo ⊤) := by
    rw [desingIoo_top, show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have heq_deriv : EqOn (deriv (powerDesingFun c α)) (fun s ↦ c * α * s ^ (α - 1)) (Ioi 0) :=
      fun s hs ↦ (hderiv s hs).deriv
    refine ContinuousOn.congr ?_ heq_deriv
    refine continuousOn_const.mul ?_
    exact fun s (hs : 0 < s) ↦
      (Real.continuousAt_rpow_const s (α - 1) (Or.inl hs.ne')).continuousWithinAt
  refine ⟨bot_lt_top, powerDesingFun_of_nonpos le_rfl, hcont, hcd, hconc, fun s hs ↦ ?_⟩
  rw [desingIoo_top] at hs
  rw [(hderiv s hs).deriv]
  exact mul_pos (mul_pos hc hα.1) (Real.rpow_pos_of_pos hs _)

/-- For `0 < η`, `0 < c`, and `α ∈ Set.Ioc 0 1`, `powerDesingFun c α` belongs to
`IsDesingularizingFun η`. -/
theorem isDesingularizingFun_powerDesingFun {η : ℝ≥0∞} (hη : 0 < η) {c α : ℝ} (hc : 0 < c)
    (hα : α ∈ Ioc 0 1) : IsDesingularizingFun η (powerDesingFun c α) :=
  (isDesingularizingFun_top_powerDesingFun hc hα).mono hη le_top

/-- Derivative formula `deriv (powerDesingFun c α) s = c * α * s ^ (α - 1)` for `0 < s`. -/
theorem deriv_powerDesingFun {c α s : ℝ} (hs : 0 < s) :
    deriv (powerDesingFun c α) s = c * α * s ^ (α - 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ α) (c * α * s ^ (α - 1)) s := by
    simpa [mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs.ne')).const_mul c
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact powerDesingFun_of_pos ht

/-- `TauCeti.lojasiewiczProfile c θ` belongs to `IsDesingularizingFun η` for every `η : ℝ≥0∞`
with `0 < η`, `0 < c`, and `θ ∈ Set.Ico 0 1`. -/
theorem isDesingularizingFun_lojasiewiczProfile {η : ℝ≥0∞} (hη : 0 < η) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ico 0 1) : IsDesingularizingFun η (TauCeti.lojasiewiczProfile c θ) := by
  have heq : TauCeti.lojasiewiczProfile c θ = powerDesingFun (c / (1 - θ)) (1 - θ) := by
    ext s
    rw [TauCeti.lojasiewiczProfile_def, powerDesingFun_def]
  rw [heq]
  exact isDesingularizingFun_powerDesingFun hη (div_pos hc (sub_pos.2 hθ.2))
    ⟨sub_pos.2 hθ.2, by linarith [hθ.1]⟩

/-! ### Growth error bound, quadratic growth, and convex KL predicates -/

/-- The global minimizer set `argminSet f = {x : X | IsMinOn f Set.univ x}` of `f : X → EReal`. -/
def argminSet {X : Type*} (f : X → EReal) : Set X :=
  {x : X | IsMinOn f Set.univ x}

/-- Defining formula of `argminSet`. -/
theorem argminSet_def {X : Type*} (f : X → EReal) :
    argminSet f = {x : X | IsMinOn f Set.univ x} := rfl

/-- Membership characterization for `argminSet`. -/
@[simp, grind =] theorem mem_argminSet_iff {X : Type*} {f : X → EReal} {x : X} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x := Iff.rfl

/-- Every minimizer `xBar ∈ argminSet f` of a proper functional `f` has finite value. -/
theorem apply_ne_top_and_ne_bot_of_mem_argminSet {X : Type*} {f : X → EReal}
    (hf : TauCeti.IsProper f) {xBar : X} (hxBar : xBar ∈ argminSet f) :
    f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact ⟨ne_top_of_le_ne_top hx₀ (isMinOn_univ_iff.1 hxBar x₀), hf.ne_bot xBar⟩

/-- `Metric.infEDist` guard lemma for `KL` inequalities: for `0 < s`,
`1 ≤ ENNReal.ofReal s * Metric.infEDist 0 A ↔ ∀ ξ ∈ A, 1 ≤ s * ‖ξ‖`. In particular, when
`A = ∅`, both sides hold (`Metric.infEDist 0 ∅ = ⊤`, avoiding Mathlib's `Metric.infDist 0 ∅ = 0`).
-/
@[simp] theorem one_le_ofReal_mul_infEDist_zero_iff {X : Type*} [SeminormedAddCommGroup X]
    {s : ℝ} (hs : 0 < s) {A : Set X} :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal s * Metric.infEDist (0 : X) A ↔ ∀ ξ ∈ A, 1 ≤ s * ‖ξ‖ := by
  rw [Metric.infEDist]
  constructor
  · intro h ξ hξ
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s * edist (0 : X) ξ :=
      h.trans (mul_le_mul_of_nonneg_left (iInf₂_le ξ hξ) zero_le)
    rwa [eDist_eq_eNorm_sub, zero_sub, eNorm_neg, ← ofReal_norm,
      ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  · intro h
    by_cases hA : A.Nonempty
    · obtain ⟨ξ₀, hξ₀⟩ := hA
      have : Nonempty A := ⟨⟨ξ₀, hξ₀⟩⟩
      rw [iInf_subtype', ENNReal.mul_iInf (by simp)]
      simp only [le_iInf_iff, Subtype.forall]
      intro ξ hξ
      have h1 := h ξ hξ
      rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul hs.le, ofReal_norm, ← eNorm_neg, ← zero_sub,
        ← eDist_eq_eNorm_sub] at h1
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      simp [hA, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.2 hs))]

/-- When `A` is nonempty and `0 < s`, `1 ≤ ENNReal.ofReal s * Metric.infEDist 0 A` is also
equivalent to the real distance inequality `1 ≤ s * Metric.infDist 0 A`. -/
theorem one_le_ofReal_mul_infEDist_zero_iff_infDist {X : Type*}
    [NormedAddCommGroup X] {s : ℝ} (hs : 0 < s) {A : Set X} (hA : A.Nonempty) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal s * Metric.infEDist (0 : X) A ↔
      1 ≤ s * Metric.infDist (0 : X) A := by
  rw [one_le_ofReal_mul_infEDist_zero_iff hs]
  constructor
  · intro h
    rw [mul_comm, ← div_le_iff₀ hs]
    refine (Metric.le_infDist hA).2 fun ξ hξ ↦ ?_
    rw [dist_eq_norm, zero_sub, norm_neg]
    exact (div_le_iff₀ hs).2 (by linarith [h ξ hξ])
  · intro h ξ hξ
    have hle : Metric.infDist (0 : X) A ≤ ‖ξ‖ := by
      have hd := Metric.infDist_le_dist_of_mem (x := (0 : X)) hξ
      rwa [dist_eq_norm, zero_sub, norm_neg] at hd
    exact h.trans (mul_le_mul_of_nonneg_left hle hs.le)

/-- A functional `f : X → EReal` satisfies a *growth error bound* at `xBar` with radius `r > 0`,
horizon `η ∈ (0, ∞]`, and desingularizing function `φ ∈ \mathcal{K}(0, \eta)` if
`xBar ∈ argminSet f`, `f xBar` is finite, `IsDesingularizingFun η φ`, and every
`x ∈ Metric.ball xBar r` with `f xBar ≤ f x ∧ f x < f xBar + (η : EReal)` satisfies
`Metric.infDist x (argminSet f) ≤ φ ((f x).toReal - (f xBar).toReal)`. -/
def SatisfiesGrowthErrorBoundAt {X : Type*} [PseudoMetricSpace X] (f : X → EReal)
    (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
    ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
      Metric.infDist x (argminSet f) ≤ φ ((f x).toReal - (f xBar).toReal)

/-- Defining formula of `SatisfiesGrowthErrorBoundAt`. -/
theorem satisfiesGrowthErrorBoundAt_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal)
    (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) :
    SatisfiesGrowthErrorBoundAt f xBar r η φ =
      (xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
        ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
          Metric.infDist x (argminSet f) ≤ φ ((f x).toReal - (f xBar).toReal)) := rfl

/-- Simplification equivalence for `SatisfiesGrowthErrorBoundAt`. -/
@[simp, grind =] theorem satisfiesGrowthErrorBoundAt_iff {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {xBar : X} {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ} :
    SatisfiesGrowthErrorBoundAt f xBar r η φ ↔
      xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
        ∀ x ∈ Metric.ball xBar r, f xBar ≤ f x → f x < f xBar + (η : EReal) →
          Metric.infDist x (argminSet f) ≤ φ ((f x).toReal - (f xBar).toReal) := Iff.rfl

/-- A functional `f : X → EReal` satisfies the *quadratic growth condition* at `xBar` with
constant `γ > 0`, radius `r > 0`, and horizon `η ∈ (0, ∞]` if `xBar ∈ argminSet f`, `f xBar` is
finite, and every `x ∈ Metric.ball xBar r` with `f x < f xBar + (η : EReal)` satisfies
`(Metric.infDist x (argminSet f)) ^ 2 ≤ γ * ((f x).toReal - (f xBar).toReal)`. -/
def SatisfiesQuadraticGrowthAt {X : Type*} [PseudoMetricSpace X] (f : X → EReal)
    (xBar : X) (γ r : ℝ) (η : ℝ≥0∞) : Prop :=
  xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < γ ∧ 0 < r ∧ 0 < η ∧
    ∀ x ∈ Metric.ball xBar r, f x < f xBar + (η : EReal) →
      Metric.infDist x (argminSet f) ^ 2 ≤ γ * ((f x).toReal - (f xBar).toReal)

/-- Defining formula of `SatisfiesQuadraticGrowthAt`. -/
theorem satisfiesQuadraticGrowthAt_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal)
    (xBar : X) (γ r : ℝ) (η : ℝ≥0∞) :
    SatisfiesQuadraticGrowthAt f xBar γ r η =
      (xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < γ ∧ 0 < r ∧ 0 < η ∧
        ∀ x ∈ Metric.ball xBar r, f x < f xBar + (η : EReal) →
          Metric.infDist x (argminSet f) ^ 2 ≤ γ * ((f x).toReal - (f xBar).toReal)) := rfl

/-- Simplification equivalence for `SatisfiesQuadraticGrowthAt`. -/
@[simp, grind =] theorem satisfiesQuadraticGrowthAt_iff {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {xBar : X} {γ r : ℝ} {η : ℝ≥0∞} :
    SatisfiesQuadraticGrowthAt f xBar γ r η ↔
      xBar ∈ argminSet f ∧ f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < γ ∧ 0 < r ∧ 0 < η ∧
        ∀ x ∈ Metric.ball xBar r, f x < f xBar + (η : EReal) →
          Metric.infDist x (argminSet f) ^ 2 ≤ γ * ((f x).toReal - (f xBar).toReal) := Iff.rfl

/-- `SatisfiesQuadraticGrowthAt` is equivalent to `SatisfiesGrowthErrorBoundAt` with the square-root
desingularizing function `powerDesingFun (Real.sqrt γ) (1 / 2)`. -/
theorem satisfiesGrowthErrorBoundAt_sqrt_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    {xBar : X} {γ r : ℝ} {η : ℝ≥0∞} (hγ : 0 < γ) (hr : 0 < r) (hη : 0 < η) :
    SatisfiesGrowthErrorBoundAt f xBar r η (powerDesingFun (Real.sqrt γ) (1 / 2)) ↔
      SatisfiesQuadraticGrowthAt f xBar γ r η := by
  have hφ := isDesingularizingFun_powerDesingFun hη (Real.sqrt_pos.2 hγ)
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [satisfiesGrowthErrorBoundAt_iff, satisfiesQuadraticGrowthAt_iff, hγ, hr, hη, hφ,
    true_and]
  refine and_congr_right fun hxBar ↦ and_congr_right fun htop ↦ and_congr_right fun hbot ↦ ?_
  constructor
  · intro h x hx hlt
    have hmin : f xBar ≤ f x := isMinOn_univ_iff.1 hxBar x
    have hle := h x hx hmin hlt
    have hsub : 0 ≤ (f x).toReal - (f xBar).toReal := by
      have hne_top : f x ≠ ⊤ := by
        rcases eq_or_ne η ⊤ with rfl | hne
        · simpa [EReal.coe_ennreal_top, EReal.add_top_of_ne_bot hbot] using hlt.ne
        · refine ne_top_of_lt (hlt.trans_le (le_top : f xBar + (η : EReal) ≤ ⊤))
      exact sub_nonneg.2 (EReal.toReal_le_toReal hmin hbot hne_top)
    rw [powerDesingFun_eq_mul_rpow_of_nonneg (by norm_num) hsub, ← Real.sqrt_eq_rpow] at hle
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    rwa [mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hsub] at hsq
  · intro h x hx hmin hlt
    have hne_top : f x ≠ ⊤ := by
      rcases eq_or_ne η ⊤ with rfl | hne
      · simpa [EReal.coe_ennreal_top, EReal.add_top_of_ne_bot hbot] using hlt.ne
      · refine ne_top_of_lt (hlt.trans_le (le_top : f xBar + (η : EReal) ≤ ⊤))
    have hsub : 0 ≤ (f x).toReal - (f xBar).toReal :=
      sub_nonneg.2 (EReal.toReal_le_toReal hmin hbot hne_top)
    rw [powerDesingFun_eq_mul_rpow_of_nonneg (by norm_num) hsub, ← Real.sqrt_eq_rpow]
    have hle := h x hx hlt
    rw [← Real.sqrt_mul hγ.le]
    exact Real.le_sqrt_of_sq_le hle

/-- A functional `f : X → EReal` on a real Hilbert space satisfies the *convex
Kurdyka–Łojasiewicz (`KL`) condition* at `xBar` with radius `r > 0`, horizon `η ∈ (0, ∞]`, and
desingularizing function `φ` if `f xBar` is finite, `0 < r`, `IsDesingularizingFun η φ`, and for all
`x ∈ Metric.ball xBar r` with `f xBar < f x ∧ f x < f xBar + (η : EReal)`,
`1 ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
  Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x)`. -/
def SatisfiesConvexKLAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
    ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
        Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x)

/-- Defining formula of `SatisfiesConvexKLAt`. -/
theorem satisfiesConvexKLAt_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (xBar : X) (r : ℝ) (η : ℝ≥0∞) (φ : ℝ → ℝ) :
    SatisfiesConvexKLAt f xBar r η φ =
      (f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
        ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
            Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x)) := rfl

/-- Simplification equivalence for `SatisfiesConvexKLAt`. -/
@[simp, grind =] theorem satisfiesConvexKLAt_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → EReal} {xBar : X} {r : ℝ} {η : ℝ≥0∞} {φ : ℝ → ℝ} :
    SatisfiesConvexKLAt f xBar r η φ ↔
      f xBar ≠ ⊤ ∧ f xBar ≠ ⊥ ∧ 0 < r ∧ IsDesingularizingFun η φ ∧
        ∀ x ∈ Metric.ball xBar r, f xBar < f x → f x < f xBar + (η : EReal) →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f xBar).toReal)) *
            Metric.infEDist (0 : X) (TauCeti.subdifferential (innerₗ X) f x) := Iff.rfl

end Papers.arxiv_2310_03947

end
