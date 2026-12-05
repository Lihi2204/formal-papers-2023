module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Disturbance.Basic
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCUntunedRegret
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2305_17552.BanditGPCRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Memory Length, Tuned Regret Constants, and Algebraic Scaling Bounds

Canonical logarithmic memory length `h = ⌈α⁻¹ log(2 κ³ T)⌉ + 1`, unscaled DAC comparator
geometry, transparent expected-cost/infimum shorthands, explicit dimension-free regret prefactors,
monotonicity bounds, and pure algebraic term-by-term bounds supporting Theorem 3 (`thm:34`) and
MF-GPC regret bounds from Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic Model-Free
Reinforcement Learning*, arXiv:2305.17552v1).

## Main declarations

- `Papers.arxiv_2305_17552.canonicalMemoryLength`,
  `Papers.arxiv_2305_17552.one_le_canonicalMemoryLength`,
  `Papers.arxiv_2305_17552.two_mul_kappa_cubed_mul_T_le_exp_canonicalMemoryLength`.
- `Papers.arxiv_2305_17552.frobEquiv_dacComparatorSet_unscaled_props`,
  `Papers.arxiv_2305_17552.banditGpcExpectedCost`,
  `Papers.arxiv_2305_17552.dacComparatorInfCost`.
- `Papers.arxiv_2305_17552.banditGpcConvexConstScaled`,
  `Papers.arxiv_2305_17552.banditGpcConvexConst`,
  `Papers.arxiv_2305_17552.banditGpcConvexPrefactor`,
  `Papers.arxiv_2305_17552.banditGpcConvexConstScaled_le_prefactor`,
  `Papers.arxiv_2305_17552.banditGpcConvexPrefactor_mono`.
- `Papers.arxiv_2305_17552.banditGpcSmoothConstScaled`,
  `Papers.arxiv_2305_17552.banditGpcSmoothConst`,
  `Papers.arxiv_2305_17552.banditGpcSmoothPrefactor`,
  `Papers.arxiv_2305_17552.banditGpcSmoothConstScaled_le_prefactor`,
  `Papers.arxiv_2305_17552.banditGpcSmoothPrefactor_mono`.
- `Papers.arxiv_2305_17552.convex_tuned_terms_le`,
  `Papers.arxiv_2305_17552.smooth_tuned_terms_le`.

## Source correspondence

- `proofs.tex`: `\label{thm:34}` (lines 63--68),
  `\label{eq:state_bound}` (line 120), proof of Theorem 3 (lines 155--195).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`) (Items 2, 3, and 4).
-/

public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Set

/-! ### 1. Canonical Memory Length, Unscaled Comparator Props, and Cost Shorthands -/

section CanonicalMemoryAndShorthands

/-- Canonical memory length `h = ⌈α⁻¹ * log(2 κ³ T)⌉ + 1` (`eq:state_bound`), ensuring `1 ≤ h`
and `2 κ³ T ≤ exp((h - 1) α)`. -/
@[expose] noncomputable def canonicalMemoryLength (κ α : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) + 1

/-- Definitional unfolding of `canonicalMemoryLength`. -/
theorem canonicalMemoryLength_def (κ α : ℝ) (T : ℕ) :
    canonicalMemoryLength κ α T = Nat.ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) + 1 := rfl

/-- `1 ≤ canonicalMemoryLength κ α T`. -/
theorem one_le_canonicalMemoryLength (κ α : ℝ) (T : ℕ) :
    1 ≤ canonicalMemoryLength κ α T := by
  rw [canonicalMemoryLength_def]; omega

/-- `canonicalMemoryLength κ α T` satisfies `2 * κ ^ 3 * T ≤ Real.exp ((h - 1 : ℕ) * α)` for
`1 ≤ κ`, `0 < α`, and `1 ≤ T`. -/
theorem two_mul_kappa_cubed_mul_T_le_exp_canonicalMemoryLength {κ α : ℝ} {T : ℕ}
    (hκ : 1 ≤ κ) (hα : 0 < α) (hT : 1 ≤ T) :
    2 * κ ^ 3 * (T : ℝ) ≤ Real.exp ((canonicalMemoryLength κ α T - 1 : ℕ) * α) := by
  rw [canonicalMemoryLength_def, Nat.add_sub_cancel]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have harg_ge_2 : 2 ≤ 2 * κ ^ 3 * (T : ℝ) := by
    have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have harg_pos : 0 < 2 * κ ^ 3 * (T : ℝ) := by linarith
  have hceil := Nat.le_ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ)))
  have hmul : Real.log (2 * κ ^ 3 * (T : ℝ)) ≤
      (Nat.ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) : ℝ) * α := by
    calc Real.log (2 * κ ^ 3 * (T : ℝ))
        = (α⁻¹ * α) * Real.log (2 * κ ^ 3 * (T : ℝ)) := by
          rw [inv_mul_cancel₀ hα.ne', one_mul]
      _ = (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) * α := by ring
      _ ≤ (Nat.ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) : ℝ) * α :=
          mul_le_mul_of_nonneg_right hceil hα.le
  calc 2 * κ ^ 3 * (T : ℝ) = Real.exp (Real.log (2 * κ ^ 3 * (T : ℝ))) :=
        (Real.exp_log harg_pos).symm
    _ ≤ Real.exp ((Nat.ceil (α⁻¹ * Real.log (2 * κ ^ 3 * (T : ℝ))) : ℝ) * α) :=
        Real.exp_le_exp.mpr hmul

/-- Nonemptiness, closedness, and convexity of the Frobenius image of the unscaled canonical DAC
comparator set `Optimization.dacComparatorSet h dx du κ α`. -/
theorem frobEquiv_dacComparatorSet_unscaled_props (h du dx : ℕ) {κ α : ℝ}
    (hκ : 1 ≤ κ) (hα : α ≤ 1) :
    let K := frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := by
  rw [← dacComparatorSetScaled_one_eq]
  exact frobEquiv_dacComparatorSet_props h du dx hκ hα zero_le_one

/-- Expected cumulative stage cost incurred by Bandit GPC over `Finset.range T`. -/
@[expose] noncomputable def banditGpcExpectedCost (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range T,
      c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
        (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω))
      ∂banditMeasure T h du

/-- Definitional unfolding of `banditGpcExpectedCost`. -/
theorem banditGpcExpectedCost_def (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    banditGpcExpectedCost T dx du h plant c w K hKne hKc hKconv M₀ η δ =
      ∫ ω, (∑ t ∈ Finset.range T,
          c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
            (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω))
          ∂banditMeasure T h du := rfl

/-- Best counterfactual cumulative DAC cost over a policy comparator set `Mset`. -/
@[expose] noncomputable def dacComparatorInfCost (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (Mset : Set (Fin h → Matrix (Fin du) (Fin dx) ℝ)) : ℝ :=
  sInf ((fun M ↦ ∑ t ∈ Finset.range T,
    c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) '' Mset)

/-- Definitional unfolding of `dacComparatorInfCost`. -/
theorem dacComparatorInfCost_def (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (Mset : Set (Fin h → Matrix (Fin du) (Fin dx) ℝ)) :
    dacComparatorInfCost T dx du h plant c w Mset =
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) '' Mset) :=
  rfl

end CanonicalMemoryAndShorthands

/-! ### 2. Explicit Regret Constants and Dimension-Free Prefactors -/

section RegretConstantsAndPrefactors

/-- Explicit dimension-, problem-constant-, and comparator-scale-dependent prefactor (no `dx`
outside `d_min := min dx du`) for tuned convex Bandit GPC regret (`thm:34`). -/
@[expose] noncomputable def banditGpcConvexConstScaled
    (dx du h : ℕ) (κ _α W R C G D_xu : ℝ) : ℝ :=
  let dmin := ((min dx du : ℕ) : ℝ)
  2 * (h : ℝ) * (C * D_xu ^ 2) +
    16 * (h : ℝ) ^ (7 / 2 : ℝ) * √(du : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2 +
    2 * G * D_xu ^ 2 +
    4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2 +
    3 * (h : ℝ) * √((du : ℝ) * dmin) * G * D_xu * κ ^ 3 +
    16 * √(du : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4 +
    64 * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 *
      κ ^ 7 * R * C * D_xu ^ 2 +
    8 * (h : ℝ) * √((du : ℝ) * dmin) * R ^ 2 * κ ^ 8 +
    16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ 4 * dmin ^ (-(1 / 2 : ℝ)) *
      W ^ 2 * C ^ 2 * D_xu ^ 4

/-- Unscaled (`R = 1`) convex Bandit GPC prefactor matching `thm:34` part 1. -/
@[expose] noncomputable def banditGpcConvexConst
    (dx du h : ℕ) (κ α W C G D_xu : ℝ) : ℝ :=
  banditGpcConvexConstScaled dx du h κ α W 1 C G D_xu

/-- Dimension-free polynomial prefactor multiplying `√(du * d_min) * T^(3/4)` in tuned convex
Bandit GPC (`thm:34` part 1). -/
@[expose] noncomputable def banditGpcConvexPrefactor
    (h : ℕ) (κ _α W R C G D_xu : ℝ) : ℝ :=
  2 * (h : ℝ) * (C * D_xu ^ 2) +
    16 * (h : ℝ) ^ (7 / 2 : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2 +
    2 * G * D_xu ^ 2 +
    4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2 +
    3 * (h : ℝ) * G * D_xu * κ ^ 3 +
    16 * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4 +
    64 * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2 +
    8 * (h : ℝ) * R ^ 2 * κ ^ 8 +
    16 * ((h : ℝ) + 1 / 2) * (h : ℝ) ^ 4 * W ^ 2 * C ^ 2 * D_xu ^ 4

/-- Explicit dimension-, problem-constant-, and comparator-scale-dependent prefactor (no `dx`
outside `d_min := min dx du`) for tuned `L`-smooth Bandit GPC regret (`thm:34`). -/
@[expose] noncomputable def banditGpcSmoothConstScaled
    (dx du h : ℕ) (κ α W R C G L D_xu : ℝ) : ℝ :=
  let dmin := ((min dx du : ℕ) : ℝ)
  2 * (h : ℝ) * (C * D_xu ^ 2) +
    16 * (h : ℝ) ^ (7 / 2 : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (1 / 6 : ℝ) * R * κ ^ 4 *
      W * C * D_xu ^ 2 +
    2 * G * D_xu ^ 2 +
    4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2 +
    3 * (h : ℝ) * ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) * L * κ ^ 6 / α +
    16 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) * G * D_xu ^ 2 *
      W * R * κ ^ 4 +
    64 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) * G * D_xu *
      W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2 +
    8 * (h : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (2 / 3 : ℝ) * R ^ 2 * κ ^ 8 +
    16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 4 * dmin ^ (-(1 / 3 : ℝ)) *
      W ^ 2 * C ^ 2 * D_xu ^ 4

/-- Unscaled (`R = 1`) `L`-smooth Bandit GPC prefactor matching `thm:34` part 2. -/
@[expose] noncomputable def banditGpcSmoothConst
    (dx du h : ℕ) (κ α W C G L D_xu : ℝ) : ℝ :=
  banditGpcSmoothConstScaled dx du h κ α W 1 C G L D_xu

/-- Dimension-free polynomial prefactor multiplying `(du * d_min * T)^(2/3)` in tuned `L`-smooth
Bandit GPC (`thm:34` part 2). -/
@[expose] noncomputable def banditGpcSmoothPrefactor
    (h : ℕ) (κ α W R C G L D_xu : ℝ) : ℝ :=
  2 * (h : ℝ) * (C * D_xu ^ 2) +
    16 * (h : ℝ) ^ (7 / 2 : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2 +
    2 * G * D_xu ^ 2 +
    4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2 +
    3 * (h : ℝ) * L * κ ^ 6 / α +
    16 * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4 +
    64 * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2 +
    8 * (h : ℝ) * R ^ 2 * κ ^ 8 +
    16 * ((h : ℝ) + 1 / 2) * (h : ℝ) ^ 4 * W ^ 2 * C ^ 2 * D_xu ^ 4

private lemma sum9_le_mul_right {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ M : ℝ}
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) (h₅ : 0 ≤ a₅)
    (h₆ : 0 ≤ a₆) (h₇ : 0 ≤ a₇) (h₈ : 0 ≤ a₈) (h₉ : 0 ≤ a₉)
    (hf₁ : f₁ ≤ M) (hf₂ : f₂ ≤ M) (hf₃ : f₃ ≤ M) (hf₄ : f₄ ≤ M) (hf₅ : f₅ ≤ M)
    (hf₆ : f₆ ≤ M) (hf₇ : f₇ ≤ M) (hf₈ : f₈ ≤ M) (hf₉ : f₉ ≤ M) :
    a₁ * f₁ + a₂ * f₂ + a₃ * f₃ + a₄ * f₄ + a₅ * f₅ + a₆ * f₆ + a₇ * f₇ + a₈ * f₈ +
        a₉ * f₉ ≤
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) * M := by
  have m₁ := mul_le_mul_of_nonneg_left hf₁ h₁
  have m₂ := mul_le_mul_of_nonneg_left hf₂ h₂
  have m₃ := mul_le_mul_of_nonneg_left hf₃ h₃
  have m₄ := mul_le_mul_of_nonneg_left hf₄ h₄
  have m₅ := mul_le_mul_of_nonneg_left hf₅ h₅
  have m₆ := mul_le_mul_of_nonneg_left hf₆ h₆
  have m₇ := mul_le_mul_of_nonneg_left hf₇ h₇
  have m₈ := mul_le_mul_of_nonneg_left hf₈ h₈
  have m₉ := mul_le_mul_of_nonneg_left hf₉ h₉
  linarith

/-- `banditGpcConvexConstScaled` is bounded above by `banditGpcConvexPrefactor * √(du * d_min)`. -/
theorem banditGpcConvexConstScaled_le_prefactor (dx du h : ℕ) [NeZero dx] [NeZero du]
    {κ α W R C G D_xu : ℝ} (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD : 0 ≤ D_xu) :
    banditGpcConvexConstScaled dx du h κ α W R C G D_xu ≤
      banditGpcConvexPrefactor h κ α W R C G D_xu * √((du : ℝ) * ((min dx du : ℕ) : ℝ)) := by
  set dmin : ℝ := ((min dx du : ℕ) : ℝ)
  have hdu1 : (1 : ℝ) ≤ (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdm1 : (1 : ℝ) ≤ dmin := by
    dsimp only [dmin]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩)
  have h1_le : (1 : ℝ) ≤ √((du : ℝ) * dmin) := Real.one_le_sqrt.mpr (by nlinarith)
  have hsdu_le : √(du : ℝ) ≤ √((du : ℝ) * dmin) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hdm1)
  have hdu12_le : (du : ℝ) ^ (1 / 2 : ℝ) ≤ √((du : ℝ) * dmin) := by
    rwa [← Real.sqrt_eq_rpow]
  have hdm_m12 : dmin ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hdm1 (by norm_num))
  have hm9 : (du : ℝ) ^ (1 / 2 : ℝ) * dmin ^ (-(1 / 2 : ℝ)) ≤ √((du : ℝ) * dmin) :=
    (mul_le_of_le_one_right (by positivity) hdm_m12).trans hdu12_le
  have hmain := sum9_le_mul_right
    (a₁ := 2 * (h : ℝ) * (C * D_xu ^ 2))
    (a₂ := 16 * (h : ℝ) ^ (7 / 2 : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2)
    (a₃ := 2 * G * D_xu ^ 2)
    (a₄ := 4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2)
    (a₅ := 3 * (h : ℝ) * G * D_xu * κ ^ 3)
    (a₆ := 16 * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4)
    (a₇ := 64 * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2)
    (a₈ := 8 * (h : ℝ) * R ^ 2 * κ ^ 8)
    (a₉ := 16 * ((h : ℝ) + 1 / 2) * (h : ℝ) ^ 4 * W ^ 2 * C ^ 2 * D_xu ^ 4)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    h1_le hsdu_le h1_le h1_le le_rfl hsdu_le hdu12_le le_rfl hm9
  refine le_trans ?_ hmain
  dsimp only [banditGpcConvexConstScaled, banditGpcConvexPrefactor, dmin]; ring_nf; rfl

/-- `banditGpcSmoothConstScaled` is bounded above by
`banditGpcSmoothPrefactor * (du * d_min) ^ (2 / 3)`. -/
theorem banditGpcSmoothConstScaled_le_prefactor (dx du h : ℕ) [NeZero dx] [NeZero du]
    {κ α W R C G L D_xu : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α) (hW : 0 ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hD : 0 ≤ D_xu) :
    banditGpcSmoothConstScaled dx du h κ α W R C G L D_xu ≤
      banditGpcSmoothPrefactor h κ α W R C G L D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  set dmin : ℝ := ((min dx du : ℕ) : ℝ)
  have hdu1 : (1 : ℝ) ≤ (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdm1 : (1 : ℝ) ≤ dmin := by
    dsimp only [dmin]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩)
  have h1_le : (1 : ℝ) ≤ ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  have hsplit : ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) =
      (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (2 / 3 : ℝ) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hdm_16 : (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (1 / 6 : ℝ) ≤ ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdm1 (by norm_num))
      (by positivity)
  have hdm_m13 :
      (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (-(1 / 3 : ℝ)) ≤ ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdm1 (by norm_num))
      (by positivity)
  have hmain := sum9_le_mul_right
    (a₁ := 2 * (h : ℝ) * (C * D_xu ^ 2))
    (a₂ := 16 * (h : ℝ) ^ (7 / 2 : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2)
    (a₃ := 2 * G * D_xu ^ 2)
    (a₄ := 4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2)
    (a₅ := 3 * (h : ℝ) * L * κ ^ 6 / α)
    (a₆ := 16 * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4)
    (a₇ := 64 * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2)
    (a₈ := 8 * (h : ℝ) * R ^ 2 * κ ^ 8)
    (a₉ := 16 * ((h : ℝ) + 1 / 2) * (h : ℝ) ^ 4 * W ^ 2 * C ^ 2 * D_xu ^ 4)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    h1_le hdm_16 h1_le h1_le le_rfl hdm_16 hdm_16 (hsplit.symm.le) hdm_m13
  refine le_trans ?_ hmain
  dsimp only [banditGpcSmoothConstScaled, banditGpcSmoothPrefactor, dmin]; ring_nf; rfl

/-- Monotonicity of `banditGpcConvexPrefactor` in `(κ, W, R, C, G, D_xu)`. -/
theorem banditGpcConvexPrefactor_mono {h : ℕ} {α : ℝ}
    {κ₁ κ₂ W₁ W₂ R₁ R₂ C₁ C₂ G₁ G₂ D₁ D₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂)
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hG₁ : 0 ≤ G₁) (hG : G₁ ≤ G₂) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    banditGpcConvexPrefactor h κ₁ α W₁ R₁ C₁ G₁ D₁ ≤
      banditGpcConvexPrefactor h κ₂ α W₂ R₂ C₂ G₂ D₂ := by
  have hκ₂ : 0 ≤ κ₂ := hκ₁.trans hκ
  have hW₂ : 0 ≤ W₂ := hW₁.trans hW
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC
  have hG₂ : 0 ≤ G₂ := hG₁.trans hG
  have hD₂ : 0 ≤ D₂ := hD₁.trans hD
  dsimp only [banditGpcConvexPrefactor]
  gcongr

/-- Monotonicity of `banditGpcSmoothPrefactor` in `(κ, W, R, C, G, L, D_xu)`. -/
theorem banditGpcSmoothPrefactor_mono {h : ℕ} {α : ℝ} (hα : 0 < α)
    {κ₁ κ₂ W₁ W₂ R₁ R₂ C₁ C₂ G₁ G₂ L₁ L₂ D₁ D₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂)
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hG₁ : 0 ≤ G₁) (hG : G₁ ≤ G₂) (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂)
    (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    banditGpcSmoothPrefactor h κ₁ α W₁ R₁ C₁ G₁ L₁ D₁ ≤
      banditGpcSmoothPrefactor h κ₂ α W₂ R₂ C₂ G₂ L₂ D₂ := by
  have hκ₂ : 0 ≤ κ₂ := hκ₁.trans hκ
  have hW₂ : 0 ≤ W₂ := hW₁.trans hW
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC
  have hG₂ : 0 ≤ G₂ := hG₁.trans hG
  have hL₂ : 0 ≤ L₂ := hL₁.trans hL
  have hD₂ : 0 ≤ D₂ := hD₁.trans hD
  dsimp only [banditGpcSmoothPrefactor]
  gcongr

end RegretConstantsAndPrefactors

/-! ### 3. Pure Algebraic 9-Term Scaling Lemmas -/

section TunedAlgebraicBounds

private lemma frobRadius_eq (h du dx : ℕ) (R κ : ℝ) :
    frobRadius h du dx R κ = 2 * √(h : ℝ) * √((min dx du : ℕ) : ℝ) * R * κ ^ 4 := by
  rw [frobRadius_def, Nat.min_comm du dx, Real.sqrt_mul (Nat.cast_nonneg h)]
  ring

private lemma pow_mul_sqrt_eq_rpow {h : ℕ} (hh : 1 ≤ h) (n : ℕ) {p : ℝ}
    (hp : (n : ℝ) + 1 / 2 = p) :
    (h : ℝ) ^ n * √(h : ℝ) = (h : ℝ) ^ p := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [← Real.rpow_natCast (h : ℝ) n, Real.sqrt_eq_rpow, ← Real.rpow_add hh_pos, hp]

private lemma convex_rpow_powers {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ = (T : ℝ) ^ (3 / 4 : ℝ) ∧
      (T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ^ 2 * (T : ℝ) =
        (T : ℝ) ^ (3 / 4 : ℝ) ∧
      (T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) ∧
      (T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (T : ℝ) ≤
        (T : ℝ) ^ (3 / 4 : ℝ) ∧
      ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ (T : ℝ) ^ (3 / 4 : ℝ) ∧
      (1 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h14 : (T : ℝ) ^ (1 / 4 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h12 : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h0 : (1 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hinv34 : ((T : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ = (T : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_neg hT_pos.le, neg_neg]
  have hinv14 : ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_neg hT_pos.le, neg_neg]
  have hp2 : (T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ^ 2 * (T : ℝ) =
      (T : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hinv14, sq, ← mul_assoc, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hp3 : (T : ℝ) ^ (-(1 / 4 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hp4 : (T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (T : ℝ) ≤
      (T : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hinv14, ← Real.rpow_add hT_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]
    exact (le_of_eq (by congr 1; norm_num)).trans h12
  exact ⟨hinv34, hp2, hp3, hp4, hinv14 ▸ h14, h0⟩

private lemma smooth_rpow_powers {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (T : ℝ) ^ (2 / 3 : ℝ) ∧
      (T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ^ 2 * (T : ℝ) =
        (T : ℝ) ^ (2 / 3 : ℝ) ∧
      ((T : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 * (T : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) ∧
      (T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * (T : ℝ) ≤
        (T : ℝ) ^ (2 / 3 : ℝ) ∧
      ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ≤ (T : ℝ) ^ (2 / 3 : ℝ) ∧
      (1 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h16 : (T : ℝ) ^ (1 / 6 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h12 : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h0 : (1 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hinv23 : ((T : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_neg hT_pos.le, neg_neg]
  have hinv16 : ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ = (T : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_neg hT_pos.le, neg_neg]
  have hp2 : (T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ^ 2 * (T : ℝ) =
      (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hinv16, sq, ← mul_assoc, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hp3 : ((T : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 * (T : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [sq, ← Real.rpow_add hT_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hp4 : (T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * (T : ℝ) ≤
      (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hinv16, ← Real.rpow_add hT_pos]
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]
    exact (le_of_eq (by congr 1; norm_num)).trans h12
  exact ⟨hinv23, hp2, hp3, hp4, hinv16 ▸ h16, h0⟩

/-- Pure algebraic 9-term upper bound simplifying the untuned convex master bound at
`η = s * √(dmin / du) * T ^ (-3/4)` and `δ = √(du * dmin) * T ^ (-1/4)` (including `s = 1`
for Bandit GPC and general `s > 0` for unrescaled MF-GPC). -/
theorem convex_tuned_terms_le {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h)
    {κ α W R C G D_xu s : ℝ} (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD : 0 ≤ D_xu) (hs : 0 < s) :
    let η : ℝ := s * (√((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let Ghat : ℝ := banditGradBound du h W C D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
    let Rf : ℝ := frobRadius h du dx R κ
    (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
      (2 * G * D_xu ^ 2 +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
        3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)) +
      (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η + η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) ≤
      max (max s s⁻¹) 1 *
        banditGpcConvexConstScaled dx du h κ α W R C G D_xu * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro η δ Ghat ε Rf
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  set dmin : ℝ := ((min dx du : ℕ) : ℝ)
  set K_s : ℝ := max (max s s⁻¹) 1
  have hKs1 : 1 ≤ K_s := le_max_right _ 1
  have hs_le : s ≤ K_s := (le_max_left s s⁻¹).trans (le_max_left _ 1)
  have hsinv_le : s⁻¹ ≤ K_s := (le_max_right s s⁻¹).trans (le_max_left _ 1)
  have hsdu_ne : √(du : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
  have hsdm_ne : √dmin ≠ 0 := (Real.sqrt_pos.mpr hdmin_pos).ne'
  have hh_sub : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := convex_rpow_powers hT
  have h_h52 : (h : ℝ) ^ 2 * √(h : ℝ) = (h : ℝ) ^ (5 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 2 (by norm_num)
  have h_h72 : (h : ℝ) ^ 3 * √(h : ℝ) = (h : ℝ) ^ (7 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 3 (by norm_num)
  have h_h152 : (h : ℝ) ^ 7 * √(h : ℝ) = (h : ℝ) ^ (15 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 7 (by norm_num)
  have h_du_12 : (du : ℝ) ^ (1 / 2 : ℝ) = √(du : ℝ) := (Real.sqrt_eq_rpow (du : ℝ)).symm
  have h_dm_m12 : dmin ^ (-(1 / 2 : ℝ)) = (√dmin)⁻¹ := by
    rw [Real.rpow_neg hdmin_pos.le, Real.sqrt_eq_rpow]
  have hdu_div : (du : ℝ) * (√(du : ℝ))⁻¹ = √(du : ℝ) := by
    calc (du : ℝ) * (√(du : ℝ))⁻¹
        = (√(du : ℝ) * √(du : ℝ)) * (√(du : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hdu_pos.le]
      _ = √(du : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsdu_ne, mul_one]
  have hdm_div : dmin * (√dmin)⁻¹ = √dmin := by
    calc dmin * (√dmin)⁻¹
        = (√dmin * √dmin) * (√dmin)⁻¹ := by rw [Real.mul_self_sqrt hdmin_pos.le]
      _ = √dmin := by rw [mul_assoc, mul_inv_cancel₀ hsdm_ne, mul_one]
  have hsh_mul : √(h : ℝ) * √(h : ℝ) = (h : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg h)
  have hδ_inv : δ⁻¹ = (√(du : ℝ))⁻¹ * (√dmin)⁻¹ * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
    dsimp only [δ]; rw [Real.sqrt_mul hdu_pos.le, mul_inv, mul_inv]
  have hGhat_eq : Ghat = 4 * √(du : ℝ) * (h : ℝ) ^ 2 * (√dmin)⁻¹ * W * C * D_xu ^ 2 *
      ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
    dsimp only [Ghat]
    rw [banditGradBound_def, div_eq_mul_inv (4 * (du : ℝ) * (h : ℝ) ^ 2 * W * C * D_xu ^ 2) δ,
      hδ_inv]
    calc _ = 4 * ((du : ℝ) * (√(du : ℝ))⁻¹) * (h : ℝ) ^ 2 * (√dmin)⁻¹ * W * C * D_xu ^ 2 *
            ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by ring
      _ = _ := by rw [hdu_div]
  have hB_eq : 4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ =
      4 * √(du : ℝ) * (h : ℝ) ^ 2 * (√dmin)⁻¹ * W * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
    rw [div_eq_mul_inv (4 * (du : ℝ) * (h : ℝ) ^ 2 * W) δ, hδ_inv]
    calc _ = 4 * ((du : ℝ) * (√(du : ℝ))⁻¹) * (h : ℝ) ^ 2 * (√dmin)⁻¹ * W *
            ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by ring
      _ = _ := by rw [hdu_div]
  have hRf_eq : Rf = 2 * √(h : ℝ) * √dmin * R * κ ^ 4 := frobRadius_eq h du dx R κ
  have hη_eq : η = s * √dmin * (√(du : ℝ))⁻¹ * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp only [η]; rw [div_eq_mul_inv √dmin √(du : ℝ)]; ring
  have hT_div : G * D_xu ^ 2 / (T : ℝ) * (T : ℝ) = G * D_xu ^ 2 := div_mul_cancel₀ _ hT_pos.ne'
  have h1 : 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) ≤
      K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    calc 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2)
        ≤ 1 * (2 * (h : ℝ) * (C * D_xu ^ 2)) * 1 := by rw [one_mul, mul_one]; gcongr
      _ ≤ K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
  have h2 : 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat ≤
      K_s * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * √(du : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2) *
        (T : ℝ) ^ (3 / 4 : ℝ) := by
    have ha : 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat ≤ 2 * (h : ℝ) * Rf * Ghat := by
      gcongr
      · dsimp only [Ghat]; rw [banditGradBound_def]; positivity
      · dsimp only [Rf]; rw [frobRadius_def]; positivity
    have hb : 2 * (h : ℝ) * Rf * Ghat =
        1 * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * √(du : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2) *
          ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
      rw [hRf_eq, hGhat_eq]
      calc _ = 16 * ((h : ℝ) ^ 3 * √(h : ℝ)) * √(du : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2 *
              ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (√dmin * (√dmin)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hsdm_ne, h_h72]; ring
    exact ha.trans (hb.trans_le (by gcongr))
  have h3 : 2 * G * D_xu ^ 2 ≤ K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    calc 2 * G * D_xu ^ 2 = 1 * (2 * G * D_xu ^ 2) * 1 := by ring
      _ ≤ K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
  have h4 : η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) ≤
      K_s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
        (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) =
        s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
          ((T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (T : ℝ)) := by
      rw [hη_eq, hGhat_eq]
      calc _ = s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
              ((T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (T : ℝ)) *
              ((√dmin * (√dmin)⁻¹) * ((√(du : ℝ))⁻¹ * √(du : ℝ))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hsdm_ne, inv_mul_cancel₀ hsdu_ne]; ring
    rw [heq]; exact mul_le_mul (mul_le_mul_of_nonneg_right hs_le (by positivity)) hp4
      (by positivity) (by positivity)
  have h5 : 3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ) ≤
      K_s * (3 * (h : ℝ) * √((du : ℝ) * dmin) * G * D_xu * κ ^ 3) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : 3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ) =
        1 * (3 * (h : ℝ) * √((du : ℝ) * dmin) * G * D_xu * κ ^ 3) * (T : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [δ]; rw [← hp3]; ring
    rw [heq]; gcongr
  have h6 : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf *
      (T : ℝ) ≤
      K_s * (16 * √(du : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4) *
        (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf *
        (T : ℝ) =
        1 * (16 * √(du : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4) *
          ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
      rw [hB_eq, hRf_eq]
      calc _ = 16 * √(du : ℝ) * ((h : ℝ) ^ 2 * √(h : ℝ)) * (G * D_xu ^ 2 / (T : ℝ) * (T : ℝ)) *
              W * R * κ ^ 4 * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (√dmin * (√dmin)⁻¹) := by ring
        _ = _ := by rw [hT_div, h_h52, mul_inv_cancel₀ hsdm_ne]; ring
    rw [heq]; gcongr
  have h7 : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
        (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) ≤
      K_s * (64 * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 *
        κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
          (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) =
        s * (64 * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 *
          κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hB_eq, hη_eq, hGhat_eq, hRf_eq]
      calc _ = s * (64 * √(du : ℝ) * ((h : ℝ) ^ 7 * √(h : ℝ)) * G * D_xu * W ^ 3 * κ ^ 7 * R *
              C * D_xu ^ 2) *
              ((T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ^ 2 * (T : ℝ)) *
              ((√(du : ℝ) * (√(du : ℝ))⁻¹) * (√dmin * (√dmin)⁻¹) * (√dmin * (√dmin)⁻¹)) := by
            ring
        _ = _ := by
          rw [mul_inv_cancel₀ hsdu_ne, mul_inv_cancel₀ hsdm_ne, h_du_12, h_h152, hp2]; ring
    rw [heq]; gcongr
  have h8 : 2 * Rf ^ 2 / η ≤
      K_s * (8 * (h : ℝ) * √((du : ℝ) * dmin) * R ^ 2 * κ ^ 8) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : 2 * Rf ^ 2 / η =
        s⁻¹ * (8 * (h : ℝ) * √((du : ℝ) * dmin) * R ^ 2 * κ ^ 8) * (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hRf_eq, hη_eq, div_eq_mul_inv (2 * (2 * √(h : ℝ) * √dmin * R * κ ^ 4) ^ 2) _,
        mul_inv, mul_inv, mul_inv, inv_inv, hp1, Real.sqrt_mul hdu_pos.le]
      calc _ = s⁻¹ * (8 * (√(h : ℝ) * √(h : ℝ)) * (√(du : ℝ) * ((√dmin * √dmin) * (√dmin)⁻¹)) *
              R ^ 2 * κ ^ 8) * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hdmin_pos.le, hdm_div, hsh_mul]
    rw [heq]; gcongr
  have h9 : η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ) ≤
      K_s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ 4 * dmin ^ (-(1 / 2 : ℝ)) *
        W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have heq : η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ) =
        s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ 4 *
          dmin ^ (-(1 / 2 : ℝ)) * W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [hη_eq, hGhat_eq]
      calc _ = s * (16 * ((h : ℝ) + 1 / 2) * √(du : ℝ) * (h : ℝ) ^ 4 * (√dmin)⁻¹ *
              W ^ 2 * C ^ 2 * D_xu ^ 4) *
              ((T : ℝ) ^ (-(3 / 4 : ℝ)) * ((T : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ^ 2 * (T : ℝ)) *
              (((√(du : ℝ))⁻¹ * √(du : ℝ)) * (√dmin * (√dmin)⁻¹)) := by ring
        _ = _ := by
          rw [inv_mul_cancel₀ hsdu_ne, mul_inv_cancel₀ hsdm_ne, h_du_12, h_dm_m12, hp2]; ring
    rw [heq]; gcongr
  have hsplit_eps : 2 * ε * Rf * (T : ℝ) =
      2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf * (T : ℝ) +
        2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
          (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) := by
    dsimp only [ε]; rw [banditGpcBiasBound_def]; ring
  rw [hsplit_eps]
  calc _ ≤
      K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (3 / 4 : ℝ) +
        K_s * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * √(du : ℝ) * R * κ ^ 4 * W * C * D_xu ^ 2) *
          (T : ℝ) ^ (3 / 4 : ℝ) +
        (K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) +
          K_s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
            (T : ℝ) ^ (3 / 4 : ℝ) +
          K_s * (3 * (h : ℝ) * √((du : ℝ) * dmin) * G * D_xu * κ ^ 3) * (T : ℝ) ^ (3 / 4 : ℝ)) +
        (K_s * (16 * √(du : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * G * D_xu ^ 2 * W * R * κ ^ 4) *
            (T : ℝ) ^ (3 / 4 : ℝ) +
          K_s * (64 * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * G * D_xu * W ^ 3 *
            κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (3 / 4 : ℝ) +
          K_s * (8 * (h : ℝ) * √((du : ℝ) * dmin) * R ^ 2 * κ ^ 8) * (T : ℝ) ^ (3 / 4 : ℝ) +
          K_s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ 4 *
            dmin ^ (-(1 / 2 : ℝ)) * W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (3 / 4 : ℝ)) := by
        linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    _ = K_s * banditGpcConvexConstScaled dx du h κ α W R C G D_xu * (T : ℝ) ^ (3 / 4 : ℝ) := by
        dsimp only [banditGpcConvexConstScaled, dmin]; ring

/-- Pure algebraic 9-term upper bound simplifying the untuned `L`-smooth master bound at
`η = s * dmin^(1/3) / (du^(2/3) * T^(2/3))` and `δ = (du * dmin)^(1/3) * T^(-1/6)`. -/
theorem smooth_tuned_terms_le {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h)
    {κ α W R C G L D_xu s : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L) (hD : 0 ≤ D_xu) (hs : 0 < s) :
    let η : ℝ := s * (((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let Ghat : ℝ := banditGradBound du h W C D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
    let Rf : ℝ := frobRadius h du dx R κ
    (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
      (2 * G * D_xu ^ 2 +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
        3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α) +
      (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η + η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) ≤
      max (max s s⁻¹) 1 *
        banditGpcSmoothConstScaled dx du h κ α W R C G L D_xu * (T : ℝ) ^ (2 / 3 : ℝ) := by
  intro η δ Ghat ε Rf
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  set dmin : ℝ := ((min dx du : ℕ) : ℝ)
  set K_s : ℝ := max (max s s⁻¹) 1
  have hKs1 : 1 ≤ K_s := le_max_right _ 1
  have hs_le : s ≤ K_s := (le_max_left s s⁻¹).trans (le_max_left _ 1)
  have hsinv_le : s⁻¹ ≤ K_s := (le_max_right s s⁻¹).trans (le_max_left _ 1)
  have hdu13_ne : (du : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hdu_pos _).ne'
  have hdm13_ne : dmin ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hdmin_pos _).ne'
  have hh_sub : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := smooth_rpow_powers hT
  have hT23_eq : ((T : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (T : ℝ) ^ (-(2 / 3 : ℝ)) :=
    (Real.rpow_neg hT_pos.le (2 / 3)).symm
  have hdu23_inv : ((du : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (du : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_neg hdu_pos.le, neg_neg]
  have hη_rpow : η = s * dmin ^ (1 / 3 : ℝ) * (du : ℝ) ^ (-(2 / 3 : ℝ)) *
      (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
    dsimp only [η]
    rw [div_eq_mul_inv (dmin ^ (1 / 3 : ℝ)) ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)),
      mul_inv, hT23_eq, ← Real.rpow_neg hdu_pos.le]; ring
  have hδ_split : ((du : ℝ) * dmin) ^ (1 / 3 : ℝ) =
      (du : ℝ) ^ (1 / 3 : ℝ) * dmin ^ (1 / 3 : ℝ) :=
    Real.mul_rpow hdu_pos.le hdmin_pos.le
  have hδ_inv : δ⁻¹ =
      ((du : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (dmin ^ (1 / 3 : ℝ))⁻¹ * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
    dsimp only [δ]; rw [hδ_split, mul_inv, mul_inv]
  have h_h52 : (h : ℝ) ^ 2 * √(h : ℝ) = (h : ℝ) ^ (5 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 2 (by norm_num)
  have h_h72 : (h : ℝ) ^ 3 * √(h : ℝ) = (h : ℝ) ^ (7 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 3 (by norm_num)
  have h_h152 : (h : ℝ) ^ 7 * √(h : ℝ) = (h : ℝ) ^ (15 / 2 : ℝ) :=
    pow_mul_sqrt_eq_rpow hh 7 (by norm_num)
  have hdu_13 : (du : ℝ) * ((du : ℝ) ^ (1 / 3 : ℝ))⁻¹ = (du : ℝ) ^ (2 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (du : ℝ)]
    rw [← Real.rpow_neg hdu_pos.le, ← Real.rpow_add hdu_pos]; congr 1; norm_num
  have hdm_16 : √dmin * (dmin ^ (1 / 3 : ℝ))⁻¹ = dmin ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdmin_pos.le, ← Real.rpow_add hdmin_pos]
    congr 1; norm_num
  have hdu_pow : (du : ℝ) ^ (-(2 / 3 : ℝ)) * (du : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hdu_pos, neg_add_cancel, Real.rpow_zero]
  have hdm_pow : dmin ^ (1 / 3 : ℝ) * (dmin ^ (1 / 3 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hdm13_ne
  have hdm_m13 : (dmin ^ (1 / 3 : ℝ))⁻¹ = dmin ^ (-(1 / 3 : ℝ)) :=
    (Real.rpow_neg hdmin_pos.le (1 / 3)).symm
  have hdmin_mul_m13 : dmin * (dmin ^ (1 / 3 : ℝ))⁻¹ = dmin ^ (2 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one dmin]
    rw [← Real.rpow_neg hdmin_pos.le, ← Real.rpow_add hdmin_pos]; congr 1; norm_num
  have hdu_sq :
      (du : ℝ) ^ (-(2 / 3 : ℝ)) * ((du : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (du : ℝ) ^ (2 / 3 : ℝ) := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hdu_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hGhat_eq : Ghat = 4 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 2 * (dmin ^ (1 / 3 : ℝ))⁻¹ *
      W * C * D_xu ^ 2 * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
    dsimp only [Ghat]
    rw [banditGradBound_def, div_eq_mul_inv (4 * (du : ℝ) * (h : ℝ) ^ 2 * W * C * D_xu ^ 2) δ,
      hδ_inv]
    calc _ = 4 * ((du : ℝ) * ((du : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (h : ℝ) ^ 2 *
            (dmin ^ (1 / 3 : ℝ))⁻¹ * W * C * D_xu ^ 2 * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by ring
      _ = _ := by rw [hdu_13]
  have hB_eq : 4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ =
      4 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 2 * (dmin ^ (1 / 3 : ℝ))⁻¹ * W *
        ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
    rw [div_eq_mul_inv (4 * (du : ℝ) * (h : ℝ) ^ 2 * W) δ, hδ_inv]
    calc _ = 4 * ((du : ℝ) * ((du : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (h : ℝ) ^ 2 *
            (dmin ^ (1 / 3 : ℝ))⁻¹ * W * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by ring
      _ = _ := by rw [hdu_13]
  have hRf_eq : Rf = 2 * √(h : ℝ) * √dmin * R * κ ^ 4 := frobRadius_eq h du dx R κ
  have hT_div : G * D_xu ^ 2 / (T : ℝ) * (T : ℝ) = G * D_xu ^ 2 := div_mul_cancel₀ _ hT_pos.ne'
  have h1 : 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) ≤
      K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    calc 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2)
        ≤ 1 * (2 * (h : ℝ) * (C * D_xu ^ 2)) * 1 := by rw [one_mul, mul_one]; gcongr
      _ ≤ K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (2 / 3 : ℝ) := by gcongr
  have h2 : 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat ≤
      K_s * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (1 / 6 : ℝ) * R *
        κ ^ 4 * W * C * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have ha : 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat ≤ 2 * (h : ℝ) * Rf * Ghat := by
      gcongr
      · dsimp only [Ghat]; rw [banditGradBound_def]; positivity
      · dsimp only [Rf]; rw [frobRadius_def]; positivity
    have hb : 2 * (h : ℝ) * Rf * Ghat =
        1 * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (1 / 6 : ℝ) * R *
          κ ^ 4 * W * C * D_xu ^ 2) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
      rw [hRf_eq, hGhat_eq]
      calc _ = 16 * ((h : ℝ) ^ 3 * √(h : ℝ)) * (du : ℝ) ^ (2 / 3 : ℝ) *
              (√dmin * (dmin ^ (1 / 3 : ℝ))⁻¹) * R * κ ^ 4 * W * C * D_xu ^ 2 *
              ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by ring
        _ = _ := by rw [h_h72, hdm_16]; ring
    exact ha.trans (hb.trans_le (by gcongr))
  have h3 : 2 * G * D_xu ^ 2 ≤ K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    calc 2 * G * D_xu ^ 2 = 1 * (2 * G * D_xu ^ 2) * 1 := by ring
      _ ≤ K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by gcongr
  have h4 : η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) ≤
      K_s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
        (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq : η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) =
        s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
          ((T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * (T : ℝ)) := by
      rw [hη_rpow, hGhat_eq]
      calc _ = s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
              (((du : ℝ) ^ (-(2 / 3 : ℝ)) * (du : ℝ) ^ (2 / 3 : ℝ)) *
                (dmin ^ (1 / 3 : ℝ) * (dmin ^ (1 / 3 : ℝ))⁻¹)) *
              ((T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * (T : ℝ)) := by ring
        _ = _ := by rw [hdu_pow, hdm_pow, one_mul, mul_one]
    rw [heq]; exact mul_le_mul (mul_le_mul_of_nonneg_right hs_le (by positivity)) hp4
      (by positivity) (by positivity)
  have h5 : 3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α ≤
      K_s * (3 * (h : ℝ) * ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) * L * κ ^ 6 / α) *
        (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hdm_23 : (((du : ℝ) * dmin) ^ (1 / 3 : ℝ)) ^ 2 = ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    have heq : 3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α =
        1 * (3 * (h : ℝ) * ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) * L * κ ^ 6 / α) *
          (T : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp only [δ]; rw [mul_pow, hdm_23, ← hp3]; ring
    rw [heq]; gcongr
  have h6 : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf *
      (T : ℝ) ≤
      K_s * (16 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
        G * D_xu ^ 2 * W * R * κ ^ 4) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf *
        (T : ℝ) =
        1 * (16 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
          G * D_xu ^ 2 * W * R * κ ^ 4) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
      rw [hB_eq, hRf_eq]
      calc _ = 16 * (du : ℝ) ^ (2 / 3 : ℝ) * ((h : ℝ) ^ 2 * √(h : ℝ)) *
              (√dmin * (dmin ^ (1 / 3 : ℝ))⁻¹) * (G * D_xu ^ 2 / (T : ℝ) * (T : ℝ)) * W * R *
              κ ^ 4 * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by ring
        _ = _ := by rw [h_h52, hdm_16, hT_div]; ring
    rw [heq]; gcongr
  have h7 : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
        (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) ≤
      K_s * (64 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
        G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq : 2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
          (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) =
        s * (64 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
          G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hB_eq, hη_rpow, hGhat_eq, hRf_eq]
      calc _ = s * (64 * (du : ℝ) ^ (2 / 3 : ℝ) *
              ((du : ℝ) ^ (-(2 / 3 : ℝ)) * (du : ℝ) ^ (2 / 3 : ℝ)) *
              ((h : ℝ) ^ 7 * √(h : ℝ)) *
              ((dmin ^ (1 / 3 : ℝ) * (dmin ^ (1 / 3 : ℝ))⁻¹) * (√dmin * (dmin ^ (1 / 3 : ℝ))⁻¹)) *
              G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2) *
              ((T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ^ 2 * (T : ℝ)) := by ring
        _ = _ := by rw [hdu_pow, mul_one, h_h152, hdm_pow, one_mul, hdm_16, hp2]
    rw [heq]; gcongr
  have h8 : 2 * Rf ^ 2 / η ≤
      K_s * (8 * (h : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (2 / 3 : ℝ) * R ^ 2 * κ ^ 8) *
        (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq : 2 * Rf ^ 2 / η =
        s⁻¹ * (8 * (h : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (2 / 3 : ℝ) * R ^ 2 * κ ^ 8) *
          (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hRf_eq, hη_rpow, div_eq_mul_inv (2 * (2 * √(h : ℝ) * √dmin * R * κ ^ 4) ^ 2) _,
        mul_inv, mul_inv, mul_inv, hdu23_inv, hp1,
        show (2 * √(h : ℝ) * √dmin * R * κ ^ 4) ^ 2 =
          4 * (√(h : ℝ) ^ 2) * (√dmin ^ 2) * R ^ 2 * κ ^ 8 by ring,
        Real.sq_sqrt (Nat.cast_nonneg h), Real.sq_sqrt hdmin_pos.le]
      calc _ = s⁻¹ * (8 * (h : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) *
              (dmin * (dmin ^ (1 / 3 : ℝ))⁻¹) * R ^ 2 * κ ^ 8) * (T : ℝ) ^ (2 / 3 : ℝ) := by ring
        _ = _ := by rw [hdmin_mul_m13]
    rw [heq]; gcongr
  have h9 : η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ) ≤
      K_s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 4 * dmin ^ (-(1 / 3 : ℝ)) *
        W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq : η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ) =
        s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 4 *
          dmin ^ (-(1 / 3 : ℝ)) * W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hη_rpow, hGhat_eq]
      calc _ = s * (16 * ((h : ℝ) + 1 / 2) *
              ((du : ℝ) ^ (-(2 / 3 : ℝ)) * ((du : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
              (h : ℝ) ^ 4 * ((dmin ^ (1 / 3 : ℝ) * (dmin ^ (1 / 3 : ℝ))⁻¹) *
                (dmin ^ (1 / 3 : ℝ))⁻¹) * W ^ 2 * C ^ 2 * D_xu ^ 4) *
              ((T : ℝ) ^ (-(2 / 3 : ℝ)) * ((T : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ^ 2 * (T : ℝ)) := by ring
        _ = _ := by rw [hdu_sq, hdm_pow, one_mul, hdm_m13, hp2]
    rw [heq]; gcongr
  have hsplit_eps : 2 * ε * Rf * (T : ℝ) =
      2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * (G * D_xu ^ 2 / (T : ℝ))) * Rf * (T : ℝ) +
        2 * ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
          (η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat)) * Rf * (T : ℝ) := by
    dsimp only [ε]; rw [banditGpcBiasBound_def]; ring
  rw [hsplit_eps]
  calc _ ≤
      K_s * (2 * (h : ℝ) * (C * D_xu ^ 2)) * (T : ℝ) ^ (2 / 3 : ℝ) +
        K_s * (16 * (h : ℝ) ^ (7 / 2 : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (1 / 6 : ℝ) * R *
          κ ^ 4 * W * C * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) +
        (K_s * (2 * G * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) +
          K_s * (4 * (h : ℝ) ^ 5 * G * D_xu * W ^ 2 * κ ^ 3 * C * D_xu ^ 2) *
            (T : ℝ) ^ (2 / 3 : ℝ) +
          K_s * (3 * (h : ℝ) * ((du : ℝ) * dmin) ^ (2 / 3 : ℝ) * L * κ ^ 6 / α) *
            (T : ℝ) ^ (2 / 3 : ℝ)) +
        (K_s * (16 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (5 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
            G * D_xu ^ 2 * W * R * κ ^ 4) * (T : ℝ) ^ (2 / 3 : ℝ) +
          K_s * (64 * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ (15 / 2 : ℝ) * dmin ^ (1 / 6 : ℝ) *
            G * D_xu * W ^ 3 * κ ^ 7 * R * C * D_xu ^ 2) * (T : ℝ) ^ (2 / 3 : ℝ) +
          K_s * (8 * (h : ℝ) * (du : ℝ) ^ (2 / 3 : ℝ) * dmin ^ (2 / 3 : ℝ) * R ^ 2 * κ ^ 8) *
            (T : ℝ) ^ (2 / 3 : ℝ) +
          K_s * (16 * ((h : ℝ) + 1 / 2) * (du : ℝ) ^ (2 / 3 : ℝ) * (h : ℝ) ^ 4 *
            dmin ^ (-(1 / 3 : ℝ)) * W ^ 2 * C ^ 2 * D_xu ^ 4) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
        linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    _ = K_s * banditGpcSmoothConstScaled dx du h κ α W R C G L D_xu *
          (T : ℝ) ^ (2 / 3 : ℝ) := by
        dsimp only [banditGpcSmoothConstScaled, dmin]; ring

end TunedAlgebraicBounds

end Papers.arxiv_2305_17552
