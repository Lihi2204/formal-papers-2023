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
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCTunedConsts
public import Papers.arxiv_2305_17552.BanditGPCUntunedRegret
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2305_17552.BanditGPCRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tuned Dimension-Efficient Bandit GPC Regret Bounds (Theorem 3 / `thm:34`)

Formalization of the tuned `O˜(√(du d_min) T^{3/4})` convex and `O˜((du d_min T)^{2/3})`
`L`-smooth regret bounds for Bandit GPC from Ghai, Gupta, Xia, Singh, and Hazan (*Online
Nonstochastic Model-Free Reinforcement Learning*, arXiv:2305.17552v1), both on
`dacComparatorSetScaled` (`R ≥ 0`) and on the canonical unscaled DAC set
`Optimization.dacComparatorSet`, together with dimension-free prefactor bounds, verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.banditGpc_regret_convex_scaled`,
  `Papers.arxiv_2305_17552.banditGpc_regret_convex_scaled_prefactor`,
  `Papers.arxiv_2305_17552.banditGpc_regret_convex`: tuned convex Bandit GPC expected regret
  bounds (`thm:34` part 1).
- `Papers.arxiv_2305_17552.banditGpc_regret_smooth_scaled`,
  `Papers.arxiv_2305_17552.banditGpc_regret_smooth_scaled_prefactor`,
  `Papers.arxiv_2305_17552.banditGpc_regret_smooth`: tuned `L`-smooth Bandit GPC expected regret
  bounds (`thm:34` part 2).

## Source correspondence

- `proofs.tex`: `\label{thm:34}` (lines 63--68),
  `\label{eq:state_bound}` (line 120), proof of Theorem 3 (lines 155--195).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`) (Items 2, 3, and 4).
-/

public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-! ### 1. Tuned Convex and `L`-Smooth Regret Bounds (`thm:34`) -/

section TunedRegretBounds

private lemma eta_convex_pos {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma delta_convex_pos {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma eta_smooth_pos {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma delta_smooth_pos {dx du T : ℕ} [NeZero dx] [NeZero du] (hT : 1 ≤ T) :
    0 < ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hdmin : 0 < min dx du := Nat.lt_min.mpr ⟨NeZero.pos dx, NeZero.pos du⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hdu_pos : (0 : ℝ) < (du : ℝ) := by exact_mod_cast NeZero.pos du
  have hdmin_pos : (0 : ℝ) < ((min dx du : ℕ) : ℝ) := by exact_mod_cast hdmin
  positivity

private lemma banditGpc_integral_eq_of_set_eq {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx))} (hEq : K₁ = K₂)
    (h1 : K₁.Nonempty) (h2 : IsClosed K₁) (h3 : Convex ℝ K₁)
    (g1 : K₂.Nonempty) (g2 : IsClosed K₂) (g3 : Convex ℝ K₂)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K₁ h1 h2 h3 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K₁ h1 h2 h3 M₀ η δ t ω))
        ∂banditMeasure T h du) =
      ∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K₂ g1 g2 g3 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K₂ g1 g2 g3 M₀ η δ t ω))
        ∂banditMeasure T h du := by
  subst hEq; rfl

/-- **Theorem 3 (`thm:34`, part 1 — scaled comparator set)**: tuned convex Bandit GPC expected
regret bound `banditGpcConvexConstScaled * T ^ (3 / 4)` with `η = √(dmin / du) T ^ (-3/4)` and
`δ = √(du * dmin) T ^ (-1/4)`. -/
theorem banditGpc_regret_convex_scaled {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W
      (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    banditGpcExpectedCost T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (dacComparatorSetScaled h dx du κ α R) ≤
      banditGpcConvexConstScaled dx du h κ α W R C G D_xu * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro η δ hK K
  have hη : 0 < η := eta_convex_pos hT
  have hδ : 0 < δ := delta_convex_pos hT
  have hmaster := banditGpc_regret_convex_of_params hT hh hhT plant c hc_conv hc_cd w hA
    hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hcu hexp hη M₀ hM₀
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hterms := convex_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h) (α := α)
    hT hh hκ hW hR hC hG hD zero_lt_one
  simp only [one_mul, inv_one, max_self] at hterms
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def]
  exact hmaster.trans hterms

/-- Dimension-factored form of `banditGpc_regret_convex_scaled` with dimension-free prefactor
`banditGpcConvexPrefactor * √(du * d_min) * T ^ (3 / 4)`. -/
theorem banditGpc_regret_convex_scaled_prefactor {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ) (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W
      (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    banditGpcExpectedCost T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (dacComparatorSetScaled h dx du κ α R) ≤
      banditGpcConvexPrefactor h κ α W R C G D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  have hbound := banditGpc_regret_convex_scaled hT hh hhT plant c hc_conv hc_cd w hA
    hα_pos hα_le hκ_one hB hw hR hC hG hXD hc_bound hcx hcu hexp M₀ hM₀
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W _ R).symm ▸ hXD))
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (banditGpcConvexConstScaled_le_prefactor dx du h hκ hW hR hC hG hD) (by positivity))

/-- **Theorem 3 (`thm:34`, part 1)**: tuned convex Bandit GPC expected regret bound against
`sInf` over the canonical DAC comparator set `Optimization.dacComparatorSet h dx du κ α`. -/
theorem banditGpc_regret_convex {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤
      D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α) :
    let η : ℝ := √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_unscaled_props h du dx hκ_one hα_le
    let K := frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcConvexConst dx du h κ α W C G D_xu * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro η δ hK K
  have hEq_set : dacComparatorSetScaled h dx du κ α 1 = Optimization.dacComparatorSet h dx du κ α :=
    dacComparatorSetScaled_one_eq h dx du κ α
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α 1 := by
    rwa [hEq_set]
  have hs := banditGpc_regret_convex_scaled hT hh hhT plant c hc_conv hc_cd w hA
    hα_pos hα_le hκ_one hB hw zero_le_one hC hG hXD hc_bound hcx hcu hexp M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le zero_le_one
  have heq_int := banditGpc_integral_eq_of_set_eq (T := T) plant c w
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀ η δ
  dsimp only at hs
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def] at hs
  rw [← heq_int, ← hEq_set]
  exact hs

/-- **Theorem 3 (`thm:34`, part 2 — scaled comparator set)**: tuned `L`-smooth Bandit GPC expected
regret bound `banditGpcSmoothConstScaled * T ^ (2 / 3)` with
`η = dmin ^ (1/3) / (du^(2/3) T^(2/3))` and `δ = (du * dmin) ^ (1/3) * T ^ (-1/6)`. -/
theorem banditGpc_regret_smooth_scaled {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
      (T : ℝ) ^ (-(1 / 6 : ℝ))) R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    banditGpcExpectedCost T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (dacComparatorSetScaled h dx du κ α R) ≤
      banditGpcSmoothConstScaled dx du h κ α W R C G L D_xu * (T : ℝ) ^ (2 / 3 : ℝ) := by
  intro η δ hK K
  have hη : 0 < η := eta_smooth_pos hT
  have hδ : 0 < δ := delta_smooth_pos hT
  have hmaster := banditGpc_regret_smooth_of_params hT hh hhT plant c hc_conv w hA
    hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hc_diff hc_lip hexp hη M₀ hM₀
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hL_nn : 0 ≤ L := by
    let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (0, EuclideanSpace.single ⟨0, NeZero.pos du⟩ (1 : ℝ))
    have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
        ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
      simp [e]
    have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
    have htest := hc_lip 0 e 0 e
    rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
    exact (abs_nonneg _).trans htest
  have hterms := smooth_tuned_terms_le (T := T) (dx := dx) (du := du) (h := h)
    hT hh hκ hα_pos hW hR hC hG hL_nn hD zero_lt_one
  simp only [one_mul, inv_one, max_self] at hterms
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def]
  exact hmaster.trans hterms

/-- Dimension-factored form of `banditGpc_regret_smooth_scaled` with dimension-free prefactor
`banditGpcSmoothPrefactor * (du * d_min * T) ^ (2 / 3)`. -/
theorem banditGpc_regret_smooth_scaled_prefactor {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ) (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
      (T : ℝ) ^ (-(1 / 6 : ℝ))) R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let η : ℝ := ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    banditGpcExpectedCost T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (dacComparatorSetScaled h dx du κ α R) ≤
      banditGpcSmoothPrefactor h κ α W R C G L D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  have hbound := banditGpc_regret_smooth_scaled hT hh hhT plant c hc_conv w hA
    hα_pos hα_le hκ_one hB hw hR hC hG hXD hc_bound hcx hc_diff hc_lip hexp M₀ hM₀
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W _ R).symm ▸ hXD))
  have hL_nn : 0 ≤ L := by
    let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (0, EuclideanSpace.single ⟨0, NeZero.pos du⟩ (1 : ℝ))
    have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
        ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
      simp [e]
    have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
    have htest := hc_lip 0 e 0 e
    rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
    exact (abs_nonneg _).trans htest
  have hrpow :
      ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) =
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  refine hbound.trans ((mul_le_mul_of_nonneg_right
    (banditGpcSmoothConstScaled_le_prefactor dx du h hκ hα_pos hW hR hC hG hL_nn hD)
    (by positivity)).trans_eq ?_)
  rw [mul_assoc, hrpow]

/-- **Theorem 3 (`thm:34`, part 2)**: tuned `L`-smooth Bandit GPC expected regret bound against
`sInf` over the canonical DAC comparator set `Optimization.dacComparatorSet h dx du κ α`. -/
theorem banditGpc_regret_smooth {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
      (T : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α) :
    let η : ℝ := ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_unscaled_props h du dx hκ_one hα_le
    let K := frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcSmoothConst dx du h κ α W C G L D_xu * (T : ℝ) ^ (2 / 3 : ℝ) := by
  intro η δ hK K
  have hEq_set : dacComparatorSetScaled h dx du κ α 1 = Optimization.dacComparatorSet h dx du κ α :=
    dacComparatorSetScaled_one_eq h dx du κ α
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α 1 := by
    rwa [hEq_set]
  have hs := banditGpc_regret_smooth_scaled hT hh hhT plant c hc_conv w hA
    hα_pos hα_le hκ_one hB hw zero_le_one hC hG hXD hc_bound hcx hc_diff hc_lip hexp M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le zero_le_one
  have heq_int := banditGpc_integral_eq_of_set_eq (T := T) plant c w
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀ η δ
  dsimp only at hs
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def] at hs
  rw [← heq_int, ← hEq_set]
  exact hs

end TunedRegretBounds

end Papers.arxiv_2305_17552
