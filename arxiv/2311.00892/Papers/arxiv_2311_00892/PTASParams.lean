module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.Phase1Samples
public import Papers.arxiv_2311_00892.VotingCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative PTAS Parameters and Phase 1 Initial Sampling (`main.tex` §4.1)

Formalizes the explicit parameter schedule satisfying equations `\eqref{eq:param2}` through
`\eqref{eq:param4}` and `\eqref{eq:delta_s_1}` (`main.tex:1235–1253`), Phase 1's combined
perfect-initial-samples probability bound (`main.tex:926–974`), and perturbation stability of
`LayerSystem` fullness.

## Main definitions

* `PTASParams`, `mkPTASParams`, `PTASParams.Valid`: explicit parameter schedule for Theorem
  `thm:main`.
* `LayerSystem.perturb`: fullness preservation under small-fraction layer perturbations.
* `PerfectInitialSample`: conjunction of Phase 1 Events (1)–(4) (`main.tex:926–974`).

## Main results

* `mkPTASParams_valid`: verifies all parameter inequalities for `0 < k` and `0 < ε`.
* `prob_allTauGood_ge`: union bound for `AllTauGood` across all layers.
* `prob_perfectInitialSample_ge`: Phase 1 initial samples are perfect with probability `≥ 1 - δ₁`.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix Cslib.MachineLearning.PACLearning
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Explicit parameter schedule (`main.tex:1235–1253`) -/

/-- Parameter tuple for the 4-phase multiplicative PTAS (`main.tex:1236–1237`). -/
structure PTASParams where
  /-- Outer phase-level approximation slack `ε₀ = min ε 1 / 3`. -/
  ε₀ : ℝ
  /-- Layer fullness parameter `δ₀ = 1 / (20 k)`. -/
  δ₀ : ℝ
  /-- Phase 1 failure probability `δ₁ = ε₀ / 200`. -/
  δ₁ : ℝ
  /-- Affine-subspace uniform convergence tolerance `τ`. -/
  τ : ℝ
  /-- Clean/dirty block threshold `ε₁`. -/
  ε₁ : ℝ
  /-- Super-separation ratio `δ₂ < ε₁²`. -/
  δ₂ : ℝ
  /-- Additive PTAS accuracy `ε₂` for half-clean hyperblocks. -/
  ε₂ : ℝ
  /-- Block count `gSpan` for spanning-basis sampling (`t₀ ≥ k * gSpan`). -/
  gSpan : ℕ
  /-- Per-layer sample count `t₀`. -/
  t₀ : ℕ

/-- Maximum of `votingSampleSize` across all layer counts `1 ≤ ℓ' ≤ k + 1`. -/
noncomputable def votingSampleSizeSup (k : ℕ) (δ₀ ε' : ℝ) : ℕ :=
  (Finset.Icc 1 (k + 1)).sup fun ℓ' => votingSampleSize k ℓ' δ₀ ε'

/-- Explicit parameter schedule for rank `k` and accuracy `ε` (`main.tex:1246–1252`). -/
noncomputable def mkPTASParams (k : ℕ) (ε : ℝ) : PTASParams :=
  let ε₀ : ℝ := min ε 1 / 3
  let δ₀ : ℝ := 1 / (20 * (k : ℝ))
  let δ₁ : ℝ := ε₀ / 200
  let τ : ℝ := ε₀ * δ₀ / 200000
  let gSpan : ℕ := Nat.ceil (Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / δ₁) / δ₀) + 1
  let tSpan : ℕ := k * gSpan
  let tTau : ℕ := Nat.ceil (uniformConvergenceSampleSize (k + 1) τ (δ₁ / (8 * ((k : ℝ) + 1)))) + 1
  let tVote1 : ℕ := votingSampleSizeSup k δ₀ (ε₀ / 16)
  let tVote2 : ℕ := votingSampleSizeSup k (δ₀ / 2) (ε₀ / 16)
  let tVote4 : ℕ := votingSampleSizeSup k δ₀ (ε₀ / 2)
  let t₀ : ℕ := max (max tSpan tTau) (max tVote1 (max tVote2 tVote4))
  let ε₁ : ℝ := min (δ₁ / (4 * ((k : ℝ) + 1) ^ 2 * ((t₀ : ℝ) + 1) ^ 2))
    (min (ε₀ / (100 * ((k : ℝ) + 1) ^ 2)) (δ₀ ^ 2 * ε₀ / (400000 * ((k : ℝ) + 1))))
  let δ₂ : ℝ := min (ε₁ ^ 2 / 2) (ε₀ * δ₀ / 100000)
  let ε₂ : ℝ := ε₀ * halfCleanSizeFactor (k + 1) (k + 1) ε₁ δ₂ / (100 * ((k : ℝ) + 1) ^ 3)
  { ε₀, δ₀, δ₁, τ, ε₁, δ₂, ε₂, gSpan, t₀ }

/-- Validity bundle collecting all parameter inequalities `\eqref{eq:param2}`–`\eqref{eq:param4}`
and `\eqref{eq:delta_s_1}` (`main.tex:1238–1252`). -/
structure PTASParams.Valid (k : ℕ) (ε : ℝ) (P : PTASParams) : Prop where
  ε₀_pos : 0 < P.ε₀
  ε₀_le : P.ε₀ ≤ 1 / 3
  sq_le : (1 + P.ε₀) ^ 2 ≤ 1 + ε
  δ₀_pos : 0 < P.δ₀
  δ₀_le : P.δ₀ ≤ 1
  decay : 2 * (k : ℝ) * P.δ₀ ≤ 1 / 2
  δ₁_pos : 0 < P.δ₁
  δ₁_le : P.δ₁ ≤ 1 / 4
  δ₁_small : P.δ₁ ≤ P.ε₀ / 200
  τ_pos : 0 < P.τ
  τ_le10 : P.τ ≤ 10
  τ_lt_half : P.τ < (P.δ₀ / 2) / 100
  τ_budget : 1000 * P.τ / (P.δ₀ / 2) ≤ P.ε₀ / 100
  gSpan_bound : ((k : ℝ) + 1) * (k : ℝ) * (1 - P.δ₀) ^ P.gSpan ≤ P.δ₁ / 8
  t₀_span : k * P.gSpan ≤ P.t₀
  t₀_tau : uniformConvergenceSampleSize (k + 1) P.τ (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ (P.t₀ : ℝ)
  t₀_vote1 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 → votingSampleSize k ℓ' P.δ₀ (P.ε₀ / 16) ≤ P.t₀
  t₀_vote2 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 → votingSampleSize k ℓ' (P.δ₀ / 2) (P.ε₀ / 16) ≤ P.t₀
  t₀_vote4 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 → votingSampleSize k ℓ' P.δ₀ (P.ε₀ / 2) ≤ P.t₀
  ε₁_pos : 0 < P.ε₁
  ε₁_le : P.ε₁ ≤ 1
  param2 : ((k : ℝ) + 1) ^ 2 * (P.t₀ : ℝ) ^ 2 * P.ε₁ ≤ P.δ₁ / 4
  dirty_budget : ((k : ℝ) + 1) ^ 2 * P.ε₁ ≤ P.ε₀ / 100
  mistake_budget : 3200 * ((k : ℝ) + 1) * P.ε₁ / P.δ₀ ^ 2 ≤ P.ε₀ / 100
  δ₂_pos : 0 < P.δ₂
  δ₂_le : P.δ₂ ≤ 1
  delta_s_1 : P.δ₂ < P.ε₁ ^ 2
  δ₂_budget : 400 * P.δ₂ / (P.δ₀ / 2) ≤ P.ε₀ / 100
  ε₂_pos : 0 < P.ε₂
  halfClean_budget :
    P.ε₂ * ((k : ℝ) + 1) ^ 3 / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ ≤ P.ε₀ / 100

/-- Every `k ≥ 1` and `ε > 0` admits a valid explicit parameter tuple `mkPTASParams k ε`. -/
theorem mkPTASParams_valid {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (mkPTASParams k ε).Valid k ε := by
  set P := mkPTASParams k ε
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hε₀pos : 0 < P.ε₀ := by
    change 0 < min ε 1 / 3; have := lt_min hε zero_lt_one; linarith
  have hε₀le : P.ε₀ ≤ 1 / 3 := by
    change min ε 1 / 3 ≤ 1 / 3; linarith [min_le_right ε 1]
  have hε₀leε : 3 * P.ε₀ ≤ ε := by
    change 3 * (min ε 1 / 3) ≤ ε; linarith [min_le_left ε 1]
  have hsq : (1 + P.ε₀) ^ 2 ≤ 1 + ε := by nlinarith
  have hδ₀pos : 0 < P.δ₀ := by change 0 < 1 / (20 * (k : ℝ)); positivity
  have hδ₀le : P.δ₀ ≤ 1 := by
    change 1 / (20 * (k : ℝ)) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hdecay : 2 * (k : ℝ) * P.δ₀ ≤ 1 / 2 := by
    change 2 * (k : ℝ) * (1 / (20 * (k : ℝ))) ≤ 1 / 2
    have : 2 * (k : ℝ) * (1 / (20 * (k : ℝ))) = 1 / 10 := by field_simp; ring
    linarith
  have hδ₁pos : 0 < P.δ₁ := by change 0 < P.ε₀ / 200; linarith
  have hδ₁le : P.δ₁ ≤ 1 / 4 := by change P.ε₀ / 200 ≤ 1 / 4; linarith
  have hδ₁sm : P.δ₁ ≤ P.ε₀ / 200 := le_rfl
  have hτpos : 0 < P.τ := by change 0 < P.ε₀ * P.δ₀ / 200000; positivity
  have hτ10 : P.τ ≤ 10 := by
    change P.ε₀ * P.δ₀ / 200000 ≤ 10; nlinarith
  have hτhalf : P.τ < (P.δ₀ / 2) / 100 := by
    change P.ε₀ * P.δ₀ / 200000 < (P.δ₀ / 2) / 100; nlinarith
  have hτbud : 1000 * P.τ / (P.δ₀ / 2) ≤ P.ε₀ / 100 := by
    have heq : 1000 * P.τ / (P.δ₀ / 2) = P.ε₀ / 100 := by
      change 1000 * (P.ε₀ * P.δ₀ / 200000) / (P.δ₀ / 2) = P.ε₀ / 100
      field_simp; ring
    linarith
  have hgSpan : ((k : ℝ) + 1) * (k : ℝ) * (1 - P.δ₀) ^ P.gSpan ≤ P.δ₁ / 8 := by
    have harg : 0 < 8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁ := by positivity
    have hge : Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁) / P.δ₀ ≤ (P.gSpan : ℝ) := by
      change Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁) / P.δ₀ ≤
        ((Nat.ceil (Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁) / P.δ₀) + 1 : ℕ) : ℝ)
      have h1 := Nat.le_ceil (Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁) / P.δ₀)
      push_cast; linarith
    have hpow : (1 - P.δ₀) ^ P.gSpan ≤ Real.exp (-(P.gSpan : ℝ) * P.δ₀) := by
      have h1 : 1 - P.δ₀ ≤ Real.exp (-P.δ₀) := by
        have := Real.add_one_le_exp (-P.δ₀); linarith
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - P.δ₀) h1 P.gSpan
      rw [← Real.exp_nat_mul] at h2
      simpa [mul_neg, neg_mul] using h2
    have hexp : Real.exp (-(P.gSpan : ℝ) * P.δ₀) ≤ P.δ₁ / (8 * ((k : ℝ) + 1) * (k : ℝ)) := by
      have hle : -(P.gSpan : ℝ) * P.δ₀ ≤ -Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁) := by
        have hmul := mul_le_mul_of_nonneg_right hge hδ₀pos.le
        rw [div_mul_cancel₀ _ hδ₀pos.ne'] at hmul
        linarith
      calc Real.exp (-(P.gSpan : ℝ) * P.δ₀)
          ≤ Real.exp (-Real.log (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁)) := Real.exp_le_exp.2 hle
        _ = (8 * ((k : ℝ) + 1) * (k : ℝ) / P.δ₁)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg]
        _ = P.δ₁ / (8 * ((k : ℝ) + 1) * (k : ℝ)) := inv_div _ _
    have hcomb := hpow.trans hexp
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ ((k : ℝ) + 1) * (k : ℝ))
    have hsimp : ((k : ℝ) + 1) * (k : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1) * (k : ℝ))) = P.δ₁ / 8 := by
      field_simp
    linarith
  have ht0Span : k * P.gSpan ≤ P.t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ht0Tau : uniformConvergenceSampleSize (k + 1) P.τ (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤
      (P.t₀ : ℝ) := by
    have h1 : Nat.ceil (uniformConvergenceSampleSize (k + 1) P.τ
        (P.δ₁ / (8 * ((k : ℝ) + 1)))) + 1 ≤ P.t₀ :=
      (le_max_right _ _).trans (le_max_left _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le h1))
  have ht0V1 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 → votingSampleSize k ℓ' P.δ₀ (P.ε₀ / 16) ≤ P.t₀ := by
    intro ℓ' h1 h2
    have hm : ℓ' ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨h1, h2⟩
    exact (Finset.le_sup (f := fun r => votingSampleSize k r P.δ₀ (P.ε₀ / 16)) hm).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have ht0V2 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 →
      votingSampleSize k ℓ' (P.δ₀ / 2) (P.ε₀ / 16) ≤ P.t₀ := by
    intro ℓ' h1 h2
    have hm : ℓ' ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨h1, h2⟩
    exact (Finset.le_sup (f := fun r => votingSampleSize k r (P.δ₀ / 2) (P.ε₀ / 16)) hm).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have ht0V4 : ∀ ℓ', 0 < ℓ' → ℓ' ≤ k + 1 → votingSampleSize k ℓ' P.δ₀ (P.ε₀ / 2) ≤ P.t₀ := by
    intro ℓ' h1 h2
    have hm : ℓ' ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨h1, h2⟩
    exact (Finset.le_sup (f := fun r => votingSampleSize k r P.δ₀ (P.ε₀ / 2)) hm).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hε₁pos : 0 < P.ε₁ := by
    change 0 < min _ (min _ _)
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₁le1 : P.ε₁ ≤ P.ε₀ / (100 * ((k : ℝ) + 1) ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₁le : P.ε₁ ≤ 1 := by
    refine hε₁le1.trans ?_
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  have hparam2 : ((k : ℝ) + 1) ^ 2 * (P.t₀ : ℝ) ^ 2 * P.ε₁ ≤ P.δ₁ / 4 := by
    have hle : P.ε₁ ≤ P.δ₁ / (4 * ((k : ℝ) + 1) ^ 2 * ((P.t₀ : ℝ) + 1) ^ 2) := min_le_left _ _
    have htSq : (P.t₀ : ℝ) ^ 2 ≤ ((P.t₀ : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.t₀]
    calc ((k : ℝ) + 1) ^ 2 * (P.t₀ : ℝ) ^ 2 * P.ε₁
        ≤ ((k : ℝ) + 1) ^ 2 * ((P.t₀ : ℝ) + 1) ^ 2 *
            (P.δ₁ / (4 * ((k : ℝ) + 1) ^ 2 * ((P.t₀ : ℝ) + 1) ^ 2)) := by
          have h1 : ((k : ℝ) + 1) ^ 2 * (P.t₀ : ℝ) ^ 2 ≤
              ((k : ℝ) + 1) ^ 2 * ((P.t₀ : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left htSq (by positivity)
          exact mul_le_mul h1 hle hε₁pos.le (by positivity)
      _ = P.δ₁ / 4 := by field_simp
  have hdirty : ((k : ℝ) + 1) ^ 2 * P.ε₁ ≤ P.ε₀ / 100 := by
    have hmul := mul_le_mul_of_nonneg_left hε₁le1 (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2)
    have hsimp : ((k : ℝ) + 1) ^ 2 * (P.ε₀ / (100 * ((k : ℝ) + 1) ^ 2)) = P.ε₀ / 100 := by
      field_simp
    linarith
  have hmistake : 3200 * ((k : ℝ) + 1) * P.ε₁ / P.δ₀ ^ 2 ≤ P.ε₀ / 100 := by
    have hle : P.ε₁ ≤ P.δ₀ ^ 2 * P.ε₀ / (400000 * ((k : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ 3200 * ((k : ℝ) + 1) / P.δ₀ ^ 2)
    have hsimp1 : 3200 * ((k : ℝ) + 1) / P.δ₀ ^ 2 * P.ε₁ =
        3200 * ((k : ℝ) + 1) * P.ε₁ / P.δ₀ ^ 2 := by ring
    have hsimp2 : 3200 * ((k : ℝ) + 1) / P.δ₀ ^ 2 *
        (P.δ₀ ^ 2 * P.ε₀ / (400000 * ((k : ℝ) + 1))) = 3200 / 400000 * P.ε₀ := by
      field_simp
    linarith
  have hδ₂pos : 0 < P.δ₂ := by
    change 0 < min (P.ε₁ ^ 2 / 2) (P.ε₀ * P.δ₀ / 100000)
    exact lt_min (by positivity) (by positivity)
  have hδ₂lt : P.δ₂ < P.ε₁ ^ 2 := by
    have h1 : P.δ₂ ≤ P.ε₁ ^ 2 / 2 := min_le_left _ _
    have h2 : 0 < P.ε₁ ^ 2 := by positivity
    linarith
  have hδ₂le : P.δ₂ ≤ 1 := by
    have h1 : P.ε₁ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hδ₂bud : 400 * P.δ₂ / (P.δ₀ / 2) ≤ P.ε₀ / 100 := by
    have h1 : P.δ₂ ≤ P.ε₀ * P.δ₀ / 100000 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 400 / (P.δ₀ / 2))
    have hsimp1 : 400 / (P.δ₀ / 2) * P.δ₂ = 400 * P.δ₂ / (P.δ₀ / 2) := by ring
    have hsimp2 : 400 / (P.δ₀ / 2) * (P.ε₀ * P.δ₀ / 100000) = 800 / 100000 * P.ε₀ := by
      field_simp; ring
    linarith
  have hHCpos : 0 < halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ :=
    halfCleanSizeFactor_pos (k + 1) (k + 1) hε₁pos hδ₂pos
  have hε₂pos : 0 < P.ε₂ := by
    change 0 < P.ε₀ * halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ / (100 * ((k : ℝ) + 1) ^ 3)
    positivity
  have hHCbud :
      P.ε₂ * ((k : ℝ) + 1) ^ 3 / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ ≤ P.ε₀ / 100 := by
    have heq : P.ε₂ * ((k : ℝ) + 1) ^ 3 / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ =
        P.ε₀ / 100 := by
      change (P.ε₀ * halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ / (100 * ((k : ℝ) + 1) ^ 3)) *
          ((k : ℝ) + 1) ^ 3 / halfCleanSizeFactor (k + 1) (k + 1) P.ε₁ P.δ₂ = P.ε₀ / 100
      field_simp
    linarith
  exact ⟨hε₀pos, hε₀le, hsq, hδ₀pos, hδ₀le, hdecay, hδ₁pos, hδ₁le, hδ₁sm, hτpos, hτ10, hτhalf,
    hτbud, hgSpan, ht0Span, ht0Tau, ht0V1, ht0V2, ht0V4, hε₁pos, hε₁le, hparam2, hdirty, hmistake,
    hδ₂pos, hδ₂le, hδ₂lt, hδ₂bud, hε₂pos, hHCbud⟩

/-! ### Perturbation stability of `LayerSystem` and `AllTauGood` probability -/

/-- Perturbing at most a `δ₀ / 2` fraction of vectors in each layer of a `LayerSystem` (while
keeping every vector inside its layer subspace) preserves `LayerSystem` with parameter `δ₀ / 2`. -/
@[expose, simps] noncomputable def LayerSystem.perturb {n k ℓ : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (u' : Fin n → EuclideanSpace ℝ (Fin k))
    (hmem : ∀ j, ∀ q ∈ L.layer j, u' q ∈ L.subspace j)
    [DecidableEq (EuclideanSpace ℝ (Fin k))]
    (hdiff : ∀ j, (((L.layer j).filter fun q => u' q ≠ u q).card : ℝ) ≤
      (δ₀ / 2) * ((L.layer j).card : ℝ)) :
    LayerSystem u' (δ₀ / 2) ℓ where
  layer := L.layer
  subspace := L.subspace
  nonempty := L.nonempty
  disjoint := L.disjoint
  decay := L.decay
  subspace_mono := L.subspace_mono
  mem_subspace := hmem
  full j T' hlt hprev := by
    classical
    have hsub : ((L.layer j).filter fun q => u' q ∈ T') ⊆
        ((L.layer j).filter fun q => u q ∈ T') ∪ ((L.layer j).filter fun q => u' q ≠ u q) := by
      intro q hq
      obtain ⟨hqL, hqu'⟩ := Finset.mem_filter.1 hq
      by_cases heq : u' q = u q
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hqL, heq ▸ hqu'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqL, heq⟩)
    have hnc1 : ({q : Fin n | q ∈ L.layer j ∧ u' q ∈ T'} : Set (Fin n)).ncard =
        ((L.layer j).filter fun q => u' q ∈ T').card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext q; simp
    have hnc2 : ({q : Fin n | q ∈ L.layer j ∧ u q ∈ T'} : Set (Fin n)).ncard =
        ((L.layer j).filter fun q => u q ∈ T').card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext q; simp
    have hcard : (((L.layer j).filter fun q => u' q ∈ T').card : ℝ) ≤
        (((L.layer j).filter fun q => u q ∈ T').card : ℝ) +
        (((L.layer j).filter fun q => u' q ≠ u q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdiffj : (((L.layer j).filter fun q => u' q ≠ u q).card : ℝ) ≤
        (δ₀ / 2) * ((L.layer j).card : ℝ) := by
      convert hdiff j using 2
    have hfull := L.full j T' hlt hprev
    rw [hnc1]
    rw [hnc2] at hfull
    linarith

/-- Union bound for `AllTauGood` across all `ℓ` layers of a `LayerSystem`. -/
theorem prob_allTauGood_ge {n k ℓ t : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ τ δ : ℝ}
    (L : LayerSystem u δ₀ ℓ) (hτ : 0 < τ) (hτ10 : τ ≤ 10) (hδ : 0 < δ)
    (ht : uniformConvergenceSampleSize (k + 1) τ δ ≤ (t : ℝ))
    [hDec : DecidablePred (AllTauGood L τ t)] :
    (1 - (ℓ : ℝ) * δ) * (Fintype.card (VotingSample L t) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ) := by
  classical
  obtain rfl : hDec = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let Bad (j : Fin ℓ) : Finset (VotingSample L t) :=
    Finset.univ.filter fun ω => ¬ IsTauGoodLayer u (L.layer j) τ (fun p => (ω j p).1)
  have hCompl : (Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω) ⊆
      (Finset.univ : Finset (Fin ℓ)).biUnion Bad := by
    intro ω hω
    have hnot := (Finset.mem_filter.1 hω).2
    rw [allTauGood_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hEach : ∀ j : Fin ℓ, ((Bad j).card : ℝ) ≤ δ * (Fintype.card (VotingSample L t) : ℝ) := by
    intro j
    have h1 := prob_not_isTauGoodLayer_le u (L.nonempty j) hτ hτ10 hδ ht
    have hlift := card_filter_votingSample_eval_le L j
      (fun s => ¬ IsTauGoodLayer u (L.layer j) τ (fun p => (s p).1)) (δ := δ) (by
        refine (le_of_eq ?_).trans h1
        exact congrArg (fun m : ℕ => (m : ℝ))
          (congrArg Finset.card
            (by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and])))
    refine (le_of_eq ?_).trans hlift
    exact congrArg (fun m : ℕ => (m : ℝ))
      (congrArg Finset.card
        (by ext ω; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]))
  have hBadCard : ((Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω).card : ℝ) ≤
      ((ℓ : ℝ) * δ) * (Fintype.card (VotingSample L t) : ℝ) := by
    have hU : ((Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω).card : ℝ) ≤
        ∑ j : Fin ℓ, ((Bad j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hCompl).trans Finset.card_biUnion_le
    calc _ ≤ ∑ _j : Fin ℓ, (δ * (Fintype.card (VotingSample L t) : ℝ)) :=
          hU.trans (Finset.sum_le_sum fun j _ => hEach j)
      _ = ((ℓ : ℝ) * δ) * (Fintype.card (VotingSample L t) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hSum : (Finset.univ.filter (AllTauGood L τ t)).card +
      (Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω).card =
      Fintype.card (VotingSample L t) := by
    have hdisj : Disjoint (Finset.univ.filter (AllTauGood L τ t))
        (Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter (AllTauGood L τ t)) ∪
        (Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω) = Finset.univ := by
      ext ω; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hunion, Finset.card_univ]
  have hSumR : ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ) +
      ((Finset.univ.filter fun ω : VotingSample L t => ¬ AllTauGood L τ t ω).card : ℝ) =
      (Fintype.card (VotingSample L t) : ℝ) := by exact_mod_cast hSum
  linarith

/-! ### Phase 1 combined perfect initial samples (`main.tex:926–974`) -/

/-- Phase 1 perfect-initial-samples event (`main.tex:926–974`):
1. Every clean block `(i, j)` agrees with `A` on all `t₀ × t₀` sampled entries `(sR i p, sC j q)`.
2. Every row layer sample `sR i` spans `L_R.subspace i` modulo `L_R.subspace (i - 1)`.
3. Every column layer sample `sC j` spans `L_C.subspace j` modulo `L_C.subspace (j - 1)`.
4. Both `sR` and `sC` satisfy `AllTauGood`. -/
def PerfectInitialSample {nR nC k ℓR ℓC t₀ : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    {u : Fin nR → EuclideanSpace ℝ (Fin k)} {w : Fin nC → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L_R : LayerSystem u δ₀ ℓR) (L_C : LayerSystem w δ₀ ℓC)
    (opt ε₁ τ : ℝ) (pr : VotingSample L_R t₀ × VotingSample L_C t₀) : Prop :=
  (∀ (i : Fin ℓR) (j : Fin ℓC),
    classifyBlock opt ε₁ ((L_R.layer i).card * (L_C.layer j).card) = .clean →
    ∀ p q : Fin t₀,
      dotProduct (u (pr.1 i p).1).ofLp (w (pr.2 j q).1).ofLp = A (pr.1 i p).1 (pr.2 j q).1) ∧
  (∀ i : Fin ℓR,
    (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
      Submodule.span ℝ (Set.range fun p : Fin t₀ => u (pr.1 i p).1) = L_R.subspace i) ∧
  (∀ j : Fin ℓC,
    (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
      Submodule.span ℝ (Set.range fun q : Fin t₀ => w (pr.2 j q).1) = L_C.subspace j) ∧
  AllTauGood L_R τ t₀ pr.1 ∧ AllTauGood L_C τ t₀ pr.2

/-- Lift a single-block pair event on `(Fin t₀ → DomR i) × (Fin t₀ → DomC j)` to
`VotingSample L_R t₀ × VotingSample L_C t₀`. -/
private theorem card_filter_prod_votingSample_eval_le {nR nC k ℓR ℓC t₀ : ℕ}
    {u : Fin nR → EuclideanSpace ℝ (Fin k)} {w : Fin nC → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L_R : LayerSystem u δ₀ ℓR) (L_C : LayerSystem w δ₀ ℓC) (i : Fin ℓR) (j : Fin ℓC)
    (P : (Fin t₀ → {r : Fin nR // r ∈ L_R.layer i}) ×
      (Fin t₀ → {c : Fin nC // c ∈ L_C.layer j}) → Prop) [DecidablePred P] {δ : ℝ}
    (hP : ((Finset.univ.filter P).card : ℝ) ≤
      δ * (Fintype.card ((Fin t₀ → {r : Fin nR // r ∈ L_R.layer i}) ×
        (Fin t₀ → {c : Fin nC // c ∈ L_C.layer j})) : ℝ)) :
    ((Finset.univ.filter fun pr : VotingSample L_R t₀ × VotingSample L_C t₀ =>
      P (pr.1 i, pr.2 j)).card : ℝ) ≤
      δ * (Fintype.card (VotingSample L_R t₀ × VotingSample L_C t₀) : ℝ) := by
  let DomR (r : Fin ℓR) := Fin t₀ → {x : Fin nR // x ∈ L_R.layer r}
  let DomC (c : Fin ℓC) := Fin t₀ → {y : Fin nC // y ∈ L_C.layer c}
  let RestR := ∀ r : {r : Fin ℓR // r ≠ i}, DomR r.1
  let RestC := ∀ c : {c : Fin ℓC // c ≠ j}, DomC c.1
  let eR : VotingSample L_R t₀ ≃ DomR i × RestR :=
    { toFun := fun s => (s i, fun r => s r.1)
      invFun := fun pr r => if hr : r = i then hr ▸ pr.1 else pr.2 ⟨r, hr⟩
      left_inv := fun s => by
        funext r; dsimp only; split_ifs with hr
        · subst hr; rfl
        · rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by funext ⟨r, hr⟩; simp [hr]) }
  let eC : VotingSample L_C t₀ ≃ DomC j × RestC :=
    { toFun := fun s => (s j, fun c => s c.1)
      invFun := fun pr c => if hc : c = j then hc ▸ pr.1 else pr.2 ⟨c, hc⟩
      left_inv := fun s => by
        funext c; dsimp only; split_ifs with hc
        · subst hc; rfl
        · rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by funext ⟨c, hc⟩; simp [hc]) }
  let e : (VotingSample L_R t₀ × VotingSample L_C t₀) ≃ (DomR i × DomC j) × (RestR × RestC) :=
    (Equiv.prodCongr eR eC).trans (Equiv.prodProdProdComm _ _ _ _)
  have he1 : ∀ pr : VotingSample L_R t₀ × VotingSample L_C t₀, (e pr).1 = (pr.1 i, pr.2 j) :=
    fun _ => rfl
  have hcard : (Finset.univ.filter fun pr : VotingSample L_R t₀ × VotingSample L_C t₀ =>
      P (pr.1 i, pr.2 j)).card = (Finset.univ.filter P).card * Fintype.card (RestR × RestC) := by
    rw [← Finset.card_univ (α := RestR × RestC), ← Finset.card_product]
    refine Finset.card_bij (fun pr _ => e pr) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro pr hpr
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [he1]; exact (Finset.mem_filter.1 hpr).2
    · intro z hz
      refine ⟨e.symm z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hz).1).2
      have h2 := he1 (e.symm z); rw [e.apply_symm_apply] at h2
      rw [← h2]; exact h1
  have htot : (Fintype.card (VotingSample L_R t₀ × VotingSample L_C t₀) : ℝ) =
      (Fintype.card (DomR i × DomC j) : ℝ) * (Fintype.card (RestR × RestC) : ℝ) := by
    have h1 := Fintype.card_congr e
    conv_rhs at h1 => rw [Fintype.card_prod]
    exact_mod_cast h1
  rw [hcard, Nat.cast_mul, htot]
  calc ((Finset.univ.filter P).card : ℝ) * (Fintype.card (RestR × RestC) : ℝ)
      ≤ (δ * (Fintype.card (DomR i × DomC j) : ℝ)) * (Fintype.card (RestR × RestC) : ℝ) :=
        mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)
    _ = δ * ((Fintype.card (DomR i × DomC j) : ℝ) * (Fintype.card (RestR × RestC) : ℝ)) := by ring

/-- **Phase 1 guarantee (`main.tex:926–974`)**: under any valid `PTASParams`, the initial samples
`(sR, sC)` are perfect with probability at least `1 - P.δ₁`. -/
theorem prob_perfectInitialSample_ge {nR nC k ℓR ℓC : ℕ} {ε : ℝ}
    {P : PTASParams} (hP : P.Valid k ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    {u : Fin nR → EuclideanSpace ℝ (Fin k)} {w : Fin nC → EuclideanSpace ℝ (Fin k)}
    (L_R : LayerSystem u P.δ₀ ℓR) (L_C : LayerSystem w P.δ₀ ℓC)
    (hℓR : ℓR ≤ k + 1) (hℓC : ℓC ≤ k + 1)
    [hDec : DecidablePred (PerfectInitialSample (t₀ := P.t₀) A L_R L_C
      (l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) : ℝ) P.ε₁ P.τ)] :
    (1 - P.δ₁) * (Fintype.card (VotingSample L_R P.t₀ × VotingSample L_C P.t₀) : ℝ) ≤
      ((Finset.univ.filter
        (PerfectInitialSample (t₀ := P.t₀) A L_R L_C
          (l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) : ℝ) P.ε₁ P.τ)).card : ℝ) := by
  classical
  obtain rfl : hDec = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let opt : ℝ := (l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) : ℝ)
  change _ ≤ ((Finset.univ.filter
    (PerfectInitialSample (t₀ := P.t₀) A L_R L_C opt P.ε₁ P.τ)).card : ℝ)
  let All := VotingSample L_R P.t₀ × VotingSample L_C P.t₀
  let uF : Fin nR → Fin k → ℝ := fun p => (u p).ofLp
  let wF : Fin nC → Fin k → ℝ := fun q => (w q).ofLp
  -- Event 1 bad set: clean block `(i, j)` has a disagreeing sample pair.
  let Bad1 (ij : Fin ℓR × Fin ℓC) : Finset All := Finset.univ.filter fun pr =>
    classifyBlock opt P.ε₁ ((L_R.layer ij.1).card * (L_C.layer ij.2).card) = .clean ∧
    ∃ p q : Fin P.t₀, dotProduct (uF (pr.1 ij.1 p).1) (wF (pr.2 ij.2 q).1) ≠
      A (pr.1 ij.1 p).1 (pr.2 ij.2 q).1
  have hBad1 : ∀ ij : Fin ℓR × Fin ℓC,
      ((Bad1 ij).card : ℝ) ≤ ((P.t₀ : ℝ) ^ 2 * P.ε₁) * (Fintype.card All : ℝ) := by
    intro ij
    by_cases hcl : classifyBlock opt P.ε₁ ((L_R.layer ij.1).card * (L_C.layer ij.2).card) = .clean
    · have hgt : opt / P.ε₁ < (((L_R.layer ij.1).card * (L_C.layer ij.2).card : ℕ) : ℝ) :=
        classifyBlock_eq_clean_iff.1 hcl
      have hsub : (submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2) uF wF : ℝ) ≤
          P.ε₁ * ((L_R.layer ij.1).card : ℝ) * ((L_C.layer ij.2).card : ℝ) := by
        have hle : (submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2) uF wF : ℝ) ≤ opt := by
          have h1 : submatrixL0Error A (L_R.layer ij.1) (L_C.layer ij.2) uF wF ≤
              l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) := by
            rw [← submatrixL0Error_univ A (fun p => (u p).ofLp) (fun q => (w q).ofLp),
              submatrixL0Error_eq_card_filter, submatrixL0Error_eq_card_filter]
            exact Finset.card_le_card fun xy hxy =>
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                (Finset.mem_filter.1 hxy).2⟩
          exact Nat.cast_le.2 h1
        have hmul := (div_lt_iff₀ hP.ε₁_pos).1 hgt
        rw [Nat.cast_mul] at hmul
        nlinarith
      have hblk := prob_clean_block_sample_error_le (t₀ := P.t₀) A
        (L_R.layer ij.1) (L_C.layer ij.2) uF wF hsub
      have hlift := card_filter_prod_votingSample_eval_le L_R L_C ij.1 ij.2
        (fun xy => ∃ p q : Fin P.t₀,
          dotProduct (uF (xy.1 p).1) (wF (xy.2 q).1) ≠ A (xy.1 p).1 (xy.2 q).1) hblk
      refine (le_of_eq ?_).trans hlift
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext pr; simp [Bad1, hcl]))
    · have hemp : Bad1 ij = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro _ _ h; exact hcl h.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have := hP.ε₁_pos.le; positivity
  -- Event 2 bad set: row layer `i` fails to span `L_R.subspace i`.
  let Bad2 (i : Fin ℓR) : Finset All := Finset.univ.filter fun pr =>
    (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
      Submodule.span ℝ (Set.range fun p : Fin P.t₀ => u (pr.1 i p).1) < L_R.subspace i
  have hBad2 : ∀ i : Fin ℓR,
      ((Bad2 i).card : ℝ) ≤ ((k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ) := by
    intro i
    have hsp := prob_not_span_layer_le hP.δ₀_le L_R i hP.t₀_span
    have hlift := card_filter_votingSample_eval_le L_R i _ hsp
    have hprod : ((Bad2 i).card : ℝ) =
        ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ =>
          (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
            Submodule.span ℝ (Set.range fun p : Fin P.t₀ => u (sR i p).1) <
              L_R.subspace i).card : ℝ) * (Fintype.card (VotingSample L_C P.t₀) : ℝ) := by
      have hnat : (Bad2 i).card =
          ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ =>
            (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
              Submodule.span ℝ (Set.range fun p : Fin P.t₀ => u (sR i p).1) <
                L_R.subspace i) ×ˢ (Finset.univ : Finset (VotingSample L_C P.t₀))).card := by
        congr 1; ext ⟨sR, sC⟩
        exact ⟨fun h => Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _⟩,
          fun h => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2⟩⟩
      rw [hnat, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    rw [hprod, show (Fintype.card All : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
          (Fintype.card (VotingSample L_C P.t₀) : ℝ) by
      simp [All, Fintype.card_prod]]
    calc _ ≤ ((k : ℝ) * (1 - P.δ₀) ^ P.gSpan * (Fintype.card (VotingSample L_R P.t₀) : ℝ)) *
            (Fintype.card (VotingSample L_C P.t₀) : ℝ) :=
          mul_le_mul_of_nonneg_right hlift (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Event 3 bad set: column layer `j` fails to span `L_C.subspace j`.
  let Bad3 (j : Fin ℓC) : Finset All := Finset.univ.filter fun pr =>
    (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
      Submodule.span ℝ (Set.range fun q : Fin P.t₀ => w (pr.2 j q).1) < L_C.subspace j
  have hBad3 : ∀ j : Fin ℓC,
      ((Bad3 j).card : ℝ) ≤ ((k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ) := by
    intro j
    have hsp := prob_not_span_layer_le hP.δ₀_le L_C j hP.t₀_span
    have hlift := card_filter_votingSample_eval_le L_C j _ hsp
    have hprod : ((Bad3 j).card : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
        ((Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
          (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
            Submodule.span ℝ (Set.range fun q : Fin P.t₀ => w (sC j q).1) <
              L_C.subspace j).card : ℝ) := by
      have hnat : (Bad3 j).card =
          ((Finset.univ : Finset (VotingSample L_R P.t₀)) ×ˢ
            (Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
              (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
                Submodule.span ℝ (Set.range fun q : Fin P.t₀ => w (sC j q).1) <
                  L_C.subspace j)).card := by
        congr 1; ext ⟨sR, sC⟩
        exact ⟨fun h => Finset.mem_product.2
            ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩,
          fun h => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_product.1 h).2).2⟩⟩
      rw [hnat, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    rw [hprod, show (Fintype.card All : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
          (Fintype.card (VotingSample L_C P.t₀) : ℝ) by
      simp [All, Fintype.card_prod]]
    calc _ ≤ (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
            ((k : ℝ) * (1 - P.δ₀) ^ P.gSpan * (Fintype.card (VotingSample L_C P.t₀) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlift (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Event 4 bad sets: `¬ AllTauGood L_R` and `¬ AllTauGood L_C`.
  let Bad4R : Finset All := Finset.univ.filter fun pr => ¬ AllTauGood L_R P.τ P.t₀ pr.1
  let Bad4C : Finset All := Finset.univ.filter fun pr => ¬ AllTauGood L_C P.τ P.t₀ pr.2
  have hδTauPos : 0 < P.δ₁ / (8 * ((k : ℝ) + 1)) := by
    have := hP.δ₁_pos; positivity
  have hBad4R : ((Bad4R).card : ℝ) ≤ (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
    have hgood := prob_allTauGood_ge L_R hP.τ_pos hP.τ_le10 hδTauPos hP.t₀_tau
    have hsumR : (Finset.univ.filter (AllTauGood L_R P.τ P.t₀)).card +
        (Finset.univ.filter fun sR : VotingSample L_R P.t₀ => ¬ AllTauGood L_R P.τ P.t₀ sR).card =
        Fintype.card (VotingSample L_R P.t₀) := by
      have hdisj : Disjoint (Finset.univ.filter (AllTauGood L_R P.τ P.t₀))
          (Finset.univ.filter fun sR => ¬ AllTauGood L_R P.τ P.t₀ sR) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter (AllTauGood L_R P.τ P.t₀)) ∪
          (Finset.univ.filter fun sR => ¬ AllTauGood L_R P.τ P.t₀ sR) = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hun, Finset.card_univ]
    have hnotR : ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ =>
        ¬ AllTauGood L_R P.τ P.t₀ sR).card : ℝ) ≤
        (P.δ₁ / 8) * (Fintype.card (VotingSample L_R P.t₀) : ℝ) := by
      have hsumRR : ((Finset.univ.filter (AllTauGood L_R P.τ P.t₀)).card : ℝ) +
          ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ =>
            ¬ AllTauGood L_R P.τ P.t₀ sR).card : ℝ) =
          (Fintype.card (VotingSample L_R P.t₀) : ℝ) := by exact_mod_cast hsumR
      have hℓle : (ℓR : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ P.δ₁ / 8 := by
        have h1 : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
        have h2 := mul_le_mul_of_nonneg_right h1 hδTauPos.le
        have h3 : ((k : ℝ) + 1) * (P.δ₁ / (8 * ((k : ℝ) + 1))) = P.δ₁ / 8 := by field_simp
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_R P.t₀))]
    have hprod : (Bad4R.card : ℝ) =
        ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ =>
          ¬ AllTauGood L_R P.τ P.t₀ sR).card : ℝ) * (Fintype.card (VotingSample L_C P.t₀) : ℝ) := by
      have hnat : Bad4R.card =
          ((Finset.univ.filter fun sR : VotingSample L_R P.t₀ => ¬ AllTauGood L_R P.τ P.t₀ sR) ×ˢ
            (Finset.univ : Finset (VotingSample L_C P.t₀))).card := by
        congr 1; ext ⟨sR, sC⟩
        exact ⟨fun h => Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _⟩,
          fun h => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2⟩⟩
      rw [hnat, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    rw [hprod, show (Fintype.card All : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
          (Fintype.card (VotingSample L_C P.t₀) : ℝ) by simp [All, Fintype.card_prod]]
    calc _ ≤ ((P.δ₁ / 8) * (Fintype.card (VotingSample L_R P.t₀) : ℝ)) *
            (Fintype.card (VotingSample L_C P.t₀) : ℝ) :=
          mul_le_mul_of_nonneg_right hnotR (Nat.cast_nonneg _)
      _ = _ := by ring
  have hBad4C : ((Bad4C).card : ℝ) ≤ (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
    have hgood := prob_allTauGood_ge L_C hP.τ_pos hP.τ_le10 hδTauPos hP.t₀_tau
    have hsumC : (Finset.univ.filter (AllTauGood L_C P.τ P.t₀)).card +
        (Finset.univ.filter fun sC : VotingSample L_C P.t₀ => ¬ AllTauGood L_C P.τ P.t₀ sC).card =
        Fintype.card (VotingSample L_C P.t₀) := by
      have hdisj : Disjoint (Finset.univ.filter (AllTauGood L_C P.τ P.t₀))
          (Finset.univ.filter fun sC => ¬ AllTauGood L_C P.τ P.t₀ sC) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter (AllTauGood L_C P.τ P.t₀)) ∪
          (Finset.univ.filter fun sC => ¬ AllTauGood L_C P.τ P.t₀ sC) = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hun, Finset.card_univ]
    have hnotC : ((Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
        ¬ AllTauGood L_C P.τ P.t₀ sC).card : ℝ) ≤
        (P.δ₁ / 8) * (Fintype.card (VotingSample L_C P.t₀) : ℝ) := by
      have hsumCR : ((Finset.univ.filter (AllTauGood L_C P.τ P.t₀)).card : ℝ) +
          ((Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
            ¬ AllTauGood L_C P.τ P.t₀ sC).card : ℝ) =
          (Fintype.card (VotingSample L_C P.t₀) : ℝ) := by exact_mod_cast hsumC
      have hℓle : (ℓC : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ P.δ₁ / 8 := by
        have h1 : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
        have h2 := mul_le_mul_of_nonneg_right h1 hδTauPos.le
        have h3 : ((k : ℝ) + 1) * (P.δ₁ / (8 * ((k : ℝ) + 1))) = P.δ₁ / 8 := by field_simp
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_C P.t₀))]
    have hprod : (Bad4C.card : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
        ((Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
          ¬ AllTauGood L_C P.τ P.t₀ sC).card : ℝ) := by
      have hnat : Bad4C.card =
          ((Finset.univ : Finset (VotingSample L_R P.t₀)) ×ˢ
            (Finset.univ.filter fun sC : VotingSample L_C P.t₀ =>
              ¬ AllTauGood L_C P.τ P.t₀ sC)).card := by
        congr 1; ext ⟨sR, sC⟩
        exact ⟨fun h => Finset.mem_product.2
            ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩,
          fun h => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_product.1 h).2).2⟩⟩
      rw [hnat, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    rw [hprod, show (Fintype.card All : ℝ) =
        (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
          (Fintype.card (VotingSample L_C P.t₀) : ℝ) by simp [All, Fintype.card_prod]]
    calc _ ≤ (Fintype.card (VotingSample L_R P.t₀) : ℝ) *
            ((P.δ₁ / 8) * (Fintype.card (VotingSample L_C P.t₀) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnotC (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Combine all bad events.
  let BadAll : Finset All :=
    (Finset.univ.biUnion Bad1) ∪ ((Finset.univ.biUnion Bad2) ∪
      ((Finset.univ.biUnion Bad3) ∪ (Bad4R ∪ Bad4C)))
  have hCompl : (Finset.univ.filter fun pr : All =>
      ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr) ⊆ BadAll := by
    intro pr hpr
    have hnot := (Finset.mem_filter.1 hpr).2
    by_contra hnotIn
    apply hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hcl p q
      by_contra hne
      exact hnotIn (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hcl, p, q, hne⟩⟩))
    · intro i
      have hle : (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
          Submodule.span ℝ (Set.range fun p : Fin P.t₀ => u (pr.1 i p).1) ≤ L_R.subspace i := by
        refine sup_le ?_ (Submodule.span_le.2 fun _ ⟨p, hp⟩ =>
          hp ▸ L_R.mem_subspace i (pr.1 i p).1 (pr.1 i p).2)
        split_ifs with hi
        · exact L_R.subspace_mono (show (⟨i.val - 1, by omega⟩ : Fin ℓR) ≤ i by
            change i.val - 1 ≤ i.val; omega)
        · exact bot_le
      refine le_antisymm hle ?_
      by_contra hnotGe
      have hlt : (if hi : 0 < i.val then L_R.subspace ⟨i.val - 1, by omega⟩ else ⊥) ⊔
          Submodule.span ℝ (Set.range fun p : Fin P.t₀ => u (pr.1 i p).1) < L_R.subspace i :=
        lt_of_le_of_ne hle fun heq => hnotGe (le_of_eq heq.symm)
      exact hnotIn (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩)))
    · intro j
      have hle : (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
          Submodule.span ℝ (Set.range fun q : Fin P.t₀ => w (pr.2 j q).1) ≤ L_C.subspace j := by
        refine sup_le ?_ (Submodule.span_le.2 fun _ ⟨q, hq⟩ =>
          hq ▸ L_C.mem_subspace j (pr.2 j q).1 (pr.2 j q).2)
        split_ifs with hj
        · exact L_C.subspace_mono (show (⟨j.val - 1, by omega⟩ : Fin ℓC) ≤ j by
            change j.val - 1 ≤ j.val; omega)
        · exact bot_le
      refine le_antisymm hle ?_
      by_contra hnotGe
      have hlt : (if hj : 0 < j.val then L_C.subspace ⟨j.val - 1, by omega⟩ else ⊥) ⊔
          Submodule.span ℝ (Set.range fun q : Fin P.t₀ => w (pr.2 j q).1) < L_C.subspace j :=
        lt_of_le_of_ne hle fun heq => hnotGe (le_of_eq heq.symm)
      exact hnotIn (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩))))
    · by_contra h4R
      exact hnotIn (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4R⟩)))))
    · by_contra h4C
      exact hnotIn (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4C⟩)))))
  have hU1 : (((Finset.univ : Finset (Fin ℓR × Fin ℓC)).biUnion Bad1).card : ℝ) ≤
      (P.δ₁ / 4) * (Fintype.card All : ℝ) := by
    have h1 : (((Finset.univ : Finset (Fin ℓR × Fin ℓC)).biUnion Bad1).card : ℝ) ≤
        ∑ ij : Fin ℓR × Fin ℓC, ((Bad1 ij).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc _ ≤ ∑ _ij : Fin ℓR × Fin ℓC, (((P.t₀ : ℝ) ^ 2 * P.ε₁) * (Fintype.card All : ℝ)) :=
          h1.trans (Finset.sum_le_sum fun ij _ => hBad1 ij)
      _ = ((ℓR : ℝ) * (ℓC : ℝ) * (P.t₀ : ℝ) ^ 2 * P.ε₁) * (Fintype.card All : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (P.δ₁ / 4) * (Fintype.card All : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hℓRC : (ℓR : ℝ) * (ℓC : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
            have h1 : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
            have h2 : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
            nlinarith [Nat.cast_nonneg (α := ℝ) ℓR, Nat.cast_nonneg (α := ℝ) ℓC]
          have hmul := mul_le_mul_of_nonneg_right hℓRC
            (mul_nonneg (sq_nonneg (P.t₀ : ℝ)) hP.ε₁_pos.le)
          linarith [hP.param2]
  have hU2 : (((Finset.univ : Finset (Fin ℓR)).biUnion Bad2).card : ℝ) ≤
      (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
    have h1 : (((Finset.univ : Finset (Fin ℓR)).biUnion Bad2).card : ℝ) ≤
        ∑ i : Fin ℓR, ((Bad2 i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    calc _ ≤ ∑ _i : Fin ℓR, (((k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ)) :=
          h1.trans (Finset.sum_le_sum fun i _ => hBad2 i)
      _ = ((ℓR : ℝ) * (k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
          have hnn : 0 ≤ (k : ℝ) * (1 - P.δ₀) ^ P.gSpan :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hP.δ₀_le]) _)
          have hmul := mul_le_mul_of_nonneg_right h1 hnn
          linarith [hP.gSpan_bound]
  have hU3 : (((Finset.univ : Finset (Fin ℓC)).biUnion Bad3).card : ℝ) ≤
      (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
    have h1 : (((Finset.univ : Finset (Fin ℓC)).biUnion Bad3).card : ℝ) ≤
        ∑ j : Fin ℓC, ((Bad3 j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    calc _ ≤ ∑ _j : Fin ℓC, (((k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ)) :=
          h1.trans (Finset.sum_le_sum fun j _ => hBad3 j)
      _ = ((ℓC : ℝ) * (k : ℝ) * (1 - P.δ₀) ^ P.gSpan) * (Fintype.card All : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (P.δ₁ / 8) * (Fintype.card All : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
          have hnn : 0 ≤ (k : ℝ) * (1 - P.δ₀) ^ P.gSpan :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hP.δ₀_le]) _)
          have hmul := mul_le_mul_of_nonneg_right h1 hnn
          linarith [hP.gSpan_bound]
  have hBadTot : ((Finset.univ.filter fun pr : All =>
      ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr).card : ℝ) ≤
      P.δ₁ * (Fintype.card All : ℝ) := by
    have hcard : ((Finset.univ.filter fun pr : All =>
        ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr).card : ℝ) ≤
        (((Finset.univ : Finset (Fin ℓR × Fin ℓC)).biUnion Bad1).card : ℝ) +
        (((Finset.univ : Finset (Fin ℓR)).biUnion Bad2).card : ℝ) +
        (((Finset.univ : Finset (Fin ℓC)).biUnion Bad3).card : ℝ) +
        (Bad4R.card : ℝ) + (Bad4C.card : ℝ) := by
      have h1 : (Finset.univ.filter fun pr : All =>
          ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr).card ≤
          ((Finset.univ : Finset (Fin ℓR × Fin ℓC)).biUnion Bad1).card +
          ((Finset.univ : Finset (Fin ℓR)).biUnion Bad2).card +
          ((Finset.univ : Finset (Fin ℓC)).biUnion Bad3).card +
          Bad4R.card + Bad4C.card := by
        have ha := Finset.card_le_card hCompl
        dsimp only [BadAll] at ha
        have hb := Finset.card_union_le (Finset.univ.biUnion Bad1)
          ((Finset.univ.biUnion Bad2) ∪ ((Finset.univ.biUnion Bad3) ∪ (Bad4R ∪ Bad4C)))
        have hc := Finset.card_union_le (Finset.univ.biUnion Bad2)
          ((Finset.univ.biUnion Bad3) ∪ (Bad4R ∪ Bad4C))
        have hd := Finset.card_union_le (Finset.univ.biUnion Bad3) (Bad4R ∪ Bad4C)
        have he := Finset.card_union_le Bad4R Bad4C
        omega
      exact_mod_cast h1
    have hnn := mul_nonneg hP.δ₁_pos.le (Nat.cast_nonneg (α := ℝ) (Fintype.card All))
    linarith
  have hSumAll : (Finset.univ.filter
        (PerfectInitialSample (t₀ := P.t₀) A L_R L_C opt P.ε₁ P.τ)).card +
      (Finset.univ.filter fun pr : All =>
        ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr).card = Fintype.card All := by
    have hdisj : Disjoint
        (Finset.univ.filter (PerfectInitialSample (t₀ := P.t₀) A L_R L_C opt P.ε₁ P.τ))
        (Finset.univ.filter fun pr : All => ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr) := by
      rw [Finset.disjoint_left]; intro pr h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (Finset.univ.filter (PerfectInitialSample (t₀ := P.t₀) A L_R L_C opt P.ε₁ P.τ)) ∪
        (Finset.univ.filter fun pr : All => ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr) =
        Finset.univ := by
      ext pr; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hun, Finset.card_univ]
  have hSumAllR : ((Finset.univ.filter
        (PerfectInitialSample (t₀ := P.t₀) A L_R L_C opt P.ε₁ P.τ)).card : ℝ) +
      ((Finset.univ.filter fun pr : All =>
        ¬ PerfectInitialSample A L_R L_C opt P.ε₁ P.τ pr).card : ℝ) = (Fintype.card All : ℝ) := by
    exact_mod_cast hSumAll
  change (1 - P.δ₁) * (Fintype.card All : ℝ) ≤ _
  linarith


end Papers.arxiv_2311_00892
