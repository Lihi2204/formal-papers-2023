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
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCTunedConsts
public import Papers.arxiv_2305_17552.BanditGPCTunedRegret
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2305_17552.BanditGPCSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical Logarithmic-Memory Bandit GPC Bounds and Underactuated Witness

Canonical instantiation of Theorem 3 (`thm:34`) at the logarithmic memory length
`h = canonicalMemoryLength κ α T = ⌈α⁻¹ log(2 κ³ T)⌉ + 1` (`eq:state_bound`) under Assumption 3
cost magnitude and partial-gradient growth conditions (`proofs.tex:55--56`), producing the
dimension-free prefactor bounds `banditGpcConvexPrefactor * √(du d_min) T^{3/4}` and
`banditGpcSmoothPrefactor * (du d_min T)^{2/3}`, together with a joint non-vacuity witness on an
underactuated (`du = 2 < dx = 3`) strongly stable linear plant, from Ghai, Gupta, Xia, Singh, and
Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*, arXiv:2305.17552v1), verified
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.banditGpc_regret_convex_canonical`,
  `Papers.arxiv_2305_17552.banditGpc_regret_smooth_canonical`: canonical logarithmic-memory
  convex and `L`-smooth Bandit GPC regret bounds (`thm:34`, `eq:state_bound`).
- `Papers.arxiv_2305_17552.exists_banditGpc_underactuated_witness`: concrete `dx = 3, du = 2`
  (`d_min = du < dx`) joint non-vacuity witness with quadratic stage cost and `T = 64`.

## Source correspondence

- `algorithm.tex`: underactuated dimension improvement discussion
  (line 50).
- `proofs.tex`: Assumption 3 (lines 55--56), `\label{thm:34}`
  (lines 63--68), `\label{eq:state_bound}` (line 120).
-/

public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Canonical Logarithmic-Memory Bandit GPC Regret Bounds (`thm:34`, `eq:state_bound`) -/

section CanonicalBanditGPC

private lemma banditGpc_integral_eq_of_set_eq' {T dx du h : ℕ}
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

/-- **Theorem 3 (`thm:34`, part 1 — canonical logarithmic memory)**: tuned convex Bandit GPC regret
bound at `h = canonicalMemoryLength κ α T` under Assumption 3 cost magnitude and partial-gradient
bounds, with dimension-free prefactor `banditGpcConvexPrefactor` multiplying
`√(du * d_min) * T^(3/4)`. -/
theorem banditGpc_regret_convex_canonical {T dx du : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hhT : canonicalMemoryLength κ α T - 1 ≤ T)
    (hXD : stateEnvelope κ α W (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤
      D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (M₀ : EuclideanSpace ℝ (Fin (canonicalMemoryLength κ α T) × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv (canonicalMemoryLength κ α T) du dx ''
      Optimization.dacComparatorSet (canonicalMemoryLength κ α T) dx du κ α) :
    let h := canonicalMemoryLength κ α T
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
      banditGpcConvexPrefactor h κ α W 1 C G D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro h η δ hK K
  have hh : 1 ≤ h := one_le_canonicalMemoryLength κ α T
  have hexp : 2 * κ ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α) :=
    two_mul_kappa_cubed_mul_T_le_exp_canonicalMemoryLength hκ_one hα_pos hT
  have hD1 : 1 ≤ D_xu :=
    (le_max_right _ 1).trans ((stateEnvelope_def κ α W δ 1).symm ▸ hXD)
  have hD_nn : 0 ≤ D_xu := zero_le_one.trans hD1
  have hD_sq : 1 ≤ D_xu ^ 2 := one_le_pow₀ hD1
  have hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2 :=
    fun s x v hx hv ↦ (hc_val D_xu hD_nn s x v hx hv).trans_eq (by rw [max_eq_left hD_sq])
  have hlip := fun s ↦ lipschitz_on_ball_of_gradient_bound (hc_cd s) hD1 (hc_grad D_xu hD_nn s)
  have hEq_set : dacComparatorSetScaled h dx du κ α 1 = Optimization.dacComparatorSet h dx du κ α :=
    dacComparatorSetScaled_one_eq h dx du κ α
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α 1 := by
    rwa [hEq_set]
  have hs := banditGpc_regret_convex_scaled_prefactor hT hh hhT plant c hc_conv hc_cd w hA
    hα_pos hα_le hκ_one hB hw zero_le_one hC hG hXD hc_bound (fun s ↦ (hlip s).1)
    (fun s ↦ (hlip s).2) hexp M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le zero_le_one
  have heq_int := banditGpc_integral_eq_of_set_eq' (T := T) plant c w
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀ η δ
  dsimp only at hs
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def] at hs
  rw [← heq_int, ← hEq_set]
  exact hs

/-- **Theorem 3 (`thm:34`, part 2 — canonical logarithmic memory)**: tuned `L`-smooth Bandit GPC
regret bound at `h = canonicalMemoryLength κ α T` under Assumption 3 and `L`-smoothness, with
dimension-free prefactor `banditGpcSmoothPrefactor` multiplying `(du * d_min * T)^(2/3)`. -/
theorem banditGpc_regret_smooth_canonical {T dx du : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hhT : canonicalMemoryLength κ α T - 1 ≤ T)
    (hXD : stateEnvelope κ α W (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
      (T : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (M₀ : EuclideanSpace ℝ (Fin (canonicalMemoryLength κ α T) × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv (canonicalMemoryLength κ α T) du dx ''
      Optimization.dacComparatorSet (canonicalMemoryLength κ α T) dx du κ α) :
    let h := canonicalMemoryLength κ α T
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
      banditGpcSmoothPrefactor h κ α W 1 C G L D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  intro h η δ hK K
  have hh : 1 ≤ h := one_le_canonicalMemoryLength κ α T
  have hexp : 2 * κ ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α) :=
    two_mul_kappa_cubed_mul_T_le_exp_canonicalMemoryLength hκ_one hα_pos hT
  have hD1 : 1 ≤ D_xu :=
    (le_max_right _ 1).trans ((stateEnvelope_def κ α W δ 1).symm ▸ hXD)
  have hD_nn : 0 ≤ D_xu := zero_le_one.trans hD1
  have hD_sq : 1 ≤ D_xu ^ 2 := one_le_pow₀ hD1
  have hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2 :=
    fun s x v hx hv ↦ (hc_val D_xu hD_nn s x v hx hv).trans_eq (by rw [max_eq_left hD_sq])
  have hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ contDiff_one_of_l2_grad_lipschitz (hc_diff s) (hc_lip s)
  have hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖ :=
    fun s ↦ (lipschitz_on_ball_of_gradient_bound (hc_cd s) hD1 (hc_grad D_xu hD_nn s)).1
  have hEq_set : dacComparatorSetScaled h dx du κ α 1 = Optimization.dacComparatorSet h dx du κ α :=
    dacComparatorSetScaled_one_eq h dx du κ α
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α 1 := by
    rwa [hEq_set]
  have hs := banditGpc_regret_smooth_scaled_prefactor hT hh hhT plant c hc_conv w hA
    hα_pos hα_le hκ_one hB hw zero_le_one hC hG hXD hc_bound hcx hc_diff hc_lip hexp M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le zero_le_one
  have heq_int := banditGpc_integral_eq_of_set_eq' (T := T) plant c w
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀ η δ
  dsimp only at hs
  rw [banditGpcExpectedCost_def, dacComparatorInfCost_def] at hs
  rw [← heq_int, ← hEq_set]
  exact hs

end CanonicalBanditGPC

/-! ### 2. Underactuated (`du = 2 < dx = 3`) Joint Non-Vacuity Witness -/

section UnderactuatedWitness

private lemma l2_opNorm_one_le_fin (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro _; simp

private lemma l2_opNorm_smul_one_le_fin (n : ℕ) (a : ℝ) :
    ‖a • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |a| := by
  calc ‖a • (1 : Matrix (Fin n) (Fin n) ℝ)‖
      = |a| * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_one_le_fin n) (abs_nonneg a)
    _ = |a| := mul_one _

private lemma norm_quad_stage_cost_le {dx du : ℕ} (D : ℝ)
    {x : EuclideanSpace ℝ (Fin dx)} {v : EuclideanSpace ℝ (Fin du)}
    (hx : ‖x‖ ≤ D) (hv : ‖v‖ ≤ D) :
    |‖x‖ ^ 2 + ‖v‖ ^ 2| ≤ 2 * max (D ^ 2) 1 := by
  rw [abs_of_nonneg (by positivity)]
  calc ‖x‖ ^ 2 + ‖v‖ ^ 2
      ≤ D ^ 2 + D ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
          (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    _ = 2 * D ^ 2 := by ring
    _ ≤ 2 * max (D ^ 2) 1 := mul_le_mul_of_nonneg_left (le_max_left _ 1) (by norm_num)

private lemma convexOn_norm_sq_euc {n : ℕ} :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hexpand : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    nlinarith
  exact hsq.trans hexpand

private lemma convexOn_quad_stage_cost (dx du : ℕ) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
  ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
    have h1 := convexOn_norm_sq_euc.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    have h2 := convexOn_norm_sq_euc.2 (mem_univ p.2) (mem_univ q.2) ha hb hab
    exact (add_le_add h1 h2).trans_eq (by simp only [smul_eq_mul]; ring)⟩

private lemma contDiff_quad_stage_cost (dx du : ℕ) :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

private lemma norm_gradient_quad_stage_cost_le {dx du : ℕ} (D : ℝ)
    {x : EuclideanSpace ℝ (Fin dx)} {v : EuclideanSpace ℝ (Fin du)}
    (hx : ‖x‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖gradient (fun y ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2) x‖ ≤ 2 * max D 1 ∧
      ‖gradient (fun u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2) v‖ ≤ 2 * max D 1 := by
  have hgx : HasGradientAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2)
      ((2 : ℝ) • x) x := by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dx) ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2)
        (2 • (innerSL ℝ x)) x :=
      ((hasFDerivAt_id x).norm_sq).add_const (‖v‖ ^ 2)
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dx))).symm
        (2 • (innerSL ℝ x)) = (2 : ℝ) • x :=
      ext_inner_right ℝ fun w ↦ by
        rw [InnerProductSpace.toDual_symm_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat, inner_smul_left, starRingEnd_apply, star_trivial]
    simpa only [hdual] using hf.hasGradientAt
  have hgu : HasGradientAt (fun u : EuclideanSpace ℝ (Fin du) ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2)
      ((2 : ℝ) • v) v := by
    have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin du) ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2)
        (2 • (innerSL ℝ v)) v :=
      ((hasFDerivAt_id v).norm_sq).const_add (‖x‖ ^ 2)
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin du))).symm
        (2 • (innerSL ℝ v)) = (2 : ℝ) • v :=
      ext_inner_right ℝ fun w ↦ by
        rw [InnerProductSpace.toDual_symm_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat, inner_smul_left, starRingEnd_apply, star_trivial]
    simpa only [hdual] using hf.hasGradientAt
  rw [hgx.gradient, hgu.gradient, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact ⟨mul_le_mul_of_nonneg_left (hx.trans (le_max_left D 1)) (by norm_num),
    mul_le_mul_of_nonneg_left (hv.trans (le_max_left D 1)) (by norm_num)⟩

private lemma l2_grad_lip_quad_stage_cost (dx du : ℕ)
    (p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)) :
    |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) q) d| ≤
      2 * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by
  let f : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) → ℝ :=
    fun z ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  have hf_at : ∀ z, HasFDerivAt f
      (2 • (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ _ _) +
        2 • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    fun z ↦ (hasFDerivAt_fst.norm_sq).add (hasFDerivAt_snd.norm_sq)
  rw [(hf_at p).fderiv, (hf_at q).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hdiff_eq :
      (2 * ⟪p.1, d.1⟫_ℝ + 2 * ⟪p.2, d.2⟫_ℝ) - (2 * ⟪q.1, d.1⟫_ℝ + 2 * ⟪q.2, d.2⟫_ℝ) =
        2 * (⟪p.1 - q.1, d.1⟫_ℝ + ⟪p.2 - q.2, d.2⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htri : |⟪p.1 - q.1, d.1⟫_ℝ + ⟪p.2 - q.2, d.2⟫_ℝ| ≤
      ‖p.1 - q.1‖ * ‖d.1‖ + ‖p.2 - q.2‖ * ‖d.2‖ :=
    (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hcs : (‖p.1 - q.1‖ * ‖d.1‖ + ‖p.2 - q.2‖ * ‖d.2‖) ^ 2 ≤
      (√(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖p.1 - q.1‖ * ‖d.2‖ - ‖p.2 - q.2‖ * ‖d.1‖)]
  have hcs' := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_sq (by positivity)] at hcs'
  linarith

/-- **Underactuated (`du = 2 < dx = 3`) joint non-vacuity witness**: constructs a strongly stable
3-state, 2-input linear plant (`d_min = du = 2 < dx`), bounded disturbances `W = 1`, convex
`2`-smooth quadratic stage cost `‖x‖^2 + ‖u‖^2`, horizon `T = 64` (so `δ ≤ 1` and
`canonicalMemoryLength - 1 ≤ T`), and dimension-free envelope `D_xu = stateEnvelope 1 (1/2) 1 1 1`,
verifying that all hypotheses of both `banditGpc_regret_convex_canonical` and
`banditGpc_regret_smooth_canonical` hold simultaneously. -/
theorem exists_banditGpc_underactuated_witness :
    ∃ (plant : Optimization.LinearPlant 3 2)
      (c : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : ℤ → EuclideanSpace ℝ (Fin 3))
      (M₀ : EuclideanSpace ℝ (Fin (canonicalMemoryLength 1 (1 / 2) 64) × Fin 2 × Fin 3)),
      Optimization.IsStronglyStable plant.A 1 (1 / 2) ∧
      ‖plant.B‖ ≤ 1 ∧
      (∀ s : ℤ, ‖w s‖ ≤ 1) ∧
      canonicalMemoryLength 1 (1 / 2) 64 - 1 ≤ 64 ∧
      stateEnvelope 1 (1 / 2) 1 (√((2 : ℝ) * ((min 3 2 : ℕ) : ℝ)) * (64 : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤
        stateEnvelope 1 (1 / 2) 1 1 1 ∧
      stateEnvelope 1 (1 / 2) 1 (((2 : ℝ) * ((min 3 2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
        (64 : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ stateEnvelope 1 (1 / 2) 1 1 1 ∧
      (∀ s, ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ s, ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ 2 * max (D ^ 2) 1) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
        ‖gradient (fun y ↦ c s y v) x‖ ≤ 2 * max D 1 ∧
          ‖gradient (fun u ↦ c s x u) v‖ ≤ 2 * max D 1) ∧
      (∀ s, Differentiable ℝ
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ s, ∀ p q d : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2),
        |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
          2 * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) ∧
      M₀ ∈ frobEquiv (canonicalMemoryLength 1 (1 / 2) 64) 2 3 ''
        Optimization.dacComparatorSet (canonicalMemoryLength 1 (1 / 2) 64) 3 2 1 (1 / 2) := by
  let B₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let plant : Optimization.LinearPlant 3 2 := ⟨(1 / 2 : ℝ) • 1, B₀⟩
  let c : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
  let w : ℤ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let h := canonicalMemoryLength 1 (1 / 2) 64
  have hA : Optimization.IsStronglyStable plant.A 1 (1 / 2) := by
    refine ⟨1, plant.A, isUnit_one, by simp, l2_opNorm_one_le_fin 3, ?_, ?_⟩
    · simp only [inv_one]; exact l2_opNorm_one_le_fin 3
    · exact (l2_opNorm_smul_one_le_fin 3 (1 / 2)).trans (by norm_num)
  have hB : ‖plant.B‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖Optimization.matMulVecEuc B₀ x‖ ≤ 1 * ‖x‖
    have hsq : ‖Optimization.matMulVecEuc B₀ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hx_norm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hBx : ‖Optimization.matMulVecEuc B₀ x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [B₀, Optimization.matMulVecEuc_apply, Fin.sum_univ_two]
      rw [hBx, hx_norm]
    have hle := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hle; linarith
  have hw : ∀ s : ℤ, ‖w s‖ ≤ 1 := fun s ↦ by simp [w]
  have hhT : h - 1 ≤ 64 := by
    rw [show h = canonicalMemoryLength 1 (1 / 2) 64 from rfl, canonicalMemoryLength_def,
      Nat.add_sub_cancel]
    refine Nat.ceil_le.mpr ?_
    have hexp5 : (128 : ℝ) < Real.exp 5 := by
      have he := Real.exp_one_gt_d9
      have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5
      linarith [show (128 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
    have hlog5 : Real.log (2 * (1 : ℝ) ^ 3 * (64 : ℝ)) < 5 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    have hlog128 : Real.log 128 < 5 := by norm_num at hlog5; exact hlog5
    norm_num
    linarith
  have hδ1 : √((2 : ℝ) * ((min 3 2 : ℕ) : ℝ)) * (64 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have h64 : (16 : ℝ) ≤ (64 : ℝ) := by norm_num
    have hrpow := Real.rpow_le_rpow_of_nonpos (by norm_num) h64 (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
    have h16 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16] at hrpow
    have hmin : ((min 3 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hδ2 : ((2 : ℝ) * ((min 3 2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (64 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
    have hmin : ((min 3 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin, show (2 : ℝ) * 2 = (4 : ℝ) by norm_num, h64, ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) * -(1 / 6 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have h4 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (4 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (4 : ℝ) ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hXD1 := stateEnvelope_mono_delta (κ := 1) (α := 1 / 2) (W := 1) (R := 1)
    zero_le_one (by norm_num) hδ1
  have hXD2 := stateEnvelope_mono_delta (κ := 1) (α := 1 / 2) (W := 1) (R := 1)
    zero_le_one (by norm_num) hδ2
  have hM₀ : (0 : EuclideanSpace ℝ (Fin h × Fin 2 × Fin 3)) ∈
      frobEquiv h 2 3 '' Optimization.dacComparatorSet h 3 2 1 (1 / 2) :=
    ⟨0, Optimization.zero_mem_dacComparatorSet zero_le_one (by norm_num), map_zero _⟩
  exact ⟨plant, c, w, 0, hA, hB, hw, hhT, hXD1, hXD2,
    fun _ ↦ convexOn_quad_stage_cost 3 2, fun _ ↦ contDiff_quad_stage_cost 3 2,
    fun D _ _ _ _ hx hv ↦ norm_quad_stage_cost_le D hx hv,
    fun D _ _ _ _ hx hv ↦ norm_gradient_quad_stage_cost_le D hx hv,
    fun _ ↦ (contDiff_quad_stage_cost 3 2).differentiable one_ne_zero,
    fun _ p q d ↦ l2_grad_lip_quad_stage_cost 3 2 p q d, hM₀⟩

end UnderactuatedWitness

end Papers.arxiv_2305_17552
