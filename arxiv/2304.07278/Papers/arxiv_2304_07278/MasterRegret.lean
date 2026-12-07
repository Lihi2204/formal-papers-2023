module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.FiniteHorizonMDP
public import Papers.arxiv_2304_07278.EmpiricalOccupancy

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unified Deterministic Master Regret Analysis

Unifies deterministic Stage 2 offline regret analyses for reward-agnostic (`κ = 1`, `cV1 = 2`,
`cV2 = 5`, `10 ≤ cb`) and reward-free (`κ = |S|`, `cV1 = 8`, `cV2 = 10`, `64 ≤ cb`) exploration
under standard Lean axioms (`analysis.tex` ll. 219–439, `analysis_free.tex` ll. 31–55).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2304_07278

/-! ### 1. Canonical regret decomposition sums -/

section RegretSums

variable {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]

/-- Active-pair penalty sum `α₁(j) = ∑_{h ≥ j} ∑_{(s, a) ∈ ℐ_h} d̂_h^{π⋆}(s, a) b_h(s, a)`. -/
def alpha1Sum (dHatStar b meanDHat : Fin H → S → A → ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
    ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 * b h p.1 p.2

/-- Definitional unfolding of `alpha1Sum`. -/
theorem alpha1Sum_def (dHatStar b meanDHat : Fin H → S → A → ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) :
    alpha1Sum dHatStar b meanDHat N ξ j =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 * b h p.1 p.2 := by rfl

/-- Inactive-pair penalty sum `α₂(j) = ∑_{h ≥ j} ∑_{(s, a) ∉ ℐ_h} d̂_h^{π⋆}(s, a) b_h(s, a)`. -/
def alpha2Sum (dHatStar b meanDHat : Fin H → S → A → ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
    ∑ p ∈ Finset.univ.filter (fun p : S × A ↦ meanDHat h p.1 p.2 < 4 * ξ / (N : ℝ)),
      dHatStar h p.1 p.2 * b h p.1 p.2

/-- Definitional unfolding of `alpha2Sum`. -/
theorem alpha2Sum_def (dHatStar b meanDHat : Fin H → S → A → ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) :
    alpha2Sum dHatStar b meanDHat N ξ j =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ Finset.univ.filter (fun p : S × A ↦ meanDHat h p.1 p.2 < 4 * ξ / (N : ℝ)),
          dHatStar h p.1 p.2 * b h p.1 p.2 := by rfl

/-- Active-pair weighted square-root regret term `β(j)` from `eq:proof-2`. -/
def betaSum (P : Fin H → S → A → PMF S) (Vhat : Fin (H + 1) → S → ℝ)
    (dHatStar meanDHat : Fin H → S → A → ℝ) (κ L_KH : ℝ) (K N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
    ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
      √((weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ * L_KH + (H : ℝ)) /
        (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2))

/-- Definitional unfolding of `betaSum`. -/
theorem betaSum_def (P : Fin H → S → A → PMF S) (Vhat : Fin (H + 1) → S → ℝ)
    (dHatStar meanDHat : Fin H → S → A → ℝ) (κ L_KH : ℝ) (K N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) :
    betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ j =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
          √((weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ * L_KH +
              (H : ℝ)) / (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2)) := by rfl

/-- Variance factor `β₁(j)^2` in the Cauchy–Schwarz bound `eq:proof-4`. -/
def beta1SqSum (P : Fin H → S → A → PMF S) (Vhat : Fin (H + 1) → S → ℝ)
    (dHatStar meanDHat : Fin H → S → A → ℝ) (κ L_KH : ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
    ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
      (weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ * L_KH + (H : ℝ))

/-- Definitional unfolding of `beta1SqSum`. -/
theorem beta1SqSum_def (P : Fin H → S → A → PMF S) (Vhat : Fin (H + 1) → S → ℝ)
    (dHatStar meanDHat : Fin H → S → A → ℝ) (κ L_KH : ℝ) (N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) :
    beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ j =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
          (weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ * L_KH +
            (H : ℝ)) := by rfl

/-- Exploration-ratio factor `β₂(j)^2` in the Cauchy–Schwarz bound `eq:proof-4`. -/
def beta2SqSum (dHatStar meanDHat : Fin H → S → A → ℝ) (K N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
    ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
      dHatStar h p.1 p.2 / (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2)

/-- Definitional unfolding of `beta2SqSum`. -/
theorem beta2SqSum_def (dHatStar meanDHat : Fin H → S → A → ℝ) (K N : ℕ) (ξ : ℝ)
    (j : Fin (H + 1)) :
    beta2SqSum dHatStar meanDHat K N ξ j =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
          dHatStar h p.1 p.2 / (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2) := by rfl

/-- Optimal Bellman total variance `β_{1,1} = ∑_h ∑_{s, a} d_h^{π⋆}(s, a) Var_P(V_{h+1}^⋆)`. -/
def beta11Sum [Nonempty A] (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (ρ : PMF S) : ℝ :=
  ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
    weightVariance (fun s' ↦ (P h s a s').toReal) (optV P r h.succ)

/-- Definitional unfolding of `beta11Sum`. -/
theorem beta11Sum_def [Nonempty A] (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (ρ : PMF S) :
    beta11Sum P r ρ = ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
      weightVariance (fun s' ↦ (P h s a s').toReal) (optV P r h.succ) := by rfl

/-- Residual value-error variance `β_{1,2} = ∑_h ∑_{s, a} d_h^{π⋆}(s, a) Var_P(V^⋆ - V̂)`. -/
def beta12Sum [Nonempty A] (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (ρ : PMF S)
    (Vhat : Fin (H + 1) → S → ℝ) : ℝ :=
  ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
    weightVariance (fun s' ↦ (P h s a s').toReal) (fun s' ↦ optV P r h.succ s' - Vhat h.succ s')

/-- Definitional unfolding of `beta12Sum`. -/
theorem beta12Sum_def [Nonempty A] (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (ρ : PMF S) (Vhat : Fin (H + 1) → S → ℝ) :
    beta12Sum P r ρ Vhat = ∑ h : Fin H, ∑ s : S, ∑ a : A,
      detOcc P ρ (optDetPolicy P r) h s a *
        weightVariance (fun s' ↦ (P h s a s').toReal)
          (fun s' ↦ optV P r h.succ s' - Vhat h.succ s') := by rfl

private lemma beta1SqSum_nonneg (P : Fin H → S → A → PMF S) (V : Fin (H + 1) → S → ℝ)
    (dHatStar meanDHat : Fin H → S → A → ℝ) {κ L_KH : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L_KH)
    (hd : ∀ h s a, 0 ≤ dHatStar h s a) (N : ℕ) (ξ : ℝ) (j : Fin (H + 1)) :
    0 ≤ beta1SqSum P V dHatStar meanDHat κ L_KH N ξ j := by
  rw [beta1SqSum_def]
  exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hd h p.1 p.2)
    (add_nonneg (mul_nonneg (mul_nonneg (weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _)
      hκ) hL) (Nat.cast_nonneg H))

private lemma beta2SqSum_nonneg (dHatStar meanDHat : Fin H → S → A → ℝ) (hH : 1 ≤ H)
    (hd : ∀ h s a, 0 ≤ dHatStar h s a) (hm : ∀ h s a, 0 ≤ meanDHat h s a)
    (K N : ℕ) (ξ : ℝ) (j : Fin (H + 1)) :
    0 ≤ beta2SqSum dHatStar meanDHat K N ξ j := by
  rw [beta2SqSum_def]
  exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun p _ ↦ div_nonneg (hd h p.1 p.2)
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr (Nat.cast_pos.mpr hH))
      (mul_nonneg (Nat.cast_nonneg K) (hm h p.1 p.2))).le

end RegretSums

/-! ### 2. Elementary analytic and summation helpers -/

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

private lemma min_add_le_min_add {a b c : ℝ} (hb : 0 ≤ b) : min (a + b) c ≤ min a c + b := by
  rcases le_total a c with h | h <;>
    [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    linarith [min_le_left (a + b) c, min_le_right (a + b) c]

private lemma sum_filter_subset_le_univ {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    {Q : Fin H → Prop} [DecidablePred Q] {T : Fin H → Finset (S × A)} {f : Fin H → S → A → ℝ}
    (hf : ∀ h s a, 0 ≤ f h s a) :
    ∑ h ∈ Finset.univ.filter Q, ∑ p ∈ T h, f h p.1 p.2 ≤
      ∑ h : Fin H, ∑ s : S, ∑ a : A, f h s a := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ ↦
    Finset.sum_nonneg fun p _ ↦ hf h p.1 p.2).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  rw [← Fintype.sum_prod_type (fun p : S × A ↦ f h p.1 p.2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hf h p.1 p.2

private lemma one_le_xi_of_params {H SCard ACard : ℕ} {δ c_xi ξ : ℝ}
    (hHSA : 2 ≤ H * SCard * ACard) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_xi : 16 ≤ c_xi)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 *
      Real.log ((H * SCard * ACard : ℝ) / δ)) :
    0 < Real.log ((H * SCard * ACard : ℝ) / δ) ∧ 1 ≤ ξ := by
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hL0 : (0.69 : ℝ) < Real.log ((H * SCard * ACard : ℝ) / δ) :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
  have hm : (2 : ℝ) ≤ (H : ℝ) * SCard * ACard := by simpa [Nat.cast_mul] using hHSA_r
  have hcube : (8 : ℝ) ≤ (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hm 3,
      show ((H : ℝ) * SCard * ACard) ^ 3 = (H : ℝ) ^ 3 * SCard ^ 3 * ACard ^ 3 by ring]
  exact ⟨by linarith, by rw [hξ]; nlinarith [mul_le_mul hc_xi hcube (by norm_num) (by linarith)]⟩

private lemma log_KH_pos {K H : ℕ} {δ : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 0 < Real.log ((K * H : ℝ) / δ) := by
  have : (1 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  exact Real.log_pos ((one_lt_div hδ0).mpr (by linarith))

private lemma inv_KH_le_xi_div_N {K H N : ℕ} {ξ : ℝ} (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    (hxi1 : 1 ≤ ξ) : 1 / ((K : ℝ) * (H : ℝ)) ≤ ξ / (N : ℝ) :=
  (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (by exact_mod_cast hNKH)).trans
    (div_le_div_of_nonneg_right hxi1 (Nat.cast_nonneg N))

private lemma sqrt_two_H3_SA_div_K_le {H K N SCard ACard : ℕ} {δ ξ κ : ℝ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hNKH : N ≤ K * H) (hHSA : 2 ≤ H * SCard * ACard)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hxi1 : 1 ≤ ξ) (hκ : 1 ≤ κ) :
    √(2 * (H : ℝ) ^ 3 * SCard * ACard / K) ≤
      2 * √((H : ℝ) ^ 3 * κ * SCard * ACard * Real.log ((K * H : ℝ) / δ) / K) +
        2 * (H : ℝ) ^ 2 * SCard * ACard * ξ / N := by
  have hS1 : (1 : ℝ) ≤ SCard :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hHSA)
  have hA1 : (1 : ℝ) ≤ ACard :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hHSA)
  by_cases hKH2 : 2 ≤ K * H
  · have hKH_r : (2 : ℝ) ≤ (K * H : ℝ) := by exact_mod_cast hKH2
    have hL : (0.69 : ℝ) < Real.log ((K * H : ℝ) / δ) :=
      (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
        (Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith))
    have hrad : 2 * (H : ℝ) ^ 3 * SCard * ACard / K ≤
        2 ^ 2 * ((H : ℝ) ^ 3 * κ * SCard * ACard * Real.log ((K * H : ℝ) / δ) / K) := by
      rw [show 2 ^ 2 * ((H : ℝ) ^ 3 * κ * SCard * ACard * Real.log ((K * H : ℝ) / δ) / K) =
        (2 * κ * Real.log ((K * H : ℝ) / δ)) * (2 * (H : ℝ) ^ 3 * SCard * ACard / K) by ring]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith)
    refine ((Real.sqrt_le_sqrt hrad).trans_eq ?_).trans (le_add_of_nonneg_right (by positivity))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  · have hK1 : K = 1 := by nlinarith
    have hH1 : H = 1 := by nlinarith
    have hN1 : N = 1 := by nlinarith
    have hSA1 : (1 : ℝ) ≤ (SCard : ℝ) * ACard := by nlinarith
    have hsq : √(2 * (SCard : ℝ) * ACard) ≤ 2 * (SCard : ℝ) * ACard :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ((SCard : ℝ) * ACard)]⟩
    rw [hK1, hH1, hN1]; simp only [Nat.cast_one, one_pow, mul_one, div_one]
    exact le_add_of_nonneg_of_le (by positivity) (hsq.trans (by nlinarith))

/-! ### 3. Core deterministic decomposition, variance bounds, and Stage 2–3 lemmas -/

section MasterAnalysis

variable {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
variable {P : Fin H → S → A → PMF S} {ρ : PMF S} {r : Fin H → S → A → ℝ}
variable {Phat : Fin H → S → A → S → ℝ} {Nhat : Fin H → S → A → ℕ}
variable {meanDHat dHatStar e : Fin H → S → A → ℝ}
variable {δ c_xi ξ L_KH κ cV1 cV2 cb αVar αLin E_bound : ℝ}

/-- **Step 3 (`eq:beta2-UB-123`)**: Exploration-ratio bound `β₂(j)^2 ≤ 2 H |S| |A| / K`. -/
theorem beta2_le (hH : 1 ≤ H) (hK : 1 ≤ K) (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
    (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hnear : (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
    (j : Fin (H + 1)) :
    beta2SqSum dHatStar meanDHat K N ξ j ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKH_pos : (0 : ℝ) < (K : ℝ) * H := mul_pos hK_pos hH_pos
  have hKH_nn : (0 : ℝ) ≤ 1 / ((K : ℝ) * H) := one_div_nonneg.mpr hKH_pos.le
  have hterm (h : Fin H) (s : S) (a : A) :
      dHatStar h s a / (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a) ≤ (1 / (K : ℝ)) *
        ((1 / ((K : ℝ) * H) + dHatStar h s a) / (1 / ((K : ℝ) * H) + meanDHat h s a)) := by
    have hden : 0 < 1 / ((K : ℝ) * H) + meanDHat h s a :=
      add_pos_of_pos_of_nonneg (one_div_pos.mpr hKH_pos) (hmean_nn h s a)
    rw [show dHatStar h s a / (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a) =
        (1 / (K : ℝ)) * (dHatStar h s a / (1 / ((K : ℝ) * H) + meanDHat h s a))
      by field_simp [hH_pos.ne', hK_pos.ne']]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hKH_nn) hden.le)
      (one_div_nonneg.mpr hK_pos.le)
  rw [beta2SqSum_def]
  refine (sum_filter_subset_le_univ fun h s a ↦ div_nonneg (hdHat_nn h s a)
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hH_pos)
      (mul_nonneg hK_pos.le (hmean_nn h s a))).le).trans ?_
  have hsum : (∑ h : Fin H, ∑ s : S, ∑ a : A,
        dHatStar h s a / (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a)) ≤
      ∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / (K : ℝ)) *
        ((1 / ((K : ℝ) * H) + dHatStar h s a) / (1 / ((K : ℝ) * H) + meanDHat h s a)) :=
    Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦
      Finset.sum_le_sum fun a _ ↦ hterm h s a
  simp_rw [← Finset.mul_sum] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left hnear (by positivity)).trans_eq (by ring))

/-- **Step 3 (`eq:proof-4`)**: Cauchy–Schwarz bound `β(j) ≤ β₁(j) * β₂(j)`. -/
theorem betaSum_le_sqrt_mul_sqrt {Vhat : Fin (H + 1) → S → ℝ} (hH : 1 ≤ H) (hκ : 0 ≤ κ)
    (hL_KH : 0 ≤ L_KH) (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
    (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a) (j : Fin (H + 1)) :
    betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ j ≤
      √(beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ j) *
        √(beta2SqSum dHatStar meanDHat K N ξ j) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set Hset := Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val)
  let v (x : Σ _ : Fin H, S × A) :=
    weightVariance (fun s' ↦ (P x.1 x.2.1 x.2.2 s').toReal) (Vhat x.1.succ) * κ * L_KH + H
  let den (x : Σ _ : Fin H, S × A) := 1 / (H : ℝ) + (K : ℝ) * meanDHat x.1 x.2.1 x.2.2
  have hv_nn (x) : 0 ≤ v x := add_nonneg (mul_nonneg (mul_nonneg
    (weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _) hκ) hL_KH) (Nat.cast_nonneg H)
  have hden_pos (x) : 0 < den x :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr hH_pos) (mul_nonneg (Nat.cast_nonneg K) (hmean_nn ..))
  let f (x : Σ _ : Fin H, S × A) := √(dHatStar x.1 x.2.1 x.2.2 * v x)
  let g (x : Σ _ : Fin H, S × A) := √(dHatStar x.1 x.2.1 x.2.2 / den x)
  have hfg (x) : f x * g x = dHatStar x.1 x.2.1 x.2.2 * √(v x / den x) := by
    have hd := hdHat_nn x.1 x.2.1 x.2.2; have := hv_nn x; have := hden_pos x
    dsimp [f, g]
    rw [← Real.sqrt_mul (by positivity), show dHatStar x.1 x.2.1 x.2.2 * v x *
        (dHatStar x.1 x.2.1 x.2.2 / den x) = (dHatStar x.1 x.2.1 x.2.2) ^ 2 * (v x / den x)
      by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  have hf2 (x) : f x ^ 2 = dHatStar x.1 x.2.1 x.2.2 * v x :=
    Real.sq_sqrt (mul_nonneg (hdHat_nn ..) (hv_nn x))
  have hg2 (x) : g x ^ 2 = dHatStar x.1 x.2.1 x.2.2 / den x :=
    Real.sq_sqrt (div_nonneg (hdHat_nn ..) (hden_pos x).le)
  have hsq : (betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ j) ^ 2 ≤
      beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ j *
        beta2SqSum dHatStar meanDHat K N ξ j := by
    rw [betaSum_def, beta1SqSum_def, beta2SqSum_def,
      Finset.sum_sigma' Hset (fun h ↦ activeExplorePairs N ξ (meanDHat h)),
      Finset.sum_sigma' Hset (fun h ↦ activeExplorePairs N ξ (meanDHat h)),
      Finset.sum_sigma' Hset (fun h ↦ activeExplorePairs N ξ (meanDHat h))]
    simpa only [hfg, hf2, hg2] using Finset.sum_mul_sq_le_sq_mul_sq
      (Hset.sigma fun h ↦ activeExplorePairs N ξ (meanDHat h)) f g
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_mul (beta1SqSum_nonneg P Vhat dHatStar meanDHat hκ hL_KH hdHat_nn N ξ j) _)

section NonemptyAction

variable [Nonempty A]

/-- **Step 2 (`eq:proof-1`)**: Value-gap telescoping bound against active and inactive empirical
occupancy penalty sums `α₁(j)` and `α₂(j)` plus occupancy estimation errors. -/
theorem alpha1_alpha2_decomp (hH : 1 ≤ H) (hN : 1 ≤ N) (hLin : 0 ≤ αLin) (hxi : 0 ≤ ξ)
    (hocc_le : ∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
      2 * dHatStar h s a + 2 * e h s a + ξ / (4 * (N : ℝ)))
    (he_nn : ∀ h s a, 0 ≤ e h s a) (he_sum : ∀ h, ∑ s : S, ∑ a : A, e h s a ≤ E_bound)
    (hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
        weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ) -
        offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s))
    (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤
        2 * ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
          ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
            offlinePenalty Phat Nhat r αVar αLin h s a ∧
      2 * ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
          ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
            offlinePenalty Phat Nhat r αVar αLin h s a ≤
        4 * alpha1Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j +
          4 * alpha2Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j +
          4 * (H : ℝ) ^ 2 * E_bound +
          (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ)) := by
  refine ⟨sum_stateOcc_optV_sub_offlineValue_le_sum_penalty ρ hbell j, ?_⟩
  set b := offlinePenalty Phat Nhat r αVar αLin
  set Hset := Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val)
  have hH_card : (Hset.card : ℝ) ≤ H := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin H)) _).trans (by simp)
  have hE_nn : 0 ≤ E_bound :=
    (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ he_nn ⟨0, hH⟩ s a).trans
      (he_sum ⟨0, hH⟩)
  have hpt (h : Fin H) : ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a * b h s a ≤
      2 * (∑ s : S, ∑ a : A, dHatStar h s a * b h s a) + 2 * H * E_bound +
        (H : ℝ) * Fintype.card S * Fintype.card A * ξ / (4 * N) := by
    have hb_le (s a) : b h s a ≤ H := offlinePenalty_le Phat Nhat r αVar αLin h s a
    have h1 : ∑ s : S, ∑ a : A, e h s a * b h s a ≤ (H : ℝ) * E_bound := by
      refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hb_le s a) (he_nn h s a)).trans ?_
      simp_rw [← Finset.sum_mul]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (he_sum h) (Nat.cast_nonneg H)
    have h2 : ∑ _s : S, ∑ _a : A, (ξ / (4 * (N : ℝ))) * b h _s _a ≤
        (H : ℝ) * Fintype.card S * Fintype.card A * ξ / (4 * N) :=
      (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (hb_le s a) (by positivity)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    simp_rw [← Finset.mul_sum] at h2
    have h0 : ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a * b h s a ≤
        ∑ s : S, ∑ a : A, (2 * dHatStar h s a + 2 * e h s a + ξ / (4 * (N : ℝ))) * b h s a :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (hocc_le h s a)
          (offlinePenalty_nonneg hLin Phat Nhat r αVar h s a)
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
    linarith
  have hsplit (h : Fin H) : (∑ s : S, ∑ a : A, dHatStar h s a * b h s a) =
      (∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 * b h p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : S × A ↦ meanDHat h p.1 p.2 < 4 * ξ / N),
          dHatStar h p.1 p.2 * b h p.1 p.2) := by
    have hfs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (S × A))
      (fun p ↦ 4 * ξ / (N : ℝ) ≤ meanDHat h p.1 p.2) (fun p ↦ dHatStar h p.1 p.2 * b h p.1 p.2)
    simp only [not_le] at hfs; rw [← activeExplorePairs_def] at hfs
    rw [← Fintype.sum_prod_type (fun p : S × A ↦ dHatStar h p.1 p.2 * b h p.1 p.2), hfs]
  have hsum : ∑ h ∈ Hset, ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a * b h s a ≤
      2 * (alpha1Sum dHatStar b meanDHat N ξ j + alpha2Sum dHatStar b meanDHat N ξ j) +
        2 * (H : ℝ) ^ 2 * E_bound +
        (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / (4 * N) := by
    have hs := Finset.sum_le_sum fun h (_ : h ∈ Hset) ↦ hpt h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsplit] at hs
    have ha1_eq : ∑ h ∈ Hset, ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
        dHatStar h p.1 p.2 * b h p.1 p.2 = alpha1Sum dHatStar b meanDHat N ξ j := rfl
    have ha2_eq : ∑ h ∈ Hset, ∑ p ∈ Finset.univ.filter (fun p : S × A ↦ meanDHat h p.1 p.2 <
        4 * ξ / (N : ℝ)), dHatStar h p.1 p.2 * b h p.1 p.2 =
        alpha2Sum dHatStar b meanDHat N ξ j := rfl
    rw [ha1_eq, ha2_eq] at hs
    have ht1 : (Hset.card : ℝ) * (2 * H * E_bound) ≤ 2 * (H : ℝ) ^ 2 * E_bound :=
      (mul_le_mul_of_nonneg_right hH_card (by positivity)).trans_eq (by ring)
    have ht2 : (Hset.card : ℝ) * ((H : ℝ) * Fintype.card S * Fintype.card A * ξ / (4 * N)) ≤
        (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / (4 * N) :=
      (mul_le_mul_of_nonneg_right hH_card (by positivity)).trans_eq (by ring)
    linarith
  have hdiv : (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / (2 * N) =
      2 * ((H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / (4 * N)) := by ring
  linarith

/-- **Step 2 (`eq:alpha2-UB-proof`)**: Inactive-pair penalty bound `α₂(j)`. -/
theorem alpha2_le (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hxi : 0 ≤ ξ)
    (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a) (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
    (hnear : (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
    (j : Fin (H + 1)) :
    alpha2Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j ≤
        (1 / ((K : ℝ) * (H : ℝ)) + 4 * ξ / (N : ℝ)) *
          (2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) ∧
      (1 / ((K : ℝ) * (H : ℝ)) + 4 * ξ / (N : ℝ)) *
          (2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) =
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
          8 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKH_pos : (0 : ℝ) < (K : ℝ) * H := mul_pos hK_pos hH_pos
  have hKH_nn : (0 : ℝ) ≤ 1 / ((K : ℝ) * H) := one_div_nonneg.mpr hKH_pos.le
  set C : ℝ := (H : ℝ) * (1 / ((K : ℝ) * H) + 4 * ξ / N)
  have hC_nn : 0 ≤ C := mul_nonneg hH_pos.le (add_nonneg hKH_nn (by positivity))
  have hpt (h : Fin H) (p : S × A) (hp : meanDHat h p.1 p.2 < 4 * ξ / N) :
      dHatStar h p.1 p.2 * offlinePenalty Phat Nhat r αVar αLin h p.1 p.2 ≤ C *
        ((1 / ((K : ℝ) * H) + dHatStar h p.1 p.2) / (1 / ((K : ℝ) * H) + meanDHat h p.1 p.2)) := by
    have hden : 0 < 1 / ((K : ℝ) * H) + meanDHat h p.1 p.2 :=
      add_pos_of_pos_of_nonneg (one_div_pos.mpr hKH_pos) (hmean_nn h p.1 p.2)
    have h1 : 1 ≤ (1 / ((K : ℝ) * H) + 4 * ξ / N) / (1 / ((K : ℝ) * H) + meanDHat h p.1 p.2) :=
      (one_le_div hden).mpr (add_le_add le_rfl hp.le)
    have hd : dHatStar h p.1 p.2 ≤ (1 / ((K : ℝ) * H) + 4 * ξ / N) *
        ((1 / ((K : ℝ) * H) + dHatStar h p.1 p.2) / (1 / ((K : ℝ) * H) + meanDHat h p.1 p.2)) := by
      have hm := mul_le_mul_of_nonneg_left h1 (add_nonneg hKH_nn (hdHat_nn h p.1 p.2))
      rw [mul_one] at hm
      exact (le_add_of_nonneg_left hKH_nn).trans (hm.trans_eq (by ring))
    exact ((mul_le_mul_of_nonneg_left (offlinePenalty_le Phat Nhat r αVar αLin h p.1 p.2)
      (hdHat_nn h p.1 p.2)).trans_eq (mul_comm _ _)).trans
        ((mul_le_mul_of_nonneg_left hd hH_pos.le).trans_eq (by dsimp [C]; ring))
  have hsum : alpha2Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j ≤
      C * (∑ h : Fin H, ∑ s : S, ∑ a : A,
        (1 / ((K : ℝ) * H) + dHatStar h s a) / (1 / ((K : ℝ) * H) + meanDHat h s a)) := by
    rw [alpha2Sum_def]
    refine (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun p hp ↦
      hpt h p (Finset.mem_filter.mp hp).2).trans ((sum_filter_subset_le_univ fun h s a ↦
        mul_nonneg hC_nn (div_nonneg (add_nonneg hKH_nn (hdHat_nn h s a))
          (add_pos_of_pos_of_nonneg (one_div_pos.mpr hKH_pos) (hmean_nn h s a)).le)).trans_eq ?_)
    simp_rw [← Finset.mul_sum]
  refine ⟨(hsum.trans (mul_le_mul_of_nonneg_left hnear hC_nn)).trans_eq (by dsimp [C]; ring), ?_⟩
  field_simp [hH_pos.ne', hK_pos.ne', hN_pos.ne']; ring

/-- **Step 3 (`eq:beta-11-UB`)**: `β_{1,1} ≤ 2 H^2`. -/
theorem beta11_le (P : Fin H → S → A → PMF S) (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (ρ : PMF S) : beta11Sum P r ρ ≤ 2 * (H : ℝ) ^ 2 := by
  rw [beta11Sum_def]; exact sum_occ_mul_weightVariance_optV_le P hr ρ

private lemma offlineValue_le_optV {P : Fin H → S → A → PMF S}
    {Phat : Fin H → S → A → S → ℝ} {Nhat : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
    {αVar αLin : ℝ}
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ))
    (j : Fin (H + 1)) (s : S) : offlineValue Phat Nhat r αVar αLin j s ≤ optV P r j s := by
  refine (offlineValue_le_detPolicyV hpess j s).trans ?_
  have h := policyV_le_optV P r (detToMarkovPolicy (offlinePolicy Phat Nhat r αVar αLin)) j s
  rwa [← detPolicyV_def] at h

private lemma beta12Sum_le_of_bounds {V : Fin (H + 1) → S → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (hV_mem : ∀ (j : Fin (H + 1)) (s : S), 0 ≤ V j s ∧ V j s ≤ (H : ℝ))
    (hV_opt : ∀ (h : Fin H) (s' : S), V h.succ s' ≤ optV P r h.succ s')
    (hcrude : ∀ j : Fin (H + 1),
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s * (optV P r j s - V j s) ≤ 1) :
    beta12Sum P r ρ V ≤ (H : ℝ) ^ 2 := by
  set πstar := optDetPolicy P r
  have hstep (h : Fin H) : ∑ s : S, ∑ a : A, detOcc P ρ πstar h s a *
      weightVariance (fun s' ↦ (P h s a s').toReal) (fun s' ↦ optV P r h.succ s' - V h.succ s') ≤
      (H : ℝ) := by
    have hvar (s a) : weightVariance (fun s' ↦ (P h s a s').toReal)
          (fun s' ↦ optV P r h.succ s' - V h.succ s') ≤
        (H : ℝ) * ∑ s' : S, (P h s a s').toReal * (optV P r h.succ s' - V h.succ s') := by
      refine (weightVariance_le_second_moment_sub (PMF.sum_toReal_eq_one (P h s a)) _ 0).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s' _ ↦ ?_; simp only [sub_zero]
      have h0 : 0 ≤ optV P r h.succ s' - V h.succ s' := sub_nonneg.mpr (hV_opt h s')
      have hH : optV P r h.succ s' - V h.succ s' ≤ H :=
        (sub_le_self _ (hV_mem h.succ s').1).trans (optV_le_horizon P hr h.succ s')
      have hsq : (optV P r h.succ s' - V h.succ s') ^ 2 ≤
          (H : ℝ) * (optV P r h.succ s' - V h.succ s') :=
        (pow_two _).trans_le (mul_le_mul_of_nonneg_right hH h0)
      exact (mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg).trans_eq (by ring)
    have hle : ∑ s : S, ∑ a : A, detOcc P ρ πstar h s a *
          weightVariance (fun s' ↦ (P h s a s').toReal)
            (fun s' ↦ optV P r h.succ s' - V h.succ s') ≤
        ∑ s : S, ∑ a : A, (H : ℝ) * (detOcc P ρ πstar h s a *
          ∑ s' : S, (P h s a s').toReal * (optV P r h.succ s' - V h.succ s')) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        (mul_le_mul_of_nonneg_left (hvar s a)
          (by rw [detOcc_def]; exact occ_nonneg _ _ _ _ _ _)).trans_eq (by ring)
    refine hle.trans ?_
    have heq : ∑ s : S, ∑ a : A, (H : ℝ) * (detOcc P ρ πstar h s a *
          ∑ s' : S, (P h s a s').toReal * (optV P r h.succ s' - V h.succ s')) =
        (H : ℝ) * ∑ s' : S, detStateOcc P ρ πstar h.succ s' *
          (optV P r h.succ s' - V h.succ s') := by
      simp_rw [← Finset.mul_sum]; congr 1; rw [sum_detOcc_mul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [detStateOcc_succ, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    exact heq ▸ (mul_le_mul_of_nonneg_left (hcrude h.succ) (Nat.cast_nonneg H)).trans_eq (mul_one _)
  rw [beta12Sum_def]
  exact (Finset.sum_le_sum fun h _ ↦ hstep h).trans_eq
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

/-- **Step 3 (`eq:beta-22-UB`)**: `β_{1,2} ≤ H^2` given the crude suboptimality bound `≤ 1`. -/
theorem beta12_le (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ))
    (hV_mem : ∀ (j : Fin (H + 1)) (s : S),
      0 ≤ offlineValue Phat Nhat r αVar αLin j s ∧
        offlineValue Phat Nhat r αVar αLin j s ≤ (H : ℝ))
    (hcrude : ∀ j : Fin (H + 1),
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤ 1) :
    beta12Sum P r ρ (offlineValue Phat Nhat r αVar αLin) ≤ (H : ℝ) ^ 2 :=
  beta12Sum_le_of_bounds hr hV_mem (fun h s' ↦ offlineValue_le_optV hpess h.succ s') hcrude

private lemma beta1SqSum_le_of_bounds {V : Fin (H + 1) → S → ℝ}
    (hκ : 0 ≤ κ) (hL_KH : 0 ≤ L_KH) (hxi : 0 ≤ ξ)
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
    (hdHat_sum : ∀ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a ≤ 1)
    (hocc_ge : ∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
      detOcc P ρ (optDetPolicy P r) h s a)
    (hV_mem : ∀ (j : Fin (H + 1)) (s : S), 0 ≤ V j s ∧ V j s ≤ (H : ℝ))
    (hV_opt : ∀ (h : Fin H) (s' : S), V h.succ s' ≤ optV P r h.succ s')
    (hcrude : ∀ j : Fin (H + 1),
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s * (optV P r j s - V j s) ≤ 1)
    (j : Fin (H + 1)) :
    beta1SqSum P V dHatStar meanDHat κ L_KH N ξ j ≤ 12 * ((H : ℝ) ^ 2 * κ * L_KH +
      κ * L_KH * (ξ / (N : ℝ)) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 3 +
      (H : ℝ) ^ 2) := by
  set πstar := optDetPolicy P r
  have hb11 := beta11_le P hr ρ
  have hb12 := beta12Sum_le_of_bounds hr hV_mem hV_opt hcrude
  have hvar_split (h : Fin H) (s : S) (a : A) :
      weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
        2 * weightVariance (fun s' ↦ (P h s a s').toReal) (optV P r h.succ) +
          2 * weightVariance (fun s' ↦ (P h s a s').toReal)
            (fun s' ↦ optV P r h.succ s' - V h.succ s') := by
    have hVeq : V h.succ = optV P r h.succ +
        fun s' ↦ (-1 : ℝ) * (optV P r h.succ s' - V h.succ s') + 0 := by
      ext s'; simp only [Pi.add_apply]; ring
    conv_lhs => rw [hVeq]
    refine (weightVariance_add_le (fun _ ↦ ENNReal.toReal_nonneg) _ _).trans_eq ?_
    rw [weightVariance_affine (PMF.sum_toReal_eq_one (P h s a)) _ (-1) 0]; ring
  have hd_le (h s a) : dHatStar h s a ≤ 2 * detOcc P ρ πstar h s a + ξ / (2 * N) := by
    rw [show ξ / (2 * (N : ℝ)) = 2 * (ξ / (4 * (N : ℝ))) by ring]
    linarith [hocc_ge h s a]
  have hvar_bd (h : Fin H) (s : S) (a : A) :
      weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤ (H : ℝ) ^ 2 := by
    have := weightVariance_le_sq_div_four (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one (P h s a)) (fun s' ↦ hV_mem h.succ s')
    linarith [show (0 : ℝ) ≤ (H : ℝ) ^ 2 by positivity]
  have hdet_var : ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ πstar h s a *
      weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤ 6 * (H : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hvar_split h s a)
        (by rw [detOcc_def]; exact occ_nonneg _ _ _ _ _ _)).trans ?_
    dsimp only [πstar]
    simp_rw [mul_add, mul_left_comm _ (2 : ℝ) _, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← beta11Sum_def, ← beta12Sum_def]
    linarith
  have hsum_var : ∑ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a *
        weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
      12 * (H : ℝ) ^ 2 + (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 := by
    have h0 : ∑ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a *
          weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
        ∑ h : Fin H, ∑ s : S, ∑ a : A, (2 * detOcc P ρ πstar h s a + ξ / (2 * N)) *
          weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) :=
      Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (hd_le h s a)
          (weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _)
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
    have h1 : ∑ h : Fin H, ∑ s : S, ∑ a : A,
          weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
        (H : ℝ) ^ 3 * Fintype.card S * Fintype.card A :=
      (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        hvar_bd h s a).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have h1' : (ξ / (2 * (N : ℝ))) * ∑ h : Fin H, ∑ s : S, ∑ a : A,
          weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
        (1 / 2 : ℝ) * ((ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have h2 : (1 / 2 : ℝ) * ((ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3) ≤
        (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 := by
      have hpos : 0 ≤ (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 := by positivity
      linarith [hpos]
    linarith [h0, h1', h2, hdet_var]
  have hsum_H : ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
      ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 * (H : ℝ) ≤ (H : ℝ) ^ 2 :=
    (sum_filter_subset_le_univ fun h s a ↦ mul_nonneg (hdHat_nn h s a) (Nat.cast_nonneg H)).trans
      ((Finset.sum_le_sum fun h _ ↦ by
        simp_rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdHat_sum h) (Nat.cast_nonneg H)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))
  have hsum_v := (sum_filter_subset_le_univ (Q := fun h : Fin H ↦ j.val ≤ h.val)
    (T := fun h ↦ activeExplorePairs N ξ (meanDHat h))
    (f := fun h s a ↦ dHatStar h s a *
      weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ))
    fun h s a ↦ mul_nonneg (hdHat_nn h s a)
      (weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _)).trans hsum_var
  rw [beta1SqSum_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum_v' : (∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
          dHatStar h p.1 p.2 *
            (weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (V h.succ) * κ * L_KH)) ≤
      12 * (H : ℝ) ^ 2 * κ * L_KH +
        12 * (κ * L_KH * (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3) := by
    have heq : (∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
          ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
            dHatStar h p.1 p.2 *
              (weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (V h.succ) * κ * L_KH)) =
        (∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
          ∑ p ∈ activeExplorePairs N ξ (meanDHat h),
            dHatStar h p.1 p.2 *
              weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (V h.succ)) * (κ * L_KH) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hsum_v (mul_nonneg hκ hL_KH)
    have hnonneg : 0 ≤ κ * L_KH * (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 := by
      positivity
    linarith [hmul, hnonneg]
  have hH2_nn : 0 ≤ (H : ℝ) ^ 2 := by positivity
  have h12H : (H : ℝ) ^ 2 ≤ 12 * (H : ℝ) ^ 2 := by linarith [hH2_nn]
  exact (add_le_add hsum_v' (hsum_H.trans h12H)).trans_eq (by ring)

/-- **Step 3 (`eq:beta1-UB-123`)**: Total variance bound on `β₁(j)^2`. -/
theorem beta1_le (hκ : 0 ≤ κ) (hL_KH : 0 ≤ L_KH) (hxi : 0 ≤ ξ)
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
    (hdHat_sum : ∀ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a ≤ 1)
    (hocc_ge : ∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
      detOcc P ρ (optDetPolicy P r) h s a)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ))
    (hV_mem : ∀ (j : Fin (H + 1)) (s : S),
      0 ≤ offlineValue Phat Nhat r αVar αLin j s ∧
        offlineValue Phat Nhat r αVar αLin j s ≤ (H : ℝ))
    (hcrude : ∀ j : Fin (H + 1),
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤ 1)
    (j : Fin (H + 1)) :
    beta1SqSum P (offlineValue Phat Nhat r αVar αLin) dHatStar meanDHat κ L_KH N ξ j ≤
      12 * ((H : ℝ) ^ 2 * κ * L_KH +
        κ * L_KH * (ξ / (N : ℝ)) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 3 +
        (H : ℝ) ^ 2) :=
  beta1SqSum_le_of_bounds hκ hL_KH hxi hr hdHat_nn hdHat_sum hocc_ge hV_mem
    (fun h s' ↦ offlineValue_le_optV hpess h.succ s') hcrude j

/-! ### 4. Active-pair unified regret pipeline -/

section ActiveRegretPipeline

variable (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
variable (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
variable (hc_xi : 16 ≤ c_xi)
variable (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
  Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
variable (hL_KH : L_KH = Real.log ((K * H : ℝ) / δ))
variable (hκ : 1 ≤ κ) (hcV1 : 0 ≤ cV1) (hcV2 : 0 ≤ cV2) (hcb : 1 ≤ cb)
variable (hNhat : ∀ h s a, Nhat h s a = lowerSampleBoundNat K N ξ δ H
  (Fintype.card S) (Fintype.card A) (meanDHat h s a))
variable (hαVar : αVar = cb * κ * L_KH) (hαLin : αLin = cb * κ * (H : ℝ) * L_KH)
variable (hmean_nn : ∀ h s a, 0 ≤ meanDHat h s a)
variable (hvar : ∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
  weightVariance (Phat h s a) (offlineValue Phat Nhat r αVar αLin h.succ) ≤
    cV1 * weightVariance (fun s' ↦ (P h s a s').toReal)
      (offlineValue Phat Nhat r αVar αLin h.succ) +
    cV2 * (H : ℝ) ^ 2 * κ * L_KH / (Nhat h s a : ℝ))
include hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH hκ hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn
  hvar

/-- **Pointwise active-pair penalty bound**: on `(s, a) ∈ ℐ_h`, `b_h(s, a)` is bounded by a
square-root population-variance term plus a linear `1 / (1 / H + K * meanDHat)` term. -/
theorem offlinePenalty_le_of_mem_activeExplorePairs
    (h : Fin H) {s : S} {a : A} (hmem : (s, a) ∈ activeExplorePairs N ξ (meanDHat h)) :
    offlinePenalty Phat Nhat r αVar αLin h s a ≤
      √(8 * cb * cV1 + 1) *
          √((weightVariance (fun s' ↦ (P h s a s').toReal)
              (offlineValue Phat Nhat r αVar αLin h.succ) * κ * L_KH + (H : ℝ)) /
            (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a)) +
        8 * (√(cb * cV2) + cb) * κ * (H : ℝ) * L_KH /
          (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a) := by
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hden_pos : 0 < 1 / (H : ℝ) + (K : ℝ) * meanDHat h s a :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr hH_pos) (mul_nonneg (Nat.cast_nonneg K) (hmean_nn ..))
  obtain ⟨_, hm_one⟩ := one_add_mul_le_lowerSampleBoundNat_of_mem_activeExplorePairs
    hH hN hNKH hHSA hδ0 hδ1 hc_xi hξ hmem
  have hinv_m : 1 / (Nhat h s a : ℝ) ≤ 8 / (1 / (H : ℝ) + (K : ℝ) * meanDHat h s a) :=
    (hNhat h s a).symm ▸
      one_div_lowerSampleBoundNat_le_of_mem_activeExplorePairs hH hN hNKH hHSA hδ0 hδ1 hc_xi hξ hmem
  have hm1 : 1 ≤ Nhat h s a := (hNhat h s a).symm ▸ hm_one
  have hm_pos : (0 : ℝ) < Nhat h s a := Nat.cast_pos.mpr hm1
  set mr : ℝ := (Nhat h s a : ℝ); set den : ℝ := 1 / (H : ℝ) + (K : ℝ) * meanDHat h s a
  set vP : ℝ :=
    weightVariance (fun s' ↦ (P h s a s').toReal) (offlineValue Phat Nhat r αVar αLin h.succ)
  have hvP_nn : 0 ≤ vP := weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _
  rw [offlinePenalty_def, bernsteinPenalty_of_one_le hm1]
  have hrad_le : αVar / mr * weightVariance (Phat h s a)
        (offlineValue Phat Nhat r αVar αLin h.succ) ≤
      cb * cV1 * κ * L_KH * vP / mr + cb * cV2 * (κ * H * L_KH / mr) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hvar h s a hm1) (by rw [hαVar]; positivity)).trans_eq ?_
    dsimp only [mr, vP]; rw [hαVar]; field_simp [hm_pos.ne']
  have hsqrt_var : √(αVar / mr * weightVariance (Phat h s a)
        (offlineValue Phat Nhat r αVar αLin h.succ)) ≤
      √(cb * cV1 * κ * L_KH * vP / mr) + √(cb * cV2) * (κ * H * L_KH / mr) := by
    refine (Real.sqrt_le_sqrt hrad_le).trans
      ((sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hmin_step : min (√(αVar / mr * weightVariance (Phat h s a)
          (offlineValue Phat Nhat r αVar αLin h.succ)) + αLin / mr) H ≤
      min √(cb * cV1 * κ * L_KH * vP / mr) H + (√(cb * cV2) + cb) * (κ * H * L_KH / mr) := by
    have : αLin / mr = cb * (κ * H * L_KH / mr) := by rw [hαLin]; ring
    exact (min_le_min_right (H : ℝ) (by linarith)).trans (min_add_le_min_add (by positivity))
  have hsqrt_inv : √(cb * cV1 * κ * L_KH * vP / mr) ≤ √(8 * cb * cV1 * κ * L_KH * vP / den) :=
    Real.sqrt_le_sqrt (by
      calc cb * cV1 * κ * L_KH * vP / mr = cb * cV1 * κ * L_KH * vP * (1 / mr) := by ring
        _ ≤ cb * cV1 * κ * L_KH * vP * (8 / den) := mul_le_mul_of_nonneg_left hinv_m (by positivity)
        _ = _ := by ring)
  have hmin_clip : min √(8 * cb * cV1 * κ * L_KH * vP / den) H ≤
      √(8 * cb * cV1 + 1) * √((vP * κ * L_KH + H) / den) := by
    have hnum_le : 8 * cb * cV1 * κ * L_KH * vP + H ≤ (8 * cb * cV1 + 1) * (vP * κ * L_KH + H) := by
      have : 0 ≤ vP * κ * L_KH := by positivity
      have : 0 ≤ 8 * cb * cV1 * H := by positivity
      linarith
    have hden_le : den ≤ den + 1 / (H : ℝ) := le_add_of_nonneg_right (by positivity)
    refine (min_sqrt_div_le hden_pos hH_pos).trans ?_
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)).trans ?_
    rw [← Real.sqrt_mul (by positivity), ← mul_div_assoc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_le hden_pos.le)
  have hlin_bound : (√(cb * cV2) + cb) * (κ * H * L_KH / mr) ≤
      8 * (√(cb * cV2) + cb) * κ * H * L_KH / den := by
    have hmul := mul_le_mul_of_nonneg_left hinv_m
      (by positivity : 0 ≤ (√(cb * cV2) + cb) * κ * H * L_KH)
    linarith [show (√(cb * cV2) + cb) * (κ * H * L_KH / mr) =
        (√(cb * cV2) + cb) * κ * H * L_KH * (1 / mr) by ring,
      show (√(cb * cV2) + cb) * κ * H * L_KH * (8 / den) =
        8 * (√(cb * cV2) + cb) * κ * H * L_KH / den by ring]
  linarith [hmin_step, min_le_min_right (H : ℝ) hsqrt_inv, hmin_clip, hlin_bound]

/-- **Step 2 (`eq:alpha1-UB-proof`)**: Active-pair penalty sum bound `α₁(j)`. -/
theorem alpha1_le (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
    (hnear : (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
        (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
      2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
    (j : Fin (H + 1)) :
    alpha1Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j ≤
      √(8 * cb * cV1 + 1) *
          betaSum P (offlineValue Phat Nhat r αVar αLin) dHatStar meanDHat κ L_KH K N ξ j +
        16 * (√(cb * cV2) + cb) *
          (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) := by
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  have hbeta2 := beta2_le (N := N) (ξ := ξ) hH hK hdHat_nn hmean_nn hnear j
  set Vhat := offlineValue Phat Nhat r αVar αLin
  set C_root : ℝ := √(8 * cb * cV1 + 1)
  set C_lin : ℝ := 8 * (√(cb * cV2) + cb) * κ * H * L_KH
  have hC_lin_nn : 0 ≤ C_lin := by dsimp [C_lin]; positivity
  rw [alpha1Sum_def, betaSum_def]
  refine (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
    (offlinePenalty_le_of_mem_activeExplorePairs hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH hκ
      hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn hvar h hp) (hdHat_nn h p.1 p.2)).trans ?_
  have heq : ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
          (C_root * √((weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ *
              L_KH + H) / (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2)) +
            C_lin / (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2)) =
      C_root * (∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
          ∑ p ∈ activeExplorePairs N ξ (meanDHat h), dHatStar h p.1 p.2 *
            √((weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal) (Vhat h.succ) * κ * L_KH + H) /
              (1 / (H : ℝ) + (K : ℝ) * meanDHat h p.1 p.2))) +
        C_lin * beta2SqSum dHatStar meanDHat K N ξ j := by
    rw [beta2SqSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  exact heq ▸ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbeta2 hC_lin_nn)).trans_eq
    (by dsimp only [C_lin]; ring)

section OccupancyPipeline

variable (hdHat_nn : ∀ h s a, 0 ≤ dHatStar h s a)
variable (hocc_le : ∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
  2 * dHatStar h s a + 2 * e h s a + ξ / (4 * (N : ℝ)))
variable (he_nn : ∀ h s a, 0 ≤ e h s a) (he_sum : ∀ h, ∑ s : S, ∑ a : A, e h s a ≤ E_bound)
variable (hnear : (∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
    (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
  2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))
variable (hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
    weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
      (offlineValue Phat Nhat r αVar αLin h.succ) -
    offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
  2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s))
include hdHat_nn hocc_le he_nn he_sum hnear hbell

/-- **Step 2 (`eq:proof-2`)**: Master `β(j)` upper bound on `⟨d_j^{π⋆}, V_j^⋆ - V̂_j⟩`. -/
theorem sum_stateOcc_optV_sub_offlineValue_le_beta (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤
      4 * √(8 * cb * cV1 + 1) *
          betaSum P (offlineValue Phat Nhat r αVar αLin) dHatStar meanDHat κ L_KH K N ξ j +
        64 * (√(cb * cV2) + cb) *
          (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) +
        4 * (H : ℝ) ^ 2 * E_bound +
        41 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) := by
  have ⟨_, hxi1⟩ := one_le_xi_of_params hHSA hδ0 hδ1 hc_xi hξ
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  obtain ⟨hdec1, hdec2⟩ := alpha1_alpha2_decomp hH hN (by rw [hαLin]; positivity)
    (by linarith) hocc_le he_nn he_sum hbell j
  have ha1 := alpha1_le hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH hκ hcV1 hcV2 hcb hNhat hαVar
    hαLin hmean_nn hvar hdHat_nn hnear j
  have ha1_4 :
      4 * alpha1Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j ≤
        4 * √(8 * cb * cV1 + 1) *
            betaSum P (offlineValue Phat Nhat r αVar αLin) dHatStar meanDHat κ L_KH K N ξ j +
          64 * (√(cb * cV2) + cb) *
            (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) :=
    (mul_le_mul_of_nonneg_left ha1 (by norm_num)).trans_eq (by ring)
  obtain ⟨ha2, ha2_eq⟩ := alpha2_le (Phat := Phat) (Nhat := Nhat) (r := r) (αVar := αVar)
    (αLin := αLin) (ξ := ξ) hH hK hN (by linarith) hdHat_nn hmean_nn hnear j
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set XN : ℝ := (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N
  have hXN_nn : 0 ≤ XN := by dsimp [XN]; positivity
  have h2_abs : 2 * (H : ℝ) * Fintype.card S * Fintype.card A / K ≤ 2 * XN := by
    rw [show 2 * (H : ℝ) * Fintype.card S * Fintype.card A / K =
        2 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * (1 / ((K : ℝ) * H))
      by field_simp [hH_pos.ne', hK_pos.ne'], show 2 * XN =
        2 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * (ξ / N) by dsimp [XN]; ring]
    exact mul_le_mul_of_nonneg_left (inv_KH_le_xi_div_N hN hNKH hxi1) (by positivity)
  have ha2_XN : alpha2Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j ≤
      10 * XN := by
    have ha2' : (1 / ((K : ℝ) * (H : ℝ)) + 4 * ξ / (N : ℝ)) *
          (2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) =
        2 * (H : ℝ) * Fintype.card S * Fintype.card A / K + 8 * XN := by
      dsimp only [XN]; rw [ha2_eq]; ring
    linarith [ha2.trans_eq ha2']
  have hdec_XN : 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ s : S, ∑ a : A, detOcc P ρ (optDetPolicy P r) h s a *
          offlinePenalty Phat Nhat r αVar αLin h s a ≤
      4 * alpha1Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j +
        4 * alpha2Sum dHatStar (offlinePenalty Phat Nhat r αVar αLin) meanDHat N ξ j +
        4 * (H : ℝ) ^ 2 * E_bound + (1 / 2 : ℝ) * XN := by
    simpa only [show (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / (2 * N) = (1 / 2) * XN
      by dsimp [XN]; ring] using hdec2
  rw [show 41 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N = 41 * XN
    by dsimp [XN]; ring]
  linarith

section CrudeAndFinalPipeline

variable (hdHat_sum : ∀ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a ≤ 1)
variable (hV_mem : ∀ (j : Fin (H + 1)) (s : S),
  0 ≤ offlineValue Phat Nhat r αVar αLin j s ∧
    offlineValue Phat Nhat r αVar αLin j s ≤ (H : ℝ))
include hdHat_sum hV_mem

/-- **Step 3 (`eq:proof-3`)**: Crude suboptimality bound valid for every `j : Fin (H + 1)`. -/
theorem crude_suboptimality_le (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤
      16 * √(8 * cb * cV1 + 1) *
          √((H : ℝ) ^ 4 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ)) +
        64 * (√(cb * cV2) + cb) *
          (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) +
        4 * (H : ℝ) ^ 2 * E_bound +
        (8 * √(8 * cb * cV1 + 1) + 41) *
          (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) := by
  have ⟨_, hxi1⟩ := one_le_xi_of_params hHSA hδ0 hδ1 hc_xi hξ
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  have hmain := sum_stateOcc_optV_sub_offlineValue_le_beta hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ
    hL_KH hκ hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear
    hbell j
  set Vhat := offlineValue Phat Nhat r αVar αLin
  have hκ0 : 0 ≤ κ := by linarith
  have hcs := betaSum_le_sqrt_mul_sqrt (P := P) (Vhat := Vhat) (N := N) (K := K) (ξ := ξ) hH hκ0
    hL_KH_pos.le hdHat_nn hmean_nn j
  have hbeta2 := beta2_le (N := N) (ξ := ξ) hH hK hdHat_nn hmean_nn hnear j
  have hbeta1_crude : beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ j ≤
      (H : ℝ) ^ 3 * κ * L_KH + H ^ 2 := by
    have hvar_crude (h : Fin H) (s : S) (a : A) :
        weightVariance (fun s' ↦ (P h s a s').toReal) (Vhat h.succ) ≤ (H : ℝ) ^ 2 := by
      have := weightVariance_le_sq_div_four (fun _ ↦ ENNReal.toReal_nonneg)
        (PMF.sum_toReal_eq_one (P h s a)) (fun s' ↦ hV_mem h.succ s')
      linarith [show (0 : ℝ) ≤ (H : ℝ) ^ 2 by positivity]
    rw [beta1SqSum_def]
    refine (Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (show weightVariance (fun s' ↦ (P h p.1 p.2 s').toReal)
          (Vhat h.succ) * κ * L_KH + (H : ℝ) ≤ (H : ℝ) ^ 2 * κ * L_KH + (H : ℝ) by
        have := hvar_crude h p.1 p.2; gcongr) (hdHat_nn h p.1 p.2)).trans ?_
    refine (sum_filter_subset_le_univ (Q := fun h : Fin H ↦ j.val ≤ h.val)
      (T := fun h ↦ activeExplorePairs N ξ (meanDHat h))
      (f := fun h s a ↦ dHatStar h s a * ((H : ℝ) ^ 2 * κ * L_KH + (H : ℝ)))
      fun h s a ↦ mul_nonneg (hdHat_nn h s a) (by positivity)).trans ?_
    refine (Finset.sum_le_sum fun h _ ↦ by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hdHat_sum h) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hb1_s : √(beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ j) ≤
      √((H : ℝ) ^ 3 * κ * L_KH) + H :=
    (Real.sqrt_le_sqrt hbeta1_crude).trans ((sqrt_add_le_add_sqrt (by positivity)
      (by positivity)).trans_eq (by rw [Real.sqrt_sq (Nat.cast_nonneg H)]))
  have hH34 : √((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) ≤
      √((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) :=
    Real.sqrt_le_sqrt (by have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH; gcongr; norm_num)
  have ht1 : √((H : ℝ) ^ 3 * κ * L_KH) *
        √(2 * (H : ℝ) * Fintype.card S * Fintype.card A / K) ≤
      2 * √((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) := by
    rw [← Real.sqrt_mul (by positivity), show ((H : ℝ) ^ 3 * κ * L_KH) *
        (2 * H * Fintype.card S * Fintype.card A / K) =
      2 * ((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) by ring,
      Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)
  have ht2 : (H : ℝ) * √(2 * (H : ℝ) * Fintype.card S * Fintype.card A / K) =
      √(2 * (H : ℝ) ^ 3 * Fintype.card S * Fintype.card A / K) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (Nat.cast_nonneg H)]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1; ring
  have ht2_le := sqrt_two_H3_SA_div_K_le hH hK hN hNKH hHSA hδ0 hδ1 hxi1 hκ
  rw [← hL_KH] at ht2_le
  set XN : ℝ := (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N
  have hbeta_le : betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ j ≤
      4 * √((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) + 2 * XN := by
    have hmul := (hcs.trans (mul_le_mul hb1_s (Real.sqrt_le_sqrt hbeta2) (Real.sqrt_nonneg _)
      (by positivity))).trans_eq (add_mul _ _ _)
    rw [ht2] at hmul
    have hXN_eq : 2 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N = 2 * XN := by
      dsimp [XN]; ring
    linarith [hmul, ht1, ht2_le, hH34, hXN_eq]
  have hmul_b : 4 * √(8 * cb * cV1 + 1) * betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ j ≤
      16 * √(8 * cb * cV1 + 1) *
          √((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) +
        8 * √(8 * cb * cV1 + 1) * XN :=
    (mul_le_mul_of_nonneg_left hbeta_le (by positivity)).trans_eq (by ring)
  dsimp only [Vhat] at hmul_b
  have h41 : 41 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N = 41 * XN := by
    dsimp [XN]; ring
  have h8 : (8 * √(8 * cb * cV1 + 1) + 41) * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ /
      N = 8 * √(8 * cb * cV1 + 1) * XN + 41 * XN := by dsimp [XN]; ring
  linarith [hmain, hmul_b, h41, h8]

/-- Threshold corollary of `crude_suboptimality_le`: `⟨d_j^{π⋆}, V_j^⋆ - V̂_j⟩ ≤ 1`. -/
theorem crude_suboptimality_le_one
    (hK_crude : ((4 * (16 * √(8 * cb * cV1 + 1))) ^ 2 + 8 * (64 * (√(cb * cV2) + cb))) *
        (H : ℝ) ^ 4 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH ≤ (K : ℝ))
    (hE_crude : E_bound ≤ 1 / (8 * (H : ℝ) ^ 2))
    (hN_crude : (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) ≤
      1 / (8 * (8 * √(8 * cb * cV1 + 1) + 41))) (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
      (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤ 1 := by
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set C1 := 16 * √(8 * cb * cV1 + 1); set C2 := 64 * (√(cb * cV2) + cb)
  set C4 := 8 * √(8 * cb * cV1 + 1) + 41
  set X := (H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hC4_pos : 0 < C4 := by dsimp [C4]; positivity
  have hL0 : 0 ≤ (H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH := by positivity
  have ht1 : C1 * √X ≤ 1 / 4 := by
    have hX1 : (4 * C1) ^ 2 * X ≤ 1 := by
      rw [show (4 * C1) ^ 2 * X =
        (4 * C1) ^ 2 * ((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH) / K
        by dsimp [X]; ring]
      exact (div_le_one hK_pos).mpr (by nlinarith [show 0 ≤ 8 * C2 by dsimp [C2]; positivity])
    have hsq : √X ≤ 1 / (4 * C1) := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; linarith⟩
    exact (mul_le_mul_of_nonneg_left hsq hC1_pos.le).trans_eq (by field_simp [hC1_pos.ne'])
  have ht2 : C2 * (H : ℝ) ^ 2 * κ * Fintype.card S * Fintype.card A * L_KH / K ≤ 1 / 8 := by
    have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
    have hH24 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 4 := by gcongr; norm_num
    have hX2 : 8 * C2 * X ≤ 1 := by
      rw [show 8 * C2 * X =
        8 * C2 * ((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH) / K
        by dsimp [X]; ring]
      exact (div_le_one hK_pos).mpr (by nlinarith)
    have hm : C2 * (H : ℝ) ^ 2 * κ * Fintype.card S * Fintype.card A * L_KH ≤
        C2 * (H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH := by
      have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
      gcongr
    have hle : C2 * (H : ℝ) ^ 2 * κ * Fintype.card S * Fintype.card A * L_KH / K ≤ C2 * X :=
      (div_le_div_of_nonneg_right hm hK_pos.le).trans_eq (by dsimp [X]; ring)
    linarith
  have ht3 : 4 * (H : ℝ) ^ 2 * E_bound ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hE_crude (by positivity)).trans_eq
      (by field_simp [hH_pos.ne']; norm_num)
  have ht4 : C4 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N ≤ 1 / 8 := by
    rw [show C4 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N =
      C4 * ((H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N) by ring]
    exact (mul_le_mul_of_nonneg_left hN_crude hC4_pos.le).trans_eq (by field_simp [hC4_pos.ne'])
  have hcrude := crude_suboptimality_le hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH hκ hcV1 hcV2
    hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear hbell hdHat_sum
    hV_mem j
  dsimp only [C1, C2, C4, X] at ht1 ht2 ht4
  have h1_assoc : 16 * √(8 * cb * cV1 + 1) *
      √((H : ℝ) ^ 4 * κ * Fintype.card S * Fintype.card A * L_KH / K) ≤ 1 / 4 := by
    simpa only [mul_assoc] using ht1
  linarith [hcrude, h1_assoc, ht2, ht3, ht4]

/-- **Step 4 (`final_deterministic_regret_le`)**: Final unified deterministic regret bound. -/
theorem final_deterministic_regret_le
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (hocc_ge : ∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
      detOcc P ρ (optDetPolicy P r) h s a)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ))
    (hcrude : ∀ j : Fin (H + 1),
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat Nhat r αVar αLin j s) ≤ 1)
    (hNxi : (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) ≤ 1) :
    policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
        detPolicyVInitial P r (offlinePolicy Phat Nhat r αVar αLin) ρ ≤
      68 * √(8 * cb * cV1 + 1) *
          √((H : ℝ) ^ 3 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ)) +
        64 * (√(cb * cV2) + cb) *
          (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) +
        4 * (H : ℝ) ^ 2 * E_bound +
        (40 * √(8 * cb * cV1 + 1) + 41) *
          (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) := by
  have ⟨_, hxi1⟩ := one_le_xi_of_params hHSA hδ0 hδ1 hc_xi hξ
  have hL_KH_pos : 0 < L_KH := hL_KH ▸ log_KH_pos hH hK hδ0 hδ1
  set Vhat := offlineValue Phat Nhat r αVar αLin
  have hreg_le_gap : policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
      detPolicyVInitial P r (offlinePolicy Phat Nhat r αVar αLin) ρ ≤
      ∑ s : S, detStateOcc P ρ (optDetPolicy P r) 0 s * (optV P r 0 s - Vhat 0 s) := by
    rw [policyVInitial_def, detPolicyVInitial_eq, weightMean_def, weightMean_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [detStateOcc_zero, ← detPolicyV_optDetPolicy_eq_optV P r 0 s, ← detPolicyV_def, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (offlineValue_le_detPolicyV hpess 0 s) _) ENNReal.toReal_nonneg
  have hmain := sum_stateOcc_optV_sub_offlineValue_le_beta hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ
    hL_KH hκ hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear
    hbell 0
  have hκ0 : 0 ≤ κ := by linarith
  have hxi0 : 0 ≤ ξ := by linarith
  have hcs := betaSum_le_sqrt_mul_sqrt (P := P) (Vhat := Vhat) (N := N) (K := K) (ξ := ξ) hH hκ0
    hL_KH_pos.le hdHat_nn hmean_nn 0
  have hb1 : beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ 0 ≤ 12 * ((H : ℝ) ^ 2 * κ * L_KH +
      κ * L_KH * (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 + (H : ℝ) ^ 2) :=
    beta1_le hκ0 hL_KH_pos.le hxi0 hr hdHat_nn hdHat_sum hocc_ge hpess hV_mem
      hcrude 0
  have hb2 := beta2_le (N := N) (ξ := ξ) hH hK hdHat_nn hmean_nn hnear 0
  have hmid : κ * L_KH * (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 ≤
      (H : ℝ) ^ 2 * κ * L_KH := by
    rw [show κ * L_KH * (ξ / N) * Fintype.card S * Fintype.card A * (H : ℝ) ^ 3 =
      ((H : ℝ) ^ 2 * κ * L_KH) * ((H : ℝ) * Fintype.card S * Fintype.card A * ξ / N) by ring]
    exact mul_le_of_le_one_right (by positivity) hNxi
  have hb1_simp : beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ 0 ≤
      24 * (H : ℝ) ^ 2 * κ * L_KH + 12 * H ^ 2 := by linarith
  have hb1_nn :=
    beta1SqSum_nonneg P Vhat dHatStar meanDHat hκ0 hL_KH_pos.le hdHat_nn N ξ 0
  have hb2_nn := beta2SqSum_nonneg dHatStar meanDHat hH hdHat_nn hmean_nn K N ξ 0
  have hprod_le : beta1SqSum P Vhat dHatStar meanDHat κ L_KH N ξ 0 *
        beta2SqSum dHatStar meanDHat K N ξ 0 ≤
      49 * ((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) +
        25 * (2 * (H : ℝ) ^ 3 * Fintype.card S * Fintype.card A / K) := by
    have hm := (mul_le_mul hb1_simp hb2 hb2_nn (by positivity)).trans_eq (by ring :
      (24 * (H : ℝ) ^ 2 * κ * L_KH + 12 * H ^ 2) * (2 * H * Fintype.card S * Fintype.card A / K) =
        48 * ((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) +
          12 * (2 * (H : ℝ) ^ 3 * Fintype.card S * Fintype.card A / K))
    exact hm.trans (add_le_add (by gcongr; norm_num) (by gcongr; norm_num))
  have hterm2_le := sqrt_two_H3_SA_div_K_le hH hK hN hNKH hHSA hδ0 hδ1 hxi1 hκ
  rw [← hL_KH] at hterm2_le
  set XN : ℝ := (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N
  have hbeta_le : betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ 0 ≤
      17 * √((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) + 10 * XN := by
    have h1 : betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ 0 ≤
        7 * √((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) +
          5 * √(2 * (H : ℝ) ^ 3 * Fintype.card S * Fintype.card A / K) := by
      refine (hcs.trans_eq (Real.sqrt_mul hb1_nn _).symm).trans
        (((Real.sqrt_le_sqrt hprod_le).trans (sqrt_add_le_add_sqrt (by positivity)
          (by positivity))).trans_eq ?_)
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h2 := mul_le_mul_of_nonneg_left hterm2_le (by norm_num : (0 : ℝ) ≤ 5)
    have hXN_eq : 5 * (2 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N) = 10 * XN := by
      dsimp [XN]; ring
    linarith
  have hmul_b : 4 * √(8 * cb * cV1 + 1) * betaSum P Vhat dHatStar meanDHat κ L_KH K N ξ 0 ≤
      68 * √(8 * cb * cV1 + 1) *
          √((H : ℝ) ^ 3 * κ * Fintype.card S * Fintype.card A * L_KH / K) +
        40 * √(8 * cb * cV1 + 1) * XN :=
    (mul_le_mul_of_nonneg_left hbeta_le (by positivity)).trans_eq (by ring)
  dsimp only [Vhat] at hreg_le_gap hmul_b
  have h41 : 41 * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N = 41 * XN := by
    dsimp [XN]; ring
  have h40 : (40 * √(8 * cb * cV1 + 1) + 41) * (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ /
      N = 40 * √(8 * cb * cV1 + 1) * XN + 41 * XN := by dsimp [XN]; ring
  linarith

/-- Threshold form of `final_deterministic_regret_le`. -/
theorem final_deterministic_regret_of_thresholds
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1)
    (hocc_ge : ∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
      detOcc P ρ (optDetPolicy P r) h s a)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat Nhat r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
          (offlineValue Phat Nhat r αVar αLin h.succ))
    (hK_crude : ((4 * (16 * √(8 * cb * cV1 + 1))) ^ 2 + 8 * (64 * (√(cb * cV2) + cb))) *
        (H : ℝ) ^ 4 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH ≤ (K : ℝ))
    (hE_crude : E_bound ≤ 1 / (8 * (H : ℝ) ^ 2))
    (hN_crude : (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) ≤
      1 / (8 * (8 * √(8 * cb * cV1 + 1) + 41))) :
    policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
        detPolicyVInitial P r (offlinePolicy Phat Nhat r αVar αLin) ρ ≤
      68 * √(8 * cb * cV1 + 1) *
          √((H : ℝ) ^ 3 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ)) +
        64 * (√(cb * cV2) + cb) *
          (H : ℝ) ^ 2 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH / (K : ℝ) +
        4 * (H : ℝ) ^ 2 * E_bound +
        (40 * √(8 * cb * cV1 + 1) + 41) *
          (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) := by
  have ⟨_, hxi1⟩ := one_le_xi_of_params hHSA hδ0 hδ1 hc_xi hξ
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hSA_nn : 0 ≤ (Fintype.card S : ℝ) * Fintype.card A * ξ / N := by positivity
  have hNxi : (H : ℝ) * Fintype.card S * Fintype.card A * ξ / N ≤ 1 := by
    have h1 : (H : ℝ) * Fintype.card S * Fintype.card A * ξ / N ≤
        (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N := by
      have hm := mul_le_mul_of_nonneg_right (by nlinarith : (H : ℝ) ≤ (H : ℝ) ^ 2) hSA_nn
      linarith [show (H : ℝ) * Fintype.card S * Fintype.card A * ξ / N =
          (H : ℝ) * (Fintype.card S * Fintype.card A * ξ / N) by ring,
        show (H : ℝ) ^ 2 * Fintype.card S * Fintype.card A * ξ / N =
          (H : ℝ) ^ 2 * (Fintype.card S * Fintype.card A * ξ / N) by ring]
    have hC4 : (1 : ℝ) ≤ 8 * (8 * √(8 * cb * cV1 + 1) + 41) := by
      have := Real.sqrt_nonneg (8 * cb * cV1 + 1); linarith
    exact h1.trans (hN_crude.trans (div_le_one_of_le₀ hC4 (by positivity)))
  exact final_deterministic_regret_le hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ hL_KH hκ hcV1 hcV2
    hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear hbell hdHat_sum
    hV_mem hr hocc_ge hpess (fun j ↦ crude_suboptimality_le_one hH hK hN hNKH hHSA hδ0 hδ1 hc_xi hξ
      hL_KH hκ hcV1 hcV2 hcb hNhat hαVar hαLin hmean_nn hvar hdHat_nn hocc_le he_nn he_sum hnear
      hbell hdHat_sum hV_mem hK_crude hE_crude hN_crude j) hNxi

end CrudeAndFinalPipeline

end OccupancyPipeline

end ActiveRegretPipeline

end NonemptyAction

end MasterAnalysis

/-! ### 5. Joint non-vacuity `[Nontrivial]` witness -/

section Witness

private abbrev mrWitnessK0 : ℕ := 10 ^ 14

private def mrWitnessP : Fin 1 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0

private def mrWitnessRho : PMF (Fin 2) := PMF.pure 0

private def mrWitnessR : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0

private def mrWitnessXi0 : ℝ :=
  16 * (1 : ℝ) ^ 3 * 2 ^ 3 * 2 ^ 3 * Real.log ((1 * 2 * 2 : ℝ) / (1 / 2))

private def mrWitnessL0 : ℝ := Real.log (((mrWitnessK0 : ℝ) * 1) / (1 / 2))

private def mrWitnessD : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun h s a ↦ detOcc mrWitnessP mrWitnessRho (optDetPolicy mrWitnessP mrWitnessR) h s a

private def mrWitnessNhat : Fin 1 → Fin 2 → Fin 2 → ℕ :=
  fun h s a ↦
    lowerSampleBoundNat mrWitnessK0 mrWitnessK0 mrWitnessXi0 (1 / 2) 1 2 2 (mrWitnessD h s a)

private def mrWitnessPhat : Fin 1 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun h s a s' ↦ if 1 ≤ mrWitnessNhat h s a then (mrWitnessP h s a s').toReal else 0

private lemma mrWitnessXi0_bounds : 0 ≤ mrWitnessXi0 ∧ mrWitnessXi0 < 3100 := by
  have hlog_pos : 0 < Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) :=
    Real.log_pos (by norm_num)
  have hlog_lt : Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) < 3 := by
    rw [show (1 * 2 * 2 : ℝ) / (1 / 2) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  dsimp [mrWitnessXi0]
  exact ⟨by positivity, by nlinarith⟩

private lemma mrWitnessL0_bounds : 0 < mrWitnessL0 ∧ mrWitnessL0 < 35 := by
  have hpos : 0 < mrWitnessL0 := Real.log_pos (by dsimp [mrWitnessK0]; norm_num)
  have hlt : mrWitnessL0 < 35 := by
    have hl := Real.log_le_log (by dsimp [mrWitnessK0]; norm_num)
      (show ((mrWitnessK0 : ℝ) * 1) / (1 / 2) ≤ (2 : ℝ) ^ 50 by dsimp [mrWitnessK0]; norm_num)
    rw [Real.log_pow] at hl; dsimp [mrWitnessL0]; norm_num at hl; linarith [Real.log_two_lt_d9]
  exact ⟨hpos, hlt⟩

private lemma mrWitness_optDetPolicy :
    optDetPolicy mrWitnessP mrWitnessR 0 0 = 0 := by
  have hlast (s : Fin 2) : optV mrWitnessP mrWitnessR 1 s = 0 := optV_last mrWitnessP mrWitnessR s
  have hv1 : ∀ a : Fin 2, optQ mrWitnessP mrWitnessR 0 0 a = mrWitnessR 0 0 a := fun a ↦ by
    rw [optQ_apply, weightMean_def]
    change mrWitnessR 0 0 a + ∑ s' : Fin 2, ((mrWitnessP 0 0 a s').toReal *
      optV mrWitnessP mrWitnessR 1 s') = mrWitnessR 0 0 a
    simp [hlast]
  have h00 : optQ mrWitnessP mrWitnessR 0 0 0 = 1 := by simp [hv1, mrWitnessR]
  have h01 : optQ mrWitnessP mrWitnessR 0 0 1 = 0 := by simp [hv1, mrWitnessR]
  have hq := optQ_optDetPolicy_eq_optV mrWitnessP mrWitnessR 0 0
  have hv : optV mrWitnessP mrWitnessR (0 : Fin 1).castSucc 0 = 1 := by
    rw [optV_castSucc]; exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
      fin_cases a <;> simp [h00, h01])
      (h00 ▸ Finset.le_sup' (fun a ↦ optQ mrWitnessP mrWitnessR 0 0 a) (Finset.mem_univ 0))
  rw [hv] at hq; by_contra hne
  have h1 : optDetPolicy mrWitnessP mrWitnessR 0 0 = 1 :=
    Fin.ext (by have := (optDetPolicy mrWitnessP mrWitnessR 0 0).isLt; omega)
  rw [h1, h01] at hq; norm_num at hq

private lemma mrWitness_Nhat_00 : 1 ≤ mrWitnessNhat 0 0 0 := by
  have hd00 : mrWitnessD 0 0 0 = 1 := by
    dsimp [mrWitnessD]
    rw [detOcc_apply, ite_eq_left_iff.mpr (fun h ↦ absurd mrWitness_optDetPolicy.symm h),
      show (0 : Fin 1).castSucc = 0 from rfl, detStateOcc_zero]
    simp [mrWitnessRho, PMF.pure_apply]
  have hlog_lt : Real.log ((1 * 2 * 2 : ℝ) / (1 / 2)) < 3 := by
    rw [show (1 * 2 * 2 : ℝ) / (1 / 2) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hxi_lt : mrWitnessXi0 < 3100 := mrWitnessXi0_bounds.2
  dsimp [mrWitnessNhat]
  rw [lowerSampleBoundNat_def, Nat.le_floor_iff (lowerSampleBoundReal_nonneg _ _ _ _ _ _ _ _),
    lowerSampleBoundReal_def, le_max_iff]
  left; rw [hd00, show (mrWitnessK0 : ℝ) * mrWitnessXi0 / (8 * mrWitnessK0) = mrWitnessXi0 / 8
    by field_simp [(by norm_num : (mrWitnessK0 : ℝ) ≠ 0)],
    show (mrWitnessK0 : ℝ) = 10 ^ 14 by norm_num]
  norm_num; linarith

private lemma mrWitness_Nhat_11 : mrWitnessNhat 0 1 1 = 0 := by
  have hd11 : mrWitnessD 0 1 1 = 0 := by
    dsimp [mrWitnessD]; rw [detOcc_apply]; split_ifs <;>
      simp [show (0 : Fin 1).castSucc = 0 from rfl, detStateOcc_zero, mrWitnessRho, PMF.pure_apply]
  have hxi_nn : 0 ≤ mrWitnessXi0 := mrWitnessXi0_bounds.1
  dsimp [mrWitnessNhat]
  rw [lowerSampleBoundNat_def, Nat.floor_eq_zero, lowerSampleBoundReal_def, hd11]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have hneg : (mrWitnessK0 : ℝ) / 4 * 0 - mrWitnessK0 * mrWitnessXi0 / (8 * mrWitnessK0) -
      3 * Real.log ((1 * 2 * 2 : ℝ) / (1 / 2 : ℝ)) ≤ 0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < (1 * 2 * 2 : ℝ) / (1 / 2 : ℝ))
    rw [show (mrWitnessK0 : ℝ) * mrWitnessXi0 / (8 * mrWitnessK0) = mrWitnessXi0 / 8
      by field_simp [(by norm_num : (mrWitnessK0 : ℝ) ≠ 0)]]
    linarith
  rw [max_eq_right hneg]; exact zero_lt_one

/-- Joint `[Nontrivial]` witness instantiating all hypotheses of
`final_deterministic_regret_of_thresholds` on `S = Fin 2`, `A = Fin 2`, `H = 1`, `K = N = 10^14`. -/
theorem exists_nontrivial_masterRegret_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : Nonempty A) (H K N : ℕ) (P : Fin H → S → A → PMF S) (ρ : PMF S)
      (r : Fin H → S → A → ℝ) (Phat : Fin H → S → A → S → ℝ) (Nhat : Fin H → S → A → ℕ)
      (meanDHat dHatStar e : Fin H → S → A → ℝ)
      (δ c_xi ξ L_KH κ cV1 cV2 cb αVar αLin E_bound : ℝ),
      1 ≤ H ∧ 1 ≤ K ∧ 1 ≤ N ∧ N ≤ K * H ∧ 2 ≤ H * Fintype.card S * Fintype.card A ∧
      0 < δ ∧ δ < 1 ∧ 16 ≤ c_xi ∧
      ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
        Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ∧
      L_KH = Real.log ((K * H : ℝ) / δ) ∧ 1 ≤ κ ∧ 0 ≤ cV1 ∧ 0 ≤ cV2 ∧ 1 ≤ cb ∧
      (∀ h s a, Nhat h s a = lowerSampleBoundNat K N ξ δ H
        (Fintype.card S) (Fintype.card A) (meanDHat h s a)) ∧
      αVar = cb * κ * L_KH ∧ αLin = cb * κ * (H : ℝ) * L_KH ∧
      (∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) ∧ (∀ h s a, 0 ≤ dHatStar h s a) ∧
      (∀ h : Fin H, ∑ s : S, ∑ a : A, dHatStar h s a ≤ 1) ∧ (∀ h s a, 0 ≤ meanDHat h s a) ∧
      (∀ h s a, detOcc P ρ (optDetPolicy P r) h s a ≤
        2 * dHatStar h s a + 2 * e h s a + ξ / (4 * (N : ℝ))) ∧
      (∀ h s a, (1 / 2 : ℝ) * dHatStar h s a - ξ / (4 * (N : ℝ)) ≤
        detOcc P ρ (optDetPolicy P r) h s a) ∧
      (∀ h s a, 0 ≤ e h s a) ∧ (∀ h, ∑ s : S, ∑ a : A, e h s a ≤ E_bound) ∧
      ((∑ h : Fin H, ∑ s : S, ∑ a : A, (1 / ((K : ℝ) * (H : ℝ)) + dHatStar h s a) /
          (1 / ((K : ℝ) * (H : ℝ)) + meanDHat h s a)) ≤
        2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) ∧
      ((∀ (h : Fin H) (s : S), offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
          r h s (offlinePolicy Phat Nhat r αVar αLin h s) + weightMean
            (fun s' ↦ (P h s (offlinePolicy Phat Nhat r αVar αLin h s) s').toReal)
            (offlineValue Phat Nhat r αVar αLin h.succ)) ∧
        (∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) + weightMean
            (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
            (offlineValue Phat Nhat r αVar αLin h.succ) -
          offlineValue Phat Nhat r αVar αLin h.castSucc s ≤
          2 * offlinePenalty Phat Nhat r αVar αLin h s (optDetPolicy P r h s)) ∧
        (∀ (h : Fin H) (s : S) (a : A), 1 ≤ Nhat h s a →
          weightVariance (Phat h s a) (offlineValue Phat Nhat r αVar αLin h.succ) ≤
            cV1 * weightVariance (fun s' ↦ (P h s a s').toReal)
              (offlineValue Phat Nhat r αVar αLin h.succ) +
              cV2 * (H : ℝ) ^ 2 * κ * L_KH / (Nhat h s a : ℝ)) ∧
        (∀ (j : Fin (H + 1)) (s : S), 0 ≤ offlineValue Phat Nhat r αVar αLin j s ∧
          offlineValue Phat Nhat r αVar αLin j s ≤ (H : ℝ))) ∧
      (((4 * (16 * √(8 * cb * cV1 + 1))) ^ 2 + 8 * (64 * (√(cb * cV2) + cb))) *
          (H : ℝ) ^ 4 * κ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * L_KH ≤ (K : ℝ) ∧
        E_bound ≤ 1 / (8 * (H : ℝ) ^ 2) ∧
        (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (N : ℝ) ≤
          1 / (8 * (8 * √(8 * cb * cV1 + 1) + 41))) ∧
      ∃ (h0 : Fin H) (s₀ s₁ : S) (a₀ a₁ : A),
        s₀ ≠ s₁ ∧ a₀ ≠ a₁ ∧ 1 ≤ Nhat h0 s₀ a₀ ∧ Nhat h0 s₁ a₁ = 0 := by
  have ⟨hL0_pos, hL0_lt⟩ := mrWitnessL0_bounds
  have ⟨hξ0_nn, hξ0_lt⟩ := mrWitnessXi0_bounds
  have hd_nn (h s a) : 0 ≤ mrWitnessD h s a := by
    dsimp [mrWitnessD]; rw [detOcc_def]; exact occ_nonneg _ _ _ _ _ _
  have hd_sum (h : Fin 1) : ∑ s : Fin 2, ∑ a : Fin 2, mrWitnessD h s a ≤ 1 := by
    dsimp [mrWitnessD]; simp_rw [detOcc_def, sum_occ_eq_one]; exact le_rfl
  have hPhat_val (h s a) : (mrWitnessNhat h s a = 0 → ∀ s', mrWitnessPhat h s a s' = 0) ∧
      (1 ≤ mrWitnessNhat h s a → (∀ s', 0 ≤ mrWitnessPhat h s a s') ∧
        ∑ s', mrWitnessPhat h s a s' = 1) :=
    ⟨fun hm0 s' ↦ by dsimp [mrWitnessPhat]; simp [hm0], fun hm1 ↦
      ⟨fun s' ↦ by dsimp [mrWitnessPhat]; simp [hm1, ENNReal.toReal_nonneg],
       by dsimp [mrWitnessPhat]; simp [hm1, PMF.sum_toReal_eq_one]⟩⟩
  have hr_bd (h s a) : 0 ≤ mrWitnessR h s a ∧ mrWitnessR h s a ≤ 1 := by
    dsimp [mrWitnessR]; split_ifs <;> constructor <;> norm_num
  have hLin_nn : 0 ≤ 10 * 1 * 1 * mrWitnessL0 := mul_nonneg (by positivity) hL0_pos.le
  have hV_mem (j : Fin (1 + 1)) (s : Fin 2) :
      0 ≤ offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR (10 * 1 * mrWitnessL0)
          (10 * 1 * 1 * mrWitnessL0) j s ∧
        offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR (10 * 1 * mrWitnessL0)
          (10 * 1 * 1 * mrWitnessL0) j s ≤ ((1 : ℕ) : ℝ) :=
    ⟨offlineValue_nonneg _ _ _ _ _ j s,
     offlineValue_le_horizon (αVar := 10 * 1 * mrWitnessL0) hr_bd hLin_nn hPhat_val j s⟩
  have hconc (h s a) (hm1 : 1 ≤ mrWitnessNhat h s a) :
      |weightMean (mrWitnessPhat h s a) (offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR
          (10 * 1 * mrWitnessL0) (10 * 1 * 1 * mrWitnessL0) h.succ) -
        weightMean (fun s' ↦ (mrWitnessP h s a s').toReal)
          (offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR
            (10 * 1 * mrWitnessL0) (10 * 1 * 1 * mrWitnessL0) h.succ)| ≤
      √((10 * 1 * mrWitnessL0) / (mrWitnessNhat h s a : ℝ) *
          weightVariance (mrWitnessPhat h s a)
            (offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR
              (10 * 1 * mrWitnessL0) (10 * 1 * 1 * mrWitnessL0) h.succ)) +
        (10 * 1 * 1 * mrWitnessL0) / (mrWitnessNhat h s a : ℝ) := by
    have : mrWitnessPhat h s a = fun s' ↦ (mrWitnessP h s a s').toReal := by
      ext s'; dsimp [mrWitnessPhat]; simp [hm1]
    rw [this, sub_self, abs_zero]
    have := weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR
        (10 * 1 * mrWitnessL0) (10 * 1 * 1 * mrWitnessL0) h.succ)
      (w := fun s' ↦ (mrWitnessP h s a s').toReal)
    exact add_nonneg (Real.sqrt_nonneg _)
      (div_nonneg hLin_nn (Nat.cast_nonneg _))
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    1, mrWitnessK0, mrWitnessK0, mrWitnessP, mrWitnessRho, mrWitnessR, mrWitnessPhat,
    mrWitnessNhat, mrWitnessD, mrWitnessD, fun _ _ _ ↦ 0, 1 / 2, 16, mrWitnessXi0, mrWitnessL0,
    1, 2, 5, 10, 10 * 1 * mrWitnessL0, 10 * 1 * 1 * mrWitnessL0, 0, le_rfl, by decide,
    by decide, le_rfl, by decide, by norm_num, by norm_num, le_rfl, by simp [mrWitnessXi0],
    by simp [mrWitnessL0], le_rfl, by norm_num, by norm_num, by norm_num, fun _ _ _ ↦ rfl, rfl,
    by simp, hr_bd, hd_nn, hd_sum, hd_nn,
    (fun h s a ↦ by
      dsimp only [mrWitnessD] at hd_nn ⊢
      linarith [hd_nn h s a, div_nonneg hξ0_nn (by positivity : (0 : ℝ) ≤ 4 * mrWitnessK0)]),
    (fun h s a ↦ by
      dsimp only [mrWitnessD] at hd_nn ⊢
      linarith [hd_nn h s a, div_nonneg hξ0_nn (by positivity : (0 : ℝ) ≤ 4 * mrWitnessK0)]),
    fun _ _ _ ↦ le_rfl, fun _ ↦ by simp, ?_, ⟨?_, ?_, ?_, hV_mem⟩, ⟨?_, ?_, ?_⟩,
    ⟨0, 0, 1, 0, 1, by decide, by decide, mrWitness_Nhat_00, mrWitness_Nhat_11⟩⟩
  · simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
    have hterm (h : Fin 1) (s a : Fin 2) :
        (1 / ((mrWitnessK0 : ℝ) * 1) + mrWitnessD h s a) /
          (1 / ((mrWitnessK0 : ℝ) * 1) + mrWitnessD h s a) = 1 :=
      div_self (add_pos_of_pos_of_nonneg (one_div_pos.mpr (by norm_num)) (hd_nn h s a)).ne'
    simp_rw [hterm]; norm_num
  · exact fun h s ↦ offlineValue_le_bellman_offlinePolicy (hr_bd h) (hPhat_val h)
      (fun s' ↦ hV_mem h.succ s') (hconc h) s
  · exact fun h s ↦ bellman_sub_offlineValue_le_two_mul_offlinePenalty (hr_bd h) (hPhat_val h)
      (fun s' ↦ hV_mem h.succ s') (hconc h) s (optDetPolicy mrWitnessP mrWitnessR h s)
  · intro h s a hm1
    have : mrWitnessPhat h s a = fun s' ↦ (mrWitnessP h s a s').toReal := by
      ext s'; dsimp [mrWitnessPhat]; simp [hm1]
    rw [this]
    have hv := weightVariance_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (offlineValue mrWitnessPhat mrWitnessNhat mrWitnessR
        (10 * 1 * mrWitnessL0) (10 * 1 * 1 * mrWitnessL0) h.succ)
      (w := fun s' ↦ (mrWitnessP h s a s').toReal)
    have hrem : 0 ≤ 5 * ((1 : ℕ) : ℝ) ^ 2 * 1 * mrWitnessL0 / (mrWitnessNhat h s a : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) hL0_pos.le) (Nat.cast_nonneg _)
    exact (le_mul_of_one_le_left hv (by norm_num)).trans (le_add_of_nonneg_right hrem)
  · have hsqrt161 : √(8 * 10 * 2 + 1) ≤ 13 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt50 : √(10 * 5) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq1 : (4 * (16 * √(8 * 10 * 2 + 1))) ^ 2 ≤ (4 * (16 * 13)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hK_eq : (mrWitnessK0 : ℝ) = 10 ^ 14 := by norm_num
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, one_pow, mul_one]; nlinarith
  · norm_num
  · have hsqrt161 : √(8 * 10 * 2 + 1) ≤ 13 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hinv : 1 / (8 * (8 * 13 + 41) : ℝ) ≤ 1 / (8 * (8 * √(8 * 10 * 2 + 1) + 41)) :=
      one_div_le_one_div_of_le (by have := Real.sqrt_nonneg (8 * 10 * 2 + 1); positivity)
        (by linarith)
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul]
    rw [show (mrWitnessK0 : ℝ) = 10 ^ 14 by norm_num]
    exact (by linarith : (2 : ℝ) * 2 * mrWitnessXi0 / 10 ^ 14 ≤
      1 / (8 * (8 * 13 + 41) : ℝ)).trans hinv

end Witness

end Papers.arxiv_2304_07278
