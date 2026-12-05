module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.PDE.IntervalNeumann.ResolventSpectral
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Papers.arxiv_2302_02582.Defs
public import Papers.arxiv_2302_02582.SteadyStateOperator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_02582.SteadyStateNonexistence
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Existence of Positive Non-Constant Stationary Solutions (§3.3.2)

This module formalizes §3.3.2 (`main.tex` lines 590–679: Lemma 6 and Theorem 7 / `\label{20}`)
of Subrata Dey, S Ghorai, and Malay Banerjee, *Analytical detection of stationary and dynamic
patterns in a prey-predator model with reproductive Allee effect in prey growth*
(`arXiv:2302.02582v1`), building on `SteadyStateOperator`.

## Main declarations

* Lemma 6 (Leray–Schauder local index): `leraySchauderIndex_steadyStateCompactMap_eq`,
  `leraySchauderIndex_steadyStateCompactMap_of_pos_det`,
  `lemma6_missing_mode_zero_counterexample`.
* Dispersion roots `(19)`–`(20)` & repaired Theorem 7: `dispersionRoot_order_and_roots`,
  `dispersionH_neg_iff_mem_Icc`, `homotopyStartDiffusion`,
  `exists_nonconstant_positive_neumannSteadyState`,
  `three_interiorEquilibria_turing_counterexample`, `energy_persistence_lemma`,
  `theorem7_joint_nonvacuity_witness`.
-/

public section

open Filter MeasureTheory Metric Real Set Topology intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 3. Lemma 6 (Leray–Schauder Local Index) -/

private lemma sign_prod_eq_neg_one_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (SignType.sign (∏ i ∈ s, f i) : ℤ) = (-1 : ℤ) ^ (s.filter fun i ↦ f i < 0).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_cons_self a s)
    rw [Finset.prod_cons, sign_mul, SignType.coe_mul,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi), Finset.filter_cons]
    rcases lt_or_gt_of_ne ha_ne with h | h
    · simp [sign_neg h, h, pow_succ']
    · simp [sign_pos h, h.not_gt]

private lemma dispersionH_pos_large (a10 a01 b10 b01 d L : ℝ) (hd : 0 < d) (hL : 0 < L) :
    ∃ N₀ : ℕ, ∀ j : ℕ, N₀ ≤ j → 0 < dispersionH a10 a01 b10 b01 (neumannEigenvalue L j) d := by
  set B : ℝ := max (|d * a10 + b01| + |a10 * b01 - a01 * b10| + 1) d
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / Real.pi * Real.sqrt (B / d))
  refine ⟨N₀, fun j hj ↦ ?_⟩
  have hk_gt : B / d < neumannEigenvalue L j := by
    have hj_gt : L / Real.pi * Real.sqrt (B / d) < j := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hj)
    have hsq : Real.sqrt (B / d) < (j : ℝ) * Real.pi / L := by
      rw [lt_div_iff₀ hL]
      calc Real.sqrt (B / d) * L = Real.pi * (L / Real.pi * Real.sqrt (B / d)) := by
            field_simp [Real.pi_pos.ne']
        _ < Real.pi * j := mul_lt_mul_of_pos_left hj_gt Real.pi_pos
        _ = (j : ℝ) * Real.pi := mul_comm _ _
    have hs := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (le_trans hd.le (le_max_right _ _)) hd.le),
      ← neumannEigenvalue_apply] at hs
  set k := neumannEigenvalue L j
  have hk1 : 1 < k := (one_le_div hd |>.mpr (le_max_right _ _)).trans_lt hk_gt
  have hB1 : |d * a10 + b01| + |a10 * b01 - a01 * b10| + 1 ≤ d * k := by
    have := (mul_lt_mul_of_pos_left hk_gt hd).le
    rw [mul_div_cancel₀ _ hd.ne'] at this; exact (le_max_left _ _).trans this
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (d * a10 + b01)) (zero_le_one.trans hk1.le)
  have hnum : 0 < d * k ^ 2 - k * (d * a10 + b01) + (a10 * b01 - a01 * b10) := by
    nlinarith [h1, hB1, hk1, abs_nonneg (a10 * b01 - a01 * b10),
      neg_abs_le (a10 * b01 - a01 * b10)]
  rw [dispersionH_apply]; exact mul_pos (inv_pos.mpr hd) hnum

/-- **Lemma 6** (`main.tex`, lines 611–613, including mode `j = 0` at `D = det J(E_*) ≠ 0`
as in `main.tex`, line 607): for `0 < α, β, d, L` and interior equilibrium `(u_*, v_*)`, if
`dispersionH a10 a01 b10 b01 (neumannEigenvalue L j) d ≠ 0` for every `j : ℕ`, then for all
sufficiently small `r > 0`, the local Leray–Schauder index of `steadyStateCompactMap ... 1 d` at
`constSteadyState L u_* v_*` equals `(-1 : ℤ) ^ ξ`, where `ξ` counts the modes `j : ℕ` with
`dispersionH ... (k_j) d < 0`. -/
theorem leraySchauderIndex_steadyStateCompactMap_eq (σ η α β γ d L uStar vStar : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hH : ∀ j : ℕ,
      let J := equilibriumJacobian σ η α β γ uStar vStar
      dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L j) d ≠ 0) :
    ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
      Metric.ball (constSteadyState L uStar vStar) r ⊆ positiveSteadyStateCone L ∧
      (∀ W ∈ Metric.closedBall (constSteadyState L uStar vStar) r,
        steadyStateCompactMap σ η α β γ 1 d L hα hβ hL W = W →
          W = constSteadyState L uStar vStar) ∧
      Dynamics.IsCompactAdmissibleOn (steadyStateCompactMap σ η α β γ 1 d L hα hβ hL)
        (Metric.ball (constSteadyState L uStar vStar) r) ∧
      ∃ N₀ : ℕ,
        (∀ j : ℕ, N₀ ≤ j →
          0 < dispersionH
            (equilibriumJacobian σ η α β γ uStar vStar 0 0)
            (equilibriumJacobian σ η α β γ uStar vStar 0 1)
            (equilibriumJacobian σ η α β γ uStar vStar 1 0)
            (equilibriumJacobian σ η α β γ uStar vStar 1 1)
            (neumannEigenvalue L j) d) ∧
        Dynamics.leraySchauderIndex (steadyStateCompactMap σ η α β γ 1 d L hα hβ hL)
            (Metric.ball (constSteadyState L uStar vStar) r) =
          (-1 : ℤ) ^ ((Finset.range (N₀ + 1)).filter fun j ↦
            dispersionH
              (equilibriumJacobian σ η α β γ uStar vStar 0 0)
              (equilibriumJacobian σ η α β γ uStar vStar 0 1)
              (equilibriumJacobian σ η α β γ uStar vStar 1 0)
              (equilibriumJacobian σ η α β γ uStar vStar 1 1)
              (neumannEigenvalue L j) d < 0).card := by
  let J := equilibriumJacobian σ η α β γ uStar vStar
  have hdet : ∀ j : ℕ, 1 * d * neumannEigenvalue L j ^ 2 -
      (d * J 0 0 + 1 * J 1 1) * neumannEigenvalue L j + J.det ≠ 0 := fun j hj ↦ hH j <| by
    rw [dispersionH_apply, ← Matrix.det_fin_two]
    rw [show d * neumannEigenvalue L j ^ 2 - neumannEigenvalue L j * (d * J 0 0 + J 1 1) +
        J.det = 0 by linarith, mul_zero]
  obtain ⟨r₁, hr₁_pos, hmain⟩ :=
    steadyStateLinearMap_index_sign_det σ η α β γ 1 d L uStar vStar hα hβ one_pos hd hL heq hdet
  obtain ⟨N₁, hN₁⟩ := dispersionH_pos_large (J 0 0) (J 0 1) (J 1 0) (J 1 1) d L hd hL
  obtain ⟨N₂, hN₂⟩ := steadyStateLinearMap_norm_rem_lt 1 d L hL J; let N := max N₁ N₂
  refine ⟨r₁, hr₁_pos, fun r hr ↦ ?_⟩; obtain ⟨hsub, huniq, hadm, hsign⟩ := hmain r hr
  refine ⟨hsub, huniq, hadm, N, fun j hj ↦ hN₁ j ((le_max_left _ _).trans hj), ?_⟩
  let f : ℕ → ℝ := fun j ↦
    (1 * d * neumannEigenvalue L j ^ 2 -
      (d * J 0 0 + 1 * J 1 1) * neumannEigenvalue L j + J.det) /
      (1 * d * (1 + neumannEigenvalue L j) ^ 2)
  have hf_ne : ∀ j ∈ Finset.range (N + 1), f j ≠ 0 := fun j _ ↦
    div_ne_zero (hdet j) (by have := neumannEigenvalue_nonneg L j; positivity)
  have hf_lt : ∀ j : ℕ, f j < 0 ↔
      dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L j) d < 0 := fun j ↦ by
    have h1k_ne : 1 + neumannEigenvalue L j ≠ 0 := by linarith [neumannEigenvalue_nonneg L j]
    have h1k : 0 < (1 + neumannEigenvalue L j) ^ 2 := sq_pos_of_ne_zero h1k_ne
    rw [show dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L j) d =
        (1 + neumannEigenvalue L j) ^ 2 * f j by
      rw [dispersionH_apply]; dsimp [f]; rw [Matrix.det_fin_two]
      field_simp [hd.ne', h1k_ne] ]
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg h1k h,
      fun h ↦ (mul_neg_iff.mp h).elim (fun h' ↦ h'.2) (fun h' ↦ absurd h1k h'.1.not_gt)⟩
  rw [hsign N (hN₂ N (le_max_right _ _))]
  change (SignType.sign (∏ j ∈ Finset.range (N + 1), f j) : ℤ) = _
  rw [sign_prod_eq_neg_one_pow (Finset.range (N + 1)) f hf_ne]
  dsimp only [J] at hf_lt; congr 2; ext j; simp only [Finset.mem_filter, hf_lt]

/-- Variant of Lemma 6 for general `(d₁, d₂)` and strictly positive dispersion across all modes
`j ≥ 0` (used at `τ = 0` in Theorem 7): index equals `(-1) ^ 0 = 1`. -/
theorem leraySchauderIndex_steadyStateCompactMap_of_pos_det (σ η α β γ d₁ d₂ L uStar vStar : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hL : 0 < L)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hpos : ∀ j : ℕ,
      let J := equilibriumJacobian σ η α β γ uStar vStar
      0 < d₁ * d₂ * neumannEigenvalue L j ^ 2 -
        (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j + J.det) :
    ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
      Metric.ball (constSteadyState L uStar vStar) r ⊆ positiveSteadyStateCone L ∧
      (∀ W ∈ Metric.closedBall (constSteadyState L uStar vStar) r,
        steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W = W →
          W = constSteadyState L uStar vStar) ∧
      Dynamics.IsCompactAdmissibleOn (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
        (Metric.ball (constSteadyState L uStar vStar) r) ∧
      Dynamics.leraySchauderIndex (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
          (Metric.ball (constSteadyState L uStar vStar) r) = 1 := by
  obtain ⟨r₁, hr₁_pos, hmain⟩ := steadyStateLinearMap_index_sign_det σ η α β γ d₁ d₂ L uStar vStar
    hα hβ hd₁ hd₂ hL heq (fun j ↦ (hpos j).ne')
  obtain ⟨N, hN⟩ := steadyStateLinearMap_norm_rem_lt d₁ d₂ L hL
    (equilibriumJacobian σ η α β γ uStar vStar)
  refine ⟨r₁, hr₁_pos, fun r hr ↦ ?_⟩; obtain ⟨hsub, huniq, hadm, hsign⟩ := hmain r hr
  refine ⟨hsub, huniq, hadm, (hsign N (hN N le_rfl)).trans ?_⟩
  have hprod_pos : 0 < ∏ j ∈ Finset.range (N + 1),
      let J := equilibriumJacobian σ η α β γ uStar vStar
      (d₁ * d₂ * neumannEigenvalue L j ^ 2 -
        (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j + J.det) /
        (d₁ * d₂ * (1 + neumannEigenvalue L j) ^ 2) :=
    Finset.prod_pos fun j _ ↦ div_pos (hpos j)
      (by have : 0 ≤ neumannEigenvalue L j := neumannEigenvalue_nonneg L j; positivity)
  rw [sign_pos hprod_pos]; rfl

/-! ### 4. Dispersion Roots `(19)`–`(20)`, Repaired Theorem 7, and Joint Witness -/

/-- Under `(19)` (`main.tex`, line 616: `0 < a10, 0 < D, 2 √(d D) < d a10 + b01`), the dispersion
roots `(19)`–`(20)` satisfy `0 < k_- < k_+`, annihilate `dispersionH`, and give the factorization
`dispersionH a10 a01 b10 b01 k d = (k - k_-) * (k - k_+)`. -/
theorem dispersionRoot_order_and_roots {a10 a01 b10 b01 d : ℝ} (hd : 0 < d)
    (hD : 0 < a10 * b01 - a01 * b10)
    (hhyp : 2 * Real.sqrt (d * (a10 * b01 - a01 * b10)) < d * a10 + b01) :
    0 < dispersionRootMinus a10 a01 b10 b01 d ∧
      dispersionRootMinus a10 a01 b10 b01 d < dispersionRootPlus a10 a01 b10 b01 d ∧
      dispersionH a10 a01 b10 b01 (dispersionRootMinus a10 a01 b10 b01 d) d = 0 ∧
      dispersionH a10 a01 b10 b01 (dispersionRootPlus a10 a01 b10 b01 d) d = 0 ∧
      ∀ k : ℝ, dispersionH a10 a01 b10 b01 k d =
        (k - dispersionRootMinus a10 a01 b10 b01 d) *
          (k - dispersionRootPlus a10 a01 b10 b01 d) := by
  set D := a10 * b01 - a01 * b10; set B := d * a10 + b01; set Δ := B ^ 2 - 4 * d * D
  have hB_pos : 0 < B := lt_of_le_of_lt (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hhyp
  have hsq_lt : 4 * d * D < B ^ 2 := by
    have h1 := pow_lt_pow_left₀ hhyp (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (mul_pos hd hD).le] at h1; linarith
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hs_lt_B : Real.sqrt Δ < B :=
    (Real.sqrt_lt_sqrt hΔ_pos.le (by dsimp [Δ]; nlinarith [mul_pos hd hD])).trans_eq
      (Real.sqrt_sq hB_pos.le)
  have hfac : ∀ k : ℝ, dispersionH a10 a01 b10 b01 k d =
      (k - dispersionRootMinus a10 a01 b10 b01 d) *
        (k - dispersionRootPlus a10 a01 b10 b01 d) := fun k ↦ by
    rw [dispersionH_apply, dispersionRootMinus_def, dispersionRootPlus_def]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    change _ = (k - (B - Real.sqrt Δ) / (2 * d)) * (k - (B + Real.sqrt Δ) / (2 * d))
    have h1 : (k - (B - Real.sqrt Δ) / (2 * d)) * (k - (B + Real.sqrt Δ) / (2 * d)) =
        d⁻¹ * (d * k ^ 2 - k * B + (B ^ 2 - Real.sqrt Δ ^ 2) / (4 * d)) := by
      field_simp [hd.ne']; ring
    rw [h1, hsq]; dsimp [Δ, B, D]; field_simp [hd.ne']; ring
  refine ⟨?_, ?_, by rw [hfac]; ring, by rw [hfac]; ring, hfac⟩
  · rw [dispersionRootMinus_def]; exact div_pos (by linarith) (by positivity)
  · rw [dispersionRootMinus_def, dispersionRootPlus_def,
      div_lt_div_iff_of_pos_right (by positivity)]
    have hrt : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    change B - Real.sqrt Δ < B + Real.sqrt Δ; linarith

/-- Under `(19)` and `(20)` (`k_{n₁} < k_- < k_{n₁+1}` and `k_{n₂} < k_+ < k_{n₂+1}`),
`dispersionH ... (k_j) d < 0 ↔ n₁ + 1 ≤ j ∧ j ≤ n₂`, and `dispersionH ... (k_j) d ≠ 0`
for every `j : ℕ`. -/
theorem dispersionH_neg_iff_mem_Icc {a10 a01 b10 b01 d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (hD : 0 < a10 * b01 - a01 * b10)
    (hhyp : 2 * Real.sqrt (d * (a10 * b01 - a01 * b10)) < d * a10 + b01)
    {n₁ n₂ : ℕ}
    (h1 : neumannEigenvalue L n₁ < dispersionRootMinus a10 a01 b10 b01 d ∧
      dispersionRootMinus a10 a01 b10 b01 d < neumannEigenvalue L (n₁ + 1))
    (h2 : neumannEigenvalue L n₂ < dispersionRootPlus a10 a01 b10 b01 d ∧
      dispersionRootPlus a10 a01 b10 b01 d < neumannEigenvalue L (n₂ + 1)) :
    (∀ j : ℕ, dispersionH a10 a01 b10 b01 (neumannEigenvalue L j) d ≠ 0) ∧
      ∀ j : ℕ, (dispersionH a10 a01 b10 b01 (neumannEigenvalue L j) d < 0 ↔
        n₁ + 1 ≤ j ∧ j ≤ n₂) := by
  obtain ⟨_, hlt, _, _, hfac⟩ := dispersionRoot_order_and_roots hd hD hhyp
  have hmono : StrictMono (fun j : ℕ ↦ neumannEigenvalue L j) := fun i j hij ↦ by
    simp only [neumannEigenvalue_apply]; exact pow_lt_pow_left₀ (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hL) (by positivity) two_ne_zero
  have hmem : ∀ j : ℕ, (dispersionRootMinus a10 a01 b10 b01 d < neumannEigenvalue L j ∧
        neumannEigenvalue L j < dispersionRootPlus a10 a01 b10 b01 d) ↔
      n₁ + 1 ≤ j ∧ j ≤ n₂ := fun j ↦ by
    refine ⟨fun ⟨hjm, hjp⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hj1, hj2⟩ ↦ ⟨h1.2.trans_le (hmono.monotone hj1), (hmono.monotone hj2).trans_lt h2.1⟩⟩
    · by_contra hle; exact ((hmono.le_iff_le.mpr (by omega)).trans_lt h1.1).not_gt hjm
    · by_contra hgt; exact ((hmono.le_iff_le.mpr (by omega)).trans_lt' h2.2).not_gt hjp
  have hne : ∀ j : ℕ, dispersionH a10 a01 b10 b01 (neumannEigenvalue L j) d ≠ 0 := fun j hj ↦ by
    rw [hfac] at hj; rcases mul_eq_zero.mp hj with h | h <;> have hk := sub_eq_zero.mp h
    · rcases le_or_gt j n₁ with h' | h' <;> linarith [hmono.monotone h', h1.1, h1.2]
    · rcases le_or_gt j n₂ with h' | h' <;> linarith [hmono.monotone h', h2.1, h2.2]
  refine ⟨hne, fun j ↦ ?_⟩; rw [hfac, mul_neg_iff, ← hmem j]
  exact ⟨fun h ↦ h.elim (fun ⟨h1', h2'⟩ ↦ ⟨sub_pos.mp h1', sub_neg.mp h2'⟩)
      (fun ⟨h1', h2'⟩ ↦ by linarith),
    fun ⟨hm, hp⟩ ↦ Or.inl ⟨sub_pos.mpr hm, sub_neg.mpr hp⟩⟩

private lemma neumannEigenvalue_gt_of_le {L : ℝ} (hL : 0 < L) {n j : ℕ} (hn : 1 ≤ n)
    (hnj : n ≤ j) : ((n : ℝ) * 3 / L) ^ 2 < neumannEigenvalue L j := by
  rw [neumannEigenvalue_apply]; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hj1 : (n : ℝ) ≤ j := by exact_mod_cast hnj
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by nlinarith [Real.pi_gt_three]) hL)
    (by positivity) two_ne_zero

private lemma cex_E2_data :
    let J := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 10) (24 / 25)
    IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 10, 24 / 25) ∧
      J 0 0 = 2 ∧ J 0 1 = -7 / 22 ∧ J 1 0 = 8 / 5 ∧ J 1 1 = -4 / 11 :=
  ⟨by rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
      norm_num,
   by simp [equilibriumJacobian_def]; norm_num⟩

/-- **Counterexample showing mode `j = 0` cannot be omitted in Lemma 6** (`main.tex`, line 612):
at `σ = 10, η = 1 / 2, α = 9 / 110, β = 5 / 22, γ = 2`, `(u_*, v_*) = (3 / 10, 24 / 25)` is an
interior equilibrium with `J 0 0 = 2` and `det J(E_*) = -12 / 55 < 0`. With `d = 11, L = 1`, mode
`j = 0` gives `dispersionH ... < 0` while every `j ≥ 1` gives `dispersionH ... > 0`, so the true
local Leray–Schauder index is `-1` rather than `(-1) ^ 0 = 1`. -/
theorem lemma6_missing_mode_zero_counterexample :
    let σ : ℝ := 10; let η : ℝ := 1 / 2; let α : ℝ := 9 / 110; let β : ℝ := 5 / 22
    let γ : ℝ := 2; let uStar : ℝ := 3 / 10; let vStar : ℝ := 24 / 25
    let d : ℝ := 11; let L : ℝ := 1; let J := equilibriumJacobian σ η α β γ uStar vStar
    IsInteriorEquilibrium σ η α β γ (uStar, vStar) ∧
      J 0 0 = 2 ∧ J.det = -12 / 55 ∧
      dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L 0) d < 0 ∧
      (∀ j : ℕ, 1 ≤ j →
        0 < dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L j) d) ∧
      ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap σ η α β γ 1 d L (by norm_num) (by norm_num) one_pos)
          (Metric.ball (constSteadyState L uStar vStar) r) = -1 ∧
        ∀ N : ℕ, (-1 : ℤ) ^ ((Finset.range (N + 1)).filter fun j ↦
          1 ≤ j ∧ dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1)
            (neumannEigenvalue L j) d < 0).card = (1 : ℤ) := by
  dsimp only; set J := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 10) (24 / 25)
  obtain ⟨heq, hJ00, hJ01, hJ10, hJ11⟩ := cex_E2_data; have hdet : J.det = -12 / 55 := by
    dsimp only [J]; rw [Matrix.det_fin_two, hJ00, hJ01, hJ10, hJ11]; norm_num
  have hdisp0 : dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue 1 0) 11 < 0 := by
    dsimp only [J]; rw [neumannEigenvalue_zero, dispersionH_apply, hJ00, hJ01, hJ10, hJ11]; norm_num
  have hdisp_pos : ∀ j : ℕ, 1 ≤ j →
      0 < dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue 1 j) 11 := fun j hj ↦ by
    have hk_gt : (9 : ℝ) < neumannEigenvalue 1 j :=
      (by norm_num : (9 : ℝ) = ((1 : ℕ) * 3 / 1) ^ 2).trans_lt
        (neumannEigenvalue_gt_of_le one_pos le_rfl hj)
    dsimp only [J]; rw [dispersionH_apply, hJ00, hJ01, hJ10, hJ11]
    exact mul_pos (by norm_num) (by nlinarith)
  have hH : ∀ j : ℕ, dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue 1 j) 11 ≠ 0 :=
    fun j ↦ (Nat.eq_zero_or_pos j).elim (fun h ↦ h ▸ hdisp0.ne) (fun hj ↦ (hdisp_pos j hj).ne')
  obtain ⟨r₁, hr₁, hidx⟩ := leraySchauderIndex_steadyStateCompactMap_eq
    10 (1 / 2) (9 / 110) (5 / 22) 2 11 1 (3 / 10) (24 / 25)
    (by norm_num) (by norm_num) (by norm_num) one_pos heq hH
  refine ⟨heq, hJ00, hdet, hdisp0, hdisp_pos, r₁, hr₁, fun r hr ↦ ?_⟩
  obtain ⟨_, _, _, N₀, _, hls⟩ := hidx r hr
  have hfilt : (Finset.range (N₀ + 1)).filter (fun j ↦ dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1)
      (neumannEigenvalue 1 j) 11 < 0) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hj⟩ ↦ by by_contra hj0; exact (hdisp_pos j (Nat.pos_of_ne_zero hj0)).not_gt hj,
      by rintro rfl; exact ⟨Nat.succ_pos N₀, hdisp0⟩⟩
  refine ⟨by rw [hls, hfilt]; simp, fun N ↦ ?_⟩
  rw [Finset.filter_eq_empty_iff.mpr fun j _ h ↦ (hdisp_pos j h.1).not_gt h.2]; simp

/-- Explicit equal-diffusion homotopy start point `D₀` for Theorem 7: satisfies `d ≤ D₀`,
`1 ≤ D₀`, `nonexistenceThresholdDStar σ η α β γ L < D₀`, and strict positivity of every modal
determinant `D₀^2 k_j^2 - D₀ (J 0 0 + J 1 1) k_j + J.det` when `0 < J.det`. -/
def homotopyStartDiffusion (σ η α β γ L d uStar vStar : ℝ) : ℝ :=
  let J := equilibriumJacobian σ η α β γ uStar vStar
  max (max d 1)
    (max (nonexistenceThresholdDStar σ η α β γ L + 1)
      ((|J 0 0 + J 1 1| + 1) / neumannEigenvalue L 1))

private lemma differentiableAt_and_deriv_of_contDiffOn_two_Icc_local {L x : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x := by
  have hc := hw.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hc1 := hc.fderiv_right (m := 1) (by norm_num)
  refine ⟨hc.differentiableAt two_ne_zero, ?_⟩
  simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      (hc1.differentiableAt one_ne_zero))

private lemma rescale_c2_component {d₁ L : ℝ} (hd₁ : 0 < d₁) (hL : 0 < L) {w : ℝ → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L))
    (hbc : derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0) :
    let s := Real.sqrt d₁
    ContDiffOn ℝ 2 (fun y ↦ w (s * y)) (Icc 0 (L / s)) ∧
      (∀ y ∈ Ioo 0 (L / s),
        deriv (deriv (fun t ↦ w (s * t))) y = d₁ * deriv (deriv w) (s * y)) ∧
      derivWithin (fun y ↦ w (s * y)) (Icc 0 (L / s)) 0 = 0 ∧
      derivWithin (fun y ↦ w (s * y)) (Icc 0 (L / s)) (L / s) = 0 := by
  intro s; have hs_pos : 0 < s := Real.sqrt_pos.mpr hd₁; have hL' : 0 < L / s := div_pos hL hs_pos
  have hmap : MapsTo (fun y : ℝ ↦ s * y) (Icc 0 (L / s)) (Icc 0 L) := fun y hy ↦
    ⟨mul_nonneg hs_pos.le hy.1,
     (mul_le_mul_of_nonneg_left hy.2 hs_pos.le).trans_eq (mul_div_cancel₀ L hs_pos.ne')⟩
  have hlin_d : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ s * t) s y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul s
  have hd_eq : ∀ y ∈ Ioo 0 (L / s),
      deriv (deriv (fun t ↦ w (s * t))) y = d₁ * deriv (deriv w) (s * y) := fun y hy ↦ by
    have hmem : ∀ z ∈ Ioo 0 (L / s), s * z ∈ Ioo 0 L := fun z hz ↦
      ⟨mul_pos hs_pos hz.1, (mul_lt_mul_of_pos_left hz.2 hs_pos).trans_eq
        (mul_div_cancel₀ L hs_pos.ne')⟩
    have hev : (fun t ↦ deriv (fun z ↦ w (s * z)) t) =ᶠ[𝓝 y] fun t ↦ s * deriv w (s * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact (((differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hw_c2
        (hmem t ht)).1.hasDerivAt.comp t (hlin_d t)).deriv).trans (mul_comm _ _)
    have hd2 : HasDerivAt (fun t ↦ s * deriv w (s * t))
        (s * (deriv (deriv w) (s * y) * s)) y :=
      ((differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hw_c2
        (hmem y hy)).2.hasDerivAt.comp y (hlin_d y)).const_mul s
    rw [hev.deriv_eq, hd2.deriv, ← Real.sq_sqrt hd₁.le]; ring
  have hbc_at : ∀ y₀ ∈ Icc 0 (L / s), derivWithin w (Icc 0 L) (s * y₀) = 0 →
      derivWithin (fun y ↦ w (s * y)) (Icc 0 (L / s)) y₀ = 0 := fun y₀ hy₀ h0 ↦ by
    have hdw : HasDerivWithinAt w 0 (Icc 0 L) (s * y₀) := by
      simpa [h0] using (hw_c2.differentiableOn two_ne_zero (s * y₀) (hmap hy₀)).hasDerivWithinAt
    have hc := hdw.comp y₀ (hlin_d y₀).hasDerivWithinAt hmap
    rw [zero_mul] at hc; exact hc.derivWithin (uniqueDiffOn_Icc hL' y₀ hy₀)
  exact ⟨hw_c2.comp (contDiff_const.mul contDiff_id).contDiffOn hmap, hd_eq,
    hbc_at 0 (left_mem_Icc.mpr hL'.le) (by simpa [mul_zero] using hbc.1),
    hbc_at (L / s) (right_mem_Icc.mpr hL'.le) (by simpa [mul_div_cancel₀ L hs_pos.ne'] using hbc.2)⟩

private lemma rescale_steadyState_of_pde {σ η α β γ d₁ d₂ L : ℝ}
    (hd₁ : 0 < d₁) (hL : 0 < L) {u v : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L)) (hv_c2 : ContDiffOn ℝ 2 v (Icc 0 L))
    (hode : ∀ x ∈ Ioo 0 L,
      d₁ * deriv (deriv u) x + reactionF₁ σ η α β (u x) (v x) = 0 ∧
      d₂ * deriv (deriv v) x + reactionF₂ α β γ (u x) (v x) = 0)
    (hu_bc : derivWithin u (Icc 0 L) 0 = 0 ∧ derivWithin u (Icc 0 L) L = 0)
    (hv_bc : derivWithin v (Icc 0 L) 0 = 0 ∧ derivWithin v (Icc 0 L) L = 0) :
    let s := Real.sqrt d₁
    IsNeumannSteadyState σ η α β γ (d₂ / d₁) (L / s) (fun y ↦ u (s * y)) (fun y ↦ v (s * y)) := by
  intro s; have hs_pos : 0 < s := Real.sqrt_pos.mpr hd₁
  obtain ⟨hu_r, hu_d, hu_0, hu_L⟩ := rescale_c2_component hd₁ hL hu_c2 hu_bc
  obtain ⟨hv_r, hv_d, hv_0, hv_L⟩ := rescale_c2_component hd₁ hL hv_c2 hv_bc
  have hmem : ∀ y ∈ Ioo 0 (L / s), s * y ∈ Ioo 0 L := fun y hy ↦
    ⟨mul_pos hs_pos hy.1,
     (mul_lt_mul_of_pos_left hy.2 hs_pos).trans_eq (mul_div_cancel₀ L hs_pos.ne')⟩
  refine ⟨hu_r, hv_r, fun y hy ↦ ?_, fun y hy ↦ ?_, ⟨hu_0, hu_L⟩, ⟨hv_0, hv_L⟩⟩
  · rw [hu_d y hy]; exact (hode (s * y) (hmem y hy)).1
  · rw [hv_d y hy, ← mul_assoc, div_mul_cancel₀ _ hd₁.ne']; exact (hode (s * y) (hmem y hy)).2

private lemma interiorEquilibrium_of_const_pde {σ η α β γ d₁ d₂ L : ℝ} (hL : 0 < L)
    {u v : ℝ → ℝ} (hpos : ∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x)
    (hconst : ∀ x ∈ Icc 0 L, u x = u 0 ∧ v x = v 0)
    (hode : ∀ x ∈ Ioo 0 L,
      d₁ * deriv (deriv u) x + reactionF₁ σ η α β (u x) (v x) = 0 ∧
      d₂ * deriv (deriv v) x + reactionF₂ α β γ (u x) (v x) = 0) :
    IsInteriorEquilibrium σ η α β γ (u 0, v 0) := by
  have hmid : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hdd0 : ∀ w : ℝ → ℝ, (∀ x ∈ Icc 0 L, w x = w 0) → deriv (deriv w) (L / 2) = 0 := fun w hw ↦ by
    have hd1 : deriv w =ᶠ[𝓝 (L / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmid) fun z hz ↦ by
        have hwz : w =ᶠ[𝓝 z] fun _ ↦ w 0 :=
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun y hy ↦ hw y (Ioo_subset_Icc_self hy)
        rw [hwz.deriv_eq, deriv_const]
    rw [hd1.deriv_eq, deriv_const]
  have hm := hode (L / 2) hmid
  rw [hdd0 u fun x hx ↦ (hconst x hx).1, hdd0 v fun x hx ↦ (hconst x hx).2,
    mul_zero, mul_zero, zero_add, zero_add, (hconst (L / 2) (Ioo_subset_Icc_self hmid)).1,
    (hconst (L / 2) (Ioo_subset_Icc_self hmid)).2] at hm
  obtain ⟨hu0, hv0⟩ := hpos 0 (left_mem_Icc.mpr hL.le)
  rw [isInteriorEquilibrium_iff, temporalField_apply, Prod.mk.injEq]
  exact ⟨hu0, hv0, hm.1, hm.2⟩

private lemma pos_uv_of_cone {L : ℝ} {W : SteadyStateSpace L} {u v : ℝ → ℝ}
    (hW : W ∈ positiveSteadyStateCone L)
    (hmatch : ∀ x (hx : x ∈ Icc 0 L), u x = W.1 ⟨x, hx⟩ ∧ v x = W.2 ⟨x, hx⟩) :
    ∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x := fun x hx ↦ by
  rw [(hmatch x hx).1, (hmatch x hx).2]; exact (mem_positiveSteadyStateCone_iff L W).mp hW ⟨x, hx⟩

private lemma eq_constSteadyState_of_const {L u₀ v₀ : ℝ} {W : SteadyStateSpace L}
    {u v : ℝ → ℝ}
    (hmatch : ∀ x (hx : x ∈ Icc 0 L), u x = W.1 ⟨x, hx⟩ ∧ v x = W.2 ⟨x, hx⟩)
    (hconst : ∀ x ∈ Icc 0 L, u x = u 0 ∧ v x = v 0) (hu : u 0 = u₀) (hv : v 0 = v₀) :
    W = constSteadyState L u₀ v₀ :=
  Prod.ext
    (ContinuousMap.ext fun x ↦ by
      simp only [constSteadyState_fst, ContinuousMap.const_apply]
      exact ((hmatch x.1 x.2).1.symm.trans (hconst x.1 x.2).1).trans hu)
    (ContinuousMap.ext fun x ↦ by
      simp only [constSteadyState_snd, ContinuousMap.const_apply]
      exact ((hmatch x.1 x.2).2.symm.trans (hconst x.1 x.2).2).trans hv)

/-- **Repaired Theorem 7** (`main.tex`, lines 622–679): under `(19)` and `(20)` with
`Odd (n₂ - n₁)`, assuming uniqueness of the positive interior equilibrium `(u_*, v_*)` and uniform
persistence along `(d₁(τ), d₂(τ)) = ((1 - τ) D₀ + τ, (1 - τ) D₀ + τ d)` starting from
`D₀ = homotopyStartDiffusion σ η α β γ L d u_* v_*`, system `(14)` admits a strictly positive
non-constant classical Neumann steady state `(u, v)`. -/
theorem exists_nonconstant_positive_neumannSteadyState
    {σ η α β γ d L uStar vStar : ℝ} {n₁ n₂ : ℕ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ)
    (hd : 0 < d) (hL : 0 < L)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (h19 :
      let J := equilibriumJacobian σ η α β γ uStar vStar
      0 < J 0 0 ∧ 0 < J.det ∧ 2 * Real.sqrt (d * J.det) < d * J 0 0 + J 1 1)
    (hn : n₁ < n₂)
    (h20 :
      let J := equilibriumJacobian σ η α β γ uStar vStar
      neumannEigenvalue L n₁ < dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d ∧
        dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d < neumannEigenvalue L (n₁ + 1) ∧
        neumannEigenvalue L n₂ < dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d ∧
        dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d < neumannEigenvalue L (n₂ + 1) ∧
        Odd (n₂ - n₁))
    (huniq : ∀ u v : ℝ, IsInteriorEquilibrium σ η α β γ (u, v) → u = uStar ∧ v = vStar)
    (hpers :
      let D₀ := homotopyStartDiffusion σ η α β γ L d uStar vStar
      ∃ M > 1, constSteadyState L uStar vStar ∈ steadyStateBox L M ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ W ∈ frontier (steadyStateBox L M),
          steadyStateCompactMap σ η α β γ ((1 - τ) * D₀ + τ) ((1 - τ) * D₀ + τ * d)
            L hα hβ hL W ≠ W) :
    ∃ u v : ℝ → ℝ,
      IsNeumannSteadyState σ η α β γ d L u v ∧
      (∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) ∧
      (∃ x ∈ Icc 0 L, u x ≠ u 0 ∨ v x ≠ v 0) := by
  let J := equilibriumJacobian σ η α β γ uStar vStar
  let D₀ := homotopyStartDiffusion σ η α β γ L d uStar vStar
  let d₁ : ℝ → ℝ := fun τ ↦ (1 - τ) * D₀ + τ; let d₂ : ℝ → ℝ := fun τ ↦ (1 - τ) * D₀ + τ * d
  let W₀ := constSteadyState L uStar vStar
  have hD₀_ge1 : 1 ≤ D₀ := (le_max_right d 1).trans (le_max_left _ _)
  have hD₀_ged : d ≤ D₀ := (le_max_left d 1).trans (le_max_left _ _)
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀_ge1
  have hD₀_star : nonexistenceThresholdDStar σ η α β γ L + 1 ≤ D₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hD₀_eig : (|J 0 0 + J 1 1| + 1) / neumannEigenvalue L 1 ≤ D₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨M, hM_gt, hW₀_mem, hfr⟩ := hpers; have hM_pos : 0 < M := by linarith
  let B := steadyStateBox L M; have hB_open : IsOpen B := isOpen_steadyStateBox L M
  have hB_cone : ∀ W ∈ B, W ∈ positiveSteadyStateCone L := fun W hW ↦
    (mem_positiveSteadyStateCone_iff L W).mpr fun x ↦ by
      rw [mem_steadyStateBox_iff] at hW
      exact ⟨lt_trans (inv_pos.mpr hM_pos) (hW x).1, lt_trans (inv_pos.mpr hM_pos) (hW x).2.2.1⟩
  let H : ℝ → SteadyStateSpace L → SteadyStateSpace L :=
    fun τ W ↦ steadyStateCompactMap σ η α β γ (d₁ τ) (d₂ τ) L hα hβ hL W
  have hH_adm : Dynamics.IsCompactAdmissibleHomotopyOn H B :=
    isCompactAdmissibleHomotopyOn_steadyStateCompactMap σ η α β γ L hα hβ hL d₁ d₂
      (by fun_prop) (by fun_prop) (fun τ hτ ↦ by dsimp [d₁]; nlinarith [hτ.2, hD₀_ge1])
      (fun τ hτ ↦ by dsimp [d₂]; nlinarith [hτ.2, hD₀_ged, hd]) hB_open
      (isBounded_steadyStateBox L hM_pos) hfr
  have hhom := Dynamics.leraySchauderIndex_homotopy hH_adm
  have hH0_eq : H 0 = steadyStateCompactMap σ η α β γ D₀ D₀ L hα hβ hL :=
    funext fun W ↦ by simp [H, d₁, d₂]
  have hH1_eq : H 1 = steadyStateCompactMap σ η α β γ 1 d L hα hβ hL :=
    funext fun W ↦ by simp [H, d₁, d₂]
  have h0_uniq : ∀ W ∈ B, H 0 W = W → W = W₀ := fun W hWB hfix ↦ by
    rw [hH0_eq] at hfix; have hW_pos := hB_cone W hWB
    rw [fixedPoint_steadyStateCompactMap_iff σ η α β γ D₀ D₀ L hα hβ hD₀_pos hD₀_pos hL hW_pos]
      at hfix
    obtain ⟨u, v, hu_c2, hv_c2, hmatch, hode, hu_bc, hv_bc⟩ := hfix
    have hpos_uv := pos_uv_of_cone hW_pos hmatch
    let s := Real.sqrt D₀; have hs_pos : 0 < s := Real.sqrt_pos.mpr hD₀_pos
    have hsol_r : IsNeumannSteadyState σ η α β γ 1 (L / s)
        (fun y ↦ u (s * y)) (fun y ↦ v (s * y)) := by
      simpa only [div_self hD₀_pos.ne'] using
        rescale_steadyState_of_pde hD₀_pos hL hu_c2 hv_c2 hode hu_bc hv_bc
    have hk1_res : neumannEigenvalue (L / s) 1 = D₀ * neumannEigenvalue L 1 := by
      rw [neumannEigenvalue_apply, neumannEigenvalue_apply,
        show ((1 : ℕ) : ℝ) * Real.pi / (L / s) = s * (((1 : ℕ) : ℝ) * Real.pi / L) by
          field_simp [hL.ne', hs_pos.ne'], mul_pow, Real.sq_sqrt hD₀_pos.le]
    have hdStar_lt : nonexistenceThresholdDStar σ η α β γ (L / s) < min 1 1 := by
      rw [nonexistenceThresholdDStar_def, hk1_res, min_self,
        show max (nonexistenceConstA σ η α β γ) (nonexistenceConstB σ η α β γ) /
          (D₀ * neumannEigenvalue L 1) = nonexistenceThresholdDStar σ η α β γ L / D₀ by
          rw [nonexistenceThresholdDStar_def]; ring, div_lt_one hD₀_pos]; linarith
    have hconst_r := eq_const_of_isNeumannSteadyState_of_dStar_lt hη hσ hα hβ hγ one_pos
      (div_pos hL hs_pos) hdStar_lt hsol_r fun y hy ↦ by
        have hsy : s * y ∈ Icc 0 L := ⟨mul_nonneg hs_pos.le hy.1,
          (mul_le_mul_of_nonneg_left hy.2 hs_pos.le).trans_eq (mul_div_cancel₀ L hs_pos.ne')⟩
        exact ⟨(hpos_uv (s * y) hsy).1.le, (hpos_uv (s * y) hsy).2.le⟩
    have hconst_uv : ∀ x ∈ Icc 0 L, u x = u 0 ∧ v x = v 0 := fun x hx ↦ by
      simpa only [mul_div_cancel₀ x hs_pos.ne', mul_zero] using hconst_r (x / s)
        ⟨div_nonneg hx.1 hs_pos.le, div_le_div_of_nonneg_right hx.2 hs_pos.le⟩
    obtain ⟨hu_eq, hv_eq⟩ := huniq (u 0) (v 0)
      (interiorEquilibrium_of_const_pde hL hpos_uv hconst_uv hode)
    exact eq_constSteadyState_of_const hmatch hconst_uv hu_eq hv_eq
  have hpos_det0 : ∀ j : ℕ, 0 < D₀ * D₀ * neumannEigenvalue L j ^ 2 -
      (D₀ * J 0 0 + D₀ * J 1 1) * neumannEigenvalue L j + J.det := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [neumannEigenvalue_zero] using h19.2.1
    · have hk1_pos : 0 < neumannEigenvalue L 1 := neumannEigenvalue_pos hL one_ne_zero
      have hk1_le : neumannEigenvalue L 1 ≤ neumannEigenvalue L j := by
        simp only [neumannEigenvalue_apply]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) Real.pi_pos.le) hL.le) 2
      have hbound : |J 0 0 + J 1 1| + 1 ≤ D₀ * neumannEigenvalue L j :=
        ((div_le_iff₀ hk1_pos).mp hD₀_eig).trans (mul_le_mul_of_nonneg_left hk1_le hD₀_pos.le)
      linarith [h19.2.1, mul_pos (mul_pos hD₀_pos (lt_of_lt_of_le hk1_pos hk1_le))
        (by linarith [le_abs_self (J 0 0 + J 1 1)] :
          0 < D₀ * neumannEigenvalue L j - (J 0 0 + J 1 1))]
  obtain ⟨r₀, hr₀, hidx0⟩ := leraySchauderIndex_steadyStateCompactMap_of_pos_det
    σ η α β γ D₀ D₀ L uStar vStar hα hβ hD₀_pos hD₀_pos hL heq hpos_det0
  have hD_pos : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0 := by rw [← Matrix.det_fin_two]; exact h19.2.1
  have h19' : 2 * Real.sqrt (d * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) < d * J 0 0 + J 1 1 := by
    rw [← Matrix.det_fin_two]; exact h19.2.2
  obtain ⟨hH, hmem⟩ := dispersionH_neg_iff_mem_Icc hd hL hD_pos h19'
    ⟨h20.1, h20.2.1⟩ ⟨h20.2.2.1, h20.2.2.2.1⟩
  obtain ⟨r₁, hr₁, hidx1⟩ := leraySchauderIndex_steadyStateCompactMap_eq
    σ η α β γ d L uStar vStar hα hβ hd hL heq hH
  obtain ⟨rB, hrB, hrB_sub⟩ := Metric.isOpen_iff.mp hB_open W₀ hW₀_mem
  let r : ℝ := min (r₀ / 2) (min (r₁ / 2) (rB / 2))
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (lt_min (half_pos hr₁) (half_pos hrB))
  have hr_B : Metric.ball W₀ r ⊆ B := (Metric.ball_subset_ball
    (((min_le_right _ _).trans (min_le_right _ _)).trans (half_lt_self hrB).le)).trans hrB_sub
  have hdeg0 : Dynamics.leraySchauderIndex (H 0) B = 1 := by
    have hcov0 : {W ∈ B | H 0 W = W} ⊆ Metric.ball W₀ r := fun W ⟨hWB, hfix⟩ ↦ by
      rw [h0_uniq W hWB hfix]; exact Metric.mem_ball_self hr_pos
    rw [Dynamics.leraySchauderIndex_excision (hH_adm.at_mem ⟨le_rfl, zero_le_one⟩)
      Metric.isOpen_ball hr_B hcov0, hH0_eq]
    exact (hidx0 r ⟨hr_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)⟩).2.2.2
  have hdeg1_ball : Dynamics.leraySchauderIndex (H 1) (Metric.ball W₀ r) = -1 := by
    obtain ⟨_, _, _, N₀, hN₀_pos, hls⟩ := hidx1 r ⟨hr_pos,
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₁)⟩
    have hfilt : (Finset.range (N₀ + 1)).filter (fun j ↦
        dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue L j) d < 0) =
        Finset.Icc (n₁ + 1) n₂ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, hmem j]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hj1, hj2⟩ ↦ ⟨?_, hj1, hj2⟩⟩
      by_contra hge; exact (hN₀_pos j (by omega)).not_gt ((hmem j).mpr ⟨hj1, hj2⟩)
    rw [hH1_eq, hls, hfilt, Nat.card_Icc, show n₂ + 1 - (n₁ + 1) = n₂ - n₁ by omega]
    exact h20.2.2.2.2.neg_one_pow
  have hex_other : ∃ W ∈ B, H 1 W = W ∧ W ≠ W₀ := by
    by_contra hno; push Not at hno
    have hdeg1 := Dynamics.leraySchauderIndex_excision (hH_adm.at_mem ⟨zero_le_one, le_rfl⟩)
      Metric.isOpen_ball hr_B fun W ⟨hWB, hfix⟩ ↦ by
        rw [hno W hWB hfix]; exact Metric.mem_ball_self hr_pos
    rw [hdeg1_ball] at hdeg1; linarith
  obtain ⟨W, hWB, hfix1, hW_ne⟩ := hex_other
  rw [hH1_eq] at hfix1; have hW_pos := hB_cone W hWB
  rw [fixedPoint_steadyStateCompactMap_one_iff_isNeumannSteadyState σ η α β γ d L hα hβ hd hL
    hW_pos] at hfix1
  obtain ⟨u, v, hsol, hmatch⟩ := hfix1; have hpos_uv := pos_uv_of_cone hW_pos hmatch
  refine ⟨u, v, hsol, hpos_uv, ?_⟩
  by_contra hconst; push Not at hconst
  obtain ⟨hu_eq, hv_eq⟩ := huniq (u 0) (v 0) (interiorEquilibrium_of_const_pde (d₁ := 1) (d₂ := d)
    hL hpos_uv hconst fun x hx ↦ ⟨by simpa using hsol.u_eq x hx, hsol.v_eq x hx⟩)
  exact hW_ne (eq_constSteadyState_of_const hmatch hconst hu_eq hv_eq)

private lemma neumann_dispersion_order_of_H_sign {a10 a01 b10 b01 d L : ℝ} (hd : 0 < d)
    (hL : 0 < L) (hD : 0 < a10 * b01 - a01 * b10)
    (hhyp : 2 * Real.sqrt (d * (a10 * b01 - a01 * b10)) < d * a10 + b01)
    (hH1 : dispersionH a10 a01 b10 b01 (neumannEigenvalue L 1) d < 0)
    (hH2 : 0 < dispersionH a10 a01 b10 b01 (neumannEigenvalue L 2) d) :
    neumannEigenvalue L 0 < dispersionRootMinus a10 a01 b10 b01 d ∧
      dispersionRootMinus a10 a01 b10 b01 d < neumannEigenvalue L 1 ∧
      neumannEigenvalue L 1 < dispersionRootPlus a10 a01 b10 b01 d ∧
      dispersionRootPlus a10 a01 b10 b01 d < neumannEigenvalue L 2 := by
  obtain ⟨hkm_pos, _, _, _, hfac⟩ := dispersionRoot_order_and_roots hd hD hhyp
  have ⟨hkm_lt_k1, hk1_lt_kp⟩ : dispersionRootMinus a10 a01 b10 b01 d < neumannEigenvalue L 1 ∧
      neumannEigenvalue L 1 < dispersionRootPlus a10 a01 b10 b01 d := by
    rw [hfac, mul_neg_iff] at hH1
    rcases hH1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hk12 : neumannEigenvalue L 1 < neumannEigenvalue L 2 := by
    simp only [neumannEigenvalue_apply]; push_cast
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hL)
      (by positivity) two_ne_zero
  have hkp_lt_k2 : dispersionRootPlus a10 a01 b10 b01 d < neumannEigenvalue L 2 := by
    have : dispersionRootMinus a10 a01 b10 b01 d < neumannEigenvalue L 2 := hkm_lt_k1.trans hk12
    rw [hfac, mul_pos_iff] at hH2; rcases hH2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  exact ⟨by simpa [neumannEigenvalue_zero] using hkm_pos, hkm_lt_k1, hk1_lt_kp, hkp_lt_k2⟩

private lemma neumannEigenvalue_4_bounds :
    (9 / 16 : ℝ) < neumannEigenvalue 4 1 ∧ neumannEigenvalue 4 1 < 5 / 8 ∧
      ∀ j : ℕ, 2 ≤ j → (9 / 4 : ℝ) < neumannEigenvalue 4 j :=
  ⟨(by norm_num : (9 / 16 : ℝ) = ((1 : ℕ) * 3 / 4) ^ 2).trans_lt
      (neumannEigenvalue_gt_of_le (by norm_num) le_rfl le_rfl),
    by rw [neumannEigenvalue_apply]; push_cast; nlinarith [Real.pi_gt_three, Real.pi_lt_d2],
    fun j hj ↦ (by norm_num : (9 / 4 : ℝ) = ((2 : ℕ) * 3 / 4) ^ 2).trans_lt
      (neumannEigenvalue_gt_of_le (by norm_num) (by decide : 1 ≤ 2) hj)⟩

private lemma counterexample_E1_spec :
    let J₁ := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (1 / 10) (2 / 25)
    IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (1 / 10, 2 / 25) ∧
      0 < J₁ 0 0 ∧ 0 < J₁.det ∧ 2 * Real.sqrt (11 * J₁.det) < 11 * J₁ 0 0 + J₁ 1 1 ∧
      neumannEigenvalue 4 0 < dispersionRootMinus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) 11 ∧
      dispersionRootMinus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) 11 < neumannEigenvalue 4 1 ∧
      neumannEigenvalue 4 1 < dispersionRootPlus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) 11 ∧
      dispersionRootPlus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) 11 < neumannEigenvalue 4 2 ∧
      (∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap 10 (1 / 2) (9 / 110) (5 / 22) 2 1 11 4
            (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState 4 (1 / 10) (2 / 25)) r) = -1) := by
  dsimp only; set J₁ := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (1 / 10) (2 / 25)
  have heq₁ : IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (1 / 10, 2 / 25) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num
  have ⟨hJ100, hJ101, hJ110, hJ111⟩ :
      J₁ 0 0 = 1 ∧ J₁ 0 1 = -5 / 11 ∧ J₁ 1 0 = 2 / 5 ∧ J₁ 1 1 = -1 / 11 := by
    simp [J₁, equilibriumJacobian_def]; norm_num
  have hJ1_det : J₁.det = 1 / 11 := by
    rw [Matrix.det_fin_two, hJ100, hJ101, hJ110, hJ111]; norm_num
  have hhyp : 2 * Real.sqrt (11 * J₁.det) < 11 * J₁ 0 0 + J₁ 1 1 := by
    rw [hJ1_det, hJ100, hJ111]; norm_num
  have hD₁ : 0 < J₁ 0 0 * J₁ 1 1 - J₁ 0 1 * J₁ 1 0 := by
    rw [← Matrix.det_fin_two, hJ1_det]; norm_num
  have hhyp' : 2 * Real.sqrt (11 * (J₁ 0 0 * J₁ 1 1 - J₁ 0 1 * J₁ 1 0)) <
      11 * J₁ 0 0 + J₁ 1 1 := by rwa [← Matrix.det_fin_two]
  obtain ⟨hk1_lo, hk1_hi, hk2⟩ := neumannEigenvalue_4_bounds; have hk2_lo := hk2 2 le_rfl
  have hH1_neg :
      dispersionH (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) (neumannEigenvalue 4 1) 11 < 0 := by
    rw [dispersionH_apply, hJ100, hJ101, hJ110, hJ111]
    exact mul_neg_of_pos_of_neg (by norm_num) (by nlinarith)
  have hH2_pos :
      0 < dispersionH (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) (neumannEigenvalue 4 2) 11 := by
    rw [dispersionH_apply, hJ100, hJ101, hJ110, hJ111]; exact mul_pos (by norm_num) (by nlinarith)
  obtain ⟨hk0_lt_km, hkm_lt_k1, hk1_lt_kp, hkp_lt_k2⟩ :=
    neumann_dispersion_order_of_H_sign (by norm_num) (by norm_num) hD₁ hhyp' hH1_neg hH2_pos
  obtain ⟨hH1_all, hmem1⟩ := dispersionH_neg_iff_mem_Icc (by norm_num) (by norm_num) hD₁ hhyp'
    ⟨hk0_lt_km, hkm_lt_k1⟩ ⟨hk1_lt_kp, hkp_lt_k2⟩
  obtain ⟨r₁, hr₁, hidx₁⟩ := leraySchauderIndex_steadyStateCompactMap_eq
    10 (1 / 2) (9 / 110) (5 / 22) 2 11 4 (1 / 10) (2 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq₁ hH1_all
  refine ⟨heq₁, by rw [hJ100]; norm_num, by rw [hJ1_det]; norm_num, hhyp,
    hk0_lt_km, hkm_lt_k1, hk1_lt_kp, hkp_lt_k2, r₁, hr₁, fun r hr ↦ ?_⟩
  obtain ⟨_, _, _, N₀, hN₀, hls⟩ := hidx₁ r hr
  have hfilt : (Finset.range (N₀ + 1)).filter (fun j ↦
      dispersionH (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) (neumannEigenvalue 4 j) 11 < 0) = {1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmem1 j]
    refine ⟨fun ⟨_, hj1, hj2⟩ ↦ by omega, ?_⟩
    rintro rfl; refine ⟨?_, le_rfl, le_rfl⟩
    by_contra hge; exact (hN₀ 1 (by omega)).not_gt ((hmem1 1).mpr ⟨le_rfl, le_rfl⟩)
  rw [hls, hfilt]; simp

private lemma counterexample_E2_spec :
    IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 10, 24 / 25) ∧
      ∃ r₂ > 0, ∀ r ∈ Ioo (0 : ℝ) r₂,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap 10 (1 / 2) (9 / 110) (5 / 22) 2 1 11 4
            (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState 4 (3 / 10) (24 / 25)) r) = 1 := by
  set J₂ := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 10) (24 / 25)
  obtain ⟨heq₂, hJ200, hJ201, hJ210, hJ211⟩ := cex_E2_data
  obtain ⟨hk1_lo, hk1_hi, hk2⟩ := neumannEigenvalue_4_bounds; have hH2_0 :
      dispersionH (J₂ 0 0) (J₂ 0 1) (J₂ 1 0) (J₂ 1 1) (neumannEigenvalue 4 0) 11 < 0 := by
    dsimp only [J₂]; rw [neumannEigenvalue_zero, dispersionH_apply, hJ200, hJ201, hJ210, hJ211]
    norm_num
  have hH2_1 :
      dispersionH (J₂ 0 0) (J₂ 0 1) (J₂ 1 0) (J₂ 1 1) (neumannEigenvalue 4 1) 11 < 0 := by
    dsimp only [J₂]; rw [dispersionH_apply, hJ200, hJ201, hJ210, hJ211]
    exact mul_neg_of_pos_of_neg (by norm_num) (by nlinarith)
  have hH2_ge2 : ∀ j : ℕ, 2 ≤ j →
      0 < dispersionH (J₂ 0 0) (J₂ 0 1) (J₂ 1 0) (J₂ 1 1) (neumannEigenvalue 4 j) 11 :=
    fun j hj ↦ by
      have hkj_lo := hk2 j hj; dsimp only [J₂]; rw [dispersionH_apply, hJ200, hJ201, hJ210, hJ211]
      exact mul_pos (by norm_num) (by nlinarith)
  have hH2_all : ∀ j : ℕ,
      dispersionH (J₂ 0 0) (J₂ 0 1) (J₂ 1 0) (J₂ 1 1) (neumannEigenvalue 4 j) 11 ≠ 0 :=
    fun j ↦ match j with | 0 => hH2_0.ne | 1 => hH2_1.ne | _ + 2 => (hH2_ge2 _ (by omega)).ne'
  obtain ⟨r₂, hr₂, hidx₂⟩ := leraySchauderIndex_steadyStateCompactMap_eq
    10 (1 / 2) (9 / 110) (5 / 22) 2 11 4 (3 / 10) (24 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq₂ hH2_all
  refine ⟨heq₂, r₂, hr₂, fun r hr ↦ ?_⟩; obtain ⟨_, _, _, N₀, hN₀, hls⟩ := hidx₂ r hr
  have hfilt : (Finset.range (N₀ + 1)).filter (fun j ↦
      dispersionH (J₂ 0 0) (J₂ 0 1) (J₂ 1 0) (J₂ 1 1) (neumannEigenvalue 4 j) 11 < 0) = {0, 1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hjlt⟩ ↦ match j with
      | 0 => Or.inl rfl | 1 => Or.inr rfl | j + 2 => absurd hjlt (hH2_ge2 _ (by omega)).not_gt, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨Nat.succ_pos N₀, hH2_0⟩
    · refine ⟨?_, hH2_1⟩; by_contra hge; exact (hN₀ 1 (by omega)).not_gt hH2_1
  rw [hls, hfilt, Finset.card_pair (by decide : (0 : ℕ) ≠ 1)]; norm_num

private lemma counterexample_E3_spec :
    IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 5, 57 / 25) ∧
      ∃ r₃ > 0, ∀ r ∈ Ioo (0 : ℝ) r₃,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap 10 (1 / 2) (9 / 110) (5 / 22) 2 1 11 4
            (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState 4 (3 / 5) (57 / 25)) r) = 1 := by
  set J₃ := equilibriumJacobian 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 5) (57 / 25)
  have heq₃ : IsInteriorEquilibrium 10 (1 / 2) (9 / 110) (5 / 22) 2 (3 / 5, 57 / 25) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num
  have ⟨hJ300, hJ301, hJ310, hJ311⟩ : J₃ 0 0 = -1 / 4 ∧ J₃ 0 1 = -25 / 88 ∧
      J₃ 1 0 = 19 / 10 ∧ J₃ 1 1 = -19 / 44 := by simp [J₃, equilibriumJacobian_def]; norm_num
  have hJ3_det : J₃.det = 57 / 88 := by
    rw [Matrix.det_fin_two, hJ300, hJ301, hJ310, hJ311]; norm_num
  have hpos3 : ∀ j : ℕ, 0 < 1 * 11 * neumannEigenvalue 4 j ^ 2 -
      (11 * J₃ 0 0 + 1 * J₃ 1 1) * neumannEigenvalue 4 j + J₃.det := fun j ↦ by
    rw [hJ300, hJ311, hJ3_det]; have := neumannEigenvalue_nonneg 4 j
    nlinarith [sq_nonneg (neumannEigenvalue 4 j)]
  obtain ⟨r₃, hr₃, hidx₃⟩ := leraySchauderIndex_steadyStateCompactMap_of_pos_det
    10 (1 / 2) (9 / 110) (5 / 22) 2 1 11 4 (3 / 5) (57 / 25)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) heq₃ hpos3
  exact ⟨heq₃, r₃, hr₃, fun r hr ↦ (hidx₃ r hr).2.2.2⟩

/-- **Counterexample showing interior equilibrium uniqueness cannot be omitted in Theorem 7**
(`main.tex`, line 678): at `σ = 10, η = 1 / 2, α = 9 / 110, β = 5 / 22, γ = 2`, three distinct
interior equilibria `E₁ = (1/10, 2/25)`, `E₂ = (3/10, 24/25)`, `E₃ = (3/5, 57/25)` exist; at
`E₁` with `d = 11, L = 4`, `(19)` and `(20)` (`n₁ = 0, n₂ = 1, Odd 1`) hold while uniqueness
fails (the three constant states have local Leray–Schauder indices `-1, +1, +1`, summing to `+1`).
-/
theorem three_interiorEquilibria_turing_counterexample :
    let σ : ℝ := 10; let η : ℝ := 1 / 2; let α : ℝ := 9 / 110; let β : ℝ := 5 / 22
    let γ : ℝ := 2; let d : ℝ := 11; let L : ℝ := 4
    let E₁ : ℝ × ℝ := (1 / 10, 2 / 25); let E₂ : ℝ × ℝ := (3 / 10, 24 / 25)
    let E₃ : ℝ × ℝ := (3 / 5, 57 / 25)
    let J₁ := equilibriumJacobian σ η α β γ E₁.1 E₁.2
    IsInteriorEquilibrium σ η α β γ E₁ ∧
      IsInteriorEquilibrium σ η α β γ E₂ ∧
      IsInteriorEquilibrium σ η α β γ E₃ ∧
      E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
      0 < J₁ 0 0 ∧ 0 < J₁.det ∧ 2 * Real.sqrt (d * J₁.det) < d * J₁ 0 0 + J₁ 1 1 ∧
      neumannEigenvalue L 0 < dispersionRootMinus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) d ∧
      dispersionRootMinus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) d < neumannEigenvalue L 1 ∧
      neumannEigenvalue L 1 < dispersionRootPlus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) d ∧
      dispersionRootPlus (J₁ 0 0) (J₁ 0 1) (J₁ 1 0) (J₁ 1 1) d < neumannEigenvalue L 2 ∧
      Odd ((1 : ℕ) - 0) ∧
      (∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap σ η α β γ 1 d L (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState L E₁.1 E₁.2) r) = -1) ∧
      (∃ r₂ > 0, ∀ r ∈ Ioo (0 : ℝ) r₂,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap σ η α β γ 1 d L (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState L E₂.1 E₂.2) r) = 1) ∧
      (∃ r₃ > 0, ∀ r ∈ Ioo (0 : ℝ) r₃,
        Dynamics.leraySchauderIndex
          (steadyStateCompactMap σ η α β γ 1 d L (by norm_num) (by norm_num) (by norm_num))
          (Metric.ball (constSteadyState L E₃.1 E₃.2) r) = 1) := by
  dsimp only; obtain ⟨heq₁, hJ00, hdet, hhyp, h0, h1, h2, h3, hidx₁⟩ := counterexample_E1_spec
  obtain ⟨heq₂, hidx₂⟩ := counterexample_E2_spec; obtain ⟨heq₃, hidx₃⟩ := counterexample_E3_spec
  exact ⟨heq₁, heq₂, heq₃, by norm_num, by norm_num, by norm_num,
    hJ00, hdet, hhyp, h0, h1, h2, h3, by norm_num, hidx₁, hidx₂, hidx₃⟩

private lemma c2_neumann_deriv_eq {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L))
    (hbc : derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0) :
    let w' := derivWithin w (Icc 0 L); let w'' := derivWithin w' (Icc 0 L)
    ContinuousOn w (Icc 0 L) ∧ ContinuousOn w' (Icc 0 L) ∧ ContinuousOn w'' (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x ∧
        HasDerivAt w (w' x) x ∧ w' x = deriv w x ∧
        HasDerivAt w' (deriv (deriv w) x) x ∧ w'' x = deriv (deriv w) x) ∧
      (∀ x ∈ Icc 0 L, IsMinOn w (Icc 0 L) x ∨ IsMaxOn w (Icc 0 L) x → w' x = 0) := by
  intro w' w''; have hud := uniqueDiffOn_Icc hL
  have hw'_c1 : ContDiffOn ℝ 1 w' (Icc 0 L) :=
    hw.derivWithin hud (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  have hint : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x ∧
      HasDerivAt w (w' x) x ∧ w' x = deriv w x ∧
      HasDerivAt w' (deriv (deriv w) x) x ∧ w'' x = deriv (deriv w) x := fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hw hx
    have hw'_ev : w' =ᶠ[𝓝 x] deriv w := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx)
      fun y hy ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hdw' : HasDerivAt w' (deriv (deriv w) x) x := hd2.hasDerivAt.congr_of_eventuallyEq hw'_ev
    have hw''_eq : w'' x = deriv (deriv w) x := by
      dsimp only [w'']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hdw'.deriv]
    exact ⟨hd1, hd2, hw'_ev.self_of_nhds ▸ hd1.hasDerivAt, hw'_ev.self_of_nhds, hdw', hw''_eq⟩
  refine ⟨hw.continuousOn, hw'_c1.continuousOn, hw'_c1.continuousOn_derivWithin hud le_rfl,
    hint, fun x hx hex ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · exact hbc.1
  rcases eq_or_lt_of_le hx.2 with rfl | hxL; · exact hbc.2
  obtain ⟨_, _, hdw, _, _, _⟩ := hint x ⟨hx0, hxL⟩
  exact hex.elim (fun h ↦ (h.isLocalMin (Icc_mem_nhds hx0 hxL)).hasDerivAt_eq_zero hdw)
    (fun h ↦ (h.isLocalMax (Icc_mem_nhds hx0 hxL)).hasDerivAt_eq_zero hdw)

private lemma axialRoot₁_6_1_bounds :
    1 / 2 < axialRoot₁ 6 1 ∧ axialRoot₁ 6 1 < 19 / 24 ∧ axialRoot₂ 6 1 < 1 / 2 ∧
      Real.sqrt (6 ^ 2 - 4 * 6 * 1) ^ 2 = 12 := by
  have h12 : (6 : ℝ) ^ 2 - 4 * 6 * 1 = 12 := by norm_num
  have hlt : Real.sqrt 12 < 7 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by rw [axialRoot₁_def, h12, lt_div_iff₀ (by norm_num)]; norm_num,
    by rw [axialRoot₁_def, h12, div_lt_iff₀ (by norm_num)]; norm_num; linarith,
    by rw [axialRoot₂_def, h12, div_lt_iff₀ (by norm_num)]; norm_num,
    by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

private lemma energy_den_cont {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 10)) (hv : ContinuousOn v (Icc 0 10))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x) :
    (∀ x ∈ Icc (0 : ℝ) 10, (1 / 2 : ℝ) ≤ 1 / 2 + u x + 625 / 16172 * v x) ∧
      ContinuousOn (fun x ↦ (1 / 2 : ℝ) + u x + 625 / 16172 * v x) (Icc 0 10) ∧
      ContinuousOn (fun x ↦ u x * v x / (1 / 2 + u x + 625 / 16172 * v x)) (Icc 0 10) := by
  have hge : ∀ x ∈ Icc (0 : ℝ) 10, (1 / 2 : ℝ) ≤ 1 / 2 + u x + 625 / 16172 * v x :=
    fun x hx ↦ by linarith [(hpos x hx).1, (hpos x hx).2]
  have hdc : ContinuousOn (fun x ↦ (1 / 2 : ℝ) + u x + 625 / 16172 * v x) (Icc 0 10) :=
    (continuousOn_const.add hu).add (continuousOn_const.mul hv)
  exact ⟨hge, hdc, (hu.mul hv).div hdc fun x hx ↦ by linarith [hge x hx]⟩

private lemma prey_reaction_nonpos_at_min {d₁ : ℝ} (hd₁ : 0 < d₁) {u v : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 10)) (hv_cont : ContinuousOn v (Icc 0 10))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₁ * deriv (deriv u) x + reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) = 0)
    (hu_bc : derivWithin u (Icc 0 10) 0 = 0 ∧ derivWithin u (Icc 0 10) 10 = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 10) (hmin : IsMinOn u (Icc 0 10) x₀) :
    reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x₀) (v x₀) ≤ 0 := by
  obtain ⟨hu_cont, hu'_cont, _, hu_int, _⟩ := c2_neumann_deriv_eq (by norm_num) hu_c2 hu_bc
  let u' := derivWithin u (Icc 0 10)
  let g : ℝ → ℝ := fun x ↦ reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x)
  obtain ⟨_, _, hfrac_c⟩ := energy_den_cont hu_cont hv_cont hpos
  have hg_cont : ContinuousOn g (Icc 0 10) :=
    ((((continuousOn_const.mul (hu_cont.pow 2)).mul (continuousOn_const.sub hu_cont)).sub
      (continuousOn_const.mul hu_cont)).sub hfrac_c).congr
      fun _ _ ↦ reactionF₁_apply _ _ _ _ _ _
  by_contra hgt; push Not at hgt; rcases eq_or_lt_of_le hx₀.1 with rfl | hx0
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hg_cont 0 (left_mem_Icc.mpr (by norm_num))) (g 0 / 2) (half_pos hgt)
    let b : ℝ := min (δ / 2) 5; have hb_pos : 0 < b := lt_min (half_pos hδ) (by norm_num)
    have hb5 : b ≤ 5 := min_le_right _ _
    have hb_icc : Icc 0 b ⊆ Icc 0 10 := Icc_subset_Icc_right (by linarith)
    have hu'_anti : StrictAntiOn u' (Icc 0 b) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 b) (hu'_cont.mono hb_icc) fun t ht ↦ by
        rw [interior_Icc] at ht; have ht10 : t ∈ Ioo (0 : ℝ) 10 := ⟨ht.1, by linarith [ht.2]⟩
        have hsub := hball (hb_icc (Ioo_subset_Icc_self ht)) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
          exact lt_trans ht.2 ((min_le_left _ _).trans_lt (half_lt_self hδ)))
        rw [Real.dist_eq] at hsub; rw [(hu_int t ht10).2.2.2.2.1.deriv]
        nlinarith [hode t ht10, (abs_lt.mp hsub).1]
    have hu_anti : StrictAntiOn u (Icc 0 b) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 b) (hu_cont.mono hb_icc) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [← (hu_int t ⟨ht.1, by linarith [ht.2]⟩).2.2.2.1]
        linarith [hu'_anti (left_mem_Icc.mpr hb_pos.le) (Ioo_subset_Icc_self ht) ht.1, hu_bc.1]
    exact (hu_anti (left_mem_Icc.mpr hb_pos.le) (right_mem_Icc.mpr hb_pos.le) hb_pos).not_ge
      (hmin (hb_icc (right_mem_Icc.mpr hb_pos.le)))
  · rcases eq_or_lt_of_le hx₀.2 with rfl | hx10
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hg_cont 10 (right_mem_Icc.mpr (by norm_num))) (g 10 / 2) (half_pos hgt)
      let a : ℝ := max (10 - δ / 2) 5; have ha_lt : a < 10 := max_lt (by linarith) (by norm_num)
      have ha5 : 5 ≤ a := le_max_right _ _
      have ha_icc : Icc a 10 ⊆ Icc 0 10 := Icc_subset_Icc_left (by linarith)
      have hu'_anti : StrictAntiOn u' (Icc a 10) :=
        strictAntiOn_of_deriv_neg (convex_Icc a 10) (hu'_cont.mono ha_icc) fun t ht ↦ by
          rw [interior_Icc] at ht; have ht10 : t ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [ht.1], ht.2⟩
          have hsub := hball (ha_icc (Ioo_subset_Icc_self ht)) (by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
            linarith [(le_max_left (10 - δ / 2) 5).trans ht.1.le])
          rw [Real.dist_eq] at hsub; rw [(hu_int t ht10).2.2.2.2.1.deriv]
          nlinarith [hode t ht10, (abs_lt.mp hsub).1]
      have hu_mono : StrictMonoOn u (Icc a 10) :=
        strictMonoOn_of_deriv_pos (convex_Icc a 10) (hu_cont.mono ha_icc) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [← (hu_int t ⟨by linarith [ht.1], ht.2⟩).2.2.2.1]
          linarith [hu'_anti (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr ha_lt.le) ht.2, hu_bc.2]
      exact (hu_mono (left_mem_Icc.mpr ha_lt.le) (right_mem_Icc.mpr ha_lt.le) ha_lt).not_ge
        (hmin (ha_icc (left_mem_Icc.mpr ha_lt.le)))
    · have hdd := TauCeti.deriv_deriv_nonneg_of_isLocalMin (hu_int x₀ ⟨hx0, hx10⟩).1.continuousAt
        (hmin.isLocalMin (Icc_mem_nhds hx0 hx10))
      have heq := hode x₀ ⟨hx0, hx10⟩; nlinarith

private lemma abs_sub_le_of_hasDerivAt_bound {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 10)) (hf' : ContinuousOn f' (Icc 0 10))
    (hg : ContinuousOn g (Icc 0 10)) (hderiv : ∀ t ∈ Ioo (0 : ℝ) 10, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 10, |f' t| ≤ g t)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 10) (hb : b ∈ Icc (0 : ℝ) 10) :
    |f b - f a| ≤ ∫ t in (0 : ℝ)..10, g t := by
  have hord : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) 10 → q ∈ Icc (0 : ℝ) 10 → p ≤ q →
      |f q - f p| ≤ ∫ t in (0 : ℝ)..10, g t := fun {p q} hp hq hpq ↦ by
    have hsub : Icc p q ⊆ Icc 0 10 := Icc_subset_Icc hp.1 hq.2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hf.mono hsub)
      (fun t ht ↦ hderiv t (Ioo_subset_Ioo hp.1 hq.2 ht))
      ((hf'.mono hsub).intervalIntegrable_of_Icc hpq)]
    exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hpq (f := f')).trans
      ((intervalIntegral.integral_mono_on hpq ((hf'.mono hsub).abs.intervalIntegrable_of_Icc hpq)
        ((hg.mono hsub).intervalIntegrable_of_Icc hpq) fun t ht ↦ hbd t (hsub ht)).trans
        (intervalIntegral.integral_mono_interval hp.1 hpq hq.2
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact (abs_nonneg (f' t)).trans (hbd t (Ioc_subset_Icc_self ht)))
          (hg.intervalIntegrable_of_Icc (by norm_num))))
  exact (le_total a b).elim (hord ha hb) fun hba ↦ by rw [abs_sub_comm]; exact hord hb ha hba

private lemma energy_persistence_F2_int_zero {d₂ : ℝ} {u v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Icc 0 10)) (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hF2_cont : ContinuousOn (fun x ↦ reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x)) (Icc 0 10))
    (hode2 : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₂ * deriv (deriv v) x + reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0)
    (hv_bc : derivWithin v (Icc 0 10) 0 = 0 ∧ derivWithin v (Icc 0 10) 10 = 0) :
    (∫ x in (0 : ℝ)..10, reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0) ∧
      ∃ xStar ∈ Icc (0 : ℝ) 10, 1 / 2 < u xStar := by
  obtain ⟨_, hv'_cont, hv''_cont, hv_int, _⟩ := c2_neumann_deriv_eq (by norm_num) hv_c2 hv_bc
  have hftc : ∫ x in (0 : ℝ)..10, derivWithin (derivWithin v (Icc 0 10)) (Icc 0 10) x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hv'_cont
      (fun x hx ↦ (hv_int x hx).2.2.2.2.1.congr_deriv (hv_int x hx).2.2.2.2.2.symm)
      (hv''_cont.intervalIntegrable_of_Icc (by norm_num)), hv_bc.2, hv_bc.1, sub_self]
  have hint0 : ∫ x in (0 : ℝ)..10, reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..10, reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) =
        -d₂ * ∫ x in (0 : ℝ)..10, derivWithin (derivWithin v (Icc 0 10)) (Icc 0 10) x := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 10)] with x hx10 hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, lt_of_le_of_ne hx.2 hx10⟩
      rw [(hv_int x hx').2.2.2.2.2]; linarith [hode2 x hx']
    rw [hcongr, hftc, mul_zero]
  refine ⟨hint0, ?_⟩; by_contra hall; push Not at hall
  have hneg : ∀ x ∈ Icc (0 : ℝ) 10, 0 < -reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) :=
    fun x hx ↦ by
      rw [reactionF₂_apply]
      have hden : 0 < 1 / 2 + u x + 625 / 16172 * v x := by linarith [(hpos x hx).1, (hpos x hx).2]
      have hlt : 2 * u x * v x / (1 / 2 + u x + 625 / 16172 * v x) < v x := by
        rw [div_lt_iff₀ hden]; nlinarith [hall x hx, (hpos x hx).2]
      linarith
  have hpos_int := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 10) hF2_cont.neg
    (fun x hx ↦ (hneg x (Ioc_subset_Icc_self hx)).le)
    ⟨0, left_mem_Icc.mpr (by norm_num), hneg 0 (left_mem_Icc.mpr (by norm_num))⟩
  change 0 < ∫ x in (0 : ℝ)..10, -reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) at hpos_int
  rw [intervalIntegral.integral_neg, hint0, neg_zero] at hpos_int; exact hpos_int.false

private lemma energy_persistence_prey_lb {d₁ : ℝ} (hd₁ : 1 ≤ d₁) {u v : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 10)) (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hu_ub : ∀ x ∈ Icc (0 : ℝ) 10, u x < 19 / 24)
    (hode1 : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₁ * deriv (deriv u) x + reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) = 0)
    (hu_bc : derivWithin u (Icc 0 10) 0 = 0 ∧ derivWithin u (Icc 0 10) 10 = 0)
    {xStar : ℝ} (hxStar : xStar ∈ Icc (0 : ℝ) 10) (hu_xStar : 1 / 2 < u xStar) :
    ∀ x ∈ Icc (0 : ℝ) 10, (4 * Real.exp 52)⁻¹ < u x := by
  obtain ⟨hu_cont, hu'_cont, _, hu_int, _⟩ := c2_neumann_deriv_eq (by norm_num) hu_c2 hu_bc
  let φ : ℝ → ℝ := fun x ↦ (derivWithin u (Icc 0 10) x / u x) ^ 2
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) ((hu'_cont.div hu_cont fun x hx ↦ (hpos x hx).1.ne').pow 2)
  have hφ0_le : φ x₀ ≤ (26 / 5) ^ 2 := by
    rcases (sq_nonneg (derivWithin u (Icc 0 10) x₀ / u x₀)).eq_or_lt with h0 | hpos_φ
    · dsimp [φ]; rw [← h0]; norm_num
    · have hx₀_ioo : x₀ ∈ Ioo (0 : ℝ) 10 :=
        ⟨lt_of_le_of_ne hx₀.1 (by rintro rfl; simp [hu_bc.1] at hpos_φ),
         lt_of_le_of_ne hx₀.2 (by rintro rfl; simp [hu_bc.2] at hpos_φ)⟩
      obtain ⟨hd_u, _, _, hu'_eq, hdu', _⟩ := hu_int x₀ hx₀_ioo
      have hu_pos0 : 0 < u x₀ := (hpos x₀ hx₀).1
      have hdu_ev : deriv u =ᶠ[𝓝 x₀] derivWithin u (Icc 0 10) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₀_ioo) fun y hy ↦ (hu_int y hy).2.2.2.1.symm
      have hev : (fun x ↦ (deriv u x / u x) ^ 2) =ᶠ[𝓝 x₀] φ :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₀_ioo) fun y hy ↦ by
          dsimp [φ]; rw [(hu_int y hy).2.2.2.1]
      have hder0 := ((hx₀_max.isLocalMax (Icc_mem_nhds hx₀_ioo.1 hx₀_ioo.2)).congr
        hev.symm).hasDerivAt_eq_zero (((hdu'.congr_of_eventuallyEq hdu_ev).div
        hd_u.hasDerivAt hu_pos0.ne').fun_pow 2)
      have hq_ne : deriv u x₀ / u x₀ ≠ 0 := fun hq ↦ by rw [hu'_eq, hq] at hpos_φ; simp at hpos_φ
      have hnum0 : deriv (deriv u) x₀ * u x₀ - deriv u x₀ * deriv u x₀ = 0 := by
        have hmul0 : (2 * (deriv u x₀ / u x₀) ^ 1) *
            ((deriv (deriv u) x₀ * u x₀ - deriv u x₀ * deriv u x₀) / u x₀ ^ 2) = 0 := by
          simpa using hder0
        exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left
          (mul_ne_zero two_ne_zero (by simpa using hq_ne)))).resolve_right
          (pow_ne_zero 2 hu_pos0.ne')
      have hφ_eq : φ x₀ = deriv (deriv u) x₀ / u x₀ := by
        dsimp [φ]; rw [hu'_eq]; field_simp [hu_pos0.ne']; linarith
      have hdd_pos : 0 < deriv (deriv u) x₀ := by
        have h0 : 0 < φ x₀ * u x₀ := mul_pos hpos_φ hu_pos0
        rwa [hφ_eq, div_mul_cancel₀ _ hu_pos0.ne'] at h0
      have heq0 := hode1 x₀ hx₀_ioo; rw [reactionF₁_apply] at heq0
      have hu_lt1 : u x₀ < 1 := (hu_ub x₀ hx₀).trans (by norm_num)
      have hdiv_le : v x₀ / (1 / 2 + u x₀ + 625 / 16172 * v x₀) ≤ 16172 / 625 := by
        rw [div_le_iff₀ (by linarith [(hpos x₀ hx₀).2])]; nlinarith
      have hrew : -(reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x₀) (v x₀)) / u x₀ =
          1 + v x₀ / (1 / 2 + u x₀ + 625 / 16172 * v x₀) - 6 * u x₀ * (1 - u x₀) := by
        rw [reactionF₁_apply]; field_simp [hu_pos0.ne']; ring
      have hdd_neg : deriv (deriv u) x₀ ≤ -reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x₀) (v x₀) := by
        rw [reactionF₁_apply]; linarith [le_mul_of_one_le_left hdd_pos.le hd₁]
      linarith [hφ_eq, hrew, hdiv_le, div_le_div_of_nonneg_right hdd_neg hu_pos0.le,
        show 0 ≤ 6 * u x₀ * (1 - u x₀) by nlinarith]
  have hlog_bd : ∀ t ∈ Icc (0 : ℝ) 10, |derivWithin u (Icc 0 10) t / u t| ≤ 26 / 5 := fun t ht ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 26 / 5), sq_abs]
    exact (hx₀_max ht).trans hφ0_le
  intro x hx; have hlog_abs : |Real.log (u xStar) - Real.log (u x)| ≤ 52 := by
    have h := abs_sub_le_of_hasDerivAt_bound
      (Real.continuousOn_log.comp hu_cont fun y hy ↦ (hpos y hy).1.ne')
      (hu'_cont.div hu_cont fun y hy ↦ (hpos y hy).1.ne') continuousOn_const
      (fun t ht ↦ ((hu_int t ht).2.2.1).log (hpos t (Ioo_subset_Icc_self ht)).1.ne')
      hlog_bd hx hxStar
    change |Real.log (u xStar) - Real.log (u x)| ≤ _ at h
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h; linarith
  have hlog_low : Real.log (1 / 2) - 52 < Real.log (u x) := by
    linarith [(Real.log_lt_log_iff (by norm_num) (hpos xStar hxStar).1).mpr hu_xStar,
      (abs_le.mp hlog_abs).2]
  have hM_lt : (4 * Real.exp 52)⁻¹ < (1 / 2) * Real.exp (-52) := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) * (Real.exp 52)⁻¹ = (2 * Real.exp 52)⁻¹ by ring]
    exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_pos 52])
  refine hM_lt.trans ((Real.log_lt_log_iff (by positivity) (hpos x hx).1).mp ?_)
  rw [Real.log_mul (by norm_num) (Real.exp_pos (-52)).ne', Real.log_exp]; exact hlog_low

private lemma energy_persistence_v_max_gt {d₁ : ℝ} (hd₁ : 1 ≤ d₁) {u v : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 10)) (hv_cont : ContinuousOn v (Icc 0 10))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hu_ub : ∀ x ∈ Icc (0 : ℝ) 10, u x < axialRoot₁ 6 1)
    (hF2_cont : ContinuousOn (fun x ↦ reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x)) (Icc 0 10))
    (hF2_int_zero : ∫ x in (0 : ℝ)..10, reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0)
    (hode1 : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₁ * deriv (deriv u) x + reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) = 0)
    (hu_bc : derivWithin u (Icc 0 10) 0 = 0 ∧ derivWithin u (Icc 0 10) 10 = 0)
    {xStar xv_max : ℝ} (hxStar : xStar ∈ Icc (0 : ℝ) 10) (hxv_max : xv_max ∈ Icc (0 : ℝ) 10)
    (hu_xStar : 1 / 2 < u xStar) (hxv_isMax : IsMaxOn v (Icc 0 10) xv_max) :
    1 / 4000 < v xv_max := by
  by_contra hv_le; push Not at hv_le
  set v_max := v xv_max; have hv_pos_max : 0 < v_max := (hpos xv_max hxv_max).2
  obtain ⟨hu_cont, hu'_cont, hu''_cont, hu_int, hu_crit⟩ :=
    c2_neumann_deriv_eq (by norm_num) hu_c2 hu_bc
  let u' := derivWithin u (Icc 0 10); let u'' := derivWithin u' (Icc 0 10)
  obtain ⟨hu1_gt, hu1_lt, hu2_lt, hsq12⟩ := axialRoot₁_6_1_bounds
  obtain ⟨hden_pos, _, hfrac_c⟩ := energy_den_cont hu_cont hv_cont hpos
  have hi1 : IntervalIntegrable (fun x ↦ u' x ^ 2) volume 0 10 :=
    (hu'_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable (fun x ↦ u x * u'' x) volume 0 10 :=
    (hu_cont.mul hu''_cont).intervalIntegrable_of_Icc (by norm_num)
  have hibp : d₁ * ∫ x in (0 : ℝ)..10, u' x ^ 2 =
      ∫ x in (0 : ℝ)..10, u x * reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (hu_cont.mul hu'_cont) (fun x hx ↦ by
        obtain ⟨_, _, hdu, _, hdu', hu''_eq⟩ := hu_int x hx
        exact (hdu.fun_mul hdu').congr_deriv (by rw [← hu''_eq]; ring)) (hi1.add hi2)
    rw [show (u * u') 10 = 0 by simp [u', hu_bc.2], show (u * u') 0 = 0 by simp [u', hu_bc.1],
      sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
    have hcongr : ∫ x in (0 : ℝ)..10, u x * reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) =
        -d₁ * ∫ x in (0 : ℝ)..10, u x * u'' x := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 10)] with x hx10 hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, lt_of_le_of_ne hx.2 hx10⟩
      dsimp only [u'']; rw [(hu_int x hx').2.2.2.2.2]; linear_combination u x * hode1 x hx'
    rw [hcongr]; linear_combination d₁ * hftc
  have hu_int_sq : ∫ x in (0 : ℝ)..10, u' x ^ 2 ≤ 60 := by
    have h1 : ContinuousOn (fun x ↦ (6 : ℝ) * u x ^ 2 * (1 - u x) - 1 * u x) (Icc 0 10) :=
      ((continuousOn_const.mul (hu_cont.pow 2)).mul (continuousOn_const.sub hu_cont)).sub
        (continuousOn_const.mul hu_cont)
    have hF1_c : ContinuousOn (fun x ↦ u x * reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x))
        (Icc 0 10) := (hu_cont.mul (h1.sub hfrac_c)).congr fun _ _ ↦ by rw [reactionF₁_apply]; rfl
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 10)
      (hF1_c.intervalIntegrable_of_Icc (by norm_num)) (intervalIntegrable_const (μ := volume))
      fun x hx ↦ show u x * reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) ≤ 6 by
        rw [reactionF₁_apply]; have : u x < 1 := (hu_ub x hx).trans (hu1_lt.trans (by norm_num))
        have : 0 ≤ u x * v x / (1 / 2 + u x + 625 / 16172 * v x) :=
          div_nonneg (mul_nonneg (hpos x hx).1.le (hpos x hx).2.le) (by linarith [hden_pos x hx])
        nlinarith [(hpos x hx).1]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have h_nn : 0 ≤ ∫ x in (0 : ℝ)..10, u' x ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    linarith [le_mul_of_one_le_left h_nn hd₁, hibp, hle]
  have hcs : ∫ x in (0 : ℝ)..10, |u' x| < 25 := by
    let I : ℝ := ∫ x in (0 : ℝ)..10, |u' x|
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
    have hi_abs : IntervalIntegrable (fun x ↦ |u' x|) volume 0 10 :=
      hu'_cont.abs.intervalIntegrable_of_Icc (by norm_num)
    have hq : 0 ≤ ∫ x in (0 : ℝ)..10, (|u' x| - I / 10) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    rw [show (fun x ↦ (|u' x| - I / 10) ^ 2) = fun x ↦ u' x ^ 2 - (2 * (I / 10)) * |u' x| +
          (I / 10) ^ 2 by ext x; rw [sub_sq, sq_abs]; ring,
      intervalIntegral.integral_add (hi1.sub (hi_abs.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 (hi_abs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hq
    change 0 ≤ (∫ x in (0 : ℝ)..10, u' x ^ 2) - 2 * (I / 10) * I + 10 * (I / 10) ^ 2 at hq
    exact (sq_lt_sq₀ hI_nn (by norm_num)).mp (by linarith)
  let V : ℝ → ℝ := fun y ↦ -(3 / 2) * y ^ 4 + 2 * y ^ 3 - (1 / 2) * y ^ 2
  have hdV : ∀ y : ℝ, HasDerivAt V (-6 * y ^ 3 + 6 * y ^ 2 - y) y := fun y ↦
    (((hasDerivAt_pow 4 y).const_mul (-(3 / 2 : ℝ))).add
      ((hasDerivAt_pow 3 y).const_mul (2 : ℝ)) |>.sub
      ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  let E : ℝ → ℝ := fun x ↦ (d₁ / 2) * u' x ^ 2 + V (u x)
  obtain ⟨xu_min, hxu_min, hxu_isMin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hu_cont
  obtain ⟨xu_max, hxu_max, hxu_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hu_cont
  have hV_max : 1 / 32 ≤ V (u xu_max) := by
    have hV_mono : MonotoneOn V (Icc (1 / 2) (axialRoot₁ 6 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [V]; fun_prop)
        (fun y _ ↦ (hdV y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [interior_Icc] at hy; rw [(hdV y).deriv]; have hpoly : -6 * y ^ 3 + 6 * y ^ 2 - y =
          -6 * y * (y - axialRoot₁ 6 1) * (y - axialRoot₂ 6 1) := by
        rw [axialRoot₁_def, axialRoot₂_def, show -6 * y *
            (y - (6 + Real.sqrt (6 ^ 2 - 4 * 6 * 1)) / (2 * 6)) *
            (y - (6 - Real.sqrt (6 ^ 2 - 4 * 6 * 1)) / (2 * 6)) =
            -6 * y ^ 3 + 6 * y ^ 2 - (36 - Real.sqrt (6 ^ 2 - 4 * 6 * 1) ^ 2) / 24 * y by ring,
          hsq12]; ring
      rw [hpoly]; exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hy.1])) (by linarith [hy.2]))
        (by linarith [hy.1, hu2_lt])
    exact (by dsimp [V]; norm_num : (1 / 32 : ℝ) = V (1 / 2)) ▸ hV_mono ⟨le_rfl, hu1_gt.le⟩
      ⟨(hu_xStar.trans_le (hxu_isMax hxStar)).le, (hu_ub xu_max hxu_max).le⟩
      (hu_xStar.trans_le (hxu_isMax hxStar)).le
  have hE_diff : |E xu_max - E xu_min| ≤ 50 * v_max := by
    have hE_c : ContinuousOn E (Icc 0 10) := (continuousOn_const.mul (hu'_cont.pow 2)).add
      ((by dsimp [V]; fun_prop : Continuous V).comp_continuousOn hu_cont)
    have hE_d : ∀ t ∈ Ioo (0 : ℝ) 10,
        HasDerivAt E (u t * v t / (1 / 2 + u t + 625 / 16172 * v t) * u' t) t := fun t ht ↦ by
      obtain ⟨_, _, hdu, _, hdu', _⟩ := hu_int t ht
      have hkin := ((hdu'.fun_pow 2).const_mul (d₁ / 2)).congr_deriv (by
        change (d₁ / 2) * (2 * u' t ^ 1 * deriv (deriv u) t) = d₁ * deriv (deriv u) t * u' t; ring)
      refine (hkin.add ((hdV (u t)).comp t hdu)).congr_deriv ?_
      have heq := hode1 t ht; rw [reactionF₁_apply] at heq; linear_combination u' t * heq
    have hE_bd : ∀ t ∈ Icc (0 : ℝ) 10,
        |u t * v t / (1 / 2 + u t + 625 / 16172 * v t) * u' t| ≤ 2 * v_max * |u' t| := fun t ht ↦ by
      have hut_lt1 : u t < 1 := (hu_ub t ht).trans (hu1_lt.trans (by norm_num))
      have hfac_nn : 0 ≤ u t * v t / (1 / 2 + u t + 625 / 16172 * v t) :=
        div_nonneg (mul_nonneg (hpos t ht).1.le (hpos t ht).2.le) (by linarith [hden_pos t ht])
      have hfac_le : u t * v t / (1 / 2 + u t + 625 / 16172 * v t) ≤ 2 * v_max :=
        (div_le_div₀ (mul_nonneg zero_le_one hv_pos_max.le)
          (mul_le_mul hut_lt1.le (hxv_isMax ht) (hpos t ht).2.le zero_le_one)
          (by norm_num) (hden_pos t ht)).trans_eq (by ring)
      rw [abs_mul, abs_of_nonneg hfac_nn]; exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)
    have hbound : |E xu_max - E xu_min| ≤ ∫ t in (0 : ℝ)..10, 2 * v_max * |u' t| :=
      abs_sub_le_of_hasDerivAt_bound hE_c (hfrac_c.mul hu'_cont)
        (continuousOn_const.mul hu'_cont.abs) hE_d hE_bd hxu_min hxu_max
    rw [intervalIntegral.integral_const_mul] at hbound; exact hbound.trans (by nlinarith [hcs])
  have hE_min : E xu_min = V (u xu_min) := by simp [E, u', hu_crit _ hxu_min (.inl hxu_isMin)]
  have hE_max : E xu_max = V (u xu_max) := by simp [E, u', hu_crit _ hxu_max (.inr hxu_isMax)]
  have hV_min_pos : 0 < V (u xu_min) := by
    rw [hE_min, hE_max] at hE_diff; linarith only [hV_max, hv_le, (abs_le.mp hE_diff).2]
  have hu_min_gt_third : 1 / 3 < u xu_min := by
    rw [show V (u xu_min) = -(1 / 2) * u xu_min ^ 2 * ((3 * u xu_min - 1) * (u xu_min - 1)) by
      dsimp [V]; ring] at hV_min_pos
    have hu_lt1 : u xu_min < 1 := (hu_ub xu_min hxu_min).trans (hu1_lt.trans (by norm_num))
    by_contra hle; push Not at hle
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 3 * u xu_min - 1 ≤ 0)
      (by linarith : u xu_min - 1 ≤ 0), sq_nonneg (u xu_min), hV_min_pos]
  have hF1_np := prey_reaction_nonpos_at_min (by linarith) hu_c2 hv_cont hpos hode1 hu_bc
    hxu_min hxu_isMin
  rw [reactionF₁_apply] at hF1_np
  have hdiv_min : 6 * u xu_min * (1 - u xu_min) - 1 ≤ 3 / 10000 := by
    have h1 : 6 * u xu_min * (1 - u xu_min) - 1 ≤
        v xu_min / (1 / 2 + u xu_min + 625 / 16172 * v xu_min) :=
      le_of_mul_le_mul_left (by
        linarith [hF1_np, mul_div_assoc (u xu_min) (v xu_min)
          (1 / 2 + u xu_min + 625 / 16172 * v xu_min)]) (hpos xu_min hxu_min).1
    exact h1.trans ((div_le_div₀ (by norm_num) ((hxv_isMax hxu_min).trans hv_le) (by norm_num)
      (show (5 / 6 : ℝ) ≤ 1 / 2 + u xu_min + 625 / 16172 * v xu_min by
        linarith [(hpos xu_min hxu_min).2])).trans_eq (by norm_num))
  have hu_min_gt_34 : 3 / 4 < u xu_min := by
    by_contra hle; push Not at hle
    have hfac : 6 * u xu_min * (1 - u xu_min) - 1 =
        1 / 8 + (3 - 4 * u xu_min) * (12 * u xu_min - 3) / 8 := by ring
    linarith [show 1 / 8 ≤ 6 * u xu_min * (1 - u xu_min) - 1 by rw [hfac]; nlinarith]
  have hF2_pos_all : ∀ x ∈ Icc (0 : ℝ) 10, 0 < reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) :=
    fun x hx ↦ by
      rw [reactionF₂_apply]
      have hgt : v x < 2 * u x * v x / (1 / 2 + u x + 625 / 16172 * v x) := by
        rw [lt_div_iff₀ (by linarith [hu_min_gt_34.trans_le (hxu_isMin hx), (hpos x hx).2])]
        nlinarith [hu_min_gt_34.trans_le (hxu_isMin hx),
          (hxv_isMax hx).trans hv_le, (hpos x hx).2]
      linarith
  exact (intervalIntegral.integral_pos (by norm_num) hF2_cont
    (fun x hx ↦ (hF2_pos_all x (Ioc_subset_Icc_self hx)).le)
    ⟨0, left_mem_Icc.mpr (by norm_num),
      hF2_pos_all 0 (left_mem_Icc.mpr (by norm_num))⟩).ne' hF2_int_zero

private lemma energy_persistence_pred_lb {d₂ : ℝ} (hd₂ : 200 ≤ d₂) {u v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Icc 0 10)) (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hode2 : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₂ * deriv (deriv v) x + reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0)
    (hv_bc : derivWithin v (Icc 0 10) 0 = 0 ∧ derivWithin v (Icc 0 10) 10 = 0)
    {xv_max : ℝ} (hxv_max : xv_max ∈ Icc (0 : ℝ) 10) (hxv_isMax : IsMaxOn v (Icc 0 10) xv_max)
    (hv_max_lt : 1 / 4000 < v xv_max) :
    ∀ x ∈ Icc (0 : ℝ) 10, (4 * Real.exp 52)⁻¹ < v x := by
  set v_max := v xv_max
  obtain ⟨hv_cont, hv'_cont, hv''_cont, hv_int, _⟩ := c2_neumann_deriv_eq (by norm_num) hv_c2 hv_bc
  let v' := derivWithin v (Icc 0 10); let v'' := derivWithin v' (Icc 0 10)
  have hd₂_pos : 0 < d₂ := by linarith
  have hv''_bd : ∀ t ∈ Ioo (0 : ℝ) 10, |deriv (deriv v) t| ≤ v_max / 200 := fun t ht ↦ by
    have ht_icc := Ioo_subset_Icc_self ht
    have hveq := hode2 t ht; rw [reactionF₂_apply] at hveq
    have hden_pos : 0 < (1 / 2 : ℝ) + u t + 625 / 16172 * v t := by
      linarith [(hpos t ht_icc).1, (hpos t ht_icc).2]
    have hfrac_nn : 0 ≤ 2 * u t * v t / (1 / 2 + u t + 625 / 16172 * v t) :=
      div_nonneg (mul_nonneg (by linarith [(hpos t ht_icc).1]) (hpos t ht_icc).2.le) hden_pos.le
    have hfrac_le : 2 * u t * v t / (1 / 2 + u t + 625 / 16172 * v t) ≤ 2 * v t := by
      rw [div_le_iff₀ hden_pos]; nlinarith [(hpos t ht_icc).1, (hpos t ht_icc).2]
    have hv_le_max : v t ≤ v_max := hxv_isMax ht_icc
    have h1 : |d₂ * deriv (deriv v) t| ≤ v_max := by
      rw [show d₂ * deriv (deriv v) t = v t - 2 * u t * v t / (1 / 2 + u t + 625 / 16172 * v t)
          by linarith, abs_le]; exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hd₂_pos] at h1; nlinarith [abs_nonneg (deriv (deriv v) t)]
  have hv'_bd : ∀ t ∈ Icc (0 : ℝ) 10, |v' t| ≤ t * (v_max / 200) := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Icc 0 10 := Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hv'_cont.mono hsub)
      (fun s hs ↦ (hv_int s (Ioo_subset_Ioo_right ht.2 hs)).2.2.2.2.1.congr_deriv
        (hv_int s (Ioo_subset_Ioo_right ht.2 hs)).2.2.2.2.2.symm)
      ((hv''_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    rw [hv_bc.1, sub_zero] at hftc; dsimp only [v']; rw [← hftc]
    have hle : ∫ s in (0 : ℝ)..t, |v'' s| ≤ ∫ _ in (0 : ℝ)..t, v_max / 200 := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((hv''_cont.mono hsub).abs.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae ((by rw [ae_iff]; simp : ∀ᵐ s : ℝ, s ≠ 0).and
          (by rw [ae_iff]; simp : ∀ᵐ s : ℝ, s ≠ t))] with s hs ⟨hs0, hst⟩
      have hs_oo : s ∈ Ioo (0 : ℝ) 10 :=
        ⟨lt_of_le_of_ne hs.1 hs0.symm, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩
      dsimp only [v'']; rw [(hv_int s hs_oo).2.2.2.2.2]; exact hv''_bd s hs_oo
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1 (f := v'')).trans hle
  have hM_lt_v : (4 * Real.exp 52)⁻¹ < 3 / 16000 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 52) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith [Real.exp_pos 52]
  have hint_bound : ∫ t in (0 : ℝ)..10, t * (v_max / 200) = v_max / 4 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 10)
      ((continuous_pow 2).div_const 2).continuousOn
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ t) (Icc 0 10)).intervalIntegrable_of_Icc
        (by norm_num))
    rw [intervalIntegral.integral_mul_const, show ∫ t in (0 : ℝ)..10, t = 50 by linarith]; ring
  intro x hx; have hpair : |v_max - v x| ≤ ∫ t in (0 : ℝ)..10, t * (v_max / 200) :=
    abs_sub_le_of_hasDerivAt_bound hv_cont hv'_cont (continuousOn_id.mul continuousOn_const)
      (fun t ht ↦ (hv_int t ht).2.2.1) hv'_bd hx hxv_max
  rw [hint_bound] at hpair; linarith [(le_abs_self _).trans hpair]

/-- **Constructive uniform persistence lemma** for `η = 1, σ = 6, γ = 2, α = 1 / 2,
β = 625 / 16172, L = 10` and `M = 4 * Real.exp 52`: any strictly positive `C²` classical Neumann
steady state `(u, v)` of `d₁ u'' + F₁(u, v) = 0, d₂ v'' + F₂(u, v) = 0` with `1 ≤ d₁` and
`200 ≤ d₂` satisfies `M⁻¹ < u x < M` and `M⁻¹ < v x < M` for all `x ∈ [0, 10]`. -/
theorem energy_persistence_lemma {d₁ d₂ : ℝ} (hd₁ : 1 ≤ d₁) (hd₂ : 200 ≤ d₂)
    {u v : ℝ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 10)) (hv_c2 : ContDiffOn ℝ 2 v (Icc 0 10))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 10, 0 < u x ∧ 0 < v x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 10,
      d₁ * deriv (deriv u) x + reactionF₁ 6 1 (1 / 2) (625 / 16172) (u x) (v x) = 0 ∧
      d₂ * deriv (deriv v) x + reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x) = 0)
    (hu_bc : derivWithin u (Icc 0 10) 0 = 0 ∧ derivWithin u (Icc 0 10) 10 = 0)
    (hv_bc : derivWithin v (Icc 0 10) 0 = 0 ∧ derivWithin v (Icc 0 10) 10 = 0) :
    let M : ℝ := 4 * Real.exp 52
    ∀ x ∈ Icc (0 : ℝ) 10, M⁻¹ < u x ∧ u x < M ∧ M⁻¹ < v x ∧ v x < M := by
  intro M
  have hd₁_pos : 0 < d₁ := zero_lt_one.trans_le hd₁; have hd₂_pos : 0 < d₂ := by linarith
  obtain ⟨_, hu1_lt, _, _⟩ := axialRoot₁_6_1_bounds
  have hM_gt8 : 8 < M := by dsimp [M]; linarith [Real.add_one_le_exp (52 : ℝ)]
  set s := Real.sqrt d₁; have hs_pos : 0 < s := Real.sqrt_pos.mpr hd₁_pos
  have hsol_r := rescale_steadyState_of_pde hd₁_pos (by norm_num : (0 : ℝ) < 10) hu_c2 hv_c2 hode
    hu_bc hv_bc
  obtain ⟨hu_r_lt, _, _, hv_r_lt, _⟩ := coexisting_neumannSteadyState_bounds
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 625 / 16172) (by norm_num : (1 : ℝ) < 2)
    (div_pos hd₂_pos hd₁_pos) (div_pos (by norm_num) hs_pos) hsol_r fun y hy ↦
      hpos (s * y) ⟨mul_nonneg hs_pos.le hy.1,
        (mul_le_mul_of_nonneg_left hy.2 hs_pos.le).trans_eq (mul_div_cancel₀ 10 hs_pos.ne')⟩
  have hu_lt_u1 : ∀ x ∈ Icc (0 : ℝ) 10, u x < axialRoot₁ 6 1 := fun x hx ↦
    mul_div_cancel₀ x hs_pos.ne' ▸ hu_r_lt (x / s)
      ⟨div_nonneg hx.1 hs_pos.le, div_le_div_of_nonneg_right hx.2 hs_pos.le⟩
  have hu_ub : ∀ x ∈ Icc (0 : ℝ) 10, u x < 19 / 24 := fun x hx ↦ (hu_lt_u1 x hx).trans hu1_lt
  have hv_ub : ∀ x ∈ Icc (0 : ℝ) 10, v x < 8 := fun x hx ↦ by
    have := mul_div_cancel₀ x hs_pos.ne' ▸ hv_r_lt (x / s)
      ⟨div_nonneg hx.1 hs_pos.le, div_le_div_of_nonneg_right hx.2 hs_pos.le⟩; linarith
  obtain ⟨_, _, hfrac_c⟩ := energy_den_cont hu_c2.continuousOn hv_c2.continuousOn hpos
  have hF2_cont : ContinuousOn
      (fun x ↦ reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x)) (Icc 0 10) := by
    rw [show (fun x ↦ reactionF₂ (1 / 2) (625 / 16172) 2 (u x) (v x)) =
        fun x ↦ 2 * (u x * v x / (1 / 2 + u x + 625 / 16172 * v x)) - v x by
      ext x; rw [reactionF₂_apply]; ring]
    exact (continuousOn_const.mul hfrac_c).sub hv_c2.continuousOn
  obtain ⟨hF2_zero, xStar, hxStar, hu_xStar⟩ := energy_persistence_F2_int_zero hv_c2 hpos
    hF2_cont (fun x hx ↦ (hode x hx).2) hv_bc
  obtain ⟨xv_max, hxv_max, hxv_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hv_c2.continuousOn
  have hv_max_lt := energy_persistence_v_max_gt hd₁ hu_c2 hv_c2.continuousOn hpos hu_lt_u1 hF2_cont
    hF2_zero (fun x hx ↦ (hode x hx).1) hu_bc hxStar hxv_max hu_xStar hxv_isMax
  exact fun x hx ↦ ⟨energy_persistence_prey_lb hd₁ hu_c2 hpos hu_ub (fun x hx ↦ (hode x hx).1)
    hu_bc hxStar hu_xStar x hx, (hu_ub x hx).trans (by linarith),
    energy_persistence_pred_lb hd₂ hv_c2 hpos (fun x hx ↦ (hode x hx).2)
      hv_bc hxv_max hxv_isMax hv_max_lt x hx, (hv_ub x hx).trans (by linarith)⟩

/-- **Joint non-vacuity witness for repaired Theorem 7**: at
`η = 1, σ = 6, γ = 2, α = 1 / 2, β = 625 / 16172, u_* = 13 / 25, v_* = 8086 / 15625, d = 200,
L = 10` and `n₁ = 0, n₂ = 1`, all hypotheses of `exists_nonconstant_positive_neumannSteadyState`
hold jointly and unconditionally, yielding an actual non-constant strictly positive classical
Neumann steady state. -/
theorem theorem7_joint_nonvacuity_witness :
    let σ : ℝ := 6; let η : ℝ := 1; let α : ℝ := 1 / 2; let β : ℝ := 625 / 16172
    let γ : ℝ := 2; let d : ℝ := 200; let L : ℝ := 10
    let uStar : ℝ := 13 / 25; let vStar : ℝ := 8086 / 15625
    let J := equilibriumJacobian σ η α β γ uStar vStar
    let D₀ := homotopyStartDiffusion σ η α β γ L d uStar vStar
    IsInteriorEquilibrium σ η α β γ (uStar, vStar) ∧
      (∀ u v : ℝ, IsInteriorEquilibrium σ η α β γ (u, v) → u = uStar ∧ v = vStar) ∧
      (0 < J 0 0 ∧ 0 < J.det ∧ 2 * Real.sqrt (d * J.det) < d * J 0 0 + J 1 1) ∧
      (neumannEigenvalue L 0 < dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d ∧
        dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d < neumannEigenvalue L 1 ∧
        neumannEigenvalue L 1 < dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d ∧
        dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) d < neumannEigenvalue L 2 ∧
        Odd ((1 : ℕ) - 0)) ∧
      (∃ M > 1, constSteadyState L uStar vStar ∈ steadyStateBox L M ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ W ∈ frontier (steadyStateBox L M),
          steadyStateCompactMap σ η α β γ ((1 - τ) * D₀ + τ) ((1 - τ) * D₀ + τ * d)
            L (by norm_num) (by norm_num) (by norm_num) W ≠ W) ∧
      ∃ u v : ℝ → ℝ,
        IsNeumannSteadyState σ η α β γ d L u v ∧
        (∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) ∧
        (∃ x ∈ Icc 0 L, u x ≠ u 0 ∨ v x ≠ v 0) := by
  dsimp only; set J := equilibriumJacobian 6 1 (1 / 2) (625 / 16172) 2 (13 / 25) (8086 / 15625)
  have heq : IsInteriorEquilibrium 6 1 (1 / 2) (625 / 16172) 2 (13 / 25, 8086 / 15625) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num
  have huniq : ∀ u v : ℝ,
      IsInteriorEquilibrium 6 1 (1 / 2) (625 / 16172) 2 (u, v) →
        u = 13 / 25 ∧ v = 8086 / 15625 := fun u v huv ↦ by
    obtain ⟨hu_pos, _, _, hD, hnull1⟩ :=
      interiorEquilibrium_identities (by norm_num) (by norm_num) (by norm_num) (by norm_num) huv
    have hv_eq : v = (u - 1 / 2) * 16172 / 625 := by linarith
    have hcub : interiorCubic (1 / 2) (625 / 16172) 2 6 1 u = 0 := by
      rw [hD] at hnull1; have h1 := (eq_div_iff (mul_ne_zero two_ne_zero hu_pos.ne')).mp hnull1
      rw [hv_eq] at h1; rw [interiorCubic_apply]; linarith
    rw [show interiorCubic (1 / 2) (625 / 16172) 2 6 1 u =
        (u - 13 / 25) * (1875 / 4043 * (u - 6 / 25) ^ 2 + 7559 / 8086) by
      rw [interiorCubic_apply]; ring] at hcub
    have hu_eq : u = 13 / 25 := sub_eq_zero.mp ((mul_eq_zero.mp hcub).resolve_right
      (by positivity : 0 < 1875 / 4043 * (u - 6 / 25) ^ 2 + 7559 / 8086).ne')
    exact ⟨hu_eq, by rw [hv_eq, hu_eq]; norm_num⟩
  have ⟨hJ00, hJ01, hJ10, hJ11⟩ : J 0 0 = 31 / 250 ∧ J 0 1 = -51 / 104 ∧
      J 1 0 = 311 / 625 ∧ J 1 1 = -1 / 52 := by simp [J, equilibriumJacobian_def]; norm_num
  have hJ_det : J.det = 7853 / 32500 := by
    rw [Matrix.det_fin_two, hJ00, hJ01, hJ10, hJ11]; norm_num
  have hD_pos : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
    rw [← Matrix.det_fin_two, hJ_det]; norm_num
  have hhyp : 2 * Real.sqrt (200 * J.det) < 200 * J 0 0 + J 1 1 := by
    rw [hJ_det, hJ00, hJ11]; have hsq : Real.sqrt (200 * (7853 / 32500)) < 6443 / 520 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hk1_lo : (9 / 100 : ℝ) < neumannEigenvalue 10 1 :=
    (by norm_num : (9 / 100 : ℝ) = ((1 : ℕ) * 3 / 10) ^ 2).trans_lt
      (neumannEigenvalue_gt_of_le (L := 10) (by norm_num) le_rfl le_rfl)
  have hk1_hi : neumannEigenvalue 10 1 < 1 / 10 := by
    rw [neumannEigenvalue_apply]; push_cast; nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hk2_lo : (9 / 25 : ℝ) < neumannEigenvalue 10 2 :=
    (by norm_num : (9 / 25 : ℝ) = ((2 : ℕ) * 3 / 10) ^ 2).trans_lt
      (neumannEigenvalue_gt_of_le (L := 10) (by norm_num) (by decide : 1 ≤ 2) le_rfl)
  have hH1_neg :
      dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue 10 1) 200 < 0 := by
    rw [dispersionH_apply, hJ00, hJ01, hJ10, hJ11]
    exact mul_neg_of_pos_of_neg (by norm_num) (by nlinarith)
  have hH2_pos :
      0 < dispersionH (J 0 0) (J 0 1) (J 1 0) (J 1 1) (neumannEigenvalue 10 2) 200 := by
    rw [dispersionH_apply, hJ00, hJ01, hJ10, hJ11]; exact mul_pos (by norm_num) (by nlinarith)
  obtain ⟨hk0_lt_km, hkm_lt_k1, hk1_lt_kp, hkp_lt_k2⟩ :=
    neumann_dispersion_order_of_H_sign (by norm_num) (by norm_num) hD_pos
      (by rwa [← Matrix.det_fin_two]) hH1_neg hH2_pos
  have hpers :
      let D₀ := homotopyStartDiffusion 6 1 (1 / 2) (625 / 16172) 2 10 200 (13 / 25) (8086 / 15625)
      ∃ M > 1, constSteadyState 10 (13 / 25) (8086 / 15625) ∈ steadyStateBox 10 M ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ W ∈ frontier (steadyStateBox 10 M),
          steadyStateCompactMap 6 1 (1 / 2) (625 / 16172) 2
            ((1 - τ) * D₀ + τ) ((1 - τ) * D₀ + τ * 200) 10
            (by norm_num) (by norm_num) (by norm_num) W ≠ W := by
    intro D₀; let M : ℝ := 4 * Real.exp 52
    have hM_gt4 : 4 < M := by dsimp [M]; linarith [Real.add_one_le_exp (52 : ℝ)]
    have hMinv_lt : M⁻¹ < 1 / 4 := by rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
    refine ⟨M, by linarith, (mem_steadyStateBox_iff 10 M _).mpr fun _ ↦
      ⟨hMinv_lt.trans (by norm_num), by simp; linarith,
       hMinv_lt.trans (by norm_num), by simp; linarith⟩, fun τ hτ W hW_fr hfix ↦ ?_⟩
    have hD₀_200 : 200 ≤ D₀ := (le_max_left (200 : ℝ) 1).trans (le_max_left _ _)
    have hd₁_ge : 1 ≤ (1 - τ) * D₀ + τ := by nlinarith [hτ.2, hD₀_200]
    have hd₂_ge : 200 ≤ (1 - τ) * D₀ + τ * 200 := by nlinarith [hτ.2, hD₀_200]
    have hW_le_M : ∀ x : Icc (0 : ℝ) 10,
        (M⁻¹ ≤ W.1 x ∧ W.1 x ≤ M) ∧ (M⁻¹ ≤ W.2 x ∧ W.2 x ≤ M) := fun x ↦ by
      have heval : Continuous fun f : C(Icc (0 : ℝ) 10, ℝ) ↦ f x := continuous_eval_const x
      have hS_cl : IsClosed {V : SteadyStateSpace 10 |
          (M⁻¹ ≤ V.1 x ∧ V.1 x ≤ M) ∧ (M⁻¹ ≤ V.2 x ∧ V.2 x ≤ M)} :=
        ((isClosed_le continuous_const (heval.comp continuous_fst)).inter
          (isClosed_le (heval.comp continuous_fst) continuous_const)).inter
          ((isClosed_le continuous_const (heval.comp continuous_snd)).inter
            (isClosed_le (heval.comp continuous_snd) continuous_const))
      exact closure_minimal (fun V hV ↦ by
        rw [mem_steadyStateBox_iff] at hV
        exact ⟨⟨(hV x).1.le, (hV x).2.1.le⟩, ⟨(hV x).2.2.1.le, (hV x).2.2.2.le⟩⟩)
        hS_cl (frontier_subset_closure hW_fr)
    have hW_pos : W ∈ positiveSteadyStateCone 10 :=
      (mem_positiveSteadyStateCone_iff 10 W).mpr fun x ↦
        ⟨lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hW_le_M x).1.1,
         lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hW_le_M x).2.1⟩
    rw [fixedPoint_steadyStateCompactMap_iff 6 1 (1 / 2) (625 / 16172) 2
      ((1 - τ) * D₀ + τ) ((1 - τ) * D₀ + τ * 200) 10 (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) hW_pos] at hfix
    obtain ⟨u, v, hu_c2, hv_c2, hmatch, hode, hu_bc, hv_bc⟩ := hfix
    have hpos_uv := pos_uv_of_cone hW_pos hmatch
    have hbox_uv := energy_persistence_lemma hd₁_ge hd₂_ge hu_c2 hv_c2 hpos_uv hode hu_bc hv_bc
    exact hW_fr.2 ((isOpen_steadyStateBox 10 M).interior_eq.symm ▸
      (mem_steadyStateBox_iff 10 M W).mpr fun x ↦ by
        rw [← (hmatch x.1 x.2).1, ← (hmatch x.1 x.2).2]; exact hbox_uv x.1 x.2)
  have h19 : 0 < J 0 0 ∧ 0 < J.det ∧ 2 * Real.sqrt (200 * J.det) < 200 * J 0 0 + J 1 1 :=
    ⟨by rw [hJ00]; norm_num, by rw [hJ_det]; norm_num, hhyp⟩
  have h20 : neumannEigenvalue 10 0 < dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) 200 ∧
      dispersionRootMinus (J 0 0) (J 0 1) (J 1 0) (J 1 1) 200 < neumannEigenvalue 10 1 ∧
      neumannEigenvalue 10 1 < dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) 200 ∧
      dispersionRootPlus (J 0 0) (J 0 1) (J 1 0) (J 1 1) 200 < neumannEigenvalue 10 2 ∧
      Odd ((1 : ℕ) - 0) := ⟨hk0_lt_km, hkm_lt_k1, hk1_lt_kp, hkp_lt_k2, by norm_num⟩
  exact ⟨heq, huniq, h19, h20, hpers, exists_nonconstant_positive_neumannSteadyState
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) heq h19 (by decide : (0 : ℕ) < 1) h20 huniq hpers⟩

end Papers.arxiv_2302_02582
