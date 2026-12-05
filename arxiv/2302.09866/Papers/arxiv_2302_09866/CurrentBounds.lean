module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.FlowEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Global Current Fluctuation Bounds for Creation, Annihilation, and Kawasaki Terms

This module formalizes Theorem 4.5 (`\label{prop:UB_V^+}`), Remark 4.3 (`\label{rem:transfV+toV-}`),
the Remark 4.4 (`\label{rem:remove-hyp-chiante}`) outflow lower bound at the origin, the Section
4.1.3 Kawasaki quadratic fluctuation estimate for $V$, and the combined current fluctuation bounds
for $\mathcal{J}_t$ in Barret and Torri (`arXiv:2302.09866v4`) under standard Lean axioms.

## Main declarations

- **Remark 4.4 origin outflow & Theorem 4.5 ($V^+$)**: `sum_abs_smoothedLatticeFlow_origin_ge`,
  `exists_integral_schellingVPlus_mul_le`.
- **Remark 4.3 spin-flip transfer ($-V^-$)**: `schellingVPlus_empty`, `schellingVMinus_empty`,
  `integral_neg_schellingVMinus_mul_eq`, `exists_integral_neg_schellingVMinus_mul_le`.
- **Section 4.1.3 Kawasaki $V$ bounds**: `schellingVKawasaki_neg`,
  `exists_integral_schellingVKawasaki_mul_le`, `exists_integral_neg_schellingVKawasaki_mul_le`.
- **Combined current $\mathcal{J}_t$ fluctuation bounds**:
  `exists_integral_schellingCurrent_rhs_mul_le`, `exists_integral_schellingCurrent_mul_le`.

## Source correspondence

Corresponds to `schelling_arxiv_jan2024.tex`:
- Theorem `\label{prop:UB_V^+}` (`\label{eq:VB}`, `\label{eq:choix_ell}`), Remark
  `\label{rem:remove-hyp-chiante}`: `sum_abs_smoothedLatticeFlow_origin_ge`,
  `exists_integral_schellingVPlus_mul_le`.
- Remark `\label{rem:transfV+toV-}` (lines 933–945):
  `integral_neg_schellingVMinus_mul_eq`, `exists_integral_neg_schellingVMinus_mul_le`.
- Section 4.1.3 (lines 1271–1343, Kawasaki $V$ and combined current fluctuations):
  `exists_integral_schellingVKawasaki_mul_le`, `exists_integral_neg_schellingVKawasaki_mul_le`,
  `exists_integral_schellingCurrent_rhs_mul_le`, `exists_integral_schellingCurrent_mul_le`.
-/

public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Outflow Lower Bound and $V^+$ Current Estimate (`\label{prop:UB_V^+}`,
Remark 4.4 `\label{rem:remove-hyp-chiante}`) -/

section TheoremUBVPlus

/-- At the origin $0 \in \mathbb{Z}^d$, the outflow of $\Phi_\ell = \Psi_\ell + \Psi_\ell * p_\ell$
satisfies $\sum_k |\Phi_\ell(0, e_k)| \ge 1 - \ell^{-2d}$ for all $\ell \ge 1$, so the local edge
sum $\sum_{|j| \le 2\ell_{\mathcal{V}}} |\Phi_\ell(j, j + e_k)|$ does not vanish as
$\ell \to \infty$ in any dimension $d \ge 1$. -/
theorem sum_abs_smoothedLatticeFlow_origin_ge {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 - ((ℓ : ℝ) ^ (2 * d))⁻¹ ≤
      ∑ k : Fin d, |smoothedLatticeFlow d ℓ 0 (0 + latticeBasis k)| := by
  have hdiv := flowDiv_smoothedLatticeFlow (d := d) (ℓ := ℓ) hℓ 0
  simp only [flowDiv_def, ↓reduceIte] at hdiv
  have hconv0 : boxUniformConv d ℓ 0 = ((ℓ : ℝ) ^ (2 * d))⁻¹ := by
    rw [boxUniformConv_def, Finset.sum_eq_single (0 : Fin d → ℤ)]
    · rw [sub_zero, boxUniform_of_mem (zero_mem_latticeBlock hℓ), ← mul_inv, ← pow_add, two_mul]
    · intro y hy hy0
      have hneg : (0 : Fin d → ℤ) - y ∉ latticeBlock d ℓ := fun hmem ↦ by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
        have hyj := mem_latticeBlock.mp hy j; have hmj := mem_latticeBlock.mp hmem j
        simp only [Pi.zero_apply, Pi.sub_apply, zero_sub] at hj hmj; omega
      rw [boxUniform_of_not_mem hneg, mul_zero]
    · exact fun h ↦ absurd (zero_mem_latticeBlock hℓ) h
  have hin0 : ∀ k : Fin d, smoothedLatticeFlow d ℓ (0 - latticeBasis k) 0 = 0 := fun k ↦ by
    have hnot : (0 : Fin d → ℤ) - latticeBasis k ∉ latticeBlock d (2 * ℓ - 1) := fun hmem ↦ by
      have := (mem_latticeBlock.mp hmem k).1
      simp only [Pi.sub_apply, Pi.zero_apply, latticeBasis_self] at this; omega
    have hz := smoothedLatticeFlow_eq_zero_of_not_mem (d := d) (ℓ := ℓ)
      (x := 0 - latticeBasis k) (k := k) (fun h ↦ hnot h.1)
    rwa [sub_add_cancel] at hz
  have hsum : ∑ k : Fin d, |smoothedLatticeFlow d ℓ 0 (0 + latticeBasis k)| =
      1 - ((ℓ : ℝ) ^ (2 * d))⁻¹ := by
    rw [← hconv0, ← hdiv]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hin0 k, sub_zero, abs_of_nonneg (smoothedLatticeFlow_nonneg d ℓ 0 _)]
  exact hsum.ge

private lemma natCast_zmod_ne_of_valMinAbs_le {N q r : ℕ} {x : ZMod N}
    (hx : x.valMinAbs.natAbs ≤ r) (hlo : r + 1 ≤ q) (hhi : q + r < N) : (q : ZMod N) ≠ x := by
  intro heq; let k : ℕ := ((q : ℤ) - x.valMinAbs).toNat
  have hk_eq : (k : ℤ) = (q : ℤ) - x.valMinAbs := Int.toNat_of_nonneg (by omega)
  have hcast : ((k : ℤ) : ZMod N) = 0 := by
    rw [hk_eq, Int.cast_sub, Int.cast_natCast, ZMod.coe_valMinAbs, heq, sub_self]
  have hval := congrArg ZMod.val (show (k : ZMod N) = 0 by simpa using hcast)
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma exists_rpow_log_dom {α β C : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * Real.log (N : ℝ) ^ β ≤ (N : ℝ) ^ α := by
  by_cases hC : C ≤ 0
  · refine ⟨2, by omega, fun N hN ↦ ?_⟩
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hlog0 _)).trans (by positivity)
  · push Not at hC
    by_cases hβ0 : β = 0
    · subst hβ0
      set N₀ : ℕ := max 2 (Nat.ceil (C ^ α⁻¹) + 1)
      have h2 : 2 ≤ N₀ := le_max_left _ _; have hc : Nat.ceil (C ^ α⁻¹) + 1 ≤ N₀ := le_max_right _ _
      clear_value N₀; refine ⟨N₀, by omega, fun N hN ↦ ?_⟩
      have hNgt : C ^ α⁻¹ ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C ^ α⁻¹) ≤ N))
      rw [Real.rpow_zero, mul_one]
      calc C = (C ^ α⁻¹) ^ α := by rw [← Real.rpow_mul hC.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hNgt hα.le
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      let θ : ℝ := α / (2 * β); have hθ : 0 < θ := by positivity
      let K : ℝ := C / θ ^ β; have hK : 0 < K := by positivity
      set N₀ : ℕ := max 2 (Nat.ceil (K ^ (2 / α)) + 1)
      have h2 : 2 ≤ N₀ := le_max_left _ _
      have hc : Nat.ceil (K ^ (2 / α)) + 1 ≤ N₀ := le_max_right _ _
      clear_value N₀; refine ⟨N₀, by omega, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_ge : K ^ (2 / α) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (K ^ (2 / α)) ≤ N))
      have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ θ / θ := Real.log_le_rpow_div hN_pos.le hθ
      have hlog_pow : Real.log (N : ℝ) ^ β ≤ (N : ℝ) ^ (α / 2) / θ ^ β := by
        calc Real.log (N : ℝ) ^ β ≤ ((N : ℝ) ^ θ / θ) ^ β :=
              Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlog hβ
          _ = ((N : ℝ) ^ θ) ^ β / θ ^ β := Real.div_rpow (by positivity) hθ.le β
          _ = (N : ℝ) ^ (α / 2) / θ ^ β := by
              rw [← Real.rpow_mul hN_pos.le]; congr 2; dsimp [θ]; field_simp [hβ_pos.ne']
      have hK_le : K ≤ (N : ℝ) ^ (α / 2) := by
        calc K = (K ^ (2 / α)) ^ (α / 2) := by
              rw [← Real.rpow_mul hK.le]; field_simp [hα.ne']; simp
          _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hN_ge (by positivity)
      calc C * Real.log (N : ℝ) ^ β ≤ C * ((N : ℝ) ^ (α / 2) / θ ^ β) :=
            mul_le_mul_of_nonneg_left hlog_pow hC.le
        _ = K * (N : ℝ) ^ (α / 2) := by dsimp [K]; ring
        _ ≤ (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (N : ℝ) ^ α := by rw [← Real.rpow_add hN_pos]; congr 1; ring

private lemma exists_scale_and_asymp_bound {d : ℕ} [NeZero d] {δ_rad a C₀ ε : ℝ}
    (hδr : 0 < δ_rad) (ha0 : 0 < a) (ha_lt : a < if d = 1 then (1 : ℝ) / 2 else 1)
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C_rem > 0, ∀ (N : ℕ+), N₀ ≤ (N : ℕ) → ∀ r : ℕ,
      (r : ℝ) ≤ δ_rad * Real.log (N : ℝ) ^ (1 / (d : ℝ)) →
      let σ : ℝ := ((if d = 1 then (1 : ℝ) / 2 else 1) - a) / 2
      let ℓ : ℕ := Nat.floor ((N : ℝ) ^ ((a + σ) / (d : ℝ)))
      1 ≤ ℓ ∧ r + 2 ≤ ℓ ∧ 2 * r + 2 * ℓ + 4 ≤ (N : ℕ) ∧
        2 * ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2 ≤ 1 ∧
        jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ) ≤ 1 ∧
        ((max 1 r : ℕ) : ℝ) ^ d * (N : ℝ) ^ d / (ℓ : ℝ) ^ d ≤
          C_rem * (N : ℝ) ^ ((d : ℝ) - a) ∧
        ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 ≤
          C_rem * (N : ℝ) ^ ((d : ℝ) - a) ∧
        ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let top : ℝ := if d = 1 then (1 : ℝ) / 2 else 1
  let σ : ℝ := (top - a) / 2
  have hσ : 0 < σ := by dsimp only [σ, top]; linarith
  let κ : ℝ := (a + σ) / (d : ℝ)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt1 : κ < 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
    have htop1 : top ≤ 1 := by dsimp [top]; split_ifs <;> norm_num
    have h1 : a + σ < 1 := by dsimp only [σ, top]; linarith
    exact (div_lt_one hd_pos).mpr (h1.trans_le hd1)
  have h2d_gap : 0 < 1 - (a + σ) * (if d = 1 then (2 : ℝ) else 1) := by
    dsimp only [σ, top]; split_ifs at ha_lt ⊢ <;> linarith
  obtain ⟨N₁, _, hN₁⟩ := exists_rpow_log_dom (α := κ) (β := 1 / (d : ℝ))
    (C := 4 * (δ_rad + 3)) hκ_pos (by positivity)
  obtain ⟨N₂, _, hN₂⟩ := exists_rpow_log_dom (α := 1 - κ) (β := 0) (C := 8) (by linarith) le_rfl
  obtain ⟨N₃, _, hN₃⟩ := exists_rpow_log_dom (α := 1) (β := 1 / (d : ℝ))
    (C := 2 * (δ_rad + 2) * C₀ / ε ^ 2) zero_lt_one (by positivity)
  obtain ⟨N₄, _, hN₄⟩ := exists_rpow_log_dom
    (α := 1 - (a + σ) * (if d = 1 then (2 : ℝ) else 1)) (β := 1) (C := 2) h2d_gap zero_le_one
  obtain ⟨N₅, _, hN₅⟩ := exists_rpow_log_dom (α := σ) (β := 1) (C := (δ_rad + 1) ^ d)
    hσ zero_le_one
  obtain ⟨N₆, _, hN₆⟩ := exists_rpow_log_dom (α := 1 - a) (β := 2 / (d : ℝ))
    (C := (δ_rad + 2) ^ 2) (by split_ifs at ha_lt <;> linarith) (by positivity)
  set N₀ : ℕ := max 4 (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))))
  have h4_le : 4 ≤ N₀ := le_max_left _ _
  have hm1 : max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))) ≤ N₀ := le_max_right _ _
  have hm2 : max N₂ (max N₃ (max N₄ (max N₅ N₆))) ≤ N₀ := (le_max_right _ _).trans hm1
  have hm3 : max N₃ (max N₄ (max N₅ N₆)) ≤ N₀ := (le_max_right _ _).trans hm2
  have hm4 : max N₄ (max N₅ N₆) ≤ N₀ := (le_max_right _ _).trans hm3
  have hm5 : max N₅ N₆ ≤ N₀ := (le_max_right _ _).trans hm4
  have hN1_le : N₁ ≤ N₀ := (le_max_left _ _).trans hm1
  have hN2_le : N₂ ≤ N₀ := (le_max_left _ _).trans hm2
  have hN3_le : N₃ ≤ N₀ := (le_max_left _ _).trans hm3
  have hN4_le : N₄ ≤ N₀ := (le_max_left _ _).trans hm4
  have hN5_le : N₅ ≤ N₀ := (le_max_left _ _).trans hm5
  have hN6_le : N₆ ≤ N₀ := (le_max_right _ _).trans hm5
  clear_value N₀; clear hm1 hm2 hm3 hm4 hm5
  set C_rem : ℝ := (2 : ℝ) ^ d + 1
  refine ⟨N₀, by omega, C_rem, by positivity, fun N hN r hr ↦ ?_⟩
  dsimp only
  set x : ℝ := (N : ℝ) ^ κ with hx_def
  set ℓ : ℕ := Nat.floor x with hℓ_def
  change 1 ≤ ℓ ∧ r + 2 ≤ ℓ ∧ 2 * r + 2 * ℓ + 4 ≤ (N : ℕ) ∧
    2 * ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2 ≤ 1 ∧
    jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ) ≤ 1 ∧
    ((max 1 r : ℕ) : ℝ) ^ d * (N : ℝ) ^ d / (ℓ : ℝ) ^ d ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) ∧
    ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) ∧
    ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a)
  have hN_ge4 : 4 ≤ (N : ℕ) := h4_le.trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hN_pos]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans
      (by exact_mod_cast hN_ge4)
  have hlog_d1 : 1 ≤ Real.log (N : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow hlog1 (by positivity)
  have hr2 : ((r + 2 : ℕ) : ℝ) ≤ (δ_rad + 2) * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by
    push_cast; linarith
  have hN1_b : 4 * (δ_rad + 3) * Real.log (N : ℝ) ^ (1 / (d : ℝ)) ≤ x := hN₁ N (hN1_le.trans hN)
  have hN2_b := hN₂ N (hN2_le.trans hN); have hN3_b := hN₃ N (hN3_le.trans hN)
  have hN4_b := hN₄ N (hN4_le.trans hN); have hN5_b := hN₅ N (hN5_le.trans hN)
  have hN6_b := hN₆ N (hN6_le.trans hN)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ (δ_rad + 3) * Real.log (N : ℝ) ^ (1 / (d : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hlog_d1
    linarith
  have hℓ_ge : x / 2 ≤ (ℓ : ℝ) := by have := Nat.sub_one_lt_floor x; rw [← hℓ_def] at this; linarith
  have hℓ_le : (ℓ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hℓ1 : 1 ≤ ℓ := by exact_mod_cast (show (1 : ℝ) ≤ (ℓ : ℝ) by linarith)
  have hr2_le_ℓ : r + 2 ≤ ℓ := by
    exact_mod_cast (show ((r + 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) by linarith [hr2, hN1_b, hℓ_ge])
  have h2r2ℓ : 2 * r + 2 * ℓ + 4 ≤ (N : ℕ) := by
    have h8x : 8 * x ≤ (N : ℝ) := by
      have h1 : (8 : ℝ) ≤ (N : ℝ) ^ (1 - κ) := by simpa using hN2_b
      calc 8 * x ≤ (N : ℝ) ^ (1 - κ) * (N : ℝ) ^ κ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have hr_le : (r : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast hr2_le_ℓ
    exact_mod_cast (show ((2 * r + 2 * ℓ + 4 : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith)
  have hgrad_le1 : 2 * ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2 ≤ 1 := by
    have hN3' : 2 * (δ_rad + 2) * C₀ / ε ^ 2 * Real.log (N : ℝ) ^ (1 / (d : ℝ)) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using hN3_b
    rw [show 2 * ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2 =
        (2 * ((r + 2 : ℕ) : ℝ) * C₀ / ε ^ 2) / (N : ℝ) by ring, div_le_one hN_pos]
    exact (calc 2 * ((r + 2 : ℕ) : ℝ) * C₀ / ε ^ 2
        ≤ 2 * ((δ_rad + 2) * Real.log (N : ℝ) ^ (1 / (d : ℝ))) * C₀ / ε ^ 2 := by gcongr
      _ = 2 * (δ_rad + 2) * C₀ / ε ^ 2 * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by ring).trans hN3'
  have hx_d : x ^ d = (N : ℝ) ^ (a + σ) := by
    rw [hx_def, ← Real.rpow_natCast ((N : ℝ) ^ κ) d, ← Real.rpow_mul hN_pos.le]; congr 1
    dsimp only [κ]; field_simp [hd_pos.ne']
  have hℓd_le : (ℓ : ℝ) ^ d ≤ (N : ℝ) ^ (a + σ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le d).trans_eq hx_d
  have hℓd_ge : (N : ℝ) ^ (a + σ) / (2 : ℝ) ^ d ≤ (ℓ : ℝ) ^ d := by
    rw [← hx_d, ← div_pow]; exact pow_le_pow_left₀ (by positivity) hℓ_ge d
  have hgauge_le : jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    by_cases hd1 : d = 1
    · subst hd1; rw [jaraMenezesGauge_one, pow_one]
      have h1 : (ℓ : ℝ) ≤ (N : ℝ) ^ (a + σ) := by simpa using hℓd_le
      have hsq : (ℓ : ℝ) * (ℓ : ℝ) ≤ (N : ℝ) ^ ((a + σ) * 2) :=
        (mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hN_pos]; congr 1; ring)
      have hgap : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (a + σ) * 2) := by
        have : 2 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - (a + σ) * 2) := by
          simpa [Real.rpow_one] using hN4_b
        linarith
      exact (hsq.trans (le_mul_of_one_le_right (by positivity) hgap)).trans_eq
        (by rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one])
    · have hg_le : jaraMenezesGauge d ℓ ≤ 2 * Real.log (N : ℝ) := by
        simp only [jaraMenezesGauge_def, hd1, ↓reduceIte]; split_ifs
        · rw [max_eq_right (by exact_mod_cast hℓ1)]
          have hℓN : (ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ℓ ≤ (N : ℕ))
          linarith [Real.log_le_log (by positivity) hℓN]
        · linarith
      have hN4' : 2 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - (a + σ)) := by
        simpa [hd1, Real.rpow_one] using hN4_b
      exact (mul_le_mul (hg_le.trans hN4') hℓd_le (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one])
  have hmax_pow : ((max 1 r : ℕ) : ℝ) ^ d ≤ (N : ℝ) ^ σ := by
    have hm1 : ((max 1 r : ℕ) : ℝ) ≤ (δ_rad + 1) * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by
      rcases le_total 1 r with h1r | hr1
      · rw [max_eq_right h1r]; linarith
      · rw [max_eq_left hr1]; push_cast
        have : 0 ≤ δ_rad * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by positivity
        linarith
    calc ((max 1 r : ℕ) : ℝ) ^ d ≤ ((δ_rad + 1) * Real.log (N : ℝ) ^ (1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm1 d
      _ = (δ_rad + 1) ^ d * Real.log (N : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log (N : ℝ) ^ (1 / (d : ℝ))) d,
            ← Real.rpow_mul (by linarith), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ σ := by simpa [Real.rpow_one] using hN5_b
  have hC_rem_ge : (2 : ℝ) ^ d ≤ C_rem := by dsimp [C_rem]; linarith
  have hC_rem_one : (1 : ℝ) ≤ C_rem := by
    dsimp [C_rem]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hrem1 : ((max 1 r : ℕ) : ℝ) ^ d * (N : ℝ) ^ d / (ℓ : ℝ) ^ d ≤
      C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
    have hdiv : (N : ℝ) ^ d / (ℓ : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) - (a + σ)) := by
      rw [div_le_iff₀ (by positivity)]
      calc (N : ℝ) ^ d = (N : ℝ) ^ ((d : ℝ) - (a + σ)) * (N : ℝ) ^ (a + σ) := by
            rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_natCast]
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) - (a + σ)) * ((N : ℝ) ^ (a + σ) / (2 : ℝ) ^ d) := by
            field_simp
        _ ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) - (a + σ)) * (ℓ : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hℓd_ge (by positivity)
    rw [mul_div_assoc]
    calc ((max 1 r : ℕ) : ℝ) ^ d * ((N : ℝ) ^ d / (ℓ : ℝ) ^ d)
        ≤ (N : ℝ) ^ σ * ((2 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) - (a + σ))) :=
          mul_le_mul hmax_pow hdiv (by positivity) (by positivity)
      _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((d : ℝ) - a) := by
          rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := mul_le_mul_of_nonneg_right hC_rem_ge (by positivity)
  have hr2_sq : ((r + 2 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - a) :=
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hr2 2).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast (Real.log (N : ℝ) ^ (1 / (d : ℝ))) 2,
        ← Real.rpow_mul (by linarith)]; congr 2; ring)).trans hN6_b
  have hNd_sub1 : (N : ℝ) ^ (d - 1) = (N : ℝ) ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast (N : ℝ) (d - 1), Nat.cast_sub (NeZero.pos d), Nat.cast_one]
  have hrem3 : ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
    have hr2_le_sq : ((r + 2 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 2 :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r + 2)) (by omega)
    calc ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1)
        ≤ (N : ℝ) ^ (1 - a) * (N : ℝ) ^ ((d : ℝ) - 1) := by
          rw [hNd_sub1]; exact mul_le_mul_of_nonneg_right (hr2_le_sq.trans hr2_sq) (by positivity)
      _ = (N : ℝ) ^ ((d : ℝ) - a) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := le_mul_of_one_le_left (by positivity) hC_rem_one
  have hrem2 : ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 ≤
      C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr N.pos
    calc ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2
        = ((r + 2 : ℕ) : ℝ) ^ 2 * ((N : ℝ) ^ ((d : ℝ) - 1) / (N : ℝ)) := by
          rw [← hNd_sub1, show (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) by
            cases d with | zero => exact (NeZero.ne 0 rfl).elim | succ _ =>
              rw [Nat.add_sub_cancel, pow_succ']]
          field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) ^ (1 - a) * (N : ℝ) ^ ((d : ℝ) - 1) :=
          mul_le_mul hr2_sq (div_le_self (by positivity) hN1) (by positivity) (by positivity)
      _ = (N : ℝ) ^ ((d : ℝ) - a) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := le_mul_of_one_le_left (by positivity) hC_rem_one
  exact ⟨hℓ1, hr2_le_ℓ, h2r2ℓ, hgrad_le1, hgauge_le, hrem1, hrem2, hrem3⟩

/-- **Global $V^+$ relative-entropy and Dirichlet-form bound** in all dimensions $d \ge 1$ without
requiring `IsNegHalfLine`: for every $d \ge 1$, interior margin $\varepsilon > 0$, gradient bound
$C_0 > 0$, and dissipation share $\delta > 0$, there exists $C_1 > 0$ (independent of the
neighborhood radius growth constant $\delta_{\mathrm{rad}}$, the exponent $a$, and the sequence
$V$) such that for every log-bounded neighborhood sequence $V$ and every $a \in (0, 1/2)$ (if
$d = 1$) or $a \in (0, 1)$ (if $d \ge 2$), there exists $C_2 > 0$ with the global bound holding for
every $N \in \mathbb{N}_+$. -/
theorem exists_integral_schellingVPlus_mul_le (d : ℕ) [NeZero d]
    {ε C₀ δ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ {δ_rad a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ C₂ > 0, ∀ (N : ℕ+) (T : ℝ)
        {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
        (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
        {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
        (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
        ∫ η, schellingVPlus (V N) T u η * f η ∂bernoulliProdProfile u ≤
          δ * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
                ∂bernoulliProdProfile u +
            C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
                (bernoulliProdProfile u)).toReal +
            C₂ * (N : ℝ) ^ ((d : ℝ) - a) := by
  rcases exists_integral_shifted_flow_diff_le d with ⟨Cf, hCf, hflow⟩
  let A_flow : ℝ := Cf * (1 / (ε ^ 4 * (δ / 2)) + C₀ / ε ^ 2) * (1 / 4 : ℝ)
  let A_avg : ℝ := (180 : ℝ) ^ d * (1 / (4 * ε))
  refine ⟨A_flow + A_avg, by positivity, fun {δ_rad a} ha0 ha_lt {V} h0 hV ↦ ?_⟩
  obtain ⟨N₀, hN₀_ge, C_rem, hC_rem, hscale⟩ :=
    exists_scale_and_asymp_bound (d := d) hV.1 ha0 ha_lt hC₀ hε
  let C_asymp : ℝ := (8 / (ε ^ 4 * δ) + C₀ / ε ^ 2 + A_flow + A_avg +
    (d : ℝ) * C₀ / (2 * ε ^ 2)) * C_rem
  let C_fin : ℝ := (N₀ : ℝ) ^ a / ε
  refine ⟨C_asymp + C_fin, by positivity, fun N T {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  set ν := bernoulliProdProfile u; set r := torusBoxRadius (V N); set r' := max 1 r
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν :=
    integral_nonneg fun η ↦ rateCarreDuChamp_nonneg hasNonnegOffDiag_kawasakiRate _ η
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hu1 : ∀ i, u i ≠ 1 := fun i ↦ by linarith [(hu i).2, hε]
  by_cases hN_lt : (N : ℕ) < N₀
  · have hpt : ∀ η, schellingVPlus (V N) T u η ≤ (N : ℝ) ^ d / ε := fun η ↦ by
      rw [schellingVPlus_eq_sum_thetaPlusSite_mul_omegaPlusSite (V N) T hu1 η]
      refine (Finset.sum_le_sum (g := fun _ ↦ 1 / ε) fun i _ ↦ (le_abs_self _).trans ?_).trans
        (by simp [Fintype.card_pi, ZMod.card, div_eq_mul_inv])
      rw [abs_mul]
      have hom : |omegaPlusSite u i η| ≤ 1 / ε := by
        rw [omegaPlusSite_def, abs_div, abs_of_pos (hε.trans_le (hu i).1)]
        have hnum : |occInd (η i) - u i| ≤ 1 := by
          cases η i <;> simp only [occInd_true, occInd_false, abs_le] <;>
            constructor <;> linarith [(hu i).1, (hu i).2, hε]
        exact div_le_div₀ zero_le_one hnum hε (hu i).1
      exact (mul_le_mul (abs_le.mpr (thetaPlusSite_mem_Icc _ _ _ _ _)) hom
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hint : ∫ η, schellingVPlus (V N) T u η * f η ∂ν ≤ C_fin * (N : ℝ) ^ ((d : ℝ) - a) := by
      have h1 : ∫ η, schellingVPlus (V N) T u η * f η ∂ν ≤ (N : ℝ) ^ d / ε :=
        (integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
          mul_le_mul_of_nonneg_right (hpt η) (hf0 η)).trans_eq
            (by rw [integral_const_mul, hf1, mul_one])
      have hNa := Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_lt.le : (N : ℝ) ≤ N₀) ha0.le
      refine h1.trans ((?_ : (N : ℝ) ^ d / ε = _).trans_le
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNa hε.le) (by positivity)))
      rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_natCast]
    have hnonneg : 0 ≤ δ * (N : ℝ) ^ 2 *
        ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
        (A_flow + A_avg) * ((r' : ℕ) : ℝ) ^ d * H + C_asymp * (N : ℝ) ^ ((d : ℝ) - a) := by
      positivity
    linarith [show (C_asymp + C_fin) * (N : ℝ) ^ ((d : ℝ) - a) =
      C_asymp * (N : ℝ) ^ ((d : ℝ) - a) + C_fin * (N : ℝ) ^ ((d : ℝ) - a) by ring]
  · push Not at hN_lt
    obtain ⟨hℓ1, hr2_le_ℓ, h2r2ℓ, hgrad_le1, hgauge_le, hrem1, hrem2, hrem3⟩ :=
      hscale N hN_lt r (hV.2 N)
    set σ : ℝ := ((if d = 1 then (1 : ℝ) / 2 else 1) - a) / 2
    set ℓ : ℕ := Nat.floor ((N : ℝ) ^ ((a + σ) / (d : ℝ)))
    set s₀ : Fin d → ZMod N := intToTorus (((r + 2 : ℕ) : ℤ) • latticeBasis (0 : Fin d))
    let A : ((Fin d → ZMod N) → Bool) → ℝ := fun η ↦ ∑ i : Fin d → ZMod N,
      thetaPlusSite (V N) T u i η * (omegaPlusSite u i η - omegaPlusSite u (i + s₀) η)
    let B : ((Fin d → ZMod N) → Bool) → ℝ := fun η ↦
      ∑ i : Fin d → ZMod N, (thetaPlusSite (V N) T u i η * omegaPlusSite u (i + s₀) η -
        ∑ z ∈ latticeBlock d (2 * ℓ - 1), thetaPlusSite (V N) T u i η *
          omegaPlusSite u (i + s₀ + intToTorus z) η * boxUniformConv d ℓ z)
    let C : ((Fin d → ZMod N) → Bool) → ℝ := fun η ↦
      ∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
        thetaPlusSite (V N) T u i η * omegaPlusSite u (i + s₀ + intToTorus z) η *
          boxUniformConv d ℓ z
    have hsplit : ∀ η, schellingVPlus (V N) T u η = A η + B η + C η := fun η ↦ by
      rw [schellingVPlus_eq_sum_thetaPlusSite_mul_omegaPlusSite (V N) T hu1 η]
      dsimp only [A, B, C]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_split : ∫ η, schellingVPlus (V N) T u η * f η ∂ν =
        (∫ η, A η * f η ∂ν) + (∫ η, B η * f η ∂ν) + (∫ η, C η * f η ∂ν) := by
      simp_rw [hsplit, add_mul]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite]
    have hA_bound : ∫ η, A η * f η ∂ν ≤
        (δ / 2) * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
          (8 / (ε ^ 4 * δ)) * ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 +
          (C₀ / ε ^ 2) * ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) := by
      have hm_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      let α'' : ℝ := δ * (N : ℝ) ^ 2 / (16 * ((r + 2 : ℕ) : ℝ) ^ 2)
      have hα'' : 0 < α'' := by positivity
      have hA_i : ∀ i : Fin d → ZMod N,
          ∫ η, thetaPlusSite (V N) T u i η *
              (omegaPlusSite u i η - omegaPlusSite u (i + s₀) η) * f η ∂ν ≤
            (α'' / 2) * ∫ η, (Real.sqrt (f (swapCoord i (i + s₀) η)) - Real.sqrt (f η)) ^ 2 ∂ν +
              (1 / (2 * ε ^ 4 * α'')) + ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2 := fun i ↦ by
        have hinv_i : ∀ η, thetaPlusSite (V N) T u i (swapCoord i (i + s₀) η) =
            thetaPlusSite (V N) T u i η := fun η ↦ by
          refine hasCylinderSupport_swapCoord_eq (hasCylinderSupport_thetaPlusSite _ _ _ _) ?_ ?_ η
          · intro hmem; rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
            exact h0 N ((add_left_cancel (hveq.trans (add_zero i).symm)) ▸ hv)
          · intro hmem; rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
            have h0' := congrFun (add_left_cancel hveq : v = s₀) 0
            simp only [s₀, intToTorus_apply, Pi.smul_apply, smul_eq_mul, latticeBasis_self,
              mul_one, Int.cast_natCast] at h0'
            exact natCast_zmod_ne_of_valMinAbs_le (natAbs_valMinAbs_le_torusBoxRadius hv 0)
              (by omega) (by omega) h0'.symm
        have hibp := integral_mul_omegaPlusSite_sub_le i (i + s₀) hε hu hinv_i hf0 hα''
        have hth1 : ∀ η, |thetaPlusSite (V N) T u i η| ≤ 1 :=
          fun η ↦ abs_le.mpr (thetaPlusSite_mem_Icc (V N) T u i η)
        have hth_sq : ∫ η, thetaPlusSite (V N) T u i η ^ 2 * f η ∂ν ≤ 1 :=
          (integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
            (mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le
              ((pow_le_pow_left₀ (abs_nonneg _) (hth1 η) 2).trans_eq (one_pow 2)))
              (hf0 η)).trans_eq (one_mul _)).trans_eq hf1
        have hth_abs : ∫ η, |thetaPlusSite (V N) T u i η| * f η ∂ν ≤ 1 :=
          (integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
            (mul_le_mul_of_nonneg_right (hth1 η) (hf0 η)).trans_eq (one_mul _)).trans_eq hf1
        have hu_diff : |u i - u (i + s₀)| ≤ ((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) := by
          rw [abs_sub_comm]
          exact (abs_sub_intToTorus_smul_latticeBasis_le u i (r + 2)).trans
            (mul_le_mul_of_nonneg_left hgrad (Nat.cast_nonneg _))
        have h3 := (mul_le_mul (div_le_div_of_nonneg_right hu_diff (sq_nonneg ε)) hth_abs
          (integral_nonneg fun η ↦ mul_nonneg (abs_nonneg _) (hf0 η)) (by positivity)).trans_eq
          (mul_one _)
        have h2 := (mul_le_mul_of_nonneg_left hth_sq
          (by positivity : 0 ≤ 1 / (2 * ε ^ 4 * α''))).trans_eq (mul_one _)
        linarith
      have hmp := sum_integral_sq_sub_swapCoord_shift_le (m := r + 2) (by omega) hε hu
        (fun ω ↦ Real.sqrt (f ω))
      have hexp4 : Real.exp (2 * ((r + 2 : ℕ) : ℝ) * discreteGradSup u / ε ^ 2) ≤ 4 :=
        (Real.exp_le_exp.mpr (((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad
          (by positivity)) (sq_nonneg ε)).trans_eq (by ring)).trans hgrad_le1)).trans
          (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hmp' : (α'' / 2) * ∑ i : Fin d → ZMod N,
            ∫ η, (Real.sqrt (f (swapCoord i (i + s₀) η)) - Real.sqrt (f η)) ^ 2 ∂ν ≤
          (δ / 2) * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν :=
        (mul_le_mul_of_nonneg_left (hmp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp4 (by positivity)) hK_nn)) (by positivity)).trans_eq <| by
          dsimp only [α'', ν]; field_simp [hm_pos.ne']; ring
      have hA_sum : ∫ η, A η * f η ∂ν = ∑ i : Fin d → ZMod N,
          ∫ η, thetaPlusSite (V N) T u i η *
            (omegaPlusSite u i η - omegaPlusSite u (i + s₀) η) * f η ∂ν := by
        dsimp only [A]; simp_rw [Finset.sum_mul]
        exact integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
      rw [hA_sum]
      refine (Finset.sum_le_sum fun i _ ↦ hA_i i).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
      have hpow : (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) := by
        cases d with | zero => exact (NeZero.ne 0 rfl).elim | succ _ =>
          rw [Nat.add_sub_cancel, pow_succ']
      have ht2 : (N : ℝ) ^ d * (1 / (2 * ε ^ 4 * α'')) =
          (8 / (ε ^ 4 * δ)) * ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 := by
        dsimp only [α'']; field_simp [hε.ne', hδ.ne', hN_pos.ne', hm_pos.ne']; ring
      have ht3 : (N : ℝ) ^ d * (((r + 2 : ℕ) : ℝ) * (C₀ / (N : ℝ)) / ε ^ 2) =
          (C₀ / ε ^ 2) * ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) := by
        rw [hpow]; field_simp [hN_pos.ne', hε.ne']
      linarith [hmp', ht2, ht3]
    have hinv_B : ∀ (m : Fin d → ZMod N) (k : Fin d), ∀ z ∈ latticeBlock d (2 * ℓ - 1), ∀ η,
        thetaPlusSite (V N) T u (m - s₀ - intToTorus z) (swapCoord m (m + Pi.single k 1) η) =
          thetaPlusSite (V N) T u (m - s₀ - intToTorus z) η := fun m k z hz η ↦ by
      have hz0 := mem_latticeBlock.mp hz 0
      have hzn : (((z 0).toNat : ℕ) : ZMod N) = (z 0 : ZMod N) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0.1]
      refine hasCylinderSupport_swapCoord_eq (hasCylinderSupport_thetaPlusSite _ _ _ _) ?_ ?_ η
      · intro hmem; rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
        have hv_eq : v = s₀ + intToTorus z := by
          calc v = (m - s₀ - intToTorus z + v) - (m - s₀ - intToTorus z) := by abel
            _ = s₀ + intToTorus z := by rw [hveq]; abel
        let q : ℕ := (r + 2) + (z 0).toNat
        have hq0 : (q : ZMod N) = v 0 := by
          have := congrFun hv_eq 0
          simp only [s₀, Pi.add_apply, intToTorus_apply, Pi.smul_apply, smul_eq_mul,
            latticeBasis_self, mul_one, Int.cast_natCast] at this
          rw [this]; dsimp only [q]; rw [Nat.cast_add, hzn]
        exact natCast_zmod_ne_of_valMinAbs_le (natAbs_valMinAbs_le_torusBoxRadius hv 0)
          (by dsimp only [q]; omega) (by dsimp only [q]; omega) hq0
      · intro hmem; rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
        have hv_eq : v = s₀ + intToTorus z + Pi.single k 1 := by
          calc v = (m - s₀ - intToTorus z + v) - (m - s₀ - intToTorus z) := by abel
            _ = s₀ + intToTorus z + Pi.single k 1 := by rw [hveq]; abel
        let b0 : ℕ := if (0 : Fin d) = k then 1 else 0
        have hb0 : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> omega
        let q : ℕ := (r + 2) + (z 0).toNat + b0
        have hq0 : (q : ZMod N) = v 0 := by
          have := congrFun hv_eq 0
          simp only [s₀, Pi.add_apply, intToTorus_apply, Pi.smul_apply, smul_eq_mul,
            latticeBasis_self, mul_one, Pi.single_apply, Int.cast_natCast] at this
          rw [this]; dsimp only [q, b0]; rw [Nat.cast_add, Nat.cast_add, hzn]
          split_ifs <;> simp [add_assoc]
        exact natCast_zmod_ne_of_valMinAbs_le (natAbs_valMinAbs_le_torusBoxRadius hv 0)
          (by dsimp only [q]; omega) (by dsimp only [q]; omega) hq0
    have hB_bound := hflow (R := r) hℓ1 (by omega) (by omega) s₀ hε hC₀ (by positivity : 0 < δ / 2)
      hu hgrad (cξ := 1 / 4) (by norm_num)
      (fun i ↦ (hasCylinderSupport_thetaPlusSite (V N) T u i).mono
        (image_add_subset_torusBall_torusBoxRadius (V N) i))
      (fun i ↦ hasSubgaussianMGF_thetaPlusSite (V N) T u i) hinv_B hf0 hf1
      (fun m k _ hh _ hα' ↦
        integral_mul_omegaPlusSite_sub_le m (m + Pi.single k 1) hε hu hh hf0 hα')
    have hs0_bound : ∀ j : Fin d, (s₀ j).valMinAbs.natAbs ≤ r + 2 := fun j ↦ by
      simp only [s₀, intToTorus_apply, Pi.smul_apply, smul_eq_mul, latticeBasis_apply]
      split_ifs
      · simp only [mul_one, Int.cast_natCast]
        rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact Nat.min_le_left _ _
      · simp [ZMod.valMinAbs_zero]
    have hC_bound := integral_shifted_boxMean_mul_le (R := r) (S₀ := r + 2) hℓ1 (by omega)
      (by omega) (by omega) s₀ hs0_bound (cξ := 1 / 4) (cψ := 1 / (4 * (Real.toNNReal ε) ^ 2))
      (by norm_num) (by have : (0 : ℝ≥0) < Real.toNNReal ε := Real.toNNReal_pos.mpr hε; positivity)
      (fun i ↦ (hasCylinderSupport_thetaPlusSite (V N) T u i).mono
        (image_add_subset_torusBall_torusBoxRadius (V N) i))
      (fun i ↦ hasSubgaussianMGF_thetaPlusSite (V N) T u i)
      (fun i ↦ hasCylinderSupport_omegaPlusSite u i)
      (fun i ↦ hasSubgaussianMGF_omegaPlusSite_of_mem_Icc hε (hu i)) hf0 hf1
    have hsqrt_c :
        Real.sqrt (((1 / 4 : ℝ≥0) : ℝ) * ((1 / (4 * (Real.toNNReal ε) ^ 2) : ℝ≥0) : ℝ)) =
          1 / (4 * ε) := by
      push_cast; rw [Real.coe_toNNReal ε hε.le]
      rw [show (1 / 4 : ℝ) * (1 / (4 * ε ^ 2)) = (1 / (4 * ε)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hr'_half_le : ((r' : ℕ) : ℝ) ^ ((d : ℝ) / 2) ≤ ((r' : ℕ) : ℝ) ^ d := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_left 1 r)
        (by linarith)).trans_eq (Real.rpow_natCast _ _)
    have hB_simp : ∫ η, B η * f η ∂ν ≤
        (δ / 2) * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
          A_flow * ((r' : ℕ) : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
      have h1 : Cf * (1 / (ε ^ 4 * (δ / 2)) + C₀ / ε ^ 2) * ((1 / 4 : ℝ≥0) : ℝ) = A_flow := by
        dsimp only [A_flow]; norm_num
      have hmid : Cf * (1 / (ε ^ 4 * (δ / 2)) + C₀ / ε ^ 2) * ((1 / 4 : ℝ≥0) : ℝ) *
            ((r' : ℕ) : ℝ) ^ d * (jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ)) *
            (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) ≤
          A_flow * ((r' : ℕ) : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
        rw [h1]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgauge_le
          (by positivity)) (by positivity)).trans_eq (by ring)
      exact hB_bound.trans (by linarith)
    have hC_simp : ∫ η, C η * f η ∂ν ≤
        A_avg * ((r' : ℕ) : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
      rw [hsqrt_c] at hC_bound
      exact hC_bound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr'_half_le (by positivity)) (by positivity))
    have hrem_tot : (8 / (ε ^ 4 * δ)) * ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 +
          (C₀ / ε ^ 2) * ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) +
          (A_flow + A_avg) * (((r' : ℕ) : ℝ) ^ d * (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) ≤
        (C_asymp + C_fin) * (N : ℝ) ^ ((d : ℝ) - a) := by
      have hr2_ge1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 2)
      have hNd1_le : (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) :=
        (le_mul_of_one_le_left (by positivity) hr2_ge1).trans hrem3
      have h1 : (8 / (ε ^ 4 * δ)) * ((r + 2 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ 2 ≤
          (8 / (ε ^ 4 * δ)) * (C_rem * (N : ℝ) ^ ((d : ℝ) - a)) := by
        rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrem2 (by positivity)
      have h2 : (C₀ / ε ^ 2) * ((r + 2 : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) ≤
          (C₀ / ε ^ 2) * (C_rem * (N : ℝ) ^ ((d : ℝ) - a)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrem3 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hrem1 (by positivity : 0 ≤ A_flow + A_avg)
      have h4 := mul_le_mul_of_nonneg_left hNd1_le
        (by positivity : 0 ≤ (d : ℝ) * C₀ / (2 * ε ^ 2))
      have hfin_nn : 0 ≤ C_fin * (N : ℝ) ^ ((d : ℝ) - a) := by positivity
      dsimp only [C_asymp]; linarith
    have halg : (A_flow + A_avg) * ((r' : ℕ) : ℝ) ^ d * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) =
        (A_flow + A_avg) * ((r' : ℕ) : ℝ) ^ d * H +
          (A_flow + A_avg) * (((r' : ℕ) : ℝ) ^ d * (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by ring
    linarith [hint_split, hA_bound, hB_simp, hC_simp, hrem_tot, halg]

end TheoremUBVPlus

/-! ### 2. Remark 4.3 (`\label{rem:transfV+toV-}`): spin-flip transfer to $-V^-$ -/

section SpinFlipTransfer

/-- On an empty interaction neighborhood, `schellingVPlus` vanishes identically. -/
@[simp]
theorem schellingVPlus_empty {d N : ℕ} [NeZero N] (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVPlus (∅ : Finset (Fin d → ZMod N)) T u η = 0 := by
  rw [schellingVPlus_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : ∀ ξ : (Fin d → ZMod N) → Bool, cPlusConfig ∅ T i ξ = cPlusConfig ∅ T i η :=
    fun _ ↦ by simp only [cPlusConfig_def, meanField_def, Finset.sum_empty, zero_div]
  have hp : cPlusProfile ∅ T i u = cPlusConfig ∅ T i η := by
    rw [cPlusProfile_def]; simp_rw [hc]; simp
  rw [hp, sub_self, zero_mul, zero_mul]

/-- On an empty interaction neighborhood, `schellingVMinus` vanishes identically. -/
@[simp]
theorem schellingVMinus_empty {d N : ℕ} [NeZero N] (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVMinus (∅ : Finset (Fin d → ZMod N)) T u η = 0 := by
  rw [schellingVMinus_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : ∀ ξ : (Fin d → ZMod N) → Bool, cMinusConfig ∅ T i ξ = cMinusConfig ∅ T i η :=
    fun _ ↦ by simp only [cMinusConfig_def, meanField_def, Finset.sum_empty, zero_div]
  have hp : cMinusProfile ∅ T i u = cMinusConfig ∅ T i η := by
    rw [cMinusProfile_def]; simp_rw [hc]; simp
  rw [hp, sub_self, zero_mul, zero_mul]

/-- **Spin-flip expectation identity for $-V^-$**: for any nonempty interaction neighborhood $V$,
reflecting configurations via `flipConfig` ($\eta \mapsto 1 - \eta$) and the profile via
$u \mapsto 1 - u$ rewrites $\int (-V^-(u, \eta)) f(\eta)\,\mathrm{d}\nu_u$ as
$\int V^+(1 - u, \xi) f(1 - \xi)\,\mathrm{d}\nu_{1 - u}$. -/
theorem integral_neg_schellingVMinus_mul_eq {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (f : ((Fin d → ZMod N) → Bool) → ℝ) :
    ∫ η, (-schellingVMinus V T u η) * f η ∂bernoulliProdProfile u =
      ∫ ξ, schellingVPlus V T (fun i ↦ 1 - u i) ξ * f (flipConfig ξ)
        ∂bernoulliProdProfile (fun i ↦ 1 - u i) := by
  rw [← map_flipConfig_bernoulliProdProfile u,
    integral_map measurable_flipConfig.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [schellingVMinus_eq_neg_schellingVPlus_flipConfig hV T u η, neg_neg, flipConfig_flipConfig]

private lemma discreteGradSup_one_sub {d N : ℕ} [NeZero N] (u : (Fin d → ZMod N) → ℝ) :
    discreteGradSup (fun i ↦ 1 - u i) = discreteGradSup u := by
  have hle : ∀ w : (Fin d → ZMod N) → ℝ,
      discreteGradSup (fun i ↦ 1 - w i) ≤ discreteGradSup w := fun w ↦ by
    rw [discreteGradSup_le_iff (discreteGradSup_nonneg w)]; intro i k
    rw [show (1 - w (i + Pi.single k 1)) - (1 - w i) = -(w (i + Pi.single k 1) - w i) by ring,
      abs_neg]
    exact abs_sub_le_discreteGradSup w i k
  exact le_antisymm (hle u) (by simpa [sub_sub_cancel] using hle (fun i ↦ 1 - u i))

private lemma flipConfig_swapCoord_flipConfig {Λ : Type*} (a b : Λ) (η : Λ → Bool) :
    flipConfig (swapCoord a b (flipConfig η)) = swapCoord a b η := by
  ext z; rw [flipConfig_apply]
  by_cases hza : z = a
  · subst hza; rw [swapCoord_left, swapCoord_left, flipConfig_apply, Bool.not_not]
  · by_cases hzb : z = b
    · subst hzb; rw [swapCoord_right, swapCoord_right, flipConfig_apply, Bool.not_not]
    · rw [swapCoord_of_ne _ hza hzb, swapCoord_of_ne _ hza hzb, flipConfig_apply, Bool.not_not]

private lemma integral_rateCarreDuChamp_kawasakiRate_flipConfig {d N : ℕ} [NeZero N]
    (u : (Fin d → ZMod N) → ℝ) (g : ((Fin d → ZMod N) → Bool) → ℝ) :
    ∫ ξ, rateCarreDuChamp kawasakiRate (fun ω ↦ g (flipConfig ω)) ξ
        ∂bernoulliProdProfile (fun i ↦ 1 - u i) =
      ∫ η, rateCarreDuChamp kawasakiRate g η ∂bernoulliProdProfile u := by
  rw [← map_flipConfig_bernoulliProdProfile u,
    integral_map measurable_flipConfig.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [rateCarreDuChamp_kawasakiRate, flipConfig_swapCoord_flipConfig,
      flipConfig_flipConfig])

private lemma toReal_klDiv_withDensity_flipConfig {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) :
    (InformationTheory.klDiv
      ((bernoulliProdProfile (fun i ↦ 1 - u i)).withDensity
        (fun ξ ↦ ENNReal.ofReal (f (flipConfig ξ))))
      (bernoulliProdProfile (fun i ↦ 1 - u i))).toReal =
    (InformationTheory.klDiv
      ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
      (bernoulliProdProfile u)).toReal := by
  set ν := bernoulliProdProfile u; set ν' := bernoulliProdProfile (fun i ↦ 1 - u i)
  set μ := ν.withDensity (fun η ↦ ENNReal.ofReal (f η))
  set μ' := ν'.withDensity (fun ξ ↦ ENNReal.ofReal (f (flipConfig ξ)))
  have hu' : ∀ i, 1 - u i ∈ Set.Ioo 0 1 := fun i ↦ ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩
  have hf1' : ∫ ξ, f (flipConfig ξ) ∂ν' = 1 := by
    rw [show ν' = ν.map flipConfig from (map_flipConfig_bernoulliProdProfile u).symm,
      integral_map measurable_flipConfig.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    simpa only [flipConfig_flipConfig] using hf1
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Filter.Eventually.of_forall hf0), hf1, ENNReal.ofReal_one]⟩
  have _ : IsProbabilityMeasure μ' := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Filter.Eventually.of_forall fun ξ ↦ hf0 (flipConfig ξ)), hf1', ENNReal.ofReal_one]⟩
  have hν_sing : ∀ ξ, ν'.real {ξ} = ν.real {flipConfig ξ} := fun ξ ↦ by
    rw [bernoulliProdProfile_real_singleton_eq (fun i ↦ ⟨(hu' i).1.le, (hu' i).2.le⟩),
      bernoulliProdProfile_real_singleton_eq (fun i ↦ ⟨(hu i).1.le, (hu i).2.le⟩)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [flipConfig_apply]; cases ξ i <;> simp
  have hμ_sing : ∀ (σ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure σ]
      (g : ((Fin d → ZMod N) → Bool) → ℝ), (∀ x, 0 ≤ g x) → ∀ x,
      (σ.withDensity (fun y ↦ ENNReal.ofReal (g y))).real {x} = g x * σ.real {x} :=
    fun σ _ g hg x ↦ by
      rw [measureReal_def, withDensity_apply _ (measurableSet_singleton x),
        lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg x), ← measureReal_def]
  rw [toReal_klDiv_prob_eq_sum_log_singleton (bernoulliProdProfile_real_singleton_pos hu'),
    toReal_klDiv_prob_eq_sum_log_singleton (bernoulliProdProfile_real_singleton_pos hu)]
  refine Fintype.sum_bijective flipConfig (Function.Involutive.bijective flipConfig_flipConfig)
    _ _ fun ξ ↦ ?_
  dsimp only [μ', μ]
  rw [hμ_sing ν' _ (fun y ↦ hf0 (flipConfig y)) ξ, hμ_sing ν f hf0 (flipConfig ξ), hν_sing ξ]

/-- **Global upper bound for $-V^-$** in all dimensions $d \ge 1$, holding for every
$N \in \mathbb{N}_+$ without assuming `(V N).Nonempty`. -/
theorem exists_integral_neg_schellingVMinus_mul_le (d : ℕ) [NeZero d]
    {ε C₀ δ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ {δ_rad a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ C₂ > 0, ∀ (N : ℕ+) (T : ℝ)
        {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
        (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
        {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
        (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
        ∫ η, (-schellingVMinus (V N) T u η) * f η ∂bernoulliProdProfile u ≤
          δ * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
                ∂bernoulliProdProfile u +
            C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
                (bernoulliProdProfile u)).toReal +
            C₂ * (N : ℝ) ^ ((d : ℝ) - a) := by
  obtain ⟨C₁, hC₁, hVPlus⟩ := exists_integral_schellingVPlus_mul_le d hε hC₀ hδ
  refine ⟨C₁, hC₁, fun {δ_rad a} ha0 ha_lt {V} h0 hV ↦ ?_⟩
  obtain ⟨C₂, hC₂, hbound⟩ := hVPlus ha0 ha_lt h0 hV
  refine ⟨C₂, hC₂, fun N T {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  by_cases hne : (V N).Nonempty
  · rw [integral_neg_schellingVMinus_mul_eq hne T u f]
    have hu' : ∀ i, 1 - u i ∈ Set.Icc ε (1 - ε) := fun i ↦
      ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩
    have hgrad' : discreteGradSup (fun i ↦ 1 - u i) ≤ C₀ / (N : ℝ) := by
      rwa [discreteGradSup_one_sub]
    have hf1' : ∫ ξ, f (flipConfig ξ) ∂bernoulliProdProfile (fun i ↦ 1 - u i) = 1 := by
      rw [← map_flipConfig_bernoulliProdProfile u,
        integral_map measurable_flipConfig.aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
      simpa only [flipConfig_flipConfig] using hf1
    have hb := hbound N T hu' hgrad' (fun ξ ↦ hf0 (flipConfig ξ)) hf1'
    have hu_ioo : ∀ i, u i ∈ Set.Ioo 0 1 := fun i ↦
      ⟨hε.trans_le (hu i).1, by linarith [(hu i).2, hε]⟩
    rwa [integral_rateCarreDuChamp_kawasakiRate_flipConfig u (fun ω ↦ Real.sqrt (f ω)),
      toReal_klDiv_withDensity_flipConfig hu_ioo hf0 hf1] at hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [schellingVMinus_empty, neg_zero, zero_mul, integral_zero]
    have hK_nn : 0 ≤ ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
        ∂bernoulliProdProfile u :=
      integral_nonneg fun η ↦ rateCarreDuChamp_nonneg hasNonnegOffDiag_kawasakiRate _ η
    have hH_nn : 0 ≤ (InformationTheory.klDiv
        ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
        (bernoulliProdProfile u)).toReal := ENNReal.toReal_nonneg
    positivity

end SpinFlipTransfer

/-! ### 3. Section 4.1.3 Kawasaki quadratic fluctuation $V$ bounds -/

section KawasakiFluctuation

/-- Linearity in $\alpha$: negating $\alpha$ negates `schellingVKawasaki α u η`. -/
@[simp]
theorem schellingVKawasaki_neg {d N : ℕ} [NeZero N] (α : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVKawasaki (-α) u η = -schellingVKawasaki α u η := by
  simp only [schellingVKawasaki_def]; ring

private lemma abs_omegaSite_le {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    |omegaSite u i η| ≤ 2 / ε := by
  have hχ : ε / 2 ≤ bernoulliVar (u i) := half_le_bernoulliVar_of_mem_Icc hε.le (hu i)
  have hχ_pos : 0 < bernoulliVar (u i) := (half_pos hε).trans_le hχ
  rw [omegaSite_def, abs_div, abs_of_pos hχ_pos]
  have hnum : |occInd (η i) - u i| ≤ 1 := by
    cases η i <;> simp only [occInd_true, occInd_false, abs_le] <;>
      constructor <;> linarith [(hu i).1, (hu i).2, hε]
  exact (div_le_div₀ zero_le_one hnum (half_pos hε) hχ).trans_eq (by field_simp [hε.ne'])

private lemma exists_integral_schellingVKawasaki_mul_le_split (d : ℕ) [NeZero d] (α : ℝ)
    {ε C₀ δ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ {a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∃ C₂ > 0, ∀ (N : ℕ+)
        {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
        (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
        {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
        (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
        ∫ η, schellingVKawasaki α u η * f η ∂bernoulliProdProfile u ≤
          δ * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
                ∂bernoulliProdProfile u +
            C₁ * (InformationTheory.klDiv
              ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
              (bernoulliProdProfile u)).toReal +
            C₂ * (N : ℝ) ^ ((d : ℝ) - a) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rcases exists_integral_shifted_flow_diff_le d with ⟨Cf, hCf, hflow⟩
  let M : ℝ := 2 * |α| * C₀ ^ 2 + 1; have hM_pos : 0 < M := by positivity
  let δ_dir : ℝ := δ / (d : ℝ); have hδ_dir : 0 < δ_dir := by positivity
  let A_flow : ℝ := Cf * (1 / (ε ^ 4 * δ_dir) + C₀ / ε ^ 2) * (M ^ 2 / ε ^ 2)
  let A_avg : ℝ := (180 : ℝ) ^ d * (M / ε ^ 2)
  let C₁ : ℝ := (d : ℝ) * (A_flow + A_avg)
  refine ⟨C₁, by positivity, fun {a} ha0 ha_lt ↦ ?_⟩
  obtain ⟨N₀, _, C_rem, hC_rem, hscale⟩ :=
    exists_scale_and_asymp_bound (d := d) (δ_rad := 1) zero_lt_one ha0 ha_lt hC₀ hε
  let C_asymp : ℝ := (C₁ + (d : ℝ) ^ 2 * C₀ / (2 * ε ^ 2)) * C_rem
  let C_fin : ℝ := (8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2 + 1) * (N₀ : ℝ) ^ a
  refine ⟨C_asymp + C_fin, by positivity, fun N {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  set ν := bernoulliProdProfile u
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν :=
    integral_nonneg fun η ↦ rateCarreDuChamp_nonneg hasNonnegOffDiag_kawasakiRate _ η
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hsq_grad : ∀ (i : Fin d → ZMod N) (k : Fin d),
      (N : ℝ) ^ 2 * (u i - u (i + Pi.single k 1)) ^ 2 ≤ C₀ ^ 2 := fun i k ↦ by
    have h1 : |u i - u (i + Pi.single k 1)| ≤ C₀ / (N : ℝ) := by
      rw [abs_sub_comm]; exact (abs_sub_le_discreteGradSup u i k).trans hgrad
    have h2 : (u i - u (i + Pi.single k 1)) ^ 2 ≤ (C₀ / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
  by_cases hN_lt : (N : ℕ) < N₀
  · have hpt : ∀ η, schellingVKawasaki α u η ≤
        (8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2 + 1) * (N : ℝ) ^ d := fun η ↦ by
      rw [schellingVKawasaki_eq_two_mul α u η, Finset.mul_sum]
      have hterm : ∀ (i : Fin d → ZMod N) (k : Fin d),
          2 * α * (N : ℝ) ^ 2 * ((u i - u (i + Pi.single k 1)) ^ 2 *
            omegaSite u (i + Pi.single k 1) η * omegaSite u i η) ≤
            8 * |α| * C₀ ^ 2 / ε ^ 2 := fun i k ↦ (le_abs_self _).trans <| by
        have hsq : |2 * α * (N : ℝ) ^ 2 * (u i - u (i + Pi.single k 1)) ^ 2| ≤
            2 * |α| * C₀ ^ 2 := by
          rw [show 2 * α * (N : ℝ) ^ 2 * (u i - u (i + Pi.single k 1)) ^ 2 =
              (2 * α) * ((N : ℝ) ^ 2 * (u i - u (i + Pi.single k 1)) ^ 2) by ring,
            abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hsq_grad i k) (by positivity)
        rw [show 2 * α * (N : ℝ) ^ 2 * ((u i - u (i + Pi.single k 1)) ^ 2 *
            omegaSite u (i + Pi.single k 1) η * omegaSite u i η) =
          (2 * α * (N : ℝ) ^ 2 * (u i - u (i + Pi.single k 1)) ^ 2) *
            (omegaSite u (i + Pi.single k 1) η * omegaSite u i η) by ring,
          abs_mul, abs_mul (omegaSite _ _ _) (omegaSite _ _ _)]
        have hom := mul_le_mul (abs_omegaSite_le hε hu (i + Pi.single k 1) η)
          (abs_omegaSite_le hε hu i η) (abs_nonneg _) (by positivity)
        exact (mul_le_mul hsq hom (by positivity) (by positivity)).trans_eq
          (by field_simp [hε.ne']; ring)
      refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (8 * |α| * C₀ ^ 2 / ε ^ 2))
        fun i _ ↦ ?_).trans ?_
      · rw [Finset.mul_sum]
        exact (Finset.sum_le_sum (g := fun _ ↦ 8 * |α| * C₀ ^ 2 / ε ^ 2)
          fun k _ ↦ hterm i k).trans_eq (by simp)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          ZMod.card, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
        exact ((by ring : (N : ℝ) ^ d * ((d : ℝ) * (8 * |α| * C₀ ^ 2 / ε ^ 2)) =
          (8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2) * (N : ℝ) ^ d)).trans_le
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h1 : ∫ η, schellingVKawasaki α u η * f η ∂ν ≤
        (8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2 + 1) * (N : ℝ) ^ d :=
      (integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
        mul_le_mul_of_nonneg_right (hpt η) (hf0 η)).trans_eq
          (by rw [integral_const_mul, hf1, mul_one])
    have hNa := Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_lt.le : (N : ℝ) ≤ N₀) ha0.le
    have hpow_split : (8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2 + 1) * (N : ℝ) ^ d =
        ((8 * (d : ℝ) * |α| * C₀ ^ 2 / ε ^ 2 + 1) * (N : ℝ) ^ a) * (N : ℝ) ^ ((d : ℝ) - a) := by
      symm; rw [mul_assoc, ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_natCast]
    have hint : ∫ η, schellingVKawasaki α u η * f η ∂ν ≤ C_fin * (N : ℝ) ^ ((d : ℝ) - a) :=
      h1.trans (hpow_split.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNa (by positivity)) (by positivity)))
    have hnonneg : 0 ≤ δ * (N : ℝ) ^ 2 *
        ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
        C₁ * H + C_asymp * (N : ℝ) ^ ((d : ℝ) - a) := by positivity
    linarith [show (C_asymp + C_fin) * (N : ℝ) ^ ((d : ℝ) - a) =
      C_asymp * (N : ℝ) ^ ((d : ℝ) - a) + C_fin * (N : ℝ) ^ ((d : ℝ) - a) by ring]
  · push Not at hN_lt
    have hr0 : ((0 : ℕ) : ℝ) ≤ 1 * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by
      simp only [Nat.cast_zero, one_mul]
      exact Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr N.pos)) _
    obtain ⟨hℓ1, h2_le_ℓ, h2ℓ4, _, hgauge_le, hrem1, _, hrem3⟩ := hscale N hN_lt 0 hr0
    set σ : ℝ := ((if d = 1 then (1 : ℝ) / 2 else 1) - a) / 2
    set ℓ : ℕ := Nat.floor ((N : ℝ) ^ ((a + σ) / (d : ℝ)))
    let cψ : ℝ≥0 := 1 / Real.toNNReal ε ^ 2; let cξ : ℝ≥0 := Real.toNNReal M ^ 2 * cψ
    have hcψ_pos : 0 < cψ := by
      have : (0 : ℝ≥0) < Real.toNNReal ε := Real.toNNReal_pos.mpr hε; positivity
    have hcξ_pos : 0 < cξ := by
      have : (0 : ℝ≥0) < Real.toNNReal M := Real.toNNReal_pos.mpr hM_pos; positivity
    have hcξ_coe : (cξ : ℝ) = M ^ 2 / ε ^ 2 := by
      dsimp only [cξ, cψ]; push_cast
      rw [Real.coe_toNNReal M hM_pos.le, Real.coe_toNNReal ε hε.le]; ring
    have hsqrt_c : Real.sqrt ((cξ : ℝ) * (cψ : ℝ)) = M / ε ^ 2 := by
      have hcψ_coe : (cψ : ℝ) = 1 / ε ^ 2 := by
        dsimp only [cψ]; push_cast; rw [Real.coe_toNNReal ε hε.le]
      rw [hcξ_coe, hcψ_coe, show (M ^ 2 / ε ^ 2) * (1 / ε ^ 2) = (M / ε ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    let dirSum : Fin d → ((Fin d → ZMod N) → Bool) → ℝ := fun k₀ η ↦ ∑ i : Fin d → ZMod N,
      (2 * α * (N : ℝ) ^ 2 * (u i - u (i + Pi.single k₀ 1)) ^ 2 * omegaSite u i η) *
        omegaSite u (i + Pi.single k₀ 1) η
    have hVK_eq : ∀ η, schellingVKawasaki α u η = ∑ k₀ : Fin d, dirSum k₀ η := fun η ↦ by
      rw [schellingVKawasaki_eq_two_mul α u η, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdir_bound : ∀ k₀ : Fin d, ∫ η, dirSum k₀ η * f η ∂ν ≤
        δ_dir * (N : ℝ) ^ 2 * ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
          (A_flow + A_avg) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := fun k₀ ↦ by
      let s : Fin d → ZMod N := Pi.single k₀ 1
      let w : (Fin d → ZMod N) → ℝ := fun i ↦ 2 * α * (N : ℝ) ^ 2 * (u i - u (i + s)) ^ 2
      let ξ : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ := fun i η ↦ w i * omegaSite u i η
      have hcs_ξ0 : ∀ i, HasCylinderSupport {i} (ξ i) := fun i ↦
        (hasCylinderSupport_const {i} (w i)).mul (hasCylinderSupport_omegaSite u i)
      have hcs_ξ : ∀ i, HasCylinderSupport (torusBall i 0) (ξ i) := fun i ↦
        (hcs_ξ0 i).mono (Finset.singleton_subset_iff.mpr (self_mem_torusBall i 0))
      have hsg_ξ : ∀ i, HasSubgaussianMGF (ξ i) cξ ν := fun i ↦ by
        refine hasSubgaussianMGF_mono
          ((hasSubgaussianMGF_omegaSite_of_mem_Icc hε (hu i)).const_mul_nnnorm (w i)) ?_
        change ‖w i‖₊ ^ 2 * cψ ≤ Real.toNNReal M ^ 2 * cψ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow,
          coe_nnNorm, Real.coe_toNNReal M hM_pos.le, Real.norm_eq_abs]
        have hw_le : |w i| ≤ M := by
          have h1 : |w i| ≤ 2 * |α| * C₀ ^ 2 := by
            dsimp only [w, s]
            rw [show 2 * α * (N : ℝ) ^ 2 * (u i - u (i + Pi.single k₀ 1)) ^ 2 =
                (2 * α) * ((N : ℝ) ^ 2 * (u i - u (i + Pi.single k₀ 1)) ^ 2) by ring,
              abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (hsq_grad i k₀) (by positivity)
          dsimp only [M]; linarith
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hw_le 2) (NNReal.coe_nonneg cψ)
      have hinv_ξ : ∀ (m : Fin d → ZMod N) (k : Fin d), ∀ z ∈ latticeBlock d (2 * ℓ - 1), ∀ η,
          ξ (m - s - intToTorus z) (swapCoord m (m + Pi.single k 1) η) =
            ξ (m - s - intToTorus z) η := fun m k z hz η ↦ by
        have hzk0 := mem_latticeBlock.mp hz k₀
        have hzn : (((z k₀).toNat : ℕ) : ZMod N) = (z k₀ : ZMod N) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hzk0.1]
        have h0_le : (0 : ZMod N).valMinAbs.natAbs ≤ 0 := by simp [ZMod.valMinAbs_zero]
        refine hasCylinderSupport_swapCoord_eq (hcs_ξ0 (m - s - intToTorus z)) ?_ ?_ η
        · intro hmem
          have heq : s + intToTorus z = 0 := by
            have := Finset.mem_singleton.mp hmem
            calc s + intToTorus z = m - (m - s - intToTorus z) := by abel
              _ = 0 := by rw [← this, sub_self]
          let q : ℕ := 1 + (z k₀).toNat
          have hq0 : (q : ZMod N) = 0 := by
            have := congrFun heq k₀
            simp only [s, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, intToTorus_apply] at this
            dsimp only [q]; rwa [Nat.cast_add, Nat.cast_one, hzn]
          exact natCast_zmod_ne_of_valMinAbs_le h0_le
            (by dsimp only [q]; omega) (by dsimp only [q]; omega) hq0
        · intro hmem
          have heq : s + Pi.single k 1 + intToTorus z = 0 := by
            have := Finset.mem_singleton.mp hmem
            calc s + Pi.single k 1 + intToTorus z
                = (m + Pi.single k 1) - (m - s - intToTorus z) := by abel
              _ = 0 := by rw [← this, sub_self]
          let bk : ℕ := if k₀ = k then 1 else 0
          have hbk : bk ≤ 1 := by dsimp only [bk]; split_ifs <;> omega
          let q : ℕ := 1 + bk + (z k₀).toNat
          have hq0 : (q : ZMod N) = 0 := by
            have := congrFun heq k₀
            simp only [s, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same,
              Pi.single_apply, intToTorus_apply] at this
            dsimp only [q, bk]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hzn]
            split_ifs at this ⊢ <;> simpa [eq_comm] using this
          exact natCast_zmod_ne_of_valMinAbs_le h0_le
            (by dsimp only [q]; omega) (by dsimp only [q]; omega) hq0
      have hs_bound : ∀ j : Fin d, (s j).valMinAbs.natAbs ≤ 1 := fun j ↦ by
        dsimp only [s]; rw [Pi.single_apply]; split_ifs
        · rw [ZMod.valMinAbs_natAbs_eq_min, ← Nat.cast_one, ZMod.val_natCast]
          exact (Nat.min_le_left _ _).trans (Nat.mod_le 1 N)
        · simp [ZMod.valMinAbs_zero]
      let B : ((Fin d → ZMod N) → Bool) → ℝ := fun η ↦
        ∑ i : Fin d → ZMod N, (ξ i η * omegaSite u (i + s) η -
          ∑ z ∈ latticeBlock d (2 * ℓ - 1),
            ξ i η * omegaSite u (i + s + intToTorus z) η * boxUniformConv d ℓ z)
      let C : ((Fin d → ZMod N) → Bool) → ℝ := fun η ↦
        ∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
          ξ i η * omegaSite u (i + s + intToTorus z) η * boxUniformConv d ℓ z
      have hsplit : ∀ η, dirSum k₀ η = B η + C η := fun η ↦ by
        dsimp only [dirSum, B, C, ξ, w, s]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_split : ∫ η, dirSum k₀ η * f η ∂ν =
          (∫ η, B η * f η ∂ν) + (∫ η, C η * f η ∂ν) := by
        simp_rw [hsplit, add_mul]; exact integral_add Integrable.of_finite Integrable.of_finite
      have hB := hflow (R := 0) hℓ1 (Nat.zero_le ℓ) (by omega) s hε hC₀ hδ_dir hu hgrad
        hcξ_pos hcs_ξ hsg_ξ hinv_ξ hf0 hf1
        (fun m k _ hh _ hα' ↦
          integral_mul_omegaSite_sub_le m (m + Pi.single k 1) hε hu hh hf0 hα')
      have hC := integral_shifted_boxMean_mul_le (R := 0) (S₀ := 1) hℓ1 (Nat.zero_le ℓ)
        (by omega) (by omega) s hs_bound hcξ_pos hcψ_pos hcs_ξ hsg_ξ
        (fun i ↦ hasCylinderSupport_omegaSite u i)
        (fun i ↦ hasSubgaussianMGF_omegaSite_of_mem_Icc hε (hu i)) hf0 hf1
      have hB_simp : ∫ η, B η * f η ∂ν ≤
          δ_dir * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν +
            A_flow * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
            ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
        rw [hcξ_coe, show ((max 1 0 : ℕ) : ℝ) ^ d = 1 by simp] at hB
        have hmid : Cf * (1 / (ε ^ 4 * δ_dir) + C₀ / ε ^ 2) * (M ^ 2 / ε ^ 2) * 1 *
              (jaraMenezesGauge d ℓ * (ℓ : ℝ) ^ d / (N : ℝ)) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) ≤
            A_flow * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
          rw [show Cf * (1 / (ε ^ 4 * δ_dir) + C₀ / ε ^ 2) * (M ^ 2 / ε ^ 2) * 1 = A_flow by
            dsimp only [A_flow]; ring]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgauge_le
            (by positivity)) (by positivity)).trans_eq (by ring)
        exact hB.trans (by linarith)
      have hC_simp : ∫ η, C η * f η ∂ν ≤ A_avg * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
        rw [hsqrt_c, show ((max 1 0 : ℕ) : ℝ) ^ ((d : ℝ) / 2) = 1 by simp] at hC
        exact hC.trans_eq (by dsimp only [A_avg]; ring)
      linarith [hint_split, hB_simp, hC_simp]
    have hint_sum : ∫ η, schellingVKawasaki α u η * f η ∂ν =
        ∑ k₀ : Fin d, ∫ η, dirSum k₀ η * f η ∂ν := by
      simp_rw [hVK_eq, Finset.sum_mul]
      exact integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
    rw [hint_sum]
    have hsum_le : ∑ k₀ : Fin d, ∫ η, dirSum k₀ η * f η ∂ν ≤
        (d : ℝ) * (δ_dir * (N : ℝ) ^ 2 *
          (∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν) +
          (A_flow + A_avg) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1)) :=
      (Finset.sum_le_sum fun k₀ _ ↦ hdir_bound k₀).trans_eq (by simp; ring)
    have hd_δ : (d : ℝ) * δ_dir = δ := by dsimp only [δ_dir]; field_simp [hd_pos.ne']
    have hrem1' : (N : ℝ) ^ d / (ℓ : ℝ) ^ d ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
      simpa using hrem1
    have hrem3' : (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by
      have : 2 * (N : ℝ) ^ (d - 1) ≤ C_rem * (N : ℝ) ^ ((d : ℝ) - a) := by simpa using hrem3
      linarith [pow_nonneg hN_pos.le (d - 1)]
    have hr1 := mul_le_mul_of_nonneg_left hrem1' (by positivity : 0 ≤ C₁)
    have hr2 := mul_le_mul_of_nonneg_left hrem3'
      (by positivity : 0 ≤ (d : ℝ) ^ 2 * C₀ / (2 * ε ^ 2))
    have hfin_nn : 0 ≤ C_fin * (N : ℝ) ^ ((d : ℝ) - a) := by positivity
    have hexpand : (d : ℝ) * (δ_dir * (N : ℝ) ^ 2 *
          (∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν) +
          (A_flow + A_avg) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1)) =
        δ * (N : ℝ) ^ 2 *
          (∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η ∂ν) +
          C₁ * H + C₁ * ((N : ℝ) ^ d / (ℓ : ℝ) ^ d) +
          ((d : ℝ) ^ 2 * C₀ / (2 * ε ^ 2)) * (N : ℝ) ^ (d - 1) := by
      rw [← hd_δ]; dsimp only [C₁]; ring
    dsimp only [C_asymp]; linarith [hsum_le, hexpand, hr1, hr2, hfin_nn]

/-- **Kawasaki quadratic fluctuation bound for $+V$** in every dimension $d \ge 1$ and for all
$N \in \mathbb{N}_+$. -/
theorem exists_integral_schellingVKawasaki_mul_le (d : ℕ) [NeZero d] (α : ℝ)
    {ε C₀ δ a : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (ha0 : 0 < a) (ha_lt : a < if d = 1 then (1 : ℝ) / 2 else 1) :
    ∃ C_K > 0, ∀ (N : ℕ+)
      {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
      {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
      ∫ η, schellingVKawasaki α u η * f η ∂bernoulliProdProfile u ≤
        δ * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
              ∂bernoulliProdProfile u +
          C_K * ((InformationTheory.klDiv
            ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
            (bernoulliProdProfile u)).toReal + (N : ℝ) ^ ((d : ℝ) - a)) := by
  obtain ⟨C₁, hC₁, hsplit⟩ := exists_integral_schellingVKawasaki_mul_le_split d α hε hC₀ hδ
  obtain ⟨C₂, hC₂, hbound⟩ := hsplit ha0 ha_lt
  refine ⟨C₁ + C₂, by positivity, fun N {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  have hb := hbound N hu hgrad hf0 hf1
  have hH_nn : 0 ≤ (InformationTheory.klDiv
      ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
      (bernoulliProdProfile u)).toReal := ENNReal.toReal_nonneg
  have hN_nn : 0 ≤ (N : ℝ) ^ ((d : ℝ) - a) := by positivity
  nlinarith

/-- **Kawasaki quadratic fluctuation bound for $-V$** (matching the $-V$ sign in $\mathcal{J}_t$)
in every dimension $d \ge 1$ and for all $N \in \mathbb{N}_+$. -/
theorem exists_integral_neg_schellingVKawasaki_mul_le (d : ℕ) [NeZero d] (α : ℝ)
    {ε C₀ δ a : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (ha0 : 0 < a) (ha_lt : a < if d = 1 then (1 : ℝ) / 2 else 1) :
    ∃ C_K > 0, ∀ (N : ℕ+)
      {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
      {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
      ∫ η, (-schellingVKawasaki α u η) * f η ∂bernoulliProdProfile u ≤
        δ * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
              ∂bernoulliProdProfile u +
          C_K * ((InformationTheory.klDiv
            ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
            (bernoulliProdProfile u)).toReal + (N : ℝ) ^ ((d : ℝ) - a)) := by
  obtain ⟨C_K, hC_K, hbound⟩ :=
    exists_integral_schellingVKawasaki_mul_le d (-α) hε hC₀ hδ ha0 ha_lt
  refine ⟨C_K, hC_K, fun N {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  simpa only [schellingVKawasaki_neg] using hbound N hu hgrad hf0 hf1

end KawasakiFluctuation

/-! ### 4. Combined current $\mathcal{J}_t$ fluctuation bounds -/

section CombinedCurrentBounds

/-- **Combined fluctuation bound for $-V + V^+ - V^-$**: holds globally for all $N \in \mathbb{N}_+$
with entropy prefactor $C$ independent of $\delta_{\mathrm{rad}}$, $a$, and $V$ (avoiding any
simultaneous `0 ∉ V N` and `(V N).Nonempty` assumption at $N = 1$). -/
theorem exists_integral_schellingCurrent_rhs_mul_le (d : ℕ) [NeZero d] (α : ℝ)
    {ε C₀ δ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {δ_rad a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ C' > 0, ∀ (N : ℕ+) (T : ℝ)
        {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
        (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
        {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
        (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
        ∫ η, (-schellingVKawasaki α u η + schellingVPlus (V N) T u η -
            schellingVMinus (V N) T u η) * f η ∂bernoulliProdProfile u ≤
          δ * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
                ∂bernoulliProdProfile u +
            C * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
                (bernoulliProdProfile u)).toReal +
            C' * (N : ℝ) ^ ((d : ℝ) - a) := by
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨C₁K, hC₁K, hK⟩ := exists_integral_schellingVKawasaki_mul_le_split d (-α) hε hC₀ hδ3
  obtain ⟨C₁P, hC₁P, hP⟩ := exists_integral_schellingVPlus_mul_le d hε hC₀ hδ3
  obtain ⟨C₁M, hC₁M, hM⟩ := exists_integral_neg_schellingVMinus_mul_le d hε hC₀ hδ3
  refine ⟨C₁K + C₁P + C₁M, by positivity, fun {δ_rad a} ha0 ha_lt {V} h0 hV ↦ ?_⟩
  obtain ⟨C₂K, hC₂K, hbK⟩ := hK ha0 ha_lt
  obtain ⟨C₂P, hC₂P, hbP⟩ := hP ha0 ha_lt h0 hV
  obtain ⟨C₂M, hC₂M, hbM⟩ := hM ha0 ha_lt h0 hV
  refine ⟨C₂K + C₂P + C₂M, by positivity, fun N T {u} hu hgrad {f} hf0 hf1 ↦ ?_⟩
  set ν := bernoulliProdProfile u
  set r' := ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hr'1 : 1 ≤ r' := one_le_pow₀ (by exact_mod_cast le_max_left 1 (torusBoxRadius (V N)))
  have h1 := hbK N hu hgrad hf0 hf1; simp only [schellingVKawasaki_neg] at h1
  have h2 := hbP N T hu hgrad hf0 hf1; have h3 := hbM N T hu hgrad hf0 hf1
  have hint_eq : ∫ η, (-schellingVKawasaki α u η + schellingVPlus (V N) T u η -
        schellingVMinus (V N) T u η) * f η ∂ν =
      (∫ η, (-schellingVKawasaki α u η) * f η ∂ν) +
        (∫ η, schellingVPlus (V N) T u η * f η ∂ν) +
        (∫ η, (-schellingVMinus (V N) T u η) * f η ∂ν) := by
    simp_rw [show ∀ η, (-schellingVKawasaki α u η + schellingVPlus (V N) T u η -
        schellingVMinus (V N) T u η) * f η =
      (-schellingVKawasaki α u η) * f η + schellingVPlus (V N) T u η * f η +
        (-schellingVMinus (V N) T u η) * f η from fun _ ↦ by ring]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite]
  have hKH : C₁K * H ≤ C₁K * r' * H := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr'1 hC₁K.le) hH_nn
  linarith

/-- **Combined current fluctuation bound for $\mathcal{J}_t$ (`schellingCurrent`)** along solutions
of the discrete reaction–diffusion PDE, assuming `(V N).Nonempty` only at the scale $N$ being
bounded. -/
theorem exists_integral_schellingCurrent_mul_le (d : ℕ) [NeZero d] (α : ℝ)
    {ε C₀ δ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {δ_rad a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ C' > 0, ∀ (N : ℕ+), (V N).Nonempty → ∀ (T β : ℝ)
        {u u' : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
        (_ : discreteGradSup u ≤ C₀ / (N : ℝ))
        (_ : ∀ i, u' i = 2 * α * (N : ℝ) ^ 2 *
          (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) +
          β * (1 - 2 * u i) + schellingDrift (V N) T i u)
        {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
        (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
        ∫ η, schellingCurrent (V N) T α β u u' η * f η ∂bernoulliProdProfile u ≤
          δ * (N : ℝ) ^ 2 *
              ∫ η, rateCarreDuChamp kawasakiRate (fun ω ↦ Real.sqrt (f ω)) η
                ∂bernoulliProdProfile u +
            C * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
                (bernoulliProdProfile u)).toReal +
            C' * (N : ℝ) ^ ((d : ℝ) - a) := by
  obtain ⟨C, hC, hrhs⟩ := exists_integral_schellingCurrent_rhs_mul_le d α hε hC₀ hδ
  refine ⟨C, hC, fun {δ_rad a} ha0 ha_lt {V} h0 hV ↦ ?_⟩
  obtain ⟨C', hC', hbound⟩ := hrhs ha0 ha_lt h0 hV
  refine ⟨C', hC', fun N hVne T β {u u'} hu hgrad hpde {f} hf0 hf1 ↦ ?_⟩
  have hu_ioo : ∀ i, u i ∈ Set.Ioo 0 1 := fun i ↦
    ⟨hε.trans_le (hu i).1, by linarith [(hu i).2, hε]⟩
  simp_rw [fun η ↦ schellingCurrent_eq_of_discretePDE (h0 N) hVne T α β hu_ioo hpde η]
  exact hbound N T hu hgrad hf0 hf1

end CombinedCurrentBounds

end Papers.arxiv_2302_09866
