module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v2),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01997.Defs
public import Papers.arxiv_2312_01997.ZetaRegularization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Infinite-Length Asymptotics, Force Density, and Periodic Roughness

Formalization of Section 3.2 (Eqs. 3.6–3.11) of Bórquez and Droguett,
*Casimir effect of a rough membrane in 2+1 Hořava–Lifshitz theory* (`arXiv:2312.01997v2`):
- Infinite-length energy density limit `E_C / L → ℰ_C` (`tendsto_casimirEnergyZeroT_div_length`,
  `tendsto_casimirEnergyZeroT_div_length_even`).
- Casimir force density `ℱ_C = -∂_a ℰ_C` (`hasDerivAt_casimirEnergyDensity`).
- Second-order perturbative expansion and quantitative cubic remainder estimate
  (`forceDensity_pert_poly_eq`, `casimirForceDensityExact_sub_pert_bound`).
- Flat membrane specializations at `z = 1, 3`, odd-`z` sign alternation, Euler reflection
  forms, and even-`z` vanishing (`casimirForceDensityPert_flat_one`,
  `casimirForceDensityPert_flat_three`, `casimirForceDensityPert_flat_odd_sign`,
  `casimirForceDensityPertReflection_even_eq_zero`, `tendsto_casimirForceDensityPert_even`).
- Periodic cosine border asymptotics and enhancement over the flat plate
  (`tendsto_integral_periodicRoughness`, `tendsto_integral_periodicRoughness_sq`,
  `casimirForceDensityPert_periodic_eq`, `abs_casimirForceDensityCos_gt_flat`,
  `casimirForceDensityCos_odd_sign`).

All results are proved under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2312.01997v2`), Section 3.2,
  Eqs. (3.6)–(3.11).
-/

noncomputable section
public section

namespace Papers.arxiv_2312_01997

open Filter MeasureTheory Set
open scoped Real Topology

/-! ## Infinite-Length Limit of Casimir Energy Density (Eq. 3.6) -/

private lemma summable_nat_add_one_rpow_neg' {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹ := Real.summable_nat_rpow_inv.2 hσ
  refine ((summable_nat_add_iff 1).2 hs).congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma summable_epstein_row {r₂ r₁ z : ℝ} (hr₂ : 0 < r₂) (hr₁ : 0 < r₁) (hz : 0 < z)
    (m : ℕ) :
    Summable fun n : ℕ ↦
      (r₂ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2) := by
  have hdom : Summable fun n : ℕ ↦ r₂ ^ (-1 - z / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(2 + z)) :=
    (summable_nat_add_one_rpow_neg' (by linarith : 1 < 2 + z)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  have hle : r₂ * ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      r₂ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)).trans_eq ?_
  rw [Real.mul_rpow hr₂.le (sq_nonneg _), ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
    Nat.cast_ofNat, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 2; ring

private lemma tail_sum_rpow_le_integral {K M : ℕ} {σ : ℝ} (hK : 1 ≤ K) (hσ : 1 < σ) :
    ∑ j ∈ Finset.range M, ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤
      (K : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range M,
      ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤
        ∫ x in ((K + j : ℕ) : ℝ)..((K + j + 1 : ℕ) : ℝ), x ^ (-2 * σ) := fun j _ ↦ by
    have hconst : ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) =
        ∫ _ in ((K + j : ℕ) : ℝ)..((K + j + 1 : ℕ) : ℝ), ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) := by
      rw [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        one_smul]
    rw [hconst]
    have hle : ((K + j : ℕ) : ℝ) ≤ ((K + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ fun x hx ↦ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hle (ContinuousOn.rpow continuousOn_id
        continuousOn_const fun x hx ↦ Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne')
    · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hx.1) hx.2 (by linarith)
  have hadj : ∀ k < M, IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 * σ)) volume
      ((K + k : ℕ) : ℝ) ((K + k + 1 : ℕ) : ℝ) := fun k _ ↦
    ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ _)
      (ContinuousOn.rpow continuousOn_id continuousOn_const fun x hx ↦
        Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne')
  have hsum_le : ∑ j ∈ Finset.range M, ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤
      ∫ x in (K : ℝ)..((K + M : ℕ) : ℝ), x ^ (-2 * σ) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simpa [Nat.cast_add, add_assoc] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) hadj
  refine hsum_le.trans ?_
  have hnot0 : (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((K + M : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right K M)]
    intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
  have hKMpos : (0 : ℝ) ≤ ((K + M : ℕ) : ℝ) ^ (-2 * σ + 1) := by positivity
  have hden : 0 < 2 * σ - 1 := by linarith
  have hnum : (((K + M : ℕ) : ℝ) ^ (-2 * σ + 1) - (K : ℝ) ^ (-2 * σ + 1)) / (-2 * σ + 1) =
      ((K : ℝ) ^ (1 - 2 * σ) - ((K + M : ℕ) : ℝ) ^ (-2 * σ + 1)) / (2 * σ - 1) := by
    rw [show (-2 * σ + 1 : ℝ) = -(2 * σ - 1) by ring,
      show (1 - 2 * σ : ℝ) = -(2 * σ - 1) by ring, div_neg]
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_right (sub_le_self _ hKMpos) hden.le

private lemma tsum_epstein_1d_le {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hσ : 1 < σ) :
    ∑' n : ℕ, (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ) ≤
      (1 + (2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * a⁻¹ * b ^ (1 - 2 * σ) := by
  have hb : 0 < b := ha.trans_le hab
  let K : ℕ := Nat.floor (b / a)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using (one_le_div ha).2 hab)
  have hK_le : (K : ℝ) ≤ b / a := Nat.floor_le (by positivity)
  have hK_half : (b / a) / 2 ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (b / a)
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hKpow : (K : ℝ) ^ (1 - 2 * σ) ≤
      (2 : ℝ) ^ (2 * σ - 1) * a ^ (2 * σ - 1) * b ^ (1 - 2 * σ) := by
    have h2a : a⁻¹ ^ (1 - 2 * σ) = a ^ (2 * σ - 1) := by
      rw [Real.inv_rpow ha.le, show (1 - 2 * σ : ℝ) = -(2 * σ - 1) by ring,
        Real.rpow_neg ha.le, inv_inv]
    have h2c : (2 : ℝ)⁻¹ ^ (1 - 2 * σ) = (2 : ℝ) ^ (2 * σ - 1) := by
      rw [Real.inv_rpow (by norm_num), show (1 - 2 * σ : ℝ) = -(2 * σ - 1) by ring,
        Real.rpow_neg (by norm_num), inv_inv]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hK_half (by linarith)).trans_eq ?_
    rw [show b / a / 2 = b * (a⁻¹ * (2 : ℝ)⁻¹) by ring,
      Real.mul_rpow hb.le (by positivity), Real.mul_rpow (inv_nonneg.mpr ha.le) (by norm_num),
      h2a, h2c]
    ring
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N K))
    (fun _ _ _ ↦ by positivity)).trans ?_
  rw [Finset.sum_range_add]
  have hhead : ∑ n ∈ Finset.range K, (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ) ≤
      a⁻¹ * b ^ (1 - 2 * σ) := by
    have hle : ∀ n ∈ Finset.range K,
        (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ) ≤ b ^ (-2 * σ) := fun n _ ↦ by
      have hsq : b ^ 2 ≤ a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2 := by
        nlinarith [sq_nonneg (a * ((n + 1 : ℕ) : ℝ))]
      refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hb) hsq (by linarith)).trans_eq ?_
      rw [← Real.rpow_natCast b 2, Nat.cast_ofNat, ← Real.rpow_mul hb.le]
      congr 1; ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (K : ℝ) * b ^ (-2 * σ) ≤ (b / a) * b ^ (-2 * σ) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = a⁻¹ * (b * b ^ (-2 * σ)) := by ring
      _ = a⁻¹ * b ^ (1 - 2 * σ) := by
          rw [← Real.rpow_one_add' hb.le (by linarith)]; congr 2; ring
  have htail : ∑ j ∈ Finset.range N, (a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ) ≤
      ((2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * a⁻¹ * b ^ (1 - 2 * σ) := by
    have hle : ∀ j ∈ Finset.range N,
        (a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ) ≤
          a ^ (-2 * σ) * ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) := fun j _ ↦ by
      have hsq : a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 ≤
          a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 + b ^ 2 := by linarith [sq_nonneg b]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (sq_nonneg a) (sq_nonneg _),
        ← Real.rpow_natCast a 2, ← Real.rpow_natCast ((K + j + 1 : ℕ) : ℝ) 2,
        Nat.cast_ofNat, ← Real.rpow_mul ha.le, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1 <;> ring_nf
    have hsum_tail := Finset.sum_le_sum hle
    rw [← Finset.mul_sum] at hsum_tail
    have ht1 := mul_le_mul_of_nonneg_left (tail_sum_rpow_le_integral (M := N) hK1 hσ)
      (Real.rpow_nonneg ha.le (-2 * σ))
    have hden : 0 < 2 * σ - 1 := by linarith
    have ht2 : a ^ (-2 * σ) * ((K : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) ≤
        a ^ (-2 * σ) * ((2 : ℝ) ^ (2 * σ - 1) * a ^ (2 * σ - 1) * b ^ (1 - 2 * σ) /
          (2 * σ - 1)) := by gcongr
    have ha_pow : a ^ (-2 * σ) * a ^ (2 * σ - 1) = a⁻¹ := by
      rw [← Real.rpow_add ha, show -2 * σ + (2 * σ - 1) = -1 by ring, Real.rpow_neg_one]
    calc ∑ j ∈ Finset.range N, (a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ)
        ≤ a ^ (-2 * σ) * ∑ j ∈ Finset.range N, ((K + j + 1 : ℕ) : ℝ) ^ (-2 * σ) := hsum_tail
      _ ≤ a ^ (-2 * σ) * ((K : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := ht1
      _ ≤ a ^ (-2 * σ) * ((2 : ℝ) ^ (2 * σ - 1) * a ^ (2 * σ - 1) * b ^ (1 - 2 * σ) /
            (2 * σ - 1)) := ht2
      _ = ((2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * (a ^ (-2 * σ) * a ^ (2 * σ - 1)) *
            b ^ (1 - 2 * σ) := by ring
      _ = ((2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * a⁻¹ * b ^ (1 - 2 * σ) := by rw [ha_pow]
  calc (∑ n ∈ Finset.range K, (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ)) +
        ∑ j ∈ Finset.range N, (a ^ 2 * ((K + j + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-σ)
      ≤ a⁻¹ * b ^ (1 - 2 * σ) +
          ((2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * a⁻¹ * b ^ (1 - 2 * σ) :=
        add_le_add hhead htail
    _ = (1 + (2 : ℝ) ^ (2 * σ - 1) / (2 * σ - 1)) * a⁻¹ * b ^ (1 - 2 * σ) := by ring

private lemma tsum_epstein_dual_le_linear {c r₁ r₂ z : ℝ}
    (hc : 0 < c) (hcr : c ≤ r₁) (hr₂ : 0 < r₂) (hcr2 : r₂ ≤ c) (hz : 0 < z) :
    ∑' p : ℕ × ℕ,
      (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2) ≤
      (1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) *
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + z))) * r₂ ^ (-1 / 2 : ℝ) := by
  have hr₁ : 0 < r₁ := hc.trans_le hcr
  have hsum := summable_epstein_dual_sum hr₁ hr₂ hz
  let f : ℕ × ℕ → ℝ := fun p ↦
    (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)
  let g : ℕ × ℕ → ℝ := fun q ↦ f (q.2, q.1)
  have hswap : Summable g := hsum.comp_injective Prod.swap_injective
  have hprod : ∑' p : ℕ × ℕ, f p = ∑' m : ℕ, ∑' n : ℕ, g (m, n) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
    exact hswap.tsum_prod' (summable_epstein_row hr₂ hr₁ hz)
  have hrow : ∀ m : ℕ, (∑' n : ℕ, g (m, n)) ≤
      ((1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) * r₂ ^ (-1 / 2 : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (-(1 + z)) := fun m ↦ by
    let a : ℝ := Real.sqrt r₂
    let b : ℝ := Real.sqrt c * ((m + 1 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr hr₂
    have ha2 : a ^ 2 = r₂ := Real.sq_sqrt hr₂.le
    have hb2 : b ^ 2 = c * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt hc.le]
    have hab : a ≤ b := (Real.sqrt_le_sqrt hcr2).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg c) (by exact_mod_cast Nat.succ_pos m))
    have hsr : Summable fun n : ℕ ↦ (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-(1 + z / 2)) :=
      (summable_epstein_row hr₂ hc hz m).congr fun n ↦ by
        rw [ha2, hb2, show -1 - z / 2 = -(1 + z / 2) by ring]
    have hle_row : (∑' n : ℕ, g (m, n)) ≤
        ∑' n : ℕ, (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 + b ^ 2) ^ (-(1 + z / 2)) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_epstein_row hr₂ hr₁ hz m) hsr
      dsimp only [g, f]
      rw [ha2, hb2, show -(1 + z / 2) = -1 - z / 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    refine hle_row.trans ((tsum_epstein_1d_le ha hab (by linarith : 1 < 1 + z / 2)).trans_eq ?_)
    have ha_inv : a⁻¹ = r₂ ^ (-1 / 2 : ℝ) := by
      dsimp [a]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr₂.le]; norm_num
    have hb_pow : b ^ (1 - 2 * (1 + z / 2)) =
        c ^ (-(1 + z) / 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + z)) := by
      dsimp [b]
      rw [show 1 - 2 * (1 + z / 2) = -(1 + z) by ring,
        Real.mul_rpow (Real.sqrt_nonneg c) (Nat.cast_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
      congr 2; ring
    rw [ha_inv, hb_pow, show 2 * (1 + z / 2) - 1 = 1 + z by ring]; ring
  have hsumm_m : Summable fun m : ℕ ↦
      ((1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) * r₂ ^ (-1 / 2 : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (-(1 + z)) :=
    (summable_nat_add_one_rpow_neg' (by linarith : 1 < 1 + z)).mul_left _
  change ∑' p : ℕ × ℕ, f p ≤ _
  rw [hprod]
  refine (Summable.tsum_le_tsum hrow hswap.prod hsumm_m).trans_eq ?_
  rw [tsum_mul_left]; ring

/-- Infinite-length energy density limit `E_C / L → ℰ_C` in reflection-formula form, valid for
all anisotropic exponents `z > 0` (including even integers where the limit is `0`). -/
theorem tendsto_casimirEnergyZeroT_div_length_reflection {l z r₁Inf : ℝ} {r₁ : ℝ → ℝ}
    (hl : 0 < l) (hz : 0 < z) (hr₁Inf : 0 < r₁Inf)
    (hr₁ : Filter.Tendsto r₁ Filter.atTop (nhds r₁Inf)) :
    Filter.Tendsto (fun L : ℝ ↦ casimirEnergyZeroT l (r₁ L) (roughParamR2 L) z / L)
      Filter.atTop
      (nhds (-(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
        (riemannZeta (2 + z)).re / (4 * Real.pi ^ (z + 3))) * r₁Inf ^ ((1 + z) / 2))) := by
  let c : ℝ := r₁Inf / 2
  have hc : 0 < c := half_pos hr₁Inf
  let L₀ : ℝ := max 1 (Real.pi / Real.sqrt c)
  have hL_ev : ∀ᶠ L : ℝ in Filter.atTop, L₀ < L ∧ c ≤ r₁ L ∧ r₁ L ≤ 2 * r₁Inf :=
    (Filter.eventually_gt_atTop L₀).and
      ((hr₁.eventually (Ici_mem_nhds (half_lt_self hr₁Inf))).and
        (hr₁.eventually (Iic_mem_nhds (lt_two_mul_self hr₁Inf))))
  have hr2_pos : ∀ L : ℝ, 0 < L → 0 < roughParamR2 L := fun L _ ↦ by
    rw [roughParamR2_def]; positivity
  have hr2_tendsto : Filter.Tendsto roughParamR2 Filter.atTop (nhds 0) := by
    rw [show roughParamR2 = fun L ↦ (Real.pi / L) ^ 2 from funext roughParamR2_def]
    have hdiv : Filter.Tendsto (fun L : ℝ ↦ Real.pi / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hdiv.pow 2
  let epsteinSum : ℝ → ℝ := fun L ↦
    ∑' p : ℕ × ℕ,
      (roughParamR2 L * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^
        (-1 - z / 2)
  have heq : (fun L : ℝ ↦ casimirEnergyZeroT l (r₁ L) (roughParamR2 L) z / L) =ᶠ[Filter.atTop]
      fun L : ℝ ↦
        -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
          (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
              ((r₁ L) ^ ((1 + z) / 2) / Real.pi +
                roughParamR2 L ^ ((1 + z) / 2) / (L * Real.sqrt (r₁ L))) +
            2 * Real.pi ^ (-z - 1) * (r₁ L) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
              (roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L) -
            Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
              (((r₁ L) ^ (z / 2) + roughParamR2 L ^ (z / 2)) / L)) := by
    filter_upwards [hL_ev] with L ⟨hLgt, hr1c, _⟩
    have hLpos : 0 < L := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left (1 : ℝ) _) hLgt)
    have hr1pos : 0 < r₁ L := hc.trans_le hr1c
    have hr2pos : 0 < roughParamR2 L := hr2_pos L hLpos
    rw [casimirEnergyZeroT_eq_reflection hl hr1pos hr2pos hz, casimirEnergyReflection_def]
    have hsqrt_r2 : Real.sqrt (roughParamR2 L) * L = Real.pi := by
      rw [roughParamR2_def, Real.sqrt_sq (div_pos Real.pi_pos hLpos).le,
        div_mul_cancel₀ _ hLpos.ne']
    rw [Real.mul_rpow hr1pos.le hr2pos.le]
    dsimp only [epsteinSum]
    calc
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
          (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
              ((r₁ L) ^ ((1 + z) / 2) / Real.sqrt (roughParamR2 L) +
                roughParamR2 L ^ ((1 + z) / 2) / Real.sqrt (r₁ L)) +
            2 * Real.pi ^ (-z - 1) * ((r₁ L) ^ ((1 + z) / 2) * roughParamR2 L ^ ((1 + z) / 2)) *
                Real.Gamma (1 + z / 2) * epsteinSum L -
            Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
              ((r₁ L) ^ (z / 2) + roughParamR2 L ^ (z / 2))) / L
          = -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
              (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
                  ((r₁ L) ^ ((1 + z) / 2) / (Real.sqrt (roughParamR2 L) * L) +
                    roughParamR2 L ^ ((1 + z) / 2) / (L * Real.sqrt (r₁ L))) +
                2 * Real.pi ^ (-z - 1) * (r₁ L) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
                  (roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L) -
                Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
                  (((r₁ L) ^ (z / 2) + roughParamR2 L ^ (z / 2)) / L)) := by ring
      _ = _ := by rw [hsqrt_r2]
  refine Filter.Tendsto.congr' heq.symm ?_
  have ht1 : Filter.Tendsto (fun L : ℝ ↦ (r₁ L) ^ ((1 + z) / 2) / Real.pi)
      Filter.atTop (nhds (r₁Inf ^ ((1 + z) / 2) / Real.pi)) :=
    (hr₁.rpow_const (Or.inl hr₁Inf.ne')).div_const Real.pi
  have ht2 : Filter.Tendsto
      (fun L : ℝ ↦ roughParamR2 L ^ ((1 + z) / 2) / (L * Real.sqrt (r₁ L)))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun L : ℝ ↦ roughParamR2 L ^ ((1 + z) / 2))
        Filter.atTop (nhds 0) := by
      simpa [Real.zero_rpow (by linarith : (1 + z) / 2 ≠ 0)] using
        hr2_tendsto.rpow_const (Or.inr (by linarith : 0 ≤ (1 + z) / 2))
    have hden : Filter.Tendsto (fun L : ℝ ↦ (L * Real.sqrt (r₁ L))⁻¹) Filter.atTop (nhds 0) := by
      simpa [mul_inv] using
        ((hr₁.sqrt).inv₀ (Real.sqrt_pos.mpr hr₁Inf).ne').mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using hnum.mul hden
  have ht_epstein : Filter.Tendsto
      (fun L : ℝ ↦ roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L) Filter.atTop (nhds 0) := by
    let C₀ : ℝ := (1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) *
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + z))) * Real.pi ^ z
    have hbd_ev : ∀ᶠ L : ℝ in Filter.atTop,
        0 ≤ roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L ∧
          roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L ≤ C₀ * L ^ (-(1 + z)) := by
      filter_upwards [hL_ev] with L ⟨hLgt, hr1c, _⟩
      have hLpos : 0 < L := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left (1 : ℝ) _) hLgt)
      have hLpi : Real.pi / Real.sqrt c < L := lt_of_le_of_lt (le_max_right _ _) hLgt
      have hr2_le_c : roughParamR2 L ≤ c := by
        rw [roughParamR2_def, ← Real.sq_sqrt hc.le]
        have hpi_lt : Real.pi < L * Real.sqrt c :=
          (div_lt_iff₀ (Real.sqrt_pos.mpr hc)).1 hLpi
        exact sq_le_sq' (by linarith [div_pos Real.pi_pos hLpos, Real.sqrt_nonneg c])
          ((div_le_iff₀ hLpos).2 (by linarith))
      have hr1pos : 0 < r₁ L := hc.trans_le hr1c
      have hr2pos : 0 < roughParamR2 L := hr2_pos L hLpos
      refine ⟨div_nonneg (mul_nonneg (Real.rpow_nonneg hr2pos.le _)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)) hLpos.le, ?_⟩
      have hsum_le := tsum_epstein_dual_le_linear hc hr1c hr2pos hr2_le_c hz
      have hpow_prod : roughParamR2 L ^ ((1 + z) / 2) * roughParamR2 L ^ (-1 / 2 : ℝ) =
          (Real.pi / L) ^ z := by
        rw [← Real.rpow_add hr2pos, show (1 + z) / 2 + (-1 / 2 : ℝ) = z / 2 by ring,
          roughParamR2_def, ← Real.rpow_natCast (Real.pi / L) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (div_pos Real.pi_pos hLpos).le]
        congr 1; ring
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hr2pos.le ((1 + z) / 2))) hLpos.le
      calc roughParamR2 L ^ ((1 + z) / 2) * epsteinSum L / L
          ≤ roughParamR2 L ^ ((1 + z) / 2) *
              (((1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) *
                (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + z)))) *
                roughParamR2 L ^ (-1 / 2 : ℝ)) / L := h1
        _ = (1 + (2 : ℝ) ^ (1 + z) / (1 + z)) * c ^ (-(1 + z) / 2) *
              (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + z))) *
              (roughParamR2 L ^ ((1 + z) / 2) * roughParamR2 L ^ (-1 / 2 : ℝ)) / L := by ring
        _ = C₀ * L ^ (-(1 + z)) := by
            have hLpow : (Real.pi / L) ^ z / L = Real.pi ^ z * L ^ (-(1 + z)) := by
              rw [Real.div_rpow Real.pi_pos.le hLpos.le, div_div,
                ← Real.rpow_add_one hLpos.ne' z, show z + 1 = 1 + z by ring,
                div_eq_mul_inv, ← Real.rpow_neg hLpos.le]
            rw [hpow_prod, mul_div_assoc, hLpow]; dsimp [C₀]; ring
    have hupper : Filter.Tendsto (fun L : ℝ ↦ C₀ * L ^ (-(1 + z))) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith : 0 < 1 + z))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbd_ev.mono fun _ h ↦ h.1) (hbd_ev.mono fun _ h ↦ h.2)
  have ht3 : Filter.Tendsto
      (fun L : ℝ ↦ ((r₁ L) ^ (z / 2) + roughParamR2 L ^ (z / 2)) / L) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun L : ℝ ↦ (r₁ L) ^ (z / 2) + roughParamR2 L ^ (z / 2))
        Filter.atTop (nhds (r₁Inf ^ (z / 2) + 0)) :=
      (hr₁.rpow_const (Or.inl hr₁Inf.ne')).add
        (by simpa [Real.zero_rpow (by linarith : z / 2 ≠ 0)] using
          hr2_tendsto.rpow_const (Or.inr (by linarith : 0 ≤ z / 2)))
    simpa using hnum.div_atTop tendsto_id
  have hpi : Real.pi ^ (-z - 1) / (Real.pi * Real.pi) = (Real.pi ^ (z + 3))⁻¹ := by
    rw [div_eq_mul_inv, ← sq Real.pi, ← Real.rpow_natCast Real.pi 2, Nat.cast_ofNat,
      ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos,
      show (-z - 1 : ℝ) + -(2 : ℝ) = -(z + 3) by ring, Real.rpow_neg Real.pi_pos.le]
  have hlim_eq :
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
        (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
            (r₁Inf ^ ((1 + z) / 2) / Real.pi + 0) +
          2 * Real.pi ^ (-z - 1) * r₁Inf ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) * 0 -
          Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re * 0) =
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
        (riemannZeta (2 + z)).re / (4 * Real.pi ^ (z + 3))) * r₁Inf ^ ((1 + z) / 2) := by
    calc -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
          (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
              (r₁Inf ^ ((1 + z) / 2) / Real.pi + 0) +
            2 * Real.pi ^ (-z - 1) * r₁Inf ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) * 0 -
            Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re * 0)
        = -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
            (riemannZeta (2 + z)).re / 4) *
            (Real.pi ^ (-z - 1) / (Real.pi * Real.pi)) * r₁Inf ^ ((1 + z) / 2) := by ring
      _ = _ := by rw [hpi]; ring
  rw [← hlim_eq]
  refine tendsto_const_nhds.mul (((tendsto_const_nhds.mul (ht1.add ht2)).add
    (((tendsto_const_nhds.mul (hr₁.rpow_const (Or.inl hr₁Inf.ne'))).mul
      tendsto_const_nhds).mul ht_epstein)).sub (tendsto_const_nhds.mul ht3))

/-- Infinite-length limit `E_C / L → ℰ_C` of the zero-temperature Casimir energy density for
non-even anisotropic scaling `z > 0` (Eq. 3.6). -/
theorem tendsto_casimirEnergyZeroT_div_length {l z r₁Inf : ℝ} {r₁ : ℝ → ℝ}
    (hl : 0 < l) (hz : 0 < z) (hr₁Inf : 0 < r₁Inf)
    (hr₁ : Filter.Tendsto r₁ Filter.atTop (nhds r₁Inf))
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    Filter.Tendsto (fun L : ℝ ↦ casimirEnergyZeroT l (r₁ L) (roughParamR2 L) z / L)
      Filter.atTop (nhds (casimirEnergyDensity l r₁Inf z)) := by
  have hΓne : Real.Gamma (-z / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ heven m (by linarith)
  have href := Real.Gamma_mul_Gamma_one_sub (-z / 2)
  rw [show 1 - -z / 2 = 1 + z / 2 by ring,
    show Real.pi * (-z / 2) = -(Real.pi * z / 2) by ring, Real.sin_neg, div_neg] at href
  have hsin : Real.sin (Real.pi * z / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, neg_zero, mul_eq_zero] at href
    exact hΓne (href.resolve_right (Real.Gamma_pos_of_pos (by linarith)).ne')
  have href' : -Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2) =
      Real.pi := by
    calc -Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2)
        = -Real.sin (Real.pi * z / 2) * (Real.Gamma (-z / 2) * Real.Gamma (1 + z / 2)) := by ring
      _ = -Real.sin (Real.pi * z / 2) * -(Real.pi / Real.sin (Real.pi * z / 2)) := by rw [href]
      _ = Real.pi := by rw [neg_mul_neg, mul_div_cancel₀ _ hsin]
  have hpi3 : Real.pi ^ (z + 3) = Real.pi ^ (z + 2) * Real.pi := by
    rw [show z + 3 = (z + 2) + 1 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hlim_eq :
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
        (riemannZeta (2 + z)).re / (4 * Real.pi ^ (z + 3))) * r₁Inf ^ ((1 + z) / 2) =
      casimirEnergyDensity l r₁Inf z := by
    rw [casimirEnergyDensity_def, hpi3]
    calc -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
            (riemannZeta (2 + z)).re / (4 * (Real.pi ^ (z + 2) * Real.pi))) *
            r₁Inf ^ ((1 + z) / 2)
        = (l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) *
            (-Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2))) /
            (4 * Real.pi ^ (z + 2) * Real.Gamma (-z / 2) * Real.pi) *
            r₁Inf ^ ((1 + z) / 2) := by
          rw [← mul_div_mul_right _ _ hΓne]; ring
      _ = (l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) * Real.pi) /
            (4 * Real.pi ^ (z + 2) * Real.Gamma (-z / 2) * Real.pi) *
            r₁Inf ^ ((1 + z) / 2) := by rw [href']
      _ = _ := by rw [mul_div_mul_right _ _ Real.pi_ne_zero]
  rw [← hlim_eq]
  exact tendsto_casimirEnergyZeroT_div_length_reflection hl hz hr₁Inf hr₁

/-- For every positive even anisotropic scaling factor `z = 2k`, the infinite-length energy
density limit `E_C / L → 0`. -/
theorem tendsto_casimirEnergyZeroT_div_length_even {l r₁Inf : ℝ} {r₁ : ℝ → ℝ} {k : ℕ}
    (hl : 0 < l) (hr₁Inf : 0 < r₁Inf)
    (hr₁ : Filter.Tendsto r₁ Filter.atTop (nhds r₁Inf)) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun L : ℝ ↦ casimirEnergyZeroT l (r₁ L) (roughParamR2 L) (2 * (k : ℝ)) / L)
      Filter.atTop (nhds 0) := by
  have hev : (fun L : ℝ ↦ casimirEnergyZeroT l (r₁ L) (roughParamR2 L) (2 * (k : ℝ)) / L) =ᶠ[
      Filter.atTop] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hr₁.eventually (Ioi_mem_nhds hr₁Inf)] with
      L hL0 hrL0
    have hr2 : 0 < roughParamR2 L := by rw [roughParamR2_def]; positivity
    rw [casimirEnergyZeroT_even_eq_zero hl hrL0 hr2 hk, zero_div]
  exact tendsto_const_nhds.congr' hev.symm

/-! ## Casimir Force Density `ℱ_C = -∂_a ℰ_C` (Eq. 3.7) -/

/-- Exact Casimir force density `ℱ_C = -∂_a ℰ_C` obtained by differentiating the infinite-length
energy density `casimirEnergyDensity` with respect to the plate separation `a` (Eq. 3.7). -/
theorem hasDerivAt_casimirEnergyDensity {l a m₁ m₂ z : ℝ}
    (_hl : 0 < l) (_hz : 0 < z) (ha : 0 < a)
    (hr₁ : 0 < Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4))
    (_heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    HasDerivAt
      (fun a' : ℝ ↦
        casimirEnergyDensity l
          (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) z)
      (-casimirForceDensityExact l a m₁ m₂ z) a := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-2 / a ^ 3) a := by
    refine ((hasDerivAt_pow 2 a).inv (pow_ne_zero 2 ha.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ one_div _) |>.congr_deriv ?_
    field_simp [ha.ne']; ring
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * m₁ / x ^ 3) (-6 * m₁ / a ^ 4) a := by
    refine (((hasDerivAt_pow 3 a).inv (pow_ne_zero 3 ha.ne')).const_mul
      (2 * m₁)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
      |>.congr_deriv ?_
    field_simp [ha.ne']; ring
  have h4 : HasDerivAt (fun x : ℝ ↦ 3 * m₂ / x ^ 4) (-12 * m₂ / a ^ 5) a := by
    refine (((hasDerivAt_pow 4 a).inv (pow_ne_zero 4 ha.ne')).const_mul
      (3 * m₂)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
      |>.congr_deriv ?_
    field_simp [ha.ne']; ring
  have hr₁_deriv : HasDerivAt
      (fun a' : ℝ ↦ Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4))
      (Real.pi ^ 2 * (-2 * (1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5))) a :=
    ((h2.sub h3).add h4).const_mul (Real.pi ^ 2) |>.congr_deriv (by ring)
  have hrpow : HasDerivAt
      (fun a' : ℝ ↦
        (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) ^ ((1 + z) / 2))
      ((Real.pi ^ 2 * (-2 * (1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5))) * ((1 + z) / 2) *
        (Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)) ^ ((1 + z) / 2 - 1)) a :=
    hr₁_deriv.rpow_const (p := (1 + z) / 2) (Or.inl hr₁.ne')
  let C : ℝ := l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi ^ (z + 2) * Real.Gamma (-z / 2))
  have hfun : (fun a' : ℝ ↦
      casimirEnergyDensity l
        (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) z) =
      fun a' : ℝ ↦ C *
        (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) ^ ((1 + z) / 2) := by
    ext a'; exact casimirEnergyDensity_def l _ z
  rw [hfun]
  refine (hrpow.const_mul C).congr_deriv ?_
  rw [casimirForceDensityExact_def]
  have hpi2 : Real.pi ^ (z + 2) = Real.pi ^ z * Real.pi ^ 2 := by
    rw [Real.rpow_add Real.pi_pos, ← Real.rpow_natCast Real.pi 2, Nat.cast_ofNat]
  dsimp [C]
  rw [hpi2, show (1 + z) / 2 - 1 = (z - 1) / 2 by ring]
  field_simp [Real.pi_ne_zero]

/-! ## Second-Order Perturbative Force Expansion and Remainder Bound (Eq. 3.8) -/

/-- Exact polynomial identity showing how the quadratic Taylor expansion of
`(1 - 2u + 3v)^((z-1)/2)` multiplied by `1 - 3u + 6v` produces the second-order perturbative
force density polynomial `1 - (z + 2)u + (3(z + 3)/2)v + ((z - 1)(z + 3)/2)u²` up to cubic and
`uv`, `v²` terms. -/
theorem forceDensity_pert_poly_eq (z u v : ℝ) :
    (1 + ((z - 1) / 2) * (-2 * u + 3 * v) +
        (((z - 1) / 2) * ((z - 1) / 2 - 1) / 2) * (-2 * u + 3 * v) ^ 2) *
      (1 - 3 * u + 6 * v) =
      1 - (z + 2) * u + (3 * (z + 3) / 2) * v + ((z - 1) * (z + 3) / 2) * u ^ 2 +
        ((-3 * (z - 1) * (z - 3) / 2) * u ^ 3 +
          (15 * (z - 1) * (z - 3) / 2) * (u ^ 2 * v) -
          (99 * (z - 1) * (z - 3) / 8) * (u * v ^ 2) +
          (27 * (z - 1) * (z - 3) / 4) * v ^ 3 -
          (3 * (z - 1) * (z + 4) / 2) * (u * v) +
          (9 * (z - 1) * (z + 5) / 8) * v ^ 2) := by
  ring

private lemma rpow_one_add_taylor2_bound (α : ℝ) :
    ∃ M ≥ 0, ∀ w : ℝ, |w| ≤ 1 / 2 →
      |(1 + w) ^ α - (1 + α * w + (α * (α - 1) / 2) * w ^ 2)| ≤ M * |w| ^ 3 := by
  let M : ℝ := |α * (α - 1) * (α - 2)| * max ((1 / 2 : ℝ) ^ (α - 3)) ((3 / 2 : ℝ) ^ (α - 3))
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (le_trans (by positivity) (le_max_left _ _))
  refine ⟨M, hM, fun w hw ↦ ?_⟩
  let g₀ : ℝ → ℝ := fun t ↦ (1 + t) ^ α - (1 + α * t + (α * (α - 1) / 2) * t ^ 2)
  let g₁ : ℝ → ℝ := fun t ↦ α * ((1 + t) ^ (α - 1) - (1 + (α - 1) * t))
  let g₂ : ℝ → ℝ := fun t ↦ α * (α - 1) * ((1 + t) ^ (α - 2) - 1)
  let g₃ : ℝ → ℝ := fun t ↦ α * (α - 1) * (α - 2) * (1 + t) ^ (α - 3)
  have hd2 : ∀ t : ℝ, |t| ≤ 1 / 2 → HasDerivAt g₂ (g₃ t) t := fun t ht ↦ by
    have hpos : 1 + t ≠ 0 := by linarith [(abs_le.mp ht).1]
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have hp : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (α - 2))
        (1 * (α - 2) * (1 + t) ^ (α - 2 - 1)) t :=
      hbase.rpow_const (p := α - 2) (Or.inl hpos)
    refine ((hp.sub_const 1).const_mul (α * (α - 1))).congr_deriv ?_
    dsimp [g₃]; rw [show α - 2 - 1 = α - 3 by ring]; ring
  have hd1 : ∀ t : ℝ, |t| ≤ 1 / 2 → HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have hpos : 1 + t ≠ 0 := by linarith [(abs_le.mp ht).1]
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have hp : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (α - 1))
        (1 * (α - 1) * (1 + t) ^ (α - 1 - 1)) t :=
      hbase.rpow_const (p := α - 1) (Or.inl hpos)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (α - 1) * x) (α - 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (α - 1)).const_add 1
    refine ((hp.sub hlin).const_mul α).congr_deriv ?_
    dsimp [g₂]; rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hd0 : ∀ t : ℝ, |t| ≤ 1 / 2 → HasDerivAt g₀ (g₁ t) t := fun t ht ↦ by
    have hpos : 1 + t ≠ 0 := by linarith [(abs_le.mp ht).1]
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have hp : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ α) (1 * α * (1 + t) ^ (α - 1)) t :=
      hbase.rpow_const (p := α) (Or.inl hpos)
    have hquad : HasDerivAt (fun x : ℝ ↦ 1 + α * x + (α * (α - 1) / 2) * x ^ 2)
        (α + α * (α - 1) * t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + α * x) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).const_add 1
      exact (h1.add ((hasDerivAt_pow 2 t).const_mul (α * (α - 1) / 2))).congr_deriv (by ring)
    refine (hp.sub hquad).congr_deriv ?_
    dsimp [g₁]; ring
  have hg2_bd : ∀ t : ℝ, |t| ≤ 1 / 2 → |g₂ t| ≤ M * |t| := fun t ht ↦ by
    have h0s : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hts : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hbd3 : ∀ x : ℝ, x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ‖g₃ x‖ ≤ M :=
        fun x (hx : -1 / 2 ≤ x ∧ x ≤ 1 / 2) ↦ by
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have hrp : (1 + x) ^ (α - 3) ≤ max ((1 / 2 : ℝ) ^ (α - 3)) ((3 / 2 : ℝ) ^ (α - 3)) := by
        rcases le_total 0 (α - 3) with ha3 | ha3
        · exact (Real.rpow_le_rpow hpos.le (by linarith [hx.2]) ha3).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.1]) ha3).trans
            (le_max_left _ _)
      rw [Real.norm_eq_abs]; dsimp [g₃]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      exact mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
    have hmvt := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (hx : -1 / 2 ≤ x ∧ x ≤ 1 / 2) ↦
        (hd2 x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).hasDerivWithinAt)
      hbd3 h0s hts
    have hg20 : g₂ 0 = 0 := by dsimp [g₂]; simp
    simpa [hg20, Real.norm_eq_abs] using hmvt
  have h0sw : (0 : ℝ) ∈ Set.Icc (-|w|) |w| := ⟨by linarith [abs_nonneg w], abs_nonneg w⟩
  have hwsw : w ∈ Set.Icc (-|w|) |w| := ⟨neg_abs_le w, le_abs_self w⟩
  have hg1_bd : ∀ t ∈ Set.Icc (-|w|) |w|, ‖g₁ t‖ ≤ M * |w| ^ 2 :=
      fun t (ht : -|w| ≤ t ∧ t ≤ |w|) ↦ by
    have ht_le : |t| ≤ |w| := abs_le.mpr ht
    have hbd2 : ∀ x ∈ Set.Icc (-|w|) |w|, ‖g₂ x‖ ≤ M * |w| :=
        fun x (hx : -|w| ≤ x ∧ x ≤ |w|) ↦ by
      have hx_le : |x| ≤ |w| := abs_le.mpr hx
      rw [Real.norm_eq_abs]
      exact (hg2_bd x (hx_le.trans hw)).trans (mul_le_mul_of_nonneg_left hx_le hM)
    have hmvt := (convex_Icc (-|w|) |w|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (hx : -|w| ≤ x ∧ x ≤ |w|) ↦
        (hd1 x ((abs_le.mpr hx).trans hw)).hasDerivWithinAt)
      hbd2 h0sw ht
    have hg10 : g₁ 0 = 0 := by dsimp [g₁]; simp
    rw [hg10, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left ht_le
      (mul_nonneg hM (abs_nonneg w))).trans_eq (by ring))
  have hmvt0 := (convex_Icc (-|w|) |w|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : -|w| ≤ x ∧ x ≤ |w|) ↦ (hd0 x ((abs_le.mpr hx).trans hw)).hasDerivWithinAt)
    hg1_bd h0sw hwsw
  have hg00 : g₀ 0 = 0 := by dsimp [g₀]; simp
  rw [hg00, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt0
  exact hmvt0.trans_eq (by ring)

private lemma forceDensity_poly_rem_bound (z u v : ℝ) (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1) :
    |(1 + ((z - 1) / 2) * (-2 * u + 3 * v) +
        (((z - 1) / 2) * ((z - 1) / 2 - 1) / 2) * (-2 * u + 3 * v) ^ 2) *
      (1 - 3 * u + 6 * v) -
      (1 - (z + 2) * u + (3 * (z + 3) / 2) * v + ((z - 1) * (z + 3) / 2) * u ^ 2)| ≤
    (|-3 * (z - 1) * (z - 3) / 2| + |15 * (z - 1) * (z - 3) / 2| +
      |99 * (z - 1) * (z - 3) / 8| + |27 * (z - 1) * (z - 3) / 4| +
      |3 * (z - 1) * (z + 4) / 2| + |9 * (z - 1) * (z + 5) / 8|) *
      (|u| ^ 3 + |u| * |v| + |v| ^ 2) := by
  rw [forceDensity_pert_poly_eq, add_sub_cancel_left]
  set S : ℝ := |u| ^ 3 + |u| * |v| + |v| ^ 2
  have huv_nn : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
  have hu3 : |u ^ 3| ≤ S := by rw [abs_pow]; dsimp [S]; linarith [sq_nonneg |v|]
  have hu2v : |u ^ 2 * v| ≤ S := by
    rw [abs_mul, abs_pow]
    have h1 : |u| ^ 2 * |v| ≤ |u| * |v| :=
      (mul_le_mul_of_nonneg_right hu1 huv_nn).trans_eq' (by ring) |>.trans_eq (one_mul _)
    dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3, sq_nonneg |v|]
  have huv2 : |u * v ^ 2| ≤ S := by
    rw [abs_mul, abs_pow]
    have h1 : |u| * |v| ^ 2 ≤ |u| * |v| :=
      (mul_le_mul_of_nonneg_left hv1 huv_nn).trans_eq' (by ring) |>.trans_eq (mul_one _)
    dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3, sq_nonneg |v|]
  have hv3 : |v ^ 3| ≤ S := by
    rw [abs_pow]
    have h1 : |v| ^ 3 ≤ |v| ^ 2 :=
      (mul_le_mul_of_nonneg_left hv1 (sq_nonneg |v|)).trans_eq' (by ring) |>.trans_eq (mul_one _)
    dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3]
  have huv : |u * v| ≤ S := by
    rw [abs_mul]; dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3, sq_nonneg |v|]
  have hv2 : |v ^ 2| ≤ S := by
    rw [abs_pow]; dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3]
  have htri : |(-3 * (z - 1) * (z - 3) / 2) * u ^ 3 +
        (15 * (z - 1) * (z - 3) / 2) * (u ^ 2 * v) -
        (99 * (z - 1) * (z - 3) / 8) * (u * v ^ 2) +
        (27 * (z - 1) * (z - 3) / 4) * v ^ 3 -
        (3 * (z - 1) * (z + 4) / 2) * (u * v) +
        (9 * (z - 1) * (z + 5) / 8) * v ^ 2| ≤
      |-3 * (z - 1) * (z - 3) / 2| * |u ^ 3| + |15 * (z - 1) * (z - 3) / 2| * |u ^ 2 * v| +
        |99 * (z - 1) * (z - 3) / 8| * |u * v ^ 2| + |27 * (z - 1) * (z - 3) / 4| * |v ^ 3| +
        |3 * (z - 1) * (z + 4) / 2| * |u * v| + |9 * (z - 1) * (z + 5) / 8| * |v ^ 2| := by
    simp only [← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine htri.trans ?_
  calc |-3 * (z - 1) * (z - 3) / 2| * |u ^ 3| + |15 * (z - 1) * (z - 3) / 2| * |u ^ 2 * v| +
        |99 * (z - 1) * (z - 3) / 8| * |u * v ^ 2| + |27 * (z - 1) * (z - 3) / 4| * |v ^ 3| +
        |3 * (z - 1) * (z + 4) / 2| * |u * v| + |9 * (z - 1) * (z + 5) / 8| * |v ^ 2|
      ≤ |-3 * (z - 1) * (z - 3) / 2| * S + |15 * (z - 1) * (z - 3) / 2| * S +
          |99 * (z - 1) * (z - 3) / 8| * S + |27 * (z - 1) * (z - 3) / 4| * S +
          |3 * (z - 1) * (z + 4) / 2| * S + |9 * (z - 1) * (z + 5) / 8| * S := by gcongr
    _ = _ := by ring

/-- Quantitative second-order Taylor remainder bound for the infinite-length Casimir force density
`casimirForceDensityExact - casimirForceDensityPert` when `|m₁| / a ≤ 1 / 10` and
`|m₂| / a² ≤ 1 / 10` (Eq. 3.8). -/
theorem casimirForceDensityExact_sub_pert_bound {l z : ℝ} (hl : 0 < l) (hz : 0 < z)
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    ∃ C > 0, ∀ a > 0, ∀ m₁ m₂ : ℝ,
      |m₁| / a ≤ 1 / 10 → |m₂| / a ^ 2 ≤ 1 / 10 →
      |casimirForceDensityExact l a m₁ m₂ z - casimirForceDensityPert l a m₁ m₂ z| ≤
        (C / a ^ (z + 2)) *
          ((|m₁| / a) ^ 3 + (|m₁| / a) * (|m₂| / a ^ 2) + (|m₂| / a ^ 2) ^ 2) := by
  obtain ⟨M, hM, hTaylor⟩ := rpow_one_add_taylor2_bound ((z - 1) / 2)
  let P : ℝ := |(1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi * Real.Gamma (-z / 2))|
  have hΓne : Real.Gamma (-z / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ heven m (by linarith)
  have hG1 : 0 < Real.Gamma (1 + z / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hzeta : 0 < (riemannZeta (2 + z)).re := by
    simpa using riemannZeta_ofReal_pos (by linarith : 1 < 2 + z)
  have hP : 0 < P := abs_pos.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hl _).ne')
      (mul_ne_zero hG1.ne' hzeta.ne'))
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hΓne))
  let R : ℝ := |-3 * (z - 1) * (z - 3) / 2| + |15 * (z - 1) * (z - 3) / 2| +
    |99 * (z - 1) * (z - 3) / 8| + |27 * (z - 1) * (z - 3) / 4| +
    |3 * (z - 1) * (z + 4) / 2| + |9 * (z - 1) * (z + 5) / 8|
  let C₀ : ℝ := 324 * M + R
  let C : ℝ := P * (C₀ + 1)
  have hC : 0 < C := by
    have hC0 : 0 ≤ C₀ := by positivity
    dsimp [C]; positivity
  refine ⟨C, hC, fun a ha m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  let u : ℝ := m₁ / a
  let v : ℝ := m₂ / a ^ 2
  have hu : |u| ≤ 1 / 10 := by dsimp [u]; rwa [abs_div, abs_of_pos ha]
  have hv : |v| ≤ 1 / 10 := by dsimp [v]; rwa [abs_div, abs_of_pos (sq_pos_of_pos ha)]
  have hw_le : |-2 * u + 3 * v| ≤ 1 / 2 := by
    calc |-2 * u + 3 * v| ≤ |-2 * u| + |3 * v| := abs_add_le _ _
      _ = 2 * |u| + 3 * |v| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 1 / 2 := by linarith
  have hpos_uv : 0 ≤ 1 + (-2 * u + 3 * v) := by linarith [(abs_le.mp hw_le).1]
  have hexact : casimirForceDensityExact l a m₁ m₂ z =
      ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi * Real.Gamma (-z / 2))) *
      (1 / a ^ (z + 2)) * ((1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) * (1 - 3 * u + 6 * v)) := by
    rw [casimirForceDensityExact_def]
    have hinner1 : 1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4 =
        (1 + (-2 * u + 3 * v)) / a ^ 2 := by dsimp [u, v]; field_simp [ha.ne']; ring
    have hinner2 : 1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5 =
        (1 - 3 * u + 6 * v) / a ^ 3 := by dsimp [u, v]; field_simp [ha.ne']
    have hpow_base : (Real.pi ^ 2 * ((1 + (-2 * u + 3 * v)) / a ^ 2)) ^ ((z - 1) / 2) =
        Real.pi ^ (z - 1) * a ^ (-(z - 1)) * (1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) := by
      rw [Real.mul_rpow (sq_nonneg Real.pi) (div_nonneg hpos_uv (sq_nonneg a)),
        Real.div_rpow hpos_uv (sq_nonneg a), ← Real.rpow_natCast Real.pi 2,
        ← Real.rpow_natCast a 2, Nat.cast_ofNat, ← Real.rpow_mul Real.pi_pos.le,
        ← Real.rpow_mul ha.le, show (2 : ℝ) * ((z - 1) / 2) = z - 1 by ring,
        div_eq_mul_inv, ← Real.rpow_neg ha.le]
      ring
    have hpi_rat : Real.pi ^ (z - 1) / Real.pi ^ z = Real.pi⁻¹ := by
      rw [← Real.rpow_sub Real.pi_pos, show z - 1 - z = -1 by ring, Real.rpow_neg_one]
    have ha_rat : a ^ (-(z - 1)) / a ^ 3 = (a ^ (z + 2))⁻¹ := by
      rw [← Real.rpow_natCast a 3, Nat.cast_ofNat, ← Real.rpow_sub ha,
        show -(z - 1) - 3 = -(z + 2) by ring, Real.rpow_neg ha.le]
    rw [hinner1, hinner2, hpow_base]
    calc (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi ^ z * Real.Gamma (-z / 2)) *
          (Real.pi ^ (z - 1) * a ^ (-(z - 1)) * (1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) *
            ((1 - 3 * u + 6 * v) / a ^ 3))
        = (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
            (4 * Real.Gamma (-z / 2)) * (Real.pi ^ (z - 1) / Real.pi ^ z) *
            (a ^ (-(z - 1)) / a ^ 3) *
            ((1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) * (1 - 3 * u + 6 * v)) := by ring
      _ = _ := by rw [hpi_rat, ha_rat]; ring
  have hpert : casimirForceDensityPert l a m₁ m₂ z =
      ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi * Real.Gamma (-z / 2))) *
      (1 / a ^ (z + 2)) *
      (1 - (z + 2) * u + (3 * (z + 3) / 2) * v + ((z - 1) * (z + 3) / 2) * u ^ 2) := by
    rw [casimirForceDensityPert_def]
    have ha3 : a ^ (z + 3) = a ^ (z + 2) * a := by
      rw [show z + 3 = (z + 2) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
    have ha4 : a ^ (z + 4) = a ^ (z + 2) * a ^ 2 := by
      rw [show z + 4 = (z + 2) + 2 by ring, Real.rpow_add ha, ← Real.rpow_natCast a 2,
        Nat.cast_ofNat]
    rw [ha3, ha4]; dsimp [u, v]; field_simp [ha.ne']
  rw [hexact, hpert, ← mul_sub]
  set S : ℝ := |u| ^ 3 + |u| * |v| + |v| ^ 2
  have hS : 0 ≤ S := by positivity
  have hu1 : |u| ≤ 1 := hu.trans (by norm_num)
  have hv1 : |v| ≤ 1 := hv.trans (by norm_num)
  have h136 : |1 - 3 * u + 6 * v| ≤ 2 := by
    have := abs_le.mp hu; have := abs_le.mp hv; rw [abs_le]; constructor <;> linarith
  have hw_cube : |-2 * u + 3 * v| ^ 3 ≤ 162 * S := by
    have h1 : |-2 * u + 3 * v| ≤ 3 * (|u| + |v|) := by
      calc |-2 * u + 3 * v| ≤ |-2 * u| + |3 * v| := abs_add_le _ _
        _ = 2 * |u| + 3 * |v| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ 3 * (|u| + |v|) := by linarith [abs_nonneg u]
    have huv_nn : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
    have hu2v : |u| ^ 2 * |v| ≤ |u| * |v| :=
      (mul_le_mul_of_nonneg_right hu1 huv_nn).trans_eq' (by ring) |>.trans_eq (one_mul _)
    have huv2 : |u| * |v| ^ 2 ≤ |u| * |v| :=
      (mul_le_mul_of_nonneg_left hv1 huv_nn).trans_eq' (by ring) |>.trans_eq (mul_one _)
    have hv3 : |v| ^ 3 ≤ |v| ^ 2 :=
      (mul_le_mul_of_nonneg_left hv1 (sq_nonneg |v|)).trans_eq' (by ring) |>.trans_eq (mul_one _)
    have h2 : (|u| + |v|) ^ 3 ≤ 6 * S := by
      calc (|u| + |v|) ^ 3 = |u| ^ 3 + 3 * (|u| ^ 2 * |v|) + 3 * (|u| * |v| ^ 2) + |v| ^ 3 := by
            ring
        _ ≤ |u| ^ 3 + 3 * (|u| * |v|) + 3 * (|u| * |v|) + |v| ^ 2 := by linarith
        _ ≤ 6 * S := by dsimp [S]; linarith [pow_nonneg (abs_nonneg u) 3, sq_nonneg |v|]
    calc |-2 * u + 3 * v| ^ 3 ≤ (3 * (|u| + |v|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ = 27 * (|u| + |v|) ^ 3 := by ring
      _ ≤ 27 * (6 * S) := by linarith
      _ = 162 * S := by ring
  let p₂ : ℝ := 1 + ((z - 1) / 2) * (-2 * u + 3 * v) +
    (((z - 1) / 2) * ((z - 1) / 2 - 1) / 2) * (-2 * u + 3 * v) ^ 2
  let p₃ : ℝ := 1 - (z + 2) * u + (3 * (z + 3) / 2) * v + ((z - 1) * (z + 3) / 2) * u ^ 2
  have hrem_poly : |p₂ * (1 - 3 * u + 6 * v) - p₃| ≤ R * S :=
    forceDensity_poly_rem_bound z u v hu1 hv1
  have hdiff : |(1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) * (1 - 3 * u + 6 * v) - p₃| ≤ C₀ * S := by
    have hsplit : (1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) * (1 - 3 * u + 6 * v) - p₃ =
        ((1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) - p₂) * (1 - 3 * u + 6 * v) +
          (p₂ * (1 - 3 * u + 6 * v) - p₃) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht : |(1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) - p₂| * |1 - 3 * u + 6 * v| ≤
        (M * (162 * S)) * 2 :=
      mul_le_mul ((hTaylor _ hw_le).trans (mul_le_mul_of_nonneg_left hw_cube hM))
        h136 (abs_nonneg _) (mul_nonneg hM (by linarith))
    dsimp [C₀]; linarith
  have ha_pos : 0 < 1 / a ^ (z + 2) := div_pos one_pos (Real.rpow_pos_of_pos ha _)
  rw [abs_mul, abs_mul, abs_of_pos ha_pos]
  calc P * (1 / a ^ (z + 2)) *
        |(1 + (-2 * u + 3 * v)) ^ ((z - 1) / 2) * (1 - 3 * u + 6 * v) - p₃|
      ≤ P * (1 / a ^ (z + 2)) * (C₀ * S) := by gcongr
    _ = ((P * C₀) / a ^ (z + 2)) * S := by ring
    _ ≤ (C / a ^ (z + 2)) * S := by
        have hPC : P * C₀ ≤ C := by dsimp [C]; exact mul_le_mul_of_nonneg_left (by linarith) hP.le
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hPC (Real.rpow_pos_of_pos ha (z + 2)).le) hS
    _ = (C / a ^ (z + 2)) *
          ((|m₁| / a) ^ 3 + |m₁| / a * (|m₂| / a ^ 2) + (|m₂| / a ^ 2) ^ 2) := by
        dsimp [S, u, v]
        rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos (sq_pos_of_pos ha)]

/-! ## Flat Membrane Specializations and Odd-`z` Sign Alternation (Eq. 3.9) -/

/-- Exact ratio `Γ(3/2) / Γ(-1/2) = -1/4` used for the flat `z = 1` Casimir force density. -/
theorem gamma_three_halves_div_neg_one_half :
    Real.Gamma (3 / 2) / Real.Gamma (-1 / 2) = -1 / 4 := by
  have h1 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (1 / 2) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2) := by
    rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGneg : Real.Gamma (-1 / 2) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; exact hG h2
  rw [h1, h2, show (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * Real.Gamma (-1 / 2)) / Real.Gamma (-1 / 2) =
      (-1 / 4 : ℝ) * (Real.Gamma (-1 / 2) / Real.Gamma (-1 / 2)) by ring, div_self hGneg, mul_one]

/-- Exact ratio `Γ(5/2) / Γ(-3/2) = 9/16` used for the flat `z = 3` Casimir force density. -/
theorem gamma_five_halves_div_neg_three_halves :
    Real.Gamma (5 / 2) / Real.Gamma (-3 / 2) = 9 / 16 := by
  have h5 : Real.Gamma (5 / 2) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h1 : Real.Gamma (1 / 2) = (-1 / 2 : ℝ) * ((-3 / 2 : ℝ) * Real.Gamma (-3 / 2)) := by
    rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (-1 / 2 : ℝ) = -3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGneg : Real.Gamma (-3 / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at h1; exact hG h1
  rw [h5, h1, show (3 / 2 : ℝ) * ((1 / 2 : ℝ) * ((-1 / 2 : ℝ) * ((-3 / 2 : ℝ) *
      Real.Gamma (-3 / 2)))) / Real.Gamma (-3 / 2) =
      (9 / 16 : ℝ) * (Real.Gamma (-3 / 2) / Real.Gamma (-3 / 2)) by ring, div_self hGneg, mul_one]

/-- Flat-membrane perturbative Casimir force density at `z = 1` (Eq. 3.9):
`ℱ_C = -ζ_R(3) / (8π a³)`. -/
theorem casimirForceDensityPert_flat_one {l a : ℝ} (_hl : 0 < l) (_ha : 0 < a) :
    casimirForceDensityPert l a 0 0 1 = -(riemannZeta 3).re / (8 * Real.pi * a ^ 3) := by
  rw [casimirForceDensityPert_def]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
  rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero,
    show (2 + (1 : ℝ) : ℂ) = (3 : ℂ) by norm_num,
    show (1 + (1 : ℝ) / 2) = 3 / 2 by norm_num,
    show -(1 : ℝ) / 2 = -1 / 2 by norm_num]
  calc (1 + 1) * 1 * (Real.Gamma (3 / 2) * (riemannZeta 3).re) /
        (4 * Real.pi * Real.Gamma (-1 / 2)) * (1 / a ^ 3)
      = 2 * (Real.Gamma (3 / 2) / Real.Gamma (-1 / 2)) * (riemannZeta 3).re /
          (4 * Real.pi * a ^ 3) := by ring
    _ = -(riemannZeta 3).re / (8 * Real.pi * a ^ 3) := by
        rw [gamma_three_halves_div_neg_one_half]; ring

/-- Strict negativity (attractiveness) of the flat-membrane Casimir force density at `z = 1`. -/
theorem casimirForceDensityPert_flat_one_neg {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    casimirForceDensityPert l a 0 0 1 < 0 := by
  rw [casimirForceDensityPert_flat_one hl ha]
  have hz3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_ofReal_pos (x := 3) (by norm_num)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz3) (by positivity)

/-- Flat-membrane exact Casimir force density at `z = 1` (Eq. 3.9):
`ℱ_C = -ζ_R(3) / (8π a³)`. -/
theorem casimirForceDensityExact_flat_one {l a : ℝ} (_hl : 0 < l) (_ha : 0 < a) :
    casimirForceDensityExact l a 0 0 1 = -(riemannZeta 3).re / (8 * Real.pi * a ^ 3) := by
  rw [casimirForceDensityExact_def]
  simp only [mul_zero, zero_div, sub_zero, add_zero]
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (0 : ℝ) / 2 = 0 by norm_num,
    Real.rpow_zero, Real.rpow_zero, Real.rpow_one,
    show (2 + (1 : ℝ) : ℂ) = (3 : ℂ) by norm_num,
    show (1 + (1 : ℝ) / 2) = 3 / 2 by norm_num,
    show -(1 : ℝ) / 2 = -1 / 2 by norm_num]
  calc (1 + 1) * 1 * (Real.Gamma (3 / 2) * (riemannZeta 3).re) /
        (4 * Real.pi * Real.Gamma (-1 / 2)) * (1 * (1 / a ^ 3))
      = 2 * (Real.Gamma (3 / 2) / Real.Gamma (-1 / 2)) * (riemannZeta 3).re /
          (4 * Real.pi * a ^ 3) := by ring
    _ = -(riemannZeta 3).re / (8 * Real.pi * a ^ 3) := by
        rw [gamma_three_halves_div_neg_one_half]; ring

/-- Flat-membrane perturbative Casimir force density at `z = 3` (Eq. 3.9):
`ℱ_C = 9 l² ζ_R(5) / (16π a⁵)`. -/
theorem casimirForceDensityPert_flat_three {l a : ℝ} (_hl : 0 < l) (_ha : 0 < a) :
    casimirForceDensityPert l a 0 0 3 =
      9 * l ^ 2 * (riemannZeta 5).re / (16 * Real.pi * a ^ 5) := by
  rw [casimirForceDensityPert_def]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
  rw [show (3 : ℝ) + 2 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (2 + (3 : ℝ) : ℂ) = (5 : ℂ) by norm_num,
    show (1 + (3 : ℝ) / 2) = 5 / 2 by norm_num,
    show -(3 : ℝ) / 2 = -3 / 2 by norm_num]
  calc (1 + 3) * l ^ 2 * (Real.Gamma (5 / 2) * (riemannZeta 5).re) /
        (4 * Real.pi * Real.Gamma (-3 / 2)) * (1 / a ^ 5)
      = 4 * l ^ 2 * (Real.Gamma (5 / 2) / Real.Gamma (-3 / 2)) * (riemannZeta 5).re /
          (4 * Real.pi * a ^ 5) := by ring
    _ = 9 * l ^ 2 * (riemannZeta 5).re / (16 * Real.pi * a ^ 5) := by
        rw [gamma_five_halves_div_neg_three_halves]; ring

/-- Strict positivity (repulsiveness) of the flat-membrane Casimir force density at `z = 3`. -/
theorem casimirForceDensityPert_flat_three_pos {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    0 < casimirForceDensityPert l a 0 0 3 := by
  rw [casimirForceDensityPert_flat_three hl ha]
  have hz5 : 0 < (riemannZeta 5).re := by
    simpa using riemannZeta_ofReal_pos (x := 5) (by norm_num)
  positivity

/-- Flat-membrane exact Casimir force density at `z = 3` (Eq. 3.9):
`ℱ_C = 9 l² ζ_R(5) / (16π a⁵)`. -/
theorem casimirForceDensityExact_flat_three {l a : ℝ} (_hl : 0 < l) (ha : 0 < a) :
    casimirForceDensityExact l a 0 0 3 =
      9 * l ^ 2 * (riemannZeta 5).re / (16 * Real.pi * a ^ 5) := by
  rw [casimirForceDensityExact_def]
  simp only [mul_zero, zero_div, sub_zero, add_zero]
  have hpi3 : Real.pi ^ (3 : ℝ) = Real.pi ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hpi3,
    show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one,
    show (2 + (3 : ℝ) : ℂ) = (5 : ℂ) by norm_num,
    show (1 + (3 : ℝ) / 2) = 5 / 2 by norm_num,
    show -(3 : ℝ) / 2 = -3 / 2 by norm_num]
  calc (1 + 3) * l ^ 2 * (Real.Gamma (5 / 2) * (riemannZeta 5).re) /
        (4 * Real.pi ^ 3 * Real.Gamma (-3 / 2)) * (Real.pi ^ 2 * (1 / a ^ 2) * (1 / a ^ 3))
      = 4 * l ^ 2 * (Real.Gamma (5 / 2) / Real.Gamma (-3 / 2)) * (riemannZeta 5).re /
          (4 * Real.pi * a ^ 5) := by
        field_simp [Real.pi_ne_zero, ha.ne']; ring
    _ = 9 * l ^ 2 * (riemannZeta 5).re / (16 * Real.pi * a ^ 5) := by
        rw [gamma_five_halves_div_neg_three_halves]; ring

private lemma sign_gamma_neg_odd_half (k : ℕ) :
    0 < (-1 : ℝ) ^ (k + 1) / Real.Gamma (-((2 * k + 1 : ℕ) : ℝ) / 2) := by
  let z : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have href := Real.Gamma_mul_Gamma_one_sub (-z / 2)
  have h1z : 1 - -z / 2 = (k : ℝ) + 3 / 2 := by dsimp [z]; push_cast; ring
  have hsin : Real.sin (Real.pi * (-z / 2)) = (-1 : ℝ) ^ (k + 1) := by
    have harg : Real.pi * (-z / 2) = -((k : ℝ) * Real.pi + Real.pi / 2) := by
      dsimp [z]; push_cast; ring
    rw [harg, Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, pow_succ]; ring
  rw [h1z, hsin] at href
  have hGp : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hmul : Real.Gamma (-z / 2) * (-1 : ℝ) ^ (k + 1) =
      Real.pi / Real.Gamma ((k : ℝ) + 3 / 2) := by
    calc Real.Gamma (-z / 2) * (-1 : ℝ) ^ (k + 1)
        = (Real.Gamma (-z / 2) * Real.Gamma ((k : ℝ) + 3 / 2)) * (-1 : ℝ) ^ (k + 1) /
            Real.Gamma ((k : ℝ) + 3 / 2) := by
          rw [mul_right_comm, mul_div_cancel_right₀ _ hGp.ne']
      _ = (Real.pi / (-1 : ℝ) ^ (k + 1)) * (-1 : ℝ) ^ (k + 1) /
            Real.Gamma ((k : ℝ) + 3 / 2) := by rw [href]
      _ = Real.pi / Real.Gamma ((k : ℝ) + 3 / 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero (k + 1) (by norm_num))]
  have hinv : (-1 : ℝ) ^ (k + 1) / Real.Gamma (-z / 2) =
      Real.Gamma ((k : ℝ) + 3 / 2) / Real.pi := by
    calc (-1 : ℝ) ^ (k + 1) / Real.Gamma (-z / 2)
        = ((-1 : ℝ) ^ (k + 1)) ^ 2 / (Real.Gamma (-z / 2) * (-1 : ℝ) ^ (k + 1)) := by
          rw [sq, mul_div_mul_right _ _ (pow_ne_zero (k + 1) (by norm_num))]
      _ = 1 / (Real.pi / Real.Gamma ((k : ℝ) + 3 / 2)) := by rw [hpow, hmul]
      _ = _ := by rw [one_div_div]
  rw [hinv]; exact div_pos hGp Real.pi_pos

/-- Sign alternation of the flat-membrane Casimir force density for odd anisotropic scaling
factors `z = 2k + 1`: `(-1)^(k+1) ℱ_C(z = 2k+1) > 0`, so `z = 1, 5, 9, ...` are attractive (`< 0`)
while `z = 3, 7, 11, ...` are repulsive (`> 0`). -/
theorem casimirForceDensityPert_flat_odd_sign {k : ℕ} {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    0 < (-1 : ℝ) ^ (k + 1) * casimirForceDensityPert l a 0 0 ((2 * k + 1 : ℕ) : ℝ) := by
  let z : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hzeta : 0 < (riemannZeta (2 + z)).re := by
    simpa using riemannZeta_ofReal_pos (by linarith : 1 < 2 + z)
  have hG1 : 0 < Real.Gamma (1 + z / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsgn := sign_gamma_neg_odd_half k
  rw [casimirForceDensityPert_def]
  have heq : (-1 : ℝ) ^ (k + 1) *
      ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi * Real.Gamma (-z / 2)) *
        (1 / a ^ (z + 2) - (z + 2) / a ^ (z + 3) * 0 +
          (3 * (z + 3) / (2 * a ^ (z + 4))) * 0 +
          ((z - 1) * (z + 3) / (2 * a ^ (z + 4))) * 0 ^ 2)) =
      ((-1 : ℝ) ^ (k + 1) / Real.Gamma (-z / 2)) *
        ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi * a ^ (z + 2))) := by ring
  rw [heq]
  exact mul_pos hsgn (div_pos
    (mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hl _)) (mul_pos hG1 hzeta))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.rpow_pos_of_pos ha _)))

private lemma forceDensity_reflection_prefactor_eq {l z : ℝ} (hz : 0 < z)
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi * Real.Gamma (-z / 2)) =
      -(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
        (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2) := by
  have hΓne : Real.Gamma (-z / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ heven m (by linarith)
  have href := Real.Gamma_mul_Gamma_one_sub (-z / 2)
  rw [show 1 - -z / 2 = 1 + z / 2 by ring,
    show Real.pi * (-z / 2) = -(Real.pi * z / 2) by ring, Real.sin_neg, div_neg] at href
  have hsin : Real.sin (Real.pi * z / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, neg_zero, mul_eq_zero] at href
    exact hΓne (href.resolve_right (Real.Gamma_pos_of_pos (by linarith)).ne')
  have href' : -Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2) =
      Real.pi := by
    calc -Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2)
        = -Real.sin (Real.pi * z / 2) * (Real.Gamma (-z / 2) * Real.Gamma (1 + z / 2)) := by ring
      _ = -Real.sin (Real.pi * z / 2) * -(Real.pi / Real.sin (Real.pi * z / 2)) := by rw [href]
      _ = Real.pi := by rw [neg_mul_neg, mul_div_cancel₀ _ hsin]
  calc (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi * Real.Gamma (-z / 2))
      = (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) *
          Real.pi / (4 * Real.pi ^ 2 * Real.Gamma (-z / 2)) := by
        field_simp [Real.pi_ne_zero, hΓne]
    _ = (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) *
          (-Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) * Real.Gamma (-z / 2)) /
          (4 * Real.pi ^ 2 * Real.Gamma (-z / 2)) := by rw [href']
    _ = (-(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
          (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2)) *
          (Real.Gamma (-z / 2) / Real.Gamma (-z / 2)) := by ring
    _ = _ := by rw [div_self hΓne, mul_one]

/-- Euler-reflection form of the perturbative Casimir force density away from even integers `z`. -/
theorem casimirForceDensityPert_eq_reflection {l a m₁ m₂ z : ℝ} (hz : 0 < z)
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    casimirForceDensityPert l a m₁ m₂ z =
      casimirForceDensityPertReflection l a m₁ m₂ z := by
  rw [casimirForceDensityPert_def, casimirForceDensityPertReflection_def,
    forceDensity_reflection_prefactor_eq hz heven]

/-- Euler-reflection form of the periodic cosine Casimir force density away from even integers
`z`. -/
theorem casimirForceDensityCos_eq_reflection {l a ε z : ℝ} (hz : 0 < z)
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    casimirForceDensityCos l a ε z = casimirForceDensityCosReflection l a ε z := by
  rw [casimirForceDensityCos_def, casimirForceDensityCosReflection_def,
    forceDensity_reflection_prefactor_eq hz heven]

/-- Exact vanishing of the pole-free reflection perturbative Casimir force density at every even
integer `z = 2k`. -/
theorem casimirForceDensityPertReflection_even_eq_zero (l a m₁ m₂ : ℝ) (k : ℕ) :
    casimirForceDensityPertReflection l a m₁ m₂ (2 * (k : ℝ)) = 0 := by
  rw [casimirForceDensityPertReflection_def]
  have hsin : Real.sin (Real.pi * (2 * (k : ℝ)) / 2) = 0 := by
    rw [show Real.pi * (2 * (k : ℝ)) / 2 = (k : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi k
  rw [hsin]; ring

/-- Exact vanishing of the pole-free reflection periodic cosine Casimir force density at every even
integer `z = 2k`. -/
theorem casimirForceDensityCosReflection_even_eq_zero (l a ε : ℝ) (k : ℕ) :
    casimirForceDensityCosReflection l a ε (2 * (k : ℝ)) = 0 := by
  rw [casimirForceDensityCosReflection_def]
  have hsin : Real.sin (Real.pi * (2 * (k : ℝ)) / 2) = 0 := by
    rw [show Real.pi * (2 * (k : ℝ)) / 2 = (k : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi k
  rw [hsin]; ring

private lemma continuousAt_forceDensity_reflection_prefactor {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ContinuousAt (fun z' : ℝ ↦
      -(1 + z') * l ^ (z' - 1) * Real.sin (Real.pi * z' / 2) * Real.Gamma (1 + z' / 2) ^ 2 *
        (riemannZeta (2 + z')).re / (4 * Real.pi ^ 2)) (2 * (k : ℝ)) := by
  let z₀ : ℝ := 2 * (k : ℝ)
  have hpow : ContinuousAt (fun z' : ℝ ↦ l ^ (z' - 1)) z₀ :=
    (Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl hl.ne').continuousAt
  have hG : ContinuousAt (fun z' : ℝ ↦ Real.Gamma (1 + z' / 2)) z₀ :=
    (Real.differentiableAt_Gamma fun m hm ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp [z₀] at hm; linarith).continuousAt.comp
      (f := fun z' : ℝ ↦ 1 + z' / 2) (continuousAt_const.add (continuousAt_id.div_const 2))
  have hz2 : ContinuousAt (fun z' : ℝ ↦ (riemannZeta (2 + z')).re) z₀ := by
    have hne : (2 : ℂ) + (z₀ : ℂ) ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.ofReal_re, Complex.one_re, z₀] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact Complex.continuous_re.continuousAt.comp
      (f := fun z' : ℝ ↦ riemannZeta ((2 : ℂ) + (z' : ℂ)))
      ((differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun z' : ℝ ↦ (2 : ℂ) + (z' : ℂ))
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt))
  exact ((((((by fun_prop : ContinuousAt (fun z' : ℝ ↦ -(1 + z')) z₀).mul hpow).mul
    (by fun_prop)).mul (hG.pow 2)).mul hz2).div_const _)

private lemma continuousAt_rpow_inv_of_pos {a : ℝ} (ha : 0 < a) (c z₀ : ℝ) :
    ContinuousAt (fun z' : ℝ ↦ a ^ (z' + c)) z₀ :=
  (Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl ha.ne').continuousAt

private lemma eventually_punctured_pos_ne_even {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ z' : ℝ in nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ,
      0 < z' ∧ ∀ m : ℕ, z' ≠ 2 * (m : ℝ) := by
  let z₀ : ℝ := 2 * (k : ℝ)
  have hIoo : Set.Ioo (z₀ - 1) (z₀ + 1) ∈ nhdsWithin z₀ {z₀}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hIoo, self_mem_nhdsWithin] with z' hz' hne
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by dsimp [z₀] at hz'; linarith [hz'.1], fun m hm ↦ hne ?_⟩
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    dsimp [z₀] at hz'; linarith [hz'.1]
  · exact hm
  · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    dsimp [z₀] at hz'; linarith [hz'.2]

/-- Continuity limit `casimirForceDensityPertReflection → 0` as `z' → 2k`. -/
theorem tendsto_casimirForceDensityPertReflection_even {l a m₁ m₂ : ℝ} (hl : 0 < l) (ha : 0 < a)
    (k : ℕ) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirForceDensityPertReflection l a m₁ m₂ z')
      (nhds (2 * (k : ℝ))) (nhds 0) := by
  rw [← casimirForceDensityPertReflection_even_eq_zero l a m₁ m₂ k]
  refine ContinuousAt.tendsto ?_
  rw [show casimirForceDensityPertReflection l a m₁ m₂ = fun z' : ℝ ↦
      (-(1 + z') * l ^ (z' - 1) * Real.sin (Real.pi * z' / 2) * Real.Gamma (1 + z' / 2) ^ 2 *
          (riemannZeta (2 + z')).re / (4 * Real.pi ^ 2)) *
        (1 / a ^ (z' + 2) - (z' + 2) / a ^ (z' + 3) * m₁ +
          (3 * (z' + 3) / (2 * a ^ (z' + 4))) * m₂ +
          ((z' - 1) * (z' + 3) / (2 * a ^ (z' + 4))) * m₁ ^ 2)
    from funext (casimirForceDensityPertReflection_def l a m₁ m₂)]
  refine (continuousAt_forceDensity_reflection_prefactor hl k).mul ?_
  have h2 := continuousAt_rpow_inv_of_pos ha 2 (2 * (k : ℝ))
  have h3 := continuousAt_rpow_inv_of_pos ha 3 (2 * (k : ℝ))
  have h4 := continuousAt_rpow_inv_of_pos ha 4 (2 * (k : ℝ))
  have ha2 : a ^ (2 * (k : ℝ) + 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have ha3 : a ^ (2 * (k : ℝ) + 3) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have ha4 : a ^ (2 * (k : ℝ) + 4) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hn1 : ContinuousAt (fun z' : ℝ ↦ z' + 2) (2 * (k : ℝ)) := by fun_prop
  have hn2 : ContinuousAt (fun z' : ℝ ↦ 3 * (z' + 3)) (2 * (k : ℝ)) := by fun_prop
  have hn3 : ContinuousAt (fun z' : ℝ ↦ (z' - 1) * (z' + 3)) (2 * (k : ℝ)) := by fun_prop
  refine ((((continuousAt_const.div h2 ha2).sub
    ((hn1.div h3 ha3).mul continuousAt_const)).add
    ((hn2.div (continuousAt_const.mul h4) (mul_ne_zero two_ne_zero ha4)).mul
      continuousAt_const)).add
    ((hn3.div (continuousAt_const.mul h4) (mul_ne_zero two_ne_zero ha4)).mul
      continuousAt_const))

/-- Continuity limit `casimirForceDensityCosReflection → 0` as `z' → 2k`. -/
theorem tendsto_casimirForceDensityCosReflection_even {l a ε : ℝ} (hl : 0 < l) (ha : 0 < a)
    (k : ℕ) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirForceDensityCosReflection l a ε z')
      (nhds (2 * (k : ℝ))) (nhds 0) := by
  rw [← casimirForceDensityCosReflection_even_eq_zero l a ε k]
  refine ContinuousAt.tendsto ?_
  rw [show casimirForceDensityCosReflection l a ε = fun z' : ℝ ↦
      (-(1 + z') * l ^ (z' - 1) * Real.sin (Real.pi * z' / 2) * Real.Gamma (1 + z' / 2) ^ 2 *
          (riemannZeta (2 + z')).re / (4 * Real.pi ^ 2)) *
        (1 / a ^ (z' + 2) + (3 * (z' + 3) / 4) * (ε ^ 2 / a ^ (z' + 4)))
    from funext (casimirForceDensityCosReflection_def l a ε)]
  refine (continuousAt_forceDensity_reflection_prefactor hl k).mul ?_
  have h2 := continuousAt_rpow_inv_of_pos ha 2 (2 * (k : ℝ))
  have h4 := continuousAt_rpow_inv_of_pos ha 4 (2 * (k : ℝ))
  have ha2 : a ^ (2 * (k : ℝ) + 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have ha4 : a ^ (2 * (k : ℝ) + 4) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  exact (continuousAt_const.div h2 ha2).add
    ((by fun_prop : ContinuousAt (fun z' : ℝ ↦ 3 * (z' + 3) / 4) _).mul
      (continuousAt_const.div h4 ha4))

/-- Punctured vanishing limit `casimirForceDensityPert → 0` as `z' → 2k` (`z' ≠ 2k`) for
positive even integers `z = 2k` (`1 ≤ k`). -/
theorem tendsto_casimirForceDensityPert_even {l a m₁ m₂ : ℝ} {k : ℕ}
    (hl : 0 < l) (ha : 0 < a) (hk : 1 ≤ k) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirForceDensityPert l a m₁ m₂ z')
      (nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ) (nhds 0) := by
  have hev : (fun z' : ℝ ↦ casimirForceDensityPert l a m₁ m₂ z') =ᶠ[
      nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ]
      fun z' : ℝ ↦ casimirForceDensityPertReflection l a m₁ m₂ z' := by
    filter_upwards [eventually_punctured_pos_ne_even hk] with z' ⟨hz', hne⟩
    exact casimirForceDensityPert_eq_reflection hz' hne
  exact ((tendsto_casimirForceDensityPertReflection_even hl ha k).mono_left
    nhdsWithin_le_nhds).congr' hev.symm

/-- Punctured vanishing limit `casimirForceDensityCos → 0` as `z' → 2k` (`z' ≠ 2k`) for
positive even integers `z = 2k` (`1 ≤ k`). -/
theorem tendsto_casimirForceDensityCos_even {l a ε : ℝ} {k : ℕ}
    (hl : 0 < l) (ha : 0 < a) (hk : 1 ≤ k) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirForceDensityCos l a ε z')
      (nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ) (nhds 0) := by
  have hev : (fun z' : ℝ ↦ casimirForceDensityCos l a ε z') =ᶠ[
      nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ]
      fun z' : ℝ ↦ casimirForceDensityCosReflection l a ε z' := by
    filter_upwards [eventually_punctured_pos_ne_even hk] with z' ⟨hz', hne⟩
    exact casimirForceDensityCos_eq_reflection hz' hne
  exact ((tendsto_casimirForceDensityCosReflection_even hl ha k).mono_left
    nhdsWithin_le_nhds).congr' hev.symm

/-! ## Periodic Cosine Roughness Profile (Eqs. 3.10–3.11) -/

/-- Infinite-length vanishing of the mean rescaled roughness `∫₀¹ h̃(u) du → 0` for the periodic
cosine border `h(x) = ε cos(α x + θ)` with `α ≠ 0`. -/
theorem tendsto_integral_periodicRoughness {ε α θ : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto
      (fun L : ℝ ↦ ∫ u in (0 : ℝ)..1, rescaledRoughness L (periodicRoughness ε α θ) u)
      Filter.atTop (nhds 0) := by
  have heq : (fun L : ℝ ↦ ∫ u in (0 : ℝ)..1, rescaledRoughness L (periodicRoughness ε α θ) u) =ᶠ[
      Filter.atTop]
      fun L : ℝ ↦ ε * (Real.sin (α * L + θ) - Real.sin θ) / (α * L) := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with L hL
    have hfun : (fun u : ℝ ↦ rescaledRoughness L (periodicRoughness ε α θ) u) =
        fun u : ℝ ↦ ε * Real.cos ((α * L) * u + θ) := by
      ext u; rw [rescaledRoughness_apply, periodicRoughness_apply]; ring_nf
    rw [hfun, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := Real.cos) (α * L) θ
    have hc : α * L ≠ 0 := mul_ne_zero hα hL
    have h1 : ∫ x in (α * L) * 0 + θ..(α * L) * 1 + θ, Real.cos x =
        Real.sin (α * L + θ) - Real.sin θ := by rw [mul_zero, zero_add, mul_one, integral_cos]
    rw [show ∫ u in (0 : ℝ)..1, Real.cos ((α * L) * u + θ) =
        (Real.sin (α * L + θ) - Real.sin θ) / (α * L) by
      rw [← h1, ← hsub, mul_div_cancel_left₀ _ hc], mul_div_assoc']
  refine Filter.Tendsto.congr' heq.symm ?_
  have hbd : ∀ᶠ L : ℝ in Filter.atTop,
      ‖ε * (Real.sin (α * L + θ) - Real.sin θ) / (α * L)‖ ≤ (2 * |ε| / |α|) * L⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hL]
    have hsin : |Real.sin (α * L + θ) - Real.sin θ| ≤ 2 :=
      (abs_sub_le (Real.sin (α * L + θ)) 0 (Real.sin θ)).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        linarith [Real.abs_sin_le_one (α * L + θ), Real.abs_sin_le_one θ])
    calc |ε| * |Real.sin (α * L + θ) - Real.sin θ| / (|α| * L)
        ≤ (|ε| * 2) / (|α| * L) := by gcongr
      _ = (2 * |ε| / |α|) * L⁻¹ := by ring
  have hlim : Filter.Tendsto (fun L : ℝ ↦ (2 * |ε| / |α|) * L⁻¹) Filter.atTop (nhds 0) := by
    rw [← mul_zero (2 * |ε| / |α|)]
    exact tendsto_const_nhds.mul tendsto_inv_atTop_zero
  exact squeeze_zero_norm' hbd hlim

/-- Infinite-length limit of the mean squared roughness `∫₀¹ h̃(u)² du → ε² / 2` for the periodic
cosine border `h(x) = ε cos(α x + θ)` with `α ≠ 0`. -/
theorem tendsto_integral_periodicRoughness_sq {ε α θ : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto
      (fun L : ℝ ↦ ∫ u in (0 : ℝ)..1, (rescaledRoughness L (periodicRoughness ε α θ) u) ^ 2)
      Filter.atTop (nhds (ε ^ 2 / 2)) := by
  let rem : ℝ → ℝ := fun L ↦
    ε ^ 2 * (Real.cos (α * L + θ) * Real.sin (α * L + θ) - Real.cos θ * Real.sin θ) /
      (2 * α * L)
  have heq :
      (fun L : ℝ ↦ ∫ u in (0 : ℝ)..1, (rescaledRoughness L (periodicRoughness ε α θ) u) ^ 2) =ᶠ[
        Filter.atTop]
      fun L : ℝ ↦ ε ^ 2 / 2 + rem L := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with L hL
    have hfun : (fun u : ℝ ↦ (rescaledRoughness L (periodicRoughness ε α θ) u) ^ 2) =
        fun u : ℝ ↦ ε ^ 2 * Real.cos ((α * L) * u + θ) ^ 2 := by
      ext u; rw [rescaledRoughness_apply, periodicRoughness_apply, mul_pow]; ring_nf
    rw [hfun, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ Real.cos x ^ 2) (α * L) θ
    have hc : α * L ≠ 0 := mul_ne_zero hα hL
    have h1 : ∫ x in (α * L) * 0 + θ..(α * L) * 1 + θ, Real.cos x ^ 2 =
        (Real.cos (α * L + θ) * Real.sin (α * L + θ) - Real.cos θ * Real.sin θ +
          (α * L + θ) - θ) / 2 := by rw [mul_zero, zero_add, mul_one, integral_cos_sq]
    have hint : ∫ u in (0 : ℝ)..1, Real.cos ((α * L) * u + θ) ^ 2 =
        1 / 2 + (Real.cos (α * L + θ) * Real.sin (α * L + θ) - Real.cos θ * Real.sin θ) /
          (2 * α * L) := by
      rw [← mul_div_cancel_left₀ (∫ u in (0 : ℝ)..1, Real.cos ((α * L) * u + θ) ^ 2) hc,
        hsub, h1]
      field_simp [hc]; ring
    rw [hint]; dsimp [rem]; ring
  refine Filter.Tendsto.congr' heq.symm ?_
  have hrem_bd : ∀ᶠ L : ℝ in Filter.atTop, ‖rem L‖ ≤ (ε ^ 2 / |α|) * L⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    change |rem L| ≤ (ε ^ 2 / |α|) * L⁻¹
    dsimp [rem]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hL, abs_sq, show |(2 : ℝ)| = 2 by norm_num]
    have hcs : |Real.cos (α * L + θ) * Real.sin (α * L + θ) - Real.cos θ * Real.sin θ| ≤ 2 := by
      have h1 : |Real.cos (α * L + θ) * Real.sin (α * L + θ)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      have h2 : |Real.cos θ * Real.sin θ| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      exact (abs_sub_le (Real.cos (α * L + θ) * Real.sin (α * L + θ)) 0
        (Real.cos θ * Real.sin θ)).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith)
    calc ε ^ 2 * |Real.cos (α * L + θ) * Real.sin (α * L + θ) - Real.cos θ * Real.sin θ| /
          (2 * |α| * L)
        ≤ (ε ^ 2 * 2) / (2 * |α| * L) := by gcongr
      _ = (ε ^ 2 / |α|) * L⁻¹ := by ring
  have hlim : Filter.Tendsto (fun L : ℝ ↦ (ε ^ 2 / |α|) * L⁻¹) Filter.atTop (nhds 0) := by
    rw [← mul_zero (ε ^ 2 / |α|)]
    exact tendsto_const_nhds.mul tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.add (squeeze_zero_norm' hrem_bd hlim)

/-- Identification of the second-order perturbative force density at limiting moments `m₁ = 0` and
`m₂ = ε² / 2` with the periodic cosine force density `casimirForceDensityCos` (Eq. 3.11). -/
theorem casimirForceDensityPert_periodic_eq (l a ε z : ℝ) :
    casimirForceDensityPert l a 0 (ε ^ 2 / 2) z = casimirForceDensityCos l a ε z := by
  rw [casimirForceDensityPert_def, casimirForceDensityCos_def]; ring

/-- Enhancement of the Casimir force density magnitude by periodic cosine roughness `ε ≠ 0`
compared to the flat membrane (`ε = 0`) for every odd scaling factor `z = 2k + 1` (Eq. 3.11). -/
theorem abs_casimirForceDensityCos_gt_flat {k : ℕ} {l a ε : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hε : ε ≠ 0) :
    |casimirForceDensityCos l a 0 ((2 * k + 1 : ℕ) : ℝ)| <
      |casimirForceDensityCos l a ε ((2 * k + 1 : ℕ) : ℝ)| := by
  let z : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let C : ℝ := (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi * Real.Gamma (-z / 2))
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hzeta : 0 < (riemannZeta (2 + z)).re := by
    simpa using riemannZeta_ofReal_pos (by linarith : 1 < 2 + z)
  have hG1 : 0 < Real.Gamma (1 + z / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsgn : 0 < (-1 : ℝ) ^ (k + 1) / Real.Gamma (-z / 2) := sign_gamma_neg_odd_half k
  have hGneg_ne : Real.Gamma (-z / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at hsgn; exact lt_irrefl 0 hsgn
  have hCne : C ≠ 0 := by
    dsimp [C]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hl _).ne')
      (mul_ne_zero hG1.ne' hzeta.ne')) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        hGneg_ne)
  have h0 : 0 < 1 / a ^ (z + 2) := div_pos one_pos (Real.rpow_pos_of_pos ha _)
  have hlt : 1 / a ^ (z + 2) < 1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)) := by
    have heps : 0 < (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)) :=
      mul_pos (by linarith) (div_pos (sq_pos_iff.mpr hε) (Real.rpow_pos_of_pos ha _))
    linarith
  rw [casimirForceDensityCos_def, casimirForceDensityCos_def]
  have h0eq : (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
      (4 * Real.pi * Real.Gamma (-z / 2)) *
      (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (0 ^ 2 / a ^ (z + 4))) =
      C * (1 / a ^ (z + 2)) := by dsimp [C]; ring
  have heq : (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
      (4 * Real.pi * Real.Gamma (-z / 2)) *
      (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4))) =
      C * (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4))) := rfl
  rw [h0eq, heq, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (h0.trans hlt)]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hCne)

/-- Sign alternation of the periodic cosine Casimir force density for odd anisotropic scaling
factors `z = 2k + 1`: `(-1)^(k+1) ℱ_C^{cos}(z = 2k+1) > 0` for any amplitude `ε`. -/
theorem casimirForceDensityCos_odd_sign {k : ℕ} {l a : ℝ} (ε : ℝ) (hl : 0 < l) (ha : 0 < a) :
    0 < (-1 : ℝ) ^ (k + 1) * casimirForceDensityCos l a ε ((2 * k + 1 : ℕ) : ℝ) := by
  let z : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hzeta : 0 < (riemannZeta (2 + z)).re := by
    simpa using riemannZeta_ofReal_pos (by linarith : 1 < 2 + z)
  have hG1 : 0 < Real.Gamma (1 + z / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsgn := sign_gamma_neg_odd_half k
  rw [casimirForceDensityCos_def]
  have heq : (-1 : ℝ) ^ (k + 1) *
      ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi * Real.Gamma (-z / 2)) *
        (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)))) =
      ((-1 : ℝ) ^ (k + 1) / Real.Gamma (-z / 2)) *
        ((1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
          (4 * Real.pi) * (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)))) := by
    ring
  rw [heq]
  have hfac : 0 < 1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)) :=
    add_pos_of_pos_of_nonneg (div_pos one_pos (Real.rpow_pos_of_pos ha _)) (by positivity)
  exact mul_pos hsgn (mul_pos (div_pos
    (mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hl _)) (mul_pos hG1 hzeta))
    (mul_pos (by norm_num) Real.pi_pos)) hfac)

/-- Punctured vanishing limit `casimirForceDensityExact → 0` as `z' → 2k` (`z' ≠ 2k`) for
positive even integers `z = 2k` (`1 ≤ k`). -/
theorem tendsto_casimirForceDensityExact_even {l a m₁ m₂ : ℝ} {k : ℕ}
    (hl : 0 < l) (_ha : 0 < a)
    (hr₁ : 0 < Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)) (hk : 1 ≤ k) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirForceDensityExact l a m₁ m₂ z')
      (nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ) (nhds 0) := by
  let c₁ := Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)
  let c₂ := 1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5
  let g : ℝ → ℝ := fun z' ↦ (-(1 + z') * l ^ (z' - 1) * Real.sin (Real.pi * z' / 2) *
    Real.Gamma (1 + z' / 2) ^ 2 * (riemannZeta (2 + z')).re / (4 * Real.pi ^ 2)) *
    (Real.pi ^ (1 - z') * (c₁ ^ ((z' - 1) / 2) * c₂))
  have hev : (fun z' ↦ casimirForceDensityExact l a m₁ m₂ z') =ᶠ[
      nhdsWithin (2 * (k : ℝ)) {2 * (k : ℝ)}ᶜ] g := by
    filter_upwards [eventually_punctured_pos_ne_even hk] with z' ⟨hz', hne⟩
    have hp : Real.pi ^ z' = Real.pi * Real.pi ^ (z' - 1) := by
      conv_lhs => rw [show z' = 1 + (z' - 1) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one]
    have hi : Real.pi ^ (1 - z') = (Real.pi ^ (z' - 1))⁻¹ := by
      rw [← Real.rpow_neg Real.pi_pos.le, neg_sub]
    dsimp [g, c₁, c₂]
    rw [casimirForceDensityExact_def, hp, hi, ← forceDensity_reflection_prefactor_eq hz' hne]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hg0 : g (2 * (k : ℝ)) = 0 := by
    simp [g, show Real.pi * (2 * (k : ℝ)) / 2 = (k : ℝ) * Real.pi by ring]
  have hcont : ContinuousAt g (2 * (k : ℝ)) :=
    (continuousAt_forceDensity_reflection_prefactor hl k).mul
      ((continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl Real.pi_pos.ne').continuousAt.mul
        ((continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hr₁.ne').continuousAt.mul
          continuousAt_const))
  exact ((show Filter.Tendsto g (nhds (2 * (k : ℝ))) (nhds 0) from
    by rw [← hg0]; exact hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Infinite-length limit of the transverse effective parameter `r₁(L)` for the periodic
cosine border `h(x) = ε cos(α x + θ)` with `α ≠ 0`. -/
theorem tendsto_roughParamR1_periodicRoughness {a ε α θ : ℝ} (ha : a ≠ 0) (hα : α ≠ 0) :
    Filter.Tendsto (fun L : ℝ ↦ roughParamR1 a L (periodicRoughness ε α θ))
      Filter.atTop (nhds (Real.pi ^ 2 * (1 / a ^ 2 + (3 / 2) * ε ^ 2 / a ^ 4))) := by
  let h := periodicRoughness ε α θ
  have hc : ∀ L : ℝ, Continuous (fun u ↦ rescaledRoughness L h u) := fun L ↦ by
    simp only [h, rescaledRoughness_apply, periodicRoughness_apply]; fun_prop
  rw [show (fun L : ℝ ↦ roughParamR1 a L h) = fun L : ℝ ↦ Real.pi ^ 2 * (1 / a ^ 2 -
      (1 / a ^ 2) * ((2 / a) * (∫ u in (0 : ℝ)..1, rescaledRoughness L h u) -
        (3 / a ^ 2) * (∫ u in (0 : ℝ)..1, (rescaledRoughness L h u) ^ 2))) from funext fun L ↦ by
      rw [roughParamR1_def, show (fun u ↦ pertPotential a L h u) = fun u ↦ (1 / a ^ 2) *
        ((2 / a) * rescaledRoughness L h u - (3 / a ^ 2) * (rescaledRoughness L h u) ^ 2) from
        funext fun u ↦ by rw [pertPotential_def]; ring, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (((hc L).const_mul (2 / a)).intervalIntegrable 0 1)
          ((((hc L).fun_pow 2).const_mul (3 / a ^ 2)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul],
    show Real.pi ^ 2 * (1 / a ^ 2 + (3 / 2) * ε ^ 2 / a ^ 4) = Real.pi ^ 2 *
      (1 / a ^ 2 - (1 / a ^ 2) * ((2 / a) * (0 : ℝ) - (3 / a ^ 2) * (ε ^ 2 / 2))) by
      field_simp [ha]; ring]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul (tendsto_integral_periodicRoughness hα)).sub
      (tendsto_const_nhds.mul (tendsto_integral_periodicRoughness_sq hα)))))

/-- End-to-end infinite-length energy density limit `E_C(L) / L → ℰ_C` for the periodic cosine
border `h(x) = ε cos(α x + θ)` with `α ≠ 0` and non-even `z > 0`. -/
theorem tendsto_casimirEnergyZeroT_div_length_periodicRoughness {l a ε α θ z : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hα : α ≠ 0) (hz : 0 < z) (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    Filter.Tendsto (fun L : ℝ ↦ casimirEnergyZeroT l (roughParamR1 a L (periodicRoughness ε α θ))
        (roughParamR2 L) z / L) Filter.atTop
      (nhds (casimirEnergyDensity l (Real.pi ^ 2 * (1 / a ^ 2 + (3 / 2) * ε ^ 2 / a ^ 4)) z)) :=
  tendsto_casimirEnergyZeroT_div_length hl hz (by positivity)
    (tendsto_roughParamR1_periodicRoughness ha.ne' hα) heven

/-- End-to-end infinite-length convergence of the second-order perturbative Casimir force
density evaluated at the finite-`L` roughness moments of `h(x) = ε cos(α x + θ)` (`α ≠ 0`)
to `casimirForceDensityCos l a ε z` (Eqs. 3.8–3.11). -/
theorem tendsto_casimirForceDensityPert_periodicRoughness {l a ε α θ z : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto (fun L : ℝ ↦ casimirForceDensityPert l a
        (∫ u in (0 : ℝ)..1, rescaledRoughness L (periodicRoughness ε α θ) u)
        (∫ u in (0 : ℝ)..1, (rescaledRoughness L (periodicRoughness ε α θ) u) ^ 2) z)
      Filter.atTop (nhds (casimirForceDensityCos l a ε z)) := by
  rw [← casimirForceDensityPert_periodic_eq l a ε z]; simp only [casimirForceDensityPert_def]
  have hm₁ := tendsto_integral_periodicRoughness (ε := ε) (θ := θ) hα
  exact tendsto_const_nhds.mul (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hm₁)).add
    (tendsto_const_nhds.mul (tendsto_integral_periodicRoughness_sq hα))).add
    (tendsto_const_nhds.mul (hm₁.pow 2)))

end Papers.arxiv_2312_01997
