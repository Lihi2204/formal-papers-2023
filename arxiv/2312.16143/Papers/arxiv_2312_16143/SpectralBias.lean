module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.ImplicitBiasOps
public import Papers.arxiv_2312_16143.ImplicitBias

import Mathlib.Data.Nat.Choose.Basic

/-!
# Spectral Bias Decomposition (`theo:SGD_bias`)

This module formalizes the spectral decomposition of the implicit-bias drift (`theo:SGD_bias`)
from Pierfrancesco Beneventano, *"On the Trajectories of SGD Without Replacement"*
(`arXiv:2312.16143v1`):

- `spectralWeightSum`: exact spectral coupling entry `(1/2) η² ∑_{h=0}^{k-2} (-η μ₁)^h
  ∑_{l=h+2}^k C(k, l) (-η μ₂)^{l-h-2}`, diagonal collapse `spectralWeightSum_diag`, closed
  polynomial/rational identities (`spectralWeightSum_poly_identity`,
  `spectralWeightSum_offdiag_eq`, `spectralWeightSum_diag_eq`, `spectralWeightSum_zero_both`,
  `spectralWeightSum_factor_identity`), and the uniform `O(1)` stability bound
  `abs_spectralWeightSum_le_of_lt_two` for `η μ₁, η μ₂ ∈ (0, 2)`,
- `biasMainSum_inner_eigenvectorBasis`, `theo_SGD_bias`, and `theo_SGD_bias_stationary`:
  finite-dimensional eigenbasis decomposition in `hHbar.eigenvectorBasis`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator)

/-! ### Spectral coupling weights (`theo:SGD_bias`) -/

section SpectralWeights

/-- Exact spectral weight `(1/2) η² ∑_{h=0}^{k-2} (-η μ₁)^h ∑_{l=h+2}^k C(k,l) (-η μ₂)^{l-h-2}`
coupling eigendirections `(μ₁, μ₂)` of the full-batch Hessian `∇²L` in `theo:SGD_bias`. -/
def spectralWeightSum (k : ℕ) (η μ₁ μ₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * η ^ 2 *
    ∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
      ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)

/-- Defining formula for `spectralWeightSum`. -/
theorem spectralWeightSum_def (k : ℕ) (η μ₁ μ₂ : ℝ) :
    spectralWeightSum k η μ₁ μ₂ =
      (1 / 2 : ℝ) * η ^ 2 *
        ∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2) := rfl

private theorem double_sum_swap (k : ℕ) (x y : ℝ) :
    (∑ h ∈ Finset.range (k - 1), x ^ h *
      ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * y ^ (l - h - 2)) =
    ∑ l ∈ Finset.Icc 2 k, (Nat.choose k l : ℝ) *
      ∑ h ∈ Finset.range (l - 1), x ^ h * y ^ (l - 2 - h) := by
  simp_rw [Finset.mul_sum, Finset.sum_sigma']
  exact Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
    (fun p hp => by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr ?_⟩
      all_goals dsimp only; omega)
    (fun p₁ _ p₂ _ h => by
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      simp [h.1, h.2])
    (fun q hq => by
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, rfl⟩
      all_goals dsimp only; omega)
    (fun p _ => by
      dsimp only
      rw [Nat.sub_right_comm p.2 p.1 2]
      ring)

/-- Reordered index sum representation of `spectralWeightSum`. -/
theorem spectralWeightSum_eq_swap (k : ℕ) (η μ₁ μ₂ : ℝ) :
    spectralWeightSum k η μ₁ μ₂ =
      (1 / 2 : ℝ) * η ^ 2 *
        ∑ l ∈ Finset.Icc 2 k, (Nat.choose k l : ℝ) *
          ∑ h ∈ Finset.range (l - 1), (-η * μ₁) ^ h * (-η * μ₂) ^ (l - 2 - h) := by
  rw [spectralWeightSum_def, double_sum_swap]

/-- At zero eigenvalues (`μ₁ = μ₂ = 0`), `spectralWeightSum` collapses to `(1/2) η² C(k, 2)`. -/
theorem spectralWeightSum_zero_both (k : ℕ) (η : ℝ) :
    spectralWeightSum k η 0 0 = (1 / 2 : ℝ) * η ^ 2 * (Nat.choose k 2 : ℝ) := by
  rw [spectralWeightSum_def]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hc0 : Nat.choose k 2 = 0 := Nat.choose_eq_zero_of_lt hk2
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hc0]
  · have hsum : (∑ h ∈ Finset.range (k - 1), (-η * 0) ^ h *
        ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * 0) ^ (l - h - 2)) =
        (Nat.choose k 2 : ℝ) := by
      have hk1 : 0 < k - 1 := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk1)]
      have h0 : (-η * 0) ^ 0 *
          ∑ l ∈ Finset.Icc (0 + 2) k, (Nat.choose k l : ℝ) * (-η * 0) ^ (l - 0 - 2) =
          (Nat.choose k 2 : ℝ) := by
        have hI : Finset.Icc (0 + 2) k = insert 2 (Finset.Icc 3 k) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one]
        have hrest : ∑ l ∈ Finset.Icc 3 k, (Nat.choose k l : ℝ) * (0 : ℝ) ^ (l - 2) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hl3 : 3 ≤ l := (Finset.mem_Icc.mp hl).1
            rw [zero_pow (by omega), mul_zero]
        rw [hrest, add_zero]
      have htail : ∑ h ∈ (Finset.range (k - 1)).erase 0, (-η * 0) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * 0) ^ (l - h - 2) = 0 :=
        Finset.sum_eq_zero fun h hh => by
          have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
          rw [mul_zero, zero_pow hh0, zero_mul]
      rw [h0, htail, add_zero]
    rw [hsum]

/-- Diagonal specialization (`μ₁ = μ₂ = μ`) of `spectralWeightSum`: each binomial degree `l ≥ 2`
carries multiplicity `l - 1`. -/
theorem spectralWeightSum_diag (k : ℕ) (η μ : ℝ) :
    spectralWeightSum k η μ μ =
      (1 / 2 : ℝ) * η ^ 2 *
        ∑ l ∈ Finset.Icc 2 k, ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (-η * μ) ^ (l - 2) := by
  rw [spectralWeightSum_eq_swap]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
  have hterm : ∀ h ∈ Finset.range (l - 1),
      (-η * μ) ^ h * (-η * μ) ^ (l - 2 - h) = (-η * μ) ^ (l - 2) := fun h hh => by
    have hh' := Finset.mem_range.mp hh
    rw [← pow_add, show h + (l - 2 - h) = l - 2 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private theorem sub_mul_geom_sum_eq (x y : ℝ) :
    ∀ m : ℕ, (x - y) * ∑ h ∈ Finset.range (m + 1), x ^ h * y ^ (m - h) =
      x ^ (m + 1) - y ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : ∑ h ∈ Finset.range (m + 1), x ^ h * y ^ (m + 1 - h) =
        y * ∑ h ∈ Finset.range (m + 1), x ^ h * y ^ (m - h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh' : h ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      rw [show m + 1 - h = (m - h) + 1 by omega, pow_succ']
      ring
    rw [hsplit, show (x - y) * (y * ∑ h ∈ Finset.range (m + 1), x ^ h * y ^ (m - h)) =
        y * ((x - y) * ∑ h ∈ Finset.range (m + 1), x ^ h * y ^ (m - h)) by ring,
      sub_mul_geom_sum_eq x y m, Nat.sub_self, pow_zero, mul_one]
    ring

private theorem sum_Icc_two_choose_mul_pow (k : ℕ) (x : ℝ) :
    (∑ l ∈ Finset.Icc 2 k, (Nat.choose k l : ℝ) * x ^ l) = (1 + x) ^ k - 1 - (k : ℝ) * x := by
  have hbin : (1 + x) ^ k = ∑ l ∈ Finset.range (k + 1), (Nat.choose k l : ℝ) * x ^ l := by
    rw [add_comm 1 x, add_pow]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hIcc : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty_of_lt hk2
    rw [hIcc, Finset.sum_empty]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  · have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hbin, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.choose_one_right, pow_one]
    ring

/-- Exact division-free polynomial identity for the double sum in `spectralWeightSum`. -/
theorem spectralWeightSum_poly_identity (k : ℕ) (x y : ℝ) :
    x * y * (x - y) *
        (∑ h ∈ Finset.range (k - 1), x ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * y ^ (l - h - 2)) =
      y * ((1 + x) ^ k - 1) - x * ((1 + y) ^ k - 1) := by
  rw [double_sum_swap, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.Icc 2 k,
      x * y * (x - y) * ((Nat.choose k l : ℝ) *
        ∑ h ∈ Finset.range (l - 1), x ^ h * y ^ (l - 2 - h)) =
      y * ((Nat.choose k l : ℝ) * x ^ l) - x * ((Nat.choose k l : ℝ) * y ^ l) := fun l hl => by
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl_eq : l - 1 = (l - 2) + 1 := by omega
    rw [show x * y * (x - y) * ((Nat.choose k l : ℝ) *
        ∑ h ∈ Finset.range (l - 1), x ^ h * y ^ (l - 2 - h)) =
        (Nat.choose k l : ℝ) * (x * y) *
          ((x - y) * ∑ h ∈ Finset.range ((l - 2) + 1), x ^ h * y ^ (l - 2 - h)) by
        rw [hl_eq]; ring,
      sub_mul_geom_sum_eq x y (l - 2), ← hl_eq]
    have hxl : x * y * x ^ (l - 1) = y * x ^ l := by
      have : l = (l - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have hyl : x * y * y ^ (l - 1) = x * y ^ l := by
      have : l = (l - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc (Nat.choose k l : ℝ) * (x * y) * (x ^ (l - 1) - y ^ (l - 1))
        = (Nat.choose k l : ℝ) * (x * y * x ^ (l - 1) - x * y * y ^ (l - 1)) := by ring
      _ = y * ((Nat.choose k l : ℝ) * x ^ l) - x * ((Nat.choose k l : ℝ) * y ^ l) := by
        rw [hxl, hyl]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_two_choose_mul_pow, sum_Icc_two_choose_mul_pow]
  ring

/-- Closed rational form of `spectralWeightSum` for distinct nonzero eigenvalues `μ₁ ≠ μ₂`. -/
theorem spectralWeightSum_offdiag_eq (k : ℕ) {η μ₁ μ₂ : ℝ}
    (hη : η ≠ 0) (h1 : μ₁ ≠ 0) (h2 : μ₂ ≠ 0) (hne : μ₁ ≠ μ₂) :
    spectralWeightSum k η μ₁ μ₂ =
      (μ₂ * ((1 - η * μ₁) ^ k - 1) - μ₁ * ((1 - η * μ₂) ^ k - 1)) /
        (2 * μ₁ * μ₂ * (μ₁ - μ₂)) := by
  have hid := spectralWeightSum_poly_identity k (-η * μ₁) (-η * μ₂)
  have hid' : (-η * μ₁) * (-η * μ₂) * (-η * μ₁ - -η * μ₂) *
      ∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
        ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2) =
      (-η * μ₂) * ((1 - η * μ₁) ^ k - 1) - (-η * μ₁) * ((1 - η * μ₂) ^ k - 1) := by
    simpa [sub_eq_add_neg] using hid
  have h2m : 2 * μ₁ * μ₂ * (μ₁ - μ₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) (sub_ne_zero.mpr hne)
  rw [spectralWeightSum_def]
  refine (eq_div_iff h2m).mpr ?_
  calc (1 / 2 : ℝ) * η ^ 2 *
        (∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)) *
        (2 * μ₁ * μ₂ * (μ₁ - μ₂))
      = (-η)⁻¹ * ((-η * μ₁) * (-η * μ₂) * (-η * μ₁ - -η * μ₂) *
          ∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
            ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)) := by
          field_simp [hη]; ring
    _ = (-η)⁻¹ * ((-η * μ₂) * ((1 - η * μ₁) ^ k - 1) -
          (-η * μ₁) * ((1 - η * μ₂) ^ k - 1)) := by rw [hid']
    _ = μ₂ * ((1 - η * μ₁) ^ k - 1) - μ₁ * ((1 - η * μ₂) ^ k - 1) := by
          field_simp [hη]; ring

/-- Exact division-free polynomial identity for the diagonal sum (`μ₁ = μ₂`). -/
theorem spectralWeightSum_diag_poly_identity {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    x ^ 2 * ∑ l ∈ Finset.Icc 2 k, ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * x ^ (l - 2) =
      (k : ℝ) * x * (1 + x) ^ (k - 1) - (1 + x) ^ k + 1 := by
  have hterm : ∀ l ∈ Finset.Icc 2 k,
      x ^ 2 * (((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * x ^ (l - 2)) =
      (l : ℝ) * (Nat.choose k l : ℝ) * x ^ l - (Nat.choose k l : ℝ) * x ^ l := fun l hl => by
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hpow : x ^ 2 * x ^ (l - 2) = x ^ l := by rw [← pow_add, show 2 + (l - 2) = l by omega]
    have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    rw [hcast]
    calc x ^ 2 * (((l : ℝ) - 1) * (Nat.choose k l : ℝ) * x ^ (l - 2))
        = ((l : ℝ) - 1) * (Nat.choose k l : ℝ) * (x ^ 2 * x ^ (l - 2)) := by ring
      _ = ((l : ℝ) - 1) * (Nat.choose k l : ℝ) * x ^ l := by rw [hpow]
      _ = (l : ℝ) * (Nat.choose k l : ℝ) * x ^ l - (Nat.choose k l : ℝ) * x ^ l := by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_Icc_two_choose_mul_pow]
  have hder : ∑ l ∈ Finset.Icc 2 k, (l : ℝ) * (Nat.choose k l : ℝ) * x ^ l =
      (k : ℝ) * x * (1 + x) ^ (k - 1) - (k : ℝ) * x := by
    have hkm1 : k = (k - 1) + 1 := by omega
    have hbin : (1 + x) ^ (k - 1) =
        ∑ m ∈ Finset.range k, (Nat.choose (k - 1) m : ℝ) * x ^ m := by
      rw [add_comm 1 x, add_pow, show (k - 1) + 1 = k by omega]
      exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    have hmul : (k : ℝ) * x * (1 + x) ^ (k - 1) =
        ∑ l ∈ Finset.Icc 1 k, (l : ℝ) * (Nat.choose k l : ℝ) * x ^ l := by
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m + 1)
        (fun m hm => Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩)
        (fun _ _ _ _ h => by omega)
        (fun l hl => ⟨l - 1, Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hl; omega), by
            have := Finset.mem_Icc.mp hl; omega⟩)
        (fun m _ => by
          have hch : (k * Nat.choose (k - 1) m : ℝ) =
              ((Nat.choose k (m + 1) * (m + 1) : ℕ) : ℝ) :=
            by exact_mod_cast (by
              have := Nat.add_one_mul_choose_eq (k - 1) m
              rwa [Nat.sub_add_cancel hk] at this)
          push_cast at hch
          calc (k : ℝ) * x * ((Nat.choose (k - 1) m : ℝ) * x ^ m)
              = (k * Nat.choose (k - 1) m : ℝ) * x ^ (m + 1) := by rw [pow_succ']; ring
            _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose k (m + 1) : ℝ) * x ^ (m + 1) := by
                rw [hch]; push_cast; ring)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1; simp
    · have hIcc1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hmul, hIcc1, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, one_mul, Nat.choose_one_right, pow_one]
      ring
  rw [hder]
  ring

/-- Closed rational form of the diagonal weight `spectralWeightSum k η μ μ` for `1 ≤ k`, `μ ≠ 0`.
-/
theorem spectralWeightSum_diag_eq {k : ℕ} (hk : 1 ≤ k) {η μ : ℝ} (hμ : μ ≠ 0) :
    spectralWeightSum k η μ μ =
      (-(k : ℝ) * η * μ * (1 - η * μ) ^ (k - 1) - (1 - η * μ) ^ k + 1) / (2 * μ ^ 2) := by
  by_cases hη : η = 0
  · subst hη
    rw [spectralWeightSum_diag]
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · simp
    · have hI : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hrest : ∑ l ∈ Finset.Icc 3 k,
          ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (-0 * μ) ^ (l - 2) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hl3 : 3 ≤ l := (Finset.mem_Icc.mp hl).1
          rw [neg_zero, zero_mul, zero_pow (by omega), mul_zero]
      rw [hI, Finset.sum_insert (by simp), hrest]
      simp [zero_mul]
  · have hid := spectralWeightSum_diag_poly_identity hk (-η * μ)
    have hid' : (-η * μ) ^ 2 *
        ∑ l ∈ Finset.Icc 2 k, ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (-η * μ) ^ (l - 2) =
        -(k : ℝ) * η * μ * (1 - η * μ) ^ (k - 1) - (1 - η * μ) ^ k + 1 := by
      rw [hid]
      simp only [sub_eq_add_neg]
      ring
    have h2m : 2 * μ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ)
    rw [spectralWeightSum_diag]
    refine (eq_div_iff h2m).mpr ?_
    calc (1 / 2 : ℝ) * η ^ 2 *
          (∑ l ∈ Finset.Icc 2 k, ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (-η * μ) ^ (l - 2)) *
          (2 * μ ^ 2)
        = (-η * μ) ^ 2 *
            ∑ l ∈ Finset.Icc 2 k,
              ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (-η * μ) ^ (l - 2) := by ring
      _ = -(k : ℝ) * η * μ * (1 - η * μ) ^ (k - 1) - (1 - η * μ) ^ k + 1 := hid'

/-- Exact non-singular polynomial factorization of `(1 - a) * (1 - b) * ∑ ...`: valid for ALL
`a, b : ℝ` (including `a = b` where `(a - b)` cancels!). -/
theorem spectralWeightSum_factor_identity {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) :
    (1 - a) * (1 - b) *
        (∑ h ∈ Finset.range (k - 1), (a - 1) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (b - 1) ^ (l - h - 2)) =
      1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
        a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j) := by
  by_cases hab : a = b
  · subst hab
    have hdiag : (∑ h ∈ Finset.range (k - 1), (a - 1) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (a - 1) ^ (l - h - 2)) =
        ∑ l ∈ Finset.Icc 2 k, ((l - 1 : ℕ) : ℝ) * (Nat.choose k l : ℝ) * (a - 1) ^ (l - 2) := by
      rw [double_sum_swap]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hterm : ∀ h ∈ Finset.range (l - 1),
          (a - 1) ^ h * (a - 1) ^ (l - 2 - h) = (a - 1) ^ (l - 2) := fun h hh => by
        have hh' := Finset.mem_range.mp hh
        rw [← pow_add, show h + (l - 2 - h) = l - 2 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hdiag, show (1 - a) * (1 - a) = (a - 1) ^ 2 by ring,
      spectralWeightSum_diag_poly_identity (by omega : 1 ≤ k) (a - 1),
      show 1 + (a - 1) = a by ring]
    have h1 : ∑ j ∈ Finset.range k, a ^ j * a ^ (k - 1 - j) = (k : ℝ) * a ^ (k - 1) := by
      have ht : ∀ j ∈ Finset.range k, a ^ j * a ^ (k - 1 - j) = a ^ (k - 1) := fun j hj => by
        have := Finset.mem_range.mp hj
        rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ j ∈ Finset.range (k - 1), a ^ j * a ^ (k - 2 - j) =
        ((k - 1 : ℕ) : ℝ) * a ^ (k - 2) := by
      have ht : ∀ j ∈ Finset.range (k - 1), a ^ j * a ^ (k - 2 - j) = a ^ (k - 2) :=
        fun j hj => by
          have := Finset.mem_range.mp hj
          rw [← pow_add, show j + (k - 2 - j) = k - 2 by omega]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hak : a * a * a ^ (k - 2) = a ^ k := by
      rw [mul_assoc, ← pow_succ', ← pow_succ', show (k - 2) + 1 + 1 = k by omega]
    have hak' : a * a ^ (k - 1) = a ^ k := by
      rw [← pow_succ', show (k - 1) + 1 = k by omega]
    calc (k : ℝ) * (a - 1) * a ^ (k - 1) - a ^ k + 1
        = (k : ℝ) * (a * a ^ (k - 1)) - (k : ℝ) * a ^ (k - 1) - a ^ k + 1 := by ring
      _ = (k : ℝ) * a ^ k - (k : ℝ) * a ^ (k - 1) - a ^ k + 1 := by rw [hak']
      _ = 1 - (k : ℝ) * a ^ (k - 1) + ((k : ℝ) - 1) * (a * a * a ^ (k - 2)) := by
          rw [hak]; ring
      _ = 1 - (k : ℝ) * a ^ (k - 1) + a * a * (((k : ℝ) - 1) * a ^ (k - 2)) := by ring
  · have hid := spectralWeightSum_poly_identity k (a - 1) (b - 1)
    rw [show 1 + (a - 1) = a by ring, show 1 + (b - 1) = b by ring,
      show (a - 1) * (b - 1) * ((a - 1) - (b - 1)) = (a - b) * ((1 - a) * (1 - b)) by ring] at hid
    have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hrhs : (b - 1) * (a ^ k - 1) - (a - 1) * (b ^ k - 1) =
        (a - b) * (1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
          a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      have hg1 : (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) = a ^ k - b ^ k := by
        have h := sub_mul_geom_sum_eq a b (k - 1)
        rwa [← hk1] at h
      have hg2 : (a - b) * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j) =
          a ^ (k - 1) - b ^ (k - 1) := by
        have h := sub_mul_geom_sum_eq a b (k - 2)
        rwa [← hk2] at h
      have hba : a * b * (a ^ (k - 1) - b ^ (k - 1)) = b * a ^ k - a * b ^ k := by
        have hka : a * a ^ (k - 1) = a ^ k := by rw [← pow_succ', ← hk1]
        have hkb : b * b ^ (k - 1) = b ^ k := by rw [← pow_succ', ← hk1]
        calc a * b * (a ^ (k - 1) - b ^ (k - 1))
            = b * (a * a ^ (k - 1)) - a * (b * b ^ (k - 1)) := by ring
          _ = b * a ^ k - a * b ^ k := by rw [hka, hkb]
      calc (b - 1) * (a ^ k - 1) - (a - 1) * (b ^ k - 1)
          = (a - b) - (a ^ k - b ^ k) + (b * a ^ k - a * b ^ k) := by ring
        _ = (a - b) - (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
              a * b * ((a - b) * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)) := by
            rw [hg1, ← hba, hg2]
        _ = _ := by ring
    exact mul_left_cancel₀ hdiff (by rw [← mul_assoc, hid, hrhs])

private lemma nat_mul_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (m : ℝ) * r ^ (m - 1) ≤ (1 - r)⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hr1.le]
  · have hsum : (m : ℝ) * r ^ (m - 1) ≤ ∑ j ∈ Finset.range m, r ^ j := by
      have hle : ∑ _ ∈ Finset.range m, r ^ (m - 1) ≤ ∑ j ∈ Finset.range m, r ^ j :=
        Finset.sum_le_sum fun j hj =>
          pow_le_pow_of_le_one hr0 hr1.le (by have := Finset.mem_range.mp hj; omega)
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hgeom : (1 - r) * ∑ j ∈ Finset.range m, r ^ j = 1 - r ^ m :=
      mul_sum_geom_eq m
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    have hbd : ∑ j ∈ Finset.range m, r ^ j ≤ (1 - r)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos, mul_comm, hgeom]
      nlinarith [pow_nonneg hr0 m]
    exact hsum.trans hbd
where
  mul_sum_geom_eq : ∀ m : ℕ, (1 - r) * ∑ j ∈ Finset.range m, r ^ j = 1 - r ^ m
    | 0 => by simp
    | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, mul_sum_geom_eq m, pow_succ]
      ring

/-- Uniform `O(1 / (μ₁ μ₂))` stability bound on `spectralWeightSum` throughout the interior
step-size window `η μ₁, η μ₂ ∈ (0, 2)`, independent of epoch step count `k`. -/
theorem abs_spectralWeightSum_le_of_lt_two (k : ℕ) {η μ₁ μ₂ : ℝ} (hη : 0 < η)
    (h1_pos : 0 < η * μ₁) (h1_lt : η * μ₁ < 2)
    (h2_pos : 0 < η * μ₂) (h2_lt : η * μ₂ < 2) :
    |spectralWeightSum k η μ₁ μ₂| ≤
      (μ₁ * μ₂ * (1 - max |1 - η * μ₁| |1 - η * μ₂|))⁻¹ := by
  let a := 1 - η * μ₁
  let b := 1 - η * μ₂
  let r := max |a| |b|
  have ha1 : |a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb1 : |b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr0 : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
  have hr1 : r < 1 := max_lt ha1 hb1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hμ1 : 0 < μ₁ := pos_of_mul_pos_right h1_pos hη.le
  have hμ2 : 0 < μ₂ := pos_of_mul_pos_right h2_pos hη.le
  have hden_pos : 0 < μ₁ * μ₂ * (1 - r) := mul_pos (mul_pos hμ1 hμ2) h1mr
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hrk : Finset.range (k - 1) = ∅ := by
      rw [show k - 1 = 0 by omega, Finset.range_zero]
    rw [spectralWeightSum_def, hrk, Finset.sum_empty, mul_zero, abs_zero]
    exact inv_nonneg.mpr hden_pos.le
  · have hid := spectralWeightSum_factor_identity hk2 a b
    have hsum_eq : (1 - a) * (1 - b) *
        (∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
          ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)) =
        1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
          a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j) := by
      simpa [a, b] using hid
    have hS1 : |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| ≤ (k : ℝ) * r ^ (k - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ j ∈ Finset.range k, |a ^ j * b ^ (k - 1 - j)| ≤ r ^ (k - 1) := fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [abs_mul, abs_pow, abs_pow]
        have ha_r : |a| ^ j ≤ r ^ j := pow_le_pow_left₀ (abs_nonneg _) (le_max_left |a| |b|) j
        have hb_r : |b| ^ (k - 1 - j) ≤ r ^ (k - 1 - j) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right |a| |b|) (k - 1 - j)
        refine (mul_le_mul ha_r hb_r (by positivity) (by positivity)).trans_eq ?_
        rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
      exact (Finset.sum_le_sum ht).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hS2 : |a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| ≤
        r ^ 2 * ((k - 1 : ℕ) : ℝ) * r ^ (k - 2) := by
      rw [abs_mul, abs_mul]
      have hab_le : |a| * |b| ≤ r ^ 2 := by
        rw [sq]
        exact mul_le_mul (le_max_left |a| |b|) (le_max_right |a| |b|) (abs_nonneg _) hr0
      have hsum_le : |∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| ≤
          ((k - 1 : ℕ) : ℝ) * r ^ (k - 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have ht : ∀ j ∈ Finset.range (k - 1), |a ^ j * b ^ (k - 2 - j)| ≤ r ^ (k - 2) :=
          fun j hj => by
            have hj' := Finset.mem_range.mp hj
            rw [abs_mul, abs_pow, abs_pow]
            have ha_r : |a| ^ j ≤ r ^ j :=
              pow_le_pow_left₀ (abs_nonneg _) (le_max_left |a| |b|) j
            have hb_r : |b| ^ (k - 2 - j) ≤ r ^ (k - 2 - j) :=
              pow_le_pow_left₀ (abs_nonneg _) (le_max_right |a| |b|) (k - 2 - j)
            refine (mul_le_mul ha_r hb_r (by positivity) (by positivity)).trans_eq ?_
            rw [← pow_add, show j + (k - 2 - j) = k - 2 by omega]
        exact (Finset.sum_le_sum ht).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      exact (mul_le_mul hab_le hsum_le (abs_nonneg _) (sq_nonneg r)).trans_eq (by ring)
    have hS2' : r ^ 2 * ((k - 1 : ℕ) : ℝ) * r ^ (k - 2) ≤ (k : ℝ) * r ^ k := by
      have hpow : r ^ 2 * r ^ (k - 2) = r ^ k := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      calc r ^ 2 * ((k - 1 : ℕ) : ℝ) * r ^ (k - 2)
          = ((k - 1 : ℕ) : ℝ) * (r ^ 2 * r ^ (k - 2)) := by ring
        _ = ((k - 1 : ℕ) : ℝ) * r ^ k := by rw [hpow]
        _ ≤ (k : ℝ) * r ^ k := mul_le_mul_of_nonneg_right hcast (pow_nonneg hr0 k)
    have hkr : (k : ℝ) * r ^ (k - 1) * (1 + r) ≤ (1 + r) * (1 - r)⁻¹ :=
      (mul_le_mul_of_nonneg_right (nat_mul_pow_le_inv_one_sub hr0 hr1 k)
        (add_nonneg zero_le_one hr0)).trans_eq (mul_comm _ _)
    have hbd_rhs : |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
        a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| ≤ 2 * (1 - r)⁻¹ := by
      have htri : |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
          a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| ≤
          1 + |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| +
            |a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := by
        calc |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
              a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)|
            ≤ |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| +
              |a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := abs_add_le _ _
          _ ≤ 1 + |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| +
              |a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := by
            have := abs_sub_le (1 : ℝ) 0 (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j))
            simp only [sub_zero, abs_one, zero_sub, abs_neg] at this
            linarith
      have hcomb : 1 + (k : ℝ) * r ^ (k - 1) + (k : ℝ) * r ^ k ≤ 2 * (1 - r)⁻¹ := by
        have hkr_eq : (k : ℝ) * r ^ (k - 1) + (k : ℝ) * r ^ k =
            (k : ℝ) * r ^ (k - 1) * (1 + r) := by
          have hrk : r ^ k = r * r ^ (k - 1) := by
            rw [← pow_succ', show (k - 1) + 1 = k by omega]
          rw [hrk]; ring
        have hdiv : 1 + (1 + r) * (1 - r)⁻¹ = 2 * (1 - r)⁻¹ := by
          field_simp [h1mr.ne']; ring
        calc 1 + (k : ℝ) * r ^ (k - 1) + (k : ℝ) * r ^ k
            = 1 + (k : ℝ) * r ^ (k - 1) * (1 + r) := by rw [add_assoc, hkr_eq]
          _ ≤ 1 + (1 + r) * (1 - r)⁻¹ := add_le_add_right hkr 1
          _ = 2 * (1 - r)⁻¹ := hdiv
      calc |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
            a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)|
          ≤ 1 + |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| +
              |a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := htri
        _ ≤ 1 + (k : ℝ) * r ^ (k - 1) + r ^ 2 * ((k - 1 : ℕ) : ℝ) * r ^ (k - 2) := by
            exact add_le_add (add_le_add_right hS1 1) hS2
        _ ≤ 1 + (k : ℝ) * r ^ (k - 1) + (k : ℝ) * r ^ k := by gcongr
        _ ≤ 2 * (1 - r)⁻¹ := hcomb
    have hmul_abs : |(1 - a) * (1 - b)| = η ^ 2 * (μ₁ * μ₂) := by
      rw [show (1 - a) * (1 - b) = η ^ 2 * (μ₁ * μ₂) by dsimp [a, b]; ring,
        abs_of_pos (mul_pos (pow_pos hη 2) (mul_pos hμ1 hμ2))]
    have hsw_mul : (μ₁ * μ₂) * |spectralWeightSum k η μ₁ μ₂| =
        (1 / 2 : ℝ) *
          |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
            a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := by
      rw [spectralWeightSum_def, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (pow_pos hη 2)]
      calc (μ₁ * μ₂) * (1 / 2 * η ^ 2 *
            |∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
              ∑ l ∈ Finset.Icc (h + 2) k, (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)|)
          = (1 / 2 : ℝ) * ((η ^ 2 * (μ₁ * μ₂)) *
              |∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
                ∑ l ∈ Finset.Icc (h + 2) k,
                  (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)|) := by ring
        _ = (1 / 2 : ℝ) * (|(1 - a) * (1 - b)| *
              |∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
                ∑ l ∈ Finset.Icc (h + 2) k,
                  (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)|) := by rw [hmul_abs]
        _ = (1 / 2 : ℝ) * |(1 - a) * (1 - b) *
              ∑ h ∈ Finset.range (k - 1), (-η * μ₁) ^ h *
                ∑ l ∈ Finset.Icc (h + 2) k,
                  (Nat.choose k l : ℝ) * (-η * μ₂) ^ (l - h - 2)| := by rw [← abs_mul]
        _ = _ := by rw [hsum_eq]
    have hsw : |spectralWeightSum k η μ₁ μ₂| =
        (1 / 2 : ℝ) * (μ₁ * μ₂)⁻¹ *
          |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
            a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)| := by
      apply mul_left_cancel₀ (mul_pos hμ1 hμ2).ne'
      rw [hsw_mul]
      field_simp [hμ1.ne', hμ2.ne']
    rw [hsw]
    calc (1 / 2 : ℝ) * (μ₁ * μ₂)⁻¹ *
          |1 - ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) +
            a * b * ∑ j ∈ Finset.range (k - 1), a ^ j * b ^ (k - 2 - j)|
        ≤ (1 / 2 : ℝ) * (μ₁ * μ₂)⁻¹ * (2 * (1 - r)⁻¹) :=
          mul_le_mul_of_nonneg_left hbd_rhs (by positivity)
      _ = (μ₁ * μ₂ * (1 - r))⁻¹ := by field_simp [hμ1.ne', hμ2.ne', h1mr.ne']

end SpectralWeights

/-! ### Finite-dimensional eigenbasis decomposition (`theo:SGD_bias`) -/

section SpectralDecomposition

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem inner_pow_eigenvector {n : ℕ} {H : E →L[ℝ] E}
    (hH : H.toLinearMap.IsSymmetric) {hn : Module.finrank ℝ E = n}
    [FiniteDimensional ℝ E] (c : ℝ) (i : ℕ) (u : E) (p : Fin n) :
    ⟪((c • H) ^ i) u, hH.eigenvectorBasis hn p⟫ =
      (c * hH.eigenvalues hn p) ^ i * ⟪u, hH.eigenvectorBasis hn p⟫ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hsym : (c • H).toLinearMap.IsSymmetric := fun x y => by
      change ⟪c • H x, y⟫ = ⟪x, c • H y⟫
      rw [real_inner_smul_left, real_inner_smul_right, show ⟪H x, y⟫ = ⟪x, H y⟫ from hH x y]
    have h1 : ⟪(c • H) (((c • H) ^ i) u), hH.eigenvectorBasis hn p⟫ =
        ⟪((c • H) ^ i) u, (c • H) (hH.eigenvectorBasis hn p)⟫ := hsym _ _
    have h2 : (c • H) (hH.eigenvectorBasis hn p) =
        (c * hH.eigenvalues hn p) • hH.eigenvectorBasis hn p := by
      rw [smul_apply]
      change c • H.toLinearMap (hH.eigenvectorBasis hn p) = _
      rw [hH.apply_eigenvectorBasis hn p, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [h1, h2, real_inner_smul_right, ih, pow_succ']
    ring

omit [CompleteSpace E] in
/-- Action of `hessWeightSum (-η • H) k i` on an eigenvector of `H`. -/
theorem hessWeightSum_apply_eigenvector {n : ℕ} {H : E →L[ℝ] E}
    (hH : H.toLinearMap.IsSymmetric) {hn : Module.finrank ℝ E = n}
    [FiniteDimensional ℝ E] (η : ℝ) (k i : ℕ) (q : Fin n) :
    hessWeightSum (-η • H) k i (hH.eigenvectorBasis hn q) =
      (∑ l ∈ Finset.Icc (i + 2) k,
        (Nat.choose k l : ℝ) * (-η * hH.eigenvalues hn q) ^ (l - i - 2)) •
        hH.eigenvectorBasis hn q := by
  have hpow : ∀ m : ℕ, ((-η • H) ^ m) (hH.eigenvectorBasis hn q) =
      (-η * hH.eigenvalues hn q) ^ m • hH.eigenvectorBasis hn q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, smul_apply]
      change (-η * hH.eigenvalues hn q) ^ m • (-η) •
        H.toLinearMap (hH.eigenvectorBasis hn q) = _
      rw [hH.apply_eigenvectorBasis hn q, smul_smul, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [pow_succ']
      congr 1; ring
  rw [hessWeightSum_def, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [FunLike.coe_smul, Pi.smul_apply, hpow, smul_smul, ← Finset.sum_smul]

/-- Exact spectral component identity for `biasMainSum` along any Hessian eigenvector `b p` of a
finite-dimensional real Hilbert space (`theo:SGD_bias`). -/
theorem biasMainSum_inner_eigenvectorBasis [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) (k : ℕ) (θ : E)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ) (p : Fin n) :
    let hHbar := hessian_isSymmetric (contDiffAt_batchLoss L D θ hL)
    let b := hHbar.eigenvectorBasis hn
    let lam := hHbar.eigenvalues hn
    ⟪biasMainSum L η D k θ, b p⟫ =
      -((D.card : ℝ) - 1)⁻¹ * ∑ q : Fin n,
        spectralWeightSum k η (lam p) (lam q) *
          ⟪gradient (fun x => empAvg D fun z =>
            ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, b p⟫ := by
  intro hHbar b lam
  let Hbar := hessianOperator (batchLoss L D) θ
  have hgrad_sq : ∀ q : Fin n,
      gradient (fun x => empAvg D fun z =>
          ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ =
        (2 : ℝ) • empAvg D fun z =>
          ⟪b q, gradient (L z) θ - gradient (batchLoss L D) θ⟫ •
            (hessianOperator (L z) θ - Hbar) (b q) := fun q => by
    have hz_grad : ∀ z ∈ D,
        HasGradientAt (fun x => ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2)
          ((2 * ⟪b q, gradient (L z) θ - gradient (batchLoss L D) θ⟫) •
            (hessianOperator (L z) θ - Hbar) (b q)) θ := fun z hz => by
      have hd : HasFDerivAt (fun x => gradient (L z) x - gradient (batchLoss L D) x)
          (hessianOperator (L z) θ - Hbar) θ :=
        (hL z hz).hasFDerivAt_gradient.sub (contDiffAt_batchLoss L D θ hL).hasFDerivAt_gradient
      have hf : HasFDerivAt (fun x => ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫)
          ((innerSL ℝ (b q)).comp (hessianOperator (L z) θ - Hbar)) θ :=
        (innerSL ℝ (b q)).hasFDerivAt.comp θ hd
      have hsym_diff : (hessianOperator (L z) θ - Hbar).toLinearMap.IsSymmetric := fun u v => by
        change ⟪hessianOperator (L z) θ u - Hbar u, v⟫ = ⟪u, hessianOperator (L z) θ v - Hbar v⟫
        rw [inner_sub_left, inner_sub_right,
          show ⟪hessianOperator (L z) θ u, v⟫ = ⟪u, hessianOperator (L z) θ v⟫ from
            hessian_isSymmetric (hL z hz) u v,
          show ⟪Hbar u, v⟫ = ⟪u, Hbar v⟫ from hHbar u v]
      have hg : HasGradientAt (fun x => ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫)
          ((hessianOperator (L z) θ - Hbar) (b q)) θ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hf using 1
        ext v
        simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply]
        exact hsym_diff _ _
      have hmul := hg.hasFDerivAt.mul hg.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hmul using 1
      · ext x; simp [sq]
      · ext v
        simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
          real_inner_smul_left]
        ring
    have hsum : HasGradientAt (fun x => ∑ z ∈ D,
          ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2)
        (∑ z ∈ D, (2 * ⟪b q, gradient (L z) θ - gradient (batchLoss L D) θ⟫) •
          (hessianOperator (L z) θ - Hbar) (b q)) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := HasFDerivAt.fun_sum fun z hz => (hz_grad z hz).hasFDerivAt
      convert hfd using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply,
        sum_inner]
    have havg : HasGradientAt (fun x => empAvg D fun z =>
          ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2)
        ((2 : ℝ) • empAvg D fun z =>
          ⟪b q, gradient (L z) θ - gradient (batchLoss L D) θ⟫ •
            (hessianOperator (L z) θ - Hbar) (b q)) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := hsum.hasFDerivAt.const_mul (D.card : ℝ)⁻¹
      convert hfd using 1
      · ext x; simp [empAvg_def, smul_eq_mul]
      · ext v
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, empAvg_def,
          real_inner_smul_left, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    exact havg.gradient
  have hcov_inner : ∀ i : ℕ,
      ⟪empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ, b p⟫ =
        (1 / 2 : ℝ) * ∑ q : Fin n,
          (∑ l ∈ Finset.Icc (i + 2) k, (Nat.choose k l : ℝ) * (-η * lam q) ^ (l - i - 2)) *
            ⟪gradient (fun x => empAvg D fun z =>
              ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, b p⟫ := fun i => by
    rw [empGradHessCov_def, empAvg_def, real_inner_smul_left, sum_inner]
    have hterm : ∀ z ∈ D,
        ⟪(hessianOperator (L z) θ - Hbar) (hessWeightSum (-η • Hbar) k i
            (gradient (L z) θ - gradient (batchLoss L D) θ)), b p⟫ =
        ∑ q : Fin n,
          (∑ l ∈ Finset.Icc (i + 2) k, (Nat.choose k l : ℝ) * (-η * lam q) ^ (l - i - 2)) *
            (⟪b q, gradient (L z) θ - gradient (batchLoss L D) θ⟫ *
              ⟪(hessianOperator (L z) θ - Hbar) (b q), b p⟫) := fun z _ => by
      conv_lhs => rw [← b.sum_repr' (gradient (L z) θ - gradient (batchLoss L D) θ)]
      dsimp only [Hbar, b, lam]
      simp_rw [map_sum, map_smul, hessWeightSum_apply_eigenvector hHbar η k i, map_smul,
        smul_smul, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun q _ => by ring
    dsimp only [Hbar, b, lam] at hterm ⊢
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hgrad_sq q, real_inner_smul_left, empAvg_def, real_inner_smul_left, sum_inner]
    simp_rw [real_inner_smul_left]
    rw [← Finset.mul_sum]
    dsimp only [Hbar, b, lam]
    ring
  rw [biasMainSum_def]
  change ⟪-((D.card : ℝ) - 1)⁻¹ • η ^ 2 •
    ∑ i ∈ Finset.range (k - 1), ((-η • Hbar) ^ i)
      (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ), b p⟫ = _
  rw [real_inner_smul_left, real_inner_smul_left, sum_inner]
  dsimp only [Hbar, b, lam]
  simp_rw [inner_pow_eigenvector hHbar (-η)]
  rw [Finset.sum_congr rfl fun i _ => congrArg _ (hcov_inner i)]
  dsimp only [b, lam]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [spectralWeightSum_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Symmetry of `hessianOperator (batchLoss L D) θ` from `C^3` regularity on the trajectory
closed ball around `θ`. -/
theorem hessian_batchLoss_isSymmetric_of_ball {L : Z → E → ℝ} {D : Finset Z} {θ : E}
    {η ρ G : ℝ} {k : ℕ} (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x) :
    (hessianOperator (batchLoss L D) θ).toLinearMap.IsSymmetric := by
  have hrad : 0 ≤ 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η))
      (Finset.sum_nonneg fun _ _ => pow_nonneg hρ _)) hG
  exact hessian_isSymmetric (contDiffAt_batchLoss L D θ fun z hz =>
    (hL z hz θ (Metric.mem_closedBall_self hrad)).of_le (by norm_num))

/-- Spectral-bias theorem (`theo:SGD_bias`) on a finite-dimensional real Hilbert space: the
deviation between without-replacement mini-batch SGD and full-batch GD along eigenvector `b p`
equals the repaired spectral trace gradient plus `hessPairBiasTerm` within the `theo_SGD_bias_eta`
error. -/
theorem theo_SGD_bias [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b_sz : ℕ}
    (hb : 1 ≤ b_sz) (hkD : k < D.card) (hkb : k * b_sz ≤ D.card) (θ : E)
    {ρ M₂ M₃ G : ℝ} (hρ : 0 ≤ ρ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b_sz, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G)
    (p : Fin n) :
    let hHbar := hessian_batchLoss_isSymmetric_of_ball hρ hG hL
    let b := hHbar.eigenvectorBasis hn
    let lam := hHbar.eigenvalues hn
    |⟪wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + hessPairBiasTerm L η D k θ), b p⟫ -
      (-((D.card : ℝ) - 1)⁻¹ * ∑ q : Fin n,
        spectralWeightSum k η (lam p) (lam q) *
          ⟪gradient (fun x => empAvg D fun z =>
            ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, b p⟫)| ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
            ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  intro hHbar b lam
  have hrad : 0 ≤ 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η))
      (Finset.sum_nonneg fun _ _ => pow_nonneg hρ _)) hG
  have hL2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ := fun z hz =>
    (hL z hz θ (Metric.mem_closedBall_self hrad)).of_le (by norm_num)
  have hmain := theo_SGD_bias_eta L η D hb hkD hkb θ hρ hM₂ hM₃ hG hL hHess hgrad hHessB hHessD
    hThird hsmall
  have hspec := biasMainSum_inner_eigenvectorBasis hn L η D k θ hL2 p
  have hdiff :
      ⟪wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + hessPairBiasTerm L η D k θ), b p⟫ -
        (-((D.card : ℝ) - 1)⁻¹ * ∑ q : Fin n,
          spectralWeightSum k η (lam p) (lam q) *
            ⟪gradient (fun x => empAvg D fun z =>
              ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, b p⟫) =
      ⟪wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ), b p⟫ := by
    rw [← hspec, ← inner_sub_left]
    congr 1
    abel
  rw [hdiff]
  calc |⟪wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ), b p⟫|
      ≤ ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ *
          ‖b p‖ := abs_real_inner_le_norm _ _
    _ = ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ := by
        rw [b.norm_eq_one p, mul_one]
    _ ≤ _ := hmain

/-- Stationary-point specialization (`gradient (batchLoss L D) θ = 0`) of `theo_SGD_bias`. -/
theorem theo_SGD_bias_stationary [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b_sz : ℕ}
    (hb : 1 ≤ b_sz) (hkD : k < D.card) (hkb : k * b_sz ≤ D.card) (θ : E)
    (hstat : gradient (batchLoss L D) θ = 0)
    {ρ M₂ M₃ G : ℝ} (hρ : 0 ≤ ρ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b_sz, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G)
    (p : Fin n) :
    let hHbar := hessian_batchLoss_isSymmetric_of_ball hρ hG hL
    let b := hHbar.eigenvectorBasis hn
    let lam := hHbar.eigenvalues hn
    |⟪wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ, b p⟫ -
      (-((D.card : ℝ) - 1)⁻¹ * ∑ q : Fin n,
        spectralWeightSum k η (lam p) (lam q) *
          ⟪gradient (fun x => empAvg D fun z =>
            ⟪b q, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, b p⟫)| ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
            ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  have h := theo_SGD_bias hn L η D hb hkD hkb θ hρ hM₂ hM₃ hG hL hHess hgrad hHessB hHessD
    hThird hsmall p
  rwa [hessPairBiasTerm_eq_zero_of_gradient_eq_zero L η D k θ hstat, add_zero] at h

end SpectralDecomposition

end Papers.arxiv_2312_16143
