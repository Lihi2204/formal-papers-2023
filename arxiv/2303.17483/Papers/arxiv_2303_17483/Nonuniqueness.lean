/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousOn

/-!
# Nonuniqueness for Hölder Nonlinearities (Section 5)

This module formalizes Section 5 of Korzyuk–Rudzko (`arXiv:2303.17483v1`, 2023-03-21) for the
homogeneous second mixed problem (`B = ∂_x`, `F = φ = ψ = μ ≡ 0`) with Hölder nonlinearity
`f(t, x, z) = z^α` (`0 < α < 1`):

* `Papers.arxiv_2303_17483.holderPotential`: `f(t, x, z) = z^α` (Eq. (4)).
* `Papers.arxiv_2303_17483.zero_isClassicalMixedSol_holder`: the trivial classical solution
  `u ≡ 0`.
* `Papers.arxiv_2303_17483.ansatzBeta`, `Papers.arxiv_2303_17483.ansatzGamma`,
  `Papers.arxiv_2303_17483.ansatzBeta_eq_form7`: the power-law ansatz parameters `(β, γ)` from
  Eq. (6) and equivalence with Eq. (7).
* `Papers.arxiv_2303_17483.particularSol`,
  `Papers.arxiv_2303_17483.particularSol_isClassicalMixedSol`: the nontrivial classical solution
  `u_p(t, x) = β t^γ` of Eq. (7).
* `Papers.arxiv_2303_17483.gluedSol`, `Papers.arxiv_2303_17483.gluedSol_isClassicalMixedSol`,
  `Papers.arxiv_2303_17483.infinite_isClassicalMixedSol_holder`: the one-parameter family of
  glued classical solutions `u_{p;s}` (`s > 0`), showing that the homogeneous second mixed problem
  admits infinitely many pairwise distinct nontrivial classical solutions on `Q̄`.
* `Papers.arxiv_2303_17483.holderNeg_not_differentiableAt_zero`: non-differentiability of
  `z ↦ -z^α` at `0` for `0 < α < 1`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 5:
  * Eq. (4): `holderPotential`.
  * Eqs. (5)–(7): `ansatzBeta`, `ansatzGamma`, `ansatzBeta_eq_form7`, `particularSol`,
    `particularSol_isClassicalMixedSol`.
  * Glued solutions `u_{p;s}`: `gluedSol`, `gluedSol_isClassicalMixedSol`,
    `infinite_isClassicalMixedSol_holder`.
  * Non-differentiability remark on `u ↦ -u^α`: `holderNeg_not_differentiableAt_zero`.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Hölder Problem Setup and Ansatz Parameters -/

section Ansatz

/-- The Hölder nonlinear potential `f(t, x, z) = z^α`. -/
noncomputable def holderPotential (α : ℝ) (_ : ℝ × ℝ) (z : ℝ) : ℝ :=
  z ^ α

/-- Definitional unfolding of `holderPotential`. -/
theorem holderPotential_def (α : ℝ) (p : ℝ × ℝ) (z : ℝ) :
    holderPotential α p z = z ^ α := by
  unfold holderPotential; rfl

@[simp]
theorem holderPotential_apply (α : ℝ) (p : ℝ × ℝ) (z : ℝ) :
    holderPotential α p z = z ^ α := by
  unfold holderPotential; rfl

/-- Amplitude parameter `β = 2^{1/(α - 1)} (α - 3 + 4/(α + 1))^{1/(1 - α)}`. -/
noncomputable def ansatzBeta (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / (α - 1)) * (α - 3 + 4 / (α + 1)) ^ (1 / (1 - α))

/-- Exponent parameter `γ = 2 / (1 - α)`. -/
noncomputable def ansatzGamma (α : ℝ) : ℝ :=
  2 / (1 - α)

/-- Definitional unfolding of `ansatzBeta`. -/
theorem ansatzBeta_def (α : ℝ) :
    ansatzBeta α = (2 : ℝ) ^ (1 / (α - 1)) * (α - 3 + 4 / (α + 1)) ^ (1 / (1 - α)) := by
  unfold ansatzBeta; rfl

/-- Definitional unfolding of `ansatzGamma`. -/
theorem ansatzGamma_def (α : ℝ) :
    ansatzGamma α = 2 / (1 - α) := by
  unfold ansatzGamma; rfl

theorem two_lt_ansatzGamma {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 2 < ansatzGamma α := by
  rw [ansatzGamma_def, lt_div_iff₀ (sub_pos.mpr h1)]
  linarith

theorem ansatzGamma_sub_two_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < ansatzGamma α - 2 :=
  sub_pos.mpr (two_lt_ansatzGamma h0 h1)

theorem ansatzGamma_sub_one_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < ansatzGamma α - 1 := by
  linarith [two_lt_ansatzGamma h0 h1]

theorem ansatzBeta_inner_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    α - 3 + 4 / (α + 1) = (α ^ 2 - 2 * α + 1) / (α + 1) := by
  have hpos : α + 1 ≠ 0 := by linarith
  field_simp [hpos]
  ring

theorem ansatzBeta_inner_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < α - 3 + 4 / (α + 1) := by
  rw [ansatzBeta_inner_eq h0 h1]
  have hnum : 0 < α ^ 2 - 2 * α + 1 := by
    have : α ^ 2 - 2 * α + 1 = (1 - α) ^ 2 := by ring
    rw [this]
    exact sq_pos_of_pos (sub_pos.mpr h1)
  exact div_pos hnum (by linarith)

theorem ansatzBeta_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < ansatzBeta α := by
  rw [ansatzBeta_def]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (ansatzBeta_inner_pos h0 h1) _)

/-- Equivalence between the two algebraic forms of the amplitude coefficient `β`:
`2^{1/(α - 1)} (α - 3 + 4/(α + 1))^{1/(1 - α)} =`
`2^{1/(α - 1)} ((α + 1)/(α² - 2α + 1))^{1/(α - 1)}`. -/
theorem ansatzBeta_eq_form7 {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ansatzBeta α =
      (2 : ℝ) ^ (1 / (α - 1)) * ((α + 1) / (α ^ 2 - 2 * α + 1)) ^ (1 / (α - 1)) := by
  rw [ansatzBeta_def, ansatzBeta_inner_eq h0 h1]
  have hpos : 0 < (α ^ 2 - 2 * α + 1) / (α + 1) := by
    rw [← ansatzBeta_inner_eq h0 h1]
    exact ansatzBeta_inner_pos h0 h1
  have hexp : 1 / (α - 1) = -(1 / (1 - α)) := by
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr h1.ne'
    have hne' : α - 1 ≠ 0 := sub_ne_zero.mpr h1.ne
    field_simp [hne, hne']
    ring
  have hinv_pos : 0 ≤ (α + 1) / (α ^ 2 - 2 * α + 1) := by
    rw [← inv_div]
    exact inv_nonneg.mpr hpos.le
  rw [hexp, Real.rpow_neg hinv_pos, ← Real.inv_rpow hinv_pos, inv_div]

/-- Key algebraic identity for the power-law ansatz: `β γ (γ - 1) = β^α`. -/
theorem ansatzBeta_mul_gamma_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ansatzBeta α * ansatzGamma α * (ansatzGamma α - 1) = (ansatzBeta α) ^ α := by
  set β := ansatzBeta α
  set γ := ansatzGamma α
  have hβ : 0 < β := ansatzBeta_pos h0 h1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hα1 : α + 1 ≠ 0 := by linarith
  have hγ_prod : γ * (γ - 1) = 2 * (α + 1) / (1 - α) ^ 2 := by
    dsimp [γ]
    rw [ansatzGamma_def]
    field_simp [h1α]
    ring
  have hinv_γ : (2 * (α + 1) / (1 - α) ^ 2)⁻¹ = (1 / 2) * (α - 3 + 4 / (α + 1)) := by
    rw [ansatzBeta_inner_eq h0 h1]
    field_simp [h1α, hα1]
    ring
  have hβ_pow : β ^ (1 - α) = (γ * (γ - 1))⁻¹ := by
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hinpos : 0 < α - 3 + 4 / (α + 1) := ansatzBeta_inner_pos h0 h1
    calc
      β ^ (1 - α)
          = ((2 : ℝ) ^ (1 / (α - 1)) * (α - 3 + 4 / (α + 1)) ^ (1 / (1 - α))) ^ (1 - α) := rfl
      _ = ((2 : ℝ) ^ (1 / (α - 1))) ^ (1 - α) *
            ((α - 3 + 4 / (α + 1)) ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.mul_rpow (Real.rpow_nonneg h2pos.le _) (Real.rpow_nonneg hinpos.le _)
      _ = (2 : ℝ) ^ ((1 / (α - 1)) * (1 - α)) *
            (α - 3 + 4 / (α + 1)) ^ ((1 / (1 - α)) * (1 - α)) := by
          rw [← Real.rpow_mul h2pos.le, ← Real.rpow_mul hinpos.le]
      _ = (2 : ℝ) ^ (-1 : ℝ) * (α - 3 + 4 / (α + 1)) ^ (1 : ℝ) := by
          have hexp1 : (1 / (α - 1)) * (1 - α) = -1 := by
            have hne : α - 1 ≠ 0 := sub_ne_zero.mpr h1.ne
            field_simp [hne]
            ring
          have hexp2 : (1 / (1 - α)) * (1 - α) = 1 := one_div_mul_cancel h1α
          rw [hexp1, hexp2]
      _ = (1 / 2) * (α - 3 + 4 / (α + 1)) := by norm_num
      _ = (γ * (γ - 1))⁻¹ := by rw [hγ_prod, hinv_γ]
  have hβ_split : β = β ^ α * β ^ (1 - α) := by
    rw [← Real.rpow_add hβ]
    simp
  have hγ_pos : 0 < γ * (γ - 1) := by
    rw [hγ_prod]
    exact div_pos (mul_pos two_pos (by linarith)) (sq_pos_of_pos (sub_pos.mpr h1))
  calc
    β * γ * (γ - 1) = β * (γ * (γ - 1)) := by ring
    _ = (β ^ α * β ^ (1 - α)) * (γ * (γ - 1)) := by nth_rw 1 [hβ_split]
    _ = β ^ α * ((γ * (γ - 1))⁻¹ * (γ * (γ - 1))) := by rw [hβ_pow]; ring
    _ = β ^ α := by rw [inv_mul_cancel₀ hγ_pos.ne', mul_one]

/-- Exponent identity for the power-law ansatz: `γ - 2 = γ * α`. -/
theorem ansatzGamma_sub_two_eq {α : ℝ} (h1 : α < 1) :
    ansatzGamma α - 2 = ansatzGamma α * α := by
  rw [ansatzGamma_def]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [h1α]
  ring

/-- For `0 < α < 1`, the negated Hölder potential `z ↦ -z^α` is not differentiable at `0`. -/
theorem holderNeg_not_differentiableAt_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ¬ DifferentiableAt ℝ (fun z : ℝ ↦ -(z ^ α)) 0 := by
  intro hdiff
  set d : ℝ := deriv (fun z : ℝ ↦ -(z ^ α)) 0
  have hlim : Tendsto (fun z : ℝ ↦ (-(z ^ α) - -(0 : ℝ) ^ α) * (z - 0)⁻¹)
      (𝓝[≠] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).congr fun z ↦ mul_comm _ _
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 zero_lt_one
  set M : ℝ := max (|d| + 2) (max 2 (1 / δ + 1))
  have hM1 : 1 < M := by
    have : 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hM_d : |d| + 2 ≤ M := le_max_left _ _
  have hM_δ : 1 / δ + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1α : 0 < 1 - α := sub_pos.mpr h1
  have h1α_lt : 1 - α < 1 := by linarith
  have hexp_lt : 1 / (α - 1) < -1 := by
    have hgt : 1 < 1 / (1 - α) := one_lt_one_div h1α h1α_lt
    have heq : 1 / (α - 1) = -(1 / (1 - α)) := by
      have hne1 : α - 1 ≠ 0 := sub_ne_zero.mpr h1.ne
      have hne2 : 1 - α ≠ 0 := h1α.ne'
      field_simp [hne1, hne2]
      ring
    linarith
  set z : ℝ := M ^ (1 / (α - 1))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (zero_lt_one.trans hM1) _
  have hz_le_inv : z ≤ M⁻¹ := by
    calc
      z = M ^ (1 / (α - 1)) := rfl
      _ ≤ M ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1.le hexp_lt.le
      _ = M⁻¹ := Real.rpow_neg_one M
  have hz_lt_δ : z < δ := by
    have hinv : M⁻¹ < δ := by
      rw [inv_lt_comm₀ (zero_lt_one.trans hM1) hδ, one_div] at *
      linarith
    exact hz_le_inv.trans_lt hinv
  have hz_dist : dist z 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt_δ
  have hbd := hball hz_pos.ne' hz_dist
  rw [Real.zero_rpow h0.ne', neg_zero, sub_zero, sub_zero] at hbd
  have hz_pow : z ^ α = z * z ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add hz_pos, Real.rpow_one]
  have hquot : -(z ^ α) * z⁻¹ = -M := by
    rw [hz_pow]
    have hpowM : z ^ (α - 1) = M := by
      dsimp [z]
      rw [← Real.rpow_mul (zero_lt_one.trans hM1).le,
        one_div_mul_cancel (sub_ne_zero.mpr h1.ne), Real.rpow_one]
    rw [hpowM]
    field_simp [hz_pos.ne']
  rw [hquot, Real.dist_eq] at hbd
  have hM_le : M ≤ |-M - d| + |d| := by
    have h := abs_add_le (-M - d) d
    have heq : (-M - d) + d = -M := by ring
    rw [heq, abs_neg, abs_of_pos (zero_lt_one.trans hM1)] at h
    exact h
  linarith

end Ansatz

/-! ### 2. Particular Solution `u_p` and Glued Solutions `u_{p;s}` -/

section GluedCalculus

/-- One-dimensional glued power function `t ↦ if t < s then 0 else c * (t - s) ^ p`. -/
noncomputable def gluedPower (c p s t : ℝ) : ℝ :=
  if t < s then 0 else c * (t - s) ^ p

/-- Definitional unfolding of `gluedPower`. -/
theorem gluedPower_def (c p s t : ℝ) :
    gluedPower c p s t = if t < s then 0 else c * (t - s) ^ p := by
  unfold gluedPower; rfl

@[simp]
theorem gluedPower_of_lt {c p s t : ℝ} (ht : t < s) : gluedPower c p s t = 0 := by
  simp [gluedPower_def, ht]

@[simp]
theorem gluedPower_of_le {c p s t : ℝ} (ht : s ≤ t) :
    gluedPower c p s t = c * (t - s) ^ p := by
  simp [gluedPower_def, ht]

/-- Continuity of `gluedPower c p s` whenever `0 < p`. -/
theorem continuous_gluedPower {c p s : ℝ} (hp : 0 < p) : Continuous (gluedPower c p s) := by
  have hpow : Continuous (fun t : ℝ ↦ c * (t - s) ^ p) :=
    continuous_const.mul ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp.le)
  refine continuous_if (p := fun t : ℝ ↦ t < s) ?_ continuousOn_const hpow.continuousOn
  intro t ht
  have hts : t = s := frontier_lt_subset_eq continuous_id continuous_const ht
  rw [hts, sub_self, Real.zero_rpow hp.ne', mul_zero]

/-- Differentiability of `gluedPower c p s` with explicit derivative `gluedPower (c * p) (p - 1) s`
for every `p > 1`. -/
theorem hasDerivAt_gluedPower {c p s t : ℝ} (hp : 1 < p) :
    HasDerivAt (gluedPower c p s) (gluedPower (c * p) (p - 1) s t) t := by
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [gluedPower_of_lt hlt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
    exact gluedPower_of_lt hu
  · rw [gluedPower_of_le le_rfl, sub_self, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun k : ℝ ↦ gluedPower c p t (t + k) / k) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hpos : Tendsto (fun k : ℝ ↦ c * k ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ht0 : Tendsto (fun k : ℝ ↦ c * k ^ (p - 1)) (𝓝 (0 : ℝ))
            (𝓝 (c * (0 : ℝ) ^ (p - 1))) :=
          (continuous_const.mul
            (continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le)).tendsto 0
        rw [Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      have hneg : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
      have hcomb : Tendsto (fun k : ℝ ↦ gluedPower c p t (t + k) / k)
          (𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine Tendsto.sup ?_ ?_
        · refine hneg.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with k hk
          have htk : t + k < t := by linarith [mem_Iio.mp hk]
          rw [gluedPower_of_lt htk, zero_div]
        · refine hpos.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with k hk
          have hk0 : 0 < k := mem_Ioi.mp hk
          rw [gluedPower_of_le (by linarith), add_sub_cancel_left]
          have hkpow : k ^ p = k * k ^ (p - 1) := by
            conv_lhs => rw [show p = 1 + (p - 1) by ring]
            rw [Real.rpow_add hk0, Real.rpow_one]
          rw [hkpow]
          field_simp [hk0.ne']
      have hcompl : (𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ)) = 𝓝[≠] (0 : ℝ) := by
        have hset : ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := Set.Iio_union_Ioi.symm
        rw [← nhdsWithin_union, ← hset]
      rw [← hcompl]
      exact hcomb
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k _
    rw [gluedPower_of_le le_rfl, sub_self, Real.zero_rpow (by linarith), mul_zero, sub_zero,
      smul_eq_mul, inv_mul_eq_div]
  · rw [gluedPower_of_le hgt.le]
    have hsub : t - s ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hd : HasDerivAt (fun u : ℝ ↦ c * (u - s) ^ p)
        (c * (1 * p * (t - s) ^ (p - 1))) t :=
      (((hasDerivAt_id t).sub_const s).rpow_const (Or.inl hsub)).const_mul c
    have hd' : HasDerivAt (fun u : ℝ ↦ c * (u - s) ^ p) (c * p * (t - s) ^ (p - 1)) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hd
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
    exact gluedPower_of_le (le_of_lt hu)

/-- `gluedPower c p s` is `C²` on `ℝ` whenever `2 < p`. -/
theorem contDiff_two_gluedPower {c p s : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (gluedPower c p s) := by
  have hp1 : 1 < p := by linarith
  have hp1' : 1 < p - 1 := by linarith
  have hp2 : 0 < p - 1 - 1 := by linarith
  have hd1 : Differentiable ℝ (gluedPower c p s) :=
    fun t ↦ (hasDerivAt_gluedPower hp1).differentiableAt
  have heq1 : deriv (gluedPower c p s) = gluedPower (c * p) (p - 1) s :=
    funext fun t ↦ (hasDerivAt_gluedPower hp1).deriv
  have hd2 : Differentiable ℝ (gluedPower (c * p) (p - 1) s) :=
    fun t ↦ (hasDerivAt_gluedPower hp1').differentiableAt
  have heq2 : deriv (gluedPower (c * p) (p - 1) s) =
      gluedPower (c * p * (p - 1)) (p - 1 - 1) s :=
    funext fun t ↦ (hasDerivAt_gluedPower hp1').deriv
  have hc1 : ContDiff ℝ 1 (deriv (gluedPower c p s)) := by
    rw [heq1, show (1 : WithTop ℕ∞) = ((0 : WithTop ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
    refine ⟨hd2, fun h ↦ by simp at h, ?_⟩
    rw [heq2]
    exact contDiff_zero.mpr (continuous_gluedPower hp2)
  rw [show (2 : WithTop ℕ∞) = ((1 : WithTop ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
  exact ⟨hd1, fun h ↦ by simp at h, hc1⟩

end GluedCalculus

/-! ### 3. Main Nonuniqueness Results -/

section Nonuniqueness

/-- Particular power-law solution `u_p(t, x) = β t^γ` (extended by `0` for `t < 0`, matching
`β t^γ` on `t ≥ 0`). -/
noncomputable def particularSol (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  gluedPower (ansatzBeta α) (ansatzGamma α) 0 p.1

/-- Definitional unfolding of `particularSol`. -/
theorem particularSol_def (α : ℝ) (p : ℝ × ℝ) :
    particularSol α p = gluedPower (ansatzBeta α) (ansatzGamma α) 0 p.1 := by
  unfold particularSol; rfl

/-- For `t ≥ 0`, `particularSol α (t, x) = ansatzBeta α * t ^ ansatzGamma α`. -/
theorem particularSol_of_nonneg {α t x : ℝ} (ht : 0 ≤ t) :
    particularSol α (t, x) = ansatzBeta α * t ^ ansatzGamma α := by
  simp [particularSol_def, ht]

/-- Equivalence with the expanded explicit formula for `t ≥ 0`. -/
theorem particularSol_eq_form7 {α t x : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 ≤ t) :
    particularSol α (t, x) =
      (2 : ℝ) ^ (1 / (α - 1)) * ((α + 1) / (α ^ 2 - 2 * α + 1)) ^ (1 / (α - 1)) *
        t ^ (2 / (1 - α)) := by
  rw [particularSol_of_nonneg ht, ansatzBeta_eq_form7 h0 h1, ansatzGamma_def]

/-- Glued solution `u_{p;s}(t, x)`: `0` for `t < s` and `u_p(t - s, x)` for `t ≥ s`. -/
noncomputable def gluedSol (α s : ℝ) (p : ℝ × ℝ) : ℝ :=
  gluedPower (ansatzBeta α) (ansatzGamma α) s p.1

/-- Definitional unfolding of `gluedSol`. -/
theorem gluedSol_def (α s : ℝ) (p : ℝ × ℝ) :
    gluedSol α s p = gluedPower (ansatzBeta α) (ansatzGamma α) s p.1 := by
  unfold gluedSol; rfl

@[simp]
theorem gluedSol_of_lt {α s t x : ℝ} (ht : t < s) : gluedSol α s (t, x) = 0 :=
  gluedPower_of_lt ht

theorem gluedSol_of_le {α s t x : ℝ} (ht : s ≤ t) :
    gluedSol α s (t, x) = particularSol α (t - s, x) := by
  rw [gluedSol_def, gluedPower_of_le ht, particularSol_of_nonneg (sub_nonneg.mpr ht)]

/-- The trivial function `u ≡ 0` is a classical solution of the homogeneous second mixed problem
with Hölder nonlinearity `f(t, x, z) = z^α` (`α > 0`). -/
theorem zero_isClassicalMixedSol_holder {a α : ℝ} (h0 : 0 < α) :
    IsClassicalMixedSol a (holderPotential α) 0 0 0 0 .neumann 0 := by
  rw [isClassicalMixedSol_iff]
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro t _ x _
    simp [holderPotential, Real.zero_rpow h0.ne']
  · intro x _
    simp
  · intro t _
    simp

/-- Every glued function `u_{p;s}` with `s ≥ 0` is a classical solution of the homogeneous second
mixed problem with Hölder nonlinearity `f(t, x, z) = z^α` (`0 < α < 1`) on `Q̄`. -/
theorem gluedSol_isClassicalMixedSol_of_nonneg {a α s : ℝ} (h0 : 0 < α) (h1 : α < 1) (hs : 0 ≤ s) :
    IsClassicalMixedSol a (holderPotential α) 0 0 0 0 .neumann (gluedSol α s) := by
  set β := ansatzBeta α
  set γ := ansatzGamma α
  have hγ : 2 < γ := two_lt_ansatzGamma h0 h1
  have hγ1 : 1 < γ := by linarith
  have hγ2 : 1 < γ - 1 := by linarith
  have hcont : ContDiff ℝ 2 (gluedSol α s) :=
    (contDiff_two_gluedPower (c := β) (s := s) hγ).comp contDiff_fst
  rw [isClassicalMixedSol_iff]
  refine ⟨hcont.contDiffOn, ?_, ?_, ?_⟩
  · intro t ht x _
    have ht0 : 0 ≤ t := le_of_lt ht
    have hpt : EqOn (fun r ↦ partialT (gluedSol α s) (r, x))
        (fun r ↦ gluedPower (β * γ) (γ - 1) s r) (Set.Ici 0) := by
      intro r hr
      exact partialT_eq_deriv_of_hasDerivAt hr
        (hasDerivAt_gluedPower (c := β) (p := γ) (s := s) hγ1)
    have hptt : partialTT (gluedSol α s) (t, x) =
        gluedPower (β * γ * (γ - 1)) (γ - 1 - 1) s t := by
      rw [partialTT_def, derivWithin_congr hpt (hpt ht0)]
      have hd := hasDerivAt_gluedPower (c := β * γ) (p := γ - 1) (s := s) (t := t) hγ2
      exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht0)
    have hpxx : partialXX (gluedSol α s) (t, x) = 0 := by
      change partialXX (fun q : ℝ × ℝ ↦ gluedPower β γ s q.1) (t, x) = 0
      exact partialXX_comp_fst (gluedPower β γ s) (t, x)
    rw [hptt, hpxx, mul_zero, sub_zero]
    rcases lt_or_ge t s with hts | hst
    · rw [gluedPower_of_lt hts, gluedSol_of_lt hts, holderPotential_apply,
        Real.zero_rpow h0.ne', sub_zero]
      rfl
    · rw [gluedPower_of_le hst, gluedSol_def, gluedPower_of_le hst, holderPotential_apply]
      have hprod : β * γ * (γ - 1) = β ^ α := ansatzBeta_mul_gamma_eq h0 h1
      have hexp : γ - 1 - 1 = γ * α := by
        calc
          γ - 1 - 1 = γ - 2 := by ring
          _ = γ * α := ansatzGamma_sub_two_eq h1
      have hnonneg : 0 ≤ t - s := sub_nonneg.mpr hst
      have hβpos : 0 < β := ansatzBeta_pos h0 h1
      have hrhs : (β * (t - s) ^ γ) ^ α = β ^ α * (t - s) ^ (γ * α) := by
        rw [Real.mul_rpow hβpos.le (Real.rpow_nonneg hnonneg γ), ← Real.rpow_mul hnonneg]
      rw [hprod, hexp, hrhs, sub_self]
      rfl
  · intro x _
    refine ⟨?_, ?_⟩
    · rw [gluedSol_def]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [gluedPower_of_le le_rfl, sub_self, Real.zero_rpow (by linarith), mul_zero]
        rfl
      · rw [gluedPower_of_lt hs_pos]
        rfl
    · have h0d := partialT_eq_deriv_of_hasDerivAt (u := gluedSol α s) (x := x) le_rfl
        (hasDerivAt_gluedPower (c := β) (p := γ) (s := s) (t := 0) hγ1)
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [gluedPower_of_le le_rfl, sub_self, Real.zero_rpow (by linarith), mul_zero] at h0d
        simpa using h0d
      · rw [gluedPower_of_lt hs_pos] at h0d
        simpa using h0d
  · intro t _
    rw [BoundaryOp.apply_neumann]
    change partialX (fun q : ℝ × ℝ ↦ gluedPower β γ s q.1) (t, 0) = 0
    exact partialX_comp_fst (gluedPower β γ s) (t, 0)

/-- The explicit particular solution `u_p` is a nontrivial classical solution of the homogeneous
second mixed problem with Hölder nonlinearity `z^α` (`0 < α < 1`) on `Q̄`. -/
theorem particularSol_isClassicalMixedSol {a α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsClassicalMixedSol a (holderPotential α) 0 0 0 0 .neumann (particularSol α) ∧
      0 < particularSol α (1, 0) := by
  refine ⟨gluedSol_isClassicalMixedSol_of_nonneg h0 h1 le_rfl, ?_⟩
  rw [particularSol_of_nonneg zero_le_one, Real.one_rpow, mul_one]
  exact ansatzBeta_pos h0 h1

/-- For every `s > 0`, the glued function `u_{p;s}` is a nontrivial classical solution of the
homogeneous second mixed problem with Hölder nonlinearity `z^α` (`0 < α < 1`) on `Q̄`. -/
theorem gluedSol_isClassicalMixedSol {a α s : ℝ} (h0 : 0 < α) (h1 : α < 1) (hs : 0 < s) :
    IsClassicalMixedSol a (holderPotential α) 0 0 0 0 .neumann (gluedSol α s) ∧
      0 < gluedSol α s (s + 1, 0) := by
  refine ⟨gluedSol_isClassicalMixedSol_of_nonneg h0 h1 hs.le, ?_⟩
  rw [gluedSol_of_le (by linarith), add_sub_cancel_left,
    particularSol_of_nonneg zero_le_one, Real.one_rpow, mul_one]
  exact ansatzBeta_pos h0 h1

/-- Distinct gluing thresholds `s₁ ≠ s₂` produce distinct solutions `u_{p;s₁} ≠ u_{p;s₂}`. -/
theorem gluedSol_injective {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Function.Injective (fun s : ℝ ↦ gluedSol α s) := by
  intro s₁ s₂ heq
  by_contra hne
  wlog hlt : s₁ < s₂ with H
  · exact H h0 h1 heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hval1 : 0 < gluedSol α s₁ (s₂, 0) := by
    rw [gluedSol_of_le hlt.le, particularSol_of_nonneg (sub_nonneg.mpr hlt.le)]
    exact mul_pos (ansatzBeta_pos h0 h1) (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)
  have hval2 : gluedSol α s₂ (s₂, 0) = 0 := by
    rw [gluedSol_of_le le_rfl, sub_self, particularSol_of_nonneg le_rfl,
      Real.zero_rpow (by linarith [two_lt_ansatzGamma h0 h1]), mul_zero]
  have hpt : gluedSol α s₁ (s₂, 0) = gluedSol α s₂ (s₂, 0) := congrFun heq (s₂, 0)
  linarith

/-- The set of classical solutions of the homogeneous second mixed problem with Hölder
nonlinearity `z^α` (`0 < α < 1`) is infinite, containing the family `{u_{p;s} | s > 0}` of
pairwise distinct nontrivial solutions. -/
theorem infinite_isClassicalMixedSol_holder {a α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    {u : ℝ × ℝ → ℝ |
      IsClassicalMixedSol a (holderPotential α) 0 0 0 0 .neumann u ∧ u ≠ 0}.Infinite := by
  have hinj : Function.Injective (fun s : Set.Ioi (0 : ℝ) ↦ gluedSol α s.1) :=
    fun s₁ s₂ h ↦ Subtype.ext (gluedSol_injective h0 h1 h)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro u ⟨⟨s, hs⟩, rfl⟩
  refine ⟨(gluedSol_isClassicalMixedSol (a := a) h0 h1 hs).1, ?_⟩
  intro hzero
  have hpos := (gluedSol_isClassicalMixedSol (a := a) h0 h1 hs).2
  dsimp only at hzero
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

end Nonuniqueness

end Papers.arxiv_2303_17483
